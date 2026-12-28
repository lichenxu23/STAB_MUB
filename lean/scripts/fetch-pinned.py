#!/usr/bin/env python3
"""Optional small Git checkouts for a fresh build. Never update an existing checkout."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run, check_output
import json
import re

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "lake-manifest.json").read_text())
base = root / manifest["packagesDir"]
base.mkdir(parents=True, exist_ok=True)


def fetch(item):
    name, rev, url = item["name"], item["rev"], item["url"]
    if not (re.fullmatch(r"[a-zA-Z0-9_-]+", name) and re.fullmatch(r"[a-f0-9]{40}", rev)
            and url.startswith("https://github.com/")):
        raise ValueError(f"Unexpected dependency entry for {name}")
    dst = base / name

    def git(*args):
        run(["git", "-C", str(dst), *args], check=True)

    def read(*args):
        return check_output(["git", "-C", str(dst), *args], text=True).strip()

    if not dst.exists():
        dst.mkdir()
        git("init", "-q")
        git("remote", "add", "origin", url)
        tag = item["inputRev"]
        if re.fullmatch(r"v[0-9.]+", tag):
            git("fetch", "--quiet", "--depth=1", "origin", "tag", tag)
            if read("rev-parse", tag + "^{commit}") != rev:
                raise RuntimeError(f"Tag disagrees with pinned revision for {name}")
        else:
            git("fetch", "--quiet", "--depth=1", "origin", rev)
        git("checkout", "--quiet", "--detach", rev)
    if not (dst / ".git").is_dir() or read("rev-parse", "HEAD") != rev:
        raise RuntimeError(f"Existing checkout differs from manifest for {name}")
    if read("remote", "get-url", "origin") != url or read("status", "--porcelain", "-uno"):
        raise RuntimeError(f"Unexpected remote or local edits in {name}")
    print(name, rev, flush=True)


with ThreadPoolExecutor(max_workers=5) as pool:
    list(pool.map(fetch, manifest["packages"]))
