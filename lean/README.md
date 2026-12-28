# Stabilizer flatness · Lean v0.8.0 with 2026-12-28 addendum

**新增三 qutrit 的九点支撑几何刚性。** 仅假设原稿 Fourier 界导出的两个明确几何条件，对任意 F₃³ 中的九点集，已证明它是一个仿射平面。结构归约至 729 个归一图，全部局部证书由 Lean 内核检查，未使用额外公理。详见 [S3 九点支撑 TeX ↔ Lean 对照](S3-TernaryNine-TeX-Lean.md)；独立声明和公理审计见 [TERNARY-NINE.log](TERNARY-NINE.log)。此增补不声称整个 arbitrary ternary spread 命题或 Theorem 3 已形式化。

新环境全量构建通过 2564 项，Audit.lean 检查 152 个项目模块的 2127 项声明，仅依赖 propext、Classical.choice、Quot.sound；BinaryAudit、TernaryAudit、QutritAudit 也重新通过。见 logs/v0.9-build.log、logs/v0.9-axioms.log 与三个专项日志。

原 v0.8 的历史说明如下（原有日志与验证范围保留）。

**单 qutrit 分类已完成。** 对任意一套完备的单 qutrit stabilizer MUB，四组基上均平坦的纯态，按整体相位取商后恰好有 21 条射线。它们由 12 条稳定子射线和 9 条 Strange 平移射线组成。两类互斥，每个 Strange 平移在每个基中恰有两个正概率，均为二分之一。详见 [§S3 单 qutrit 分类对照](S3-Qutrit-TeX-Lean.md)。

**定理 1 和定理 2 均已形式化。** 按不同素数把总维数 $d$ 分成素数幂块。三元块使用标准有限域 stabilizer MUB，其余各块任选完备 stabilizer MUB。对任意归一化纯态，在所有测试积基中联合分布平坦且每个支撑大小整除 $d$，当且仅当该态是稳定子态。平坦指同一基内所有正概率相等。对每个固定的测量族，恰在 $3$ 不整除 $d$ 时才能对所有纯态省去支撑条件。

本版从 v0.7 继续。全维数主定理的结论用整体 Weyl 矩阵和联合本征向量表达，证明从原始输入推出张量分解。所有 Lean 入口均以 `StabilizerFlatness` 为根命名空间。全维数部分参见 [§S3 与分块对照](S3-TeX-Lean.md)，进度和通过的命令见 [STATUS.md](STATUS.md)。

| 结果 | Lean 入口 | 核对材料 |
|---|---|---|
| 单 qutrit 的向量版分类 | `Qutrit.single_qutrit`、`Qutrit.standard_single_qutrit` | [QutritClassification.lean](StabilizerFlatness/QutritClassification.lean) |
| 射线的互斥、穷尽与计数 | `Qutrit.qutrit_classification`、`Qutrit.flat_equiv` | [QutritCount.lean](StabilizerFlatness/QutritCount.lean) |
| 相对相位和四基概率 | `Qutrit.qutrit_phase`、`Qutrit.orbit_born` | [两处零振幅](StabilizerFlatness/QutritZeros.lean) 和 [位移概率表](StabilizerFlatness/QutritTable.lean) |
| 三元双向判据 | `Ternary.ternary_rigidity`、`Ternary.standard_ternary_rigidity` | [TernaryRigidity.lean](StabilizerFlatness/TernaryRigidity.lean) |
| 三元整除阶与同基差分 | `Ternary.measured_threshold`、`Ternary.measured_difference` | [整除阶](StabilizerFlatness/TernaryLiftValuation.lean) 与 [同基差分](StabilizerFlatness/TernarySigns.lean) |
| 原始 Born 条件到整除式的独立接口测试 | `Ternary.eisenstein_from_born` | [TernaryAudit.lean](TernaryAudit.lean) |
| 任意互素积的两条双向判据 | `Mixed.mixed_rigidity`、`Mixed.mixed_flatness` | [MixedRigidity.lean](StabilizerFlatness/MixedRigidity.lean) |
| 允许的全部测量与矩阵结论 | `Mixed.Allowed`、`Mixed.System.MatrixJoint` | [构造](StabilizerFlatness/MixedSetup.lean) 与 [矩阵](StabilizerFlatness/MixedCommutation.lean) |
| Strange 态与支撑条件的必要性 | `Ternary.strange_qutrit`、`Mixed.mixed_strange`、`Mixed.flatness_complete_iff` | [单三元粒子](StabilizerFlatness/StrangeRegression.lean) 与 [任意含三元块的维数](StabilizerFlatness/MixedStrange.lean) |
| S2.12，测量族版 | `StabilizerFlatness.Binary.proposition_S2_12` | [TeX ↔ Lean](S2.12-TeX-Lean.md) |
| S2.12，任意辛 spread 版 | `StabilizerFlatness.Binary.proposition_S2_12_of_spread` | [主证明](StabilizerFlatness/PropositionS212.lean) |
| S2.7，二元格生成 | `StabilizerFlatness.Binary.lemma_S2_7` | [提升与配对矩阵](S2.7-TeX-Lean.md) |
| S2.13，素数至少为 5 的有理概率判据 | `StabilizerFlatness.proposition_S2_13` | [TeX ↔ Lean](S2.13-TeX-Lean.md) |
| 正文定理 1，素数至少为 5 的单块平坦性判据 | `StabilizerFlatness.flatness_iff_stabilizer` | [双向证明](StabilizerFlatness/Flatness.lean) |

## 从干净目录重建

使用 Git、Python 3、Bash、curl 以及能运行 Lean 4.26.0 的 Elan 或相应发行版。首次重建需要联网获取依赖和 Mathlib 缓存。解压后进入含有 `lean-toolchain` 的项目根目录。如果使用 Elan，可以先运行 `elan toolchain install leanprover/lean4:v4.26.0`。

以下七条命令已在新的项目目录按序验证。第一条按锁定提交进行浅检出并检查标签。若选择让 Lake 自动检出依赖，可省略第一条。

```bash
python3 scripts/fetch-pinned.py
bash scripts/cache.sh
lake build
lake env lean Audit.lean
lake env lean BinaryAudit.lean
lake env lean TernaryAudit.lean
lake env lean QutritAudit.lean
```

`bash scripts/check.sh` 把最后五条命令的输出同时写入终端和项目日志，会覆盖随附的同名日志。要保留原始记录，使用上面的七条命令即可。无需执行 `lake update`。压缩包不含构建产物或依赖副本。

## 版本与验证

| 项目 | 实测结果 |
|---|---|
| Lean | 4.26.0，提交 `d8204c9fd894f91bbb2cdfec5912ec8196fd8562` |
| Mathlib | `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`，清单与 v0.3 相同 |
| 系统 | Linux x86_64 |
| 干净构建 | `BUILD.log`，2559 项通过，无警告或错误。含依赖项与 Lake 构建任务 |
| 主定理 | `AXIOMS.log`，完整类型与 `#print axioms` 输出 |
| 全项目 | `Audit.lean` 检查 147 个项目模块的 1962 项声明，仅依赖 `propext`、`Classical.choice`、`Quot.sound` |
| 复现记录 | `logs/` 中有 v0.3 至 v0.7 基线、工具链、依赖提交与缓存日志 |

`Audit.lean` 先打印定理类型和公理，再通过 Lean 的公理收集器遍历本项目所有已导入模块的声明。若主定理缺失，或发现允许列表之外的公理，审计命令会以错误退出。这些声明包含定义、证明、私有辅助声明与 Lean 自动生成的声明。

## 单 qutrit 分类的独立检查

执行 `lake build StabilizerFlatness.QutritCount` 可仅构建新分类及其依赖。全量 `lake build` 后执行 `lake env lean QutritAudit.lean`，可核对全局相位、位移约定、两个分支的定义、两处零概率标签与实际证明依赖，结果见 [QUTRIT.log](QUTRIT.log)。

| 要核对的环节 | 文件和结论 |
|---|---|
| 支撑二分 | `QutritCollision.lean` 从既有 `Prime.second_moment` 推出碰撞恒等式和 `support_cases` |
| 整体相位 | `QutritRay.lean` 定义单位向量的相位商，证明 Born 概率和稳定子性质在同一射线上不变 |
| 单点支撑和任意完备族 | `QutritBasis.lean`、`QutritMatch.lean` 证明每条稳定子射线出现且只出现一次，并匹配另一套基 |
| 两点支撑与反向 | `QutritOrbit.lean`、`QutritZeros.lean`、`QutritTable.lean` 证明两处指定零概率确定一条 Strange 射线，给出每个平移的四基概率 |
| 合并与计数 | `QutritClassification.lean`、`QutritCount.lean` 给出双向分类、互斥和显式双射 |

## 三元与混合维数的独立检查

`lake build` 包含全部主定理和反例。除单 qutrit 检查外，另有三份命令行审计文件。`Audit.lean` 会打印 `Allowed` 的构造子和 `MatrixJoint` 的定义，便于核查测量族与结论。`BinaryAudit.lean` 检查旧二元依赖。`TernaryAudit.lean` 从已编译模块出发，把选择测量基、归一化相位、单位范数、支撑指数与整除阶收在同一条定理中，并检查它不依赖最终三元刚性结论。这条接口测试单独编译，不计入 147 个库模块。结果分别见 [AXIOMS.log](AXIOMS.log)、[BINARY.log](BINARY.log) 与 [TERNARY.log](TERNARY.log)。

三元分支不调用 S2.12 或 S2.13。混合维数证明使用三元刚性、S2.12 和 S2.13 的任意 spread 版本。`TernaryAudit.lean` 会验证这些证明依赖。另附 [S3-short-proof.tex](S3-short-proof.tex)，使用 Lean 中的最大数位和证明缩短原稿的末段。它是供作者选用的替换片段。

## 二元主定理的证明顺序

以下文件均在 `StabilizerFlatness/`。建议从 `PropositionS212.lean` 和 `DecodedRigidity.lean` 的总证明开始阅读。

| 步骤 | 文件及入口 |
|---|---|
| 二元重叠与反向 | `BinaryOverlap.lean` 从未居中的位移证明 `binary_overlap` 与 `binary_flat_of_stabilizer` |
| 任意原始测量族到图坐标 | `BinaryFrame.lean` 的 `exists_vertical_frame`，`BinaryMeasurements.lean` 的 `vertical_born` 与 `decoded_born` |
| 单基解码、格不变性、配对 | `CliffordDecoder.lean`、`GateLattice.lean`、`GraphDecoder.lean`、`ComplexPairing.lean` |
| 公共格和生成 | `MonomialBasis.lean`、`PairMatrix.lean`、`ModularSpan.lean`、`Lifting.lean`、`LemmaS27.lean` |
| 满支撑、解码坐标与规范相位 | `BinaryLiftValuation.lean` 的 `lemma_S2_8_full`，`GatePhase.lean` 的 `lemma_S2_9`，`Shear.lean` 的 `decG_shear` |
| 实符号置换与平移下降 | `RealLattice.lean`、`TranslationFull.lean`、`TranslationHalf.lean`、`DecoderCircuit.lean` 的 `lemma_S2_10` 与 `LemmaS211.lean` 的 `lemma_S2_11` |
| 支撑相等与常量代表 | `SupportCompare.lean`、`BinaryCollision.lean`、`SupportEquality.lean`、`BinaryLiftFinal.lean` |
| 恢复原输入态 | `GraphState.lean` 的 `graph_state` 与 `PropositionS212.lean` 的 `proposition_S2_12` |

可运行 `lake build StabilizerFlatness.PropositionS212` 单独构建主定理及其依赖。随后执行 `lake env lean BinaryAudit.lean`，可通过内核中的证明依赖确认 S2.7 在满支撑与平移下降两处均被使用，且二元证明不依赖 S2.13。对照输出见 [BINARY.log](BINARY.log)。

完整的 `lake build` 还会检查显式门序列、复向量配对判据和精确整除阶等独立结果。主证明只消去高斯整数坐标中共有的分歧素因子，直接证明最后的坐标比为 1。没有单独形式化 S2.3 的完全本原代表公共奇因子命题。

## 素数至少为 5 时的证明顺序

| 目标 | 文件及入口 |
|---|---|
| 从实际测量到覆盖 | `MUB.lean` 中的 `complete_iff_spread`、`toCover`、`toCover_preserves_data` |
| 从有理概率到秩一分解 | v0.3 的 `BornSpectrum.lean` 中的 `reshuffle_factors_of_rational_born` |
| 从秩一分解到二值期望谱 | `Parseval.lean`、`Transport.lean`、`Rigidity.lean` 中的 `binary_of_reshuffle` |
| 从二值谱到稳定子态 | `Structure.lean` 中的 `stabilizer_of_binary`，再经 `Lagrangian.lean` 和 `PropositionS213.lean` 中的 `stabilizerState_iff_joint` |
| 稳定子态的有理概率 | `Overlap.lean` 中的 `stabilizer_overlap_value` 与 `Rationality.lean` 中的 `rational_of_stabilizer` |
| 有理性与正文平坦性判据的衔接 | `Flatness.lean` 中的 `IsFlat.rational`、`flatness_of_stabilizer`、`flatness_iff_stabilizer` |

## 输入与范围

采用 2026 年 12 月 14 日的补充材料 TeX，本轮重点为 `sm:qutrit-classification` 与 `sm:qutrit-phase`。下列 SHA-256 可用来确认输入版本。原始输入未重复打包。

| 输入 | SHA-256 |
|---|---|
| Stabilizer_Flatness_Lean_v0.7.zip | `40fe04e3f6dc1d0d73f988741a43809c402c5ed091cc4961e514b28d2f383de1` |
| Stabilizer_Flatness_Lean_v0.6.zip | `087c8ccf8f2017e44566a28ab1fbdd0e9531788c9a177b2dbf0736c915129503` |
| Stabilizer_Flatness_Lean_v0.5.zip | `6ff308dc8212ff6bded125556f8d87a430aeafa3bededd2a6fd0b7a5344e568e` |
| Stabilizer_Flatness_Lean_v0.4.zip | `b9fe0ac8a5a2667d936265c2316e2e9e2c3d477bf9f92f79806c2e1049d44ce6` |
| Stabilizer_Flatness_Lean_v0.3.zip | `2efd7e1de66edecf9b2f18f28e910169432eb355300cc45ed793d1392f27b388` |
| 补充材料 TeX | `092d6de10bfb172a4911cfa6e149fe2c84396ccb7a8b34fa14610a3069aae3f0` |
| SM.pdf | `6a2f15839f58948eefb944bf32ed276a10c47b762c5b0b2982cd574b5ca03460` |

本轮覆盖单 qutrit 的完整分类。多 qutrit 仍限定标准有限域测量族。S2.3 及原命题后关于 Hesse SIC 和 Clifford 轨道的旁注没有单独展开。
