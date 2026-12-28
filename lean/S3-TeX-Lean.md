# §S3 与混合维数的 TeX ↔ Lean 对照

对应补充材料《Magic from nonflatness》中的 §S1 分块与 §S3。取总维数 $d\ge 2$，按不同素数 $p$ 分成维数 $p^{n_p}$ 的块，每个 $n_p\ge1$。固定各块的测量族后，令 $B$ 遍历全部测试积基，$P_B$ 是同一个归一化纯态在该基的**联合** Born 分布，$k_B$ 是正概率的个数。平坦指同一基中任意两个正概率相等。

| 稿件要求 | Lean 入口 | 核对 |
|---|---|---|
| 三元块的标准有限域族 | `Ternary.fieldBases`、`field_complete`、`standard_born`、`vertical_born` | 任意正粒子数，任意线性坐标。计算基加上每个域元素标记的二次相位基。使用实际域迹，完备性和互无偏性已证。 |
| §S3 三元纯态双向判据 | `Ternary.ternary_rigidity`、`standard_ternary_rigidity` | 前者量化任意域模型及其坐标，后者对每个正粒子数取 `GaloisField` 模型。输入只给归一化，稳定子态等价于逐基平坦且支撑整除块维数。 |
| 混合测量的量词 | `Mixed.Allowed`、`block`、`join` | 非三元块允许任意完备 stabilizer MUB。三元块只允许上述域迹族。递归组合任意个非空块，每次两边的维数互素。顺序和加括号方式不限。 |
| 定理 2 | `Mixed.mixed_rigidity` | 对每个固定测量族和任意整体归一化纯态，稳定子态等价于所有 $P_B$ 平坦且每个 $k_B\mid d$。未假定输入是积态。 |
| 定理 1 与必要性 | `Mixed.mixed_flatness`、`flatness_complete_iff` | $3\nmid d$ 时可省略支撑条件。反过来，对该族所有纯态均可省略这一条件，必有 $3\nmid d$。 |
| 稳定子结论 | `Mixed.System.MatrixJoint`、`Physical.joint_iff`、`joint_product` | 存在大小为 $d$ 的标签加法子群，对应复矩阵两两对易，输入向量是每个矩阵的本征向量。该子群不必是测试族成员。 |
| 反例 | `Ternary.strange_qutrit`、`strangeBlock_finite_count`、`Mixed.mixed_strange` | 一个三元粒子时四基支撑都是 2。对每个 $3\mid d$ 的允许测量族，存在平坦非稳定子态，至少一基有 $k_B=2d/3$，此时 $d/k_B=3/2$。 |

所有名字均在 `StabilizerFlatness` 下。单块的 `IsStabilizerState` 要求属于某个拉格朗日子空间的联合本征基。`Prime.stabilizerState_iff_joint_all` 给出它和单块联合本征条件的等价。`Binary.supportCount` 是项目沿用的通用有限支撑计数，适用于任意有限结果集。

## 从 Born 概率到整除式

**直接核对这一步可运行 `lake env lean TernaryAudit.lean`。** 独立定理 `Ternary.eisenstein_from_born` 只要求原始向量归一化、逐基平坦和支撑大小整除维数。满支撑基、该基中的振幅、相对单位、支撑指数和精确整除阶全部出现在结论中。脚本检查本定理没有调用最后的 `ternary_rigidity`。

在三元块令 $n\ge1$ 为粒子数，$q=3^n$，$K$ 为含 $q$ 个元素的有限域，$T$ 为到三元素域的域迹，$\omega$ 为三次本原单位根。令 $a,b,x$ 为域元素，$a$ 标记斜率，$b$ 标记结果，$x$ 标记计算坐标。测量向量的第 $x$ 个分量为 $\omega^{T(ax^2+bx)}/\sqrt q$。计算基另列。

1. `collision_sum` 和 `full_chart` 从逐基平坦与整除推出存在满支撑基。`decode_good` 把它换到计算坐标并保留全部测试条件。以下以 $\psi$ 表示换基后的向量。
2. 记 $\mathcal O=\mathbb Z[\omega]$，$\pi=1-\omega$。支撑整除使 $q$ 倍的每个概率都是整数。非对角重建给出 $qz(x)\in\mathcal O$，其中 $z(x)=q\psi(x)\overline{\psi(0)}=\psi(x)/\psi(0)$。相对振幅 $z(x)$ 的模为 1。`pi_pow_dvd_iff` 用范数消去分母，`relative_units` 和 `relative_six` 得到相对相位是六个单位之一。`red_zero_iff` 证明模 $\pi$ 约化的核恰为 $\pi$ 的倍数。
3. 定义 $W_z(a,b)=\sum_{x\in K}z(x)\omega^{T(ax^2+bx)}$。代码保留整体相位。`decode_w` 的等式为 $\sqrt q\,\langle -a,-b\mid\psi\rangle=\psi(0)W_z(a,b)$，故正指数对应**两个负号**。若斜率 $-a$ 的支撑为 $3^m$，则每个非零和的模平方为 $3^{2n-m}$。`measured_threshold` 证明对任意自然数 $r$，
   $$
   \pi^r\mid W_z(a,b)\quad\Longleftrightarrow\quad r\le 2n-m.
   $$
   `measured_dvd` 同时覆盖零和。所有和至少含 $n$ 个因子 $\pi$，非满支撑斜率至少含 $n+1$ 个。
4. `constant_sign` 用矩消失排除变化的正负号。`full_phase` 以原点为参考得到 $z(x)=\omega^{f(x)}$，其中 $f$ 是取值于三元素域的函数。`measured_difference` 对任意域元素 $t$ 证明 $\pi^{n+1}\mid W_z(a,b+t)-W_z(a,b)$。非满支撑时两项各自满足加强整除，满支撑时把 `full_phase` 用在相应解码向量上。
5. `phase_bounds` 对相位商 $(1-z)/\pi$ 及其平方导出整除界。`uniform_moment`、`enhanced_moment`、`phase_weight_le_two` 用这些界限制 $f$ 的多项式指数。`phase_quadratic` 给出一阶差分为仿射函数。`quadratic_stabilizer` 与 `decode_back` 回到原坐标。

## 与原稿的证明差异

- 三元部分直接选取三进制数位和最大的非零系数项，再由平方矩孤立其系数。`weight_wrap` 处理有限域多项式降次时指数回绕的情形。无需先分离纯平方迹项。可选替换稿 `S3-short-proof.tex` 对应原文第 2628–2701 行，已连同相邻段落作两轮 LaTeX 草稿编译。未改动原稿或重排整篇论文。
- 混合部分用 `Prime.recon` 和 `projector_poly` 证明实际测量的对偶重建与分圆表达。`Mixed.selective_polynomial` 只在一侧复共轭，`partial_transpose_minors` 将秩一条件传给部分转置。`ket_minors` 直接让态的所有二阶子式消失，再归一化分解，无需引入 Schmidt 谱。`certified_prod` 利用非三元侧的满支撑基将联合支撑整除传回另一侧。
- 反例直接取有限域标签 $1,-1$ 上的振幅 $1/\sqrt2,-1/\sqrt2$，其余为零。有限斜率下，当 $T(b)=0$ 时概率为零，其他结果的概率为 $3/(2q)$。单 qutrit 的完整分类见 [分类对照表](S3-Qutrit-TeX-Lean.md)。多个三元粒子时，本判据仍限定标准有限域族。

完整类型和公理见 `AXIOMS.log`，实际证明依赖见 `TERNARY.log`，编译记录见 `BUILD.log`。
