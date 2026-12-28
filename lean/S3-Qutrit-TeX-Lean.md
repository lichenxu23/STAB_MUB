# §S3 单 qutrit 分类的 TeX ↔ Lean 对照

补充材料《Magic from nonflatness》第 2102–2178 行，命题 *Flat pure states of one qutrit*，标签 `sm:qutrit-classification`。代码入口均在 `StabilizerFlatness.Qutrit` 下。

**结论**　任取一套完备的单 qutrit stabilizer MUB。归一化纯态在每个基中的正概率都相等，当且仅当它属于 **12 条稳定子射线或 9 条 Strange 平移射线**。两类没有交集，全部解恰为 21 条射线。四个基各自比较正概率，分类的假设不含支撑整除条件。

| SM 中的对象或断言 | Lean 入口 | 验证内容 |
|---|---|---|
| 任意纯态，忽略整体相位 | `UnitKet`、`SameRay`、`phaseSetoid`、`ray_eq` | 先归一化，再把相差模为 1 的复数倍的向量取商。 |
| 计算基和三个有限斜率基 | `four`、`four_complete`、`standard_single_qutrit` | 使用原有域迹和实际 Born 概率。`match_basis` 证明对任意完备单 qutrit stabilizer MUB 都能匹配相应基，允许置换结果和逐向量相位。 |
| 支撑二分 | `collision_sum`、`reciprocal_sum`、`support_cases` | 从二阶矩恒等式推出某基支撑为 1，或所有基支撑均为 2。 |
| 第一类解 | `singleton_basis`、`stabilizer_iff_basis`、`basis_injective` | 支撑为 1 的态是相应基向量的射线。所有稳定子都出现，四个基各有三条不同射线。 |
| 第二类解与相对相位 | `qutrit_phase`、`two_zeros`、`from_gaps` | 计算基和傅里叶基各给定一个零概率结果，就唯一确定一条射线。 |
| 反向、互异与互斥 | `translated_eq_displace`、`orbit_born`、`orbit_distinct`、`branches_disjoint` | 每个 Strange 平移逐基平坦，正概率均为二分之一，两处缺失标签可还原平移。 |
| 完整分类 | `single_qutrit`、`flat_equiv`、`qutrit_classification` | 向量版双向判据、由标签到解集的显式双射、射线集合等式及 12、9、21 三项基数。 |

## 两个零概率结果如何确定平移

令 $\mathbb F_3=\{0,1,-1\}$ 为三元有限域，取三次本原单位根 $\omega=\exp(2\pi i/3)$。用 $x$ 标记计算基，$\psi(x)$ 是态的对应振幅。有限斜率基由 $a\in\mathbb F_3$ 标记，其结果 $b\in\mathbb F_3$ 对应向量的分量为 $\omega^{ax^2+bx}/\sqrt3$。斜率 $a=0$ 给出傅里叶基。

若计算基的零概率位置为 $u$，傅里叶基的零概率位置为 $v$，则 $\psi(u)=0$。傅里叶振幅为零直接给出

$$
\psi(u-1)=-\omega^{-2v}\psi(u+1).
$$

归一化迫使两项的模均为 $1/\sqrt2$。这一步在原坐标中完成，保留原文相位公式的负号。令 $X$ 是把计算标签加一的平移，$Z$ 是在标签 $x$ 上乘 $\omega^x$ 的相位算符。取 Strange 态 $|S\rangle=(|1\rangle-|-1\rangle)/\sqrt2$，上述态便与 $X^u Z^v|S\rangle$ 同射线。先作用 $Z^v$，再作用 $X^u$。

反向计算给出该平移在计算基的唯一零概率位置是 $u$，在斜率 $a$ 的基中是 $v-2au$，其余两个结果各占二分之一。按计算基、斜率 $0,1,-1$ 的顺序，四个零概率标签分别为 $u,v,v+u,v-u$，运算均在三元有限域中。前两个标签已能区分全部九条射线。

## 核查范围

- `two_each_iff` 只要求每个基恰有两个正概率，就能识别这九条射线。`support_test` 证明在平坦解中加回支撑大小整除 3 的条件恰好留下稳定子态。
- `QutritAudit.lean` 检查实际证明依赖，另用标准四基实例核查集合等式、计数和零概率标签。主证明不调用 v0.7 中带整除条件的三元刚性定理。
- 任意完备测量族的扩展仅适用于单 qutrit。多 qutrit 主定理仍使用标准有限域族。原命题后关于 Hesse SIC 和 Clifford 轨道的旁注没有作为新命题展开。S2.3 保持原状。
