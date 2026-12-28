# 稳定子平坦性验证进度

时间均为北京时间。各次构建按实际通过顺序记录。项目版本由 lean-toolchain 和 lake-manifest.json 锁定。

## 12 月 14 日 22:49　复现 v0.3

- 通过 `lake build`，2411 项，见 `logs/v0.3-build.log`。源文件来自原始 ZIP，Lean 4.26.0，Mathlib 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67。
- 基线止于 BornSpectrum.lean 的 reshuffle_factors_of_rational_born 和 ReshuffleNorm.lean 的 reshuffle_normSq。另已通过 `lake build StabilizerFlatness.WeylBasic`，新增 WeylBasic.lean 的 phaseValue_injective、phaseValue_normSq、phaseValue_conj，定义了 EigenAt、expectation 和 IsStabilizer。
- 首个缺口为 Parseval.lean 的 centered_parseval。尚缺两路搬运、取等与稳定子结构、反向重叠及从一般辛 spread 到联合本征基覆盖的桥接。
- 下一步先完成 centered_parseval 和用于重叠的 centered_cross。已核对 12 月 14 日 TeX 的 sm:odd-rational-rigidity 与 SM.pdf。

## 12 月 14 日 22:51　Parseval、两路搬运与本征值

- 单模块 `lake build StabilizerFlatness.Parseval` 通过。Parseval.lean 新增 centered_cross、centered_parseval，后者对未归一化的向量也保留精确的范数因子。
- 接着 `lake build` 通过，2418 项。Transport.lean 新增 transport_expectation、expectation_conjugate_ket、transport_two_arms、transport_normSq。Bound.lean 新增 expectation_of_eigen、expectation_residual、expectation_bound、eigen_of_unit。
- EigenAlgebra.lean 新增 eigen_zero、eigen_unique、eigen_isotropic、eigen_add。Exponent.lean 新增 eigen_phase、eigen_exponent。Convention.lean 新增 eigen_exists_centered_iff、isStabilizer_centered_iff。
- 当前缺口为把两路乘积的总和与 Parseval 合并，调用 purity_product_binary，再从二值谱构造拉格朗日子空间。反向重叠与测量桥接也待整合。下一步在 Structure.lean 证明谱支撑与联合本征空间的关系。

## 12 月 14 日 22:52　稳定子结构与线性维数

- `lake build` 通过，2425 项。Structure.lean 的 eigenLabels、stabilizer_of_binary 已从二值谱推出稳定子结构，spectrum_on_block、stabilizer_spectrum 已证明稳定子谱在子群外为零。
- Lagrangian.lean 的 lagrangian_dimension_iff_card、lagrangian_card、isStabilizer_iff_lagrangian 已把子群大小与素域线性维数相接。Basis.lean 的 basis_norm、basis_resolution 从正交归一推出归一化与单位分解。
- 当前缺口为由秩一分解推出二值谱，还有任意 spread 的桥接与反向。下一步在 Rigidity.lean 合并两路搬运与纯度等号。

## 12 月 14 日 22:53　覆盖版正向与稳定子重叠

- `lake build` 先后通过 2427、2428 项。Rigidity.lean 的 factor_norms、binary_of_reshuffle、stabilizer_of_rational_cover 已把有理 Born 表接到稳定子结论。两个因子的尺度在求和后精确抵消。
- Overlap.lean 的 overlap_character、overlap_iff_trivial_intersection、stabilizer_overlap_value、stabilizer_overlap 已证明任意两个稳定子向量的重叠公式。SpreadCount.lean 的 spread_iff_count 给出两两仅交于零时的完备性计数。
- 尚缺从任意给定的正交归一联合本征基族构造 WeylEigenbasisCover，并用同一组测量向量陈述主定理。下一步在 MUB.lean 证明完备互无偏条件与 spread 分割等价，构造覆盖。

## 12 月 14 日 22:55　任意完备 stabilizer MUB 的桥接

- `lake build` 通过，2429 项。MUB.lean 新增 bornProbability_coe、rational_born_iff、exists_half、StabilizerBases.centered_joint、outcome_stabilizer、unbiased_iff、complete_iff_spread、covers、toCover、toCover_preserves_data。
- 测量条件只用正交归一、某个拉格朗日子空间的联合本征向量，以及基的数量与两两互无偏。等价的 spread 条件直接分割所有非零标签。覆盖的 block 与 basis 分别由定义相等保留。
- 剩余工作为合并双向推导，给出使用标准本原单位根和实数 Born 概率的 S2.13。另将从联合本征向量显式构造包含它的正交归一联合本征基，核对稳定子态的两种表述。

## 12 月 14 日 22:56　S2.13 的联合本征向量表述

- `lake build` 通过，2430 项。Rationality.lean 的 rational_of_stabilizer、rational_iff_stabilizer_of_spread、rational_iff_lagrangian 已合并双向证明，公理检查均仅列出 propext、Classical.choice、Quot.sound。primeRoot_primitive 处理稿件指定的复指数。
- 这一版本的稳定子结论是任意拉格朗日子空间上的联合本征向量。Reps.lean 的 exists_representatives 已单独编译。下一步证明这种联合本征向量实际属于某个正交归一稳定子基，并以该表述给出 proposition_S2_13，最后进行干净重建与审计。

## 12 月 14 日 22:58　S2.13 的稳定子基表述

- `lake build` 通过，2433 项。PropositionS213.lean 新增 stabilizerState_iff_joint、proposition_S2_13_of_spread 和主定理 proposition_S2_13。三个公理检查仅列出 propext、Classical.choice、Quot.sound。
- Reps.lean 的 exists_representatives 与 Orbit.lean 的 displace_zero、displace_eigen、displace_overlap、displace_ortho、displace_norm 给出包含输入态的联合本征基，输入态在零指标处原样出现。
- 证明无待补 statement。正在用独立目录、按清单全新检出的依赖和官方 Mathlib 缓存核验可重建性，之后核对源码、构建日志、公理和对照表。

## 12 月 14 日 23:00　独立重建与全项目审计

- 从空目录使用清单重新检出 9 个依赖，解包 Mathlib 官方缓存。项目自身没有预存编译文件。核对通过的命令依次为 `python3 scripts/fetch-pinned.py`、`bash scripts/cache.sh`、`lake build`、`lake env lean Audit.lean`。两份主日志为 BUILD.log 和 AXIOMS.log。
- 2433 项构建完成，无警告和错误。Audit.lean 输出两条主定理的完整类型及公理依赖，另检查项目 28 个模块的全部 231 项声明，包括私有辅助声明。只出现 propext、Classical.choice、Quot.sound。9 个原有 Lean 子模块与 v0.3 逐字节相同。
- S2.13 已完成，没有待证的 statement。交付源码、锁定清单、构建及公理日志、TeX 对照表。未推送到远程仓库。

# v0.5 · 正文平坦性与二元 Lemma S2.7

## 12 月 14 日 23:15　v0.4 基线、平坦性及模约化

- 核对 v0.4 的 SHA256SUMS。补取 Mathlib 高斯整数模块期间，一次并发的基线构建中断。缓存解包完成后重新执行 `lake build`，2433 项通过，见 logs/v0.4-build.log。
- 新的 `lake build` 通过 2438 项。Flatness.lean 新增 IsFlat.rational、sum_bornProbability、flatness_of_stabilizer、flatness_iff_stabilizer_of_spread、flatness_iff_stabilizer，未加支撑大小条件。
- BinaryBasic.lean 定义高斯整数、格和图向量。GaussianResidue.lean 的 residue_apply、residue_eq_zero_iff、residue_surjective、diag_residue、offdiag_residue 已验证约化及配对元素的余数。另已单独编译 PairingIntegral.lean 的 pairing_integral。
- 当前缺口为将配对值组装成矩阵，证明约化后自逆，再把模生成提升到整个格。同时准备图向量的格成员资格、两两重叠、单基傅里叶反演和一般 spread 的图表示。

## 12 月 14 日 23:17　配对矩阵、图向量与非退化性

- `lake build` 通过，2445 项。PairMatrix.lean 的 pairing_spec、reduce_pairMatrix、allOnes_square、identity_add_allOnes_square、independent_mod_eta 依次给出整除等式、模约化、全一矩阵平方为零、约化矩阵自逆及模格线性无关。
- Lattice.lean 的 graph_mem、Walsh.lean 的 graph_orthogonal 和 graph_fourier_span、Polarization.lean 的 graph_add、GraphOverlap.lean 的 graph_overlap 分别处理格成员资格、单基正交与反演、二次相位极化和异基重叠。GraphSpread.lean 的 graph_iff、symmetric、disjoint、count 从任意解码后辛 spread 构造这些矩阵。Decode.lean 的 decode_block 已单独编译。
- 尚缺将模格无关变成模格生成、逐次提升与最后消去余项。下一步给出系数矩阵的模逆，在格中构造每一步的余项。

## 12 月 14 日 23:18　模格生成

- `lake build` 通过，2449 项。ModularSpan.lean 的 coefficient_right_inverse 由配对矩阵分解构造约化系数矩阵的右逆，lift_coefficients 将每个有限域系数提回高斯整数，span_mod_eta 得到原格等于所选向量所在子模与原格的首阶倍数之和。
- MonomialBasis.lean 的 monomial_independent、lattice_iff_coeff_dvd 核对格的直和及多线性系数定义。Decode.lean 的 spread_iff_nonvertical、decode_block 保留原非计算类。GraphEigen.lean 的 normalizedGraph_orthonormal、normalizedGraph_eigen 从坐标公式验证归一化图基的物理含义。
- 剩余缺口是对模格生成等式作有限次迭代，用单个图基生成的整倍数消去最后的余项，并把结论专门化到任意解码后的辛 spread。

## 12 月 14 日 23:19　有限提升

- `lake build StabilizerFlatness.Lifting` 通过，1457 项。Lifting.lean 的 lift_remainder、lift_all_powers 对任意非负整数次幂给出格内余项。graph_absorbs_remainder 和 lift_from_one_basis 用傅里叶反演消去两倍粒子数次提升后的余项。
- 剩余工作是对同一任意辛 spread 中的图向量证明所有前提并合并成 S2.7，给出原文使用的全体生成元和更少生成元的版本。

## 12 月 14 日 23:20　Lemma S2.7 合并通过

- `lake build` 通过，2451 项。LemmaS27.lean 新增 DecodedSpread.selected_reduction、selected_involution、selected_independent、selected_span_mod_eta、one_basis_and_representatives、generation 及主定理 Binary.lemma_S2_7。所有列出的公理依赖均为三项标准公理。
- 主定理从含指定计算类的任意二元辛 spread 出发，结论是全体未归一化图向量在高斯整数上恰好生成原格。还证明了任选一个完整图基，再从其余每个图基各任选一个向量就已足够。
- S2.7 与奇素数平坦性均已闭合。下一步核对主定理量词、精简生成集的规模，执行干净构建与公理审计。

## 12 月 14 日 23:21　精简生成集

- `lake build` 通过，2452 项。SparseGeneration.lean 的 chosenIndices、mem_chosenIndices、DecodedSpread.sparse_generation 定义并验证了具体选取方式。令 n 为正的量子比特数，q 为 2 的 n 次幂，所选指标恰有 2q−1 个，生成整个格。不主张最少。
- 新增主定理均已编译。下一步在全新项目目录按清单恢复依赖后运行构建和全声明公理检查。

## 12 月 14 日 23:23　v0.5 独立重建与公理检查

- 重新检出锁定的全部 9 个依赖，使用官方 Mathlib 缓存，在没有项目编译产物的新目录中执行 `lake build`，2452 项全部通过，无警告、无错误。随后 `lake env lean Audit.lean` 通过。BUILD.log 和 AXIOMS.log 是该目录的原始输出。
- 45 个项目模块的全部 452 项声明（含私有与自动生成的声明）仅依赖 propext、Classical.choice、Quot.sound。主定理 flatness_iff_stabilizer、Binary.lemma_S2_7 及 Binary.DecodedSpread.sparse_generation 的完整类型已导出。v0.4 的 27 个 Lean 子模块逐字节未改。
- 本轮没有待补的证明。S2.7 的起点是指定成员已成为计算类。独立构造 Clifford 解码器、S2.5 的完整配对判据、二元刚性定理和特征 3 尚未纳入本版。未推送到远程仓库。

## 12 月 14 日 23:28　复现 v0.5，开启二元刚性

- SHA256SUMS 全部通过，`lake build` 成功，2452 项，见 `logs/v0.5-build.log`。沿用 Lean 4.26.0 与已锁定 Mathlib。
- 基线止于 LemmaS27.lean 的 lemma_S2_7，尚未添加本轮定理。
- 待证任意测量族的解码、格的完全配对判据、满支撑基、规范相位、平移下降和支撑比较。先处理任意基的本征向量匹配与二元重叠公式，同时开展格上的证明。

## 12 月 14 日 23:31　二元重叠、配对判据、图解码器

- `lake build` 成功，2458 项。BinaryOverlap.lean 的 uncentered_cross、binary_overlap、binary_spread、binary_flat_of_stabilizer 给出二元重叠、完备测量到 spread 的桥接及稳定子推出平坦性。
- PairCriterion.lean 的 pairing_criterion 证明高斯整数向量的双向配对判据。GraphDecoder.lean 的 decG_mem、decInvG_mem、decInvG_decG、decG_decInvG、decG_inner 证明图解码器及其逆保持格且保持内积。
- BinaryLiftBasic.lean 定义 supportCount，BinaryLiftReconstruction.lean 的 graph_reconstruct_offdiag、graph_reconstruct_offdiag_G 给出非对角重建。TranslationBasic.lean 有 xlate_mem 和 Translation.canonical_sign。
- 尚需原始测量到图坐标的桥接、S2.8 至 S2.11 及支撑比较。下一步证明同一拉格朗日子空间的两套基只差重标记和相位，并接入解码与下降。

## 12 月 14 日 23:33　任意基解码、规范相位和支撑比较

- `lake build` 成功，2473 项。BinaryFrameGeometry/Weyl/Orbit/Unitary.lean 和 BinaryFrame.lean 的 chart_exists、adapted_exists、covariance、exists_vertical_frame 已构造任意指定成员的 Clifford 坐标系。BinaryOverlap.lean 的 same_ray、match_outcomes 和 BinaryMeasurements.lean 的 vertical_born、decoded_born 给出逐结果匹配。
- BinaryLiftBasic/Coordinates.lean 的 supportCount_mul、lift_eta_primitive 已构造去除公共分歧因子的代表。Canonical.lean 的 canonicalize、RealLattice.lean 的 real_lattice 已证明 S2.9 与实部入格。
- TranslationDecode/Half.lean 的 dec_xlate、translation_easy、translation_half 完成两类整除。LatticeDescent.lean 的 graph_descent、lattice_descent_single 用 S2.7 将逐坐标整除转为格下降。SupportCompareSelector/Uniform.lean 与 SupportCompare.lean 的 affine_selector、uniform_affine、support_compare 已证明支撑大小的整除关系。
- 尚缺将最大支撑二进赋值的基接到 S2.8、S2.10 的实符号置换、规范相位变换对原 spread 的作用，以及碰撞等式后的总装。下一步处理对称矩阵平移并整合 S2.11。

## 12 月 14 日 23:35　S2.9 至 S2.11 已接通，完成支撑相等

- `lake build` 成功，2483 项。TranslationFull.lean 的 translation_reality 与 translation_full、Translation.lean 的 translation_trichotomy、DecodedCases.lean 的 decoded_cases、LemmaS211.lean 的 lemma_S2_11 已完成从规范相位到平移差入格再到常量向量的同余。结论适用于所有平移。
- Shear.lean 的 shear_matrix、decG_shear 逐块传递任意 spread。GraphState.lean 的 graph_state 从带整体相位的图向量构造稳定子态。DecodedNorm.lean 证明 decoded_norm、decoded_dvd。BinaryCollision.lean 和 SupportEquality.lean 的 collision_sum、support_eq、support_dvd 已证明两个支撑逐基相同。BinaryLiftFinal.lean 的 canonical_constant 给出最后一步。
- 另通过 `lake build StabilizerFlatness.BinaryLift` 和 `lake build StabilizerFlatness.TranslationComplex`，分别验证 lemma_S2_8 及 exists_signed_decoder 的完整复矩阵形式。
- 剩余缺口是从任意输入选择基并把全部引理合并为无额外前提的双向主定理。下一步整合解码坐标中的证明，再还原原始测量。

## 12 月 14 日 23:38　任意完备二元 stabilizer MUB 的双向主定理

- `lake build` 通过 2489 项。PropositionS212.lean 的 binary_complete_iff_spread、proposition_S2_12 和 proposition_S2_12_of_spread 均只依赖 propext、Classical.choice、Quot.sound。
- DecodedRigidity.lean 的 canonical_rigidity、decoded_rigidity 已将 S2.8 至 S2.11、支撑比较与最终坐标判定合并，主定理自行选择使支撑大小的 2 进赋值最大的基。BinaryLiftValuation.lean 另给 lemma_S2_8_full 与 decoded_eta_threshold。GateLattice.lean 的 gate_word_lattice 证明门序列在复振幅空间中保持格。
- 目标主定理已无未证前提。下一步补齐与原稿逐式核对的门分解和复配对版本，再进行独立目录重建与全项目公理审计。

## 12 月 14 日 23:40　规范化与实符号置换的显式门序列

- `lake build` 通过 2493 项。GatePhase.lean 的 lemma_S2_9 给出实际相位门序列。DecoderCircuit.lean 的 lemma_S2_10 逐项证明同一组门对所有平移的共轭矩阵均为实符号置换。GateUnitary.lean 的 run_inner、run_born 证明门序列保持内积和 Born 概率。
- ComplexPairing.lean 的 complex_pairing_criterion 已将 S2.5 扩展至任意复向量。此前高斯整数版仍是主证明直接使用的版本。
- S2.12 已完成。附加核对还剩从单独一个任意稳定子基直接合成解码线路，随后进行全量干净重建。

## 12 月 14 日 23:41　单基 Clifford 线路合成

- `lake build` 通过 2498 项。CliffordDecoder.lean 的 lemma_S2_2、Decodes.on_basis 给出任意单个稳定子基的门序列、输出置换与相位、逆线路和双向矩阵元分母界。
- SwapLabel.lean、HadamardGeometry.lean 的 lagrangian_swap_induction 通过交换单比特标签严格减小垂直交的基数。HadamardCovariance.lean 的 hadamard_eigen 与 GateDyadic.lean 的 run_inverse、run_dyadic 实现相应操作及逆变换。
- 源码依赖闭包包含根模块和全部 90 个子模块。主定理和本轮辅助定理均无未证步骤。独立重建目录已按清单重新检出依赖，正在重编本项目所有源码并运行 Audit.lean。

## 12 月 14 日 23:45　独立重建与二元证明依赖检查

- 独立目录从锁定提交获取九项依赖并解包 Mathlib 缓存后，`lake build` 完成 2498 项。91 个项目模块均有新编译记录，零警告、零错误。
- 首轮 `lake env lean Audit.lean` 已检查 993 项声明。另加入 BinaryAudit.lean，`lake env lean BinaryAudit.lean` 已确认 lemma_S2_8 与 lemma_S2_11 各自调用 S2.7 的核心定理 DecodedSpread.generation，proposition_S2_12 同时使用这两步，并且不依赖 proposition_S2_13。
- 无数学缺口。下一步比对独立目录与工作目录中的审计输出，检查源码、锁定文件、日志和 ZIP 校验和。

## 12 月 14 日 23:46　v0.6.0 验收

- 最后通过的复现命令依次为 `python3 scripts/fetch-pinned.py`、`bash scripts/cache.sh`、`lake build`、`lake env lean Audit.lean`、`lake env lean BinaryAudit.lean`。两次公理审计和两次二元依赖检查的输出分别逐字节一致。
- 主定理在 PropositionS212.lean 中。proposition_S2_12 与 proposition_S2_12_of_spread 均只使用 propext、Classical.choice、Quot.sound。整个项目共 91 个模块，审计覆盖 993 项声明。构建记录见 BUILD.log，审计见 AXIOMS.log 与 BINARY.log。
- S2.9 至 S2.12 的本轮目标已全部完成，无待证 statement。公用格生成、规范相位、实符号置换、平移下降和支撑比较均由证明导出。S2.3 的独立命题由替代路线绕过，特征 3 及混合素数维保持未展开。核对入口见 S2.12-TeX-Lean.md。

## 12 月 14 日 23:54　复现 v0.6，启动特征 3 与混合维数

- `lake build` 通过 2498 项，基线见 `logs/v0.6-build.log`，继续使用原 Lean 4.26.0 与 Mathlib 锁定提交。已核对 TeX 第 2036–2730 行和分块引理。
- 本轮尚无新增通过的定理。缺口是从支撑整除到 Eisenstein 整除、从矩约束到二次相位、恢复原稳定子态、Strange 态回归与任意互素块拼接。
- 下一步固定标准有限域测量的定义，构造 Eisenstein 整数环上的模约化，同时独立核验分块所用的部分转置。

## 12 月 14 日 23:58　三元测量、Eisenstein 算术与满支撑基

- `lake build` 已通过 2508 项。TernaryBasic.lean 的 Good 逐基要求平坦与支撑整除。TernaryFrameFourier.lean 的 ket_orthonormal、decode_norm 和 TernaryLiftReconstruction.lean 的 reconstruct_offdiag、collision_sum、full_chart 给出完备测量的重建与满支撑基。
- Eisenstein.lean 的 red_zero_iff、pi_prime、pi_pow_dvd_iff、six_units 已从复数嵌入证明模约化、素性、范数整除等价与六个单位。TernarySums.lean 定义 W、Uniform、DiffBound。TernaryDigits.lean 和 TernaryPolyBasis/Sign.lean 给出数位引理、square_isolation 和 constant_sign。OddBridge.lean 放开了两个只需二可逆的引理，MixedBasic.lean 给出对偶重建的张量积。
- 第一处未接通的结论是 relative_units 与 measured_dvd。下一步把精确测量概率接到整除式，再将差分矩与二次相位、分块重建拼合。

## 12 月 15 日 00:00　Born 概率到 Eisenstein 整除式

- `lake build` 通过 2521 项。TernaryLift.lean 的 relative_units、relative_six、decode_w 和 TernaryLiftValuation.lean 的 measured_norm、measured_threshold、measured_dvd 从测量条件推出六个单位与两档整除。非零傅里叶和在支撑大小为三的 m 次幂时的整除阶恰为 2n−m，其中 n 为三元粒子数。
- TernaryMomentExtraction.lean 的 moment_extraction、moment_extraction_linear 与 TernaryMoment.lean 的 uniform_moment、enhanced_moment 给出矩约束。TernaryQuotients.lean 的 phase_bounds 与 TernaryPoly.lean 的 phase_weight_le_two、phase_quadratic 在矩条件下证明二次性。
- TernaryFrameBases.lean 的 standard_complete 构造完整测量族。Strange.lean 的 strange_comp_count 和 strange_finite_count 给出四基支撑均为 2。PrimeOverlap.lean 的 joint_overlap、projector，MixedSplit*.lean 的 split 与 MixedStats.lean 的 flat_prod_iff、count_prod 已编译。
- 尚需将任意满支撑基重新解码，证明同基差分整除并接通二次相位与稳定子结论。混合维数还需从具体测量证成对偶重建及合成分块结论。

## 12 月 15 日 00:05　完备测量与互素分块

- `lake build` 通过 2536 项。TernaryTrace.lean 的 trace_formula、standardEquiv 给出域迹与坐标。TernaryFrameGood/Eigen.lean 的 decode_good、decode_back 和 quadratic_stabilizer 验证换基与稳定子态，TernaryMeasurement.lean 的 good_iff 将判据对齐实际 Born 测量。
- PrimeSupport/Poly/Reconstruction.lean 的 stabilizer_full、projector_poly、recon 已给出满支撑基、投影算符的分圆表达式和重建式。PrimeData.lean 的 oneBlock_certified 覆盖非三元块，MixedCertified.lean 的 certified_prod 对互素分块闭合。
- 下一步用 constant_sign 将六个单位缩至三个，再接通同基差分与二次相位。混合维数仍需加入三元块、证明所有分块的一般结论并对齐整体联合本征态定义。

## 12 月 15 日 00:08　三次相位、同基差分与 Strange 回归

- `lake build` 通过 2539 项。TernarySigns.lean 的 full_phase、measured_difference 和 constant_bounds 已证明每个满支撑基的相对符号相同，固定斜率的傅里叶和之差多含一个素因子。证明分别覆盖满支撑和非满支撑的斜率。
- StrangeRegression.lean 的 strange_regression、strange_qutrit 在实际域迹测量上验证归一化、四个基中均平坦、支撑均为 2、逐基整除失败且非稳定子态。MixedWeyl.lean 定义分块 Weyl 作用及整体联合本征态。
- 尚需将相位商及其平方的矩消失接入主定理，再完成混合维数归纳。

## 12 月 15 日 00:09　§S3 标准有限域判据

- `lake build` 通过 2543 项。TernaryRigidity.lean 的 full_quadratic、full_stabilizer、good_stabilizer 及 ternary_rigidity、standard_ternary_rigidity 贯通整个三元证明。任意正粒子数，任意有限域线性坐标，使用实际域迹，双向等价。两条主定理只依赖 propext、Classical.choice 和 Quot.sound。
- PrimeJoint.lean 的 stabilizerState_iff_joint_all、isotropic_bound、joint_unique 对所有素数成立。MixedWeylProjection/Product.lean 的 tensor_split、tensor_laws、tensor_joint 连接整体联合本征态与局部稳定子态的张量积。
- 三元单块无缺口。混合维数还需证明任意有限个互素块的测量判据并核对矩阵对易。独立重建目录已取得锁定的九项依赖和 Mathlib 缓存。

## 12 月 15 日 00:11　全维数拼接与整体矩阵定义

- `lake build` 通过 2547 项。MixedPrime.lean、MixedSetup.lean 的 ternary_certified、Allowed.certified 只从素数块和互素维数归纳。MixedCommutation.lean 的 Physical.comm_iff 与 Physical.joint_iff 将逐块对易和本征条件对齐复矩阵乘法。
- MixedRigidity.lean 的 flat_split、joint_product、mixed_rigidity、mixed_flatness 已编译。总维数不限素因子个数。输入是整体的任意归一化态，推导时才分解。整体结论是存在大小等于维数的对易标签子群，态为所有对应矩阵的联合本征向量。两条主定理都只依赖三项常规公理。
- 用户指定的主判据和单三元粒子反例已无数学缺口。下一步扩充反例至每个含三元块的测试族，逐一审计证明依赖并在独立目录重建。

## 12 月 15 日 00:13　去掉整除条件的精确边界

- `lake build` 通过 2550 项。StrangeExtension.lean 的 strangeField_amplitude、strangeBlock_finite_probability、strangeBlock_finite_count 和 strangeBlock_magic 对任意正粒子数证明两点反例。
- MixedWitness.lean 的 Allowed.basis_joint、Allowed.full_example、Witness.left 和 Witness.right 在任意顺序的分块上传递反例。MixedStrange.lean 的 mixed_strange 对每个总维数可被 3 整除的允许测量族构造平坦非稳定子，至少一基支撑大小为总维数的三分之二。flatness_complete_iff 证明平坦性单独足以刻画所有纯稳定子态，当且仅当 3 不整除总维数。
- 全部数学目标已编译，主定理只用 propext、Classical.choice、Quot.sound。剩余工作为独立目录重建、检查声明与证明依赖、整理交付记录。

## 12 月 15 日 00:16　公理全覆盖与证明依赖

- 工作目录 `lake env lean Audit.lean` 已通过，138 个项目模块共 1841 项声明，包含私有辅助证明，公理集合仅 propext、Quot.sound、Classical.choice。`lake env lean BinaryAudit.lean` 保持通过。
- `lake env lean TernaryAudit.lean` 的第一版完整依赖检查已通过。混合维数主证明调用 proposition_S2_13_of_spread，已将脚本的预期入口从外层封装改成该实际调用。三元主证明不依赖二元或大素数刚性结论。
- 独立构建进行中。另增加从原始 Born 测试直接取出满支撑基、相对单位和整除阶的接口回归，避免调用者手动组合辅助定理。

## 12 月 15 日 00:19　原始测量到 Eisenstein 整除的独立定理

- `lake env lean TernaryAudit.lean` 通过。TernaryAudit.lean 的 Ternary.eisenstein_from_born 直接以原始归一化向量、每基平坦和支撑整除为输入。输出基、振幅、相对单位、两档整除、同基差分和非零和的精确整除阶。该额外定理只依赖三项常规公理。
- 脚本的 47 项正向依赖断言全部通过，且该定理不调用最终刚性结论，三元刚性不调用 S2.12 或 S2.13。
- 尚待干净构建完成后比对三份审计输出与文件校验和。无未证 statement。

## 12 月 15 日 00:20　独立目录构建成功

- 独立目录执行 `python3 scripts/fetch-pinned.py`、`bash scripts/cache.sh`、`lake build` 成功。Lean 4.26.0，九项依赖版本与清单吻合。重新编译 137 个项目子模块和根模块，共 2550 个构建任务。无警告、错误或项目模块的缓存重放。
- 相比上次通过的源码未增加定理。BUILD.log 已换为本次重建记录。后续命令为 `lake env lean Audit.lean`、`lake env lean BinaryAudit.lean` 与 `lake env lean TernaryAudit.lean`，将分别与工作目录的输出比对。

## 12 月 15 日 00:22　v0.7.0 验收

- 从干净目录运行 `python3 scripts/fetch-pinned.py`、`bash scripts/cache.sh` 后，`bash scripts/check.sh` 成功。最后四步依次为 `lake build`、`lake env lean Audit.lean`、`lake env lean BinaryAudit.lean`、`lake env lean TernaryAudit.lean`。三个审计日志与工作目录的结果逐字节相同。141 个 Lean 文件与重建目录中的副本一致。
- §S3 见 TernaryRigidity.lean 中的 ternary_rigidity。TernaryAudit.lean 另行检查 eisenstein_from_born。MixedRigidity.lean 证明 mixed_rigidity 和 mixed_flatness。MixedStrange.lean 给出 mixed_strange 和 flatness_complete_iff。主定理和反例均只用 propext、Classical.choice、Quot.sound。
- 本轮无待证 statement。三元块限标准有限域族，其他素数块为任意完备 stabilizer MUB。单三元粒子平坦态的全分类不在本轮范围内。见 S3-TeX-Lean.md 与 S3-short-proof.tex。未推送远端。

## 12 月 15 日 10:49　复现 v0.7，核查单 qutrit 分类

- 已验证 v0.7 交付 ZIP、包内校验清单和补充材料 TeX 的 SHA-256。锁定的 Lean 4.26.0、Mathlib 与九项依赖检出后，原根模块的 `lake build` 通过 2550 项，见 logs/v0.7-build.log。对应原文第 2102–2178 行，命题标签 sm:qutrit-classification。
- 新文件另行通过 `lake build StabilizerFlatness.QutritMatch` 和 `lake build StabilizerFlatness.QutritTable`。QutritRay.lean 定义 SameRay 和归一化向量的相位商。QutritCollision.lean 的 support_cases 给出支撑二分。QutritBasis/Match.lean 的 stabilizer_iff_basis、basis_distinct、match_basis 证明每个稳定子恰好是一个测量向量的射线，并匹配两套单 qutrit 测量。
- QutritOrbit/Zeros/Table.lean 的 translated_eq_displace、qutrit_phase、two_zeros、orbit_born、orbit_distinct 和 from_gaps 给出九个平移及两个零概率位置的唯一性。缺口为合成双向分类、在相位商中计数并验证互斥。S2.3 保持不动。

## 12 月 15 日 10:49　单 qutrit 的两个分支合入根模块

- 新增的七个模块合入后 `lake build` 通过 2557 项，无警告或错误。除上述定理外，QutritBasis.lean 的 singleton_basis 直接从恒等分解恢复单位模系数，QutritTable.lean 的 of_two_each 给出从四基支撑为 2 到 Strange 平移的推论。
- 当前可编译检查点尚未给出分类的统一入口和射线的总基数。下一步由 match_basis 传递逐基统计并在相位商上构造双射。

## 12 月 15 日 10:50　双向分类与支撑条件

- `lake build` 通过 2558 项。QutritClassification.lean 的 single_qutrit 与 standard_single_qutrit 已证明四基平坦当且仅当是稳定子或 Strange 的位移，后者允许整体相位。前者量化任意完备单 qutrit stabilizer MUB。两条定理只依赖 propext、Classical.choice 和 Quot.sound。
- two_each_iff、flat_magic_iff、support_test 分别刻画四基支撑均为 2 的态、平坦的非稳定子态和恢复整除测试后的等价条件。主分类无需支撑整除假设。
- 剩余工作为显式计数和独立重建，下一步在归一化射线集合上证明两个分支互斥，并构造全体解与两类标签不交并之间的双射。

## 12 月 15 日 10:52　相位商上的精确计数

- `lake build` 通过 2559 项。QutritCount.lean 的 basis_range、strange_range、branches_disjoint、enumerate_injective、flat_equiv 把所有平坦归一化射线与两类标签的不交并一一对应。stabilizer_count、strange_count、flat_count 分别给出 12、9、21。
- qutrit_classification 汇总集合等式、互斥性、三项基数和九个平移在每个基中均有两个正概率。该定理和 flat_equiv 均只使用 propext、Classical.choice 和 Quot.sound。
- 数学目标已无缺口。正在独立目录重新构建 146 个子模块和根模块。下一步核查分类的实际依赖、全项目公理及源码包。

## 12 月 15 日 10:53　分类的独立审计

- `lake env lean QutritAudit.lean` 通过。31 项正向依赖检查均通过。标准四基的分类实际使用二阶矩、支撑二分、两处零振幅确定相位、位移协变性和精确概率表。计数实际使用相位商、分支互斥与整体双射。
- 额外检查确认这条证明没有使用带整除条件的 ternary_rigidity、measured_dvd 或混合维数的 mixed_rigidity。另将射线分类直接实例化为标准四基，并核验两处零概率标签。
- 数学部分没有待证 statement。独立目录仍在重建，待核对全部日志并封装源码。

## 12 月 15 日 10:55　全项目公理审计与版本核对

- 工作目录 `lake env lean Audit.lean` 已通过。147 个项目模块共 1962 项声明，公理集合为 propext、Quot.sound 和 Classical.choice。单 qutrit 证明新增 9 个子模块，v0.7 的 137 个子模块逐字节未改动。
- 已核对重建目录与交付目录中所有 Lean 文件、脚本及版本清单相同，九项依赖提交与锁定一致。后续检查为独立目录的构建和四份审计输出，以及 ZIP 内文件的校验和。

## 12 月 15 日 10:55　v0.8 独立目录构建

- `python3 scripts/fetch-pinned.py`、`bash scripts/cache.sh`、`lake build` 均已在干净目录通过。2559 个任务，146 个项目子模块与根模块全部重新编译。无警告和错误。
- 源码与上一次通过的版本一致，分类与计数没有剩余数学缺口。下一步比对 AXIOMS.log、BINARY.log、TERNARY.log、QUTRIT.log 并进行打包自检。

## 12 月 15 日 10:57　v0.8.0 验收

- 最后通过的命令为 `python3 scripts/fetch-pinned.py`、`bash scripts/cache.sh`、`lake build`、`lake env lean Audit.lean`、`lake env lean BinaryAudit.lean`、`lake env lean TernaryAudit.lean`、`lake env lean QutritAudit.lean`。全项目与单 qutrit 审计各自两次输出逐字节一致，旧二元与三元审计日志和 v0.7 完全一致。
- 2559 个构建任务通过，零警告、零错误。147 个项目模块、1962 项声明，公理集合仅 propext、Classical.choice、Quot.sound。分类核对入口为 S3-Qutrit-TeX-Lean.md、QUTRIT.log 与 AXIOMS.log。
- 本轮目标全部完成，没有待证 statement。Qutrit.single_qutrit 和 Qutrit.standard_single_qutrit 给出向量版判据，Qutrit.qutrit_classification 给出互斥、完备、精确基数和每基支撑为 2。多 qutrit 的结论与 v0.7 相同。未增加 S2.3，未推送 GitHub。
