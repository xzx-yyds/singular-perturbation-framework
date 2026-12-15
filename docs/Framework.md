# 方程如何进入框架 / Routing a problem

## 三步上手 / Three steps

1. **写清数据 / Specify the data.** 固定区域、时间模式、边界算子、方程系数及目标。比较或存在请求还可能需要导数数据、反应扇形界、屏障或迭代契约。Use the exact hypotheses of the requested theorem; the router does not infer them from informal equation syntax.
2. **选分支 / Choose a branch.** `M7Full.routeFramework` 组织一维与二维路由；`M8aRobinQL.routeM8a` 新增正定 Robin、拟线性和移动界面；`M8bCoupledRoots.routeM8b` 新增耦合、重根和相交根。Use `M8bRequest.ofM7Full` or `.ofM8a` to forward existing requests; both preserve the entire certificate, not just its status.
3. **解包证书 / Consume the certificate.** 用 `c.certified_proof` 将已证分支的状态转换为目标证明；用 `c.noSolution_disproof` 解包否证。See the concrete calls in [FrameworkRouting.lean](../examples/FrameworkRouting.lean) and inspect the target type in Lean before replacing the example data.

## 四态证书 / The four outcomes

| 结果 | 含义 | Meaning |
|---|---|---|
| `.certified` | 带有所请求命题的证明，前提须由输入满足。 | Carries a proof of the requested proposition under the supplied hypotheses. |
| `.missing` | 对该分支未构造所需结果或求解环节。 | The requested construction is unavailable; this says nothing about whether a solution exists. |
| `.inapplicable` | 输入不符合所选分支的适用条件。 | The chosen route does not apply; other routes may. |
| `.noSolution` | 带有对目标命题的严格否证。 | Carries a disproof of the exact target proposition. |

## 单折点 Dirichlet 障碍 / Single-corner Dirichlet barriers

`M8bRequest.scalarCornerBarrierExists` accepts separate interior split points for the lower and upper barriers. Provide continuous barriers, open-side derivatives and one-sided slopes, endpoint brackets, joint continuity on the closed band, and monotonicity of `s ↦ c * s - F x s` on each fiber. The certificate supplies a classical solution between the barriers.

[`M7a1D.elliptic_1d_drift_single_corner_barrier_exists`](../SingularPerturbation/Framework/OneDim/DriftCornerDirichlet.lean#L97) handles the drift case. It takes the one-sided upper slope bound for `F` on the band, and constructs the positive Liouville weight and screening constant internally.

## 固定界面内层 / Fixed-interface interior layers

[`M7a1D.Asymptotics.two_region_interior_layer_asymptotic_error`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L410) assumes strictly inward drifts, nonnegative reactions and `C¹` coefficient and source data on each closed side. Both bulk diffusion coefficients are `ε > 0`, and `κL, κR > 0` are independent interface flux weights. The two leading layers cancel the `1/ε` contribution to the weighted slope jump. One constant `C ≥ 0` bounds the error by `C ε` on both closed sides for every `ε > 0` and every solution with the prescribed fixed jump; no corresponding derivative estimate is asserted. [`two_region_interior_layer_asymptotic_error_on_Ioc`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L741) restricts the bound to `ε ∈ (0, ε₀]` without assuming `0 < ε₀`.

## 模块对照 / Module map

| 模块（前缀 `SingularPerturbation.Framework.`） | 内容 / Scope | 索引条目 |
|---|---|---:|
| [`OneDim.Core`](../SingularPerturbation/Framework/OneDim/Core.lean) | 区域、边界算子与导数数据 / Domains, boundary operators and derivative data | 385 |
| [`OneDim.ParabolicEngine`](../SingularPerturbation/Framework/OneDim/ParabolicEngine.lean) | 周期与有限时间窗的比较、夹逼和收缩 / Comparison, enclosure and contraction for periodic and finite-time problems | 84 |
| [`OneDim.ParabolicExistence`](../SingularPerturbation/Framework/OneDim/ParabolicExistence.lean) | 周期 Dirichlet 解与指数屏障 / Periodic Dirichlet solutions and exponential barriers | 108 |
| [`OneDim.CriticalNeumannEngine`](../SingularPerturbation/Framework/OneDim/CriticalNeumannEngine.lean) | 临界 Neumann 的均值障碍、有限模态与同均值衰减 / Mean obstruction, finite modes and equal-mean decay for critical Neumann problems | 28 |
| [`OneDim.DriftDirichlet`](../SingularPerturbation/Framework/OneDim/DriftDirichlet.lean) | 有漂移半线性存在、线性存在唯一及弱比较 / Semilinear drift existence, linear well-posedness and weak comparison | 7 |
| [`OneDim.DriftTransmission`](../SingularPerturbation/Framework/OneDim/DriftTransmission.lean) | 固定界面线性存在唯一 / Linear fixed-interface well-posedness | 25 |
| [`OneDim.TransmissionWeakComparison`](../SingularPerturbation/Framework/OneDim/TransmissionWeakComparison.lean) | 双区域线性弱通量比较与上下夹逼 / Two-region linear weak flux comparison and enclosure | 70 |
| [`OneDim.DriftCornerDirichlet`](../SingularPerturbation/Framework/OneDim/DriftCornerDirichlet.lean) | 有漂移的单折点 Dirichlet 障碍 / Drift Dirichlet existence with single-corner barriers | 3 |
| [`OneDim.BoundaryLayerTools`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean) | 双区域固定界面内层与一致 O(ε) 误差 / Fixed-interface interior layers and uniform O(ε) error | 43 |
| [`OneDim.PartitionWall`](../SingularPerturbation/Framework/OneDim/PartitionWall.lean) | 严格有限网格、闭格粘贴连续性与指数折角扰动墙 / Strict finite grids, closed-cell continuity pasting and exponential hinge walls | 39 |
| [`OneDim.PiecewiseComparison`](../SingularPerturbation/Framework/OneDim/PiecewiseComparison.lean) | 双区域有限分段弱通量比较原理 / Two-region finite-partition weak flux comparison | 55 |
| [`OneDim.PiecewiseOuterSegments`](../SingularPerturbation/Framework/OneDim/PiecewiseOuterSegments.lean) | 分段 C¹ 源积分因子外解的闭侧正则性与一致曲率界 / Closed-side regularity and uniform curvature bounds for integrating-factor outer solutions over piecewise C¹ sources | 17 |
| [`OneDim.GeneralTransmission`](../SingularPerturbation/Framework/OneDim/GeneralTransmission.lean) | 变漂移非单位固定权分段 C¹ 源双区域传输存在唯一与一致 O(ε) 误差 / Existence, uniqueness and uniform O(ε) error for variable-drift, fixed-weight, piecewise-C¹-source transmission problems | 82 |
| [`OneDim.CompositeJetDifference`](../SingularPerturbation/Framework/OneDim/CompositeJetDifference.lean) | 三阶复合函数差的多项式增长与指数衰减一致估计 / Uniform third-order composite jet difference estimate preserving exponential decay | 13 |
| [`TwoDim.Core`](../SingularPerturbation/Framework/TwoDim/Core.lean) | 条带、圆环、闭曲线及二维边界数据 / Strips, annuli, closed curves and 2D boundary data | 411 |
| [`TwoDim.Comparison`](../SingularPerturbation/Framework/TwoDim/Comparison.lean) | 椭圆和抛物比较、传输比较及指数收缩 / Elliptic and parabolic comparison, transmission comparison and exponential contraction | 93 |
| [`TwoDim.Coordinates`](../SingularPerturbation/Framework/TwoDim/Coordinates.lean) | 极坐标与管状坐标的拉回和几何系数 / Polar and tubular pullbacks and geometric coefficients | 58 |
| [`TwoDim.ExistenceContract`](../SingularPerturbation/Framework/TwoDim/ExistenceContract.lean) | 条带分离模态、非零非齐次构造及条件存在 / Separable strip modes, nonzero inhomogeneous constructions and conditional existence | 220 |
| [`TwoDim.StripFourierSeries`](../SingularPerturbation/Framework/TwoDim/StripFourierSeries.lean) | 二维 2π-周期条带无穷余弦与正弦模态级数存在唯一性 / Infinite cosine/sine Fourier modal existence and uniqueness on a 2π-periodic strip | 93 |
| [`TwoDim.StripCompositeAsymptotics`](../SingularPerturbation/Framework/TwoDim/StripCompositeAsymptotics.lean) | 周期条带 Dirichlet 扰动比较与全正参数显式 O(ε²) 复合渐近误差 / Periodic strip Dirichlet perturbation error and all-positive-parameter explicit O(ε²) composite error | 77 |
| [`TwoDim.StripPolyAsymptotics`](../SingularPerturbation/Framework/TwoDim/StripPolyAsymptotics.lean) | 多项式衰减（p > 3）二维周期条带一般复合渐近 O(ε²) 误差 / Polynomial Fourier decay (p > 3) and general uniform O(ε²) composite asymptotics | 109 |
| [`TwoDim.AdvectiveStripSeries`](../SingularPerturbation/Framework/TwoDim/AdvectiveStripSeries.lean) | 含对流二维周期带比较原理与多项式衰减模态级数存在唯一性 / Advective strip comparison and polynomial-decay modal Fourier existence and uniqueness | 88 |
| [`TwoDim.AsymmetricStripLayers`](../SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean) | 含对流二维周期带平衡双侧非对称层、强对流单侧流出层与积分因子外解 / Asymmetric boundary layers for balanced and strong advection with integrating-factor outer transport | 293 |
| [`TwoDim.AnnulusFourierSeries`](../SingularPerturbation/Framework/TwoDim/AnnulusFourierSeries.lean) | 含径向对流二维圆环极/直角坐标桥、比较原理与多项式衰减模态级数存在唯一性 / Polar annulus Cartesian residual bridge, comparison bounds and polynomial-decay Fourier modal existence and uniqueness | 152 |
| [`TwoDim.AnnulusAsymmetricLayers`](../SingularPerturbation/Framework/TwoDim/AnnulusAsymmetricLayers.lean) | 含径向变漂移二维圆环平衡双侧非对称边界层与强对流单侧流出层一致误差 / Asymmetric boundary layers for balanced and strong radial advection on an annulus with uniform error bounds | 254 |
| [`TwoDim.NonlinearComparison`](../SingularPerturbation/Framework/TwoDim/NonlinearComparison.lean) | 二维周期条带半线性比较/唯一性/强单调误差界及仅用障碍梯度的拟线性上下夹逼 / Semilinear strip comparison, uniqueness, strong monotonicity error bounds, and barrier-gradient quasilinear sandwiching | 27 |
| [`TwoDim.WeightedFourierAlgebra`](../SingularPerturbation/Framework/TwoDim/WeightedFourierAlgebra.lean) | 加权 `ℓ¹` Fourier Banach 代数 `Wq`、关于 `ν > 0` 一致的线性逆与半线性经典真解存在唯一性 / Weighted `ℓ¹` Fourier Banach algebra `Wq`, `ν`-uniform linear inverse, and classical semilinear strip existence and uniqueness | 245 |
| [`TwoDim.NonlinearAsymmetricLayers`](../SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean) | 二维非线性 RDA 平衡双侧非对称层、强对流单侧流出层真解一致误差及拟线性条件屏障定理 / Nonlinear asymmetric boundary layers (balanced `O(ε)/O(ε²)`, strong outflow `O(ε)`, and conditional quasilinear barrier error) | 295 |
| [`TwoDim.AnnulusNonlinearEngine`](../SingularPerturbation/Framework/TwoDim/AnnulusNonlinearEngine.lean) | 二维圆环极坐标非线性比较/拟线性屏障夹逼、极直角坐标语义桥及加权 `ℓ¹` Fourier 半线性经典真解存在唯一性 / Polar annulus nonlinear comparison/barrier sandwich, polar/Cartesian bridge, and weighted Fourier semilinear existence and uniqueness | 89 |
| [`TwoDim.AnnulusNonlinearLayers`](../SingularPerturbation/Framework/TwoDim/AnnulusNonlinearLayers.lean) | 二维圆环非线性 RDA 平衡双侧层、强径向流出层真解一致误差与拟线性条件屏障定理 / Annulus nonlinear asymmetric layers (balanced `O(ε)/O(ε²)`, strong radial outflow `O(ε)`, and conditional quasilinear barrier error) | 386 |
| [`SpectralControl.Core`](../SingularPerturbation/Framework/SpectralControl/Core.lean) | 固定参数和一致衰减的定义、边界控制角色 / Definitions of fixed-parameter and uniform decay and boundary-control roles | 133 |
| [`SpectralControl.SpectralStability`](../SingularPerturbation/Framework/SpectralControl/SpectralStability.lean) | 负特征模谱逃逸、障碍衰减与抽象谱条件 / Negative-eigenmode escape, barrier decay and abstract spectral conditions | 182 |
| [`SpectralControl.BoundaryControl`](../SingularPerturbation/Framework/SpectralControl/BoundaryControl.lean) | 给定界面值反演、扰动误差与条件跟踪 / Inverse control for a prescribed interface value, error bounds and conditional tracking | 7 |
| [`SpectralControl.GradientEnergyL1`](../SingularPerturbation/Framework/SpectralControl/GradientEnergyL1.lean) | 层剖面梯度能量、通量下的 L¹ 收缩与 L² 衰减 / Layer gradient energy, flux-based L¹ contraction and L² decay | 35 |
| [`Router.Catalog`](../SingularPerturbation/Framework/Router/Catalog.lean) | 请求目标、证书、缺口分类及适用性 / Request goals, certificates, missing constructions and applicability | 224 |
| [`Router.Router1D`](../SingularPerturbation/Framework/Router/Router1D.lean) | 一维比较、存在、谱稳定和边界控制路由 / Routes for 1D comparison, existence, stability and boundary control | 215 |
| [`Router.Router2D`](../SingularPerturbation/Framework/Router/Router2D.lean) | 二维分支、存在层级及统一入口 / 2D branches, existence levels and unified entry point | 165 |
| [`Quasilinear.Core`](../SingularPerturbation/Framework/Quasilinear/Core.lean) | 拟线性算子、分区导数数据与移动界面坐标 / Quasilinear operators, piecewise derivative data and moving-interface coordinates | 226 |
| [`Quasilinear.Interface`](../SingularPerturbation/Framework/Quasilinear/Interface.lean) | 拟线性比较及移动界面上的传输与收缩 / Quasilinear comparison, moving-interface transmission and contraction | 65 |
| [`Quasilinear.RobinPeriodicExistence`](../SingularPerturbation/Framework/Quasilinear/RobinPeriodicExistence.lean) | 正定 Robin 的周期存在、区间拉回及拟线性小扰动 / Positive Robin periodic existence, interval transport and small quasilinear perturbations | 232 |
| [`Router.M8aExtension`](../SingularPerturbation/Framework/Router/M8aExtension.lean) | 正定 Robin、拟线性与移动界面的证书路由 / Certificate routing for positive Robin, quasilinear and moving-interface problems | 141 |
| [`CoupledRoots.Core`](../SingularPerturbation/Framework/CoupledRoots/Core.lean) | 耦合问题语义、交叉符号及乘积序 / Coupled problem semantics, cross-signs and product orders | 292 |
| [`CoupledRoots.ScalarCornerDirichlet`](../SingularPerturbation/Framework/CoupledRoots/ScalarCornerDirichlet.lean) | 单折点障碍的标量 Dirichlet 比较与存在 / Scalar Dirichlet comparison and existence with single-corner barriers | 26 |
| [`CoupledRoots.CoupledSystems`](../SingularPerturbation/Framework/CoupledRoots/CoupledSystems.lean) | 耦合椭圆比较、存在与重合；耦合抛物收缩 / Coupled elliptic comparison, existence and coincidence; parabolic contraction | 135 |
| [`CoupledRoots.MultipleRootsExchange`](../SingularPerturbation/Framework/CoupledRoots/MultipleRootsExchange.lean) | 重根幂律层、相交根正则化及 Cauchy 选枝 / Multiple-root power layers, crossing regularization and Cauchy branch selection | 89 |
| [`Router.M8bExtension`](../SingularPerturbation/Framework/Router/M8bExtension.lean) | 耦合系统、重根和相交根的证书路由与兼容入口 / Certificate routing for coupled systems and root problems with compatible entry points | 318 |

入口文件 [`SingularPerturbation.Framework`](../SingularPerturbation/Framework.lean) 仅聚合上述 46 个模块，不定义任何常量。The listed counts are the number of unique public qualified names owned by each module; generated public declarations are included.

## 示例能确认什么 / What the examples establish

- **二维圆环非线性 RDA 非对称边界层、极/直角坐标桥与拟线性屏障：** [非线性圆环示例](../examples/NonlinearAnnulusAsymptotics.lean)在固定圆环 `[1, 2]`（`q = 2`）上对零自由外参的平衡非线性 Bernoulli 层（`λ_in = 1/2, λ_out = 2`）、强径向流出层（`a = 3/2`, `N(z) = z³/2`）、拟线性流出屏障例及非零值 `15/4` 极/直角坐标桥例进行闭合验证，并包含四组硬标准负测（5 条定理：线性化指数层产生 `O(1)` 残量障碍、平坦外解曲率产生 `Ω(ε)` 障碍、错误外解 `-1` 在强径向流出同一真解上证伪 `O(ε)` 逼近、真正椭圆 `ν = 1` 与径向漂移 `1/r` 下的非单调反应构造两不同经典解并拒止 `StrictMono`、违反占优裕度拒止小 `ε` 参数情形）。Note that Theorems I/II (`annulus_nonlinear_balanced_allPositive`, `annulus_nonlinear_balanced_smallEpsilon`, `annulus_nonlinear_strong_outflow_uniform_error`) prove unconditional annulus classical true-solution existence and uniqueness via `annulus_semilinear_exists_unique_poly`, whereas Theorem III (`annulus_quasilinear_outflow_barrier_error`) is a conditional barrier error theorem for a given classical solution `AnnulusNonlinearSolution` without imposing prior gradient bounds on the unknown solution.

- **二维非线性 RDA 非对称边界层与拟线性屏障：** [非线性条带示例](../examples/NonlinearStripAsymptotics.lean)在单位周期带（`q = 2`）上对零自由外参的平衡非线性 Bernoulli 层（`λ = 1/2, 2`, `μ = 1/10`）、强对流单侧流出层（`c = 1`, `a = 3/2`, `N(z) = z³/2`）与拟线性流出屏障例进行闭合验证，并包含四项硬标准负测（线性化指数层产生 `O(1)` 残量障碍、错误外解 `-1` 在强对流同一真解上证伪 `O(ε)` 逼近、非单调反应给出两不同经典解并拒止单调前提、违反占优裕度拒止参数情形）。Note that Theorems I/II (`nonlinear_balanced_allPositive`, `nonlinear_balanced_smallEpsilon`, `nonlinear_strong_outflow_uniform_error`) prove unconditional 2D classical true-solution existence and uniqueness via `semilinear_strip_exists_unique_poly`, whereas Theorem III (`quasilinear_outflow_barrier_error`) is a conditional barrier error theorem for a given classical solution `NonlinearStripSolution` without imposing prior gradient bounds on the unknown solution.

- **二维圆环非对称边界层与极/直角坐标桥：** [圆环示例](../examples/AnnulusAsymptotics.lean)核对一般圆环 `[1, 2]` 上平衡径向变漂移双侧非对称层（`O(ε) / O(ε²)`，配 `p = 4` `PolyDecay`）、强正径向漂移外圆流出层（`O(ε)`）、极/直角坐标残量桥接例，以及五项反证（`polyCoeff` 非几何衰减、平面层曲率 `O(ε)` 障碍、错误对称衰减率 `O(1)` 残量、无对流近似在强对流真解上失效、`aᵣ = -2` 被 `AnnulusStrongData` 拒止但由同缩放极坐标级数求解）。Note that balanced/strong uniform error theorems require `C¹` radial drift `aᵣ`, `c > 0`, `PolyDecay` (`p > 3`) recovery, and (in the strong regime) `aᵣ ≥ a₀ > 0` plus a matching outer transport solution.

- **多项式衰减与对流条带：** [条带示例](../examples/AdvectiveStripAsymptotics.lean)核对原基准与第二组数据的一般 `O(ε²)` 回归、非几何 `p=4` 算例、`p=3` 阈值否证，以及平衡对流双侧非对称层（`O(ε²)` / `O(ε)`）与强对流单侧流出层（`O(ε)`，含 `transportOuter` 自动构造）和相应内点/中点/负漂移反证。Note that `StripSeries.solve` requires `Raw`/`Recovers` series hypotheses and `StripAsymptotics.allPositive` builds explicit `V`/`C(c)` for the benchmark `(f, g, 0)`; the general transferable tools are `strip_elliptic_dirichlet_error_bound`, `StripPolyAsymptotics`, `AdvectiveStripSeries`, and `AsymmetricStripLayers`.

- **单折点障碍：** [路由示例](../examples/FrameworkRouting.lean)构造 `M8bRequest.scalarCornerBarrierExists` 请求并核对经典解存在证书。

- **固定界面：** [跳跃回归](../examples/DriftTransmission.lean)调用双区间存在唯一性，在单位区间中点、单位跳跃及零外端值下，由闭侧唯一性得到两侧界面值均为 `−1/4`。

- **折角乘权和内层：** [渐近回归](../examples/DriftCornerAsymptotics.lean)核对折点弱斜率不等式乘正权后保持；在通量权重不同、固定跳跃和外解迹差均非零的情形下，分别核对全正 `ε` 主入口与任意 `ε₀` 的区间特化。

- **一维：** 比较请求从给定导数数据和严格跨越条件推出顺序。临界 Neumann 常数正源有非零周期均值，返回带反证的 `.noSolution`。无正定性的 Robin 请求返回 `.missing`，两者不能混同。
- **二维：** 逐点核对极坐标 Laplacian 拉回。存在路由区分四个层级：分离显式解、非零非齐次构造、给定线性求解与迭代契约、一般闭曲线求解尚未构造。几何变换和比较原理本身不蕴含一般曲线界面的 PDE 存在性。
- **谱与控制：** 正弦模态达到逃逸阈值；在给定界面和界面值下反解标量匹配条件。范例也计算指数边界层的梯度能量，并使用零通量模型验证 L¹ 收缩。一般非线性逆问题、自由前沿自动定位不在此范围。
- **Robin 与拟线性：** `[1,3]` 两端严格正 Robin 的周期请求从基础路由的 `.missing` 转为扩展路由的 `.certified`。拟线性比较依赖有效反应差符号；移动界面触壁不满足内部净距条件。已给定位移与所需正则性不等同于由原方程求出界面。
- **耦合与根：** `NN` 与 `NP` 指交叉反应符号；示例解包非零 Dirichlet 迹的 `NN`、`NP` 椭圆结论，并核对耦合抛物指数收缩。耦合抛物比较限 Dirichlet 或严格正 Robin；衰减还要求相应行间隔条件。`m = 2` 的边值问题和幂律层不同于 `A1` 横截相交根的正则化及屏障内 Cauchy 选枝；选枝不覆盖任意初值或任意解。

The examples check specific requests and their returned proofs. They are neither a numerical solver nor evidence for general curved-interface PDE existence, automatic free-front location, or a general nonlinear inverse problem.

## 检索与复核 / Search and verification

```sh
python3 -B tools/find.py --exact M7Full.routeFramework
python3 -B tools/find.py --module CoupledRoots.CoupledSystems
python3 -B tools/find.py '拟线性' 'Robin'
lake --offline env lean -DwarningAsError=true examples/FrameworkRouting.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/AdvectiveStripAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/AnnulusAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/NonlinearStripAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/NonlinearAnnulusAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false checks/FrameworkAxioms.lean
```
