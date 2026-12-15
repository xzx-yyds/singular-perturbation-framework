# 奇异摄动通用框架

**Singular Perturbation Framework · Lean 4**

用于奇异摄动 ODE/PDE 的比较、存在性、稳定性与控制定理。可以按方程提交带条件证明的请求，也可以只导入某个专题的定理。

| 你要做什么？ | Start here |
|---|---|
| **已有方程，想知道需要哪些条件、能得到哪种证书。** | [路由指南 / Routing guide](docs/Framework.md) · [可编译示例 / Worked examples](examples/FrameworkRouting.lean) |
| **按专题查定理，或找一个已知声明。** | [三语目录 / Trilingual contents](docs/Contents.md) · [离线检索 / Local search](#search) |
| **在自己的 Lean 项目中使用，或离线复建。** | [Lake 依赖与验证 / Integration and verification](#lake) |

## 标量椭圆 Dirichlet 问题 / Scalar elliptic Dirichlet problems

| 方程与目标 / Equation and goal | Lean 入口 / Entry point |
|---|---|
| 无漂移半线性 `−νu″ + F(x,u) = 0`（含 Bratu 型），由有序光滑上下解求带内最小解和最大解 | [`M8bCoupledRoots.elliptic_1d_monotone_barrier_extremal`](SingularPerturbation/Framework/CoupledRoots/Core.lean#L1327) |
| 无漂移半线性，连续上下解各容许一个内点折角 | [`M8bRequest.scalarCornerBarrierExists`](SingularPerturbation/Framework/Router/M8bExtension.lean#L533) · [折角路由示例](examples/FrameworkRouting.lean) |
| 有漂移半线性 `−νu″ − a(x)u′ + F(x,u) = 0`，由有序上下解求一个带内强解 | [`M7a1D.elliptic_1d_drift_semilinear_exists`](SingularPerturbation/Framework/OneDim/DriftDirichlet.lean#L54) |
| 有漂移线性 `−νu″ − a(x)u′ + b(x)u = g(x)`，给定任意端值且 `b ≥ 0` | [`M7a1D.elliptic_1d_drift_linear_exists_unique`](SingularPerturbation/Framework/OneDim/DriftDirichlet.lean#L320) |
| 双区间线性，给定外端值、连续界面迹及 `κR uR′ − κL uL′ = J` | [`M7a1D.elliptic_1d_drift_transmission_exists_unique`](SingularPerturbation/Framework/OneDim/DriftTransmission.lean#L79) · [非零跳跃示例 / Nonzero jump regression](examples/DriftTransmission.lean) |
| 双区间线性弱比较和上下夹逼，通量顺序 `J(v) ≤ J(u)` 推出 `u ≤ v` | [`M7a1D.Transmission.comparison`](SingularPerturbation/Framework/OneDim/TransmissionWeakComparison.lean#L246) · [`M7a1D.Transmission.squeeze`](SingularPerturbation/Framework/OneDim/TransmissionWeakComparison.lean#L300) |
| 有漂移半线性，连续上下解各容许一个内点折角，折点可不同 | [`M7a1D.elliptic_1d_drift_single_corner_barrier_exists`](SingularPerturbation/Framework/OneDim/DriftCornerDirichlet.lean#L97) |
| 对流主导固定界面，两侧体扩散系数同为 `ε > 0`，`κL, κR > 0` 为独立界面通量权重；两闭侧复合内层误差由同一个 `C ε` 对全体 `ε > 0` 控制 | [`M7a1D.Asymptotics.two_region_interior_layer_asymptotic_error`](SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L410) · [`Ioc 0 ε₀` 区间特化](SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L741) · [折角与内层回归 / Corner and layer checks](examples/DriftCornerAsymptotics.lean) |
| 对流主导固定界面一般变漂移、非单位固定权、分段 `C¹` 源与任意严格有限网格，单入口同时给出存在性、闭侧唯一性与一致 `O(ε)` 复合内层误差 | [`M7a1D.Asymptotics.general_two_region_transmission_uniform_error`](SingularPerturbation/Framework/OneDim/GeneralTransmission.lean#L666) · [分段外解 / Piecewise outer](SingularPerturbation/Framework/OneDim/PiecewiseOuterSegments.lean#L111) · [分段弱比较 / Piecewise comparison](SingularPerturbation/Framework/OneDim/PiecewiseComparison.lean#L201) |
| 三阶复合函数差保持指数衰减与多项式增长的一致常数估计 | [`M7a1D.CompositeJet.jetDifferenceCore`](SingularPerturbation/Framework/OneDim/CompositeJetDifference.lean#L213) · [`jetDifference`](SingularPerturbation/Framework/OneDim/CompositeJetDifference.lean#L263) |
| 二维 `2π`-周期条带 `−ε² Δu + c u = F(x, y)` 级数求解与基准误差：`StripSeries.solve` 需 `Raw`/`Recovers` 级数假设；`StripAsymptotics.allPositive` 的显式 `V`/`C(c)` 针对指定基准 `(f, g, 0)`；一般可迁移工具为 `strip_elliptic_dirichlet_error_bound` 及下方通用模块 | [`M6a2D.StripSeries.solve`](SingularPerturbation/Framework/TwoDim/StripFourierSeries.lean#L503) · [`M6a2D.StripAsymptotics.strip_elliptic_dirichlet_error_bound`](SingularPerturbation/Framework/TwoDim/StripCompositeAsymptotics.lean#L56) · [`M6a2D.StripAsymptotics.allPositive`](SingularPerturbation/Framework/TwoDim/StripCompositeAsymptotics.lean#L429) |
| 二维周期条带多项式衰减（`p > 3`）一般复合渐近一致 `O(ε²)` 误差 | [`M6a2D.StripPoly.poly_allPositive`](SingularPerturbation/Framework/TwoDim/StripPolyAsymptotics.lean#L397) · [`general_allPositive`](SingularPerturbation/Framework/TwoDim/StripPolyAsymptotics.lean#L379) · [多项式与对流条带示例](examples/AdvectiveStripAsymptotics.lean) |
| 含对流二维周期带非对称双侧边界层（平衡对流 `−ε² Δu + ε a uₓ + c u = f`）与强对流单侧流出层（`−ε Δu + a uₓ + c u = f`）存在唯一与一致误差 | [`M6a2D.AdvectiveStrip.balanced_allPositive`](SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean#L446) · [`balanced_quadratic_allPositive`](SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean#L494) · [`strong_allPositive`](SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean#L993) · [`transport_strong_allPositive`](SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean#L1519) · [`strip_advective_dirichlet_error_bound`](SingularPerturbation/Framework/TwoDim/AdvectiveStripSeries.lean#L66) |
| 含径向变漂移二维圆环极/直角坐标桥、平衡双侧非对称层（`O(ε) / O(ε²)`）与强对流外圆单侧流出层（`O(ε)`）存在唯一与一致误差（需径向 `C¹` 漂移、`c > 0`、`PolyDecay` (`p > 3`) 与强对流下界 `aᵣ ≥ a₀ > 0` 及输运外解） | [`M6a2D.AdvectiveAnnulus.annulus_balanced_allPositive`](SingularPerturbation/Framework/TwoDim/AnnulusAsymmetricLayers.lean#L747) · [`annulus_balanced_smallEpsilon`](SingularPerturbation/Framework/TwoDim/AnnulusAsymmetricLayers.lean#L770) · [`annulus_strong_outflow_uniform_error`](SingularPerturbation/Framework/TwoDim/AnnulusAsymmetricLayers.lean#L1562) · [`annulus_polar_cartesian_bridge`](SingularPerturbation/Framework/TwoDim/AnnulusFourierSeries.lean#L159) · [`annulus_polar_dirichlet_error_bound`](SingularPerturbation/Framework/TwoDim/AnnulusFourierSeries.lean#L67) · [二维圆环示例](examples/AnnulusAsymptotics.lean) |
| 二维周期条带非线性 RDA 非对称边界层与加权 `ℓ¹` Fourier Banach 代数真解引擎：定理 I/II 给出半线性平衡对流双侧层（`K₁ε + K₂ε²` / `O(ε)`）与强对流流出层（`O(ε)`）无条件二维经典真解存在唯一性与一致误差；定理 III 对给定经典解在已知障碍梯度占优裕度下给出拟线性流出层一致 `O(ε)` 误差 | [`M6a2D.Nonlinear2D.semilinear_strip_exists_unique_poly`](SingularPerturbation/Framework/TwoDim/WeightedFourierAlgebra.lean#L4102) · [`nonlinear_balanced_allPositive`](SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L1334) · [`nonlinear_balanced_smallEpsilon`](SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L1433) · [`nonlinear_strong_outflow_uniform_error`](SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L2594) · [`quasilinear_outflow_barrier_error`](SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L4738) · [`quasilinear_strip_barrier_sandwich`](SingularPerturbation/Framework/TwoDim/NonlinearComparison.lean#L471) · [二维非线性条带示例](examples/NonlinearStripAsymptotics.lean) |
| 二维圆环非线性 RDA 非对称边界层、极/直角坐标桥与加权 `ℓ¹` Fourier 真解引擎：定理 I/II 给出圆环半线性平衡双侧层（`K₁ε + K₂ε²` / `O(ε)`）与强径向流出层（`O(ε)`）无条件圆环经典真解存在唯一性与一致误差；定理 III 对给定圆环经典解在已知障碍梯度占优裕度下给出拟线性流出层一致 `O(ε)` 误差 | [`M6a2D.NonlinearAnnulus.annulus_semilinear_exists_unique_poly`](SingularPerturbation/Framework/TwoDim/AnnulusNonlinearEngine.lean#L2450) · [`annulus_nonlinear_polar_cartesian_bridge`](SingularPerturbation/Framework/TwoDim/AnnulusNonlinearEngine.lean#L729) · [`annulus_nonlinear_balanced_allPositive`](SingularPerturbation/Framework/TwoDim/AnnulusNonlinearLayers.lean#L1444) · [`annulus_nonlinear_balanced_smallEpsilon`](SingularPerturbation/Framework/TwoDim/AnnulusNonlinearLayers.lean#L1544) · [`annulus_nonlinear_strong_outflow_uniform_error`](SingularPerturbation/Framework/TwoDim/AnnulusNonlinearLayers.lean#L2739) · [`annulus_quasilinear_outflow_barrier_error`](SingularPerturbation/Framework/TwoDim/AnnulusNonlinearLayers.lean#L4994) · [`annulus_quasilinear_barrier_sandwich`](SingularPerturbation/Framework/TwoDim/AnnulusNonlinearEngine.lean#L670) · [二维非线性圆环示例](examples/NonlinearAnnulusAsymptotics.lean) |

## 六大分组 / Module families

下列模块名使用前缀 `SingularPerturbation.Framework.`；[完整逐模块表](docs/Framework.md#模块对照--module-map)包含源码链接和索引计数。

| 专题 / Topic | 模块 / Modules |
|---|---|
| 一维比较与存在 / 1D comparison and existence | `OneDim.{Core,ParabolicEngine,ParabolicExistence,CriticalNeumannEngine,DriftDirichlet,DriftTransmission,TransmissionWeakComparison,DriftCornerDirichlet,BoundaryLayerTools,PartitionWall,PiecewiseComparison,PiecewiseOuterSegments,GeneralTransmission,CompositeJetDifference}` |
| 二维几何与存在 / 2D geometry and existence | `TwoDim.{Core,Comparison,Coordinates,ExistenceContract,StripFourierSeries,StripCompositeAsymptotics,StripPolyAsymptotics,AdvectiveStripSeries,AsymmetricStripLayers,AnnulusFourierSeries,AnnulusAsymmetricLayers,NonlinearComparison,WeightedFourierAlgebra,NonlinearAsymmetricLayers,AnnulusNonlinearEngine,AnnulusNonlinearLayers}` |
| 谱稳定、边界控制与能量 / Spectral stability, control and energy | `SpectralControl.{Core,SpectralStability,BoundaryControl,GradientEnergyL1}` |
| 通用条件判定与路由 / Unified requests and routing | `Router.{Catalog,Router1D,Router2D}` |
| 正定 Robin、拟线性与移动界面 / Positive Robin, quasilinear and moving-interface problems | `Quasilinear.{Core,Interface,RobinPeriodicExistence}`, `Router.M8aExtension` |
| 耦合系统、重根与相交根 / Coupled systems and multiple or crossing roots | `CoupledRoots.{Core,ScalarCornerDirichlet,CoupledSystems,MultipleRootsExchange}`, `Router.M8bExtension` |

<a id="search"></a>

## 离线检索 / Local search

不启动 Lean，不需要构建产物；命令读取本仓库的 [声明索引](DECLARATIONS.tsv) 与 [模块元数据](docs/Modules.tsv)。

```sh
python3 -B tools/find.py --exact M8bCoupledRoots.elliptic_1d_monotone_barrier_extremal
python3 -B tools/find.py --exact M8bCoupledRoots.routeM8b
python3 -B tools/find.py --module TwoDim.Coordinates
python3 -B tools/find.py '耦合系统'
python3 -B tools/find.py '谱逃逸' 'eigenmode'
python3 -B tools/find.py --module Quasilinear 'Robin'
```

`--exact` 区分大小写；主题和模块子串不区分大小写，多个位置词取交集。输出给出限定名、所属模块、声明类型和源码位置；无位置的生成声明只显示文件路径。The index is drawn from kernel-registered public names, including public declarations that Lean generates for structures and inductive types.

<a id="lake"></a>

## Lake 依赖与复建 / Lake integration and rebuild

固定 **Lean 4.35.0** 与 **Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`**（[依赖锁文件](lake-manifest.json)）。在下游项目写入同版本 `lean-toolchain`，并在下游 `lakefile.toml` 添加本地路径依赖：

```toml
[[require]]
name = "singular_perturbation_framework"
path = "../singular-perturbation-framework"
```

发布后的远端依赖可把 `path` 换为 `git = "https://github.com/xzx-yyds/singular-perturbation-framework.git"` 与所用完整提交的 `rev`。下游的 `.lean` 文件可导入完整框架，也可单独导入如 `SingularPerturbation.Framework.TwoDim.Coordinates` 的模块：

```lean
import SingularPerturbation.Framework

#check M7Full.routeFramework
#check M8aRobinQL.routeM8a
#check M8bCoupledRoots.routeM8b
```

离线构建前需预置固定工具链及锁文件中九个修订对应的 Git 包与编译缓存。在独立下游项目的 `.lake/packages` 放置同一依赖缓存，且避免与其他 Mathlib 版本混用。设置 `MATHLIB_NO_CACHE_ON_UPDATE=1` 可在首次建立外部 manifest 时关闭 Mathlib 的缓存获取钩子。The offline build assumes the pinned sources and caches are already available; the repository contains neither of them.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake --offline build
lake --offline env lean -DwarningAsError=true examples/FrameworkRouting.lean
lake --offline env lean -DwarningAsError=true examples/DriftTransmission.lean
lake --offline env lean -DwarningAsError=true examples/DriftCornerAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/AdvectiveStripAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/AnnulusAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/NonlinearStripAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false examples/NonlinearAnnulusAsymptotics.lean
lake --offline env lean -DwarningAsError=true -DautoImplicit=false checks/FrameworkAxioms.lean
lake --offline env leanchecker --verbose SingularPerturbation.Framework
```

上面的示例和审计命令在本仓库执行。对 Git 检出的纯源码树，在填入 `.lake` **之前**可用 `python3 -B tools/check_tree.py --checkout` 核对分发完整性。

## 验证范围 / Verification scope

独立内核重放覆盖 **46 个生产模块与一个聚合入口**（共 47 模块）。聚合公理审计读取 **10,474 条序列化常量记录**，对应 **10,444 个不同的常量限定名**，其余 **30 条**与规范常量完全一致。公开索引纳入 **6,334 个**限定名。传递公理只用 `propext`、`Classical.choice`、`Quot.sound`。审计逐对锁定基线继承的 18 条同模块公开类型对私有名引用，不允许新增。拟线性、耦合根及其路由扩展、十个新增一维模块、十二个二维级数与非线性/渐近模块（`StripFourierSeries`、`StripCompositeAsymptotics`、`StripPolyAsymptotics`、`AdvectiveStripSeries`、`AsymmetricStripLayers`、`AnnulusFourierSeries`、`AnnulusAsymmetricLayers`、`NonlinearComparison`、`WeightedFourierAlgebra`、`NonlinearAsymmetricLayers`、`AnnulusNonlinearEngine`、`AnnulusNonlinearLayers`）以及聚合入口（严格范围共 32 个模块）的公开类型无私有名引用。[审计源码](checks/FrameworkAxioms.lean) · [发布元数据](RELEASE.json)

- 二维坐标变换、比较与条带构造不构成一般二维弯曲界面 PDE 的存在证明。
- 移动界面对比与跟踪使用给定界面或附加条件，不从 PDE 自动确定自由前沿；标量匹配反演不解决一般非线性逆问题。
- 耦合抛物比较限于 Dirichlet 或严格正 Robin，且须满足相应的序或行间隔条件。临界 Neumann 与非正定 Robin 应按各自条件单独判断。

## 与归档仓的关系 / Relation to the archive

本仓库发布可独立构建和引用的奇异摄动通用框架、适用条件与示例。各篇论文的专用形式化另行维护。See [LICENSE](LICENSE), [NOTICE](NOTICE), and [CITATION.cff](CITATION.cff) for licensing and citation.
