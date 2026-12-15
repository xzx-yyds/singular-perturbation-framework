# 目录 / Содержание / Contents

入口 / Точка входа / Entry point: [`SingularPerturbation.Framework`](../SingularPerturbation/Framework.lean)

## 标量 Dirichlet 存在性 / Скалярная задача Дирихле / Scalar Dirichlet existence

- 无漂移 / Без сноса / Without drift. [`M8bCoupledRoots.elliptic_1d_monotone_barrier_extremal`](../SingularPerturbation/Framework/CoupledRoots/Core.lean#L1327).
- 单折点障碍 / Барьеры с одним изломом / Single-corner barriers. [`M8bRequest.scalarCornerBarrierExists`](../SingularPerturbation/Framework/Router/M8bExtension.lean#L533) · [Lean example](../examples/FrameworkRouting.lean).
- 有漂移 / Со сносом / With drift. [`M7a1D.elliptic_1d_drift_semilinear_exists`](../SingularPerturbation/Framework/OneDim/DriftDirichlet.lean#L54), [`M7a1D.elliptic_1d_drift_linear_exists_unique`](../SingularPerturbation/Framework/OneDim/DriftDirichlet.lean#L320).
- 固定界面 / Фиксированный интерфейс / Fixed interface. [`M7a1D.elliptic_1d_drift_transmission_exists_unique`](../SingularPerturbation/Framework/OneDim/DriftTransmission.lean#L79).
- 有漂移的折角障碍 / Барьеры с изломами при наличии сноса / Corner barriers with drift. [`M7a1D.elliptic_1d_drift_single_corner_barrier_exists`](../SingularPerturbation/Framework/OneDim/DriftCornerDirichlet.lean#L97).
- 一致内层误差 / Равномерная погрешность внутреннего слоя / Uniform interior-layer error. [`two_region_interior_layer_asymptotic_error`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L410) (`ε > 0`); [`two_region_interior_layer_asymptotic_error_on_Ioc`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L741) (`ε ∈ (0, ε₀]`). Both sides share the bulk diffusion `ε`, with independent positive interface flux weights `κL, κR`; one `C ≥ 0` works for all positive `ε`.
- 一般分段源传输一致误差 / Общая равномерная оценка для кусочно-гладкого источника / General piecewise-smooth-source transmission uniform error. [`general_two_region_transmission_uniform_error`](../SingularPerturbation/Framework/OneDim/GeneralTransmission.lean#L666) (variable converging `C¹` drifts, fixed weights `wL, wR > 0`, arbitrary jump `J`, piecewise `C¹` sources on finite grids).
- 三阶复合函数差估计 / Оценка разности сложных функций третьего порядка / Third-order composite jet difference estimate. [`jetDifferenceCore`](../SingularPerturbation/Framework/OneDim/CompositeJetDifference.lean#L213), [`jetDifference`](../SingularPerturbation/Framework/OneDim/CompositeJetDifference.lean#L263).
- 二维周期条带一般级数与对流非对称边界层 / Общие ряды Фурье и несимметричные пограничные слои на полосе / 2D strip Fourier series and asymmetric advective layers. [`StripSeries.solve`](../SingularPerturbation/Framework/TwoDim/StripFourierSeries.lean#L503) (`Raw`/`Recovers` hypotheses) and [`StripAsymptotics.allPositive`](../SingularPerturbation/Framework/TwoDim/StripCompositeAsymptotics.lean#L429) (benchmark `(f, g, 0)`), alongside transferable tools [`strip_elliptic_dirichlet_error_bound`](../SingularPerturbation/Framework/TwoDim/StripCompositeAsymptotics.lean#L56), [`poly_allPositive`](../SingularPerturbation/Framework/TwoDim/StripPolyAsymptotics.lean#L397) (`p > 3`), [`strip_advective_dirichlet_error_bound`](../SingularPerturbation/Framework/TwoDim/AdvectiveStripSeries.lean#L66), [`balanced_allPositive`](../SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean#L446), and [`strong_allPositive`](../SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean#L993) · [Advective strip examples](../examples/AdvectiveStripAsymptotics.lean).
- 含径向对流二维圆环极/直角坐标桥与非对称边界层 / Полярный мост и несимметричные пограничные слои на кольце с радиальной адвекцией / Polar annulus Cartesian bridge and asymmetric radial-advection layers. [`annulus_polar_cartesian_bridge`](../SingularPerturbation/Framework/TwoDim/AnnulusFourierSeries.lean#L159), [`annulus_polar_dirichlet_error_bound`](../SingularPerturbation/Framework/TwoDim/AnnulusFourierSeries.lean#L67), [`annulus_balanced_allPositive`](../SingularPerturbation/Framework/TwoDim/AnnulusAsymmetricLayers.lean#L747) (`O(ε)/O(ε²)`, `p > 3`), and [`annulus_strong_outflow_uniform_error`](../SingularPerturbation/Framework/TwoDim/AnnulusAsymmetricLayers.lean#L1562) (outer outflow layer `O(ε)` for `aᵣ ≥ a₀ > 0`, `c > 0` with prescribed outer transport solution) · [Annulus examples](../examples/AnnulusAsymptotics.lean).
- 二维非线性 RDA 非对称边界层与加权 Banach 代数真解引擎 / Нелинейные несимметричные слои и взвешенная банахова алгебра Фурье / 2D nonlinear RDA asymmetric layers and weighted Fourier Banach algebra. [`semilinear_strip_exists_unique_poly`](../SingularPerturbation/Framework/TwoDim/WeightedFourierAlgebra.lean#L4102) (unconditional classical semilinear existence/uniqueness), [`nonlinear_balanced_allPositive`](../SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L1334) / [`nonlinear_balanced_smallEpsilon`](../SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L1433) (Theorems I: `K₁ ε + K₂ ε²` / `O(ε)` tied to same true solution), [`nonlinear_strong_outflow_uniform_error`](../SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L2594) (Theorem II: unconditional `O(ε)` outflow layer), and [`quasilinear_outflow_barrier_error`](../SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean#L4738) (Theorem III: conditional `O(ε)` barrier error for given classical solution `NonlinearStripSolution` under explicit margin) · [Nonlinear strip examples](../examples/NonlinearStripAsymptotics.lean).

## 一维框架 / Одномерные задачи / One-dimensional problems

| Lean module | 中文 | Русский | English |
|---|---|---|---|
| [`OneDim.Core`](../SingularPerturbation/Framework/OneDim/Core.lean) | 区域、边界算子与导数数据 | Область, граничные операторы и данные о производных | Domains, boundary operators and derivative data |
| [`OneDim.ParabolicEngine`](../SingularPerturbation/Framework/OneDim/ParabolicEngine.lean) | 周期与有限时间窗的比较、夹逼和收缩 | Сравнение и сжатие для периодических задач и на конечном интервале времени | Comparison, enclosure and contraction for periodic and finite-time problems |
| [`OneDim.ParabolicExistence`](../SingularPerturbation/Framework/OneDim/ParabolicExistence.lean) | 周期 Dirichlet 解与指数屏障 | Периодические решения задачи Дирихле и экспоненциальные барьеры | Periodic Dirichlet solutions and exponential barriers |
| [`OneDim.CriticalNeumannEngine`](../SingularPerturbation/Framework/OneDim/CriticalNeumannEngine.lean) | 临界 Neumann 的均值障碍、有限模态与同均值衰减 | Условие на среднее, конечные моды и затухание для критической задачи Неймана | Mean obstruction, finite modes and equal-mean decay for critical Neumann problems |
| [`OneDim.DriftDirichlet`](../SingularPerturbation/Framework/OneDim/DriftDirichlet.lean) | 有漂移半线性存在、线性存在唯一及弱比较 | Существование для полулинейной задачи со сносом, линейная разрешимость и слабое сравнение | Semilinear drift existence, linear well-posedness and weak comparison |
| [`OneDim.DriftTransmission`](../SingularPerturbation/Framework/OneDim/DriftTransmission.lean) | 给定通量跳跃的固定界面线性存在唯一 | Линейная задача с фиксированным интерфейсом и заданным скачком потока | Linear fixed-interface well-posedness with a prescribed flux jump |
| [`OneDim.TransmissionWeakComparison`](../SingularPerturbation/Framework/OneDim/TransmissionWeakComparison.lean) | 双区域线性弱通量比较与上下夹逼 | Слабое сравнение и двусторонние оценки для двух областей | Two-region linear weak flux comparison and enclosure |
| [`OneDim.DriftCornerDirichlet`](../SingularPerturbation/Framework/OneDim/DriftCornerDirichlet.lean) | 有漂移的单折点 Dirichlet 障碍 | Барьеры с изломами для задачи Дирихле со сносом | Drift Dirichlet existence with single-corner barriers |
| [`OneDim.BoundaryLayerTools`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean) | 双区域固定界面内层与一致 O(ε) 误差 | Внутренний слой на фиксированном интерфейсе и равномерная оценка O(ε) | Fixed-interface interior layers and uniform O(ε) error |
| [`OneDim.PartitionWall`](../SingularPerturbation/Framework/OneDim/PartitionWall.lean) | 严格有限网格、闭格粘贴连续性与指数折角扰动墙 | Конечные разбиения, склейка непрерывности и экспоненциальный барьер с изломами | Strict finite grids, closed-cell continuity pasting and exponential hinge walls |
| [`OneDim.PiecewiseComparison`](../SingularPerturbation/Framework/OneDim/PiecewiseComparison.lean) | 双区域有限分段弱通量比较原理 | Слабое сравнение потоков на конечных разбиениях двух областей | Two-region finite-partition weak flux comparison |
| [`OneDim.PiecewiseOuterSegments`](../SingularPerturbation/Framework/OneDim/PiecewiseOuterSegments.lean) | 分段 C¹ 源积分因子外解正则性与一致曲率界 | Регулярность внешнего решения с интегрирующим множителем для кусочно-C¹ источника | Regularity and uniform curvature bounds for outer solutions with piecewise C¹ sources |
| [`OneDim.GeneralTransmission`](../SingularPerturbation/Framework/OneDim/GeneralTransmission.lean) | 变漂移非单位固定权分段 C¹ 源双区域传输存在唯一与一致 O(ε) 误差 | Существование, единственность и равномерная оценка O(ε) для переменного дрейфа и кусочно-C¹ источника | Variable-drift, fixed-weight, piecewise-C¹-source transmission existence, uniqueness and O(ε) error |
| [`OneDim.CompositeJetDifference`](../SingularPerturbation/Framework/OneDim/CompositeJetDifference.lean) | 三阶复合函数差保持指数衰减的一致估计 | Равномерная оценка разности композиций до третьего порядка с сохранением экспоненциального затухания | Uniform third-order composite jet difference estimate preserving exponential decay |

## 二维几何与存在 / Двумерная геометрия и существование / Two-dimensional geometry and existence

| Lean module | 中文 | Русский | English |
|---|---|---|---|
| [`TwoDim.Core`](../SingularPerturbation/Framework/TwoDim/Core.lean) | 条带、圆环、闭曲线及二维边界数据 | Полосы, кольца, замкнутые кривые и двумерные граничные данные | Strips, annuli, closed curves and 2D boundary data |
| [`TwoDim.Comparison`](../SingularPerturbation/Framework/TwoDim/Comparison.lean) | 椭圆和抛物比较、传输比较及指数收缩 | Эллиптическое и параболическое сравнение, задачи сопряжения и экспоненциальное сжатие | Elliptic and parabolic comparison, transmission comparison and exponential contraction |
| [`TwoDim.Coordinates`](../SingularPerturbation/Framework/TwoDim/Coordinates.lean) | 极坐标与管状坐标的拉回和几何系数 | Переход к полярным и трубчатым координатам и геометрические коэффициенты | Polar and tubular pullbacks and geometric coefficients |
| [`TwoDim.ExistenceContract`](../SingularPerturbation/Framework/TwoDim/ExistenceContract.lean) | 条带分离模态、非零非齐次构造及条件存在 | Разделяющиеся моды в полосе, ненулевые неоднородные решения и условное существование | Separable strip modes, nonzero inhomogeneous constructions and conditional existence |
| [`TwoDim.StripFourierSeries`](../SingularPerturbation/Framework/TwoDim/StripFourierSeries.lean) | 二维 2π-周期条带无穷余弦与正弦模态级数存在唯一性 | Бесконечные ряды Фурье (косинусы и синусы) на 2π-периодической полосе | Infinite cosine/sine Fourier series existence and uniqueness on a 2π-periodic strip |
| [`TwoDim.StripCompositeAsymptotics`](../SingularPerturbation/Framework/TwoDim/StripCompositeAsymptotics.lean) | 周期条带 Dirichlet 扰动误差与全正参数显式 O(ε²) 复合渐近 | Оценки возмущений и равномерная аппроксимация O(ε²) на периодической полосе | Periodic strip Dirichlet perturbation error and uniform O(ε²) composite asymptotics |
| [`TwoDim.StripPolyAsymptotics`](../SingularPerturbation/Framework/TwoDim/StripPolyAsymptotics.lean) | 多项式衰减（p > 3）二维条带一般复合渐近与 O(ε²) 误差 | Полиномиальное убывание (p > 3) и равномерная оценка O(ε²) на полосе | Polynomial Fourier decay (p > 3) and general O(ε²) composite asymptotics on a periodic strip |
| [`TwoDim.AdvectiveStripSeries`](../SingularPerturbation/Framework/TwoDim/AdvectiveStripSeries.lean) | 含对流二维周期带比较估计与多项式衰减模态级数求解器 | Оценки сравнения и ряды Фурье с адвекцией на 2π-периодической полосе | Advective periodic-strip comparison bounds and polynomial-decay Fourier modal solver |
| [`TwoDim.AsymmetricStripLayers`](../SingularPerturbation/Framework/TwoDim/AsymmetricStripLayers.lean) | 含对流二维周期带平衡双侧非对称层、强对流单侧流出层与积分因子外解 | Несимметричные слои при сбалансированной и сильной адвекции и внешнее решение с интегрирующим множителем | Asymmetric boundary layers for balanced and strong advection with integrating-factor outer transport |
| [`TwoDim.AnnulusFourierSeries`](../SingularPerturbation/Framework/TwoDim/AnnulusFourierSeries.lean) | 含径向对流二维圆环极/直角坐标桥、比较原理与多项式衰减模态级数存在唯一性 | Полярно-декартов мост, оценки сравнения и ряды Фурье с радиальной адвекцией на кольце | Polar annulus Cartesian residual bridge, comparison bounds and polynomial-decay Fourier modal existence and uniqueness |
| [`TwoDim.AnnulusAsymmetricLayers`](../SingularPerturbation/Framework/TwoDim/AnnulusAsymmetricLayers.lean) | 含径向变漂移二维圆环平衡双侧非对称边界层与强对流外圆单侧流出层一致误差 | Несимметричные слои при сбалансированной и сильной радиальной адвекции на кольце и равномерные оценки | Asymmetric boundary layers for balanced and strong radial advection on an annulus with uniform error bounds |
| [`TwoDim.NonlinearComparison`](../SingularPerturbation/Framework/TwoDim/NonlinearComparison.lean) | 二维周期条带半线性比较/唯一性/强单调误差界及仅用障碍梯度的拟线性上下夹逼 | Полулинейное сравнение/единственность и квазилинейные барьерные оценки на периодической полосе | Semilinear strip comparison, uniqueness, strong monotonicity error bounds, and barrier-gradient quasilinear sandwiching |
| [`TwoDim.WeightedFourierAlgebra`](../SingularPerturbation/Framework/TwoDim/WeightedFourierAlgebra.lean) | 加权 `ℓ¹` Fourier Banach 代数、关于 `ν > 0` 一致的线性逆与半线性经典真解存在唯一性 | Взвешенная банахова алгебра Фурье `Wq`, равномерное обращение и классическое существование для полулинейной задачи | Weighted `ℓ¹` Fourier Banach algebra `Wq`, `ν`-uniform linear inverse, and classical semilinear strip existence and uniqueness |
| [`TwoDim.NonlinearAsymmetricLayers`](../SingularPerturbation/Framework/TwoDim/NonlinearAsymmetricLayers.lean) | 二维非线性 RDA 平衡双侧非对称层、强对流单侧流出层真解一致误差及拟线性条件屏障定理 | Нелинейные несимметричные слои (сбалансированный, сильный и квазилинейный режимы) на полосе | Nonlinear asymmetric boundary layers (balanced `O(ε)/O(ε²)`, strong outflow `O(ε)`, and conditional quasilinear barrier error) |

## 谱稳定、控制与能量 / Спектральная устойчивость, управление и энергия / Spectral stability, control and energy

| Lean module | 中文 | Русский | English |
|---|---|---|---|
| [`SpectralControl.Core`](../SingularPerturbation/Framework/SpectralControl/Core.lean) | 固定参数和一致衰减的定义、边界控制角色 | Определения затухания при фиксированном параметре и равномерного затухания; виды граничного управления | Definitions of fixed-parameter and uniform decay and boundary-control roles |
| [`SpectralControl.SpectralStability`](../SingularPerturbation/Framework/SpectralControl/SpectralStability.lean) | 负特征模谱逃逸、障碍衰减与抽象谱条件 | Спектральный уход по отрицательной моде, барьерное затухание и абстрактные спектральные условия | Negative-eigenmode escape, barrier decay and abstract spectral conditions |
| [`SpectralControl.BoundaryControl`](../SingularPerturbation/Framework/SpectralControl/BoundaryControl.lean) | 给定界面值反演、扰动误差与条件跟踪 | Восстановление управления по заданному значению на интерфейсе, оценки возмущений и условное отслеживание | Inverse control for a prescribed interface value, error bounds and conditional tracking |
| [`SpectralControl.GradientEnergyL1`](../SingularPerturbation/Framework/SpectralControl/GradientEnergyL1.lean) | 层剖面梯度能量、通量下的 L¹ 收缩与 L² 衰减 | Энергия градиента слоя, сжатие в L¹ и затухание в L² | Layer gradient energy, flux-based L¹ contraction and L² decay |

## 通用路由 / Маршрутизация задач / Routing

| Lean module | 中文 | Русский | English |
|---|---|---|---|
| [`Router.Catalog`](../SingularPerturbation/Framework/Router/Catalog.lean) | 请求目标、证书、缺口分类及适用性 | Цели запросов, сертификаты, недостающие построения и применимость | Request goals, certificates, missing constructions and applicability |
| [`Router.Router1D`](../SingularPerturbation/Framework/Router/Router1D.lean) | 一维比较、存在、谱稳定和边界控制路由 | Маршруты для одномерного сравнения, существования, устойчивости и управления | Routes for 1D comparison, existence, stability and boundary control |
| [`Router.Router2D`](../SingularPerturbation/Framework/Router/Router2D.lean) | 二维分支、存在层级及统一入口 | Двумерные ветви, уровни существования и единая точка входа | 2D branches, existence levels and unified entry point |

## 正定 Robin、拟线性与移动界面 / Задачи Робина, квазилинейные уравнения и подвижный интерфейс / Positive Robin, quasilinear equations and moving interfaces

| Lean module | 中文 | Русский | English |
|---|---|---|---|
| [`Quasilinear.Core`](../SingularPerturbation/Framework/Quasilinear/Core.lean) | 拟线性算子、分区导数数据与移动界面坐标 | Квазилинейные операторы, данные о производных по частям и координаты подвижного интерфейса | Quasilinear operators, piecewise derivative data and moving-interface coordinates |
| [`Quasilinear.Interface`](../SingularPerturbation/Framework/Quasilinear/Interface.lean) | 拟线性比较及移动界面上的传输与收缩 | Квазилинейное сравнение, сопряжение и сжатие на подвижном интерфейсе | Quasilinear comparison, moving-interface transmission and contraction |
| [`Quasilinear.RobinPeriodicExistence`](../SingularPerturbation/Framework/Quasilinear/RobinPeriodicExistence.lean) | 正定 Robin 的周期存在、区间拉回及拟线性小扰动 | Периодическое решение положительной задачи Робина, замена интервала и малые квазилинейные возмущения | Positive Robin periodic existence, interval transport and small quasilinear perturbations |
| [`Router.M8aExtension`](../SingularPerturbation/Framework/Router/M8aExtension.lean) | 正定 Robin、拟线性与移动界面的证书路由 | Сертификаты для положительных задач Робина, квазилинейных задач и подвижного интерфейса | Certificate routing for positive Robin, quasilinear and moving-interface problems |

## 耦合系统、重根与相交根 / Связанные системы, кратные и пересекающиеся корни / Coupled systems, multiple roots and crossing roots

| Lean module | 中文 | Русский | English |
|---|---|---|---|
| [`CoupledRoots.Core`](../SingularPerturbation/Framework/CoupledRoots/Core.lean) | 耦合问题语义、交叉符号及乘积序 | Постановка связанных задач, знаки перекрёстных членов и порядок на произведении | Coupled problem semantics, cross-signs and product orders |
| [`CoupledRoots.ScalarCornerDirichlet`](../SingularPerturbation/Framework/CoupledRoots/ScalarCornerDirichlet.lean) | 单折点障碍的标量 Dirichlet 比较与存在 | Сравнение и существование в скалярной задаче Дирихле с барьерами с одним изломом | Scalar Dirichlet comparison and existence with single-corner barriers |
| [`CoupledRoots.CoupledSystems`](../SingularPerturbation/Framework/CoupledRoots/CoupledSystems.lean) | 耦合椭圆比较、存在与重合；耦合抛物收缩 | Сравнение и существование для связанных эллиптических систем; параболическое сжатие | Coupled elliptic comparison, existence and coincidence; parabolic contraction |
| [`CoupledRoots.MultipleRootsExchange`](../SingularPerturbation/Framework/CoupledRoots/MultipleRootsExchange.lean) | 重根幂律层、相交根正则化及 Cauchy 选枝 | Степенные слои при кратных корнях, регуляризация пересечения и выбор ветви в задаче Коши | Multiple-root power layers, crossing regularization and Cauchy branch selection |
| [`Router.M8bExtension`](../SingularPerturbation/Framework/Router/M8bExtension.lean) | 耦合系统、重根和相交根的证书路由与兼容入口 | Сертификаты для связанных систем, кратных и пересекающихся корней; совместимость маршрутов | Certificate routing for coupled systems and root problems with compatible entry points |

## 使用与验证 / Применение и проверка / Use and verification

- [路由指南 / Руководство по маршрутам / Routing guide](Framework.md)
- [可编译示例 / Компилируемые примеры / Compilable examples](../examples/FrameworkRouting.lean) · [对流条带示例 / Примеры с адвекцией / Advective strip examples](../examples/AdvectiveStripAsymptotics.lean) · [二维圆环示例 / Примеры на кольце / Polar annulus examples](../examples/AnnulusAsymptotics.lean) · [二维非线性示例 / Нелинейные примеры / Nonlinear strip examples](../examples/NonlinearStripAsymptotics.lean)
- [模块元数据 / Метаданные модулей / Module metadata](Modules.tsv)
- [声明索引 / Указатель объявлений / Declaration index](../DECLARATIONS.tsv)
- [公理审计 / Проверка аксиом / Axiom audit](../checks/FrameworkAxioms.lean)

在仓库根目录执行 / Из корня репозитория / From the repository root:

```sh
python3 -B tools/find.py --exact M8bCoupledRoots.routeM8b
python3 -B tools/find.py --module TwoDim.Coordinates
python3 -B tools/find.py '边界控制'
python3 -B tools/test_framework_find.py
lake --offline env lean -DwarningAsError=true checks/FrameworkAxioms.lean
```
