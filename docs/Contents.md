# 目录 / Содержание / Contents

入口 / Точка входа / Entry point: [`SingularPerturbation.Framework`](../SingularPerturbation/Framework.lean)

## 标量 Dirichlet 存在性 / Скалярная задача Дирихле / Scalar Dirichlet existence

- 无漂移 / Без сноса / Without drift. [`M8bCoupledRoots.elliptic_1d_monotone_barrier_extremal`](../SingularPerturbation/Framework/CoupledRoots/Core.lean#L1327).
- 单折点障碍 / Барьеры с одним изломом / Single-corner barriers. [`M8bRequest.scalarCornerBarrierExists`](../SingularPerturbation/Framework/Router/M8bExtension.lean#L533) · [Lean example](../examples/FrameworkRouting.lean).
- 有漂移 / Со сносом / With drift. [`M7a1D.elliptic_1d_drift_semilinear_exists`](../SingularPerturbation/Framework/OneDim/DriftDirichlet.lean#L54), [`M7a1D.elliptic_1d_drift_linear_exists_unique`](../SingularPerturbation/Framework/OneDim/DriftDirichlet.lean#L320).
- 固定界面 / Фиксированный интерфейс / Fixed interface. [`M7a1D.elliptic_1d_drift_transmission_exists_unique`](../SingularPerturbation/Framework/OneDim/DriftTransmission.lean#L79).
- 有漂移的折角障碍 / Барьеры с изломами при наличии сноса / Corner barriers with drift. [`M7a1D.elliptic_1d_drift_single_corner_barrier_exists`](../SingularPerturbation/Framework/OneDim/DriftCornerDirichlet.lean#L97).
- 一致内层误差 / Равномерная погрешность внутреннего слоя / Uniform interior-layer error. [`two_region_interior_layer_asymptotic_error`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L410) (`ε > 0`); [`two_region_interior_layer_asymptotic_error_on_Ioc`](../SingularPerturbation/Framework/OneDim/BoundaryLayerTools.lean#L741) (`ε ∈ (0, ε₀]`). Both sides share the bulk diffusion `ε`, with independent positive interface flux weights `κL, κR`; one `C ≥ 0` works for all positive `ε`.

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

## 二维几何与存在 / Двумерная геометрия и существование / Two-dimensional geometry and existence

| Lean module | 中文 | Русский | English |
|---|---|---|---|
| [`TwoDim.Core`](../SingularPerturbation/Framework/TwoDim/Core.lean) | 条带、圆环、闭曲线及二维边界数据 | Полосы, кольца, замкнутые кривые и двумерные граничные данные | Strips, annuli, closed curves and 2D boundary data |
| [`TwoDim.Comparison`](../SingularPerturbation/Framework/TwoDim/Comparison.lean) | 椭圆和抛物比较、传输比较及指数收缩 | Эллиптическое и параболическое сравнение, задачи сопряжения и экспоненциальное сжатие | Elliptic and parabolic comparison, transmission comparison and exponential contraction |
| [`TwoDim.Coordinates`](../SingularPerturbation/Framework/TwoDim/Coordinates.lean) | 极坐标与管状坐标的拉回和几何系数 | Переход к полярным и трубчатым координатам и геометрические коэффициенты | Polar and tubular pullbacks and geometric coefficients |
| [`TwoDim.ExistenceContract`](../SingularPerturbation/Framework/TwoDim/ExistenceContract.lean) | 条带分离模态、非零非齐次构造及条件存在 | Разделяющиеся моды в полосе, ненулевые неоднородные решения и условное существование | Separable strip modes, nonzero inhomogeneous constructions and conditional existence |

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
- [可编译示例 / Компилируемые примеры / Compilable examples](../examples/FrameworkRouting.lean)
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
