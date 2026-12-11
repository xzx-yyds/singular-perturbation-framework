# 奇异摄动通用框架

**Singular Perturbation Framework · Lean 4**

用于奇异摄动 ODE/PDE 的比较、存在性、稳定性与控制定理。可以按方程提交带条件证明的请求，也可以只导入某个专题的定理。

| 你要做什么？ | Start here |
|---|---|
| **已有方程，想知道需要哪些条件、能得到哪种证书。** | [路由指南 / Routing guide](docs/Framework.md) · [可编译示例 / Worked examples](examples/FrameworkRouting.lean) |
| **按专题查定理，或找一个已知声明。** | [三语目录 / Trilingual contents](docs/Contents.md) · [离线检索 / Local search](#search) |
| **在自己的 Lean 项目中使用，或离线复建。** | [Lake 依赖与验证 / Integration and verification](#lake) |

## 六大分组 / Module families

下列模块名使用前缀 `SingularPerturbation.Framework.`；[完整逐模块表](docs/Framework.md#模块对照--module-map)包含源码链接和索引计数。

| 专题 / Topic | 模块 / Modules |
|---|---|
| 一维比较与存在 / 1D comparison and existence | `OneDim.{Core,ParabolicEngine,ParabolicExistence,CriticalNeumannEngine}` |
| 二维几何与存在 / 2D geometry and existence | `TwoDim.{Core,Comparison,Coordinates,ExistenceContract}` |
| 谱稳定、边界控制与能量 / Spectral stability, control and energy | `SpectralControl.{Core,SpectralStability,BoundaryControl,GradientEnergyL1}` |
| 通用条件判定与路由 / Unified requests and routing | `Router.{Catalog,Router1D,Router2D}` |
| 正定 Robin、拟线性与移动界面 / Positive Robin, quasilinear and moving-interface problems | `Quasilinear.{Core,Interface,RobinPeriodicExistence}`, `Router.M8aExtension` |
| 耦合系统、重根与相交根 / Coupled systems and multiple or crossing roots | `CoupledRoots.{Core,CoupledSystems,MultipleRootsExchange}`, `Router.M8bExtension` |

<a id="search"></a>

## 离线检索 / Local search

不启动 Lean，不需要构建产物；命令读取本仓库的 [声明索引](DECLARATIONS.tsv) 与 [模块元数据](docs/Modules.tsv)。

```sh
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
lake --offline env lean -DwarningAsError=true checks/FrameworkAxioms.lean
lake --offline env leanchecker --verbose SingularPerturbation.Framework
```

上面的示例和审计命令在本仓库执行。对 Git 检出的纯源码树，在填入 `.lake` **之前**可用 `python3 -B tools/check_tree.py --checkout` 核对分发完整性。

## 验证范围 / Verification scope

独立内核审计覆盖 **23 个生产模块与一个聚合入口**。共有 **6,716 条序列化常量记录**，对应 **6,699 个不同的常量限定名**，其余 **17 条**为与规范常量完全一致的重复记录。公开索引纳入 **3,839 个**限定名。传递公理只用 `propext`、`Classical.choice`、`Quot.sound`，不含占位公理。拟线性和耦合根分组及其路由扩展的公开类型无私有名引用。[审计源码](checks/FrameworkAxioms.lean) · [发布元数据](RELEASE.json)

- 二维坐标变换、比较与条带构造不构成一般二维弯曲界面 PDE 的存在证明。
- 移动界面对比与跟踪使用给定界面或附加条件，不从 PDE 自动确定自由前沿；标量匹配反演不解决一般非线性逆问题。
- 耦合抛物比较限于 Dirichlet 或严格正 Robin，且须满足相应的序或行间隔条件。临界 Neumann 与非正定 Robin 应按各自条件单独判断。

## 与归档仓的关系 / Relation to the archive

本仓库仅包含可独立构建和引用的通用框架。较广的历史归档见 [`singular-perturbation-lean`](https://github.com/xzx-yyds/singular-perturbation-lean)；本包不导入或构建归档项目。See [LICENSE](LICENSE), [NOTICE](NOTICE), and [CITATION.cff](CITATION.cff) for licensing and citation.
