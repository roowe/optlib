# Tasks

本目录记录 Lean v4.36.0 迁移各任务的范围、验证命令、实际结果和未验证项。写法参考 seafile-server-rs 的 `doc/tasks/`：一个任务一个文件，开始开发前先写前两节，完成后补后两节。

## 写法和命名

- 文件名：`NN-topic.md`，`NN` 是按[迁移计划](../migration-plan.md#6-任务拆分)的执行顺序，两位数字；同一批任务后续编号可并行创建。
- 每个任务文档至少包含以下四节：

```markdown
# 阶段 N · <任务标题>

## 范围与依赖

改动哪些模块/文件，依赖哪个前置任务，基线或目标版本是什么。

## 验证命令与通过条件

实际执行的命令、输入和判定标准；未验证的项明确列出。

## 实现与观察

实际改法、逐文件结果、值得记录的差异、错误与日志摘要。

## 未验证项与差异

没验证的项和原因；声明签名变化 before/after；遗留风险。
```

## 索引

| 任务 | 阶段 | 范围 | 状态 |
| --- | --- | --- | --- |
| `00-baseline.md` | 0 | 冻结 v4.13.0 基线构建与扫描数据 | 完成 |
| `01-toolchain.md` | 1 | 清理分支并切到 Lean/mathlib v4.36.0，依赖解析 | 完成 |
| `02-imports.md` | 2 | 导入、模块路径与声明层适配 | 完成 |
| `03-differential.md` | 3 | `Optlib/Differential/` 4 个文件 | 完成 |
| `04-function.md` | 3 | `Optlib/Function/` 5 个文件 | 完成 |
| `05-convex.md` | 3 | `Optlib/Convex/` 10 个文件 | 完成 |
| `06-optimality.md` | 3 | `Optlib/Optimality/` 3 个文件 | 完成 |
| `07-algorithm.md` | 3 | `Optlib/Algorithm/` 14 个文件 | 完成 |
| `08-full-build.md` | 4 | 全量构建、声明差异与扫描 | 完成 |
| `09-review-release.md` | 5 | doc-gen4 核对、状态更新与独立复核 | 完成 |
| `10-warnings.md` | 6 | 清理 v4.36 模块系统与弃用 warning | 完成 |
| `11-docgen4.md` | 7 | 升级 doc-gen4 并生成 `Optlib:docs` | 完成 |
| `12-branch-policy.md` | 8 | 固定 `upgrade/lean-4.36.0` 开发分支规则 | 完成 |
| `13-agents-standards.md` | 8 | `AGENTS.md` 引用 `docs/standards/` | 完成 |
| `14-docs-cleanup.md` | 8 | 清理文档遗留不一致 | 完成 |
| [15-optimality-fixes.md](15-optimality-fixes.md) | 9 | 修正最优性、ADMM 和对偶问题的五处定义 | 完成 |

任务文件在实际开工时创建；任务的依赖层顺序见迁移计划第 5 节。
