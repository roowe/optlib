# 阶段 8 · 清理文档遗留不一致

## 范围与依赖

依赖 `13-agents-standards.md`，从最新 `origin/upgrade/lean-4.36.0` 切出 `codex/lean-4.36-docs-cleanup` worktree。范围：清理 `docs/migration-plan.md`、`docs/tasks/09-review-release.md`、`docs/tasks/08-full-build.md`、`docs/standards/coding.md`、`docs/standards/testing.md` 与 `docs/standards/git.md` 中“自动收口到 `main`”、开发期 path 依赖、阶段 1 待实测、失效锚点等遗留表述；不改 Lean 源码、Lake 配置或 `main`。

## 验证命令与通过条件

```sh
git diff --check
git diff origin/upgrade/lean-4.36.0 --stat
git grep -nE '最终向 `main` 收口 PR 前|再向 `main` 提最终 PR|待阶段 1 实测|若目标名可用|#7-待确认事项|#6-待确认事项' -- docs AGENTS.md ':!docs/tasks/14-docs-cleanup.md'
```

通过条件：上述陈旧表述清零；迁移计划待确认事项改为已确认事项；仅文档变更；任务索引更新；经 PR 合并到 `upgrade/lean-4.36.0`，不改动 `main`。

## 实现与观察

- `docs/migration-plan.md`：删除开发期 path 依赖与自动向 `main` 收口表述；将 `## 6. 待确认事项` 改为 `## 6. 已确认事项`；构建目标注释改为“已验证”。
- `docs/standards/coding.md`：移除“开发期 path 依赖 / PR 前恢复 git / Farkas 目标名待实测”，改为当前 git `v4.36.0` 依赖、`Farkas` 已实测、只做 `upgrade/lean-4.36.0` 并链接 `AGENTS.md` 与迁移计划 `#6-已确认事项`。
- `docs/standards/testing.md`：修正失效锚点 `#7-待确认事项` → `#6-已确认事项`。
- `docs/standards/git.md`：移除“向 `main` 的最终 PR”前置条件，仅保留全量 `lake build` 要求。
- `docs/tasks/09-review-release.md`、`docs/tasks/08-full-build.md`：范围与依赖、未验证项均不再保留向 `main` 收口的陈旧表述；将历史未验证项标注为已由后续任务 10/11 解决，并改为只保证 `upgrade/lean-4.36.0` 可用、不向 `main` 提交收口 PR。
- `git diff --check` 通过；定向陈旧表述检索（排除任务 14 自身记录）无输出；仅文档变更。

## 未验证项与差异

- 仅文档改动，未重新运行 `lake build`；未改动 `Optlib`、Lake 配置或 `main`。
- `docs/tasks/12-branch-policy.md` 与 `docs/tasks/14-docs-cleanup.md` 中保留“曾经移除向 main 自动收口”的历史记录文本，属于变更说明，不是现行操作要求。
