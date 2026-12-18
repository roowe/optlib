# 阶段 8 · AGENTS.md 引用 docs/standards

## 范围与依赖

依赖 `12-branch-policy.md`，从最新 `origin/upgrade/lean-4.36.0` 切出 `codex/lean-4.36-agents-standards` worktree。范围：在根目录 `AGENTS.md` 中增加到 `docs/standards/` 的引用，指向 `git.md`、`coding.md`、`testing.md`；不改 Lean 源码、Lake 配置或 `main`。

## 验证命令与通过条件

```sh
git diff --check
git diff origin/upgrade/lean-4.36.0 --stat
```

通过条件：`AGENTS.md` 明确引用 `docs/standards/` 及三份规范文档；仅文档变更；任务索引更新；经 PR 合并到 `upgrade/lean-4.36.0`，不改动 `main`。

## 实现与观察

- 在根目录 `AGENTS.md` 增加 `docs/standards/` 目录链接，并分别列出 `git.md`（分支、worktree 与 PR 复核流程）、`coding.md`（编码与 API 使用约定）、`testing.md`（验证命令与记录要求）。
- 更新 `docs/tasks/README.md` 登记本任务。
- `git diff --check` 通过；`git diff origin/upgrade/lean-4.36.0 --stat` 仅含 `AGENTS.md`、`docs/tasks/13-agents-standards.md`、`docs/tasks/README.md`。

## 未验证项与差异

- 仅文档改动，未重新运行 `lake build`；未改动 `Optlib`、Lake 配置或 `main`。
