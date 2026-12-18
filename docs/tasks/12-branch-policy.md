# 阶段 8 · 固定 upgrade/lean-4.36.0 开发分支规则

## 范围与依赖

依赖 `11-docgen4.md`，从最新 `origin/upgrade/lean-4.36.0` 切出 `codex/lean-4.36-agents-policy` worktree。范围：在仓库根目录新增 `AGENTS.md`，记录“只在 `upgrade/lean-4.36.0` 开发、不自动操作 `main`、确保 `upgrade/lean-4.36.0` 可用”的约束；同步修改 `docs/standards/git.md` 的收口条款与任务索引。不修改 Lean 源码、Lake 配置或 `main` 分支。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-agents-policy"
git diff --check
git diff origin/upgrade/lean-4.36.0 --stat
```

通过条件：`AGENTS.md` 明确仅在 `upgrade/lean-4.36.0` 开发并禁止未经用户明确要求改动 `main`；`docs/standards/git.md` 不再要求在收口阶段自动合并 `main`；仅文档变更，不改 `Optlib`/Lake 配置，不经由 PR 改动 `main`；任务索引更新并提交到 `upgrade/lean-4.36.0`。

## 实现与观察

- 新增根目录 `AGENTS.md`：明确所有开发/集成只在 `upgrade/lean-4.36.0`，任务分支从最新 `origin/upgrade/lean-4.36.0` 切出，PR base 为 `upgrade/lean-4.36.0`；未经用户本轮明确要求，不得向 `main` 合并、推送、强制推送或改写；只需保证 `upgrade/lean-4.36.0` 可用（默认 `lake build` 0 error / 0 warning，文档构建用 `Optlib:docs`）。
- 更新 `docs/standards/git.md` 第 6 条：移除“全部层完成后自动向 `main` 做最终收口 PR”的要求，改为只保证 `upgrade/lean-4.36.0` 可用且未经明确要求不操作 `main`。
- 更新 `docs/tasks/README.md`，登记 `12-branch-policy.md`。
- 本轮仅文档改动，`git diff origin/upgrade/lean-4.36.0 --stat` 只包含 `AGENTS.md`、`docs/standards/git.md`、`docs/tasks/12-branch-policy.md` 与 `docs/tasks/README.md`，未触碰 `Optlib`、Lake 配置与 `main`。

## 未验证项与差异

- 本轮未重新执行完整 `lake build`（仅文档改动，无 Lean 源码或依赖变更）；`upgrade/lean-4.36.0` 的构建结论沿用任务 10/11 已验证的 5700 jobs / 0 error / 0 warning 与 `Optlib:docs` 生成结果。
- 未对 `main` 做任何操作；未向 `optsuite/optlib` 提上游 PR。
