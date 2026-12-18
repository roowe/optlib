# Repository Agent Rules

- 本项目只在 `upgrade/lean-4.36.0` 上开发和集成：任务分支从最新 `origin/upgrade/lean-4.36.0` 切出，PR 目标分支为 `upgrade/lean-4.36.0`。
- 不要向 `main` 合并、推送、强制推送或改写 `main`，除非用户在本轮明确要求；`main` 保持既有基线即可。
- 只需保证 `upgrade/lean-4.36.0` 可用：默认 `lake build` 通过（0 error / 0 warning）；需要文档时用 `lake -Kenv=CI_BUILD --reconfigure build Optlib:docs`。
- 遵循 [`docs/standards/`](docs/standards/) 下的项目规范：
  - [`docs/standards/git.md`](docs/standards/git.md)：分支、worktree 与 PR 复核流程；
  - [`docs/standards/coding.md`](docs/standards/coding.md)：编码与 API 使用约定；
  - [`docs/standards/testing.md`](docs/standards/testing.md)：验证命令与记录要求。
- 先写任务文档，验证后提交 PR，经干净子 Agent 复核通过后再合并到 `upgrade/lean-4.36.0`。
