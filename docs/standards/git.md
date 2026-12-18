# Git

## 接到任务时

每轮先更新本地 `upgrade/lean-4.36.0`（不是 `main`），按[迁移计划](../migration-plan.md)按 L 分层拆分互相独立的任务。每个 L/任务从最新的 `origin/upgrade/lean-4.36.0` 建 worktree 和独立分支，先在 [`docs/tasks/`](../tasks/README.md) 写明范围、依赖、验证命令和通过条件，再开始改代码。结果、未验证项和声明差异随任务提交一并记录。

## 分支命名

默认主分支 `main`。远端 `origin` 是个人 fork `roowe/optlib`，上游为 `optsuite/optlib`。

- 迁移主线：`upgrade/lean-<版本>`，本轮为 `upgrade/lean-4.36.0`。
- 单任务：`codex/<topic>`；从迁移主线切出，PR 目标分支是 `upgrade/lean-<版本>`；主线前进后合并前先 rebase 到最新主线。
- `origin/upgrade/lean-4.29.1`（`fbc04e5`）是 2026-06 的历史 WIP，只保留作 API 改名线索。它在 `306882b` 用 64 处 `sorry` 换编译通过，**禁止**直接合并、cherry-pick，或把其中的构建结果当迁移证据。

## 提交信息

采用 Conventional Commits：

```text
<type>[optional scope]: <description>
```

常用 type：`feat`、`fix`、`docs`、`style`、`refactor`、`perf`、`test`、`build`、`ci`、`chore`、`revert`。标题用祈使语气，建议不超过 72 字符。破坏性变更用 `!` 或 `BREAKING CHANGE:` footer。例如 `chore(toolchain): bump Lean to v4.36.0`、`docs: add migration standards and plan`。

## Worktree

在主工作树确认本地改动已提交后执行，替换任务名：

```bash
topic=lean-4.36-imports
git fetch origin upgrade/lean-4.36.0 &&
git switch upgrade/lean-4.36.0 &&
git merge --ff-only origin/upgrade/lean-4.36.0 &&
git worktree add --no-track -b "codex/$topic" "$HOME/lean/wt-$topic" origin/upgrade/lean-4.36.0
```

worktree 放在 `$HOME/lean/` 下一级目录，保证 `../mathlib4` 仍指向共享 mathlib。主工作树在 `$HOME/lean/optlib`，用于同步迁移主线；每个 L/任务的源码、文档和改动都在自己的 worktree 完成，不直接在迁移主线上提交。

## PR 流程

所有远端操作使用 `gh`，显式指定 `--repo roowe/optlib`。先确认登录：`gh auth status`。

1. 每个单任务分支开发过程中向 `upgrade/lean-<版本>` 开 **Draft PR**，不向 `main` 开中间层 PR：

   ```bash
   gh pr create --repo roowe/optlib \
     --base upgrade/lean-4.36.0 --head "codex/$topic" \
     --draft --title "<type>(<scope>): <description>" --body-file /tmp/pr-body.md
   ```

2. 验证完成、自查通过后转为 **Ready for review**。由未参与开发、未继承开发对话的干净子 Agent 或人核对最新提交、差异、构建日志、`sorry` 扫描和声明差异；**复核通过是合并的前置条件**：

   ```bash
   gh pr ready <number> --repo roowe/optlib
   gh pr view <number> --repo roowe/optlib --json title,baseRefName,headRefName,commits,files
   gh pr diff <number> --repo roowe/optlib
   ```

3. 有问题时由开发者修复并重跑验证，再复审最新提交；未通过独立复核前不得合并。不得自审自合；审查意见可用 `gh pr comment <number> --repo roowe/optlib --body "..."` 记录。
4. 涉及定理陈述变化或新增公理的差异，必须人工确认后才能合并。单任务 PR 必须通过该任务验证命令；完整迁移收口和向 `main` 的最终 PR 前必须本地全量 `lake build` 通过（仓库不使用 GitHub Actions CI），必需检查通过且无未解释差异才可合并。
5. 合并目标是 `upgrade/lean-4.36.0`：

   ```bash
   gh pr merge <number> --repo roowe/optlib --merge
   gh pr view <number> --repo roowe/optlib --json state,mergedAt,mergeCommit
   ```

   合并后回到主工作树执行 `git fetch origin && git switch upgrade/lean-4.36.0 && git merge --ff-only origin/upgrade/lean-4.36.0`，核对本地与远端一致，再开始下一轮。
6. 收口只要求 `upgrade/lean-4.36.0` 可用；不要向 `main` 合并、推送或改写 `main`，除非用户明确要求。

## 参考仓库定位

- `MATHLIB_REPO="$HOME/lean/mathlib4"`：共享 mathlib，当前检出 tag `v4.36.0`（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。默认只读：不在这里 `git checkout`、`lake update` 或写文件；需要查 `v4.13.0` 旧源码时只读 fetch tag 后用 `git show`。
- `LEAN_ROOT="$HOME/lean"`：工作区版本基线和空间约定见 [`$HOME/lean/README.md`](../../../README.md)；不要每项目单独 `require mathlib from git`。
- `UPGRADE_REPO` 的历史分支 `origin/upgrade/lean-4.29.1` 只作参考，不参与构建和验收。
- `.lake/`、`lake-packages/`、`build/` 不入版本库，`.gitignore` 已覆盖；`docs/` 不入忽略列表。