# 声明差异清单（v4.13.0 → v4.36.0）

> 本清单记录迁移阶段的对照结果。迁移完成后，另行修正了从旧版继承的五处数学定义，详见[任务 15](tasks/15-optimality-fixes.md)。

本清单对照只读归档 `$HOME/lean/optlib-ref-v4.13.0`（`main@03124b7`）与当前迁移分支的 42 个 Lean 文件（36 个领域模块 + 5 个聚合文件 + `Optlib.lean`）。提取规则为文件行首的顶层 `theorem`/`lemma`/`def`/`abbrev`/`structure`/`class`/`instance`/`inductive`/`opaque`/`axiom` 声明，截取到顶层 `:=`、`where` 或 `by` 之前的声明头，再归一化空白比较。

## 汇总

- 归档顶层声明 811 个，当前 812 个；所有归档声明名均保留（无删除、无改名）。
- `Optlib/Differential/Lemmas.lean` 的 `instIsBoundedLinearMapL2equiv` 由 `instance` 改为 `lemma`：v4.36 中 `IsBoundedLinearMap` 是 `Prop` 结构而非 typeclass，不能再作为实例声明；名字保留，类型为 `IsBoundedLinearMap ℝ (WithLp.toLp 2 : E × F → WithLp 2 (E × F))`。
- 新增唯一辅助引理 `Optlib/Optimality/Constrained_Problem.lean :: proj_toEuclideanLin_apply`，用于 v4.36 `Matrix.toEuclideanLin`/`EuclideanSpace.proj` 的应用重写；不改变既有定理。
- 其余差异均为 4.36 API/类型类/记号适配，按类别包括：`inner` 显式补 `ℝ` 参数；`WithLp 2` 乘积的 `WithLp.toLp`/`WithLp.fst`/`WithLp.snd`/`.ofLp` 表示；`EMetric.infEdist` → `Metric.infEDist`；`∑ i in` → `∑ i ∈`；类声明 `:=` → `where`；`LinearOrderedRing` → `[Ring] [LinearOrder] [IsStrictOrderedRing]`；`OrderedSemiring` → `[Semiring] [PartialOrder] [IsOrderedRing]`；以及为消除 4.36 隐式强制转换歧义而补的显式类型标注/成员符号（`y ∈ prox_set f x`、`ker (A : ...)`、`WithLp.toLp` 等）。逐条 before/after 如下。

## 任务 10 补充（warning 清理）

任务 10 为清零 v4.36 未使用 section 变量 warning，在以下 6 个声明前加 `omit ... in`，移除未使用的类型类参数；命题语义、证明结论与声明名不变，但参数列表相对 `main` 变短：

- `Optlib/Convex/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean :: LocallyLipschitz_of_LocallyUpperBounded`：omit `[FiniteDimensional ℝ α]`
- `Optlib/Convex/QuasiConvexFirstOrder.lean :: Quasiconvex_first_order_condition_right`：omit `[CompleteSpace E]`
- `Optlib/Function/MinimaClosedFunction.lean :: IsMinOn.of_isCompact_preimage`、`IsCompact_isMinOn_of_isCompact_preimage`：omit `[DenselyOrdered F]`
- `Optlib/Function/Proximal.lean :: prox_set_compact_of_lowersemi`、`prox_well_define`：omit `[InnerProductSpace ℝ E] [CompleteSpace E]`

任务 10 同时为清除重复实例参数 warning，删除 `Optlib/Algorithm/ADMM/Theroem_converge.lean :: lemma φ₁_equ` 中重复的同一个 `[Setting E₁ E₂ F admm admm_kkt]` 绑定；前后声明头如下，删去的是完全相同的重复类型类参数，命题语义、证明结论与声明名不变：

```text
before (main): lemma φ₁_equ [Setting E₁ E₂ F admm admm_kkt] [Setting E₁ E₂ F admm admm_kkt] : ∀ n : ℕ , φ₁ n = φ (n + 1)
after (head):  lemma φ₁_equ [Setting E₁ E₂ F admm admm_kkt] : ∀ n : ℕ , φ₁ n = φ (n + 1)
```

## 逐条声明头差异

1. `Optlib/Algorithm/ADMM/Inv_bounded.lean :: lemma A'A_Sur`
```text
B: lemma A'A_Sur [FiniteDimensional ℝ X] (fullrank: Injective A): Surjective (A†.comp A)
C: lemma A'A_Sur [FiniteDimensional ℝ X] (fullrank: Injective A): Surjective (A†.comp A : X →L[ℝ] X)
```

2. `Optlib/Algorithm/ADMM/Inv_bounded.lean :: lemma KerA'A_bot`
```text
B: lemma KerA'A_bot (fullrank: Injective A) : ker (A†.comp A) = ⊥
C: lemma KerA'A_bot (fullrank: Injective A) : ker ((A†.comp A : X →L[ℝ] X) : X →ₗ[ℝ] X) = ⊥
```

3. `Optlib/Algorithm/ADMM/Inv_bounded.lean :: lemma KerA_bot`
```text
B: lemma KerA_bot (fullrank: Injective A): ker A = ⊥
C: lemma KerA_bot (fullrank: Injective A): ker (A : X →ₗ[ℝ] Y) = ⊥
```

4. `Optlib/Algorithm/ADMM/Inv_bounded.lean :: lemma KerA_eq_KerA'A`
```text
B: lemma KerA_eq_KerA'A : ker A = ker (A†.comp A)
C: lemma KerA_eq_KerA'A : ker (A : X →ₗ[ℝ] Y) = ker ((A†.comp A : X →L[ℝ] X) : X →ₗ[ℝ] X)
```

5. `Optlib/Algorithm/ADMM/Inv_bounded.lean :: lemma inv_bounded₁`
```text
B: lemma inv_bounded₁ [FiniteDimensional ℝ X](fullrank: Injective A):∃ C > 0 , ∀ x : X , ‖x‖ ≤ C * ‖(A†.comp A) x‖
C: lemma inv_bounded₁ [FiniteDimensional ℝ X](fullrank: Injective A):∃ C > 0 , ∀ x : X , ‖x‖ ≤ C * ‖(A†.comp A : X →L[ℝ] X) x‖
```

6. `Optlib/Algorithm/ADMM/Inv_bounded.lean :: lemma inv_bounded₂'`
```text
B: lemma inv_bounded₂' :∃ C > 0 , ∀ x : X , ‖(A†.comp A) x‖ ≤ C * ‖A x‖
C: lemma inv_bounded₂' :∃ C > 0 , ∀ x : X , ‖(A†.comp A : X →L[ℝ] X) x‖ ≤ C * ‖A x‖
```

7. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma basic_inequ₁'`
```text
B: lemma basic_inequ₁' (n : ℕ+) : 2 * inner (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) ≤ ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2
C: lemma basic_inequ₁' (n : ℕ+) : 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) ≤ ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2
```

8. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma basic_inequ₂`
```text
B: lemma basic_inequ₂ (n : ℕ+) : - 2 * inner (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) ≤ τ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 + 1 / τ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2
C: lemma basic_inequ₂ (n : ℕ+) : - 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) ≤ τ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 + 1 / τ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2
```

9. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma expended_u_gt_zero`
```text
B: lemma expended_u_gt_zero [Setting E₁ E₂ F admm admm_kkt]: ∀ n, (0 : ℝ) ≤ (inner ( -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))) - (ρ • (A₂ (x₂ (n) - x₂ (n+1))))) (A₁ (e₁ (n + 1))))
C: lemma expended_u_gt_zero [Setting E₁ E₂ F admm admm_kkt]: ∀ n, (0 : ℝ) ≤ (inner ℝ ( -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))) - (ρ • (A₂ (x₂ (n) - x₂ (n+1))))) (A₁ (e₁ (n + 1))))
```

10. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma expended_u_v_gt_zero`
```text
B: lemma expended_u_v_gt_zero [Setting E₁ E₂ F admm admm_kkt]: ∀ n , (inner (ey (n + 1)) (-(A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))))) - (1 - τ) * ρ * ‖A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 + ρ * (inner (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n + 1)))) ≥ 0
C: lemma expended_u_v_gt_zero [Setting E₁ E₂ F admm admm_kkt]: ∀ n , (inner ℝ (ey (n + 1)) (-(A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))))) - (1 - τ) * ρ * ‖A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 + ρ * (inner ℝ (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n + 1)))) ≥ 0
```

11. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma expended_v_gt_zero`
```text
B: lemma expended_v_gt_zero [Setting E₁ E₂ F admm admm_kkt]: ∀ n, (inner ( -ey (n + 1) - ((1 - τ) * ρ) • ((A₁ (e₁ (n + 1))) + (A₂ (e₂ (n + 1))))) (A₂ (e₂ (n + 1)))) ≥ (0 : ℝ)
C: lemma expended_v_gt_zero [Setting E₁ E₂ F admm admm_kkt]: ∀ n, (inner ℝ ( -ey (n + 1) - ((1 - τ) * ρ) • ((A₁ (e₁ (n + 1))) + (A₂ (e₂ (n + 1))))) (A₂ (e₂ (n + 1)))) ≥ (0 : ℝ)
```

12. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma inner_eq_norm`
```text
B: lemma inner_eq_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a₁ a₂ : X) : inner a₁ a₂ = 1/2 * (‖a₁‖^2 + ‖a₂‖^2 - ‖a₁- a₂‖^2)
C: lemma inner_eq_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a₁ a₂ : X) : inner ℝ a₁ a₂ = 1/2 * (‖a₁‖^2 + ‖a₂‖^2 - ‖a₁- a₂‖^2)
```

13. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma subgradientAt_mono_u`
```text
B: lemma subgradientAt_mono_u [Setting E₁ E₂ F admm admm_kkt] : ∀ n : ℕ+, (0 : ℝ) ≤ (inner (u (n) + A₁† y') (x₁ (n) - x₁'))
C: lemma subgradientAt_mono_u [Setting E₁ E₂ F admm admm_kkt] : ∀ n : ℕ+, (0 : ℝ) ≤ (inner ℝ (u (n) + A₁† y') (x₁ (n) - x₁'))
```

14. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma subgradientAt_mono_v`
```text
B: lemma subgradientAt_mono_v [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+, (0 : ℝ) ≤ (inner (v (n) + A₂† y') (x₂ (n) - x₂'))
C: lemma subgradientAt_mono_v [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+, (0 : ℝ) ≤ (inner ℝ (v (n) + A₂† y') (x₂ (n) - x₂'))
```

15. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma substitution1`
```text
B: lemma substitution1 [Setting E₁ E₂ F admm admm_kkt]: ∀ n , - ρ * (inner (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) = ρ * (inner (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) )
C: lemma substitution1 [Setting E₁ E₂ F admm admm_kkt]: ∀ n , - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) = ρ * (inner ℝ (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) )
```

16. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma Φ_isdescending_inequ1`
```text
B: lemma Φ_isdescending_inequ1 [Setting E₁ E₂ F admm admm_kkt]: ∀ n , 1/(τ * ρ) * (inner (ey (n+1)) ((ey n)-(ey (n+1)))) - (1-τ)*ρ*‖admm.A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + ρ * (inner (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0
C: lemma Φ_isdescending_inequ1 [Setting E₁ E₂ F admm admm_kkt]: ∀ n , 1/(τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1)))) - (1-τ)*ρ*‖admm.A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0
```

17. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma Φ_isdescending_inequ2`
```text
B: lemma Φ_isdescending_inequ2 [Setting E₁ E₂ F admm admm_kkt]:∀ n : ℕ+ , inner ( - ( A₂† ( υ (n+1) - υ n ))) ((x₂ (n+1)) - (x₂ n)) ≥ ( 0 : ℝ )
C: lemma Φ_isdescending_inequ2 [Setting E₁ E₂ F admm admm_kkt]:∀ n : ℕ+ , inner ℝ ( - ( A₂† ( υ (n+1) - υ n ))) ((x₂ (n+1)) - (x₂ n)) ≥ ( 0 : ℝ )
```

18. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma Φ_isdescending_inequ3`
```text
B: lemma Φ_isdescending_inequ3 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ , ρ * (inner (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) ≤ M (n+1)
C: lemma Φ_isdescending_inequ3 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ , ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) ≤ M (n+1)
```

19. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma Φ_isdescending_inequ4`
```text
B: lemma Φ_isdescending_inequ4 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+, 1 / (τ * ρ) * (inner (ey (n + 1)) ((ey n) - (ey (n + 1)))) - (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n + 1) - ρ * (inner (A₂ (x₂ (n + 1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0
C: lemma Φ_isdescending_inequ4 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+, 1 / (τ * ρ) * (inner ℝ (ey (n + 1)) ((ey n) - (ey (n + 1)))) - (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n + 1) - ρ * (inner ℝ (A₂ (x₂ (n + 1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0
```

20. `Optlib/Algorithm/ADMM/Lemma.lean :: lemma Φ_isdescending_inequ5'`
```text
B: lemma Φ_isdescending_inequ5' [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+, 1 / (τ * ρ) * (‖ey n‖^2 - ‖ey (n+1)‖^2) - (2 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + 2 * (M (n+1)) - ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 - ρ * ‖A₂ (e₂ (n+1))‖^2 + ρ * ‖A₂ (e₂ n)‖ ^ 2 = 2 * (1 / (τ * ρ) * (inner (ey (n+1)) ((ey n)-(ey (n+1)))) - (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n+1) - ρ * (inner (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))))
C: lemma Φ_isdescending_inequ5' [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+, 1 / (τ * ρ) * (‖ey n‖^2 - ‖ey (n+1)‖^2) - (2 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + 2 * (M (n+1)) - ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 - ρ * ‖A₂ (e₂ (n+1))‖^2 + ρ * ‖A₂ (e₂ n)‖ ^ 2 = 2 * (1 / (τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1)))) - (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n+1) - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))))
```

21. `Optlib/Algorithm/BCD/Convergence.lean :: lemma f_subdiff_block`
```text
B: lemma f_subdiff_block (hf : u ∈ f_subdifferential f x) (hg : v ∈ f_subdifferential g y) : ⟨u, v⟩ ∈ f_subdifferential (fun z ↦ f z.1 + g z.2 : WithLp 2 (E × F) → ℝ) ⟨x, y⟩
C: lemma f_subdiff_block (hf : u ∈ f_subdifferential f x) (hg : v ∈ f_subdifferential g y) : WithLp.toLp 2 (u, v) ∈ f_subdifferential (fun z : WithLp 2 (E × F) ↦ f (WithLp.fst z) + g (WithLp.snd z)) (WithLp.toLp 2 (x, y))
```

22. `Optlib/Algorithm/BCD/Convergence.lean :: lemma fconv`
```text
B: lemma fconv (γ : ℝ) (hγ : γ > 1) (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) (α : ℕ → ℕ) (z_ : WithLp 2 (E×F)) (monoa : StrictMono α) (conv : Tendsto (fun n ↦ alg.z (α n)) atTop (𝓝 z_)) (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)) : Tendsto (fun n ↦ f (alg.z (α n)).1) atTop (𝓝 (f z_.1))
C: lemma fconv (γ : ℝ) (hγ : γ > 1) (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) (α : ℕ → ℕ) (z_ : WithLp 2 (E×F)) (monoa : StrictMono α) (conv : Tendsto (fun n ↦ alg.z (α n)) atTop (𝓝 z_)) (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)) : Tendsto (fun n ↦ f (WithLp.fst (alg.z (α n)))) atTop (𝓝 (f (WithLp.fst z_)))
```

23. `Optlib/Algorithm/BCD/Convergence.lean :: lemma gconv`
```text
B: lemma gconv (γ : ℝ) (hγ : γ > 1) (ck: ∀ k, alg.c k = 1 / (γ * l)) (dk: ∀ k, alg.d k = 1 / (γ * l)) (α:ℕ→ℕ)(z_:WithLp 2 (E×F))(monoa:StrictMono α )(conv:Tendsto (fun n ↦ alg.z (α n)) atTop (𝓝 z_)) (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)): Tendsto (fun n ↦ g (alg.z (α n)).2) atTop (𝓝 (g z_.2))
C: lemma gconv (γ : ℝ) (hγ : γ > 1) (ck: ∀ k, alg.c k = 1 / (γ * l)) (dk: ∀ k, alg.d k = 1 / (γ * l)) (α:ℕ→ℕ)(z_:WithLp 2 (E×F))(monoa:StrictMono α )(conv:Tendsto (fun n ↦ alg.z (α n)) atTop (𝓝 z_)) (bd : Bornology.IsBounded (alg.z '' univ)) (lbdψ : BddBelow (alg.ψ '' univ)): Tendsto (fun n ↦ g (WithLp.snd (alg.z (α n)))) atTop (𝓝 (g (WithLp.snd z_)))
```

24. `Optlib/Algorithm/BCD/Convergence.lean :: lemma infEdist_bound`
```text
B: lemma infEdist_bound {s : Set E} : ∀ x ∈ s, ENNReal.ofReal ‖x‖ ≥ EMetric.infEdist 0 s
C: lemma infEdist_bound {s : Set E} : ∀ x ∈ s, ENNReal.ofReal ‖x‖ ≥ Metric.infEDist 0 s
```

25. `Optlib/Algorithm/BCD/Convergence.lean :: lemma limitset_property_2`
```text
B: lemma limitset_property_2 (bd : Bornology.IsBounded (alg.z '' univ)) : Tendsto (fun n ↦ (EMetric.infEdist (alg.z n) (limit_set alg.z)).toReal) atTop (𝓝 0)
C: lemma limitset_property_2 (bd : Bornology.IsBounded (alg.z '' univ)) : Tendsto (fun n ↦ (Metric.infEDist (alg.z n) (limit_set alg.z)).toReal) atTop (𝓝 0)
```

26. `Optlib/Algorithm/BCD/Convergence.lean :: theorem Limited_length`
```text
B: theorem Limited_length (γ : ℝ) (hγ : γ > 1) (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) (bd : Bornology.IsBounded (alg.z '' univ)) (hψ : KL_function alg.ψ) (lbdψ : BddBelow (alg.ψ '' univ)): ∃ M : ℝ, ∀ n, ∑ k in Finset.range n, ‖alg.z (k + 1) - alg.z k‖ ≤ M
C: theorem Limited_length (γ : ℝ) (hγ : γ > 1) (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) (bd : Bornology.IsBounded (alg.z '' univ)) (hψ : KL_function alg.ψ) (lbdψ : BddBelow (alg.ψ '' univ)): ∃ M : ℝ, ∀ n, ∑ k ∈ Finset.range n, ‖alg.z (k + 1) - alg.z k‖ ≤ M
```

27. `Optlib/Algorithm/BCD/Scheme.lean :: lemma diff_from_l2`
```text
B: lemma diff_from_l2 (h : Differentiable ℝ H) : @Differentiable ℝ _ (E × F) _ _ ℝ _ _ H
C: lemma diff_from_l2 (h : Differentiable ℝ H) : Differentiable ℝ (fun p : E × F => H (WithLp.toLp 2 p))
```

28. `Optlib/Algorithm/BCD/Scheme.lean :: lemma sub_prod`
```text
B: private lemma sub_prod (x x1 : E) (y y1 : F) : ((x, y) : WithLp 2 (E × F)) - (x1, y1) = (x - x1, y - y1)
C: private lemma sub_prod (x x1 : E) (y y1 : F) : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x1, y1) = WithLp.toLp 2 (x - x1, y - y1)
```

29. `Optlib/Algorithm/BCD/Scheme.lean :: theorem diff_prod₁`
```text
B: theorem diff_prod₁ (h : Differentiable ℝ H) (y : F) : Differentiable ℝ (fun x ↦ H (x, y))
C: theorem diff_prod₁ (h : Differentiable ℝ H) (y : F) : Differentiable ℝ (fun x ↦ H (WithLp.toLp 2 (x, y)))
```

30. `Optlib/Algorithm/BCD/Scheme.lean :: theorem diff_prod₂`
```text
B: theorem diff_prod₂ (h : Differentiable ℝ H) (x : E) : Differentiable ℝ (fun y ↦ H (x, y))
C: theorem diff_prod₂ (h : Differentiable ℝ H) (x : E) : Differentiable ℝ (fun y ↦ H (WithLp.toLp 2 (x, y)))
```

31. `Optlib/Algorithm/BCD/Scheme.lean :: theorem grad_fst_eq`
```text
B: theorem grad_fst_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) : (gradient H z).1 = grad_fst H z.2 z.1
C: theorem grad_fst_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) : WithLp.fst (gradient H z) = grad_fst H (WithLp.snd z) (WithLp.fst z)
```

32. `Optlib/Algorithm/BCD/Scheme.lean :: theorem grad_snd_eq`
```text
B: theorem grad_snd_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) : (gradient H z).2 = grad_snd H z.1 z.2
C: theorem grad_snd_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) : WithLp.snd (gradient H z) = grad_snd H (WithLp.fst z) (WithLp.snd z)
```

33. `Optlib/Algorithm/BCD/Scheme.lean :: theorem lip_grad_fst_of_lip`
```text
B: theorem lip_grad_fst_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) : LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_fst H z.2 z.1)
C: theorem lip_grad_fst_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) : LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_fst H (WithLp.snd z) (WithLp.fst z))
```

34. `Optlib/Algorithm/BCD/Scheme.lean :: theorem lip_grad_snd_of_lip`
```text
B: theorem lip_grad_snd_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) : LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_snd H z.1 z.2)
C: theorem lip_grad_snd_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) : LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_snd H (WithLp.fst z) (WithLp.snd z))
```

35. `Optlib/Algorithm/GD/GradientDescent.lean :: lemma convex_function`
```text
B: lemma convex_function (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁) (hfun: ConvexOn ℝ Set.univ f) : ∀ x y, f x ≤ f y + inner (f' x) (x - y)
C: lemma convex_function (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁) (hfun: ConvexOn ℝ Set.univ f) : ∀ x y, f x ≤ f y + inner ℝ (f' x) (x - y)
```

36. `Optlib/Algorithm/GD/GradientDescentStronglyConvex.lean :: theorem Strong_convex_Lipschitz_smooth`
```text
B: theorem Strong_convex_Lipschitz_smooth (hsc: StrongConvexOn univ m f) (mp : m > 0) (hf : ∀ x, HasGradientAt f (f' x) x) (h₂ : LipschitzWith l f') (hl : l > (0 : ℝ)): inner (f' x - f' y) (x - y) ≥ m * l / (m + l) * ‖x - y‖ ^ 2 + 1 / (m + l) * ‖f' x - f' y‖ ^ 2
C: theorem Strong_convex_Lipschitz_smooth (hsc: StrongConvexOn univ m f) (mp : m > 0) (hf : ∀ x, HasGradientAt f (f' x) x) (h₂ : LipschitzWith l f') (hl : l > (0 : ℝ)): inner ℝ (f' x - f' y) (x - y) ≥ m * l / (m + l) * ‖x - y‖ ^ 2 + 1 / (m + l) * ‖f' x - f' y‖ ^ 2
```

37. `Optlib/Algorithm/LASSO.lean :: lemma affine_sq_convex`
```text
B: lemma affine_sq_convex : ConvexOn ℝ univ (fun x : (EuclideanSpace ℝ (Fin n)) => ((1 / 2) * ‖A *ᵥ x - b‖₂ ^ 2))
C: lemma affine_sq_convex : ConvexOn ℝ univ (fun x : (EuclideanSpace ℝ (Fin n)) => ((1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖₂ ^ 2))
```

38. `Optlib/Algorithm/LASSO.lean :: lemma linear_gradient`
```text
B: private lemma linear_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)), HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => (b ⬝ᵥ (A *ᵥ x))) (Aᵀ *ᵥ b) x
C: private lemma linear_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)), HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => (b ⬝ᵥ (A *ᵥ x))) (WithLp.toLp 2 (Aᵀ *ᵥ b)) x
```

39. `Optlib/Algorithm/LASSO.lean :: lemma quadratic_gradient`
```text
B: lemma quadratic_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)), HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) ((2 : ℝ) • Aᵀ *ᵥ A *ᵥ x) x
C: lemma quadratic_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)), HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) ((2 : ℝ) • WithLp.toLp 2 (Aᵀ *ᵥ A *ᵥ x)) x
```

40. `Optlib/Algorithm/LASSO.lean :: lemma real_inner_eq_dot`
```text
B: lemma real_inner_eq_dot (x y : EuclideanSpace ℝ (Fin m)) : inner x y = x ⬝ᵥ y
C: lemma real_inner_eq_dot (x y : EuclideanSpace ℝ (Fin m)) : inner ℝ x y = x ⬝ᵥ y
```

41. `Optlib/Algorithm/LASSO.lean :: theorem affine_sq_gradient`
```text
B: theorem affine_sq_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)), HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => ((1 / 2) * ‖A *ᵥ x - b‖₂ ^ 2)) (Aᵀ *ᵥ (A *ᵥ x - b)) x
C: theorem affine_sq_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)), HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => ((1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖₂ ^ 2)) (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x - b))) x
```

42. `Optlib/Convex/ConvexFunction.lean :: theorem Convex_first_order_condition'`
```text
B: theorem Convex_first_order_condition' (h : HasGradientAt f (f' x) x) (hf : ConvexOn ℝ s f) (xs : x ∈ s) : ∀ (y : E), y ∈ s → f x + inner (f' x) (y - x) ≤ f y
C: theorem Convex_first_order_condition' (h : HasGradientAt f (f' x) x) (hf : ConvexOn ℝ s f) (xs : x ∈ s) : ∀ (y : E), y ∈ s → f x + inner ℝ (f' x) (y - x) ≤ f y
```

43. `Optlib/Convex/ConvexFunction.lean :: theorem Convex_first_order_condition_iff'`
```text
B: theorem Convex_first_order_condition_iff' (h₁ : Convex ℝ s) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) : ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + inner (f' x) (y - x) ≤ f y
C: theorem Convex_first_order_condition_iff' (h₁ : Convex ℝ s) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) : ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + inner ℝ (f' x) (y - x) ≤ f y
```

44. `Optlib/Convex/ConvexFunction.lean :: theorem Convex_first_order_condition_inverse'`
```text
B: theorem Convex_first_order_condition_inverse' (h : ∀ x ∈ s , HasGradientAt f (f' x) x) (h₁ : Convex ℝ s) (h₂ : ∀ x : E, x ∈ s → ∀ y : E, y ∈ s → f x + inner (f' x) (y - x) ≤ f y) : ConvexOn ℝ s f
C: theorem Convex_first_order_condition_inverse' (h : ∀ x ∈ s , HasGradientAt f (f' x) x) (h₁ : Convex ℝ s) (h₂ : ∀ x : E, x ∈ s → ∀ y : E, y ∈ s → f x + inner ℝ (f' x) (y - x) ≤ f y) : ConvexOn ℝ s f
```

45. `Optlib/Convex/ConvexFunction.lean :: theorem Convex_monotone_gradient'`
```text
B: theorem Convex_monotone_gradient' (hfun: ConvexOn ℝ s f) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, inner (f' x - f' y) (x - y) ≥ (0 : ℝ)
C: theorem Convex_monotone_gradient' (hfun: ConvexOn ℝ s f) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ (0 : ℝ)
```

46. `Optlib/Convex/ConvexFunction.lean :: theorem monotone_gradient_convex'`
```text
B: theorem monotone_gradient_convex' (h₁ : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (mono: ∀ x ∈ s, ∀ y ∈ s, inner (f' x - f' y) (x - y) ≥ (0 : ℝ)) : ConvexOn ℝ s f
C: theorem monotone_gradient_convex' (h₁ : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (mono: ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ (0 : ℝ)) : ConvexOn ℝ s f
```

47. `Optlib/Convex/ConvexFunction.lean :: theorem monotone_gradient_iff_convex'`
```text
B: theorem monotone_gradient_iff_convex' (h₁ : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x): ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, inner (f' x - f' y) (x - y) ≥ (0 : ℝ)
C: theorem monotone_gradient_iff_convex' (h₁ : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x): ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ (0 : ℝ)
```

48. `Optlib/Convex/ConvexFunction.lean :: theorem monotone_gradient_strict_convex`
```text
B: theorem monotone_gradient_strict_convex (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (mono: ∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner (f' x - f' y) (x - y) > (0 : ℝ)) : StrictConvexOn ℝ s f
C: theorem monotone_gradient_strict_convex (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (mono: ∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner ℝ (f' x - f' y) (x - y) > (0 : ℝ)) : StrictConvexOn ℝ s f
```

49. `Optlib/Convex/ConvexFunction.lean :: theorem strict_convex_iff_monotone_gradient`
```text
B: theorem strict_convex_iff_monotone_gradient (hs: Convex ℝ s) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) : (∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner (f' x - f' y) (x - y) > (0 : ℝ)) ↔ StrictConvexOn ℝ s f
C: theorem strict_convex_iff_monotone_gradient (hs: Convex ℝ s) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) : (∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner ℝ (f' x - f' y) (x - y) > (0 : ℝ)) ↔ StrictConvexOn ℝ s f
```

50. `Optlib/Convex/ConvexFunction.lean :: theorem strict_convex_monotone_gradient`
```text
B: theorem strict_convex_monotone_gradient (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (h₁ : StrictConvexOn ℝ s f ) : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner (f' x - f' y) (x - y) > (0 : ℝ)
C: theorem strict_convex_monotone_gradient (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (h₁ : StrictConvexOn ℝ s f ) : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner ℝ (f' x - f' y) (x - y) > (0 : ℝ)
```

51. `Optlib/Convex/Farkas.lean :: theorem Farkas`
```text
B: theorem Farkas : (∃ (lam : τ → ℝ), ∃ (mu : σ → ℝ), (∀ i, 0 ≤ mu i) ∧ c = Finset.sum univ (fun i ↦ lam i • a i) + Finset.sum univ (fun i ↦ mu i • b i)) ↔ ¬ (∃ (z : EuclideanSpace ℝ (Fin n)), (∀ i ∈ τ, inner (a i) z = (0 : ℝ)) ∧ (∀ i ∈ σ, inner (b i) z ≥ (0 : ℝ)) ∧ (inner c z < (0 : ℝ)))
C: theorem Farkas : (∃ (lam : τ → ℝ), ∃ (mu : σ → ℝ), (∀ i, 0 ≤ mu i) ∧ c = Finset.sum univ (fun i ↦ lam i • a i) + Finset.sum univ (fun i ↦ mu i • b i)) ↔ ¬ (∃ (z : EuclideanSpace ℝ (Fin n)), (∀ i ∈ τ, inner ℝ (a i) z = (0 : ℝ)) ∧ (∀ i ∈ σ, inner ℝ (b i) z ≥ (0 : ℝ)) ∧ (inner ℝ c z < (0 : ℝ)))
```

52. `Optlib/Convex/StronglyConvex.lean :: theorem Lower_Strong_Convex`
```text
B: theorem Lower_Strong_Convex (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hs : Convex ℝ s) (h : ∀ x ∈ s, ∀ y ∈ s, inner (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2) : StrongConvexOn s m f
C: theorem Lower_Strong_Convex (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hs : Convex ℝ s) (h : ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2) : StrongConvexOn s m f
```

53. `Optlib/Convex/StronglyConvex.lean :: theorem Strong_Convex_iff_lower`
```text
B: theorem Strong_Convex_iff_lower (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hs : Convex ℝ s) : StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, inner (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2
C: theorem Strong_Convex_iff_lower (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hs : Convex ℝ s) : StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2
```

54. `Optlib/Convex/StronglyConvex.lean :: theorem Strong_Convex_lower`
```text
B: theorem Strong_Convex_lower (hsc : StrongConvexOn s m f) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, inner (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2
C: theorem Strong_Convex_lower (hsc : StrongConvexOn s m f) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2
```

55. `Optlib/Convex/StronglyConvex.lean :: theorem Strong_Convex_second_lower`
```text
B: theorem Strong_Convex_second_lower (hsc: StrongConvexOn s m f) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, f y ≥ f x + inner (f' x) (y - x) + m / 2 * ‖y - x‖ ^ 2
C: theorem Strong_Convex_second_lower (hsc: StrongConvexOn s m f) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, f y ≥ f x + inner ℝ (f' x) (y - x) + m / 2 * ‖y - x‖ ^ 2
```

56. `Optlib/Differential/Calculation.lean :: theorem HasGradientAt.sum`
```text
B: theorem HasGradientAt.sum (h : ∀ i ∈ u, HasGradientAt (A i) (A' i) x) : HasGradientAt (fun y => ∑ i in u, A i y) (∑ i in u, A' i) x
C: theorem HasGradientAt.sum (h : ∀ i ∈ u, HasGradientAt (A i) (A' i) x) : HasGradientAt (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x
```

57. `Optlib/Differential/Calculation.lean :: theorem HasGradientAtFilter.sum`
```text
B: theorem HasGradientAtFilter.sum (h : ∀ i ∈ u, HasGradientAtFilter (A i) (A' i) x L) : HasGradientAtFilter (fun y => ∑ i in u, A i y) (∑ i in u, A' i) x L
C: theorem HasGradientAtFilter.sum (h : ∀ i ∈ u, HasGradientAtFilter (A i) (A' i) x L) : HasGradientAtFilter (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x L
```

58. `Optlib/Differential/Calculation.lean :: theorem HasGradientWithinAt.sum`
```text
B: theorem HasGradientWithinAt.sum (h : ∀ i ∈ u, HasGradientWithinAt (A i) (A' i) s x) : HasGradientWithinAt (fun y => ∑ i in u, A i y) (∑ i in u, A' i) s x
C: theorem HasGradientWithinAt.sum (h : ∀ i ∈ u, HasGradientWithinAt (A i) (A' i) s x) : HasGradientWithinAt (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) s x
```

59. `Optlib/Differential/Calculation.lean :: theorem gradient_sum`
```text
B: theorem gradient_sum (h : ∀ i ∈ u, DifferentiableAt 𝕜 (A i) x) : ∇ (fun y => ∑ i in u, A i y) x = ∑ i in u, ∇ (A i) x
C: theorem gradient_sum (h : ∀ i ∈ u, DifferentiableAt 𝕜 (A i) x) : ∇ (fun y => ∑ i ∈ u, A i y) x = ∑ i ∈ u, ∇ (A i) x
```

60. `Optlib/Differential/Lemmas.lean :: instance instIsBoundedLinearMapL2equiv`
```text
B: instance instIsBoundedLinearMapL2equiv : @IsBoundedLinearMap ℝ _ (E × F) _ _ (WithLp 2 (E × F)) _ _ id
C: <MISSING>
```

61. `Optlib/Differential/Lemmas.lean :: lemma expansion`
```text
B: lemma expansion (hf : ∀ x : E, HasGradientAt f (f' x) x) (x p : E) : ∃ t : ℝ, t > 0 ∧ t < 1 ∧ f (x + p) = f x + inner (f' (x + t • p)) p
C: lemma expansion (hf : ∀ x : E, HasGradientAt f (f' x) x) (x p : E) : ∃ t : ℝ, t > 0 ∧ t < 1 ∧ f (x + p) = f x + inner ℝ (f' (x + t • p)) p
```

62. `Optlib/Differential/Lemmas.lean :: lemma fst_norm_le_prod_L2`
```text
B: lemma fst_norm_le_prod_L2 (z : WithLp 2 (E × F)) : ‖z.1‖ ≤ ‖z‖
C: lemma fst_norm_le_prod_L2 (z : WithLp 2 (E × F)) : ‖z.fst‖ ≤ ‖z‖
```

63. `Optlib/Differential/Lemmas.lean :: lemma general_expansion`
```text
B: lemma general_expansion (x p : E) (hf : ∀ y ∈ Metric.closedBall x ‖p‖, HasGradientAt f (f' y) y) : ∃ t : ℝ, t > 0 ∧ t < 1 ∧ f (x + p) = f x + inner (f' (x + t • p)) p
C: lemma general_expansion (x p : E) (hf : ∀ y ∈ Metric.closedBall x ‖p‖, HasGradientAt f (f' y) y) : ∃ t : ℝ, t > 0 ∧ t < 1 ∧ f (x + p) = f x + inner ℝ (f' (x + t • p)) p
```

64. `Optlib/Differential/Lemmas.lean :: lemma gradient_of_inner_const`
```text
B: lemma gradient_of_inner_const (x : E) (a : E): HasGradientAt (fun x ↦ (inner a x : ℝ)) a x
C: lemma gradient_of_inner_const (x : E) (a : E): HasGradientAt (fun x ↦ (inner ℝ a x : ℝ)) a x
```

65. `Optlib/Differential/Lemmas.lean :: lemma instIsBoundedLinearMapL2equiv`
```text
B: <MISSING>
C: lemma instIsBoundedLinearMapL2equiv : IsBoundedLinearMap ℝ (WithLp.toLp 2 : E × F → WithLp 2 (E × F))
```

66. `Optlib/Differential/Lemmas.lean :: lemma norm_prod_left_zero`
```text
B: lemma norm_prod_left_zero (y : F): @norm (WithLp 2 (E × F)) _ ((0 : E), y) = ‖y‖
C: lemma norm_prod_left_zero (y : F): ‖(WithLp.toLp 2 ((0 : E), y) : WithLp 2 (E × F))‖ = ‖y‖
```

67. `Optlib/Differential/Lemmas.lean :: lemma norm_prod_right_zero`
```text
B: lemma norm_prod_right_zero (x : E) : @norm (WithLp 2 (E × F)) _ ((x, (0 : F)) : WithLp 2 (E × F)) = ‖x‖
C: lemma norm_prod_right_zero (x : E) : ‖(WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F))‖ = ‖x‖
```

68. `Optlib/Differential/Lemmas.lean :: lemma prod_norm_le_block_sum_L2`
```text
B: lemma prod_norm_le_block_sum_L2 (z : WithLp 2 (E × F)) : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖
C: lemma prod_norm_le_block_sum_L2 (z : WithLp 2 (E × F)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖
```

69. `Optlib/Differential/Lemmas.lean :: lemma snd_norm_le_prod_L2`
```text
B: lemma snd_norm_le_prod_L2 (z : WithLp 2 (E × F)) : ‖z.2‖ ≤ ‖z‖
C: lemma snd_norm_le_prod_L2 (z : WithLp 2 (E × F)) : ‖z.snd‖ ≤ ‖z‖
```

70. `Optlib/Differential/Lemmas.lean :: theorem Convergence_HasGradient`
```text
B: theorem Convergence_HasGradient (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖) : HasGradientAt f (f' x) x
C: theorem Convergence_HasGradient (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner ℝ (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖) : HasGradientAt f (f' x) x
```

71. `Optlib/Differential/Lemmas.lean :: theorem HasGradient_Convergence`
```text
B: theorem HasGradient_Convergence (h : HasGradientAt f (f' x) x) : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖
C: theorem HasGradient_Convergence (h : HasGradientAt f (f' x) x) : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner ℝ (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖
```

72. `Optlib/Differential/Lemmas.lean :: theorem HasGradient_iff_Convergence`
```text
B: theorem HasGradient_iff_Convergence : HasGradientAt f (f' x) x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖
C: theorem HasGradient_iff_Convergence : HasGradientAt f (f' x) x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner ℝ (f' x) (x' - x)‖ ≤ ε * ‖x - x'‖
```

73. `Optlib/Differential/Lemmas.lean :: theorem HasGradient_iff_Convergence_Point`
```text
B: theorem HasGradient_iff_Convergence_Point {f'x : E}: HasGradientAt f f'x x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner (f'x) (x' - x)‖ ≤ ε * ‖x - x'‖
C: theorem HasGradient_iff_Convergence_Point {f'x : E}: HasGradientAt f f'x x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x' : E, ‖x - x'‖ ≤ δ → ‖f x' - f x - inner ℝ (f'x) (x' - x)‖ ≤ ε * ‖x - x'‖
```

74. `Optlib/Differential/Lemmas.lean :: theorem lagrange`
```text
B: theorem lagrange (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, ∃ c : ℝ, c ∈ Set.Ioo 0 1 ∧ inner (f' (x + c • (y - x))) (y - x) = f y - f x
C: theorem lagrange (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s, ∃ c : ℝ, c ∈ Set.Ioo 0 1 ∧ inner ℝ (f' (x + c • (y - x))) (y - x) = f y - f x
```

75. `Optlib/Differential/Subdifferential.lean :: theorem has_f_subdiff_iff`
```text
B: theorem has_f_subdiff_iff : u ∈ f_subdifferential f x ↔ ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y - f x - inner u (y - x) ≥ -ε * ‖y - x‖
C: theorem has_f_subdiff_iff : u ∈ f_subdifferential f x ↔ ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y - f x - inner ℝ u (y - x) ≥ -ε * ‖y - x‖
```

76. `Optlib/Function/KL.lean :: lemma edist_geq_const`
```text
B: lemma edist_geq_const (h_noncrit : 0 ∉ subdifferential f x) : ∃ c > 0, ∀ u, ‖u - x‖ + ‖f u - f x‖ < c → EMetric.infEdist 0 (subdifferential f u) ≥ ENNReal.ofReal c
C: lemma edist_geq_const (h_noncrit : 0 ∉ subdifferential f x) : ∃ c > 0, ∀ u, ‖u - x‖ + ‖f u - f x‖ < c → Metric.infEDist 0 (subdifferential f u) ≥ ENNReal.ofReal c
```

77. `Optlib/Function/KL.lean :: theorem uniformized_KL_property`
```text
B: theorem uniformized_KL_property {f : E → ℝ} {Ω : Set E} (h_compact : IsCompact Ω) (h_Ω1 : ∀ x ∈ Ω, KL_point f x) (h_Ω2: is_constant_on f Ω) : ∃ ε ∈ Ioi 0, ∃ η ∈ Ioi 0, ∃ φ ∈ desingularizing_function η, ∀ u ∈ Ω , ∀ x ∈ {y : E | (EMetric.infEdist y Ω).toReal < ε} ∩ {y | f u < f y ∧ f y < f u + η}, (ENNReal.ofReal (deriv φ (f x - f u))) * EMetric.infEdist 0 (subdifferential f x) ≥ 1
C: theorem uniformized_KL_property {f : E → ℝ} {Ω : Set E} (h_compact : IsCompact Ω) (h_Ω1 : ∀ x ∈ Ω, KL_point f x) (h_Ω2: is_constant_on f Ω) : ∃ ε ∈ Ioi 0, ∃ η ∈ Ioi 0, ∃ φ ∈ desingularizing_function η, ∀ u ∈ Ω , ∀ x ∈ {y : E | (Metric.infEDist y Ω).toReal < ε} ∩ {y | f u < f y ∧ f y < f u + η}, (ENNReal.ofReal (deriv φ (f x - f u))) * Metric.infEDist 0 (subdifferential f x) ≥ 1
```

78. `Optlib/Function/L1Space.lean :: def σ`
```text
B: noncomputable def σ
C: noncomputable def σ : α →L[ℝ] PiLp 1 (fun _ : Fin (Module.finrank ℝ α) => ℝ)
```

79. `Optlib/Function/Lsmooth.lean :: theorem convex_to_lower`
```text
B: theorem convex_to_lower {l : ℝ} (h₁ : ∀ x : E, HasGradientAt f (f' x) x) (h₂ : ConvexOn ℝ Set.univ (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x)) (lp : l > 0) (hfun: ConvexOn ℝ Set.univ f) (x : E) (y : E) : inner (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
C: theorem convex_to_lower {l : ℝ} (h₁ : ∀ x : E, HasGradientAt f (f' x) x) (h₂ : ConvexOn ℝ Set.univ (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x)) (lp : l > 0) (hfun: ConvexOn ℝ Set.univ f) (x : E) (y : E) : inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
```

80. `Optlib/Function/Lsmooth.lean :: theorem lipschitz_continuos_upper_bound'`
```text
B: theorem lipschitz_continuos_upper_bound' (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁) (h₂ : LipschitzWith l f') : ∀ x y : E, f y ≤ f x + inner (f' x) (y - x) + l / 2 * ‖y - x‖ ^ 2
C: theorem lipschitz_continuos_upper_bound' (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁) (h₂ : LipschitzWith l f') : ∀ x y : E, f y ≤ f x + inner ℝ (f' x) (y - x) + l / 2 * ‖y - x‖ ^ 2
```

81. `Optlib/Function/Lsmooth.lean :: theorem lipschitz_to_lower`
```text
B: theorem lipschitz_to_lower (h₁ : ∀ x, HasGradientAt f (f' x) x) (h₂ : LipschitzWith l f') (hfun : ConvexOn ℝ Set.univ f) (hl : l > 0) : ∀ x y, inner (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
C: theorem lipschitz_to_lower (h₁ : ∀ x, HasGradientAt f (f' x) x) (h₂ : LipschitzWith l f') (hfun : ConvexOn ℝ Set.univ f) (hl : l > 0) : ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
```

82. `Optlib/Function/Lsmooth.lean :: theorem lower_iff_lipschitz`
```text
B: theorem lower_iff_lipschitz (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun: ConvexOn ℝ Set.univ f) (hl : l > 0) : LipschitzWith l f' ↔ ∀ x y, inner (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
C: theorem lower_iff_lipschitz (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun: ConvexOn ℝ Set.univ f) (hl : l > 0) : LipschitzWith l f' ↔ ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
```

83. `Optlib/Function/Lsmooth.lean :: theorem lower_iff_lnorm_sub_convex`
```text
B: theorem lower_iff_lnorm_sub_convex (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun: ConvexOn ℝ Set.univ f) (hl : l > 0) : ConvexOn ℝ univ (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x) ↔ ∀ x y, inner (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
C: theorem lower_iff_lnorm_sub_convex (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun: ConvexOn ℝ Set.univ f) (hl : l > 0) : ConvexOn ℝ univ (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x) ↔ ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2
```

84. `Optlib/Function/Lsmooth.lean :: theorem lower_to_lipschitz`
```text
B: theorem lower_to_lipschitz (h₂ : ∀ x y, inner (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2) (hl : l > 0) : LipschitzWith l f'
C: theorem lower_to_lipschitz (h₂ : ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2) (hl : l > 0) : LipschitzWith l f'
```

85. `Optlib/Function/MinimaClosedFunction.lean :: def strong_quasi`
```text
B: def strong_quasi (f : E → F) (𝕜 : Type _) [LinearOrderedRing 𝕜] [Module 𝕜 E] : Prop
C: def strong_quasi (f : E → F) (𝕜 : Type _) [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Module 𝕜 E] : Prop
```

86. `Optlib/Function/Proximal.lean :: def prox_point`
```text
B: def prox_point (f : E → ℝ) (x : E) (h : ∃ y, prox_set f x y) : E
C: def prox_point (f : E → ℝ) (x : E) (h : ∃ y, y ∈ prox_set f x) : E
```

87. `Optlib/Function/Proximal.lean :: theorem proximal_add_linear`
```text
B: theorem proximal_add_linear (a : E) (f : E → ℝ): ∀ z : E, prox_prop (fun x ↦ f x + inner a x) x z ↔ prox_prop f (x - a) z
C: theorem proximal_add_linear (a : E) (f : E → ℝ): ∀ z : E, prox_prop (fun x ↦ f x + inner ℝ a x) x z ↔ prox_prop f (x - a) z
```

88. `Optlib/Optimality/Constrained_Problem.lean :: lemma IsLinear_iff`
```text
B: lemma IsLinear_iff (f : E → ℝ) : IsLinear f ↔ ∃ a b, f = fun x ↦ (inner x a : ℝ) + b
C: lemma IsLinear_iff (f : E → ℝ) : IsLinear f ↔ ∃ a b, f = fun x ↦ (inner ℝ x a : ℝ) + b
```

89. `Optlib/Optimality/Constrained_Problem.lean :: lemma IsLinear_iff'`
```text
B: lemma IsLinear_iff' (f : E → ℝ) : IsLinear f ↔ ∃ a b, f = fun x ↦ (inner a x : ℝ) + b
C: lemma IsLinear_iff' (f : E → ℝ) : IsLinear f ↔ ∃ a b, f = fun x ↦ (inner ℝ a x : ℝ) + b
```

90. `Optlib/Optimality/Constrained_Problem.lean :: lemma LICQ_Axfullrank`
```text
B: lemma LICQ_Axfullrank (x : EuclideanSpace ℝ (Fin n)) (LIx : p.LICQ x) {M : Matrix (p.active_set x) (Fin n) ℝ} (eq : M = fun i : (p.active_set x) ↦ if i.1 ∈ τ then gradient (p.equality_constraints i) x else gradient (p.inequality_constraints i) x): Matrix.rank M = (Fintype.card (p.active_set x))
C: lemma LICQ_Axfullrank (x : EuclideanSpace ℝ (Fin n)) (LIx : p.LICQ x) {M : Matrix (p.active_set x) (Fin n) ℝ} (eq : M = fun i : (p.active_set x) ↦ if i.1 ∈ τ then (gradient (p.equality_constraints i) x).ofLp else (gradient (p.inequality_constraints i) x).ofLp): Matrix.rank M = (Fintype.card (p.active_set x))
```

91. `Optlib/Optimality/Constrained_Problem.lean :: lemma LICQ_existZ`
```text
B: lemma LICQ_existZ (x : EuclideanSpace ℝ (Fin n)) (LIx : p.LICQ x) {m : ℕ} (meq : m = (p.active_set x).card) {M : Matrix (p.active_set x) (Fin n) ℝ} (eq : M = fun i : (p.active_set x) ↦ if i.1 ∈ τ then gradient (p.equality_constraints i) x else gradient (p.inequality_constraints i) x): ∃ (Z : Matrix (Fin n) (Fin (n - m)) ℝ), M * Z = 0 ∧ Matrix.rank Z = (n - m)
C: lemma LICQ_existZ (x : EuclideanSpace ℝ (Fin n)) (LIx : p.LICQ x) {m : ℕ} (meq : m = (p.active_set x).card) {M : Matrix (p.active_set x) (Fin n) ℝ} (eq : M = fun i : (p.active_set x) ↦ if i.1 ∈ τ then (gradient (p.equality_constraints i) x).ofLp else (gradient (p.inequality_constraints i) x).ofLp): ∃ (Z : Matrix (Fin n) (Fin (n - m)) ℝ), M * Z = 0 ∧ Matrix.rank Z = (n - m)
```

92. `Optlib/Optimality/Constrained_Problem.lean :: lemma LICQ_implicit_f`
```text
B: lemma LICQ_implicit_f {x : EuclideanSpace ℝ (Fin n)} {m : ℕ} (v : EuclideanSpace ℝ (Fin n)) {Mx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)} {Rz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)} {Rt : ℝ → EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)} (Rteq : Rt = fun t ↦ t • Mx v) (Rxeq0 : Rz x = 0) (Rzgrad : HasStrictFDerivAt Rz Mx x) (Mxsurj : LinearMap.range Mx = ⊤) : ∃ (N : ℕ) (d : ℕ → EuclideanSpace ℝ (Fin n)), (∀ m ≥ N, Rz (d m) = Rt (1 / m)) ∧ (Filter.Tendsto d atTop (𝓝 x))
C: lemma LICQ_implicit_f {x : EuclideanSpace ℝ (Fin n)} {m : ℕ} (v : EuclideanSpace ℝ (Fin n)) {Mx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)} {Rz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)} {Rt : ℝ → EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)} (Rteq : Rt = fun t ↦ t • Mx v) (Rxeq0 : Rz x = 0) (Rzgrad : HasStrictFDerivAt Rz Mx x) (Mxsurj : LinearMap.range (Mx : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)) = ⊤) : ∃ (N : ℕ) (d : ℕ → EuclideanSpace ℝ (Fin n)), (∀ m ≥ N, Rz (d m) = Rt (1 / m)) ∧ (Filter.Tendsto d atTop (𝓝 x))
```

93. `Optlib/Optimality/Constrained_Problem.lean :: lemma LICQ_strictfderiv_Ax_elem`
```text
B: lemma LICQ_strictfderiv_Ax_elem {x : EuclideanSpace ℝ (Fin n)} (c : EuclideanSpace ℝ (Fin n) → ((p.active_set x) → ℝ)) (ceq : c = fun z ↦ (fun i : (p.active_set x) ↦ if i.1 ∈ τ then (p.equality_constraints i) z else (p.inequality_constraints i) z)) (gradc : EuclideanSpace ℝ (Fin n) → ((p.active_set x) → (EuclideanSpace ℝ (Fin n)))) (gradceq : gradc = fun z ↦ (fun i : (p.active_set x) ↦ if i.1 ∈ τ then gradient (p.equality_constraints i) z else gradient (p.inequality_constraints i) z)) (A : EuclideanSpace ℝ (Fin n) → Matrix (p.active_set x) (Fin n) ℝ) (Aeq : A = fun z ↦ (fun i ↦ gradc z i)) (Jz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x)) (Jzeq : Jz = fun z ↦ (LinearMap.toContinuousLinearMap (toEuclideanLin (A z)))) (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (equality_constraints p i) x) (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p i) x) : ∀ (i : { x_1 // x_1 ∈ active_set x }), HasStrictFDerivAt (fun x ↦ c x i) ((EuclideanSpace.proj i).comp (Jz x)) x
C: lemma LICQ_strictfderiv_Ax_elem {x : EuclideanSpace ℝ (Fin n)} (c : EuclideanSpace ℝ (Fin n) → ((p.active_set x) → ℝ)) (ceq : c = fun z ↦ (fun i : (p.active_set x) ↦ if i.1 ∈ τ then (p.equality_constraints i) z else (p.inequality_constraints i) z)) (gradc : EuclideanSpace ℝ (Fin n) → ((p.active_set x) → (EuclideanSpace ℝ (Fin n)))) (gradceq : gradc = fun z ↦ (fun i : (p.active_set x) ↦ if i.1 ∈ τ then gradient (p.equality_constraints i) z else gradient (p.inequality_constraints i) z)) (A : EuclideanSpace ℝ (Fin n) → Matrix (p.active_set x) (Fin n) ℝ) (Aeq : A = fun z ↦ (fun i ↦ (gradc z i).ofLp)) (Jz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x)) (Jzeq : Jz = fun z ↦ (LinearMap.toContinuousLinearMap (toEuclideanLin (A z)))) (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (equality_constraints p i) x) (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p i) x) : ∀ (i : { x_1 // x_1 ∈ active_set x }), HasStrictFDerivAt (fun x ↦ c x i) ((EuclideanSpace.proj i).comp (Jz x)) x
```

94. `Optlib/Optimality/Constrained_Problem.lean :: lemma proj_toEuclideanLin_apply`
```text
B: <MISSING>
C: lemma proj_toEuclideanLin_apply {m : Type*} [Fintype m] (M : Matrix m (Fin n) ℝ) (i : m) (y : EuclideanSpace ℝ (Fin n)) : (EuclideanSpace.proj i) ((Matrix.toEuclideanLin M) y) = M i ⬝ᵥ y.ofLp
```

95. `Optlib/Optimality/Constrained_Problem.lean :: theorem LinearCQ_linear_constraint_eq`
```text
B: theorem LinearCQ_linear_constraint_eq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ τ, ∃ a, ∃ b, (equality_constraints p i) = fun y ↦ (inner a y : ℝ) + b
C: theorem LinearCQ_linear_constraint_eq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ τ, ∃ a, ∃ b, (equality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b
```

96. `Optlib/Optimality/Constrained_Problem.lean :: theorem LinearCQ_linear_constraint_gradient_eq`
```text
B: theorem LinearCQ_linear_constraint_gradient_eq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ τ, ∃ a, ∃ b, ((equality_constraints p i) = fun y ↦ (inner a y : ℝ) + b) ∧ gradient (equality_constraints p i) x = a
C: theorem LinearCQ_linear_constraint_gradient_eq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ τ, ∃ a, ∃ b, ((equality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b) ∧ gradient (equality_constraints p i) x = a
```

97. `Optlib/Optimality/Constrained_Problem.lean :: theorem LinearCQ_linear_constraint_gradient_ineq`
```text
B: theorem LinearCQ_linear_constraint_gradient_ineq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ p.active_set x ∩ σ, ∃ a, ∃ b, ((inequality_constraints p i) = fun y ↦ (inner a y : ℝ) + b) ∧ gradient (inequality_constraints p i) x = a
C: theorem LinearCQ_linear_constraint_gradient_ineq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ p.active_set x ∩ σ, ∃ a, ∃ b, ((inequality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b) ∧ gradient (inequality_constraints p i) x = a
```

98. `Optlib/Optimality/Constrained_Problem.lean :: theorem LinearCQ_linear_constraint_ineq`
```text
B: theorem LinearCQ_linear_constraint_ineq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ p.active_set x ∩ σ, ∃ a, ∃ b, (inequality_constraints p i) = fun y ↦ (inner a y : ℝ) + b
C: theorem LinearCQ_linear_constraint_ineq (x : EuclideanSpace ℝ (Fin n)) (Lx : p.LinearCQ x) : ∀ i ∈ p.active_set x ∩ σ, ∃ a, ∃ b, (inequality_constraints p i) = fun y ↦ (inner ℝ a y : ℝ) + b
```

99. `Optlib/Optimality/Weak_Duality.lean :: lemma ConcaveOn.sum`
```text
B: lemma ConcaveOn.sum {α 𝕜 : Type*} [OrderedSemiring 𝕜] [AddCommMonoid α][SMul 𝕜 α] {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : s → α → 𝕜} {d : Set α} (h : ∀ i : s, ConcaveOn 𝕜 d (t i)) (hd : Convex 𝕜 d): ConcaveOn 𝕜 d (fun x => ∑ i : s, t i x)
C: lemma ConcaveOn.sum {α 𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommMonoid α] [SMul 𝕜 α] {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : s → α → 𝕜} {d : Set α} (h : ∀ i : s, ConcaveOn 𝕜 d (t i)) (hd : Convex 𝕜 d) : ConcaveOn 𝕜 d (fun x => ∑ i : s, t i x)
```
