module
import Optlib.Algorithm.ADMM.Scheme
import Optlib.Optimality.Weak_Duality
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Mul

open Set Constrained_OptimizationProblem

noncomputable section

private def freeProblem (f : ℝ → ℝ) : Constrained_OptimizationProblem ℝ ∅ ∅ where
  domain := univ
  objective := f
  equality_constraints := fun _ _ => 0
  inequality_constraints := fun _ _ => 0
  eq_ine_not_intersect := by simp

-- At zero, x² has a strict minimum and -x² has a strict maximum.
example : (freeProblem (fun x => x ^ 2)).Strict_Local_Minimum 0 := by
  refine ⟨by simp [FeasPoint, freeProblem], 1, by norm_num, ?_⟩
  intro y _ _ hy
  simpa [freeProblem] using sq_pos_of_ne_zero hy

example : ¬ (freeProblem (fun x => -(x ^ 2))).Strict_Local_Minimum 0 := by
  rintro ⟨_, ε, hε, h⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hlt := h (ε / 2) (by simp [freeProblem, FeasPoint]) hmem (by positivity)
  change -((0 : ℝ) ^ 2) < -((ε / 2) ^ 2) at hlt
  nlinarith [sq_nonneg (ε / 2)]

-- Both 0 and 1 minimize a constant subproblem.
example : ¬ Admm_sub_Isunique (fun _ : ℝ => 0) 0 (fun _ _ => le_rfl) := by
  intro h
  exact zero_ne_one (h 1 fun _ _ => le_rfl)

example : Admm_sub_Isunique (fun x : ℝ => x ^ 2) 0
    (by rw [isMinOn_iff]; intro y _; simpa using sq_nonneg y) := by
  intro y hy
  have hle := isMinOn_iff.mp hy 0 (mem_univ _)
  nlinarith [sq_nonneg y]

-- The constrained minimum of x² + y² on x + y = 1 is (1/2, 1/2).
example : OptProblem ℝ ℝ ℝ where
  f₁ x := x ^ 2
  f₂ y := y ^ 2
  A₁ := ContinuousLinearMap.id ℝ ℝ
  A₂ := ContinuousLinearMap.id ℝ ℝ
  b := 1
  lscf₁ := (continuous_id.pow 2).lowerSemicontinuous
  lscf₂ := (continuous_id.pow 2).lowerSemicontinuous
  cf₁ := even_two.convexOn_pow
  cf₂ := even_two.convexOn_pow
  nonempty := by
    refine ⟨1 / 2, 1 / 2, by norm_num, ?_⟩
    rw [isMinOn_iff]
    rintro ⟨x, y⟩ (h : x + y - 1 = 0)
    change (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2
    nlinarith [sq_nonneg (x - y), congrArg (fun t : ℝ => t ^ 2) (show x + y = 1 by linarith)]

-- A default gradient of zero at a kink is insufficient for smooth KKT stationarity.
example : ¬ (freeProblem (fun x => |x| + 2 * x)).KKT_point 0 0 0 := by
  intro h
  have hd : DifferentiableAt ℝ (fun x : ℝ => |x| + 2 * x) 0 := by
    simpa [Lagrange_function, freeProblem] using h.1.differentiableAt
  have hsub := hd.sub (show DifferentiableAt ℝ (fun x : ℝ => 2 * x) 0 by fun_prop)
  change DifferentiableAt ℝ (fun x : ℝ => |x| + 2 * x - 2 * x) 0 at hsub
  exact not_differentiableAt_abs_zero (by simpa only [add_sub_cancel_right] using hsub)

example : (freeProblem (fun _ => 1)).KKT_point 0 0 0 := by
  refine ⟨?_, by simp [FeasSet, FeasPoint, freeProblem], le_rfl, by simp⟩
  simp only [Lagrange_function, freeProblem, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  exact hasGradientAt_const _ _

-- An empty primal domain gives +∞. No multiplier has a finite dual objective.
example {τ σ : Finset ℕ} (p : Constrained_OptimizationProblem ℝ τ σ) (hp : p.domain = ∅) :
    p.dual_problem.domain = ∅ := by
  ext x
  simp [dual_problem, dual_objective_eq_top_empty hp]

example {τ σ : Finset ℕ} (p : Constrained_OptimizationProblem ℝ τ σ)
    (x : (τ → ℝ) × (σ → ℝ)) (hx : x ∈ p.dual_problem.domain) :
    (p.dual_problem.objective x).toEReal = p.dual_objective x.1 x.2 :=
  EReal.coe_toReal hx.2 hx.1

example (c : ℝ) : (0, 0) ∈ (freeProblem (fun _ => c)).dual_problem.FeasSet := by
  simp [FeasSet, FeasPoint, dual_problem, dual_objective, Lagrange_function, freeProblem]
