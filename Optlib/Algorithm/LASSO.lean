/-
Copyright (c) 2024 Yuxuan Wu, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxuan Wu, Chenyi Li
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Optlib.Algorithm.ProximalGradient

@[expose] public section

set_option linter.unusedVariables false

/-!
# LASSO

## Main results

  This file mainly concentrates on the definition and the proof of the convergence rate
  of the Lasso problem using proximal gradient method.

-/
section property

variable {n m : ℕ+} {t μ : ℝ}
variable {b : (Fin m) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
variable {f h : (y : EuclideanSpace ℝ (Fin n)) → ℝ}
variable {f' : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))}

/- Definition of `‖ ‖₁, ‖ ‖₂`, consistent with the general definition in ℝⁿ -/

local notation "‖" x "‖₂" => @Norm.norm (EuclideanSpace ℝ (Fin m)) (PiLp.instNorm 2 fun _ ↦ ℝ) x
local notation "‖" x "‖₁" => (Finset.sum Finset.univ (fun (i : Fin n) => ‖x i‖))

open Set Real Matrix Finset

/- `u ⬝ Av = Aᵀu ⬝ v` for u v in EuclideanSpace -/

lemma dot_mul_eq_transpose_mul_dot (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
      u ⬝ᵥ A *ᵥ v = Aᵀ *ᵥ u ⬝ᵥ v := by
    symm; rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/- `Au - Av = A(u - v)` for u v in EuclideanSpace -/

lemma mulVec_sub (u v : Fin n → ℝ) : A *ᵥ u - A *ᵥ v = A *ᵥ (u - v) := by
    rw [sub_eq_add_neg u v, mulVec_add, mulVec_neg, sub_eq_add_neg]

/- `‖x‖₂ ^ 2 = x ⬝ x` for x in EuclideanSpace -/

lemma norm2eq_dot (x :  EuclideanSpace ℝ (Fin m)) : ‖x‖₂ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt, dotProduct]
  rw [Finset.sum_congr]; simp
  intro z _; simp; rw [pow_two]
  apply sum_nonneg; exact fun i _ => sq_nonneg (‖x i‖)

/- `⟪x, y⟫_ℝ = x ⬝ y` for x y in EuclideanSpace -/

lemma real_inner_eq_dot (x y : EuclideanSpace ℝ (Fin m)) : inner ℝ x y = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/- gradient of a quadratic in ℝⁿ -/

lemma quadratic_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)),
    HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)))
    ((2 : ℝ) • WithLp.toLp 2 (Aᵀ *ᵥ A *ᵥ x)) x := by
  by_cases hA : A = 0
  · intro x
    rw [hA]; simp; apply hasGradientAt_const
  intro x
  rw [HasGradient_iff_Convergence_Point]
  intro ε εpos
  let normA := ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A‖
  have norm_mul (x : EuclideanSpace ℝ (Fin n)) :  ‖WithLp.toLp 2 (A *ᵥ x)‖₂ ≤ normA * ‖x‖ := by
    have hx : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x) = WithLp.toLp 2 (A *ᵥ x) := by
      rfl
    rw [← hx]
    exact ContinuousLinearMap.le_opNorm _ x
  have normApos : 0 < normA := by
    contrapose! hA
    have hA' : 0 ≤ normA := by apply norm_nonneg
    have hA'' : normA = 0 := by linarith [hA, hA']
    rw [norm_eq_zero] at hA''; simp at hA''; exact hA''
  use (ε / normA ^ 2)
  constructor
  · apply div_pos εpos; rw [sq_pos_iff]; linarith [normApos]
  intro y ydist;
  rw [real_inner_smul_left, real_inner_eq_dot]
  simp
  have h_adj_y : ((Aᵀ * A) *ᵥ x.ofLp) ⬝ᵥ y.ofLp = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ y.ofLp) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm]
    rw [Matrix.dotProduct_transpose_mulVec]
  have h_adj_x : ((Aᵀ * A) *ᵥ x.ofLp) ⬝ᵥ x.ofLp = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm]
    rw [Matrix.dotProduct_transpose_mulVec]
  rw [h_adj_y, h_adj_x]
  have aux2 (u v : Fin m → ℝ) : u ⬝ᵥ u + (v ⬝ᵥ v - v ⬝ᵥ u * 2) = (u - v) ⬝ᵥ (u - v) := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, ← sub_add, sub_sub, dotProduct_comm u v]
    rw [← mul_two, add_comm_sub]
  rw [show A *ᵥ y.ofLp ⬝ᵥ A *ᵥ y.ofLp - A *ᵥ x.ofLp ⬝ᵥ A *ᵥ x.ofLp -
        2 * (A *ᵥ x.ofLp ⬝ᵥ A *ᵥ y.ofLp - A *ᵥ x.ofLp ⬝ᵥ A *ᵥ x.ofLp)
      = A *ᵥ y.ofLp ⬝ᵥ A *ᵥ y.ofLp +
          (A *ᵥ x.ofLp ⬝ᵥ A *ᵥ x.ofLp - A *ᵥ x.ofLp ⬝ᵥ A *ᵥ y.ofLp * 2) by ring]
  rw [aux2, ← norm2eq_dot]; simp
  have hsub : WithLp.toLp 2 (A *ᵥ y.ofLp) - WithLp.toLp 2 (A *ᵥ x.ofLp)
      = WithLp.toLp 2 (A *ᵥ (y - x).ofLp) := by
    rw [← WithLp.toLp_sub]
    congr 1
    rw [mulVec_sub]
    rfl
  rw [hsub]
  calc
    ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖₂ ^ 2 ≤ (normA * ‖x - y‖) ^ 2 := by
      rw [norm_sub_rev]
      apply sq_le_sq' _ (norm_mul (y - x))
      calc
        -(normA * ‖y - x‖) ≤ 0 := by
          simp; apply mul_nonneg; linarith [normApos]; apply norm_nonneg
        _ ≤ ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖₂ := by
          apply norm_nonneg
    _ ≤ ε * ‖x - y‖ := by
      rw [pow_two, ← mul_assoc]; apply mul_le_mul_of_nonneg_right
      rw [mul_rotate, mul_assoc, ← pow_two]
      calc
        ‖x - y‖ * normA ^ 2 ≤ ε / normA ^ 2 * normA ^ 2 :=
          mul_le_mul_of_nonneg_right ydist (sq_nonneg normA)
        _ = ε := by
          field_simp
      apply norm_nonneg

/- gradient of a linear map in ℝⁿ -/

private lemma linear_gradient : ∀ x : (EuclideanSpace ℝ (Fin n)),
    HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => (b ⬝ᵥ (A *ᵥ x)))
    (WithLp.toLp 2 (Aᵀ *ᵥ b)) x := by
  intro x
  rw [HasGradient_iff_Convergence_Point]
  intro ε εpos
  use ε; use εpos
  intro y _
  rw [dot_mul_eq_transpose_mul_dot, dot_mul_eq_transpose_mul_dot, ← dotProduct_sub]
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
  repeat rw [dotProduct]
  have h1 : (∑ i, (Aᵀ *ᵥ b) i * y.ofLp i) = ∑ i, y.ofLp i * (Aᵀ *ᵥ b) i := by
    apply Finset.sum_congr rfl; intro i _; ring
  have h2 : (∑ i, (Aᵀ *ᵥ b) i * x.ofLp i) = ∑ i, x.ofLp i * (Aᵀ *ᵥ b) i := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h1, h2]; ring_nf
  rw [abs_zero]
  exact mul_nonneg (le_of_lt εpos) (norm_nonneg _)

/- gradient of the square of an affine map in ℝⁿ -/

theorem affine_sq_gradient :  ∀ x : (EuclideanSpace ℝ (Fin n)),
    HasGradientAt (fun x : (EuclideanSpace ℝ (Fin n)) => ((1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖₂ ^ 2))
    (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x - b))) x := by
  intro x
  let f := fun x : (EuclideanSpace ℝ (Fin n)) => (1 / 2) * (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
  let f' := fun x : (EuclideanSpace ℝ (Fin n)) => WithLp.toLp 2 (Aᵀ *ᵥ A *ᵥ x)
  have fgradient : HasGradientAt f (f' x) x := by
    let g := fun x : (EuclideanSpace ℝ (Fin n)) => (1 / (2 : ℝ)) • (2 : ℝ) • WithLp.toLp 2 (Aᵀ *ᵥ A *ᵥ x)
    have f'eqg (x : (EuclideanSpace ℝ (Fin n))): f' x = g x := by
      show WithLp.toLp 2 (Aᵀ *ᵥ A *ᵥ x) = (1 / (2 : ℝ)) • (2 : ℝ) • WithLp.toLp 2 (Aᵀ *ᵥ A *ᵥ x)
      rw [smul_smul]; norm_num
    rw [f'eqg]
    apply HasGradientAt.const_mul' (1 / 2) (quadratic_gradient x)
  let h := fun x : (EuclideanSpace ℝ (Fin n)) => (b ⬝ᵥ (A *ᵥ x))
  let h' := fun _ : (EuclideanSpace ℝ (Fin n)) => WithLp.toLp 2 (Aᵀ *ᵥ b)
  have hgradient : HasGradientAt h (h' x) x := by apply linear_gradient
  let φ := fun x : (EuclideanSpace ℝ (Fin n)) => ((1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖₂ ^ 2)
  let φ' := fun x : (EuclideanSpace ℝ (Fin n)) => WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x - b))
  have φeq : φ = fun x : (EuclideanSpace ℝ (Fin n)) => f x - h x + (1 / 2) * b ⬝ᵥ b := by
    ext z; simp [φ]; rw [norm2eq_dot]; simp [f, h]
    rw [← sub_add, dotProduct_comm _ b, sub_sub, ← two_mul, mul_add, mul_sub, ← mul_assoc]
    rw [inv_mul_cancel₀, one_mul]
    simp
  have φ'eq : φ' = fun x : (EuclideanSpace ℝ (Fin n)) => f' x - h' x := by
    funext y
    apply WithLp.ofLp_injective 2
    simp [φ', f', h', Matrix.mulVec_sub]
  show HasGradientAt φ (φ' x) x
  rw [φeq, φ'eq]
  apply HasGradientAt.add_const
  apply HasGradientAt.sub fgradient hgradient

/- the square of an affine map is convex on ℝⁿ-/

lemma affine_sq_convex :
    ConvexOn ℝ univ (fun x : (EuclideanSpace ℝ (Fin n)) => ((1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖₂ ^ 2)) := by
  apply monotone_gradient_convex'
  apply convex_univ
  exact (fun x _ => affine_sq_gradient x)
  intro x _ y _
  have hsub : WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x - b)) - WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ y - b))
      = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ (x - y))) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_sub]
  rw [hsub, real_inner_eq_dot]
  change (Aᵀ *ᵥ (A *ᵥ (x - y))) ⬝ᵥ (x - y) ≥ 0
  rw [← dot_mul_eq_transpose_mul_dot, ← norm2eq_dot]
  apply sq_nonneg

/- ‖ ‖₁ is convex on ℝⁿ -/

lemma norm_one_convex : ConvexOn ℝ univ (fun x : (EuclideanSpace ℝ (Fin n)) => ‖x‖₁) := by
  rw [ConvexOn]
  constructor; use convex_univ
  intro x _ y _ a b anneg bnneg _
  rw [smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp
  calc
    |a * x i + b * y i| ≤ |a * x i| + |b * y i| := by apply abs_add_le
    _ = a * |x i| + b * |y i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg anneg, abs_of_nonneg bnneg]

/- `sgn(x)|x| = x` -/

lemma real_sign_mul_abs (x : ℝ) : Real.sign (x) * |x| = x := by
  by_cases xpos : 0 < x
  · rw [Real.sign_of_pos xpos]; simp; linarith
  · push Not at xpos
    by_cases xzero : x = 0
    · rw [xzero]; simp
    · push Not at xzero
      have xneg : x < 0 := by
        contrapose! xzero; linarith
      rw [Real.sign_of_neg xneg]; simp; rw [neg_eq_iff_eq_neg, abs_eq_neg_self]; linarith

/- the proximal of ‖ ‖₁ in ℝⁿ -/

theorem norm_one_proximal
    (lasso : h = fun y => μ • ‖y‖₁)
    (x : EuclideanSpace ℝ (Fin n)) (xm : EuclideanSpace ℝ (Fin n)) (tpos : 0 < t) (μpos : 0 < μ)
    (minpoint : ∀ i : Fin n, xm i = Real.sign (x i) * (max (abs (x i) - t * μ) 0)):
    prox_prop (t • h) x xm := by
  let g := (t * μ) • (fun (x : EuclideanSpace ℝ (Fin n)) => ‖x‖₁)
  have geqth : g = t • h := by
    ext z; rw [Pi.smul_apply]; simp [g]; rw [lasso]; simp; rw [mul_assoc]
  rw [← geqth]
  show prox_prop ((t * μ) • (fun (x : EuclideanSpace ℝ (Fin n)) => ‖x‖₁)) x xm
  have tμpos : 0 < t * μ := by
    apply mul_pos; linarith [tpos]; linarith [μpos]
  rw [prox_iff_subderiv_smul (fun x : (EuclideanSpace ℝ (Fin n)) => ‖x‖₁) norm_one_convex tμpos]
  rw [← mem_SubderivAt, HasSubgradientAt]
  intro y
  rw [one_div, mul_inv, mul_comm (t⁻¹) (μ⁻¹)]
  have inner_sum : inner ℝ ((μ⁻¹ * t⁻¹) • (x - xm)) (y - xm)
      = ∑ i, μ⁻¹ * t⁻¹ * (x i - xm i) * (y i - xm i) := by
    rw [real_inner_eq_dot, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp [smul_eq_mul]
  rw [inner_sum, ← Finset.sum_add_distrib]
  simp only [Real.norm_eq_abs]
  apply sum_le_sum
  intro i _
  let abs_subg := SubderivAt_abs (xm i)
  by_cases hxm : xm i = 0
  · rw [hxm]; simp
    specialize minpoint i; rw [hxm] at minpoint; simp at minpoint
    have aux : |x i| ≤ t * μ := by
      by_cases hx : x i = 0
      · rw [hx]; simp; apply mul_nonneg; linarith [tpos]; linarith [μpos]
      · simp [hx] at minpoint; exact minpoint
    calc
      μ⁻¹ * t⁻¹ * x i * y i = (μ⁻¹ * t⁻¹) * (x i * y i) := by ring
      _ ≤ (μ⁻¹ * t⁻¹) * |x i * y i| := by
        apply mul_le_mul_of_nonneg_left (le_abs_self (x.ofLp i * y.ofLp i))
        exact le_of_lt (mul_pos (inv_pos.mpr μpos) (inv_pos.mpr tpos))
      _ ≤ |y i| * μ⁻¹ * t⁻¹ * t * μ := by
        rw [abs_mul, ← mul_assoc, mul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ t]
        apply mul_le_mul_of_nonneg_left
        exact aux; apply mul_nonneg; apply mul_nonneg
        apply abs_nonneg; simp; linarith [μpos]; simp; linarith [tpos]
      _ = |y i| := by
        rw [mul_assoc _ (t⁻¹) t, inv_mul_cancel₀, mul_one]
        rw [mul_assoc _ (μ⁻¹) μ, inv_mul_cancel₀, mul_one]
        linarith [μpos]; linarith [tpos]
  rw [eq_ite_iff, or_iff_right] at abs_subg
  rcases abs_subg with ⟨_, abs_subg⟩
  let sgnxm := sign (xm i)
  have aux : sgnxm ∈ SubderivAt abs (xm i) := by
    rw [abs_subg]; simp [sgnxm]
  rw [← mem_SubderivAt, HasSubgradientAt] at aux
  specialize aux (y i)
  have aux2 : inner ℝ sgnxm (y i - xm i) = μ⁻¹ * t⁻¹ * (x i - xm i) * (y i - xm i) := by
    have hxm' := hxm
    rw [minpoint i] at hxm'
    simp at hxm'
    push Not at hxm'
    rcases hxm' with ⟨xiieq0, ieq⟩
    have eq1 : max (|x i| - t * μ) 0 = |x i| - t * μ := by
      apply max_eq_left; linarith
    have hxsub : x i - xm i = Real.sign (x i) * (t * μ) := by
      calc
        x i - xm i = x i - Real.sign (x i) * max (|x i| - t * μ) 0 := by rw [minpoint i]
        _ = Real.sign (x i) * |x i| - Real.sign (x i) * max (|x i| - t * μ) 0 := by
          nth_rw 1 [show x i = Real.sign (x i) * |x i| from (real_sign_mul_abs (x i)).symm]
        _ = Real.sign (x i) * (t * μ) := by rw [eq1]; ring
    have hsignxm : Real.sign (xm i) = Real.sign (x i) := by
      rcases lt_or_gt_of_ne xiieq0 with hneg | hpos
      · have hsignx : Real.sign (x i) = -1 := Real.sign_of_neg hneg
        have hxmneg : xm i < 0 := by
          rw [minpoint i, eq1, hsignx]
          have habs : |x i| = -x i := abs_of_neg hneg
          rw [habs]; linarith [ieq]
        rw [hsignx, Real.sign_of_neg hxmneg]
      · have hsignx : Real.sign (x i) = 1 := Real.sign_of_pos hpos
        have hxmpos : 0 < xm i := by
          rw [minpoint i, eq1, hsignx]
          have habs : |x i| = x i := abs_of_pos hpos
          rw [habs]; simp; linarith [ieq]
        rw [hsignx, Real.sign_of_pos hxmpos]
    simp [sgnxm, hsignxm, hxsub]
    have hcoef : μ⁻¹ * t⁻¹ * (Real.sign (x i) * (t * μ)) = Real.sign (x i) := by
      field_simp [ne_of_gt tpos, ne_of_gt μpos]
    rw [hcoef]
    ring
  rw [aux2] at aux; linarith [aux]
  push Not; intro hxm'; contrapose! hxm'; exact hxm

lemma Transpose_mul_self_eq_zero {A : Matrix (Fin m) (Fin n) ℝ} : Aᵀ * A = 0 ↔ A = 0 :=
  ⟨fun h => Matrix.ext fun i j =>
      (congr_fun <| dotProduct_self_eq_zero.1 <| Matrix.ext_iff.2 h j j) i,
    fun h => h ▸ Matrix.mul_zero _⟩

end property

noncomputable section LASSO

variable {n m : ℕ+}

local notation "‖" x "‖₂" => @Norm.norm (EuclideanSpace ℝ (Fin m)) (PiLp.instNorm 2 fun _ ↦ ℝ) x
local notation "‖" x "‖₁" => (Finset.sum Finset.univ (fun (i : Fin n) => ‖x i‖))

open Set Real Matrix Finset NNReal


structure LASSO (A : Matrix (Fin m) (Fin n) ℝ) (b : (Fin m) → ℝ) (μ : ℝ) (μpos : 0 < μ) (Ane0 : A ≠ 0)
    (x₀ : (EuclideanSpace ℝ (Fin n))) where
  (f h : (EuclideanSpace ℝ (Fin n)) → ℝ)
  (f' : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)))
  (L : ℝ≥0) (t : ℝ) (xm : (EuclideanSpace ℝ (Fin n))) (x y : ℕ → (EuclideanSpace ℝ (Fin n)))
  (feq : f = fun x : (EuclideanSpace ℝ (Fin n)) => (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖₂ ^ 2)
  (f'eq : f' = fun x : (EuclideanSpace ℝ (Fin n)) => WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x - b)))
  (heq : h = fun y => μ • ‖y‖₁) (teq : t = 1 / L)
  (Leq : L = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (Aᵀ * A)‖₊)
  (minphi : IsMinOn (f + h) Set.univ xm)
  (ori : x 0 = x₀)
  (update1 : ∀ (k : ℕ), y k = x k - t • f' (x k))
  (update2 : ∀ (k : ℕ), x (k + 1) =
    fun i : Fin n => (Real.sign (y k i) * (max (abs (y k i) - t * μ) 0)))

instance {A : Matrix (Fin m) (Fin n) ℝ} {b : (Fin m) → ℝ} {μ : ℝ} {μpos : 0 < μ} {Ane0 : A ≠ 0}
    {x₀ : (EuclideanSpace ℝ (Fin n))} (p : LASSO A b μ μpos Ane0 x₀) :
    proximal_gradient_method p.f p.h p.f' x₀ where
  xm := p.xm
  t := p.t
  x := p.x
  L := p.L
  fconv := by
    rw [p.feq]; apply affine_sq_convex
  hconv := by
    rw [p.heq]; exact ConvexOn.smul (le_of_lt μpos) norm_one_convex
  h₁ : ∀ x₁ : (EuclideanSpace ℝ (Fin n)), HasGradientAt p.f (p.f' x₁) x₁ := by
    rw [p.feq, p.f'eq]
    exact (fun x => affine_sq_gradient x)
  h₂ : LipschitzWith p.L p.f' := by
    rw [lipschitzWith_iff_norm_sub_le]; intro x y
    rw [p.f'eq]; simp
    have hdiff : WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b)) - WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ y.ofLp - b))
        = WithLp.toLp 2 ((Aᵀ * A) *ᵥ (x - y).ofLp) := by
      rw [← WithLp.toLp_sub]
      congr 1
      simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hdiff]
    rw [p.Leq]; simp
    rw [← Matrix.toLpLin_mul 2 2 2 Aᵀ A]
    exact Matrix.l2_opNorm_mulVec (Aᵀ * A) (x - y)
  h₃ : ContinuousOn p.h univ := by
    rw [ContinuousOn]
    intro x _
    rw [continuousWithinAt_univ, ContinuousAt_iff_Convergence]
    intro ε εpos
    use ε / n / μ; constructor
    have delta_pos : 0 < ε / n / μ := by
      apply div_pos; apply div_pos; linarith; simp; linarith
    use delta_pos
    intro y ydist
    rw [p.heq]; simp; rw [← mul_sub, ← sum_sub_distrib]
    have le (i : Fin n) : |(|y i|) - (|x i|)| ≤ ε / n / μ := by
      rw [EuclideanSpace.norm_eq] at ydist; rw [Real.sqrt_le_iff] at ydist
      have aux : ‖(x - y) i‖ ^ 2 ≤ (ε / n / μ) ^ 2 := by
        calc
          ‖(x - y) i‖ ^ 2 = Finset.sum {i} fun i ↦ ‖(x - y) i‖ ^ 2 := by simp
          _ ≤ Finset.sum Finset.univ fun i ↦ ‖(x - y) i‖ ^ 2 := by
            apply sum_le_sum_of_subset_of_nonneg; simp
            intro j _ _; apply sq_nonneg
          _ ≤ (ε / n / μ) ^ 2 := ydist.2
      calc
        |(|y i|) - (|x i|)| ≤ ‖(x - y) i‖ := by
          simp; rw [abs_sub_comm]; apply abs_abs_sub_abs_le_abs_sub
        _ ≤ (ε / n / μ) := by
          rw [sq_le_sq] at aux
          have : |ε / n / μ| = ε / n / μ := by rw [abs_eq_self]; linarith
          rw [← this]; simp at aux; exact aux
    rw [abs_mul]
    calc
      |μ| * |Finset.sum Finset.univ fun i ↦ (|y i| - |x i|)| ≤
          |μ| * Finset.sum Finset.univ fun i ↦ |(|y i| - |x i|)| := by
        rw [mul_le_mul_iff_of_pos_left (abs_pos.mpr (ne_of_gt μpos))]
        simpa using Finset.abs_sum_le_sum_abs (fun i => |y i| - |x i|) Finset.univ
      _ ≤ |μ| * (n * (ε / n / μ)) := by
        rw [mul_le_mul_iff_of_pos_left (abs_pos.mpr (ne_of_gt μpos))]
        calc
          (Finset.sum Finset.univ fun i ↦ |(|y i| - |x i|)|) ≤
              (Finset.sum Finset.univ (fun _ ↦ (ε / n / μ))) := by
            apply Finset.sum_le_sum
            exact fun i _ => le i
          _ = (n * (ε / n / μ)) := by simp
      _ = ε := by
        rw [abs_of_pos μpos]
        have hn : (n : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero n
        field_simp [ne_of_gt μpos, hn]
  minphi : IsMinOn (p.f + p.h) Set.univ p.xm := p.minphi
  tpos : 0 < p.t := by
    rw [p.teq]; simp
    rw [p.Leq]; simp
    rw [← Matrix.toLpLin_mul 2 2 2 Aᵀ A]
    intro hzero
    apply Ane0
    apply Transpose_mul_self_eq_zero.mp
    exact (Matrix.toLpLin 2 2).injective (by simpa using hzero)
  step : p.t ≤ 1 / p.L := by rw [p.teq]
  ori : p.x 0 = x₀ := p.ori
  hL : p.L > (0 : ℝ) := by
    rw [p.Leq]; simp
    rw [← Matrix.toLpLin_mul 2 2 2 Aᵀ A]
    intro hzero
    apply Ane0
    apply Transpose_mul_self_eq_zero.mp
    exact (Matrix.toLpLin 2 2).injective (by simpa using hzero)
  update : ∀ (k : ℕ), prox_prop (p.t • p.h) (p.x k - p.t • p.f' (p.x k)) (p.x (k + 1)) := by
    intro k
    apply norm_one_proximal
    · rw [p.heq]
    · rw [p.teq]; simp
      rw [p.Leq]; simp
      rw [← Matrix.toLpLin_mul 2 2 2 Aᵀ A]
      intro hzero
      apply Ane0
      apply Transpose_mul_self_eq_zero.mp
      exact (Matrix.toLpLin 2 2).injective (by simpa using hzero)
    · linarith
    · intro i; rw [p.update2 k, p.update1 k]

/- convergence of LASSO -/

variable {A : Matrix (Fin m) (Fin n) ℝ} {b : (Fin m) → ℝ} {μ : ℝ} {μpos : 0 < μ} {Ane0 : A ≠ 0}
variable {x₀ : (EuclideanSpace ℝ (Fin n))}
variable {alg : LASSO A b μ μpos Ane0 x₀}

theorem LASSO_converge : ∀ (k : ℕ+), (alg.f (alg.x k) + alg.h (alg.x k)
    - alg.f alg.xm - alg.h alg.xm) ≤ alg.L / (2 * k) * ‖x₀ - alg.xm‖ ^ 2 := by
  intro k
  have h₁ : alg.f (alg.x k) + alg.h (alg.x k) - alg.f alg.xm - alg.h alg.xm =
      alg.f (proximal_gradient_method.x alg.f alg.h alg.f' x₀ k)
      + alg.h (proximal_gradient_method.x alg.f alg.h alg.f' x₀ k)
      - alg.f (proximal_gradient_method.xm alg.f alg.h alg.f' x₀)
      - alg.h (proximal_gradient_method.xm alg.f alg.h alg.f' x₀) := rfl
  have h₂ : 1 / (2 * k * alg.t) * ‖x₀ - alg.xm‖ ^ 2 =
      1 / (2 * k * proximal_gradient_method.t alg.f alg.h alg.f' x₀)
      * ‖x₀ - proximal_gradient_method.xm alg.f alg.h alg.f' x₀‖ ^ 2 := rfl
  have h₃ : alg.L / (2 * k) = 1 / (2 * k * alg.t) := by
    rw [alg.teq]; field_simp
  rw [h₁, h₃, h₂]
  apply proximal_gradient_method_converge k

end LASSO
