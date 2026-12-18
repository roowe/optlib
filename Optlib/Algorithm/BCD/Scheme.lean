/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Convex.Deriv
public import Optlib.Function.KL
public import Optlib.Function.Proximal
public import Optlib.Differential.Subdifferential
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

/-!
# Block Coordinate Descent

## Main results

This file mainly concentrates on the scheme of the block coordinate descent method.

- We give the definition of gradient on prod space.
- We define the problem type of BCD method and the update scheme of BCD method.
- We prove the Lipschitz continuity of the gradient of the coordinates.

-/

section diff

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {H : WithLp 2 (E × F) → ℝ}

lemma diff_from_l2 (h : Differentiable ℝ H) :
    Differentiable ℝ (fun p : E × F => H (WithLp.toLp 2 p)) := by
  apply Differentiable.comp h
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable

theorem diff_prod₁ (h : Differentiable ℝ H) (y : F) :
    Differentiable ℝ (fun x ↦ H (WithLp.toLp 2 (x, y))) := by
  have hpair : Differentiable ℝ (fun x : E => (x, y)) :=
    differentiable_id.prodMk (differentiable_const y)
  exact h.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable.comp hpair)

theorem diff_prod₂ (h : Differentiable ℝ H) (x : E) :
    Differentiable ℝ (fun y ↦ H (WithLp.toLp 2 (x, y))) := by
  have hpair : Differentiable ℝ (fun y : F => (x, y)) :=
    (differentiable_const x).prodMk differentiable_id
  exact h.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable.comp hpair)

end diff

noncomputable section prod_grad

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {H : WithLp 2 (E × F) → ℝ} {x : E} {y : F} {z : WithLp 2 (E × F)} {l : NNReal}

open Set Bornology Filter BigOperators Topology

/- The gradient of the first component -/
def grad_fst (H : WithLp 2 (E × F) → ℝ) (y : F) : E → E :=
  gradient (fun t ↦ H (WithLp.toLp 2 (t, y)))

/- The gradient function of the second component -/
def grad_fun_fst (H : WithLp 2 (E × F) → ℝ) := fun (x, y) ↦ (grad_fst H y x)

/- The gradient of the second component -/
def grad_snd (H : WithLp 2 (E × F) → ℝ) (x : E) : F → F :=
  gradient (fun t ↦ H (WithLp.toLp 2 (x, t)))

/- The gradient function of the second component -/
def grad_fun_snd (H : WithLp 2 (E × F) → ℝ) := fun (x, y) ↦ (grad_snd H x y)

/- The gradient of the prod domain -/
def grad_comp (H : WithLp 2 (E × F) → ℝ) (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
    WithLp.toLp 2 (grad_fst H (WithLp.snd z) (WithLp.fst z),
      grad_snd H (WithLp.fst z) (WithLp.snd z))

/- The gradient function of the prod domain -/
def grad_fun_comp (H : WithLp 2 (E × F) → ℝ) := fun z ↦ (grad_comp H z)

theorem grad_fst_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    WithLp.fst (gradient H z) = grad_fst H (WithLp.snd z) (WithLp.fst z) := by
  let x := WithLp.fst z
  let y := WithLp.snd z
  have h₁ : HasGradientAt (fun t ↦ H (WithLp.toLp 2 (t, y))) (grad_fst H y x) x := by
    apply DifferentiableAt.hasGradientAt
    apply diff_prod₁ h
  have h₂ : HasGradientAt (fun t ↦ H (WithLp.toLp 2 (t, y))) (WithLp.fst (gradient H z)) x := by
    have h₃ : HasGradientAt H (gradient H z) z := DifferentiableAt.hasGradientAt (h z)
    have hcont : ContinuousAt (fun t : E => WithLp.toLp 2 (t, y)) x := by
      have hpair : ContinuousAt (fun t : E => (t, y)) x :=
        continuousAt_id.prodMk continuousAt_const
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.continuousAt.comp hpair
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h₃ ⊢
    intro c hc
    refine (hcont.tendsto.eventually (h₃ hc)).mono ?_
    intro t ht
    have hz : WithLp.toLp 2 (x, y) = z := rfl
    rw [← hz] at ht
    rw [← WithLp.toLp_sub] at ht
    have hp : (t, y) - (x, y) = (t - x, 0) := by
      simp
    rw [hp] at ht
    rw [WithLp.prod_inner_apply] at ht
    rw [hz] at ht
    simpa only [inner_zero_right, add_zero, WithLp.norm_toLp_fst, WithLp.fst, hz] using ht
  exact HasGradientAt.unique h₂ h₁

theorem grad_snd_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    WithLp.snd (gradient H z) = grad_snd H (WithLp.fst z) (WithLp.snd z) := by
  let x := WithLp.fst z
  let y := WithLp.snd z
  have h₁ : HasGradientAt (fun t ↦ H (WithLp.toLp 2 (x, t))) (grad_snd H x y) y := by
    apply DifferentiableAt.hasGradientAt
    apply diff_prod₂ h
  have h₂ : HasGradientAt (fun t ↦ H (WithLp.toLp 2 (x, t))) (WithLp.snd (gradient H z)) y := by
    have h₃ : HasGradientAt H (gradient H z) z := DifferentiableAt.hasGradientAt (h z)
    have hcont : ContinuousAt (fun t : F => WithLp.toLp 2 (x, t)) y := by
      have hpair : ContinuousAt (fun t : F => (x, t)) y :=
        continuousAt_const.prodMk continuousAt_id
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.continuousAt.comp hpair
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h₃ ⊢
    intro c hc
    refine (hcont.tendsto.eventually (h₃ hc)).mono ?_
    intro t ht
    have hz : WithLp.toLp 2 (x, y) = z := rfl
    rw [← hz] at ht
    rw [← WithLp.toLp_sub] at ht
    have hp : (x, t) - (x, y) = (0, t - y) := by
      simp
    rw [hp] at ht
    rw [WithLp.prod_inner_apply] at ht
    rw [hz] at ht
    simpa only [inner_zero_right, zero_add, WithLp.norm_toLp_snd, WithLp.snd, hz] using ht
  exact HasGradientAt.unique h₂ h₁

theorem grad_eq_block_grad (h : Differentiable ℝ H) : gradient H = grad_fun_comp H := by
  ext z
  calc
    gradient H z = WithLp.toLp 2 (WithLp.fst (gradient H z), WithLp.snd (gradient H z)) := rfl
    _ = WithLp.toLp 2 (grad_fst H (WithLp.snd z) (WithLp.fst z),
          grad_snd H (WithLp.fst z) (WithLp.snd z)) := by
        rw [grad_fst_eq h, grad_snd_eq h]
    _ = grad_fun_comp H z := rfl

theorem lip_grad_fst_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_fst H (WithLp.snd z) (WithLp.fst z)) := by
  rw [lipschitzWith_iff_norm_sub_le] at *
  intro z z'
  calc
    _ = ‖WithLp.fst (gradient H z) - WithLp.fst (gradient H z')‖ := by
      rw [grad_fst_eq h, grad_fst_eq h]
    _ = ‖WithLp.fst (gradient H z - gradient H z')‖ := rfl
    _ ≤ ‖gradient H z - gradient H z'‖ :=
      WithLp.norm_fst_le (p := 2) E (gradient H z - gradient H z')
    _ ≤ _ := hl z z'

theorem lip_grad_snd_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_snd H (WithLp.fst z) (WithLp.snd z)) := by
  rw [lipschitzWith_iff_norm_sub_le] at *
  intro z z'
  calc
    _ = ‖WithLp.snd (gradient H z) - WithLp.snd (gradient H z')‖ := by
      rw [grad_snd_eq h, grad_snd_eq h]
    _ = ‖WithLp.snd (gradient H z - gradient H z')‖ := rfl
    _ ≤ ‖gradient H z - gradient H z'‖ :=
      WithLp.norm_snd_le (p := 2) E (gradient H z - gradient H z')
    _ ≤ _ := hl z z'

end prod_grad

noncomputable section algorithm

open Set Bornology Filter BigOperators Topology

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F]
variable {f : E → ℝ} {g : F → ℝ}
variable {H : (WithLp 2 (E × F)) → ℝ} {x0 : E} {y0 : F} {l : NNReal}

instance Proper_Prod : ProperSpace (WithLp 2 (E × F)) where
  isCompact_closedBall := by
    intro z r
    have hcomp : IsCompact (Metric.closedBall (WithLp.fst z) r ×ˢ
        Metric.closedBall (WithLp.snd z) r) :=
      (isCompact_closedBall (WithLp.fst z) r).prod
        (isCompact_closedBall (WithLp.snd z) r)
    have hcont : Continuous (fun p : E × F => WithLp.toLp 2 p) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous
    have himg : IsCompact ((fun p : E × F => WithLp.toLp 2 p) ''
        (Metric.closedBall (WithLp.fst z) r ×ˢ Metric.closedBall (WithLp.snd z) r)) :=
      hcomp.image hcont
    apply IsCompact.of_isClosed_subset himg Metric.isClosed_closedBall
    rintro w hw
    have hwnorm : ‖w - z‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    refine ⟨(WithLp.fst w, WithLp.snd w), ?_, rfl⟩
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · calc ‖WithLp.fst w - WithLp.fst z‖
          = ‖WithLp.fst (w - z)‖ := by rw [WithLp.sub_fst]
        _ ≤ ‖w - z‖ := WithLp.norm_fst_le (p := 2) E (w - z)
        _ ≤ r := hwnorm
    · calc ‖WithLp.snd w - WithLp.snd z‖
          = ‖WithLp.snd (w - z)‖ := by rw [WithLp.sub_snd]
        _ ≤ ‖w - z‖ := WithLp.norm_snd_le (p := 2) E (w - z)
        _ ≤ r := hwnorm

/--
  Assumption: f and g are lower semicontinuous, H is continuously differentiable
  ∇ H is l- Lipschitz continuous, f and g are lower bounded
-/
class ProblemData (f : E → ℝ) (g : F → ℝ) (H : (WithLp 2 (E × F)) → ℝ) (l : NNReal) : Prop where
  lbdf : BddBelow (f '' univ)
  lbdg : BddBelow (g '' univ)
  hf : LowerSemicontinuous f
  hg : LowerSemicontinuous g
  conf : ContDiff ℝ 1 H
  lpos : l > (0 : ℝ)
  lip : LipschitzWith l (gradient H)

/--
  The definition of block coordinate descent
-/
structure BCD (f : E → ℝ) (g : F → ℝ) (H : (WithLp 2 (E × F)) → ℝ) (l : NNReal)
    (x0 : E) (y0 : F) extends ProblemData f g H l where
  x : ℕ → E
  y : ℕ → F
  x0 : x 0 = x0
  y0 : y 0 = y0
  c : ℕ → ℝ
  d : ℕ → ℝ
  s₁ : ∀ k, prox_prop (c k • f) (x k - c k • (grad_fst H (y k) (x k))) (x (k + 1))
  s₂ : ∀ k, prox_prop (d k • g) (y k - d k • (grad_snd H (x (k + 1)) (y k))) (y (k + 1))

open BCD

/- the notation z in BCD -/
def BCD.z {self : BCD f g H l x0 y0} : ℕ → WithLp 2 (E × F) :=
  fun n ↦ WithLp.toLp 2 (self.x n, self.y n)

/- the notation ψ in BCD -/
def BCD.ψ {_ : BCD f g H l x0 y0} := fun z : WithLp 2 (E × F) ↦
  f (WithLp.fst z) + g (WithLp.snd z) + H z

variable {alg : BCD f g H l x0 y0}

omit [ProperSpace E] [ProperSpace F] in
lemma BCD.Hdiff {self : BCD f g H l x0 y0} : Differentiable ℝ H :=
    self.conf.differentiable one_ne_zero

omit [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F] in
lemma comp_norm_le (x : E) (y : F) : (‖x‖ ≤ ‖(x,y)‖) ∧ (‖y‖ ≤ ‖(x,y)‖) :=
  ⟨le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖⟩

omit [ProperSpace E] [ProperSpace F] in
lemma BCD.cpos (γ : ℝ) (hγ : γ > 1) (ck: ∀ k, alg.c k = 1 / (γ * l)): ∀ k, 0 < (alg.c k) := by
  intro k
  specialize ck k; rw [ck]
  apply div_pos; norm_num
  apply mul_pos; linarith[hγ]; apply alg.lpos

omit [ProperSpace E] [ProperSpace F] in
lemma BCD.dpos (γ : ℝ) (hγ : γ > 1) (dk: ∀ k, alg.d k = 1 / (γ * l)): ∀ k, 0 < (alg.d k) := by
  intro k
  specialize dk k; rw [dk]
  apply div_pos; norm_num
  apply mul_pos; linarith[hγ]; apply alg.lpos

omit [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F] in
private lemma sub_prod (x x1 : E) (y y1 : F) :
  WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x1, y1) =
    WithLp.toLp 2 (x - x1, y - y1) := rfl

/- Define the A^k_x -/
def BCD.A_kx k := (alg.c k)⁻¹ • (alg.x k - alg.x (k + 1)) - (grad_fst H (alg.y k) (alg.x k))

/- Define the A^k_y -/
def BCD.A_ky k := (alg.d k)⁻¹ • (alg.y k - alg.y (k + 1)) - (grad_snd H (alg.x (k + 1)) (alg.y k))

/- Define the A^k = (A^k_x, A^k_y) -/
def BCD.A_k (k : ℕ) : WithLp 2 (E × F) := WithLp.toLp 2 (alg.A_kx k, alg.A_ky k)

/- Define the gradient of A^k -/
def BCD.subdiff k := alg.A_k k + gradient H (WithLp.toLp 2 (alg.x (k + 1), alg.y (k + 1)))

end algorithm

section Assumption

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ}
variable {H : (WithLp 2 (E × F)) → ℝ} {x0 : E} {y0 : F} {l : NNReal}

theorem BCD.lip₁ {self : BCD f g H l x0 y0} : LipschitzWith l (grad_fun_comp H) := by
  obtain lip := self.lip
  rwa [grad_eq_block_grad self.Hdiff] at lip

/- coordinate Lipschitz continuous -/
theorem BCD.coordinate_lip {self : BCD f g H l x0 y0} : (∀ y, LipschitzWith l (grad_fst H y))
    ∧ (∀ x, LipschitzWith l (grad_snd H x)) := by
  have h : LipschitzWith l (grad_fun_comp H) := self.lip₁
  rw [lipschitzWith_iff_norm_sub_le] at h
  constructor
  · intro y
    rw [lipschitzWith_iff_norm_sub_le]
    intro x1 x2
    have h' := h (WithLp.toLp 2 (x1, y)) (WithLp.toLp 2 (x2, y))
    simp only [grad_fun_comp, grad_comp, WithLp.fst, WithLp.snd] at h'
    have h₁ := WithLp.norm_fst_le (p := 2) E
      (WithLp.toLp 2 (grad_fst H y x1, grad_snd H x1 y) -
        WithLp.toLp 2 (grad_fst H y x2, grad_snd H x2 y))
    have h₂ : ‖WithLp.toLp 2 (x1, y) - WithLp.toLp 2 (x2, y)‖ = ‖x1 - x2‖ := by
      rw [← WithLp.toLp_sub]
      simp [Prod.mk_sub_mk]
    calc ‖grad_fst H y x1 - grad_fst H y x2‖
        = ‖WithLp.fst (WithLp.toLp 2 (grad_fst H y x1, grad_snd H x1 y) -
            WithLp.toLp 2 (grad_fst H y x2, grad_snd H x2 y))‖ := by
            rw [WithLp.sub_fst]
            simp [WithLp.toLp_fst]
      _ ≤ ‖WithLp.toLp 2 (grad_fst H y x1, grad_snd H x1 y) -
            WithLp.toLp 2 (grad_fst H y x2, grad_snd H x2 y)‖ := h₁
      _ ≤ l * ‖WithLp.toLp 2 (x1, y) - WithLp.toLp 2 (x2, y)‖ := h'
      _ = l * ‖x1 - x2‖ := by rw [h₂]
  · intro x
    rw [lipschitzWith_iff_norm_sub_le]
    intro y1 y2
    have h' := h (WithLp.toLp 2 (x, y1)) (WithLp.toLp 2 (x, y2))
    simp only [grad_fun_comp, grad_comp, WithLp.fst, WithLp.snd] at h'
    have h₁ := WithLp.norm_snd_le (p := 2) E
      (WithLp.toLp 2 (grad_fst H y1 x, grad_snd H x y1) -
        WithLp.toLp 2 (grad_fst H y2 x, grad_snd H x y2))
    have h₂ : ‖WithLp.toLp 2 (x, y1) - WithLp.toLp 2 (x, y2)‖ = ‖y1 - y2‖ := by
      rw [← WithLp.toLp_sub]
      simp [Prod.mk_sub_mk]
    calc ‖grad_snd H x y1 - grad_snd H x y2‖
        = ‖WithLp.snd (WithLp.toLp 2 (grad_fst H y1 x, grad_snd H x y1) -
            WithLp.toLp 2 (grad_fst H y2 x, grad_snd H x y2))‖ := by
            rw [WithLp.sub_snd]
            simp [WithLp.toLp_snd]
      _ ≤ ‖WithLp.toLp 2 (grad_fst H y1 x, grad_snd H x y1) -
            WithLp.toLp 2 (grad_fst H y2 x, grad_snd H x y2)‖ := h₁
      _ ≤ l * ‖WithLp.toLp 2 (x, y1) - WithLp.toLp 2 (x, y2)‖ := h'
      _ = l * ‖y1 - y2‖ := by rw [h₂]

end Assumption
