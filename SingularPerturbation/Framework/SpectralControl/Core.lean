/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.TwoDim.Core

namespace M6bSpecCtrl

open Set
noncomputable section

inductive DecayMode where
  | continuous
  | discrete

/-- Continuous rates are positive; discrete multipliers belong to `[0,1)`. -/
def AdmissibleDecayRate (mode : DecayMode) (rate : ℝ) : Prop :=
  match mode with
  | .continuous => 0 < rate
  | .discrete => rate ∈ Ico 0 1

/-- No uniformity in `ε` is built into a fixed-parameter certificate. -/
structure FixedEpsExpStable (mode : DecayMode) (ε : ℝ) (Estimate : ℝ → ℝ → Prop) where
  epsilon_pos : 0 < ε
  C : ℝ
  rate : ℝ
  C_pos : 0 < C
  rate_valid : AdmissibleDecayRate mode rate
  estimate : Estimate C rate

/-- The same `C` and `rate` apply over the whole parameter interval. -/
structure UniformEpsExpStable (mode : DecayMode) (ε₀ : ℝ) (Estimate : ℝ → ℝ → ℝ → Prop) where
  epsilon0_pos : 0 < ε₀
  C : ℝ
  rate : ℝ
  C_pos : 0 < C
  rate_valid : AdmissibleDecayRate mode rate
  estimate : ∀ ε ∈ Ioc 0 ε₀, Estimate ε C rate

/-- The interface location is prescribed; the interface value is the inversion target. -/
structure GivenInterfaceValueControlRole where
  prescribedInterface : ℝ → ℝ
  targetInterfaceValue : ℝ → ℝ → ℝ

/-- The target is a position, to be compared with the unknown front of a solution. -/
structure FreeFrontPositionControlRole where
  targetFrontPosition : ℝ → ℝ

inductive M6bHonestyTag where
  | unconditionalClosedFormOrComparison
  | conditionalContractImplication
  | orderUnitSpectralContract
  | generalNonlinearNotConstructed

structure HonestM6bDispatch (Target : Prop) where
  outcome : M7a1D.DispatchOutcome Target
  tag : M6bHonestyTag
  upstream2D : Option M6a2D.Existence2DHonestyTag
  notConstructed : tag = .generalNonlinearNotConstructed → outcome.isMissing = true

def C0ZeroDirichletCone (D : M7a1D.Domain1D) : Set (ℝ → ℝ) :=
  {u | ContinuousOn u D.closed ∧ u D.a = 0 ∧ u D.b = 0 ∧ ∀ x ∈ D.closed, 0 ≤ u x}

theorem c0_zero_dirichlet_positive_cone_empty_interior (D : M7a1D.Domain1D)
    {u : ℝ → ℝ} (hu : u ∈ C0ZeroDirichletCone D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℝ → ℝ, ContinuousOn v D.closed ∧ v D.a = 0 ∧ v D.b = 0 ∧
      (∀ x ∈ D.closed, |v x - u x| < δ) ∧ ∃ x ∈ D.interior, v x < 0 := by
  obtain ⟨hc, ha, hb, _⟩ := hu
  have hca := hc D.a ⟨le_rfl, D.hab.le⟩
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousWithinAt_iff.mp hca (δ / 4) (by positivity)
  let x := D.a + min (r / 2) ((D.b - D.a) / 2)
  have hs : 0 < (D.b - D.a) / 2 := by linarith [D.hab]
  have hx : x ∈ D.interior := ⟨by dsimp [x]; linarith [lt_min (show 0 < r / 2 by positivity) hs],
    by dsimp [x]; linarith [min_le_right (r / 2) ((D.b - D.a) / 2), D.hab]⟩
  have hdist : dist x D.a < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    dsimp [x]
    linarith [min_le_left (r / 2) ((D.b - D.a) / 2)]
  have huv := hsmall (Ioo_subset_Icc_self hx) hdist
  rw [Real.dist_eq, ha, sub_zero] at huv
  let m := min (x - D.a) (D.b - x)
  have hm : 0 < m := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  let g (y : ℝ) := min (δ / 2) ((δ / 2 / m) * min (y - D.a) (D.b - y))
  have hcg : Continuous g := by unfold g; fun_prop
  have hga : g D.a = 0 := by simp [g, min_eq_left (sub_nonneg.mpr D.hab.le), hδ.le, div_nonneg]
  have hgb : g D.b = 0 := by simp [g, min_eq_right (sub_nonneg.mpr D.hab.le), hδ.le, div_nonneg]
  have hgx : g x = δ / 2 := by
    change min (δ / 2) (δ / 2 / m * m) = δ / 2
    rw [div_mul_cancel₀ _ hm.ne', min_self]
  refine ⟨fun y => u y - g y, hc.sub hcg.continuousOn, by simp [ha, hga],
    by simp [hb, hgb], ?_, x, hx, ?_⟩
  · intro y hy
    have hgy : 0 ≤ g y := le_min (by positivity)
      (mul_nonneg (by positivity) (le_min (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)))
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hgy]
    exact (min_le_left _ _).trans_lt (by linarith)
  · change u x - g x < 0
    rw [hgx]
    linarith [le_abs_self (u x)]

/-- The interior positivity follows from the slope bound and is not a separate field. -/
structure HasBoundaryHopfSlope (D : M7a1D.Domain1D) (ψ : ℝ → ℝ) (c : ℝ) : Prop where
  c_pos : 0 < c
  bound : ∀ x ∈ D.closed, c * min (x - D.a) (D.b - x) ≤ ψ x
  left_zero : ψ D.a = 0
  right_zero : ψ D.b = 0

theorem HasBoundaryHopfSlope.interior_pos {D ψ c} (H : HasBoundaryHopfSlope D ψ c)
    {x : ℝ} (hx : x ∈ D.interior) : 0 < ψ x :=
  (mul_pos H.c_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).trans_le
    (H.bound x (Ioo_subset_Icc_self hx))

def InPsiWeightedBall (D : M7a1D.Domain1D) (ψ : ℝ → ℝ) (M : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ x ∈ D.closed, |v x| ≤ M * ψ x

private theorem segment_abs_bound {a b M : ℝ} {v v' : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn v (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x ∧ |v' x| ≤ M) :
    |v b - v a| ≤ M * (b - a) := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope v v' hab hc (fun x hx => (hd x hx).1)
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at he
  rw [← he, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (hd x hx).2 (sub_nonneg.mpr hab.le)

theorem c1_zero_dirichlet_in_psi_weighted_space {D : M7a1D.Domain1D} {ψ v v' : ℝ → ℝ}
    {c M : ℝ} (H : HasBoundaryHopfSlope D ψ c) (hc : ContinuousOn v D.closed)
    (hd : ∀ x ∈ D.interior, HasDerivAt v (v' x) x ∧ |v' x| ≤ M)
    (ha : v D.a = 0) (hb : v D.b = 0) : InPsiWeightedBall D ψ (M / c) v := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hl
  · simp [ha, H.left_zero]
  rcases hx.2.eq_or_lt with rfl | hr
  · simp [hb, H.right_zero]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hd x ⟨hl, hr⟩).2
  have hL := segment_abs_bound hl (hc.mono (Icc_subset_Icc le_rfl hr.le))
    (fun y hy => hd y ⟨hy.1, hy.2.trans hr⟩)
  rw [ha, sub_zero] at hL
  have hR := segment_abs_bound hr (hc.mono (Icc_subset_Icc hl.le le_rfl))
    (fun y hy => hd y ⟨hl.trans hy.1, hy.2⟩)
  rw [hb, zero_sub, abs_neg] at hR
  calc
    |v x| ≤ M * min (x - D.a) (D.b - x) := by rw [mul_min_of_nonneg _ _ hM]; exact le_min hL hR
    _ = (M / c) * (c * min (x - D.a) (D.b - x)) := by rw [← mul_assoc, div_mul_cancel₀ _ H.c_pos.ne']
    _ ≤ (M / c) * ψ x := mul_le_mul_of_nonneg_left (H.bound x hx) (div_nonneg hM H.c_pos.le)

theorem c1_zero_dirichlet_ball_inside_psi_positive_cone {D : M7a1D.Domain1D} {ψ v v' : ℝ → ℝ}
    {c M : ℝ} (H : HasBoundaryHopfSlope D ψ c) (hψ : ContinuousOn ψ D.closed)
    (hc : ContinuousOn v D.closed) (hd : ∀ x ∈ D.interior, HasDerivAt v (v' x) x ∧ |v' x| ≤ M)
    (ha : v D.a = 0) (hb : v D.b = 0) (hMc : M < c) :
    (ψ + v) ∈ C0ZeroDirichletCone D ∧
    ∀ x ∈ D.closed, (1 - M / c) * ψ x ≤ ψ x + v x := by
  have hB := c1_zero_dirichlet_in_psi_weighted_space H hc hd ha hb
  have hlow (x : ℝ) (hx : x ∈ D.closed) : (1 - M / c) * ψ x ≤ ψ x + v x := by
    have h := (abs_le.mp (hB x hx)).1
    linarith only [h, show (1 - M / c) * ψ x = ψ x - M / c * ψ x by ring]
  refine ⟨⟨hψ.add hc, by simp [H.left_zero, ha], by simp [H.right_zero, hb], ?_⟩, hlow⟩
  intro x hx
  have hnn := (mul_nonneg H.c_pos.le (le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))).trans (H.bound x hx)
  exact (mul_nonneg (sub_nonneg.mpr ((div_lt_one H.c_pos).mpr hMc).le) hnn).trans (hlow x hx)

/-- Interior positivity alone gives neither a Hopf slope nor domination of the sine mode. -/
theorem interior_positive_x2_1mx2_fails_hopf_slope_and_dominance :
    let ψ : ℝ → ℝ := fun x => x ^ 2 * (1 - x) ^ 2
    ψ 0 = 0 ∧ ψ 1 = 0 ∧ (∀ x ∈ Ioo 0 1, 0 < ψ x) ∧
      (¬ ∃ c > 0, ∀ x ∈ Icc 0 1, c * min x (1 - x) ≤ ψ x) ∧
      (¬ ∃ M : ℝ, ∀ x ∈ Icc 0 1, Real.sin (Real.pi * x) ≤ M * ψ x) := by
  dsimp
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 1) : x ^ 2 * (1 - x) ^ 2 ≤ x ^ 2 := by
    calc
      x ^ 2 * (1 - x) ^ 2 ≤ x ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]) (sq_nonneg _)
      _ = x ^ 2 := mul_one _
  refine ⟨by norm_num, by norm_num, fun x hx => mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _), ?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    let x := min (c / 2) (1 / 4)
    have hx : 0 < x := lt_min (by positivity) (by norm_num)
    have hx₁ : x ≤ 1 / 4 := min_le_right _ _
    have hxc : x < c := (min_le_left _ _).trans_lt (by linarith)
    have hi : x ∈ Icc 0 1 := ⟨hx.le, by linarith⟩
    have hh := h x hi
    rw [min_eq_left (by linarith)] at hh
    exact (not_lt_of_ge (hh.trans (hsmall x hi))) (by nlinarith [mul_pos (sub_pos.mpr hxc) hx])
  · rintro ⟨M, h⟩
    let x : ℝ := min (1 / (|M| + 1)) (1 / 4)
    have hM : 0 < |M| + 1 := by positivity
    have hx : 0 < x := lt_min (by positivity) (by norm_num)
    have hx₁ : x ≤ 1 / 4 := min_le_right _ _
    have hi : x ∈ Icc 0 1 := ⟨hx.le, by linarith⟩
    have hxM : (|M| + 1) * x ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hM).mp (min_le_left _ _)
    have hj := Real.mul_le_sin (show 0 ≤ Real.pi * x by positivity)
      (show Real.pi * x ≤ Real.pi / 2 by nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 1 / 2 - x by linarith)])
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [heq] at hj
    have hh := calc
      2 * x ≤ Real.sin (Real.pi * x) := hj
      _ ≤ M * (x ^ 2 * (1 - x) ^ 2) := h x hi
      _ ≤ |M| * (x ^ 2 * (1 - x) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
      _ ≤ |M| * x ^ 2 := mul_le_mul_of_nonneg_left (hsmall x hi) (abs_nonneg M)
    nlinarith [mul_le_mul_of_nonneg_right hxM hx.le]

end


end M6bSpecCtrl
