/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.BoundaryLayerTools
import SingularPerturbation.Framework.OneDim.PartitionWall

/-! Regularity of integrating-factor outer solutions over piecewise `C¹` sources.
Adapted FTC and integrating factor steps from `BoundaryLayerTools.lean`. -/

set_option autoImplicit false

namespace M7a1D.Transmission.Piecewise

open Set M7a1D.Asymptotics
open scoped Interval

noncomputable section

variable {D : Domain1D} {s g : ℝ} {a b f : ℝ → ℝ}

theorem primitiveOnSide {q : ℝ → ℝ} (hq : ContinuousOn q D.closed)
    {x : ℝ} (hs : s ∈ D.closed) (hx : x ∈ D.closed) :
    HasDerivWithinAt (fun y => ∫ t in s..y, q t) (q x) D.closed x := by
  have hsub : [[s, x]] ⊆ D.closed :=
    Icc_subset_Icc (le_min hs.1 hx.1) (max_le hs.2 hx.2)
  let _ : Fact (x ∈ Icc D.a D.b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc D.a D.b) (t := Icc D.a D.b)
    ((hq.mono hsub).intervalIntegrable)
    (hq.stronglyMeasurableAtFilter_nhdsWithin isClosed_Icc.measurableSet x) (hq x hx)

def outerSlope (s g : ℝ) (a b f : ℝ → ℝ) (x : ℝ) :=
  (b x * reducedLinearODE s g a b f x - f x) / a x

theorem outerDerivative (hs : s ∈ D.closed) (ha : ContinuousOn a D.closed)
    (hb : ContinuousOn b D.closed) (hf : ContinuousOn f D.closed)
    (hn : ∀ x ∈ D.closed, a x ≠ 0) {x : ℝ} (hx : x ∈ D.closed) :
    HasDerivWithinAt (reducedLinearODE s g a b f) (outerSlope s g a b f x) D.closed x := by
  let P := fun y => ∫ t in s..y, b t / a t
  have hP (z : ℝ) (hz : z ∈ D.closed) : HasDerivWithinAt P (b z / a z) D.closed z :=
    primitiveOnSide (hb.div ha hn) hs hz
  have hPc : ContinuousOn P D.closed := fun z hz => (hP z hz).continuousWithinAt
  have hQ : ContinuousOn (fun z => Real.exp (-P z) * (-(f z / a z))) D.closed :=
    (Real.continuous_exp.comp_continuousOn hPc.neg).mul (hf.div ha hn).neg
  apply (((hP x hx).exp).mul ((primitiveOnSide hQ hs hx).const_add g)).congr_deriv
  have hcancel : Real.exp (P x) * Real.exp (-P x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc (Real.exp (P x)) (Real.exp (-P x)), hcancel, one_mul]
  dsimp only [outerSlope, reducedLinearODE, P]
  ring

structure OuterRegular (p : Grid D) (s g : ℝ) (a b f : ℝ → ℝ) : Prop where
  anchor : reducedLinearODE s g a b f s = g
  smooth : ContDiffOn ℝ 1 (reducedLinearODE s g a b f) D.closed
  first : ∀ x ∈ D.closed, HasDerivWithinAt (reducedLinearODE s g a b f)
    (outerSlope s g a b f x) D.closed x
  equation : ∀ x ∈ D.closed, -a x * outerSlope s g a b f x + b x * reducedLinearODE s g a b f x = f x
  piece : ∀ i, i < p.n → ContDiffOn ℝ 1 (outerSlope s g a b f) (p.cell i)
  second : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, i < p.n → ∀ x ∈ p.cell i,
    HasDerivWithinAt (outerSlope s g a b f) (derivWithin (outerSlope s g a b f) (p.cell i) x)
      (p.cell i) x ∧ |derivWithin (outerSlope s g a b f) (p.cell i) x| ≤ B
  glue : ∀ i, i + 1 < p.n → derivWithin (reducedLinearODE s g a b f) (p.cell i) (p.t (i + 1)) =
    derivWithin (reducedLinearODE s g a b f) (p.cell (i + 1)) (p.t (i + 1))

theorem outerRegular (p : Grid D) (g : ℝ) (hs : s ∈ D.closed)
    (ha : ContDiffOn ℝ 1 a D.closed) (hb : ContDiffOn ℝ 1 b D.closed)
    (hf : ContinuousOn f D.closed) (hp : ∀ i, i < p.n → ContDiffOn ℝ 1 f (p.cell i))
    (hn : ∀ x ∈ D.closed, a x ≠ 0) : OuterRegular p s g a b f := by
  let V := reducedLinearODE s g a b f
  let w := outerSlope s g a b f
  have hV (x : ℝ) (hx : x ∈ D.closed) : HasDerivWithinAt V (w x) D.closed x :=
    outerDerivative hs ha.continuousOn hb.continuousOn hf hn hx
  have cV : ContinuousOn V D.closed := fun x hx => (hV x hx).continuousWithinAt
  have cw : ContinuousOn w D.closed := ((hb.continuousOn.mul cV).sub hf).div ha.continuousOn hn
  have dV : ContDiffOn ℝ 1 V D.closed := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc D.hab)).2
    exact ⟨fun x hx => (hV x hx).differentiableWithinAt,
      cw.congr fun x hx => (hV x hx).derivWithin (uniqueDiffOn_Icc D.hab x hx)⟩
  have dw (i : ℕ) (hi : i < p.n) : ContDiffOn ℝ 1 w (p.cell i) :=
    (((hb.mul dV).mono (p.subset hi)).sub (hp i hi)).div (ha.mono (p.subset hi))
      (fun x hx => hn x (p.subset hi hx))
  refine ⟨reducedLinearODE_anchor _ _ _ _ _, dV, hV, ?_, dw, ?_, ?_⟩
  · intro x hx
    unfold outerSlope
    field_simp [hn x hx]
    ring
  · have bounds (i : Fin p.n) : ∃ C : ℝ, ∀ x ∈ p.cell i.val,
        ‖derivWithin w (p.cell i.val) x‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn
        ((dw i.val i.isLt).continuousOn_derivWithin (uniqueDiffOn_Icc (p.step _ i.isLt)) le_rfl)
    choose C hC using bounds
    obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro i hi x hx
    refine ⟨((dw i hi).differentiableOn (by decide) x hx).hasDerivWithinAt, ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC ⟨i, hi⟩ x hx).trans ((hB (Set.mem_range_self (⟨i, hi⟩ : Fin p.n))).trans (le_max_right _ _))
  · intro i hi
    have hl : i < p.n := Nat.lt_of_succ_lt hi
    have l : p.t (i + 1) ∈ p.cell i := ⟨(p.step i hl).le, le_rfl⟩
    have r : p.t (i + 1) ∈ p.cell (i + 1) := ⟨le_rfl, (p.step _ hi).le⟩
    have h := hV _ (p.subset hl l)
    exact ((h.mono (p.subset hl)).derivWithin (uniqueDiffOn_Icc (p.step _ hl) _ l)).trans
      ((h.mono (p.subset hi)).derivWithin (uniqueDiffOn_Icc (p.step _ hi) _ r)).symm

/-- Closed-cell piecewise `C¹` source regularity implies `OuterRegular` without needing a separate
closed-side continuity assumption. -/
theorem outerRegular_of_piecewise (p : Grid D) (g : ℝ) (hs : s ∈ D.closed)
    (ha : ContDiffOn ℝ 1 a D.closed) (hb : ContDiffOn ℝ 1 b D.closed)
    (hp : ∀ i, i < p.n → ContDiffOn ℝ 1 f (p.cell i))
    (hn : ∀ x ∈ D.closed, a x ≠ 0) : OuterRegular p s g a b f :=
  outerRegular p g hs ha hb (p.continuousOn_of_piecewise fun i hi => (hp i hi).continuousOn) hp hn

end
end M7a1D.Transmission.Piecewise
