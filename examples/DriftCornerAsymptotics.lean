/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework

open Set M7a1D M7a1D.Asymptotics

namespace DriftCornerAsymptotics

noncomputable section

private def L : Domain1D := ⟨0, 1, by norm_num⟩
private def R : Domain1D := ⟨1, 2, by norm_num⟩

-- A nonzero outer gap, unequal weights, and a fixed nonzero flux jump.
example : ∃ C ≥ 0, ∀ e : ℝ, 0 < e → ∀ u v,
    DriftTransmissionSolution L R e e 1 2 3 0 1 (fun _ => -1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) u v →
    (∀ x ∈ L.closed, |u x - compositeInteriorLayerL L R 1 2 (fun _ => -1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 e x| ≤ C * e) ∧
    (∀ x ∈ R.closed, |v x - compositeInteriorLayerR L R 1 2 (fun _ => -1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 e x| ≤ C * e) := by
  exact two_region_interior_layer_asymptotic_error (αL := 1) (αR := 1)
    rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

-- Restriction to an arbitrary cutoff; no positivity assumption on the cutoff is needed.
example (e₀ : ℝ) : ∃ C ≥ 0, ∀ e ∈ Ioc 0 e₀, ∀ u v,
    DriftTransmissionSolution L R e e 1 2 3 0 1 (fun _ => -1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) u v →
    (∀ x ∈ L.closed, |u x - compositeInteriorLayerL L R 1 2 (fun _ => -1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 e x| ≤ C * e) ∧
    (∀ x ∈ R.closed, |v x - compositeInteriorLayerR L R 1 2 (fun _ => -1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 e x| ≤ C * e) := by
  exact two_region_interior_layer_asymptotic_error_on_Ioc (αL := 1) (αR := 1)
    rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

-- The multipliers act on the corner jet's two actual endpoint slopes.
example {D : Domain1D} {t : ℝ} {w h : ℝ → ℝ}
    (A : M8bCoupledRoots.SingleCornerJet D t h) (W : StrongSpaceC2On D w)
    (ht : t ∈ D.interior) (hw : 0 ≤ w t) (hjump : A.fxL t ≤ A.fxR t) :
    (A.mulWeight W ht).fxL t ≤ (A.mulWeight W ht).fxR t := by
  apply sub_nonneg.mp
  rw [A.mulWeight_jump]
  exact mul_nonneg hw (sub_nonneg.mpr hjump)

end
end DriftCornerAsymptotics
