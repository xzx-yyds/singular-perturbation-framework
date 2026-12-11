/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework

/-! Regression for the sign of a nonzero prescribed flux jump. -/

namespace DriftTransmissionExample

open M7a1D Set

private noncomputable def L : Domain1D := ⟨0, 1 / 2, by norm_num⟩
private noncomputable def R : Domain1D := ⟨1 / 2, 1, by norm_num⟩

private def affineJet (D : Domain1D) (m c : ℝ) :
    StrongSpaceC2On D (fun x => m * x + c) where
  fx := fun _ => m
  fxx := fun _ => 0
  deriv x _ := by
    simpa using (((hasDerivAt_id x).const_mul m).add_const c).hasDerivWithinAt
  deriv2 x _ := hasDerivWithinAt_const x D.closed m
  continuous_fxx := continuousOn_const

/-- The solutions from the existence theorem have interface value `-1/4` on both sides. -/
theorem unit_jump_midpoint :
    ∃ uL uR,
      Nonempty (DriftTransmissionSolution L R 1 1 1 1 1 0 0
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) uL uR) ∧
      uL L.b = -(1 / 4) ∧ uR R.a = -(1 / 4) := by
  obtain ⟨uL, uR, hu, huniq⟩ := elliptic_1d_drift_transmission_exists_unique
    (L := L) (R := R) (νL := 1) (νR := 1) (κL := 1) (κR := 1)
    (jump := 1) (gL := 0) (gR := 0)
    (aL := fun _ => 0) (aR := fun _ => 0) (bL := fun _ => 0) (bR := fun _ => 0)
    (fL := fun _ => 0) (fR := fun _ => 0) rfl
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    contDiffOn_const contDiffOn_const continuousOn_const continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) continuousOn_const continuousOn_const
  let vL := fun x : ℝ => -(1 / 2) * x + 0
  let vR := fun x : ℝ => (1 / 2) * x - 1 / 2
  have V : DriftTransmissionSolution L R 1 1 1 1 1 0 0
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) vL vR := by
    refine ⟨affineJet L (-(1 / 2)) 0, affineJet R (1 / 2) (-(1 / 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [vL, L]
    · norm_num [vR, R]
    · norm_num [vL, vR, L, R]
    · norm_num [driftFluxJumpResidual, affineJet]
    · intro x _
      simp [affineJet]
    · intro x _
      simp [affineJet]
  obtain ⟨hl, hr⟩ := huniq vL vR V
  have hL : L.b ∈ L.closed := ⟨L.hab.le, le_rfl⟩
  have hR : R.a ∈ R.closed := ⟨le_rfl, R.hab.le⟩
  refine ⟨uL, uR, hu, (hl hL).trans ?_, (hr hR).trans ?_⟩
  · norm_num [vL, L]
  · norm_num [vR, R]

#print axioms unit_jump_midpoint

end DriftTransmissionExample
