/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.OneDim.DriftDirichlet
import SingularPerturbation.Framework.OneDim.DriftTransmission
import SingularPerturbation.Framework.OneDim.TransmissionWeakComparison

/-! Closed-side jet algebra and one-dimensional exponential-layer estimates. -/

namespace M7a1D

open Set
noncomputable section

namespace StrongSpaceC2On

/-- The jet of the pointwise sum. -/
def add {D : Domain1D} {u v : ℝ → ℝ} (U : StrongSpaceC2On D u) (V : StrongSpaceC2On D v) :
    StrongSpaceC2On D (fun x => u x + v x) where
  fx := fun x => U.fx x + V.fx x
  fxx := fun x => U.fxx x + V.fxx x
  deriv x hx := (U.deriv x hx).add (V.deriv x hx)
  deriv2 x hx := (U.deriv2 x hx).add (V.deriv2 x hx)
  continuous_fxx := U.continuous_fxx.add V.continuous_fxx

/-- The jet of the pointwise difference. -/
def sub {D : Domain1D} {u v : ℝ → ℝ} (U : StrongSpaceC2On D u) (V : StrongSpaceC2On D v) :
    StrongSpaceC2On D (fun x => u x - v x) where
  fx := fun x => U.fx x - V.fx x
  fxx := fun x => U.fxx x - V.fxx x
  deriv x hx := (U.deriv x hx).sub (V.deriv x hx)
  deriv2 x hx := (U.deriv2 x hx).sub (V.deriv2 x hx)
  continuous_fxx := U.continuous_fxx.sub V.continuous_fxx

/-- Multiplication of a jet by a constant scalar. -/
def smul {D : Domain1D} {u : ℝ → ℝ} (k : ℝ) (U : StrongSpaceC2On D u) :
    StrongSpaceC2On D (fun x => k * u x) where
  fx := fun x => k * U.fx x
  fxx := fun x => k * U.fxx x
  deriv x hx := (U.deriv x hx).const_mul k
  deriv2 x hx := (U.deriv2 x hx).const_mul k
  continuous_fxx := U.continuous_fxx.const_mul k

/-- The jet of the pointwise negation. -/
def neg {D : Domain1D} {u : ℝ → ℝ} (U : StrongSpaceC2On D u) :
    StrongSpaceC2On D (fun x => -u x) where
  fx := fun x => -U.fx x
  fxx := fun x => -U.fxx x
  deriv x hx := (U.deriv x hx).neg
  deriv2 x hx := (U.deriv2 x hx).neg
  continuous_fxx := U.continuous_fxx.neg

/-- The affine jet with value `c` at `s` and slope `m`. -/
def affine (D : Domain1D) (c m s : ℝ) : StrongSpaceC2On D (fun x => c + m * (x - s)) where
  fx := fun _ => m
  fxx := fun _ => 0
  deriv x _ := (by
    simpa using (((hasDerivAt_id x).sub_const s).const_mul m).const_add c :
      HasDerivAt (fun y : ℝ => c + m * (y - s)) m x).hasDerivWithinAt
  deriv2 x _ := (hasDerivAt_const x m).hasDerivWithinAt
  continuous_fxx := continuousOn_const

end StrongSpaceC2On

namespace Asymptotics

/-- A sharp bound on a linear factor times an exponential. -/
theorem mul_exp_neg_mul_le {k : ℝ} (hk : 0 < k) (t : ℝ) :
    t * Real.exp (-k * t) ≤ 1 / (k * Real.exp 1) := by
  apply (le_div_iff₀ (mul_pos hk (Real.exp_pos 1))).mpr
  have h := mul_le_mul_of_nonneg_right (Real.mul_exp_neg_le_exp_neg_one (k * t))
    (Real.exp_pos 1).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← neg_mul] at h
  convert h using 1
  ring

/-- An exponential tail a fixed positive distance from its anchor is `O(ε)`. -/
theorem exp_neg_div_le {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    Real.exp (-L / ε) ≤ ε / L := by
  have h := Real.add_one_le_exp (L / ε)
  rw [neg_div, Real.exp_neg]
  calc
    (Real.exp (L / ε))⁻¹ ≤ (L / ε)⁻¹ := inv_anti₀ (div_pos hL hε) (by linarith)
    _ = ε / L := inv_div _ _

/-- A slower positive exponential absorbs a linear factor at the layer scale. -/
theorem scaled_mul_exp_absorb {rate μ : ℝ} (h : μ < rate) (t : ℝ) :
    t * Real.exp (-rate * t) ≤ Real.exp (-μ * t) / ((rate - μ) * Real.exp 1) := by
  have hsplit : -rate * t = -(rate - μ) * t + -μ * t := by ring
  have hmul := mul_le_mul_of_nonneg_right (mul_exp_neg_mul_le (sub_pos.mpr h) t)
    (Real.exp_pos (-μ * t)).le
  rw [hsplit, Real.exp_add, ← mul_assoc]
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm ((rate - μ) * Real.exp 1)⁻¹] using hmul

/-- Layer decaying to the right of `D.a`. -/
def leftExpLayer (D : Domain1D) (rate ε x : ℝ) : ℝ := Real.exp (-rate * (x - D.a) / ε)

/-- Layer decaying to the left of `D.b`. -/
def rightExpLayer (D : Domain1D) (rate ε x : ℝ) : ℝ := Real.exp (-rate * (D.b - x) / ε)

@[simp] theorem leftExpLayer_anchor (D : Domain1D) (rate ε : ℝ) : leftExpLayer D rate ε D.a = 1 := by
  simp [leftExpLayer]

@[simp] theorem rightExpLayer_anchor (D : Domain1D) (rate ε : ℝ) : rightExpLayer D rate ε D.b = 1 := by
  simp [rightExpLayer]

/-- Left layer bound on the full closed side. -/
theorem leftExpLayer_mem_Ioc {D : Domain1D} {rate ε x : ℝ} (hrate : 0 ≤ rate) (hε : 0 ≤ ε)
    (hx : x ∈ D.closed) : leftExpLayer D rate ε x ∈ Ioc 0 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate)
      (sub_nonneg.mpr hx.1)) hε)⟩

/-- Right layer bound on the full closed side. -/
theorem rightExpLayer_mem_Ioc {D : Domain1D} {rate ε x : ℝ} (hrate : 0 ≤ rate) (hε : 0 ≤ ε)
    (hx : x ∈ D.closed) : rightExpLayer D rate ε x ∈ Ioc 0 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate)
      (sub_nonneg.mpr hx.2)) hε)⟩

private theorem leftExpLayer_hasDerivAt (D : Domain1D) (rate ε x : ℝ) :
    HasDerivAt (leftExpLayer D rate ε) ((-rate / ε) * leftExpLayer D rate ε x) x := by
  change HasDerivAt (fun y => Real.exp (-rate * (y - D.a) / ε))
    ((-rate / ε) * Real.exp (-rate * (x - D.a) / ε)) x
  simpa only [id_eq, one_mul, mul_one, mul_comm (Real.exp _)] using
    ((((hasDerivAt_id x).sub_const D.a).const_mul (-rate)).div_const ε).exp

private theorem rightExpLayer_hasDerivAt (D : Domain1D) (rate ε x : ℝ) :
    HasDerivAt (rightExpLayer D rate ε) ((rate / ε) * rightExpLayer D rate ε x) x := by
  change HasDerivAt (fun y => Real.exp (-rate * (D.b - y) / ε))
    ((rate / ε) * Real.exp (-rate * (D.b - x) / ε)) x
  simpa only [id_eq, neg_one_mul, mul_neg, mul_one, neg_neg, mul_comm (Real.exp _)] using
    ((((hasDerivAt_id x).const_sub D.b).const_mul (-rate)).div_const ε).exp

/-- Exact first and second closed-side derivatives of the left layer. -/
def leftExpLayerJet (D : Domain1D) (rate ε : ℝ) : StrongSpaceC2On D (leftExpLayer D rate ε) where
  fx x := (-rate / ε) * leftExpLayer D rate ε x
  fxx x := (rate / ε) ^ 2 * leftExpLayer D rate ε x
  deriv x _ := (leftExpLayer_hasDerivAt D rate ε x).hasDerivWithinAt
  deriv2 x _ := ((leftExpLayer_hasDerivAt D rate ε x).const_mul (-rate / ε)).hasDerivWithinAt.congr_deriv
    (by ring)
  continuous_fxx :=
    have h : ContinuousOn (leftExpLayer D rate ε) D.closed := fun x _ =>
      (leftExpLayer_hasDerivAt D rate ε x).continuousAt.continuousWithinAt
    h.const_mul _

/-- Exact first and second closed-side derivatives of the right layer. -/
def rightExpLayerJet (D : Domain1D) (rate ε : ℝ) : StrongSpaceC2On D (rightExpLayer D rate ε) where
  fx x := (rate / ε) * rightExpLayer D rate ε x
  fxx x := (rate / ε) ^ 2 * rightExpLayer D rate ε x
  deriv x _ := (rightExpLayer_hasDerivAt D rate ε x).hasDerivWithinAt
  deriv2 x _ := ((rightExpLayer_hasDerivAt D rate ε x).const_mul (rate / ε)).hasDerivWithinAt.congr_deriv
    (by ring)
  continuous_fxx :=
    have h : ContinuousOn (rightExpLayer D rate ε) D.closed := fun x _ =>
      (rightExpLayer_hasDerivAt D rate ε x).continuousAt.continuousWithinAt
    h.const_mul _

/-- Residual of the left layer under `-ε u'' - a u' + b u`. -/
theorem leftExpLayer_residual (D : Domain1D) (rate : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (a b : ℝ → ℝ) (x : ℝ) :
    -ε * (leftExpLayerJet D rate ε).fxx x - a x * (leftExpLayerJet D rate ε).fx x +
      b x * leftExpLayer D rate ε x =
        (rate * (a x - rate) / ε + b x) * leftExpLayer D rate ε x := by
  dsimp only [leftExpLayerJet]
  field_simp
  ring

/-- Residual of the right layer under `-ε u'' - a u' + b u`. -/
theorem rightExpLayer_residual (D : Domain1D) (rate : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (a b : ℝ → ℝ) (x : ℝ) :
    -ε * (rightExpLayerJet D rate ε).fxx x - a x * (rightExpLayerJet D rate ε).fx x +
      b x * rightExpLayer D rate ε x =
        (rate * (-a x - rate) / ε + b x) * rightExpLayer D rate ε x := by
  dsimp only [rightExpLayerJet]
  field_simp
  ring

open scoped Interval

private theorem primitive_hasDerivWithinAt {D : Domain1D} {q : ℝ → ℝ}
    (hq : ContinuousOn q D.closed) {s x : ℝ} (hs : s ∈ D.closed) (hx : x ∈ D.closed) :
    HasDerivWithinAt (fun y => ∫ t in s..y, q t) (q x) D.closed x := by
  have hsub : [[s, x]] ⊆ D.closed := by
    change Set.Icc (min s x) (max s x) ⊆ Set.Icc D.a D.b
    exact Set.Icc_subset_Icc (le_min hs.1 hx.1) (max_le hs.2 hx.2)
  let _ : Fact (x ∈ Icc D.a D.b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc D.a D.b) (t := Icc D.a D.b)
    ((hq.mono hsub).intervalIntegrable)
    (hq.stronglyMeasurableAtFilter_nhdsWithin isClosed_Icc.measurableSet x) (hq x hx)

/-- The integrating-factor formula for `-a v' + b v = g`, anchored at `s`. -/
def reducedLinearODE (s y₀ : ℝ) (a b g : ℝ → ℝ) (x : ℝ) : ℝ :=
  let P := fun y => ∫ t in s..y, b t / a t
  Real.exp (P x) * (y₀ + ∫ t in s..x, Real.exp (-P t) * (-(g t / a t)))

@[simp] theorem reducedLinearODE_anchor (s y₀ : ℝ) (a b g : ℝ → ℝ) :
    reducedLinearODE s y₀ a b g s = y₀ := by
  simp [reducedLinearODE]

private theorem reduced_Deriv {D : Domain1D} {s y₀ : ℝ} {a b g : ℝ → ℝ}
    (hs : s ∈ D.closed) (hp : ContinuousOn (fun x => b x / a x) D.closed)
    (hq : ContinuousOn (fun x => -(g x / a x)) D.closed) {x : ℝ} (hx : x ∈ D.closed) :
    HasDerivWithinAt (reducedLinearODE s y₀ a b g)
      ((b x / a x) * reducedLinearODE s y₀ a b g x - g x / a x) D.closed x := by
  let P := fun y => ∫ t in s..y, b t / a t
  have hP (z : ℝ) (hz : z ∈ D.closed) : HasDerivWithinAt P (b z / a z) D.closed z :=
    primitive_hasDerivWithinAt hp hs hz
  have hPc : ContinuousOn P D.closed := fun z hz => (hP z hz).continuousWithinAt
  have hQ : ContinuousOn (fun z => Real.exp (-P z) * (-(g z / a z))) D.closed :=
    (Real.continuous_exp.comp_continuousOn hPc.neg).mul hq
  apply (((hP x hx).exp).mul ((primitive_hasDerivWithinAt hQ hs hx).const_add y₀)).congr_deriv
  have hcancel : Real.exp (P x) * Real.exp (-P x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc (Real.exp (P x)) (Real.exp (-P x)), hcancel, one_mul]
  dsimp only [reducedLinearODE, P]
  ring

/-- The integrating-factor solution is a strong second-order closed-side jet for `C¹` data. -/
def reducedLinearODEJet {D : Domain1D} {s y₀ : ℝ} {a b g : ℝ → ℝ}
    (hs : s ∈ D.closed) (ha : ContDiffOn ℝ 1 a D.closed) (hb : ContDiffOn ℝ 1 b D.closed)
    (hg : ContDiffOn ℝ 1 g D.closed) (ha0 : ∀ x ∈ D.closed, a x ≠ 0) :
    StrongSpaceC2On D (reducedLinearODE s y₀ a b g) := by
  let p := fun x => b x / a x
  let q := fun x => -(g x / a x)
  let v := reducedLinearODE s y₀ a b g
  let d := D.closed
  have hp : ContDiffOn ℝ 1 p d := hb.div ha ha0
  have hq : ContDiffOn ℝ 1 q d := (hg.div ha ha0).neg
  have hpd (x : ℝ) (hx : x ∈ d) : HasDerivWithinAt p (derivWithin p d x) d x :=
    ((hp.differentiableOn (by decide)) x hx).hasDerivWithinAt
  have hqd (x : ℝ) (hx : x ∈ d) : HasDerivWithinAt q (derivWithin q d x) d x :=
    ((hq.differentiableOn (by decide)) x hx).hasDerivWithinAt
  have hv (x : ℝ) (hx : x ∈ d) : HasDerivWithinAt v (p x * v x + q x) d x := by
    simpa only [p, q, v, sub_eq_add_neg] using
      (reduced_Deriv (y₀ := y₀) hs hp.continuousOn hq.continuousOn hx)
  have hvc : ContinuousOn v d := fun x hx => (hv x hx).continuousWithinAt
  have hp' := hp.continuousOn_derivWithin (uniqueDiffOn_Icc D.hab) le_rfl
  have hq' := hq.continuousOn_derivWithin (uniqueDiffOn_Icc D.hab) le_rfl
  exact {
    fx := fun x => p x * v x + q x
    fxx := fun x => derivWithin p d x * v x + p x * (p x * v x + q x) + derivWithin q d x
    deriv := hv
    deriv2 := fun x hx => (((hpd x hx).mul (hv x hx)).add (hqd x hx)).congr_deriv (by ring)
    continuous_fxx := ((hp'.mul hvc).add (hp.continuousOn.mul
      ((hp.continuousOn.mul hvc).add hq.continuousOn))).add hq' }

/-- The closed-side reduced equation for the chosen anchor. -/
theorem reducedLinearODE_eqn {D : Domain1D} {s y₀ : ℝ} {a b g : ℝ → ℝ}
    (hs : s ∈ D.closed) (ha : ContDiffOn ℝ 1 a D.closed) (hb : ContDiffOn ℝ 1 b D.closed)
    (hg : ContDiffOn ℝ 1 g D.closed) (ha0 : ∀ x ∈ D.closed, a x ≠ 0)
    {x : ℝ} (hx : x ∈ D.closed) :
    -a x * (reducedLinearODEJet (y₀ := y₀) hs ha hb hg ha0).fx x +
      b x * reducedLinearODE s y₀ a b g x = g x := by
  change -a x * (b x / a x * reducedLinearODE s y₀ a b g x + -(g x / a x)) + _ = _
  field_simp [ha0 x hx]
  ring

/-- The reduced solution anchored at the left endpoint. -/
def reducedLinearODELeft (D : Domain1D) (a b g : ℝ → ℝ) (ga : ℝ) : ℝ → ℝ :=
  reducedLinearODE D.a ga a b g

/-- The reduced solution anchored at the right endpoint. -/
def reducedLinearODERight (D : Domain1D) (a b g : ℝ → ℝ) (gb : ℝ) : ℝ → ℝ :=
  reducedLinearODE D.b gb a b g

/-- Left endpoint value and closed-side equation for the explicit reduced solution. -/
theorem reducedLinearODELeft_spec {D : Domain1D} {a b g : ℝ → ℝ} (ga : ℝ)
    (ha : ContDiffOn ℝ 1 a D.closed) (hb : ContDiffOn ℝ 1 b D.closed)
    (hg : ContDiffOn ℝ 1 g D.closed) (ha0 : ∀ x ∈ D.closed, a x ≠ 0) :
    ∃ V : StrongSpaceC2On D (reducedLinearODELeft D a b g ga),
      reducedLinearODELeft D a b g ga D.a = ga ∧
      ∀ x ∈ D.closed, -a x * V.fx x + b x * reducedLinearODELeft D a b g ga x = g x :=
  ⟨reducedLinearODEJet (show D.a ∈ D.closed from ⟨le_rfl, D.hab.le⟩) ha hb hg ha0,
    reducedLinearODE_anchor _ _ _ _ _, fun _ hx => reducedLinearODE_eqn _ ha hb hg ha0 hx⟩

/-- Right endpoint value and closed-side equation for the explicit reduced solution. -/
theorem reducedLinearODERight_spec {D : Domain1D} {a b g : ℝ → ℝ} (gb : ℝ)
    (ha : ContDiffOn ℝ 1 a D.closed) (hb : ContDiffOn ℝ 1 b D.closed)
    (hg : ContDiffOn ℝ 1 g D.closed) (ha0 : ∀ x ∈ D.closed, a x ≠ 0) :
    ∃ V : StrongSpaceC2On D (reducedLinearODERight D a b g gb),
      reducedLinearODERight D a b g gb D.b = gb ∧
      ∀ x ∈ D.closed, -a x * V.fx x + b x * reducedLinearODERight D a b g gb x = g x :=
  ⟨reducedLinearODEJet (show D.b ∈ D.closed from ⟨D.hab.le, le_rfl⟩) ha hb hg ha0,
    reducedLinearODE_anchor _ _ _ _ _, fun _ hx => reducedLinearODE_eqn _ ha hb hg ha0 hx⟩

/-- The amplitude of the layer attached to the right endpoint of the left interval. -/
def interiorLayerAmplitudeL (κL κR rateL rateR gap : ℝ) : ℝ :=
  κR * rateR / (κL * rateL + κR * rateR) * gap

/-- The amplitude of the layer attached to the left endpoint of the right interval. -/
def interiorLayerAmplitudeR (κL κR rateL rateR gap : ℝ) : ℝ :=
  -(κL * rateL) / (κL * rateL + κR * rateR) * gap

/-- Reduced outer solution plus the interface layer on the left closed interval. -/
def compositeInteriorLayerL (L R : Domain1D) (κL κR : ℝ)
    (aL aR bL bR fL fR : ℝ → ℝ) (gL gR ε x : ℝ) : ℝ :=
  let vL := reducedLinearODELeft L aL bL fL gL
  let vR := reducedLinearODERight R aR bR fR gR
  let rateL := -aL L.b
  let rateR := aR R.a
  vL x + interiorLayerAmplitudeL κL κR rateL rateR (vR R.a - vL L.b) * rightExpLayer L rateL ε x

/-- Reduced outer solution plus the interface layer on the right closed interval. -/
def compositeInteriorLayerR (L R : Domain1D) (κL κR : ℝ)
    (aL aR bL bR fL fR : ℝ → ℝ) (gL gR ε x : ℝ) : ℝ :=
  let vL := reducedLinearODELeft L aL bL fL gL
  let vR := reducedLinearODERight R aR bR fR gR
  let rateL := -aL L.b
  let rateR := aR R.a
  vR x + interiorLayerAmplitudeR κL κR rateL rateR (vR R.a - vL L.b) * leftExpLayer R rateR ε x

private theorem closed_abs_bound {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) : ∃ K ≥ 0, ∀ x ∈ D.closed, |f x| ≤ K := by
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ hf.abs
  exact ⟨|f x|, abs_nonneg _, fun _ hx => hm hx⟩

private theorem closed_lipschitz_bound {D : Domain1D} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a D.closed) : ∃ M ≥ 0,
      ∀ x ∈ D.closed, ∀ y ∈ D.closed, |a x - a y| ≤ M * |x - y| := by
  obtain ⟨M, hM, hm⟩ := closed_abs_bound
    (ha.continuousOn_derivWithin (uniqueDiffOn_Icc D.hab) le_rfl)
  exact ⟨M, hM, fun x hx y hy => by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc D.a D.b).norm_image_sub_le_of_norm_derivWithin_le
        (ha.differentiableOn (by decide)) (fun z hz => by simpa only [Real.norm_eq_abs] using hm z hz)
        hy hx⟩

-- A single scalar estimate covers both directions of the drift.
private theorem layer_remainder_bound {rate μ C M B ε d A b : ℝ}
    (hrate : 0 < rate) (hμ : μ < rate) (hε : 0 < ε) (hd : 0 ≤ d)
    (hM : 0 ≤ M) (hA : |A - rate| ≤ M * d) (hb : |b| ≤ B) :
    |C * ((rate * (A - rate) / ε + b) * Real.exp (-rate * d / ε))| ≤
      (|C| * (rate * M / ((rate - μ) * Real.exp 1) + B)) * Real.exp (-μ * d / ε) := by
  have he : Real.exp (-rate * d / ε) ≤ Real.exp (-μ * d / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hμ.le) hd) hε.le)
  have ha := scaled_mul_exp_absorb hμ (d / ε)
  rw [← mul_div_assoc, ← mul_div_assoc] at ha
  have h1 : |rate * (A - rate) / ε| ≤ rate * M * (d / ε) := by
    rw [abs_div, abs_mul, abs_of_pos hrate, abs_of_pos hε, ← mul_div_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hrate.le) hε.le
  have hB := (abs_nonneg b).trans hb
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [mul_assoc (|C|)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
  calc
    _ ≤ (rate * M * (d / ε) + B) * Real.exp (-rate * d / ε) :=
      mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add h1 hb)) (Real.exp_pos _).le
    _ ≤ (rate * M / ((rate - μ) * Real.exp 1) + B) * Real.exp (-μ * d / ε) := by
      have hh := mul_le_mul_of_nonneg_left ha (mul_nonneg hrate.le hM)
      calc
        _ = rate * M * (d / ε * Real.exp (-rate * d / ε)) + B * Real.exp (-rate * d / ε) := by ring
        _ ≤ _ := (add_le_add hh (mul_le_mul_of_nonneg_left he hB)).trans_eq (by ring)

private def sideResidual (ε : ℝ) (a b : ℝ → ℝ) {D : Domain1D} {v : ℝ → ℝ}
    (V : StrongSpaceC2On D v) (x : ℝ) : ℝ :=
  -ε * V.fxx x - a x * V.fx x + b x * v x

private theorem sideResidual_add (ε : ℝ) (a b : ℝ → ℝ) {D : Domain1D} {v w : ℝ → ℝ}
    (V : StrongSpaceC2On D v) (W : StrongSpaceC2On D w) (x : ℝ) :
    sideResidual ε a b (V.add W) x = sideResidual ε a b V x + sideResidual ε a b W x := by
  simp only [sideResidual, StrongSpaceC2On.add]
  ring

private theorem sideResidual_sub (ε : ℝ) (a b : ℝ → ℝ) {D : Domain1D} {v w : ℝ → ℝ}
    (V : StrongSpaceC2On D v) (W : StrongSpaceC2On D w) (x : ℝ) :
    sideResidual ε a b (V.sub W) x = sideResidual ε a b V x - sideResidual ε a b W x := by
  simp only [sideResidual, StrongSpaceC2On.sub]
  ring

private theorem sideResidual_smul (ε : ℝ) (a b : ℝ → ℝ) {D : Domain1D} {v : ℝ → ℝ}
    (V : StrongSpaceC2On D v) (c x : ℝ) :
    sideResidual ε a b (V.smul c) x = c * sideResidual ε a b V x := by
  simp only [sideResidual, StrongSpaceC2On.smul]
  ring

private theorem residual_order {D : Domain1D} {u v w : ℝ → ℝ}
    (U : StrongSpaceC2On D u) (V : StrongSpaceC2On D v) (W : StrongSpaceC2On D w)
    {ε : ℝ} {a b : ℝ → ℝ} {x : ℝ}
    (h : |sideResidual ε a b V x - sideResidual ε a b U x| ≤ sideResidual ε a b W x) :
    sideResidual ε a b (V.sub W) x ≤ sideResidual ε a b U x ∧
      sideResidual ε a b U x ≤ sideResidual ε a b (V.add W) x := by
  rw [sideResidual_sub, sideResidual_add]
  have := abs_le.mp h
  constructor <;> linarith

-- A positive slow-layer contribution and an affine contribution dominate the defect separately.
private theorem barrier_dominates {ε α μ A b m k z E : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hA : α ≤ A)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hk : 0 ≤ k) (hz : 0 ≤ z) (hE : 0 ≤ E) :
    ε * α * m + k * (μ * (α - μ)) * E ≤ ε * (A * m + b * z) +
      ε * (k * ((μ * (A - μ) / ε + b) * E)) := by
  have h1 := mul_nonneg (mul_nonneg hε.le hb) hz
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hε.le hk) hb) hE
  have h3 := mul_nonneg (mul_nonneg hε.le hm) (sub_nonneg.mpr hA)
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg hk hμ.le) (sub_nonneg.mpr hA)) hE
  have hcancel : ε * (k * ((μ * (A - μ) / ε + b) * E)) =
      k * μ * (A - μ) * E + ε * k * b * E := by
    field_simp
  rw [hcancel]
  nlinarith only [h1, h2, h3, h4]

/-- The leading composite interior layers approximate any solution of the fixed-interface problem
on both **closed** sides with one `C ≥ 0` for all `ε > 0`. Both bulk diffusion coefficients are
`ε`; `κL, κR > 0` are independent interface flux weights, and the prescribed flux jump is fixed. -/
theorem two_region_interior_layer_asymptotic_error {L R : Domain1D}
    {κL κR gL gR J αL αR : ℝ} {aL aR bL bR fL fR : ℝ → ℝ}
    (hadj : L.b = R.a) (hκL : 0 < κL) (hκR : 0 < κR)
    (hαL : 0 < αL) (hαR : 0 < αR)
    (haL : ContDiffOn ℝ 1 aL L.closed) (haR : ContDiffOn ℝ 1 aR R.closed)
    (hbL : ContDiffOn ℝ 1 bL L.closed) (hbR : ContDiffOn ℝ 1 bR R.closed)
    (hfL : ContDiffOn ℝ 1 fL L.closed) (hfR : ContDiffOn ℝ 1 fR R.closed)
    (haL_sign : ∀ x ∈ L.closed, aL x ≤ -αL) (haR_sign : ∀ x ∈ R.closed, αR ≤ aR x)
    (hbL_sign : ∀ x ∈ L.closed, 0 ≤ bL x) (hbR_sign : ∀ x ∈ R.closed, 0 ≤ bR x) :
    ∃ C ≥ 0, ∀ ε, 0 < ε → ∀ uL uR,
      DriftTransmissionSolution L R ε ε κL κR J gL gR aL aR bL bR fL fR uL uR →
        (∀ x ∈ L.closed, |uL x - compositeInteriorLayerL L R κL κR aL aR bL bR fL fR gL gR ε x| ≤ C * ε) ∧
        (∀ x ∈ R.closed, |uR x - compositeInteriorLayerR L R κL κR aL aR bL bR fL fR gL gR ε x| ≤ C * ε) := by
  let vL := reducedLinearODELeft L aL bL fL gL
  let vR := reducedLinearODERight R aR bR fR gR
  have lb : L.b ∈ L.closed := ⟨L.hab.le, le_rfl⟩
  have ra : R.a ∈ R.closed := ⟨le_rfl, R.hab.le⟩
  obtain ⟨VL, hvL, heL⟩ := reducedLinearODELeft_spec gL haL hbL hfL
    (fun x hx => ne_of_lt ((haL_sign x hx).trans_lt (neg_neg_of_pos hαL)))
  obtain ⟨VR, hvR, heR⟩ := reducedLinearODERight_spec gR haR hbR hfR
    (fun x hx => ne_of_gt (hαR.trans_le (haR_sign x hx)))
  let rateL := -aL L.b
  let rateR := aR R.a
  have hrL : αL ≤ rateL := by
    dsimp only [rateL]
    linarith only [haL_sign _ lb]
  have hrR : αR ≤ rateR := haR_sign _ ra
  have hrL₀ : 0 < rateL := hαL.trans_le hrL
  have hrR₀ : 0 < rateR := hαR.trans_le hrR
  let μL := αL / 2
  let μR := αR / 2
  have hμL : 0 < μL := half_pos hαL
  have hμR : 0 < μR := half_pos hαR
  have hμLL : μL < αL := half_lt_self hαL
  have hμRR : μR < αR := half_lt_self hαR
  have hslowL : μL < rateL := hμLL.trans_le hrL
  have hslowR : μR < rateR := hμRR.trans_le hrR
  let gap := vR R.a - vL L.b
  let CL := interiorLayerAmplitudeL κL κR rateL rateR gap
  let CR := interiorLayerAmplitudeR κL κR rateL rateR gap
  have hden : 0 < κL * rateL + κR * rateR := add_pos (mul_pos hκL hrL₀) (mul_pos hκR hrR₀)
  have htrace : vL L.b + CL = vR R.a + CR := by
    change vL L.b + κR * rateR / (κL * rateL + κR * rateR) * (vR R.a - vL L.b) =
      vR R.a + -(κL * rateL) / (κL * rateL + κR * rateR) * (vR R.a - vL L.b)
    field_simp [hden.ne']
    ring
  have hcancel : κR * rateR * CR + κL * rateL * CL = 0 := by
    dsimp only [CR, CL, interiorLayerAmplitudeL, interiorLayerAmplitudeR]
    ring
  obtain ⟨ML, hML, hmL⟩ := closed_lipschitz_bound haL
  obtain ⟨MR, hMR, hmR⟩ := closed_lipschitz_bound haR
  obtain ⟨BL, hBL, hbL'⟩ := closed_abs_bound hbL.continuousOn
  obtain ⟨BR, hBR, hbR'⟩ := closed_abs_bound hbR.continuousOn
  obtain ⟨NL, hNL, hnL⟩ := closed_abs_bound VL.continuous_fxx
  obtain ⟨NR, hNR, hnR⟩ := closed_abs_bound VR.continuous_fxx
  obtain ⟨AL, _, haL'⟩ := closed_abs_bound haL.continuousOn
  obtain ⟨AR, _, haR'⟩ := closed_abs_bound haR.continuousOn
  let K1L := NL / αL
  let K1R := NR / αR
  have hK1L : 0 ≤ K1L := div_nonneg hNL hαL.le
  have hK1R : 0 ≤ K1R := div_nonneg hNR hαR.le
  let KL := |CL| * (rateL * ML / ((rateL - μL) * Real.exp 1) + BL)
  let KR := |CR| * (rateR * MR / ((rateR - μR) * Real.exp 1) + BR)
  let BL₀ := |CL| / (rateL * L.length)
  let BR₀ := |CR| / (rateR * R.length)
  have hBL₀ : 0 ≤ BL₀ := div_nonneg (abs_nonneg _) (mul_pos hrL₀ L.length_pos).le
  have hBR₀ : 0 ≤ BR₀ := div_nonneg (abs_nonneg _) (mul_pos hrR₀ R.length_pos).le
  let base := max (K1L * L.length + BL₀) (K1R * R.length + BR₀)
  let K0L := base - K1L * L.length
  let K0R := base - K1R * R.length
  have hK0L : BL₀ ≤ K0L := le_sub_iff_add_le.mpr (by rw [add_comm]; exact le_max_left _ _)
  have hK0R : BR₀ ≤ K0R := le_sub_iff_add_le.mpr (by rw [add_comm]; exact le_max_right _ _)
  let outerJump := κR * VR.fx R.a - κL * VL.fx L.b
  let jumpWeight := κR * μR + κL * μL
  have hjw : 0 < jumpWeight := add_pos (mul_pos hκR hμR) (mul_pos hκL hμL)
  let K2 := max (|outerJump - J| / jumpWeight)
    (max (KL / (μL * (αL - μL))) (KR / (μR * (αR - μR))))
  have hK2 : 0 ≤ K2 := (div_nonneg (abs_nonneg _) hjw.le).trans (le_max_left _ _)
  have hflux : |outerJump - J| ≤ K2 * jumpWeight := (div_le_iff₀ hjw).mp (le_max_left _ _)
  have hKL : KL ≤ K2 * (μL * (αL - μL)) :=
    (div_le_iff₀ (mul_pos hμL (sub_pos.mpr hμLL))).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hKR : KR ≤ K2 * (μR * (αR - μR)) :=
    (div_le_iff₀ (mul_pos hμR (sub_pos.mpr hμRR))).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨base + K2, add_nonneg ((hBL₀.trans hK0L).trans (by
    dsimp only [K0L]; linarith [mul_nonneg hK1L L.length_pos.le])) hK2, ?_⟩
  intro ε hε uL uR U
  let T : Transmission.Problem L R := {
    interface_eq := hadj
    left := ⟨ε, hε, aL, ⟨AL, fun x hx => haL' x (Ioo_subset_Icc_self hx)⟩, bL,
      fun x hx => hbL_sign x (Ioo_subset_Icc_self hx)⟩
    right := ⟨ε, hε, aR, ⟨AR, fun x hx => haR' x (Ioo_subset_Icc_self hx)⟩, bR,
      fun x hx => hbR_sign x (Ioo_subset_Icc_self hx)⟩
    weightL := κL
    weightR := κR
    weightL_pos := hκL
    weightR_pos := hκR }
  let profile : Transmission.Profile L R :=
    ⟨uL, uR, U.leftJet.toSpaceJet2On, U.rightJet.toSpaceJet2On, U.trace_eq⟩
  -- The exact composite and its positive comparison correction on each side.
  let XL := VL.add ((rightExpLayerJet L rateL ε).smul CL)
  let XR := VR.add ((leftExpLayerJet R rateR ε).smul CR)
  let sL := fun x => K0L + K1L * (x - L.a)
  let sR := fun x => K0R + (-K1R) * (x - R.b)
  let affineL := StrongSpaceC2On.affine L K0L K1L L.a
  let affineR := StrongSpaceC2On.affine R K0R (-K1R) R.b
  let ψL := fun x => ε * (sL x + K2 * rightExpLayer L μL ε x)
  let ψR := fun x => ε * (sR x + K2 * leftExpLayer R μR ε x)
  let YL := (affineL.add ((rightExpLayerJet L μL ε).smul K2)).smul ε
  let YR := (affineR.add ((leftExpLayerJet R μR ε).smul K2)).smul ε
  have htY : ψL L.b = ψR R.a := by
    simp only [ψL, ψR, rightExpLayer_anchor, leftExpLayer_anchor, sL, sR, K0L, K0R, Domain1D.length]
    ring
  let lower : Transmission.Profile L R := {
    left := fun x => compositeInteriorLayerL L R κL κR aL aR bL bR fL fR gL gR ε x - ψL x
    right := fun x => compositeInteriorLayerR L R κL κR aL aR bL bR fL fR gL gR ε x - ψR x
    jetL := (XL.sub YL).toSpaceJet2On
    jetR := (XR.sub YR).toSpaceJet2On
    match_value := by
      simpa only [compositeInteriorLayerL, compositeInteriorLayerR, rightExpLayer_anchor, leftExpLayer_anchor, mul_one] using congrArg₂ (· - ·) htrace htY }
  let upper : Transmission.Profile L R := {
    left := fun x => compositeInteriorLayerL L R κL κR aL aR bL bR fL fR gL gR ε x + ψL x
    right := fun x => compositeInteriorLayerR L R κL κR aL aR bL bR fL fR gL gR ε x + ψR x
    jetL := (XL.add YL).toSpaceJet2On
    jetR := (XR.add YR).toSpaceJet2On
    match_value := by
      simpa only [compositeInteriorLayerL, compositeInteriorLayerR, rightExpLayer_anchor, leftExpLayer_anchor, mul_one] using congrArg₂ (· + ·) htrace htY }
  have hfluxX : κR * XR.fx R.a - κL * XL.fx L.b = outerJump := by
    simp only [XL, XR, StrongSpaceC2On.add, StrongSpaceC2On.smul, leftExpLayerJet, rightExpLayerJet,
      leftExpLayer_anchor, rightExpLayer_anchor, mul_one]
    dsimp only [outerJump]
    linear_combination -(1 / ε) * hcancel
  have hfluxY : κR * YR.fx R.a - κL * YL.fx L.b ≤ -(K2 * jumpWeight) := by
    simp only [YL, YR, affineL, affineR, StrongSpaceC2On.add, StrongSpaceC2On.smul, StrongSpaceC2On.affine,
      leftExpLayerJet, rightExpLayerJet, leftExpLayer_anchor, rightExpLayer_anchor, mul_one]
    have hn : 0 ≤ ε * (κR * K1R + κL * K1L) :=
      mul_nonneg hε.le (add_nonneg (mul_nonneg hκR.le hK1R) (mul_nonneg hκL.le hK1L))
    have hL : ε * (K2 * (μL / ε)) = K2 * μL := by field_simp
    have hR : ε * (K2 * (-μR / ε)) = -(K2 * μR) := by field_simp
    rw [mul_add ε, mul_add ε, hL, hR]
    dsimp only [jumpWeight]
    nlinarith only [hn]
  have hfluxU : T.fluxJump profile = J := by
    change κR * U.rightJet.fx R.a - κL * U.leftJet.fx L.b = J
    exact sub_eq_zero.mp U.jump_eq
  have hlowJ : T.fluxJump profile ≤ T.fluxJump lower := by
    rw [hfluxU]
    change J ≤ κR * (XR.fx R.a - YR.fx R.a) - κL * (XL.fx L.b - YL.fx L.b)
    linarith only [hfluxX, hfluxY, (abs_le.mp hflux).1]
  have huppJ : T.fluxJump upper ≤ T.fluxJump profile := by
    rw [hfluxU]
    change κR * (XR.fx R.a + YR.fx R.a) - κL * (XL.fx L.b + YL.fx L.b) ≤ J
    linarith only [hfluxX, hfluxY, (abs_le.mp hflux).2]
  have hs_nonnegL (x) (hx : x ∈ L.closed) : 0 ≤ sL x := by
    dsimp only [sL]
    linarith only [hBL₀, hK0L, mul_nonneg hK1L (sub_nonneg.mpr hx.1)]
  have hψL (x) (hx : x ∈ L.closed) : ψL x ≤ (base + K2) * ε := by
    have h := mul_le_mul_of_nonneg_left (rightExpLayer_mem_Ioc hμL.le hε.le hx).2 hK2
    have hd := (show x - L.a ≤ L.length from sub_le_sub_right hx.2 L.a)
    have hd' := mul_le_mul_of_nonneg_left hd hK1L
    have hz : sL x ≤ base := by
      dsimp only [sL, K0L]
      linarith only [hd']
    dsimp only [ψL]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hz h) hε.le]
  have hdiffL : |CL * rightExpLayer L rateL ε L.a| ≤ ε * BL₀ := by
    have h := exp_neg_div_le (mul_pos hrL₀ L.length_pos) hε
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg CL)
    dsimp only [rightExpLayer, BL₀, Domain1D.length] at h' ⊢
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [neg_mul, ← mul_div_assoc, mul_comm |CL| ε] using h'
  have hbndL : lower.left L.a ≤ profile.left L.a ∧
      profile.left L.a ≤ upper.left L.a := by
    change vL L.a + CL * rightExpLayer L rateL ε L.a - ψL L.a ≤ uL L.a ∧
      uL L.a ≤ vL L.a + CL * rightExpLayer L rateL ε L.a + ψL L.a
    change vL L.a = gL at hvL
    rw [hvL, U.left_boundary]
    have hbnd : ε * BL₀ ≤ ψL L.a := by
      dsimp only [ψL, sL]
      simp only [sub_self, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hK0L.trans
        (le_add_of_nonneg_right (mul_nonneg hK2 (Real.exp_pos _).le))) hε.le
    constructor <;> linarith only [(abs_le.mp hdiffL).1, (abs_le.mp hdiffL).2, hbnd]
  have hresL (x) (hx : x ∈ L.interior) :
      T.left.residual x (lower.left x) (lower.jetL.fx x) (lower.jetL.fxx x) ≤
        T.left.residual x (profile.left x) (profile.jetL.fx x) (profile.jetL.fxx x) ∧
      T.left.residual x (profile.left x) (profile.jetL.fx x) (profile.jetL.fxx x) ≤
        T.left.residual x (upper.left x) (upper.jetL.fx x) (upper.jetL.fxx x) := by
    have hc := Ioo_subset_Icc_self hx
    have hvEq : -aL x * VL.fx x + bL x * vL x = fL x := heL x hc
    have hOpV : sideResidual ε aL bL VL x = fL x - ε * VL.fxx x := by
      suffices -ε * VL.fxx x - aL x * VL.fx x + bL x * vL x = fL x - ε * VL.fxx x from this
      linarith only [hvEq]
    have hOpU : sideResidual ε aL bL U.leftJet x = fL x := U.left_equation x hx
    apply residual_order U.leftJet XL YL (ε := ε) (a := aL) (b := bL)
    rw [hOpU]
    have habs : |-aL x - rateL| ≤ ML * (L.b - x) := by
      have hm := hmL x hc L.b lb
      rw [abs_of_nonpos (sub_nonpos.mpr hc.2)] at hm
      simpa only [rateL, neg_sub_neg, abs_sub_comm (aL L.b) (aL x), neg_sub] using hm
    have hfast := layer_remainder_bound (μ := μL) (C := CL) hrL₀ hslowL hε
      (sub_nonneg.mpr hc.2) hML habs (hbL' x hc)
    have hfast' : |CL * sideResidual ε aL bL (rightExpLayerJet L rateL ε) x| ≤ KL * rightExpLayer L μL ε x := by
      change |CL * (-ε * (rightExpLayerJet L rateL ε).fxx x - aL x * (rightExpLayerJet L rateL ε).fx x +
        bL x * rightExpLayer L rateL ε x)| ≤ _
      rw [rightExpLayer_residual L rateL hε.ne']
      exact hfast
    have hresX : |sideResidual ε aL bL XL x - fL x| ≤ ε * NL + KL * rightExpLayer L μL ε x := by
      change |sideResidual ε aL bL (VL.add ((rightExpLayerJet L rateL ε).smul CL)) x - fL x| ≤ _
      rw [sideResidual_add, sideResidual_smul, hOpV]
      rw [show fL x - ε * VL.fxx x + CL * sideResidual ε aL bL (rightExpLayerJet L rateL ε) x - fL x =
        -(ε * VL.fxx x) + CL * sideResidual ε aL bL (rightExpLayerJet L rateL ε) x by ring]
      exact (abs_add_le ..).trans (add_le_add (by
        rw [abs_neg, abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left (hnL x hc) hε.le) hfast')
    have hresY : ε * αL * K1L + K2 * (μL * (αL - μL)) * rightExpLayer L μL ε x ≤
        sideResidual ε aL bL YL x := by
      change _ ≤ sideResidual ε aL bL ((affineL.add ((rightExpLayerJet L μL ε).smul K2)).smul ε) x
      rw [sideResidual_smul, sideResidual_add, sideResidual_smul]
      have haff : sideResidual ε aL bL affineL x = -aL x * K1L + bL x * sL x := by
        simp only [sideResidual, affineL, StrongSpaceC2On.affine, sL]
        ring
      have hslow : sideResidual ε aL bL (rightExpLayerJet L μL ε) x =
          (μL * (-aL x - μL) / ε + bL x) * rightExpLayer L μL ε x :=
        rightExpLayer_residual L μL hε.ne' aL bL x
      rw [haff, hslow, mul_add ε]
      exact barrier_dominates hε hμL (by linarith only [haL_sign x hc]) (hbL_sign x hc) hK1L hK2
        (hs_nonnegL x hc) (Real.exp_pos _).le
    apply hresX.trans (le_trans _ hresY)
    have hh := mul_le_mul_of_nonneg_right hKL (show 0 ≤ rightExpLayer L μL ε x from (Real.exp_pos _).le)
    have hmul : αL * K1L = NL := by dsimp [K1L]; field_simp
    rw [mul_assoc ε, hmul]
    exact add_le_add_right hh _

  have hs_nonnegR (x) (hx : x ∈ R.closed) : 0 ≤ sR x := by
    dsimp only [sR]
    linarith only [hBR₀, hK0R, mul_nonneg hK1R (sub_nonneg.mpr hx.2)]
  have hψR (x) (hx : x ∈ R.closed) : ψR x ≤ (base + K2) * ε := by
    have h := mul_le_mul_of_nonneg_left (leftExpLayer_mem_Ioc hμR.le hε.le hx).2 hK2
    have hd := (show R.b - x ≤ R.length from sub_le_sub_left hx.1 R.b)
    have hd' := mul_le_mul_of_nonneg_left hd hK1R
    have hz : sR x ≤ base := by
      dsimp only [sR, K0R]
      linarith only [hd']
    dsimp only [ψR]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hz h) hε.le]
  have hdiffR : |CR * leftExpLayer R rateR ε R.b| ≤ ε * BR₀ := by
    have h := exp_neg_div_le (mul_pos hrR₀ R.length_pos) hε
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg CR)
    dsimp only [leftExpLayer, BR₀, Domain1D.length] at h' ⊢
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [neg_mul, ← mul_div_assoc, mul_comm |CR| ε] using h'
  have hbndR : lower.right R.b ≤ profile.right R.b ∧
      profile.right R.b ≤ upper.right R.b := by
    change vR R.b + CR * leftExpLayer R rateR ε R.b - ψR R.b ≤ uR R.b ∧
      uR R.b ≤ vR R.b + CR * leftExpLayer R rateR ε R.b + ψR R.b
    change vR R.b = gR at hvR
    rw [hvR, U.right_boundary]
    have hbnd : ε * BR₀ ≤ ψR R.b := by
      dsimp only [ψR, sR]
      simp only [sub_self, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hK0R.trans
        (le_add_of_nonneg_right (mul_nonneg hK2 (Real.exp_pos _).le))) hε.le
    constructor <;> linarith only [(abs_le.mp hdiffR).1, (abs_le.mp hdiffR).2, hbnd]
  have hresR (x) (hx : x ∈ R.interior) :
      T.right.residual x (lower.right x) (lower.jetR.fx x) (lower.jetR.fxx x) ≤
        T.right.residual x (profile.right x) (profile.jetR.fx x) (profile.jetR.fxx x) ∧
      T.right.residual x (profile.right x) (profile.jetR.fx x) (profile.jetR.fxx x) ≤
        T.right.residual x (upper.right x) (upper.jetR.fx x) (upper.jetR.fxx x) := by
    have hc := Ioo_subset_Icc_self hx
    have hvEq : -aR x * VR.fx x + bR x * vR x = fR x := heR x hc
    have hOpV : sideResidual ε aR bR VR x = fR x - ε * VR.fxx x := by
      suffices -ε * VR.fxx x - aR x * VR.fx x + bR x * vR x = fR x - ε * VR.fxx x from this
      linarith only [hvEq]
    have hOpU : sideResidual ε aR bR U.rightJet x = fR x := U.right_equation x hx
    apply residual_order U.rightJet XR YR (ε := ε) (a := aR) (b := bR)
    rw [hOpU]
    have habs : |aR x - rateR| ≤ MR * (x - R.a) := by
      have hm := hmR x hc R.a ra
      rw [abs_of_nonneg (sub_nonneg.mpr hc.1)] at hm
      exact hm
    have hfast := layer_remainder_bound (μ := μR) (C := CR) hrR₀ hslowR hε
      (sub_nonneg.mpr hc.1) hMR habs (hbR' x hc)
    have hfast' : |CR * sideResidual ε aR bR (leftExpLayerJet R rateR ε) x| ≤ KR * leftExpLayer R μR ε x := by
      change |CR * (-ε * (leftExpLayerJet R rateR ε).fxx x - aR x * (leftExpLayerJet R rateR ε).fx x +
        bR x * leftExpLayer R rateR ε x)| ≤ _
      rw [leftExpLayer_residual R rateR hε.ne']
      exact hfast
    have hresX : |sideResidual ε aR bR XR x - fR x| ≤ ε * NR + KR * leftExpLayer R μR ε x := by
      change |sideResidual ε aR bR (VR.add ((leftExpLayerJet R rateR ε).smul CR)) x - fR x| ≤ _
      rw [sideResidual_add, sideResidual_smul, hOpV]
      rw [show fR x - ε * VR.fxx x + CR * sideResidual ε aR bR (leftExpLayerJet R rateR ε) x - fR x =
        -(ε * VR.fxx x) + CR * sideResidual ε aR bR (leftExpLayerJet R rateR ε) x by ring]
      exact (abs_add_le ..).trans (add_le_add (by
        rw [abs_neg, abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left (hnR x hc) hε.le) hfast')
    have hresY : ε * αR * K1R + K2 * (μR * (αR - μR)) * leftExpLayer R μR ε x ≤
        sideResidual ε aR bR YR x := by
      change _ ≤ sideResidual ε aR bR ((affineR.add ((leftExpLayerJet R μR ε).smul K2)).smul ε) x
      rw [sideResidual_smul, sideResidual_add, sideResidual_smul]
      have haff : sideResidual ε aR bR affineR x = aR x * K1R + bR x * sR x := by
        simp only [sideResidual, affineR, StrongSpaceC2On.affine, sR]
        ring
      have hslow : sideResidual ε aR bR (leftExpLayerJet R μR ε) x =
          (μR * (aR x - μR) / ε + bR x) * leftExpLayer R μR ε x :=
        leftExpLayer_residual R μR hε.ne' aR bR x
      rw [haff, hslow, mul_add ε]
      exact barrier_dominates hε hμR (haR_sign x hc) (hbR_sign x hc) hK1R hK2
        (hs_nonnegR x hc) (Real.exp_pos _).le
    apply hresX.trans (le_trans _ hresY)
    have hh := mul_le_mul_of_nonneg_right hKR (show 0 ≤ leftExpLayer R μR ε x from (Real.exp_pos _).le)
    have hmul : αR * K1R = NR := by dsimp [K1R]; field_simp
    rw [mul_assoc ε, hmul]
    exact add_le_add_right hh _
  have bounds := Transmission.squeeze
    (show Transmission.ComparisonLE T lower profile from ⟨hbndL.1, hbndR.1,
      fun x hx => (hresL x hx).1, fun x hx => (hresR x hx).1, hlowJ⟩)
    (show Transmission.ComparisonLE T profile upper from ⟨hbndL.2, hbndR.2,
      fun x hx => (hresL x hx).2, fun x hx => (hresR x hx).2, huppJ⟩)
  constructor
  · intro x hx
    have h := bounds.1 x hx
    change _ - ψL x ≤ uL x ∧ uL x ≤ _ + ψL x at h
    apply (abs_le.mpr ⟨?_, ?_⟩)
    · linarith only [h.1, hψL x hx]
    · linarith only [h.2, hψL x hx]
  · intro x hx
    have h := bounds.2 x hx
    change _ - ψR x ≤ uR x ∧ uR x ≤ _ + ψR x at h
    apply (abs_le.mpr ⟨?_, ?_⟩)
    · linarith only [h.1, hψR x hx]
    · linarith only [h.2, hψR x hx]

/-- Restrict the all-positive estimate to `Ioc 0 ε₀`, with no sign assumption on `ε₀`. -/
theorem two_region_interior_layer_asymptotic_error_on_Ioc {L R : Domain1D}
    {κL κR gL gR J αL αR ε₀ : ℝ} {aL aR bL bR fL fR : ℝ → ℝ}
    (hadj : L.b = R.a) (hκL : 0 < κL) (hκR : 0 < κR)
    (hαL : 0 < αL) (hαR : 0 < αR)
    (haL : ContDiffOn ℝ 1 aL L.closed) (haR : ContDiffOn ℝ 1 aR R.closed)
    (hbL : ContDiffOn ℝ 1 bL L.closed) (hbR : ContDiffOn ℝ 1 bR R.closed)
    (hfL : ContDiffOn ℝ 1 fL L.closed) (hfR : ContDiffOn ℝ 1 fR R.closed)
    (haL_sign : ∀ x ∈ L.closed, aL x ≤ -αL) (haR_sign : ∀ x ∈ R.closed, αR ≤ aR x)
    (hbL_sign : ∀ x ∈ L.closed, 0 ≤ bL x) (hbR_sign : ∀ x ∈ R.closed, 0 ≤ bR x) :
    ∃ C ≥ 0, ∀ ε ∈ Ioc 0 ε₀, ∀ uL uR,
      DriftTransmissionSolution L R ε ε κL κR J gL gR aL aR bL bR fL fR uL uR →
        (∀ x ∈ L.closed, |uL x - compositeInteriorLayerL L R κL κR aL aR bL bR fL fR gL gR ε x| ≤ C * ε) ∧
        (∀ x ∈ R.closed, |uR x - compositeInteriorLayerR L R κL κR aL aR bL bR fL fR gL gR ε x| ≤ C * ε) := by
  obtain ⟨C, hC, h⟩ := two_region_interior_layer_asymptotic_error (gL := gL) (gR := gR) (J := J)
    hadj hκL hκR hαL hαR haL haR hbL hbR hfL hfR haL_sign haR_sign hbL_sign hbR_sign
  exact ⟨C, hC, fun ε hε => h ε hε.1⟩

end Asymptotics
end
end M7a1D
