/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.BoundaryLayerTools
import SingularPerturbation.Framework.OneDim.PiecewiseComparison
import SingularPerturbation.Framework.OneDim.PiecewiseOuterSegments

/-!
# General 1D Two-Region Fixed-Interface Transmission Asymptotic Error

Uniform `O(ε)` error theorem, existence, and closed-side uniqueness for two-region
one-dimensional singular perturbation transmission problems with:
- arbitrary bounded closed intervals `[a, d]` and `[d, b]` (`a < d < b`),
- variable converging `C¹` drifts (`aL < 0` on `[a, d]`, `aR > 0` on `[d, b]`),
- nonnegative `C¹` reaction coefficients (`bL ≥ 0`, `bR ≥ 0`),
- fixed positive interface flux weights (`wL > 0`, `wR > 0`) and arbitrary fixed jump `J ∈ ℝ`,
- piecewise `C¹` sources over arbitrary strict finite grids `pL`, `pR` (whose closed-side
  continuity is derived automatically from piecewise closed-cell `C¹` regularity).
-/

set_option autoImplicit false

namespace M7a1D.Asymptotics

open M7a1D M7a1D.Transmission M7a1D.Transmission.Piecewise Set
open scoped Topology

noncomputable section

/-- Cell-relative second-order jet with a single continuous closed-side first derivative. -/
structure CellJet {D : Domain1D} (p : Grid D) (f : ℝ → ℝ) where
  dx : ℝ → ℝ
  dxx : ℕ → ℝ → ℝ
  first : ∀ x ∈ D.closed, HasDerivWithinAt f (dx x) D.closed x
  second : ∀ i, i < p.n → ∀ x ∈ p.cell i, HasDerivWithinAt dx (dxx i x) (p.cell i) x

def CellJet.restrict {D : Domain1D} (p : Grid D) {f : ℝ → ℝ} (J : StrongSpaceC2On D f) :
    CellJet p f where
  dx := J.fx
  dxx _ := J.fxx
  first := J.deriv
  second _ hi x hx := (J.deriv2 x (p.subset hi hx)).mono (p.subset hi)

def CellJet.plus {D : Domain1D} {p : Grid D} {f g : ℝ → ℝ}
    (J : CellJet p f) (K : StrongSpaceC2On D g) :
    CellJet p (fun x => f x + g x) where
  dx x := J.dx x + K.fx x
  dxx i x := J.dxx i x + K.fxx x
  first x hx := (J.first x hx).fun_add (K.deriv x hx)
  second i hi x hx := (J.second i hi x hx).fun_add ((K.deriv2 x (p.subset hi hx)).mono (p.subset hi))

def CellJet.sub {D : Domain1D} {p : Grid D} {f g : ℝ → ℝ}
    (J : CellJet p f) (K : StrongSpaceC2On D g) :
    CellJet p (fun x => f x - g x) where
  dx x := J.dx x - K.fx x
  dxx i x := J.dxx i x - K.fxx x
  first x hx := (J.first x hx).fun_sub (K.deriv x hx)
  second i hi x hx := (J.second i hi x hx).fun_sub ((K.deriv2 x (p.subset hi hx)).mono (p.subset hi))

theorem CellJet.inner {D : Domain1D} {p : Grid D} {f : ℝ → ℝ} (J : CellJet p f)
    {x : ℝ} (hx : x ∈ D.interior) : HasDerivAt f (J.dx x) x :=
  (J.first x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem CellJet.inner2 {D : Domain1D} {p : Grid D} {f : ℝ → ℝ} (J : CellJet p f)
    {i : ℕ} (hi : i < p.n) {x : ℝ} (hx : x ∈ p.inside i) :
    HasDerivAt (deriv f) (J.dxx i x) x := by
  apply ((J.second i hi x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (J.inner (p.openSubset hi hy)).deriv

def CellJet.side {D : Domain1D} {p : Grid D} {f : ℝ → ℝ} (J : CellJet p f) : Side p where
  f := f
  cont _ hx := (J.first _ hx).continuousWithinAt
  diff _ hi _ hx := ⟨(J.inner (p.openSubset hi hx)).differentiableAt, (J.inner2 hi hx).differentiableAt⟩
  lo i := J.dx (p.t i)
  hi i := J.dx (p.t (i + 1))
  atLo i hi := (J.first _ (p.subset hi (left_mem_Icc.mpr (p.step i hi).le))).mono (p.subset hi)
  atHi i hi := (J.first _ (p.subset hi (right_mem_Icc.mpr (p.step i hi).le))).mono (p.subset hi)
  glue _ _ := rfl

def cellOp {D : Domain1D} {p : Grid D} (C : EllipticSide D) {f : ℝ → ℝ}
    (J : CellJet p f) (i : ℕ) (x : ℝ) : ℝ :=
  C.residual x (f x) (J.dx x) (J.dxx i x)

theorem ordered_of_cellOp {D : Domain1D} {p : Grid D} (C : EllipticSide D) {f g : ℝ → ℝ}
    (J : CellJet p f) (K : CellJet p g)
    (h : ∀ i, i < p.n → ∀ x ∈ p.inside i, cellOp C J i x ≤ cellOp C K i x) :
    ordered C J.side K.side := by
  intro i hi x hx
  change C.residual x (f x) (deriv f x) (deriv (deriv f) x) ≤
    C.residual x (g x) (deriv g x) (deriv (deriv g) x)
  rw [(J.inner2 hi hx).deriv, (K.inner2 hi hx).deriv,
    (J.inner (p.openSubset hi hx)).deriv, (K.inner (p.openSubset hi hx)).deriv]
  exact h i hi x hx

/-- Minimal, non-redundant input specification for the general 1D two-region
converging-drift transmission problem on `[a, d] ∪ [d, b]` under the library
operator `-ε u'' - a(x) u' + b(x) u = f(x)` with fixed weights `wL, wR > 0`
and fixed flux jump `wR uR'(d) - wL uL'(d) = J`. -/
structure GeneralTransmissionInput where
  a : ℝ
  d : ℝ
  b : ℝ
  had : a < d
  hdb : d < b
  wL : ℝ
  wR : ℝ
  hwL : 0 < wL
  hwR : 0 < wR
  J : ℝ
  ga : ℝ
  gb : ℝ
  aL : ℝ → ℝ
  aR : ℝ → ℝ
  bL : ℝ → ℝ
  bR : ℝ → ℝ
  fL : ℝ → ℝ
  fR : ℝ → ℝ
  haL_c1 : ContDiffOn ℝ 1 aL (Icc a d)
  haR_c1 : ContDiffOn ℝ 1 aR (Icc d b)
  hbL_c1 : ContDiffOn ℝ 1 bL (Icc a d)
  hbR_c1 : ContDiffOn ℝ 1 bR (Icc d b)
  haL_neg : ∀ x ∈ Icc a d, aL x < 0
  haR_pos : ∀ x ∈ Icc d b, 0 < aR x
  hbL_nonneg : ∀ x ∈ Icc a d, 0 ≤ bL x
  hbR_nonneg : ∀ x ∈ Icc d b, 0 ≤ bR x
  pL : Grid ⟨a, d, had⟩
  pR : Grid ⟨d, b, hdb⟩
  hfL_piece : ∀ i, i < pL.n → ContDiffOn ℝ 1 fL (pL.cell i)
  hfR_piece : ∀ i, i < pR.n → ContDiffOn ℝ 1 fR (pR.cell i)

abbrev GeneralTransmissionInput.domL (I : GeneralTransmissionInput) : Domain1D := ⟨I.a, I.d, I.had⟩
abbrev GeneralTransmissionInput.domR (I : GeneralTransmissionInput) : Domain1D := ⟨I.d, I.b, I.hdb⟩

theorem GeneralTransmissionInput.adjacent (I : GeneralTransmissionInput) :
    I.domL.b = I.domR.a := rfl

/-- Closed-side continuity of the left source exported from piecewise closed-cell `C¹` regularity. -/
theorem GeneralTransmissionInput.hfL_cont (I : GeneralTransmissionInput) :
    ContinuousOn I.fL I.domL.closed :=
  I.pL.continuousOn_of_piecewise fun i hi => (I.hfL_piece i hi).continuousOn

/-- Closed-side continuity of the right source exported from piecewise closed-cell `C¹` regularity. -/
theorem GeneralTransmissionInput.hfR_cont (I : GeneralTransmissionInput) :
    ContinuousOn I.fR I.domR.closed :=
  I.pR.continuousOn_of_piecewise fun i hi => (I.hfR_piece i hi).continuousOn

/-- Explicit composite asymptotic approximation on the closed left region `[a, d]`. -/
def GeneralTransmissionInput.approxL (I : GeneralTransmissionInput) (ε x : ℝ) : ℝ :=
  compositeInteriorLayerL I.domL I.domR I.wL I.wR I.aL I.aR I.bL I.bR I.fL I.fR I.ga I.gb ε x

/-- Explicit composite asymptotic approximation on the closed right region `[d, b]`. -/
def GeneralTransmissionInput.approxR (I : GeneralTransmissionInput) (ε x : ℝ) : ℝ :=
  compositeInteriorLayerR I.domL I.domR I.wL I.wR I.aL I.aR I.bL I.bR I.fL I.fR I.ga I.gb ε x

/-- Strict uniform lower bound `αL > 0` for `-aL` derived from continuity and compactness. -/
theorem GeneralTransmissionInput.exists_alphaL (I : GeneralTransmissionInput) :
    ∃ αL : ℝ, 0 < αL ∧ ∀ x ∈ I.domL.closed, I.aL x ≤ -αL := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr I.had.le) I.haL_c1.continuousOn.neg
  refine ⟨-I.aL x₀, neg_pos.mpr (I.haL_neg x₀ hx₀), fun x hx => ?_⟩
  have hle : -I.aL x₀ ≤ -I.aL x := hmin hx
  linarith

/-- Strict uniform lower bound `αR > 0` for `aR` derived from continuity and compactness. -/
theorem GeneralTransmissionInput.exists_alphaR (I : GeneralTransmissionInput) :
    ∃ αR : ℝ, 0 < αR ∧ ∀ x ∈ I.domR.closed, αR ≤ I.aR x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr I.hdb.le) I.haR_c1.continuousOn
  exact ⟨I.aR x₀, I.haR_pos x₀ hx₀, fun x hx => hmin hx⟩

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

private theorem cellOp_add {D : Domain1D} {p : Grid D} (C : EllipticSide D) {f g : ℝ → ℝ}
    (J : CellJet p f) (K : StrongSpaceC2On D g) (i : ℕ) (x : ℝ) :
    cellOp C (J.plus K) i x = cellOp C J i x +
      (-C.diffusion * K.fxx x - C.drift x * K.fx x + C.reaction x * g x) := by
  simp only [cellOp, CellJet.plus, EllipticSide.residual]
  ring

private theorem cellOp_sub {D : Domain1D} {p : Grid D} (C : EllipticSide D) {f g : ℝ → ℝ}
    (J : CellJet p f) (K : StrongSpaceC2On D g) (i : ℕ) (x : ℝ) :
    cellOp C (J.sub K) i x = cellOp C J i x -
      (-C.diffusion * K.fxx x - C.drift x * K.fx x + C.reaction x * g x) := by
  simp only [cellOp, CellJet.sub, EllipticSide.residual]
  ring

/-- Existence and closed-side uniqueness of the classical two-region transmission solution
for any `ε > 0` under `GeneralTransmissionInput`. -/
theorem general_transmission_exists_unique (I : GeneralTransmissionInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ uL uR,
      Nonempty (DriftTransmissionSolution I.domL I.domR ε ε I.wL I.wR I.J I.ga I.gb
        I.aL I.aR I.bL I.bR I.fL I.fR uL uR) ∧
      ∀ vL vR,
        DriftTransmissionSolution I.domL I.domR ε ε I.wL I.wR I.J I.ga I.gb
          I.aL I.aR I.bL I.bR I.fL I.fR vL vR →
          EqOn uL vL I.domL.closed ∧ EqOn uR vR I.domR.closed :=
  elliptic_1d_drift_transmission_exists_unique I.adjacent hε hε I.hwL I.hwR
    I.haL_c1 I.haR_c1 I.hbL_c1.continuousOn I.hbR_c1.continuousOn
    I.hbL_nonneg I.hbR_nonneg I.hfL_cont I.hfR_cont

/-- Uniform `O(ε)` error bound against the explicit composite interior-layer approximation
for any classical transmission solution of `I`, with `C > 0` chosen prior to `ε`. -/
theorem general_transmission_asymptotic_error (I : GeneralTransmissionInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ uL uR,
      DriftTransmissionSolution I.domL I.domR ε ε I.wL I.wR I.J I.ga I.gb
        I.aL I.aR I.bL I.bR I.fL I.fR uL uR →
        (∀ x ∈ I.domL.closed, |uL x - I.approxL ε x| ≤ C * ε) ∧
        (∀ x ∈ I.domR.closed, |uR x - I.approxR ε x| ≤ C * ε) := by
  let L := I.domL
  let R := I.domR
  let pL : Grid L := I.pL
  let pR : Grid R := I.pR
  obtain ⟨αL, hαL, haL_sign⟩ := I.exists_alphaL
  obtain ⟨αR, hαR, haR_sign⟩ := I.exists_alphaR
  have lb : L.b ∈ L.closed := ⟨L.hab.le, le_rfl⟩
  have la : L.a ∈ L.closed := ⟨le_rfl, L.hab.le⟩
  have ra : R.a ∈ R.closed := ⟨le_rfl, R.hab.le⟩
  have rb : R.b ∈ R.closed := ⟨R.hab.le, le_rfl⟩
  have regL : OuterRegular pL L.a I.ga I.aL I.bL I.fL :=
    outerRegular pL I.ga la I.haL_c1 I.hbL_c1 I.hfL_cont I.hfL_piece
      (fun x hx => ne_of_lt ((haL_sign x hx).trans_lt (neg_neg_of_pos hαL)))
  have regR : OuterRegular pR R.b I.gb I.aR I.bR I.fR :=
    outerRegular pR I.gb rb I.haR_c1 I.hbR_c1 I.hfR_cont I.hfR_piece
      (fun x hx => ne_of_gt (hαR.trans_le (haR_sign x hx)))
  let vL := reducedLinearODELeft L I.aL I.bL I.fL I.ga
  let vR := reducedLinearODERight R I.aR I.bR I.fR I.gb
  let wL_slope := outerSlope L.a I.ga I.aL I.bL I.fL
  let wR_slope := outerSlope R.b I.gb I.aR I.bR I.fR
  let OL : CellJet pL vL :=
    { dx := wL_slope
      dxx := fun i => derivWithin wL_slope (pL.cell i)
      first := regL.first
      second := fun i hi x hx => (regL.second.choose_spec.2 i hi x hx).1 }
  let OR : CellJet pR vR :=
    { dx := wR_slope
      dxx := fun i => derivWithin wR_slope (pR.cell i)
      first := regR.first
      second := fun i hi x hx => (regR.second.choose_spec.2 i hi x hx).1 }
  let NL := regL.second.choose
  let NR := regR.second.choose
  have hNL : 0 ≤ NL := regL.second.choose_spec.1
  have hNR : 0 ≤ NR := regR.second.choose_spec.1
  have hnL : ∀ i, i < pL.n → ∀ x ∈ pL.cell i, |OL.dxx i x| ≤ NL :=
    fun i hi x hx => (regL.second.choose_spec.2 i hi x hx).2
  have hnR : ∀ i, i < pR.n → ∀ x ∈ pR.cell i, |OR.dxx i x| ≤ NR :=
    fun i hi x hx => (regR.second.choose_spec.2 i hi x hx).2
  let rateL := -I.aL L.b
  let rateR := I.aR R.a
  have hrL : αL ≤ rateL := by dsimp only [rateL]; linarith only [haL_sign _ lb]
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
  let CL := interiorLayerAmplitudeL I.wL I.wR rateL rateR gap
  let CR := interiorLayerAmplitudeR I.wL I.wR rateL rateR gap
  have hden : 0 < I.wL * rateL + I.wR * rateR := add_pos (mul_pos I.hwL hrL₀) (mul_pos I.hwR hrR₀)
  have htrace : vL L.b + CL = vR R.a + CR := by
    change vL L.b + I.wR * rateR / (I.wL * rateL + I.wR * rateR) * (vR R.a - vL L.b) =
      vR R.a + -(I.wL * rateL) / (I.wL * rateL + I.wR * rateR) * (vR R.a - vL L.b)
    field_simp [hden.ne']
    ring
  have hcancel : I.wR * rateR * CR + I.wL * rateL * CL = 0 := by
    dsimp only [CR, CL, interiorLayerAmplitudeL, interiorLayerAmplitudeR]
    ring
  obtain ⟨ML, hML, hmL⟩ := closed_lipschitz_bound (D := L) I.haL_c1
  obtain ⟨MR, hMR, hmR⟩ := closed_lipschitz_bound (D := R) I.haR_c1
  obtain ⟨BL, hBL, hbL'⟩ := closed_abs_bound (D := L) I.hbL_c1.continuousOn
  obtain ⟨BR, hBR, hbR'⟩ := closed_abs_bound (D := R) I.hbR_c1.continuousOn
  obtain ⟨AL, _, haL'⟩ := closed_abs_bound (D := L) I.haL_c1.continuousOn
  obtain ⟨AR, _, haR'⟩ := closed_abs_bound (D := R) I.haR_c1.continuousOn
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
  let outerJump := I.wR * OR.dx R.a - I.wL * OL.dx L.b
  let jumpWeight := I.wR * μR + I.wL * μL
  have hjw : 0 < jumpWeight := add_pos (mul_pos I.hwR hμR) (mul_pos I.hwL hμL)
  let K2 := max (|outerJump - I.J| / jumpWeight)
    (max (KL / (μL * (αL - μL))) (KR / (μR * (αR - μR))))
  have hK2 : 0 ≤ K2 := (div_nonneg (abs_nonneg _) hjw.le).trans (le_max_left _ _)
  have hflux : |outerJump - I.J| ≤ K2 * jumpWeight := (div_le_iff₀ hjw).mp (le_max_left _ _)
  have hKL : KL ≤ K2 * (μL * (αL - μL)) :=
    (div_le_iff₀ (mul_pos hμL (sub_pos.mpr hμLL))).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hKR : KR ≤ K2 * (μR * (αR - μR)) :=
    (div_le_iff₀ (mul_pos hμR (sub_pos.mpr hμRR))).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hbase_nonneg : 0 ≤ base :=
    (hBL₀.trans hK0L).trans (by dsimp only [K0L]; linarith [mul_nonneg hK1L L.length_pos.le])
  refine ⟨1 + (base + K2), by linarith only [hbase_nonneg, hK2], ?_⟩
  intro ε hε uL uR U
  let T : Transmission.Problem L R :=
    { interface_eq := I.adjacent
      left := ⟨ε, hε, I.aL, ⟨AL, fun x hx => haL' x (Ioo_subset_Icc_self hx)⟩, I.bL,
        fun x hx => I.hbL_nonneg x (Ioo_subset_Icc_self hx)⟩
      right := ⟨ε, hε, I.aR, ⟨AR, fun x hx => haR' x (Ioo_subset_Icc_self hx)⟩, I.bR,
        fun x hx => I.hbR_nonneg x (Ioo_subset_Icc_self hx)⟩
      weightL := I.wL
      weightR := I.wR
      weightL_pos := I.hwL
      weightR_pos := I.hwR }
  let X := CellJet.restrict pL U.leftJet
  let Y := CellJet.restrict pR U.rightJet
  let XL := OL.plus ((rightExpLayerJet L rateL ε).smul CL)
  let XR := OR.plus ((leftExpLayerJet R rateR ε).smul CR)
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
  let lowerL := XL.sub YL
  let lowerR := XR.sub YR
  let upperL := XL.plus YL
  let upperR := XR.plus YR
  have hmatch_low : (fun x => I.approxL ε x - ψL x) L.b = (fun x => I.approxR ε x - ψR x) R.a := by
    change vL L.b + CL * rightExpLayer L rateL ε L.b - ψL L.b =
      vR R.a + CR * leftExpLayer R rateR ε R.a - ψR R.a
    simpa only [rightExpLayer_anchor, leftExpLayer_anchor, mul_one] using congrArg₂ (· - ·) htrace htY
  have hmatch_upp : (fun x => I.approxL ε x + ψL x) L.b = (fun x => I.approxR ε x + ψR x) R.a := by
    change vL L.b + CL * rightExpLayer L rateL ε L.b + ψL L.b =
      vR R.a + CR * leftExpLayer R rateR ε R.a + ψR R.a
    simpa only [rightExpLayer_anchor, leftExpLayer_anchor, mul_one] using congrArg₂ (· + ·) htrace htY
  have hjX : jump T X.side Y.side = I.J := by
    change I.wR * Y.dx (pR.t 0) - I.wL * X.dx (pL.t (pL.n - 1 + 1)) = I.J
    rw [pR.first, pL.end_eq]
    change I.wR * U.rightJet.fx R.a - I.wL * U.leftJet.fx L.b = I.J
    exact sub_eq_zero.mp U.jump_eq
  have hfluxX : I.wR * XR.dx R.a - I.wL * XL.dx L.b = outerJump := by
    simp only [XL, XR, CellJet.plus, StrongSpaceC2On.smul, leftExpLayerJet, rightExpLayerJet,
      leftExpLayer_anchor, rightExpLayer_anchor, mul_one]
    dsimp only [outerJump]
    linear_combination -(1 / ε) * hcancel
  have hfluxY : I.wR * YR.fx R.a - I.wL * YL.fx L.b ≤ -(K2 * jumpWeight) := by
    simp only [YL, YR, affineL, affineR, StrongSpaceC2On.add, StrongSpaceC2On.smul,
      StrongSpaceC2On.affine, leftExpLayerJet, rightExpLayerJet, leftExpLayer_anchor,
      rightExpLayer_anchor, mul_one]
    have hn : 0 ≤ ε * (I.wR * K1R + I.wL * K1L) :=
      mul_nonneg hε.le (add_nonneg (mul_nonneg I.hwR.le hK1R) (mul_nonneg I.hwL.le hK1L))
    have hL : ε * (K2 * (μL / ε)) = K2 * μL := by field_simp
    have hR : ε * (K2 * (-μR / ε)) = -(K2 * μR) := by field_simp
    rw [mul_add ε, mul_add ε, hL, hR]
    dsimp only [jumpWeight]
    nlinarith only [hn]
  have hlowJ : jump T X.side Y.side ≤ jump T lowerL.side lowerR.side := by
    rw [hjX]
    change I.J ≤ I.wR * lowerR.dx (pR.t 0) - I.wL * lowerL.dx (pL.t (pL.n - 1 + 1))
    rw [pR.first, pL.end_eq]
    change I.J ≤ I.wR * (XR.dx R.a - YR.fx R.a) - I.wL * (XL.dx L.b - YL.fx L.b)
    linarith only [hfluxX, hfluxY, (abs_le.mp hflux).1]
  have huppJ : jump T upperL.side upperR.side ≤ jump T X.side Y.side := by
    rw [hjX]
    change I.wR * upperR.dx (pR.t 0) - I.wL * upperL.dx (pL.t (pL.n - 1 + 1)) ≤ I.J
    rw [pR.first, pL.end_eq]
    change I.wR * (XR.dx R.a + YR.fx R.a) - I.wL * (XL.dx L.b + YL.fx L.b) ≤ I.J
    linarith only [hfluxX, hfluxY, (abs_le.mp hflux).2]
  have hs_nonnegL (x) (hx : x ∈ L.closed) : 0 ≤ sL x := by
    dsimp only [sL]
    linarith only [hBL₀, hK0L, mul_nonneg hK1L (sub_nonneg.mpr hx.1)]
  have hψL (x) (hx : x ∈ L.closed) : ψL x ≤ (base + K2) * ε := by
    have h := mul_le_mul_of_nonneg_left (rightExpLayer_mem_Ioc hμL.le hε.le hx).2 hK2
    have hd : x - L.a ≤ L.length := sub_le_sub_right hx.2 L.a
    have hd' := mul_le_mul_of_nonneg_left hd hK1L
    have hz : sL x ≤ base := by dsimp only [sL, K0L]; linarith only [hd']
    dsimp only [ψL]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hz h) hε.le]
  have hdiffL : |CL * rightExpLayer L rateL ε L.a| ≤ ε * BL₀ := by
    have h := exp_neg_div_le (mul_pos hrL₀ L.length_pos) hε
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg CL)
    dsimp only [rightExpLayer, BL₀, Domain1D.length] at h' ⊢
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [neg_mul, ← mul_div_assoc, mul_comm |CL| ε] using h'
  have hbndL : I.approxL ε L.a - ψL L.a ≤ uL L.a ∧ uL L.a ≤ I.approxL ε L.a + ψL L.a := by
    change vL L.a + CL * rightExpLayer L rateL ε L.a - ψL L.a ≤ uL L.a ∧
      uL L.a ≤ vL L.a + CL * rightExpLayer L rateL ε L.a + ψL L.a
    rw [show vL L.a = I.ga from regL.anchor, U.left_boundary]
    have hbnd : ε * BL₀ ≤ ψL L.a := by
      dsimp only [ψL, sL]
      simp only [sub_self, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hK0L.trans
        (le_add_of_nonneg_right (mul_nonneg hK2 (Real.exp_pos _).le))) hε.le
    constructor <;> linarith only [(abs_le.mp hdiffL).1, (abs_le.mp hdiffL).2, hbnd]
  have hs_nonnegR (x) (hx : x ∈ R.closed) : 0 ≤ sR x := by
    dsimp only [sR]
    linarith only [hBR₀, hK0R, mul_nonneg hK1R (sub_nonneg.mpr hx.2)]
  have hψR (x) (hx : x ∈ R.closed) : ψR x ≤ (base + K2) * ε := by
    have h := mul_le_mul_of_nonneg_left (leftExpLayer_mem_Ioc hμR.le hε.le hx).2 hK2
    have hd : R.b - x ≤ R.length := sub_le_sub_left hx.1 R.b
    have hd' := mul_le_mul_of_nonneg_left hd hK1R
    have hz : sR x ≤ base := by dsimp only [sR, K0R]; linarith only [hd']
    dsimp only [ψR]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hz h) hε.le]
  have hdiffR : |CR * leftExpLayer R rateR ε R.b| ≤ ε * BR₀ := by
    have h := exp_neg_div_le (mul_pos hrR₀ R.length_pos) hε
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg CR)
    dsimp only [leftExpLayer, BR₀, Domain1D.length] at h' ⊢
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [neg_mul, ← mul_div_assoc, mul_comm |CR| ε] using h'
  have hbndR : I.approxR ε R.b - ψR R.b ≤ uR R.b ∧ uR R.b ≤ I.approxR ε R.b + ψR R.b := by
    change vR R.b + CR * leftExpLayer R rateR ε R.b - ψR R.b ≤ uR R.b ∧
      uR R.b ≤ vR R.b + CR * leftExpLayer R rateR ε R.b + ψR R.b
    rw [show vR R.b = I.gb from regR.anchor, U.right_boundary]
    have hbnd : ε * BR₀ ≤ ψR R.b := by
      dsimp only [ψR, sR]
      simp only [sub_self, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hK0R.trans
        (le_add_of_nonneg_right (mul_nonneg hK2 (Real.exp_pos _).le))) hε.le
    constructor <;> linarith only [(abs_le.mp hdiffR).1, (abs_le.mp hdiffR).2, hbnd]
  have hresL (i : ℕ) (hi : i < pL.n) (x : ℝ) (hx : x ∈ pL.inside i) :
      cellOp T.left lowerL i x ≤ cellOp T.left X i x ∧
      cellOp T.left X i x ≤ cellOp T.left upperL i x := by
    have hxo : x ∈ L.interior := pL.openSubset hi hx
    have hxc : x ∈ L.closed := Ioo_subset_Icc_self hxo
    have hxcell : x ∈ pL.cell i := Ioo_subset_Icc_self hx
    have hvEq : -I.aL x * OL.dx x + I.bL x * vL x = I.fL x := regL.equation x hxc
    have hOpV : cellOp T.left OL i x = I.fL x - ε * OL.dxx i x := by
      dsimp only [cellOp, T, EllipticSide.residual]
      linarith only [hvEq]
    have hOpU : cellOp T.left X i x = I.fL x := U.left_equation x hxo
    have habs : |-I.aL x - rateL| ≤ ML * (L.b - x) := by
      have hm := hmL x hxc L.b lb
      rw [abs_of_nonpos (sub_nonpos.mpr hxc.2)] at hm
      simpa only [rateL, neg_sub_neg, abs_sub_comm (I.aL L.b) (I.aL x), neg_sub] using hm
    have hfast := layer_remainder_bound (μ := μL) (C := CL) hrL₀ hslowL hε
      (sub_nonneg.mpr hxc.2) hML habs (hbL' x hxc)
    have hfast' : |CL * (-ε * (rightExpLayerJet L rateL ε).fxx x -
        I.aL x * (rightExpLayerJet L rateL ε).fx x +
        I.bL x * rightExpLayer L rateL ε x)| ≤ KL * rightExpLayer L μL ε x := by
      rw [rightExpLayer_residual L rateL hε.ne']
      exact hfast
    have hresX : |cellOp T.left XL i x - I.fL x| ≤ ε * NL + KL * rightExpLayer L μL ε x := by
      have hadd := cellOp_add (p := pL) T.left OL ((rightExpLayerJet L rateL ε).smul CL) i x
      change |cellOp T.left (OL.plus ((rightExpLayerJet L rateL ε).smul CL)) i x - I.fL x| ≤ _
      rw [hadd, hOpV]
      dsimp only [StrongSpaceC2On.smul, T]
      rw [show I.fL x - ε * OL.dxx i x +
        (-ε * (CL * (rightExpLayerJet L rateL ε).fxx x) -
          I.aL x * (CL * (rightExpLayerJet L rateL ε).fx x) +
          I.bL x * (CL * rightExpLayer L rateL ε x)) - I.fL x =
        -(ε * OL.dxx i x) + CL * (-ε * (rightExpLayerJet L rateL ε).fxx x -
          I.aL x * (rightExpLayerJet L rateL ε).fx x +
          I.bL x * rightExpLayer L rateL ε x) by ring]
      exact (abs_add_le ..).trans (add_le_add (by
        rw [abs_neg, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hnL i hi x hxcell) hε.le) hfast')
    have hresY : ε * αL * K1L + K2 * (μL * (αL - μL)) * rightExpLayer L μL ε x ≤
        -T.left.diffusion * YL.fxx x - T.left.drift x * YL.fx x + T.left.reaction x * (ψL x) := by
      have hslow : -ε * (rightExpLayerJet L μL ε).fxx x -
          I.aL x * (rightExpLayerJet L μL ε).fx x + I.bL x * rightExpLayer L μL ε x =
          (μL * (-I.aL x - μL) / ε + I.bL x) * rightExpLayer L μL ε x :=
        rightExpLayer_residual L μL hε.ne' I.aL I.bL x
      have hdecomp : -T.left.diffusion * YL.fxx x - T.left.drift x * YL.fx x +
          T.left.reaction x * (ψL x) =
          ε * (-I.aL x * K1L + I.bL x * sL x) +
            ε * (K2 * (-ε * (rightExpLayerJet L μL ε).fxx x -
              I.aL x * (rightExpLayerJet L μL ε).fx x + I.bL x * rightExpLayer L μL ε x)) := by
        dsimp only [T, YL, affineL, ψL, StrongSpaceC2On.add, StrongSpaceC2On.smul,
          StrongSpaceC2On.affine, sL]
        ring
      rw [hdecomp, hslow]
      exact barrier_dominates hε hμL (by linarith only [haL_sign x hxc]) (I.hbL_nonneg x hxc)
        hK1L hK2 (hs_nonnegL x hxc) (Real.exp_pos _).le
    have hdom : |cellOp T.left XL i x - cellOp T.left X i x| ≤
        -T.left.diffusion * YL.fxx x - T.left.drift x * YL.fx x + T.left.reaction x * (ψL x) := by
      rw [hOpU]
      refine hresX.trans (le_trans ?_ hresY)
      have hh := mul_le_mul_of_nonneg_right hKL
        (show 0 ≤ rightExpLayer L μL ε x from (Real.exp_pos _).le)
      have hmul : αL * K1L = NL := by dsimp [K1L]; field_simp
      rw [mul_assoc ε, hmul]
      exact add_le_add_right hh _
    have hlow : cellOp T.left lowerL i x = cellOp T.left XL i x -
        (-T.left.diffusion * YL.fxx x - T.left.drift x * YL.fx x + T.left.reaction x * (ψL x)) :=
      cellOp_sub T.left XL YL i x
    have hupp : cellOp T.left upperL i x = cellOp T.left XL i x +
        (-T.left.diffusion * YL.fxx x - T.left.drift x * YL.fx x + T.left.reaction x * (ψL x)) :=
      cellOp_add T.left XL YL i x
    have habs_dom := abs_le.mp hdom
    rw [hlow, hupp]
    constructor <;> linarith only [habs_dom.1, habs_dom.2]
  have hresR (i : ℕ) (hi : i < pR.n) (x : ℝ) (hx : x ∈ pR.inside i) :
      cellOp T.right lowerR i x ≤ cellOp T.right Y i x ∧
      cellOp T.right Y i x ≤ cellOp T.right upperR i x := by
    have hxo : x ∈ R.interior := pR.openSubset hi hx
    have hxc : x ∈ R.closed := Ioo_subset_Icc_self hxo
    have hxcell : x ∈ pR.cell i := Ioo_subset_Icc_self hx
    have hvEq : -I.aR x * OR.dx x + I.bR x * vR x = I.fR x := regR.equation x hxc
    have hOpV : cellOp T.right OR i x = I.fR x - ε * OR.dxx i x := by
      dsimp only [cellOp, T, EllipticSide.residual]
      linarith only [hvEq]
    have hOpU : cellOp T.right Y i x = I.fR x := U.right_equation x hxo
    have habs : |I.aR x - rateR| ≤ MR * (x - R.a) := by
      have hm := hmR x hxc R.a ra
      rw [abs_of_nonneg (sub_nonneg.mpr hxc.1)] at hm
      exact hm
    have hfast := layer_remainder_bound (μ := μR) (C := CR) hrR₀ hslowR hε
      (sub_nonneg.mpr hxc.1) hMR habs (hbR' x hxc)
    have hfast' : |CR * (-ε * (leftExpLayerJet R rateR ε).fxx x -
        I.aR x * (leftExpLayerJet R rateR ε).fx x +
        I.bR x * leftExpLayer R rateR ε x)| ≤ KR * leftExpLayer R μR ε x := by
      rw [leftExpLayer_residual R rateR hε.ne']
      exact hfast
    have hresX : |cellOp T.right XR i x - I.fR x| ≤ ε * NR + KR * leftExpLayer R μR ε x := by
      have hadd := cellOp_add (p := pR) T.right OR ((leftExpLayerJet R rateR ε).smul CR) i x
      change |cellOp T.right (OR.plus ((leftExpLayerJet R rateR ε).smul CR)) i x - I.fR x| ≤ _
      rw [hadd, hOpV]
      dsimp only [StrongSpaceC2On.smul, T]
      rw [show I.fR x - ε * OR.dxx i x +
        (-ε * (CR * (leftExpLayerJet R rateR ε).fxx x) -
          I.aR x * (CR * (leftExpLayerJet R rateR ε).fx x) +
          I.bR x * (CR * leftExpLayer R rateR ε x)) - I.fR x =
        -(ε * OR.dxx i x) + CR * (-ε * (leftExpLayerJet R rateR ε).fxx x -
          I.aR x * (leftExpLayerJet R rateR ε).fx x +
          I.bR x * leftExpLayer R rateR ε x) by ring]
      exact (abs_add_le ..).trans (add_le_add (by
        rw [abs_neg, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hnR i hi x hxcell) hε.le) hfast')
    have hresY : ε * αR * K1R + K2 * (μR * (αR - μR)) * leftExpLayer R μR ε x ≤
        -T.right.diffusion * YR.fxx x - T.right.drift x * YR.fx x + T.right.reaction x * (ψR x) := by
      have hslow : -ε * (leftExpLayerJet R μR ε).fxx x -
          I.aR x * (leftExpLayerJet R μR ε).fx x + I.bR x * leftExpLayer R μR ε x =
          (μR * (I.aR x - μR) / ε + I.bR x) * leftExpLayer R μR ε x :=
        leftExpLayer_residual R μR hε.ne' I.aR I.bR x
      have hdecomp : -T.right.diffusion * YR.fxx x - T.right.drift x * YR.fx x +
          T.right.reaction x * (ψR x) =
          ε * (I.aR x * K1R + I.bR x * sR x) +
            ε * (K2 * (-ε * (leftExpLayerJet R μR ε).fxx x -
              I.aR x * (leftExpLayerJet R μR ε).fx x + I.bR x * leftExpLayer R μR ε x)) := by
        dsimp only [T, YR, affineR, ψR, StrongSpaceC2On.add, StrongSpaceC2On.smul,
          StrongSpaceC2On.affine, sR]
        ring
      rw [hdecomp, hslow]
      exact barrier_dominates hε hμR (haR_sign x hxc) (I.hbR_nonneg x hxc)
        hK1R hK2 (hs_nonnegR x hxc) (Real.exp_pos _).le
    have hdom : |cellOp T.right XR i x - cellOp T.right Y i x| ≤
        -T.right.diffusion * YR.fxx x - T.right.drift x * YR.fx x + T.right.reaction x * (ψR x) := by
      rw [hOpU]
      refine hresX.trans (le_trans ?_ hresY)
      have hh := mul_le_mul_of_nonneg_right hKR
        (show 0 ≤ leftExpLayer R μR ε x from (Real.exp_pos _).le)
      have hmul : αR * K1R = NR := by dsimp [K1R]; field_simp
      rw [mul_assoc ε, hmul]
      exact add_le_add_right hh _
    have hlow : cellOp T.right lowerR i x = cellOp T.right XR i x -
        (-T.right.diffusion * YR.fxx x - T.right.drift x * YR.fx x + T.right.reaction x * (ψR x)) :=
      cellOp_sub T.right XR YR i x
    have hupp : cellOp T.right upperR i x = cellOp T.right XR i x +
        (-T.right.diffusion * YR.fxx x - T.right.drift x * YR.fx x + T.right.reaction x * (ψR x)) :=
      cellOp_add T.right XR YR i x
    have habs_dom := abs_le.mp hdom
    rw [hlow, hupp]
    constructor <;> linarith only [habs_dom.1, habs_dom.2]
  have lower_cmp := Piecewise.comparison T lowerL.side X.side lowerR.side Y.side
    hmatch_low U.trace_eq hbndL.1 hbndR.1
    (ordered_of_cellOp T.left lowerL X (fun i hi x hx => (hresL i hi x hx).1))
    (ordered_of_cellOp T.right lowerR Y (fun i hi x hx => (hresR i hi x hx).1))
    hlowJ
  have upper_cmp := Piecewise.comparison T X.side upperL.side Y.side upperR.side
    U.trace_eq hmatch_upp hbndL.2 hbndR.2
    (ordered_of_cellOp T.left X upperL (fun i hi x hx => (hresL i hi x hx).2))
    (ordered_of_cellOp T.right Y upperR (fun i hi x hx => (hresR i hi x hx).2))
    huppJ
  constructor
  · intro x hx
    have hl := lower_cmp.1 x hx
    have hu := upper_cmp.1 x hx
    have hbound := hψL x hx
    change I.approxL ε x - ψL x ≤ uL x at hl
    change uL x ≤ I.approxL ε x + ψL x at hu
    exact abs_le.mpr ⟨by linarith only [hl, hbound, hε], by linarith only [hu, hbound, hε]⟩
  · intro x hx
    have hl := lower_cmp.2 x hx
    have hu := upper_cmp.2 x hx
    have hbound := hψR x hx
    change I.approxR ε x - ψR x ≤ uR x at hl
    change uR x ≤ I.approxR ε x + ψR x at hu
    exact abs_le.mpr ⟨by linarith only [hl, hbound, hε], by linarith only [hu, hbound, hε]⟩

/-- Single-entry unconditional main theorem: prior to `ε`, produces a constant `C > 0`
depending only on the problem data and grids such that for every `ε > 0`, there exists
a classical transmission solution `(uL, uR)`, unique on both closed regions, satisfying
uniform `O(ε)` error against the composite interior-layer approximation. -/
theorem general_two_region_transmission_uniform_error (I : GeneralTransmissionInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ uL uR,
      Nonempty (DriftTransmissionSolution I.domL I.domR ε ε I.wL I.wR I.J I.ga I.gb
        I.aL I.aR I.bL I.bR I.fL I.fR uL uR) ∧
      (∀ vL vR,
        DriftTransmissionSolution I.domL I.domR ε ε I.wL I.wR I.J I.ga I.gb
          I.aL I.aR I.bL I.bR I.fL I.fR vL vR →
          EqOn uL vL I.domL.closed ∧ EqOn uR vR I.domR.closed) ∧
      (∀ x ∈ I.domL.closed, |uL x - I.approxL ε x| ≤ C * ε) ∧
      (∀ x ∈ I.domR.closed, |uR x - I.approxR ε x| ≤ C * ε) := by
  obtain ⟨C, hC, herr⟩ := general_transmission_asymptotic_error I
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨uL, uR, ⟨S⟩, huniq⟩ := general_transmission_exists_unique I hε
  obtain ⟨herrL, herrR⟩ := herr ε hε uL uR S
  exact ⟨uL, uR, ⟨S⟩, huniq, herrL, herrR⟩

end
end M7a1D.Asymptotics
