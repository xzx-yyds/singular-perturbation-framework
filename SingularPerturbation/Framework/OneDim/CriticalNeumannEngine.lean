/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine

namespace M7a1D

open Set Function MeasureTheory Filter
open scoped Topology BigOperators Interval

noncomputable section

/-- Homogeneous Neumann problem in the normalization with unit time coefficient. -/
def criticalNeumannProblem (D : Domain1D) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (g : ℝ → ℝ → ℝ) : Parabolic1DProblem where
  dom := D
  timeMode := .periodic T hT
  eps := ε
  heps := hε
  nu := 1 / ε
  hnu := one_div_pos.mpr hε
  drift := fun _ => 0
  reaction := fun _ _ _ => 0
  source := g
  bcLeft := .neumann (fun _ => 0)
  bcRight := .neumann (fun _ => 0)

variable {D : Domain1D} {T ε : ℝ} {hT : 0 < T} {hε : 0 < ε} {g : ℝ → ℝ → ℝ}

/-- The dimensional residual is the standard residual multiplied by `ε`. -/
theorem criticalNeumann_residualEq (x t z zt zx zxx : ℝ) :
    ε * (criticalNeumannProblem D T ε hT hε g).stdResidual x t z zt zx zxx =
      ε * zt - zxx - ε * g x t := by
  dsimp [criticalNeumannProblem, Parabolic1DProblem.stdResidual]
  field_simp [hε.ne']; ring

theorem criticalNeumann_boundaryEq :
    BoundaryEq (criticalNeumannProblem D T ε hT hε g) univ
      (fun _ zx _ => -zx) (fun _ zx _ => zx) := by
  constructor <;> intros <;>
    simp [criticalNeumannProblem, BoundaryOp1D.neumann, BoundaryOp1D.evalLeft,
      BoundaryOp1D.evalRight]

theorem criticalNeumann_fluxEq :
    FluxEq (criticalNeumannProblem D T ε hT hε g) univ (fun _ _ zx => -(1 / ε) * zx) :=
  ⟨fun _ _ _ _ _ => rfl⟩

/-- Spatial average with respect to normalized Lebesgue measure. -/
def spatialMean (D : Domain1D) (f : ℝ → ℝ) : ℝ :=
  (1 / D.length) * ∫ x in D.a..D.b, f x

private theorem sliceCont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ)) (t : ℝ) :
    ContinuousOn (fun x => f x t) D.closed :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, trivial⟩)

private theorem sliceInt {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ)) (t : ℝ) :
    IntervalIntegrable (fun x => f x t) volume D.a D.b := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le D.hab.le, Domain1D.closed] using sliceCont hf t

private theorem spatialIntegral_hasDerivAt {f ft : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ))
    (hft : ContinuousOn (fun p : ℝ × ℝ => ft p.1 p.2) (D.closed ×ˢ univ))
    (hd : ∀ x ∈ D.closed, ∀ t, HasDerivAt (f x) (ft x t) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in D.a..D.b, f x s) (∫ x in D.a..D.b, ft x t) t := by
  let μ := volume.restrict (Ioc D.a D.b)
  have subclosed : Ioc D.a D.b ⊆ D.closed := Ioc_subset_Icc_self
  have fint (s : ℝ) : Integrable (fun x => f x s) μ := (sliceInt hf s).1
  have ftint : Integrable (fun x => ft x t) μ := (sliceInt hft t).1
  let K := D.closed ×ˢ Icc (t - 1) (t + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hft.mono (prod_mono_right (subset_univ _)))
  have hx : ∀ᵐ x ∂μ, x ∈ Ioc D.a D.b := ae_restrict_mem measurableSet_Ioc
  simp only [intervalIntegral.integral_of_le D.hab.le]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s x => f x s) (F' := fun s x => ft x s) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (Eventually.of_forall (fun s => (fint s).aestronglyMeasurable)) (fint t)
    ftint.aestronglyMeasurable
    (hx.mono (fun x hx' s hs => hC (x, s) ⟨subclosed hx', hs⟩))
    (integrable_const C) (hx.mono (fun x hx' s _ => hd x (subclosed hx') s))).2

private theorem spatialIntegral_continuous {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ univ)) :
    Continuous (fun t => ∫ x in D.a..D.b, f x t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let μ := volume.restrict (Ioc D.a D.b)
  have fint (s : ℝ) : Integrable (fun x => f x s) μ := (sliceInt hf s).1
  let K := D.closed ×ˢ Icc (t - 1) (t + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono (prod_mono_right (subset_univ _)))
  have hx : ∀ᵐ x ∂μ, x ∈ Ioc D.a D.b := ae_restrict_mem measurableSet_Ioc
  simp only [intervalIntegral.integral_of_le D.hab.le, ContinuousAt]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
  · exact Eventually.of_forall (fun s => (fint s).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with s hs
    exact hx.mono (fun x hx' => hC (x, s) ⟨Ioc_subset_Icc_self hx', hs⟩)
  · exact integrable_const C
  · filter_upwards [hx] with x hx'
    have hp : Continuous (f x) := continuousOn_univ.mp
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs => ⟨Ioc_subset_Icc_self hx', hs⟩))
    exact hp.continuousAt

private theorem integral_of_eqOn_interior {f q : ℝ → ℝ} (h : EqOn f q D.interior) :
    (∫ x in D.a..D.b, f x) = ∫ x in D.a..D.b, q x := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le D.hab.le]
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ D.b := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hxb hx
  exact h ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private theorem spatialFTC {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ D.closed, HasDerivWithinAt f (f' x) D.closed x)
    (hc : ContinuousOn f' D.closed) :
    (∫ x in D.a..D.b, f' x) = f D.b - f D.a := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le D.hab.le
  · exact fun x hx => (hd x hx).continuousWithinAt
  · intro x hx
    exact ((hd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le D.hab.le, Domain1D.closed] using hc

private theorem neumann_ends {u : ℝ → ℝ → ℝ} (J : ParabolicC21PeriodicOn D T u)
    (hL : ∀ t, (criticalNeumannProblem D T ε hT hε g).bcLeft.evalLeft (u D.a t) (J.ux D.a t) t = 0)
    (hR : ∀ t, (criticalNeumannProblem D T ε hT hε g).bcRight.evalRight (u D.b t) (J.ux D.b t) t = 0)
    (t : ℝ) : J.ux D.a t = 0 ∧ J.ux D.b t = 0 := by
  have hp := solution_satisfies_external_bc criticalNeumann_boundaryEq (mem_univ t) (hL t) (hR t)
  exact ⟨neg_eq_zero.mp hp.1, hp.2⟩

private theorem criticalNeumann_mean_jet {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u) :
    ∃ B : ℝ → ℝ, Continuous B ∧ (∀ t, spatialMean D (fun x => g x t) = B t) ∧
      ∀ t, HasDerivAt (fun s => spatialMean D (fun x => u x s)) (B t) t := by
  obtain ⟨J, hP, hL, hR⟩ := hu
  refine ⟨fun t => (1 / D.length) * ∫ x in D.a..D.b, J.ut x t,
    continuous_const.mul (spatialIntegral_continuous J.continuous_ut), ?_, ?_⟩
  · intro t
    have he : EqOn (fun x => g x t) (fun x => J.ut x t - (1 / ε) * J.uxx x t) D.interior := by
      intro x hx
      have hh := hP x hx t
      change J.ut x t - 1 / ε * J.uxx x t + 0 * J.ux x t + 0 - g x t = 0 at hh
      linarith
    have hz := spatialFTC (D := D) (fun x hx => J.space2 x hx t) (sliceCont J.continuous_uxx t)
    obtain ⟨hl, hr⟩ := neumann_ends (D := D) J hL hR t
    rw [hl, hr, sub_self] at hz
    unfold spatialMean
    rw [integral_of_eqOn_interior he,
      intervalIntegral.integral_sub (sliceInt (D := D) J.continuous_ut t)
        ((sliceInt (D := D) J.continuous_uxx t).const_mul (1 / ε)), intervalIntegral.integral_const_mul, hz,
      mul_zero, sub_zero]
  · intro t
    exact (spatialIntegral_hasDerivAt J.continuous J.continuous_ut J.time t).const_mul _

/-- No separate continuity assumption on `g` is needed: the PDE identifies it almost everywhere
in each spatial slice with the difference of two continuous jets. -/
theorem criticalNeumann_mean_deriv {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u) (t : ℝ) :
    HasDerivAt (fun s => spatialMean D (fun x => u x s)) (spatialMean D (fun x => g x t)) t := by
  obtain ⟨B, _, hB, hd⟩ := criticalNeumann_mean_jet hu
  rw [hB]
  exact hd t

theorem criticalNeumann_period_integral_zero {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u) :
    (∫ t in 0..T, spatialMean D (fun x => g x t)) = 0 := by
  obtain ⟨B, hc, hB, hd⟩ := criticalNeumann_mean_jet hu
  obtain ⟨J, _⟩ := hu
  simp only [hB]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  have hper : spatialMean D (fun x => u x T) = spatialMean D (fun x => u x 0) := by
    unfold spatialMean
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ D.closed := by simpa only [uIcc_of_le D.hab.le, Domain1D.closed] using hx
    simpa only [zero_add] using J.periodic x hx' 0
  exact sub_eq_zero.mpr hper

theorem criticalNeumann_noSolution_of_nonzero_integral
    (hn : (∫ t in 0..T, spatialMean D (fun x => g x t)) ≠ 0) :
    ¬ ∃ u, IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u := by
  rintro ⟨u, hu⟩
  exact hn (criticalNeumann_period_integral_zero hu)

def dispatch_critical_neumann_noSolution
    (hn : (∫ t in 0..T, spatialMean D (fun x => g x t)) ≠ 0) :
    DispatchOutcome (∃ u, IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u) :=
  .noSolution (criticalNeumann_noSolution_of_nonzero_integral hn)

theorem criticalNeumann_const_shift_solution {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u) (c : ℝ) :
    IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T (fun x t => u x t + c) ∧
      ∀ x t, (u x t + c) - u x t = c := by
  obtain ⟨J, hP, hL, hR⟩ := hu
  let K : ParabolicC21PeriodicOn D T (fun x t => u x t + c) :=
    { J with
      periodic := fun x hx t => congrArg (· + c) (J.periodic x hx t)
      continuous := J.continuous.add continuousOn_const
      space1 := fun x hx t => (J.space1 x hx t).add_const c
      time := fun x hx t => (J.time x hx t).add_const c }
  refine ⟨⟨K, hP, ?_, ?_⟩, fun x t => add_sub_cancel_left (u x t) c⟩
  · intro t
    simpa [criticalNeumannProblem, BoundaryOp1D.neumann, BoundaryOp1D.evalLeft] using hL t
  · intro t
    simpa [criticalNeumannProblem, BoundaryOp1D.neumann, BoundaryOp1D.evalRight] using hR t

/-- Two existing classical solutions can differ by a nonzero constant at every point and time. -/
def dispatch_critical_neumann_free_mean_inapplicable {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u) :
    DispatchOutcome (∃ v, IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T v) :=
  .inapplicable
    (∀ v w, IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T v →
      IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T w →
      ∀ x ∈ D.closed, ∀ t, v x t = w x t)
    (fun h => by
      have he := h (fun x t => u x t + 1) u (criticalNeumann_const_shift_solution hu 1).1 hu
        D.a ⟨le_rfl, D.hab.le⟩ 0
      linarith)

private theorem integralZero_exists_zero {w : ℝ → ℝ} (hc : ContinuousOn w D.closed)
    (hz : (∫ x in D.a..D.b, w x) = 0) : ∃ x ∈ D.closed, w x = 0 := by
  have hK : IsCompact D.closed := isCompact_Icc
  have hn : D.closed.Nonempty := ⟨D.a, le_rfl, D.hab.le⟩
  obtain ⟨l, hl, hmin⟩ := hK.exists_isMinOn hn hc
  obtain ⟨r, hr, hmax⟩ := hK.exists_isMaxOn hn hc
  have hi : IntervalIntegrable w volume D.a D.b :=
    (show ContinuousOn w [[D.a, D.b]] by rwa [uIcc_of_le D.hab.le]).intervalIntegrable
  have h₁ : w l ≤ 0 := by
    have H := intervalIntegral.integral_mono_on D.hab.le (intervalIntegrable_const (c := w l)) hi
      (fun x hx => hmin hx)
    rw [hz, intervalIntegral.integral_const, smul_eq_mul] at H
    exact nonpos_of_mul_nonpos_right H D.length_pos
  have h₂ : 0 ≤ w r := by
    have H := intervalIntegral.integral_mono_on D.hab.le hi (intervalIntegrable_const (c := w r))
      (fun x hx => hmax hx)
    rw [hz, intervalIntegral.integral_const, smul_eq_mul] at H
    exact nonneg_of_mul_nonneg_right H D.length_pos
  rcases le_total l r with hh | hh
  · have hs : Icc l r ⊆ D.closed := Icc_subset_Icc hl.1 hr.2
    obtain ⟨x, hx, hw⟩ := intermediate_value_Icc hh (hc.mono hs) ⟨h₁, h₂⟩
    exact ⟨x, hs hx, hw⟩
  · have hs : Icc r l ⊆ D.closed := Icc_subset_Icc hr.1 hl.2
    obtain ⟨x, hx, hw⟩ := intermediate_value_Icc' hh (hc.mono hs) ⟨h₁, h₂⟩
    exact ⟨x, hs hx, hw⟩

private theorem integral_sq_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, (f x) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let m := (∫ x in a..b, f x) / (b - a)
  have hf : ContinuousOn f [[a, b]] := by rwa [uIcc_of_le hab.le]
  have hsq := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun x => sq_nonneg (f x - m))
  simp only [show ∀ x, (f x - m) ^ 2 = f x ^ 2 - (2 * m) * f x + m ^ 2 by intro x; ring] at hsq
  have hfi := hf.intervalIntegrable (μ := volume)
  have hpi : IntervalIntegrable (fun x => f x ^ 2) volume a b := (hf.pow 2).intervalIntegrable
  rw [intervalIntegral.integral_add (hpi.sub (hfi.const_mul (2 * m)))
      (intervalIntegrable_const (c := m ^ 2)), intervalIntegral.integral_sub hpi
      (hfi.const_mul (2 * m)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul] at hsq
  have H := mul_nonneg (sub_pos.mpr hab).le hsq
  dsimp only [m] at H
  apply sub_nonneg.mp
  convert H using 1
  field_simp [sub_ne_zero.mpr hab.ne']; ring

private theorem local_poincare {w w' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha : D.a ≤ a) (hb : b ≤ D.b)
    (hd : ∀ x ∈ D.closed, HasDerivWithinAt w (w' x) D.closed x)
    (hc : ContinuousOn w' D.closed) :
    (w b - w a) ^ 2 ≤ (b - a) * ∫ x in D.a..D.b, w' x ^ 2 := by
  have hs : Icc a b ⊆ D.closed := Icc_subset_Icc ha hb
  have hi : (∫ x in a..b, w' x) = w b - w a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    · exact fun x hx => ((hd x (hs hx)).mono hs).continuousWithinAt
    · intro x hx
      exact ((hd x (hs ⟨hx.1.le, hx.2.le⟩)).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs)).hasDerivWithinAt
    · exact ((uIcc_of_le hab).symm ▸ hc.mono hs : ContinuousOn w' [[a,b]]).intervalIntegrable
  rw [← hi]
  apply (integral_sq_bound hab (hc.mono hs)).trans
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab)
  have hci : ContinuousOn w' [[D.a, D.b]] := by rwa [uIcc_of_le D.hab.le]
  exact intervalIntegral.integral_mono_interval ha hab hb (Eventually.of_forall (fun _ => sq_nonneg _))
    ((hci.pow 2).intervalIntegrable)

/-- One-dimensional Poincaré inequality from a zero of a continuous mean-zero function. -/
theorem poincare_1d_zero_mean_l2 {w w' : ℝ → ℝ}
    (hd : ∀ x ∈ D.closed, HasDerivWithinAt w (w' x) D.closed x)
    (hc : ContinuousOn w' D.closed) (hz : (∫ x in D.a..D.b, w x) = 0) :
    (∫ x in D.a..D.b, w x ^ 2) ≤ D.length ^ 2 / 2 * ∫ x in D.a..D.b, w' x ^ 2 := by
  have hw : ContinuousOn w D.closed := fun x hx => (hd x hx).continuousWithinAt
  obtain ⟨z, hzcl, hz₀⟩ := integralZero_exists_zero hw hz
  let E := ∫ x in D.a..D.b, w' x ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall D.hab.le (fun _ => sq_nonneg _)
  have hp (x : ℝ) (hx : x ∈ D.closed) : w x ^ 2 ≤ |x - z| * E := by
    rcases le_total x z with hxz | hzx
    · have h := local_poincare hxz hx.1 hzcl.2 hd hc
      rw [hz₀, zero_sub, neg_sq] at h
      simpa only [abs_of_nonpos (sub_nonpos.mpr hxz), neg_sub] using h
    · have h := local_poincare hzx hzcl.1 hx.2 hd hc
      rw [hz₀, sub_zero] at h
      simpa only [abs_of_nonneg (sub_nonneg.mpr hzx)] using h
  have HA : Continuous fun x : ℝ => |x - z| := by fun_prop
  have hi : IntervalIntegrable (fun x => w x ^ 2) volume D.a D.b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le D.hab.le]
    exact hw.pow 2
  have hs := intervalIntegral.integral_mono_on D.hab.le hi
    ((HA.mul continuous_const).intervalIntegrable _ _ : IntervalIntegrable (fun x => |x-z| * E) volume D.a D.b) hp
  change (∫ x in D.a..D.b, w x ^ 2) ≤ ∫ x in D.a..D.b, |x-z| * E at hs
  rw [intervalIntegral.integral_mul_const] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ hE)
  have hleft : (∫ x in D.a..z, |x-z|) = (z - D.a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => z - x) (fun x hx => by
      rw [uIcc_of_le hzcl.1] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub])]
    calc
      (∫ x in D.a..z, z - x) = -(z-z)^2/2 - (-(D.a-z)^2/2) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(x-z)^2/2)
        · intro x _
          have hd₀ := (((hasDerivAt_id x).sub_const z).pow 2).neg.div_const 2
          convert hd₀ using 1
          · simp
          · simp
            ring
        · exact (continuous_const.sub continuous_id).intervalIntegrable _ _
      _ = _ := by ring
  have hright : (∫ x in z..D.b, |x-z|) = (D.b - z) ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => x - z) (fun x hx => by
      rw [uIcc_of_le hzcl.2] at hx
      exact abs_of_nonneg (sub_nonneg.mpr hx.1))]
    calc
      (∫ t in z..D.b, t - z) = (D.b-z)^2/2 - (z-z)^2/2 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x-z)^2/2)
        · intro x _
          have hd₀ := (((hasDerivAt_id x).sub_const z).pow 2).div_const 2
          convert hd₀ using 1 <;> simp
        · exact (continuous_id.sub continuous_const).intervalIntegrable _ _
      _ = _ := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (HA.intervalIntegrable D.a z)
    (HA.intervalIntegrable z D.b), hleft, hright, Domain1D.length]
  nlinarith [mul_nonneg (sub_nonneg.mpr hzcl.1) (sub_nonneg.mpr hzcl.2)]

private def l2Distance (D : Domain1D) (u v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in D.a..D.b, (u x t - v x t) ^ 2

private theorem equalMean_all {u v : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u)
    (hv : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T v)
    (h₀ : spatialMean D (fun x => u x t₀) = spatialMean D (fun x => v x t₀)) (t : ℝ) :
    spatialMean D (fun x => u x t) = spatialMean D (fun x => v x t) := by
  have hd s := (criticalNeumann_mean_deriv hu s).sub (criticalNeumann_mean_deriv hv s)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
    (fun s _ => by simpa only [sub_self] using hd s)
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero, Pi.sub_apply, h₀, sub_self, sub_zero] at he
  exact sub_eq_zero.mp he.symm

theorem criticalNeumann_same_mean_l2_decay {u v : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u)
    (hv : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T v)
    (h₀ : spatialMean D (fun x => u x t₀) = spatialMean D (fun x => v x t₀)) :
    (∀ t, spatialMean D (fun x => u x t) = spatialMean D (fun x => v x t)) ∧
    ∀ t ≥ t₀, (∫ x in D.a..D.b, (u x t - v x t) ^ 2) ≤
      Real.exp (-(4 * (t - t₀) / (ε * D.length ^ 2))) *
        ∫ x in D.a..D.b, (u x t₀ - v x t₀) ^ 2 := by
  have hm := equalMean_all hu hv h₀
  refine ⟨hm, ?_⟩
  obtain ⟨U, hU, hUL, hUR⟩ := hu
  obtain ⟨V, hV, hVL, hVR⟩ := hv
  let w := fun x t => u x t - v x t
  let wx := fun x t => U.ux x t - V.ux x t
  let wxx := fun x t => U.uxx x t - V.uxx x t
  let wt := fun x t => U.ut x t - V.ut x t
  have cw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (D.closed ×ˢ univ) := U.continuous.sub V.continuous
  have cx : ContinuousOn (fun p : ℝ × ℝ => wx p.1 p.2) (D.closed ×ˢ univ) := U.continuous_ux.sub V.continuous_ux
  have cxx : ContinuousOn (fun p : ℝ × ℝ => wxx p.1 p.2) (D.closed ×ˢ univ) := U.continuous_uxx.sub V.continuous_uxx
  have ct : ContinuousOn (fun p : ℝ × ℝ => wt p.1 p.2) (D.closed ×ˢ univ) := U.continuous_ut.sub V.continuous_ut
  let E := l2Distance D u v
  let Q := fun t => ∫ x in D.a..D.b, wx x t ^ 2
  have hE (t : ℝ) : HasDerivAt E (-(2 / ε) * Q t) t := by
    have hb (x : ℝ) (hx : x ∈ D.interior) : wt x t = (1 / ε) * wxx x t := by
      have hu := hU x hx t
      have hv := hV x hx t
      dsimp [criticalNeumannProblem, Parabolic1DProblem.stdResidual] at hu hv
      dsimp [wt, wxx]
      linarith
    have hprod := spatialFTC (D := D)
      (fun x hx => (U.space1 x hx t |>.sub (V.space1 x hx t)).mul
        (U.space2 x hx t |>.sub (V.space2 x hx t)))
      ((sliceCont (D := D) cx t).mul (sliceCont (D := D) cx t) |>.add
        ((sliceCont (D := D) cw t).mul (sliceCont (D := D) cxx t)))
    obtain ⟨hul, hur⟩ := neumann_ends (D := D) U hUL hUR t
    obtain ⟨hvl, hvr⟩ := neumann_ends (D := D) V hVL hVR t
    change (∫ x in D.a..D.b, wx x t * wx x t + w x t * wxx x t) =
      w D.b t * wx D.b t - w D.a t * wx D.a t at hprod
    have hqi : IntervalIntegrable (fun x => wx x t ^ 2) volume D.a D.b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le D.hab.le]
      exact (sliceCont (D := D) cx t).pow 2
    have hwi := sliceInt (D := D) (f := fun x s => w x s * wxx x s) (cw.mul cxx) t
    simp only [← pow_two, wx, hul, hur, hvl, hvr, sub_self, mul_zero] at hprod
    change (∫ x in D.a..D.b, wx x t ^ 2 + w x t * wxx x t) = 0 at hprod
    rw [intervalIntegral.integral_add hqi hwi] at hprod
    have hd := spatialIntegral_hasDerivAt (D := D)
      (f := fun x t => w x t ^ 2) (ft := fun x t => 2 * w x t * wt x t)
      (cw.pow 2) ((continuousOn_const.mul cw).mul ct)
      (fun x hx s => by
        convert ((U.time x hx s).sub (V.time x hx s)).pow 2 using 1
        simp [w, wt]) t
    change HasDerivAt (fun s => ∫ x in D.a..D.b, w x s ^ 2) (-(2 / ε) * Q t) t
    convert hd using 1
    have he := integral_of_eqOn_interior (D := D)
      (f := fun x => 2 * w x t * wt x t) (q := fun x => (2 / ε) * (w x t * wxx x t))
      (fun x hx => by dsimp only; rw [hb x hx]; ring)
    rw [he, intervalIntegral.integral_const_mul]
    dsimp only [Q]
    rw [neg_mul, ← mul_neg]; congr 1; linarith
  have hp (t : ℝ) : E t ≤ (D.length ^ 2 / 2) * Q t := by
    have hh := hm t
    unfold spatialMean at hh
    have hh' := mul_left_cancel₀ (one_div_ne_zero (D.length_pos.ne')) hh
    apply poincare_1d_zero_mean_l2 (w := fun x => w x t) (w' := fun x => wx x t)
    · exact fun x hx => (U.space1 x hx t).sub (V.space1 x hx t)
    · exact sliceCont (D := D) cx t
    · change (∫ x in D.a..D.b, u x t - v x t) = 0
      rw [intervalIntegral.integral_sub (sliceInt (D := D) U.continuous t)
        (sliceInt (D := D) V.continuous t), hh', sub_self]
  let ρ := 4 / (ε * D.length ^ 2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity [D.length_pos]
  have hρ' : ρ * (D.length ^ 2 / 2) = 2 / ε := by
    dsimp [ρ]
    field_simp [hε.ne', D.length_pos.ne']; ring
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp (ρ * (s - t₀)) * E s)
      (Real.exp (ρ * (t - t₀)) * (ρ * E t - (2/ε) * Q t)) t := by
    have h := ((((hasDerivAt_id t).sub_const t₀).const_mul ρ).exp).mul (hE t)
    convert h using 1
    · rfl
    · simp only [id_eq]; ring
  have hanti : Antitone (fun s => Real.exp (ρ * (s - t₀)) * E s) := by
    apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    have h := mul_le_mul_of_nonneg_left (hp s) hρ.le
    rw [← mul_assoc, hρ'] at h
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h)
  intro t ht
  have ht' : Real.exp (ρ * (t - t₀)) * E t ≤ Real.exp (ρ * (t₀ - t₀)) * E t₀ := hanti ht
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at ht'
  have h : E t ≤ E t₀ / Real.exp (ρ * (t - t₀)) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])
  have hr : ρ * (t - t₀) = 4 * (t - t₀) / (ε * D.length ^ 2) := by dsimp [ρ]; ring
  rw [hr, div_eq_inv_mul, ← Real.exp_neg] at h
  exact h

theorem criticalNeumann_fixed_mean_unique {u v : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u)
    (hv : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T v)
    (h₀ : spatialMean D (fun x => u x t₀) = spatialMean D (fun x => v x t₀)) :
    ∀ x ∈ D.closed, ∀ t, u x t = v x t := by
  intro x hx t
  have hc := criticalNeumann_same_mean_l2_decay hu hv (equalMean_all hu hv h₀ (t-T))
  have he := hc.2 t (by linarith)
  obtain ⟨U, _⟩ := hu
  obtain ⟨V, _⟩ := hv
  have heq : l2Distance D u v (t - T) = l2Distance D u v t := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le D.hab.le] at hy
    have hs : t - T + T = t := by ring
    have hh := U.periodic y hy (t-T)
    have hh' := V.periodic y hy (t-T)
    rw [hs] at hh hh'
    dsimp only
    rw [hh, hh']
  change l2Distance D u v t ≤ _ * l2Distance D u v (t-T) at he
  rw [heq, show t - (t - T) = T by ring] at he
  have hex : Real.exp (-(4 * T / (ε * D.length ^ 2))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity [D.length_pos]))
  by_contra hn
  have hp : 0 < l2Distance D u v t := intervalIntegral.integral_pos D.hab
    ((sliceCont (D := D) (f := fun y s => u y s - v y s) (U.continuous.sub V.continuous) t).pow 2)
    (fun y _ => sq_nonneg (u y t - v y t)) ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩
  exact (not_lt_of_ge he) (mul_lt_of_lt_one_left hp hex)

def neumannFrequency (D : Domain1D) (k : ℕ) : ℝ := (k : ℝ) * Real.pi / D.length

def neumannCosine (D : Domain1D) (k : ℕ) (x : ℝ) : ℝ :=
  Real.cos (neumannFrequency D k * (x - D.a))

def neumannFiniteForcing (D : Domain1D) (s : Finset ℕ) (gBar : ℝ → ℝ)
    (coeff : ℕ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  gBar t + ∑ k ∈ s, coeff k t * neumannCosine D k x

def neumannFiniteSolution (D : Domain1D) (T ε : ℝ) (s : Finset ℕ) (gBar : ℝ → ℝ)
    (coeff : ℕ → ℝ → ℝ) (m₀ x t : ℝ) : ℝ :=
  m₀ + (∫ τ in 0..t, gBar τ) + ∑ k ∈ s,
    periodicScalarResolvent (neumannFrequency D k ^ 2 / ε) T (coeff k) t * neumannCosine D k x

private theorem frequency_pos {k : ℕ} (hk : 0 < k) : 0 < neumannFrequency D k :=
  div_pos (mul_pos (by exact_mod_cast hk) Real.pi_pos) D.length_pos

private def cosineDeriv (D : Domain1D) (k : ℕ) (x : ℝ) : ℝ :=
  -neumannFrequency D k * Real.sin (neumannFrequency D k * (x - D.a))

private theorem cosine_hd (D : Domain1D) (k : ℕ) (x : ℝ) :
    HasDerivAt (neumannCosine D k) (cosineDeriv D k x) x := by
  have h := (((hasDerivAt_id x).sub_const D.a).const_mul (neumannFrequency D k)).cos
  convert h using 1
  · rfl
  · simp only [cosineDeriv, id_eq, mul_one]; ring

private theorem cosine_hd₂ (D : Domain1D) (k : ℕ) (x : ℝ) :
    HasDerivAt (cosineDeriv D k) (-(neumannFrequency D k ^ 2) * neumannCosine D k x) x := by
  have h := ((((hasDerivAt_id x).sub_const D.a).const_mul (neumannFrequency D k)).sin).const_mul
    (-neumannFrequency D k)
  convert h using 1
  · rfl
  · simp only [neumannCosine, id_eq, mul_one]; ring

private theorem sinusoidal_end (D : Domain1D) (k : ℕ) :
    Real.sin (neumannFrequency D k * (D.b - D.a)) = 0 := by
  rw [← Domain1D.length, neumannFrequency, div_mul_cancel₀ _ D.length_pos.ne']
  simp

private theorem cosine_integral (D : Domain1D) {k : ℕ} (hk : 0 < k) :
    (∫ x in D.a..D.b, neumannCosine D k x) = 0 := by
  let W := neumannFrequency D k
  have hw : W ≠ 0 := (frequency_pos (D := D) hk).ne'
  have hf (x : ℝ) : HasDerivAt (fun y => Real.sin (W * (y - D.a)) / W) (neumannCosine D k x) x := by
    have h := ((((hasDerivAt_id x).sub_const D.a).const_mul W).sin).div_const W
    have he : Real.cos (W * (id x - D.a)) * (W * 1) / W = neumannCosine D k x := by
      change Real.cos (W * (x - D.a)) * (W * 1) / W = Real.cos (W * (x - D.a))
      rw [mul_one, mul_div_cancel_right₀ _ hw]
    rw [he] at h
    exact h
  have hc : Continuous (neumannCosine D k) :=
    continuous_iff_continuousAt.mpr (fun x => (cosine_hd D k x).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hc.intervalIntegrable _ _)]
  dsimp only [W]
  rw [sinusoidal_end]; simp

theorem neumannFiniteForcing_spatialMean {s : Finset ℕ} (hk : ∀ k ∈ s, 0 < k)
    (gBar : ℝ → ℝ) (coeff : ℕ → ℝ → ℝ) (t : ℝ) :
    spatialMean D (fun x => neumannFiniteForcing D s gBar coeff x t) = gBar t := by
  have ci k : Continuous (fun x => coeff k t * neumannCosine D k x) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (cosine_hd D k x).continuousAt)
  unfold spatialMean neumannFiniteForcing
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_finsetSum s fun k _ => ci k).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_finsetSum]
  · have hs : (∑ k ∈ s, ∫ x in D.a..D.b, coeff k t * neumannCosine D k x) = 0 :=
      Finset.sum_eq_zero fun k hm => by
        rw [intervalIntegral.integral_const_mul, cosine_integral D (hk k hm), mul_zero]
    rw [hs, add_zero, smul_eq_mul, ← Domain1D.length, ← mul_assoc, one_div_mul_cancel D.length_pos.ne', one_mul]
  · exact fun k _ => (ci k).intervalIntegrable _ _

/-- The witness carries the prescribed mean, oscillation bound, uniqueness and decay. -/
def CriticalNeumannFiniteCertificate (D : Domain1D) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (s : Finset ℕ) (gBar : ℝ → ℝ) (coeff : ℕ → ℝ → ℝ) (bound : ℕ → ℝ) (m₀ : ℝ) : Prop :=
  let P := criticalNeumannProblem D T ε hT hε (neumannFiniteForcing D s gBar coeff)
  ∃ u, u = neumannFiniteSolution D T ε s gBar coeff m₀ ∧ IsClassicalPeriodicSolution P T u ∧
    (∀ t, spatialMean D (fun x => u x t) = m₀ + ∫ τ in 0..t, gBar τ) ∧
    (∀ x ∈ D.closed, ∀ t, |u x t - (m₀ + ∫ τ in 0..t, gBar τ)| ≤
      ε * ∑ k ∈ s, bound k * D.length ^ 2 / ((k : ℝ) * Real.pi) ^ 2) ∧
    (∀ v, IsClassicalPeriodicSolution P T v → spatialMean D (fun x => v x 0) = m₀ →
      ∀ x ∈ D.closed, ∀ t, v x t = u x t) ∧
    (∀ v w, IsClassicalPeriodicSolution P T v → IsClassicalPeriodicSolution P T w → ∀ t₀,
      spatialMean D (fun x => v x t₀) = spatialMean D (fun x => w x t₀) →
      (∀ t, spatialMean D (fun x => v x t) = spatialMean D (fun x => w x t)) ∧
      ∀ t ≥ t₀, (∫ x in D.a..D.b, (v x t - w x t) ^ 2) ≤
        Real.exp (-(4 * (t - t₀) / (ε * D.length ^ 2))) *
          ∫ x in D.a..D.b, (v x t₀ - w x t₀) ^ 2)

theorem criticalNeumann_finiteMode_exists_unique {s : Finset ℕ} {gBar : ℝ → ℝ}
    {coeff : ℕ → ℝ → ℝ} {bound : ℕ → ℝ} {m₀ : ℝ}
    (hk : ∀ k ∈ s, 0 < k) (cg : Continuous gBar) (pg : Periodic gBar T)
    (hg : (∫ τ in 0..T, gBar τ) = 0) (cc : ∀ k ∈ s, Continuous (coeff k))
    (pc : ∀ k ∈ s, Periodic (coeff k) T) (hb : ∀ k ∈ s, ∀ t, |coeff k t| ≤ bound k) :
    CriticalNeumannFiniteCertificate D T ε hT hε s gBar coeff bound m₀ := by
  classical
  let W := neumannFrequency D
  let φ := neumannCosine D
  let X := cosineDeriv D
  let μ := fun k => W k ^ 2 / ε
  let A := fun k => periodicScalarResolvent (μ k) T (coeff k)
  let M := fun t => m₀ + ∫ τ in 0..t, gBar τ
  let B := fun k t => coeff k t - μ k * A k t
  let u := neumannFiniteSolution D T ε s gBar coeff m₀
  have hμ k (hs : k ∈ s) : 0 < μ k := div_pos (sq_pos_of_pos (frequency_pos (hk k hs))) hε
  have hAd k (hs : k ∈ s) (t : ℝ) : HasDerivAt (A k) (B k t) t :=
    periodicScalarResolvent_hasDerivAt (hμ k hs) hT (cc k hs) (pc k hs) t
  have hAc k (hs : k ∈ s) : Continuous (A k) :=
    continuous_iff_continuousAt.mpr (fun t => (hAd k hs t).continuousAt)
  have hBc k (hs : k ∈ s) : Continuous (B k) :=
    (cc k hs).sub (continuous_const.mul (hAc k hs))
  have hAp k (hs : k ∈ s) : Periodic (A k) T := periodicScalarResolvent_periodic (pc k hs) (μ k)
  have hMd t : HasDerivAt M (gBar t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
      (cg.aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter cg.continuousAt
    exact h.const_add m₀
  have hMc : Continuous M := continuous_iff_continuousAt.mpr (fun t => (hMd t).continuousAt)
  have hMp : Periodic M T := by
    intro t
    have h := pg.intervalIntegral_add_eq t 0
    simp only [zero_add, hg] at h
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (cg.intervalIntegrable (μ := volume) 0 t) (cg.intervalIntegrable t (t+T))
    simp only [h, add_zero] at hi
    exact congrArg (m₀ + ·) hi.symm
  have hφ k : Continuous (φ k) := continuous_iff_continuousAt.mpr
    (fun x => (cosine_hd D k x).continuousAt)
  have hX k : Continuous (X k) := continuous_iff_continuousAt.mpr
    (fun x => (cosine_hd₂ D k x).continuousAt)
  let Uₓ := fun x t => ∑ k ∈ s, A k t * X k x
  let Uₓₓ := fun x t => ∑ k ∈ s, A k t * (-(W k ^ 2) * φ k x)
  let Uₜ := fun x t => gBar t + ∑ k ∈ s, B k t * φ k x
  let U : ParabolicC21PeriodicOn D T u := by
    refine ⟨?_, ?_, Uₓ, Uₓₓ, Uₜ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ t
      change M (t+T) + (∑ k ∈ s, A k (t+T) * φ k x) = M t + ∑ k ∈ s, A k t * φ k x
      rw [hMp t]
      congr 1
      exact Finset.sum_congr rfl fun k hs => congrArg (· * φ k x) (hAp k hs t)
    · exact ((hMc.comp continuous_snd).add (continuous_finsetSum s fun k hs =>
        ((hAc k hs).comp continuous_snd).mul ((hφ k).comp continuous_fst))).continuousOn
    · exact (continuous_finsetSum s fun k hs =>
        ((hAc k hs).comp continuous_snd).mul ((hX k).comp continuous_fst)).continuousOn
    · exact (continuous_finsetSum s fun k hs =>
        ((hAc k hs).comp continuous_snd).mul (continuous_const.mul ((hφ k).comp continuous_fst))).continuousOn
    · exact ((cg.comp continuous_snd).add (continuous_finsetSum s fun k hs =>
        ((hBc k hs).comp continuous_snd).mul ((hφ k).comp continuous_fst))).continuousOn
    · intro x _ t
      exact ((HasDerivAt.fun_sum (u := s) fun k _ =>
        (cosine_hd D k x).const_mul (A k t)).const_add (M t)).hasDerivWithinAt
    · intro x _ t
      exact (HasDerivAt.fun_sum (u := s) fun k _ =>
        (cosine_hd₂ D k x).const_mul (A k t)).hasDerivWithinAt
    · intro x _ t
      exact (hMd t).add (HasDerivAt.fun_sum (u := s) fun k hs => (hAd k hs t).mul_const (φ k x))
  have hxEnds (k : ℕ) : X k D.a = 0 ∧ X k D.b = 0 := by
    change -W k * Real.sin (W k * (D.a-D.a)) = 0 ∧ -W k * Real.sin (W k * (D.b-D.a)) = 0
    rw [sinusoidal_end]; simp
  have hsol : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε
      (neumannFiniteForcing D s gBar coeff)) T u := by
    refine ⟨U, ?_, ?_, ?_⟩
    · intro x _ t
      change (gBar t + ∑ k ∈ s, B k t * φ k x) - 1 / ε * (∑ k ∈ s, A k t * (-(W k ^ 2) * φ k x)) +
        0 * U.ux x t + 0 - (gBar t + ∑ k ∈ s, coeff k t * φ k x) = 0
      rw [Finset.mul_sum]
      simp only [zero_mul, add_zero]
      rw [show (∑ k ∈ s, B k t * φ k x) = (∑ k ∈ s, coeff k t * φ k x) +
        ∑ k ∈ s, 1 / ε * (A k t * (-(W k ^ 2) * φ k x)) by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
          intro k _; dsimp [B, μ]; ring]
      ring
    · intro t
      simp [criticalNeumannProblem, BoundaryOp1D.neumann, BoundaryOp1D.evalLeft,
        show U.ux D.a t = Uₓ D.a t from rfl, Uₓ, fun k => (hxEnds k).1]
    · intro t
      simp [criticalNeumannProblem, BoundaryOp1D.neumann, BoundaryOp1D.evalRight,
        show U.ux D.b t = Uₓ D.b t from rfl, Uₓ, fun k => (hxEnds k).2]
  have hmean (t : ℝ) : spatialMean D (fun x => u x t) = M t := by
    have ci k : Continuous (fun x => A k t * φ k x) := continuous_const.mul (hφ k)
    change (1 / D.length) * (∫ x in D.a..D.b, M t + ∑ k ∈ s, A k t * φ k x) = M t
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_finsetSum s fun k _ => ci k).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_finsetSum]
    · have hsum : (∑ k ∈ s, ∫ x in D.a..D.b, A k t * φ k x) = 0 :=
        Finset.sum_eq_zero fun k hs => by
          rw [intervalIntegral.integral_const_mul, cosine_integral D (hk k hs), mul_zero]
      rw [hsum, add_zero, smul_eq_mul, ← Domain1D.length, ← mul_assoc, one_div_mul_cancel D.length_pos.ne', one_mul]
    · exact fun k _ => (ci k).intervalIntegrable _ _
  refine ⟨u, rfl, hsol, hmean, ?_, ?_, ?_⟩
  · intro x _ t
    change |M t + (∑ k ∈ s, A k t * φ k x) - M t| ≤ _
    rw [add_sub_cancel_left, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hs => ?_)
    have he := periodicScalarResolvent_abs_le (hμ k hs) hT (cc k hs) (pc k hs) (hb k hs) t
    calc
      |A k t * φ k x| ≤ |A k t| := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
      _ ≤ bound k / μ k := he
      _ = ε * (bound k * D.length ^ 2 / ((k : ℝ) * Real.pi) ^ 2) := by
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (hk k hs).ne'
        dsimp [μ, W, neumannFrequency]
        field_simp [hk', Real.pi_ne_zero, hε.ne', D.length_pos.ne']
  · intro v hv hvm
    apply criticalNeumann_fixed_mean_unique hv hsol (t₀ := 0)
    rw [hvm, hmean]; simp [M]
  · intro v w hv hw t₀ h₀
    exact criticalNeumann_same_mean_l2_decay hv hw h₀

def dispatch_critical_neumann_certified {s : Finset ℕ} {gBar : ℝ → ℝ}
    {coeff : ℕ → ℝ → ℝ} {bound : ℕ → ℝ} {m₀ : ℝ}
    (hk : ∀ k ∈ s, 0 < k) (cg : Continuous gBar) (pg : Periodic gBar T)
    (hg : (∫ τ in 0..T, gBar τ) = 0) (cc : ∀ k ∈ s, Continuous (coeff k))
    (pc : ∀ k ∈ s, Periodic (coeff k) T) (hb : ∀ k ∈ s, ∀ t, |coeff k t| ≤ bound k) :
    DispatchOutcome (CriticalNeumannFiniteCertificate D T ε hT hε s gBar coeff bound m₀) :=
  .certified (criticalNeumann_finiteMode_exists_unique hk cg pg hg cc pc hb)


end
end M7a1D
