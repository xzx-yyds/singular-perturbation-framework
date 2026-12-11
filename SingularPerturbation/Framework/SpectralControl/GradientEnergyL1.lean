/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.TwoDim.Core
import SingularPerturbation.Framework.TwoDim.Coordinates
import SingularPerturbation.Framework.SpectralControl.Core
import SingularPerturbation.Framework.SpectralControl.SpectralStability

namespace M6bSpecCtrl

open Set Filter MeasureTheory M7a1D M6a2D
open scoped Topology NNReal
noncomputable section

/-- The oriented scaling identity holds even for raw integrands. In particular it
applies to the continuous derivative `φ` of a layer profile, with any jump `J`. -/
theorem scaled_layer_gradient_energy_exact {h : ℝ} (hh : 0 < h) (J x₀ a b : ℝ) (φ : ℝ → ℝ) :
    (∫ x in a..b, (J / h * φ ((x - x₀) / h)) ^ 2) =
      J ^ 2 / h * ∫ z in (a - x₀) / h..(b - x₀) / h, φ z ^ 2 := by
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right (f := fun x => φ (x / h) ^ 2),
    intervalIntegral.integral_comp_div (f := fun x => φ x ^ 2) hh.ne', smul_eq_mul]
  field_simp

private theorem abs_integral_le_sqrt_energy {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b)) :
    (∫ x in a..b, |v x|) ≤ Real.sqrt (b - a) * Real.sqrt (∫ x in a..b, v x ^ 2) := by
  let μ := volume.restrict (Ioc a b)
  have hi : IntervalIntegrable v volume a b := hv.intervalIntegrable_of_Icc hab
  have hs : IntervalIntegrable (fun x => v x ^ 2) volume a b := (hv.pow 2).intervalIntegrable_of_Icc hab
  have hm : MemLp v 2 μ := (memLp_two_iff_integrable_sq hi.1.aestronglyMeasurable).mpr hs.1
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun _ => (1 : ℝ)) (g := v)
    Real.HolderConjugate.two_two (memLp_const (1 : ℝ)) (by simpa using hm)
  simp only [Real.norm_eq_abs, abs_one, one_mul, Real.rpow_two, sq_abs,
    ← Real.sqrt_eq_rpow] at h
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul] at h
  simpa only [one_pow, mul_one] using h

/-- A two-sided quantitative remainder; the leading layer term scales as `J²/h`
when the profile's rescaled energy is bounded away from zero and infinity. -/
theorem composite_layer_gradient_energy_leading_term {a b x₀ h J M : ℝ} {out φ : ℝ → ℝ}
    (hab : a ≤ b) (hh : 0 < h)
    (ho : ContinuousOn out (Icc a b))
    (hp : ContinuousOn φ (Icc ((a - x₀) / h) ((b - x₀) / h)))
    (hM : ∀ x ∈ Icc a b, |out x| ≤ M) :
    let E := J ^ 2 / h * ∫ z in (a - x₀) / h..(b - x₀) / h, φ z ^ 2
    |(∫ x in a..b, (out x + J / h * φ ((x - x₀) / h)) ^ 2) - E| ≤
      2 * M * Real.sqrt (b - a) * Real.sqrt E + M ^ 2 * (b - a) := by
  dsimp only
  rw [← scaled_layer_gradient_energy_exact hh J x₀ a b φ]
  let v := fun x => J / h * φ ((x - x₀) / h)
  change |(∫ x in a..b, (out x + v x) ^ 2) - ∫ x in a..b, v x ^ 2| ≤ _
  have hv : ContinuousOn v (Icc a b) := continuousOn_const.mul
    (hp.comp (by fun_prop) fun _ hx => ⟨div_le_div_of_nonneg_right (sub_le_sub_right hx.1 _) hh.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) hh.le⟩)
  have hMn := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hA : IntervalIntegrable (fun x => (out x + v x) ^ 2) volume a b :=
    ((ho.add hv).pow 2).intervalIntegrable_of_Icc hab
  have hB : IntervalIntegrable (fun x => v x ^ 2) volume a b := (hv.pow 2).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hA hB]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    ((((ho.add hv).pow 2).sub (hv.pow 2)).abs |>.intervalIntegrable_of_Icc hab)
    ((continuousOn_const.add (continuousOn_const.mul hv.abs)).intervalIntegrable_of_Icc hab)
    (g := fun x => M ^ 2 + (2 * M) * |v x|) ?_
  · have hi : IntervalIntegrable (fun x => (2 * M) * |v x|) volume a b :=
      (continuousOn_const.mul hv.abs).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h
    apply h.trans
    have H := mul_le_mul_of_nonneg_left (abs_integral_le_sqrt_energy hab hv) (show 0 ≤ 2 * M by positivity)
    linarith only [H, show (b - a) * M ^ 2 = M ^ 2 * (b - a) by ring,
      show 2 * M * (√(b - a) * √(∫ x in a..b, v x ^ 2)) =
        2 * M * √(b - a) * √(∫ x in a..b, v x ^ 2) by ring]
  · intro x hx
    change |(out x + v x) ^ 2 - v x ^ 2| ≤ _
    rw [show (out x + v x) ^ 2 - v x ^ 2 = out x ^ 2 + 2 * out x * v x by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM x hx) (by norm_num : (0 : ℝ) ≤ 2))
      (abs_nonneg (v x))
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hM x hx) 2
    rw [sq_abs] at hs
    exact add_le_add hs hp

private theorem exp_layer_deriv (h J a x : ℝ) :
    HasDerivAt (fun y => J * Real.exp (-(y - a) / h))
      (-(J / h) * Real.exp (-(x - a) / h)) x := by
  convert ((((hasDerivAt_id x).sub_const a).neg.div_const h).exp.const_mul J) using 1
  · ext y
    simp [Pi.neg_apply]
  · simp only [id_eq, Pi.neg_apply]
    ring

/-- Exact energy of the exponential boundary layer (also valid with oriented bounds). -/
theorem exp_boundary_layer_gradient_energy_exact (h J a b : ℝ) :
    (∫ x in a..b, (deriv (fun y => J * Real.exp (-(y - a) / h)) x) ^ 2) =
      J ^ 2 / (2 * h) * (1 - Real.exp (-2 * (b - a) / h)) := by
  let F := fun x => -(J ^ 2 / (2 * h)) * Real.exp (-2 * (x - a) / h)
  have hF (x : ℝ) : HasDerivAt F ((J / h) ^ 2 * Real.exp (-2 * (x - a) / h)) x := by
    convert (((((hasDerivAt_id x).sub_const a).const_mul (-2)).div_const h).exp.const_mul
      (-(J ^ 2 / (2 * h)))) using 1
    · ext y
      simp only [F, id_eq]
    · simp only [id_eq]
      ring
  have he (x : ℝ) : (deriv (fun y => J * Real.exp (-(y - a) / h)) x) ^ 2 =
      (J / h) ^ 2 * Real.exp (-2 * (x - a) / h) := by
    rw [(exp_layer_deriv h J a x).deriv, mul_pow, neg_sq, ← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp [F, mul_sub]
  ring

private theorem tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - (Real.sinh x / Real.cosh x) ^ 2 := by
    rw [div_pow, sub_div, ← pow_two, ← pow_two, div_self (pow_ne_zero _ (Real.cosh_pos x).ne')]
  rw [he, show Real.sinh / Real.cosh = Real.tanh from
    funext (fun z => (Real.tanh_eq_sinh_div_cosh (x := z)).symm)] at h
  simpa only [Real.tanh_eq_sinh_div_cosh] using h

/-- Exact tanh energy; the integral is over physical coordinates. -/
theorem tanh_internal_layer_gradient_energy_exact {h : ℝ} (hh : 0 < h) (J x₀ L : ℝ) :
    (∫ x in (x₀ - L)..(x₀ + L), (deriv (fun y => J / 2 * Real.tanh ((y - x₀) / h)) x) ^ 2) =
      J ^ 2 / (2 * h) * (Real.tanh (L / h) - Real.tanh (L / h) ^ 3 / 3) := by
  have hd (x : ℝ) : deriv (fun y => J / 2 * Real.tanh ((y - x₀) / h)) x =
      (J / 2) / h * (1 - Real.tanh ((x - x₀) / h) ^ 2) := by
    convert (((tanh_deriv ((x - x₀) / h)).comp x ((hasDerivAt_id x).sub_const x₀ |>.div_const h)).const_mul
      (J / 2)).deriv using 1
    · congr 1
    · ring
  simp_rw [hd]
  rw [scaled_layer_gradient_energy_exact hh (J / 2) x₀ (x₀ - L) (x₀ + L) (fun x => 1 - Real.tanh x ^ 2)]
  simp only [add_sub_cancel_left]
  rw [show (x₀ - L - x₀) / h = -(L / h) by ring]
  have hd' (x : ℝ) : HasDerivAt (fun y => Real.tanh y - Real.tanh y ^ 3 / 3)
      ((1 - Real.tanh x ^ 2) ^ 2) x := by
    convert (tanh_deriv x).sub (((tanh_deriv x).pow 3).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) (by
    apply Continuous.intervalIntegrable
    exact (continuous_const.sub ((continuous_iff_continuousAt.mpr fun x => (tanh_deriv x).continuousAt).pow 2)).pow 2),
    Real.tanh_neg]
  ring

/-- For fixed thickness, sending the half-window through infinitely many layer widths
recovers the whole-line tanh energy. -/
theorem tanh_internal_layer_gradient_energy_limit {h : ℝ} (hh : 0 < h) (J x₀ : ℝ) :
    Tendsto (fun L => ∫ x in (x₀ - L)..(x₀ + L),
      (deriv (fun y => J / 2 * Real.tanh ((y - x₀) / h)) x) ^ 2) atTop (𝓝 (J ^ 2 / (3 * h))) := by
  have hz : Tendsto (fun s : ℝ => Real.exp ((-2) * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).mpr tendsto_id)
  have he (s : ℝ) : Real.tanh s = (1 - Real.exp (-2 * s)) / (1 + Real.exp (-2 * s)) := by
    rw [Real.tanh_eq, show (-2 : ℝ) * s = -s + -s by ring, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_pos s |>.ne', (add_pos (Real.exp_pos s) (inv_pos.mpr (Real.exp_pos s))).ne']
  have hT : Tendsto Real.tanh atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have H := (h1.sub hz).div (h1.add hz) (show (1 : ℝ) + 0 ≠ 0 by norm_num)
    rw [show Real.tanh = (fun s => 1 - Real.exp (-2 * s)) / (fun s => 1 + Real.exp (-2 * s)) from funext he]
    simpa only [sub_zero, add_zero, div_one] using H
  have hL : Tendsto (fun L : ℝ => L / h) atTop atTop := by
    rw [show (fun L : ℝ => L / h) = fun L => id L * h⁻¹ from funext (fun _ => div_eq_mul_inv ..)]
    exact (tendsto_mul_const_atTop_of_pos (inv_pos.mpr hh)).mpr tendsto_id
  have hTL : Tendsto (fun L => Real.tanh (L / h)) atTop (𝓝 1) := hT.comp hL
  simp_rw [tanh_internal_layer_gradient_energy_exact hh J x₀]
  have H := (hTL.sub ((hTL.pow 3).div_const 3)).const_mul (J ^ 2 / (2 * h))
  rwa [show J ^ 2 / (2 * h) * (1 - 1 ^ 3 / 3) = J ^ 2 / (3 * h) by ring] at H

/-- Plane realization of the radial exponential profile. -/
def planeExpLayer (J a h : ℝ) (p : Plane) : ℝ :=
  J * Real.exp (-(Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a) / h)

/-- Weighted radial energy, also identifying the same energy as the integral of the
actual plane gradient on each radial ray with the polar area weight `2πr`. -/
theorem annulus_radial_layer_gradient_energy_exact (A : Annulus2D) {h : ℝ} (hh : 0 < h) (J : ℝ) :
    let E := (2 * Real.pi * J ^ 2 / h) * (A.r1 / 2 + h / 4 -
      (A.r2 / 2 + h / 4) * Real.exp (-2 * (A.r2 - A.r1) / h))
    (∫ r in A.r1..A.r2, (deriv (fun y => J * Real.exp (-(y - A.r1) / h)) r) ^ 2 * (2 * Real.pi * r)) = E ∧
    ∀ θ, (∫ r in A.r1..A.r2,
      planeDot (planeGrad (planeExpLayer J A.r1 h) (polarMap r θ))
        (planeGrad (planeExpLayer J A.r1 h) (polarMap r θ)) * (2 * Real.pi * r)) = E := by
  dsimp only
  let K := 2 * Real.pi * J ^ 2 / h
  let H := fun r => -K * (r / 2 + h / 4) * Real.exp (-2 * (r - A.r1) / h)
  have hder (r : ℝ) : HasDerivAt H
      ((J / h) ^ 2 * Real.exp (-2 * (r - A.r1) / h) * (2 * Real.pi * r)) r := by
    convert (((((hasDerivAt_id r).div_const 2).add_const (h / 4)).const_mul (-K)).mul
      ((((hasDerivAt_id r).sub_const A.r1).const_mul (-2)).div_const h |>.exp)) using 1
    · ext y
      simp only [H, Pi.mul_apply, id_eq]
    · dsimp [K, id_eq]
      field_simp
      ring
  have he (r : ℝ) : (deriv (fun y => J * Real.exp (-(y - A.r1) / h)) r) ^ 2 * (2 * Real.pi * r) =
      (J / h) ^ 2 * Real.exp (-2 * (r - A.r1) / h) * (2 * Real.pi * r) := by
    rw [(exp_layer_deriv h J A.r1 r).deriv, mul_pow, neg_sq, ← Real.exp_nat_mul]
    congr 3
    ring
  have hE : (∫ r in A.r1..A.r2, (deriv (fun y => J * Real.exp (-(y - A.r1) / h)) r) ^ 2 * (2 * Real.pi * r)) =
      K * (A.r1 / 2 + h / 4 - (A.r2 / 2 + h / 4) * Real.exp (-2 * (A.r2 - A.r1) / h)) := by
    simp_rw [he]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (by
      apply Continuous.intervalIntegrable; fun_prop)]
    simp [H]
    ring
  refine ⟨hE, fun θ => ?_⟩
  rw [← hE]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le A.hr12.le] at hr
  have hp := A.hr1.trans_le hr.1
  have hdiff : DifferentiableAt ℝ (planeExpLayer J A.r1 h) (polarMap r θ) := by
    unfold planeExpLayer
    have hh' : (polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2 ≠ 0 := by
      rw [polarMap_radius_sq]; positivity
    have hs : DifferentiableAt ℝ (fun p : Plane => p.1 ^ 2 + p.2 ^ 2) (polarMap r θ) := by fun_prop
    have hsqrt : DifferentiableAt ℝ (fun p : Plane => √(p.1 ^ 2 + p.2 ^ 2)) (polarMap r θ) := hs.sqrt hh'
    fun_prop
  dsimp only
  rw [polarPullback_grad_sq_eq hp.ne' hdiff]
  have hpull (s α : ℝ) (hs : 0 ≤ s) : polarPullback (planeExpLayer J A.r1 h) s α =
      J * Real.exp (-(s - A.r1) / h) := by
    unfold polarPullback planeExpLayer
    rw [polarMap_radius hs]
  rw [show polarPullback (planeExpLayer J A.r1 h) r = _ from funext (fun α => hpull r α hp.le), deriv_const,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  have hx : (fun s => polarPullback (planeExpLayer J A.r1 h) s θ) =ᶠ[𝓝 r]
      fun s => J * Real.exp (-(s - A.r1) / h) := by
    filter_upwards [Ioi_mem_nhds hp] with s hs
    exact hpull s θ (le_of_lt hs)
  rw [hx.deriv_eq]

/-- Smooth convex regularization of the absolute value. -/
def regAbs (δ w : ℝ) : ℝ := Real.sqrt (w ^ 2 + δ ^ 2) - δ

/-- The first derivative of the regularized absolute value. -/
def regSign (δ w : ℝ) : ℝ := w / Real.sqrt (w ^ 2 + δ ^ 2)

/-- The second derivative of the regularized absolute value. -/
def regCurvature (δ w : ℝ) : ℝ := δ ^ 2 / (Real.sqrt (w ^ 2 + δ ^ 2)) ^ 3

private theorem regRadicand_pos {δ : ℝ} (hd : 0 < δ) (w : ℝ) : 0 < w ^ 2 + δ ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hd)

private theorem regAbs_first {δ : ℝ} (hd : 0 < δ) (w : ℝ) :
    HasDerivAt (regAbs δ) (regSign δ w) w := by
  have h := (Real.hasDerivAt_sqrt (regRadicand_pos hd w).ne').comp w
    (((hasDerivAt_id w).pow 2).add_const (δ ^ 2))
  convert h.sub_const δ using 1
  · rfl
  · unfold regSign
    simp only [id_eq]
    ring

private theorem regSign_first {δ : ℝ} (hd : 0 < δ) (w : ℝ) :
    HasDerivAt (regSign δ) (regCurvature δ w) w := by
  let r := Real.sqrt (w ^ 2 + δ ^ 2)
  have hp : 0 < r := Real.sqrt_pos.mpr (regRadicand_pos hd w)
  have hr : r ^ 2 = w ^ 2 + δ ^ 2 := Real.sq_sqrt (regRadicand_pos hd w).le
  have hs : HasDerivAt (fun z => Real.sqrt (z ^ 2 + δ ^ 2)) (w / r) w := by
    convert (regAbs_first hd w).add_const δ using 1
    · ext z
      simp [regAbs]
    · rfl
  convert (hasDerivAt_id w).div hs hp.ne' using 1
  · rfl
  · change δ ^ 2 / r ^ 3 = (1 * r - w * (w / r)) / r ^ 2
    field_simp [hp.ne']
    linarith only [hr]

private theorem regAbs_comparison {δ : ℝ} (hd : 0 < δ) (w : ℝ) :
    0 ≤ regAbs δ w ∧ regAbs δ w ≤ |w| ∧ |w| ≤ regAbs δ w + δ := by
  have hr : 0 ≤ w ^ 2 + δ ^ 2 := (regRadicand_pos hd w).le
  have hs : |w| ≤ √(w ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hd' : δ ≤ √(w ^ 2 + δ ^ 2) := by
    simpa only [Real.sqrt_sq hd.le] using Real.sqrt_le_sqrt (show δ ^ 2 ≤ w ^ 2 + δ ^ 2 by nlinarith [sq_nonneg w])
  have hsum : √(w ^ 2 + δ ^ 2) ≤ |w| + δ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg (abs_nonneg _) hd.le, by nlinarith only [sq_abs w, mul_nonneg (abs_nonneg w) hd.le]⟩
  unfold regAbs
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem regCurvature_nonneg (δ w : ℝ) : 0 ≤ regCurvature δ w := by
  unfold regCurvature
  positivity

private theorem abs_mul_regCurvature_le {δ : ℝ} (hd : 0 < δ) (w : ℝ) :
    |w| * regCurvature δ w ≤ 1 / 2 := by
  let r := √(w ^ 2 + δ ^ 2)
  have hp : 0 < r := Real.sqrt_pos.mpr (regRadicand_pos hd w)
  have hr : r ^ 2 = w ^ 2 + δ ^ 2 := Real.sq_sqrt (regRadicand_pos hd w).le
  have hδr : δ ≤ r := by
    unfold r
    simpa only [Real.sqrt_sq hd.le] using Real.sqrt_le_sqrt (show δ ^ 2 ≤ w ^ 2 + δ ^ 2 by nlinarith [sq_nonneg w])
  have he : 2 * |w| * δ ≤ r ^ 2 := by nlinarith only [sq_nonneg (|w| - δ), sq_abs w, hr]
  unfold regCurvature
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right he hd.le, mul_le_mul_of_nonneg_left hδr (sq_nonneg r)]

/-- Pointwise bounds, genuine derivatives, and both one-sided limits. -/
theorem regAbs_props (w : ℝ) :
    (∀ δ > 0, (0 ≤ regAbs δ w ∧ regAbs δ w ≤ |w| ∧ |w| ≤ regAbs δ w + δ) ∧
      HasDerivAt (regAbs δ) (regSign δ w) w ∧
      HasDerivAt (regSign δ) (regCurvature δ w) w ∧
      0 < regCurvature δ w ∧ |w| * regCurvature δ w ≤ 1 / 2) ∧
    Tendsto (fun δ => |w| * regCurvature δ w) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ => regAbs δ w) (𝓝[>] 0) (𝓝 |w|) := by
  refine ⟨fun δ hd => ⟨regAbs_comparison hd w, regAbs_first hd w, regSign_first hd w, ?_,
    abs_mul_regCurvature_le hd w⟩, ?_, ?_⟩
  · exact div_pos (sq_pos_of_pos hd) (pow_pos (Real.sqrt_pos.mpr (regRadicand_pos hd w)) _)
  · by_cases hw : w = 0
    · simp [hw]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hd : ContinuousAt (fun δ : ℝ => |w| * regCurvature δ w) 0 := by
      unfold regCurvature
      have hn : (√(w ^ 2 + (0 : ℝ) ^ 2)) ^ 3 ≠ 0 := by
        simp [Real.sqrt_sq_eq_abs, hw]
      fun_prop
    simpa [regCurvature] using hd.tendsto
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous (fun δ => regAbs δ w) := by unfold regAbs; fun_prop
    simpa [regAbs, Real.sqrt_sq_eq_abs] using (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- The singular term separated from the bounded edge term and the far-edge exponential. -/
theorem annulus_radial_layer_gradient_energy_leading_term (A : Annulus2D) {h : ℝ}
    (hh : 0 < h) (J : ℝ) :
    (∫ r in A.r1..A.r2, (deriv (fun y => J * Real.exp (-(y - A.r1) / h)) r) ^ 2 * (2 * Real.pi * r)) =
      Real.pi * A.r1 * J ^ 2 / h + Real.pi * J ^ 2 / 2 -
        (2 * Real.pi * J ^ 2 / h) * (A.r2 / 2 + h / 4) * Real.exp (-2 * (A.r2 - A.r1) / h) := by
  rw [(annulus_radial_layer_gradient_energy_exact A hh J).1]
  field_simp
  ring

private theorem slice_integrable {D : Domain1D} {T : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ T)) {t : ℝ} (ht : t ∈ T) :
    IntervalIntegrable (fun x => f x t) volume D.a D.b :=
  (hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx, ht⟩)).intervalIntegrable_of_Icc D.hab.le

private theorem slice_integral_continuous {D : Domain1D} {t₀ t₁ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ Icc t₀ t₁)) :
    ContinuousOn (fun t => ∫ x in D.a..D.b, f x t) (Icc t₀ t₁) := by
  intro t ht
  let μ := volume.restrict (Ioc D.a D.b)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hT : ∀ᶠ s in 𝓝[Icc t₀ t₁] t, s ∈ Icc t₀ t₁ := self_mem_nhdsWithin
  have hx : ∀ᵐ x ∂μ, x ∈ D.closed := (ae_restrict_mem measurableSet_Ioc).mono Ioc_subset_Icc_self
  simp only [ContinuousWithinAt, intervalIntegral.integral_of_le D.hab.le]
  exact tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := fun s x => f x s)
    (fun _ => M) (hT.mono fun s hs => (slice_integrable hf hs).1.aestronglyMeasurable)
    (hT.mono fun s hs => hx.mono fun x hxc => hM (x, s) ⟨hxc, hs⟩)
    (integrable_const M) (hx.mono fun x hxc =>
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hxc, hs⟩)) t ht)

private theorem slice_integral_derivative {D : Domain1D} {t₀ t₁ : ℝ} {f ft : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (D.closed ×ˢ Icc t₀ t₁))
    (hft : ContinuousOn (fun p : ℝ × ℝ => ft p.1 p.2) (D.closed ×ˢ Icc t₀ t₁))
    (hd : ∀ x ∈ D.interior, ∀ t ∈ Ioo t₀ t₁, HasDerivAt (f x) (ft x t) t) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    HasDerivAt (fun s => ∫ x in D.a..D.b, f x s) (∫ x in D.a..D.b, ft x t) t := by
  let μ := volume.restrict (Ioo D.a D.b)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hft
  have hT : Ioo t₀ t₁ ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hx : ∀ᵐ x ∂μ, x ∈ D.interior := ae_restrict_mem measurableSet_Ioo
  have hint {g : ℝ → ℝ → ℝ} (hc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (D.closed ×ˢ Icc t₀ t₁)) {s : ℝ} (hs : s ∈ Ioo t₀ t₁) : Integrable (fun x => g x s) μ :=
    Integrable.mono_measure (slice_integrable hc (Ioo_subset_Icc_self hs)).1
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  simp only [intervalIntegral.integral_of_le D.hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun s x => f x s)
    (F' := fun s x => ft x s) (bound := fun _ => M) hT
    ((show ∀ᶠ s in 𝓝 t, s ∈ Ioo t₀ t₁ from hT).mono fun _ hs => (hint hf hs).aestronglyMeasurable)
    (hint hf ht) (hint hft ht).aestronglyMeasurable
    (hx.mono fun x hx' s hs => hM (x, s) ⟨Ioo_subset_Icc_self hx', Ioo_subset_Icc_self hs⟩)
    (integrable_const M) (hx.mono fun x hx' => hd x hx')).2

private theorem regSign_reaction {δ w r lam : ℝ} (hd : 0 < δ) (hr : lam * |w| ≤ if 0 ≤ w then r else -r) :
    lam * regAbs δ w - regSign δ w * r ≤ max 0 (-lam) * δ := by
  let s := √(w ^ 2 + δ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (regRadicand_pos hd w)
  have hsq : s ^ 2 = w ^ 2 + δ ^ 2 := Real.sq_sqrt (regRadicand_pos hd w).le
  have hsδ : δ ≤ s := by
    change δ ≤ √(w ^ 2 + δ ^ 2)
    simpa only [Real.sqrt_sq hd.le] using Real.sqrt_le_sqrt (show δ ^ 2 ≤ w ^ 2 + δ ^ 2 by nlinarith [sq_nonneg w])
  have hwr : lam * w ^ 2 ≤ w * r := by
    by_cases hw : 0 ≤ w
    · rw [ite_eq_left hw, abs_of_nonneg hw] at hr
      nlinarith only [mul_le_mul_of_nonneg_left hr hw]
    · have h := le_of_not_ge hw
      rw [ite_eq_right hw, abs_of_nonpos h] at hr
      nlinarith only [mul_le_mul_of_nonneg_left hr (neg_nonneg.mpr h)]
  have hlo : s - δ ≤ w ^ 2 / s := by
    apply (le_div_iff₀ hs).mpr
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hsδ hd.le]
  have hhi : w ^ 2 / s ≤ s := (div_le_iff₀ hs).mpr (by nlinarith only [hsq, sq_nonneg δ])
  unfold regAbs regSign
  change lam * (s - δ) - (w / s) * r ≤ _
  have hmul := div_le_div_of_nonneg_right hwr hs.le
  by_cases h : 0 ≤ lam
  · rw [max_eq_left (neg_nonpos.mpr h), zero_mul]
    nlinarith only [hmul, mul_le_mul_of_nonneg_left hlo h,
      show (lam * w ^ 2) / s = lam * (w ^ 2 / s) by ring,
      show (w * r) / s = (w / s) * r by ring]
  · rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]
    nlinarith only [hmul, mul_le_mul_of_nonpos_left hhi (le_of_not_ge h),
      show (lam * w ^ 2) / s = lam * (w ^ 2 / s) by ring,
      show (w * r) / s = (w / s) * r by ring]

/-- The signed difference of the reaction follows the same lower secant bound
on either side of zero. -/
private theorem signed_secant {c : ℝ → ℝ} {u v lam : ℝ}
    (h : ∀ p q : ℝ, q ≤ p → lam * (p - q) ≤ c p - c q) :
    lam * |u - v| ≤ if 0 ≤ u - v then c u - c v else -(c u - c v) := by
  by_cases hh : v ≤ u
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hh), ite_eq_left (sub_nonneg.mpr hh)] using h u v hh
  · rw [ite_eq_right (by linarith : ¬ 0 ≤ u - v), abs_of_nonpos (by linarith : u - v ≤ 0)]
    linarith only [h v u (le_of_not_ge hh)]

private theorem weighted_flux_l1 {D : Domain1D} {t₀ t₁ ε lam : ℝ} {L : ℝ≥0}
    {p : ℝ → ℝ} {w wt wx Q R : ℝ → ℝ → ℝ} (hε : 0 < ε) (hp : ContinuousOn p D.closed)
    (hp0 : ∀ x ∈ D.closed, 0 ≤ p x)
    (hw : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (D.closed ×ˢ Icc t₀ t₁))
    (hwt : ContinuousOn (fun z : ℝ × ℝ => wt z.1 z.2) (D.closed ×ˢ Icc t₀ t₁))
    (hwx : ContinuousOn (fun z : ℝ × ℝ => wx z.1 z.2) (D.closed ×ˢ Icc t₀ t₁))
    (hQ : ContinuousOn (fun z : ℝ × ℝ => Q z.1 z.2) (D.closed ×ˢ Icc t₀ t₁))
    (hR : ContinuousOn (fun z : ℝ × ℝ => R z.1 z.2) (D.closed ×ˢ Icc t₀ t₁))
    (htd : ∀ x ∈ D.interior, ∀ t ∈ Ioo t₀ t₁, HasDerivAt (w x) (wt x t) t)
    (hxd : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior, HasDerivAt (fun y => w y t) (wx x t) x)
    (hdiv : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior,
      HasDerivAt (fun y => p y * (ε * wx y t - Q y t)) (p x * (wt x t + R x t)) x)
    (hb : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ ({D.a, D.b} : Set ℝ), w x t = 0 ∨ p x * (ε * wx x t - Q x t) = 0)
    (hflux : ∀ x ∈ D.closed, ∀ t ∈ Icc t₀ t₁, |Q x t| ≤ (L : ℝ) * |w x t|)
    (hsec : ∀ x ∈ D.closed, ∀ t ∈ Icc t₀ t₁, lam * |w x t| ≤ if 0 ≤ w x t then R x t else -R x t) :
    ∀ t ∈ Icc t₀ t₁, (∫ x in D.a..D.b, p x * |w x t|) ≤
      Real.exp (-lam * (t - t₀)) * ∫ x in D.a..D.b, p x * |w x t₀| := by
  intro t ht
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  let S := D.closed ×ˢ Icc t₀ t₁
  have hp' : ContinuousOn (fun z : ℝ × ℝ => p z.1) S := hp.comp continuous_fst.continuousOn fun _ hz => hz.1
  let E := fun δ s => ∫ x in D.a..D.b, p x * regAbs δ (w x s)
  let H := fun δ s => Real.exp (lam * (s - t₀)) * E δ s
  let err := fun δ x s => Real.exp (lam * (s - t₀)) *
    (p x * ((L : ℝ) * (|w x s| * regCurvature δ (w x s)) * |wx x s|) +
      p x * (max 0 (-lam) * δ))
  have eh (δ : ℝ) : ContinuousOn (fun z : ℝ × ℝ => p z.1 * regAbs δ (w z.1 z.2)) S := by
    unfold regAbs
    exact hp'.mul (((hw.pow 2).add continuousOn_const).sqrt.sub continuousOn_const)
  have ec (δ : ℝ) (hd : 0 < δ) : ContinuousOn (fun z : ℝ × ℝ => err δ z.1 z.2) S := by
    have hc : ContinuousOn (fun z : ℝ × ℝ => regCurvature δ (w z.1 z.2)) S := by
      unfold regCurvature
      exact continuousOn_const.div (((hw.pow 2).add continuousOn_const).sqrt.pow 3)
        (fun z _ => pow_ne_zero _ (Real.sqrt_pos.mpr (regRadicand_pos hd (w z.1 z.2))).ne')
    have he : Continuous (fun z : ℝ × ℝ => Real.exp (lam * (z.2 - t₀))) := by fun_prop
    exact he.continuousOn.mul ((hp'.mul ((continuousOn_const.mul (hw.abs.mul hc)).mul hwx.abs)).add
      (hp'.mul continuousOn_const))
  have hdH (δ : ℝ) (hd : 0 < δ) {s : ℝ} (hs : s ∈ Ioo t₀ t₁) :
      ∃ v, HasDerivAt (H δ) v s ∧ v ≤ ∫ x in D.a..D.b, err δ x s := by
    let Z := fun x => regSign δ (w x s)
    let Z' := fun x => regCurvature δ (w x s) * wx x s
    let J := fun x => p x * (ε * wx x s - Q x s)
    let J' := fun x => p x * (wt x s + R x s)
    have hm : s ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hs
    have hsg : Continuous (regSign δ) := by
      unfold regSign
      exact continuous_id.div ((continuous_id.pow 2 |>.add continuous_const).sqrt)
        (fun x => (Real.sqrt_pos.mpr (regRadicand_pos hd x)).ne')
    have hcg : Continuous (regCurvature δ) := by
      unfold regCurvature
      exact continuous_const.div ((continuous_id.pow 2 |>.add continuous_const).sqrt.pow 3)
        (fun x => pow_ne_zero _ (Real.sqrt_pos.mpr (regRadicand_pos hd x)).ne')
    have hJ : ContinuousOn (fun z : ℝ × ℝ => p z.1 * (ε * wx z.1 z.2 - Q z.1 z.2)) S :=
      hp'.mul ((continuousOn_const.mul hwx).sub hQ)
    have hJ' : ContinuousOn (fun z : ℝ × ℝ => p z.1 * (wt z.1 z.2 + R z.1 z.2)) S := hp'.mul (hwt.add hR)
    have hZ : ContinuousOn (fun z : ℝ × ℝ => regSign δ (w z.1 z.2)) S := hsg.comp_continuousOn hw
    have hZ' : ContinuousOn (fun z : ℝ × ℝ => regCurvature δ (w z.1 z.2) * wx z.1 z.2) S :=
      (hcg.comp_continuousOn hw).mul hwx
    have hb' (x : ℝ) (hx : x ∈ ({D.a, D.b} : Set ℝ)) : Z x * J x = 0 := by
      rcases hb s hs x hx with hh | hh
      · simp [Z, hh, regSign]
      · exact mul_eq_zero_of_right _ hh
    have hZJ (x : ℝ) (hx : x ∈ D.interior) : HasDerivAt (fun y => Z y * J y) (Z' x * J x + Z x * J' x) x := by
      have hh := (regSign_first hd (w x s)).comp x (hxd s hs x hx)
      have hz : HasDerivAt Z (Z' x) x := hh
      exact hz.fun_mul (hdiv s hs x hx)
    have hiprod : IntervalIntegrable (fun x => Z' x * J x + Z x * J' x) volume D.a D.b := by
      apply slice_integrable (D := D) (f := fun x t =>
        (regCurvature δ (w x t) * wx x t) * (p x * (ε * wx x t - Q x t)) +
          regSign δ (w x t) * (p x * (wt x t + R x t))) _ hm
      exact (hZ'.mul hJ).add (hZ.mul hJ')
    have hprod : (∫ x in D.a..D.b, Z' x * J x + Z x * J' x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D.hab.le
        ((hZ.mul hJ).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hm⟩))
        hZJ hiprod]
      change Z D.b * J D.b - Z D.a * J D.a = 0
      rw [hb' D.b (by simp), hb' D.a (by simp), sub_self]
    let F := fun x => p x * (regSign δ (w x s) * wt x s)
    have hdE : HasDerivAt (E δ) (∫ x in D.a..D.b, F x) s :=
      slice_integral_derivative (eh δ) (hp'.mul (hZ.mul hwt))
        (fun x hx t ht => ((regAbs_first hd _).comp t (htd x hx t ht)).const_mul _) hs
    let e := Real.exp (lam * (s - t₀))
    have hde : HasDerivAt (fun r => Real.exp (lam * (r - t₀))) (lam * e) s := by
      simpa [e, mul_comm] using (((hasDerivAt_id s).sub_const t₀).const_mul lam).exp
    refine ⟨lam * e * E δ s + e * (∫ x in D.a..D.b, F x), hde.mul hdE, ?_⟩
    let K := fun x => e * (lam * (p x * regAbs δ (w x s)) + F x - (Z' x * J x + Z x * J' x))
    have hi₀ : IntervalIntegrable (fun x => lam * (p x * regAbs δ (w x s))) volume D.a D.b :=
      (slice_integrable (D := D) (f := fun x t => p x * regAbs δ (w x t)) (eh δ) hm).const_mul lam
    have hi₁ : IntervalIntegrable F volume D.a D.b := by
      exact slice_integrable (D := D) (f := fun x t => p x * (regSign δ (w x t) * wt x t))
        (hp'.mul (hZ.mul hwt)) hm
    have hiK : IntervalIntegrable K volume D.a D.b := ((hi₀.add hi₁).sub hiprod).const_mul e
    have heq : (∫ x in D.a..D.b, K x) = lam * e * E δ s + e * (∫ x in D.a..D.b, F x) := by
      dsimp only [K]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi₀.add hi₁) hiprod, hprod,
        sub_zero, intervalIntegral.integral_add hi₀ hi₁, intervalIntegral.integral_const_mul]
      unfold E
      ring
    rw [← heq]
    apply intervalIntegral.integral_mono_on D.hab.le hiK (slice_integrable (ec δ hd) hm)
    intro x hx
    have hpx := hp0 x hx
    have hdiff : 0 ≤ p x * ε * (wx x s) ^ 2 * regCurvature δ (w x s) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg hpx hε.le) (sq_nonneg _)) (regCurvature_nonneg ..)
    have htr := mul_le_mul_of_nonneg_left (regSign_reaction hd (hsec x hx s hm)) hpx
    have hq : Q x s * wx x s ≤ (L : ℝ) * |w x s| * |wx x s| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hflux x hx s hm) (abs_nonneg _))
    have hf' := mul_le_mul_of_nonneg_left hq (mul_nonneg hpx (regCurvature_nonneg δ (w x s)))
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    dsimp only [K, err, F, J, J', Z, Z']
    nlinarith only [hdiff, htr, hf']
  have hδ (δ : ℝ) (hd : 0 < δ) : H δ t ≤ H δ t₀ + ∫ s in t₀..t, ∫ x in D.a..D.b, err δ x s := by
    let I := fun s => ∫ x in D.a..D.b, err δ x s
    have hI : ContinuousOn I (Icc t₀ t₁) := slice_integral_continuous (ec δ hd)
    have hInt : IntervalIntegrable I volume t₀ t := (hI.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    let Z := fun s => H δ s - ∫ r in t₀..s, I r
    have hZ : ContinuousOn Z (Icc t₀ t) := by
      have hHH : ContinuousOn (H δ) (Icc t₀ t₁) :=
        (show Continuous (fun s => Real.exp (lam * (s - t₀))) by fun_prop).continuousOn.mul
          (slice_integral_continuous (eh δ))
      have hZc := intervalIntegral.continuousOn_primitive_interval'
        hInt (show t₀ ∈ uIcc t₀ t by rw [uIcc_of_le ht.1]; exact ⟨le_rfl, ht.1⟩)
      exact (hHH.mono (Icc_subset_Icc le_rfl ht.2)).sub (by simpa only [uIcc_of_le ht.1] using hZc)
    have hder (s : ℝ) (hs : s ∈ Ioo t₀ t) : ∃ v, HasDerivAt Z v s ∧ v ≤ 0 := by
      obtain ⟨z, hz, hl⟩ := hdH δ hd ⟨hs.1, hs.2.trans_le ht.2⟩
      have hIc : ContinuousAt I s := (hI s ⟨hs.1.le, hs.2.le.trans ht.2⟩).continuousAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      have hIab : IntervalIntegrable I volume t₀ s := hInt.mono_set (by
        rw [uIcc_of_le hs.1.le, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl hs.2.le)
      have hmI := (hI.mono (Ioo_subset_Icc_self : Ioo t₀ t₁ ⊆ Icc t₀ t₁)).stronglyMeasurableAtFilter (μ := volume)
        isOpen_Ioo s (show s ∈ Ioo t₀ t₁ from ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hp := intervalIntegral.integral_hasDerivAt_right hIab hmI hIc
      exact ⟨_, hz.sub hp, sub_nonpos.mpr hl⟩
    have hm := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hZ
      (fun s hs => by rw [interior_Icc] at hs; obtain ⟨_, hz, _⟩ := hder s hs; exact hz.differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; obtain ⟨_, hz, hl⟩ := hder s hs; rwa [hz.deriv])
    have hh := hm ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simpa [Z, sub_le_iff_le_add, I] using hh
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc 0 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hd hd'
    exact ⟨hd, hd'.le⟩
  let μ := volume.restrict (Ioc D.a D.b)
  have hx : ∀ᵐ x ∂μ, x ∈ D.closed := (ae_restrict_mem measurableSet_Ioc).mono Ioc_subset_Icc_self
  have hlimE (s : ℝ) (hs : s ∈ Icc t₀ t₁) :
      Tendsto (fun δ => H δ s) (𝓝[>] 0) (𝓝 (Real.exp (lam * (s - t₀)) * ∫ x in D.a..D.b, p x * |w x s|)) := by
    simp only [H, E, intervalIntegral.integral_of_le D.hab.le]
    apply Tendsto.const_mul
    exact tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := fun δ x => p x * regAbs δ (w x s))
      (fun x => p x * |w x s|) (Eventually.of_forall fun δ =>
        (slice_integrable (D := D) (f := fun x t => p x * regAbs δ (w x t)) (eh δ) hs).1.aestronglyMeasurable)
      (hpos.mono fun δ hd => hx.mono fun x hxc => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp0 x hxc) (regAbs_comparison hd.1 _).1)]
        exact mul_le_mul_of_nonneg_left (regAbs_comparison hd.1 _).2.1 (hp0 x hxc))
      (slice_integrable (D := D) (f := fun x s => p x * |w x s|) (hp'.mul hw.abs) hs).1
      (Eventually.of_forall fun x => (regAbs_props (w x s)).2.2.const_mul (p x))
  let dom := fun x s => Real.exp (lam * (s - t₀)) * (p x * ((L : ℝ) * (1 / 2) * |wx x s|) + p x * max 0 (-lam))
  have hcDom : ContinuousOn (fun z : ℝ × ℝ => dom z.1 z.2) S := by
    have he : Continuous (fun z : ℝ × ℝ => Real.exp (lam * (z.2 - t₀))) := by fun_prop
    exact he.continuousOn.mul ((hp'.mul (continuousOn_const.mul hwx.abs)).add (hp'.mul continuousOn_const))
  have hdom (δ x s : ℝ) (hd : δ ∈ Ioc 0 1) (hx : x ∈ D.closed) :
      0 ≤ err δ x s ∧ err δ x s ≤ dom x s := by
    have hp := hp0 x hx
    have hr := regCurvature_nonneg δ (w x s)
    have h₁ := abs_mul_regCurvature_le hd.1 (w x s)
    exact ⟨mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_nonneg hp (mul_nonneg (mul_nonneg L.coe_nonneg (mul_nonneg (abs_nonneg _) hr)) (abs_nonneg _)))
      (mul_nonneg hp (mul_nonneg (le_max_left ..) hd.1.le))),
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ L.coe_nonneg)
          (abs_nonneg _)) hp)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (le_max_left ..) hd.2) hp)) (Real.exp_pos _).le⟩
  have hlimI (s : ℝ) (hs : s ∈ Icc t₀ t₁) :
      Tendsto (fun δ => ∫ x in D.a..D.b, err δ x s) (𝓝[>] 0) (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le D.hab.le]
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := fun δ x => err δ x s)
      (f := fun _ => (0 : ℝ)) (fun x => dom x s)
      (hpos.mono fun δ hd => (slice_integrable (ec δ hd.1) hs).1.aestronglyMeasurable)
      (hpos.mono fun δ hd => hx.mono fun x hxc => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hdom δ x s hd hxc).1]; exact (hdom δ x s hd hxc).2)
      (slice_integrable hcDom hs).1 (Eventually.of_forall fun x => by
        have hr := (regAbs_props (w x s)).2.1
        have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have hh := (((hr.const_mul (L : ℝ)).mul_const |wx x s|).const_mul (p x)).add
          ((hd.const_mul (max 0 (-lam))).const_mul (p x))
        simpa [err] using hh.const_mul (Real.exp (lam * (s - t₀))))
    simpa only [integral_zero] using hh
  let ν := volume.restrict (Ioc t₀ t)
  have hs : ∀ᵐ s ∂ν, s ∈ Icc t₀ t₁ := (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
    ⟨hs.1.le, hs.2.trans ht.2⟩
  have hlim : Tendsto (fun δ => ∫ s in t₀..t, ∫ x in D.a..D.b, err δ x s) (𝓝[>] 0) (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    have hi : IntervalIntegrable (fun s => ∫ x in D.a..D.b, dom x s) volume t₀ t :=
      ((slice_integral_continuous hcDom).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hi' (δ : ℝ) (hd : 0 < δ) : IntervalIntegrable (fun s => ∫ x in D.a..D.b, err δ x s) volume t₀ t :=
      ((slice_integral_continuous (ec δ hd)).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := ν)
      (F := fun δ s => ∫ x in D.a..D.b, err δ x s) (f := fun _ => (0 : ℝ))
      (fun s => ∫ x in D.a..D.b, dom x s) (hpos.mono fun δ hd => (hi' δ hd.1).1.aestronglyMeasurable)
      (hpos.mono fun δ hd => hs.mono fun s hsc => by
        rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg D.hab.le
          (fun x hx => (hdom δ x s hd hx).1))]
        exact intervalIntegral.integral_mono_on D.hab.le (slice_integrable (ec δ hd.1) hsc)
          (slice_integrable hcDom hsc) (fun x hx => (hdom δ x s hd hx).2)) hi.1
      (hs.mono fun s hs' => hlimI s hs')
    simpa only [integral_zero] using hh
  have h := le_of_tendsto_of_tendsto (hlimE t ht) ((hlimE t₀ ht₀).add hlim)
    (hpos.mono fun δ hd => hδ δ hd.1)
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, add_zero] at h
  rw [neg_mul, Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr h

/-- Classical regularity of a difference on the closed parabolic cylinder.
Only interior first derivatives are required. -/
structure ClassicalDifferenceJet (D : Domain1D) (t₀ t₁ : ℝ) (w wt wx : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (D.closed ×ˢ Icc t₀ t₁)
  continuous_dt : ContinuousOn (fun z : ℝ × ℝ => wt z.1 z.2) (D.closed ×ˢ Icc t₀ t₁)
  continuous_dx : ContinuousOn (fun z : ℝ × ℝ => wx z.1 z.2) (D.closed ×ˢ Icc t₀ t₁)
  dt : ∀ x ∈ D.interior, ∀ t ∈ Ioo t₀ t₁, HasDerivAt (w x) (wt x t) t
  dx : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior, HasDerivAt (fun y => w y t) (wx x t) x

private theorem weighted_pair_flux {D : Domain1D} {t₀ t₁ ε lam : ℝ} {L : ℝ≥0}
    {p : ℝ → ℝ} {u v wt wx : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hp : ContinuousOn p D.closed) (hp0 : ∀ x ∈ D.closed, 0 ≤ p x)
    (hF : LipschitzWith L F)
    (U : ClassicalDifferenceJet D t₀ t₁ (fun x t => u x t - v x t) wt wx)
    (hconv : ContinuousOn (fun z : ℝ × ℝ => F (u z.1 z.2) - F (v z.1 z.2)) (D.closed ×ˢ Icc t₀ t₁))
    (hr : ContinuousOn (fun z : ℝ × ℝ => c z.1 z.2 (u z.1 z.2) - c z.1 z.2 (v z.1 z.2))
      (D.closed ×ˢ Icc t₀ t₁))
    (hsec : ∀ x ∈ D.closed, ∀ t ∈ Icc t₀ t₁, ∀ y z : ℝ, z ≤ y → lam * (y - z) ≤ c x t y - c x t z)
    (hP : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior,
      HasDerivAt (fun y => p y * (ε * wx y t - (F (u y t) - F (v y t))))
        (p x * (wt x t + (c x t (u x t) - c x t (v x t)))) x)
    (hb : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ ({D.a, D.b} : Set ℝ),
      u x t = v x t ∨ p x * (ε * wx x t - (F (u x t) - F (v x t))) = 0) :
    ∀ t ∈ Icc t₀ t₁, (∫ x in D.a..D.b, p x * |u x t - v x t|) ≤
      Real.exp (-lam * (t - t₀)) * ∫ x in D.a..D.b, p x * |u x t₀ - v x t₀| :=
  weighted_flux_l1 hε hp hp0 U.continuous U.continuous_dt U.continuous_dx hconv hr U.dt U.dx hP
    (fun t ht x hx => (hb t ht x hx).imp sub_eq_zero.mpr id)
    (fun x _ t _ => by simpa only [Real.dist_eq] using hF.dist_le_mul (u x t) (v x t))
    (fun x hx t ht => signed_secant (hsec x hx t ht))

/-- The conservative PDE is written after subtracting the two classical equations:
`(ε (u-v)ₓ - (F(u)-F(v)))ₓ = (u-v)ₜ + c(u)-c(v)`. Each endpoint can use
zero value difference or zero total flux difference. The bound is independent of `ε`. -/
theorem parabolic_1d_nonlinear_flux_l1_contraction {D : Domain1D} {t₀ t₁ ε lam : ℝ} {L : ℝ≥0}
    {u v wt wx : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hF : LipschitzWith L F)
    (U : ClassicalDifferenceJet D t₀ t₁ (fun x t => u x t - v x t) wt wx)
    (hconv : ContinuousOn (fun z : ℝ × ℝ => F (u z.1 z.2) - F (v z.1 z.2)) (D.closed ×ˢ Icc t₀ t₁))
    (hr : ContinuousOn (fun z : ℝ × ℝ => c z.1 z.2 (u z.1 z.2) - c z.1 z.2 (v z.1 z.2)) (D.closed ×ˢ Icc t₀ t₁))
    (hsec : ∀ x ∈ D.closed, ∀ t ∈ Icc t₀ t₁, ∀ y z : ℝ, z ≤ y → lam * (y - z) ≤ c x t y - c x t z)
    (hP : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior,
      HasDerivAt (fun y => ε * wx y t - (F (u y t) - F (v y t)))
        (wt x t + (c x t (u x t) - c x t (v x t))) x)
    (hb : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ ({D.a, D.b} : Set ℝ),
      u x t = v x t ∨ ε * wx x t - (F (u x t) - F (v x t)) = 0) :
    ∀ t ∈ Icc t₀ t₁, (∫ x in D.a..D.b, |u x t - v x t|) ≤
      Real.exp (-lam * (t - t₀)) * ∫ x in D.a..D.b, |u x t₀ - v x t₀| := by
  simpa only [one_mul] using weighted_pair_flux (p := fun _ => 1) hε continuousOn_const
    (fun _ _ => zero_le_one) hF U hconv hr hsec (by simpa only [one_mul] using hP)
    (by simpa only [one_mul] using hb)

/-- The radial conservative equation carries its polar Jacobian `r`; no inverse
power of `ε` or geometric power of the radius enters the contraction factor. -/
theorem annulus_radial_flux_l1_contraction {A : Annulus2D} {t₀ t₁ ε lam : ℝ} {L : ℝ≥0}
    {u v wt wx : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hF : LipschitzWith L F)
    (U : ClassicalDifferenceJet A.domR t₀ t₁ (fun r t => u r t - v r t) wt wx)
    (hconv : ContinuousOn (fun z : ℝ × ℝ => F (u z.1 z.2) - F (v z.1 z.2)) (A.domR.closed ×ˢ Icc t₀ t₁))
    (hr : ContinuousOn (fun z : ℝ × ℝ => c z.1 z.2 (u z.1 z.2) - c z.1 z.2 (v z.1 z.2)) (A.domR.closed ×ˢ Icc t₀ t₁))
    (hsec : ∀ x ∈ A.domR.closed, ∀ t ∈ Icc t₀ t₁, ∀ y z : ℝ, z ≤ y → lam * (y - z) ≤ c x t y - c x t z)
    (hP : ∀ t ∈ Ioo t₀ t₁, ∀ r ∈ A.domR.interior,
      HasDerivAt (fun y => y * (ε * wx y t - (F (u y t) - F (v y t))))
        (r * (wt r t + (c r t (u r t) - c r t (v r t)))) r)
    (hb : ∀ t ∈ Ioo t₀ t₁, ∀ r ∈ ({A.r1, A.r2} : Set ℝ),
      u r t = v r t ∨ r * (ε * wx r t - (F (u r t) - F (v r t))) = 0) :
    ∀ t ∈ Icc t₀ t₁, (∫ r in A.r1..A.r2, |u r t - v r t| * r) ≤
      Real.exp (-lam * (t - t₀)) * ∫ r in A.r1..A.r2, |u r t₀ - v r t₀| * r := by
  have h := weighted_pair_flux (p := id) hε continuousOn_id (fun _ h => A.hr1.le.trans h.1)
    hF U hconv hr hsec hP hb
  simpa only [Annulus2D.domR, id_eq, mul_comm] using h

/-- The autonomous Dirichlet equation `uₜ = εuₓₓ - q*u + f(x,u)` used by both branches. -/
def zeroDirichletSpectralProblem (D : Domain1D) (ε : ℝ) (hε : 0 < ε) (q : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) : Parabolic1DProblem where
  dom := D
  timeMode := .stationary
  eps := ε
  heps := hε
  nu := ε
  hnu := hε
  drift := 0
  reaction := fun x _ z => q x * z - f x z
  source := 0
  bcLeft := .dirichlet 0
  bcRight := .dirichlet 0

/-- The variational lower bound supplied by a principal Dirichlet eigenvalue, in
quadratic-form units. The energy proof only needs the lower bound. -/
def DirichletRayleighLowerBound (D : Domain1D) (ε : ℝ) (q : ℝ → ℝ) (μ : ℝ) : Prop :=
  ∀ (v vx : ℝ → ℝ), ContinuousOn v D.closed → ContinuousOn vx D.closed →
    (∀ x ∈ D.interior, HasDerivAt v (vx x) x) → v D.a = 0 → v D.b = 0 →
    μ * (∫ x in D.a..D.b, v x ^ 2) ≤ ∫ x in D.a..D.b, ε * vx x ^ 2 + q x * v x ^ 2

/-- Window estimate for the squared L² norm. -/
def ZeroL2WindowDecay (D : Domain1D) (t₀ t₁ : ℝ) (u : ℝ → ℝ → ℝ) (C rate : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ t₁, (∫ x in D.a..D.b, u x t ^ 2) ≤
    C * Real.exp (-rate * (t - t₀)) * ∫ x in D.a..D.b, u x t₀ ^ 2

private theorem decay_of_differential_inequality {t₀ t₁ k : ℝ} {E : ℝ → ℝ}
    (hc : ContinuousOn E (Icc t₀ t₁))
    (hd : ∀ t ∈ Ioo t₀ t₁, ∃ d, HasDerivAt E d t ∧ d ≤ -k * E t) :
    ∀ t ∈ Icc t₀ t₁, E t ≤ Real.exp (-k * (t - t₀)) * E t₀ := by
  let H := fun t => Real.exp (k * (t - t₀)) * E t
  have hH : ContinuousOn H (Icc t₀ t₁) :=
    (show Continuous (fun t => Real.exp (k * (t - t₀))) by fun_prop).continuousOn.mul hc
  have hdH (s : ℝ) (hs : s ∈ Ioo t₀ t₁) : ∃ d, HasDerivAt H d s ∧ d ≤ 0 := by
    obtain ⟨d, h, hle⟩ := hd s hs
    have he : HasDerivAt (fun t => Real.exp (k * (t - t₀))) (k * Real.exp (k * (s - t₀))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const t₀).const_mul k).exp
    refine ⟨_, he.fun_mul h, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (k * (s - t₀))).le]
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hH
    (fun s hs => by rw [interior_Icc] at hs; obtain ⟨_, hd, _⟩ := hdH s hs; exact hd.differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [interior_Icc] at hs; obtain ⟨_, hd, hl⟩ := hdH s hs; rwa [hd.deriv])
  intro t ht
  have hb : Real.exp (k * (t - t₀)) * E t ≤ E t₀ := by
    simpa [H] using hm ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [neg_mul, Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr hb

/-- Global in the initial amplitude: no smallness or positivity assumption on `u`.
The dissipation margin is `γ`; a positive spectral lower bound is not alone enough. -/
theorem dirichlet_zero_l2_decay {D : Domain1D} {ε μ γ t₀ t₁ : ℝ}
    {q : ℝ → ℝ} {f u wt wx : ℝ → ℝ → ℝ}
    (Q : DirichletRayleighLowerBound D ε q μ)
    (U : ClassicalDifferenceJet D t₀ t₁ u wt wx)
    (hg : ContinuousOn (fun p : ℝ × ℝ => q p.1 * u p.1 p.2 - f p.1 (u p.1 p.2))
      (D.closed ×ˢ Icc t₀ t₁))
    (hP : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior, HasDerivAt (fun y => ε * wx y t)
      (wt x t + (q x * u x t - f x (u x t))) x)
    (hb : ∀ t ∈ Ioo t₀ t₁, u D.a t = 0 ∧ u D.b t = 0)
    (hq : ContinuousOn q D.closed)
    (hdamp : ∀ x ∈ D.closed, ∀ z, z * f x z ≤ (μ - γ) * z ^ 2) :
    ZeroL2WindowDecay D t₀ t₁ u 1 (2 * γ) := by
  let E := fun t => ∫ x in D.a..D.b, u x t ^ 2
  have hE : ContinuousOn E (Icc t₀ t₁) := slice_integral_continuous (U.continuous.pow 2)
  have hDer (t : ℝ) (ht : t ∈ Ioo t₀ t₁) : ∃ d, HasDerivAt E d t ∧ d ≤ -(2 * γ) * E t := by
    have hm := Ioo_subset_Icc_self ht
    have hwt : ContinuousOn (fun p : ℝ × ℝ => 2 * u p.1 p.2 * wt p.1 p.2)
        (D.closed ×ˢ Icc t₀ t₁) := (continuousOn_const.mul U.continuous).mul U.continuous_dt
    have hd := slice_integral_derivative (D := D) (f := fun x s => u x s ^ 2)
      (ft := fun x s => 2 * u x s * wt x s) (U.continuous.pow 2) hwt
      (fun x hx s hs => by simpa using (U.dt x hx s hs).fun_pow 2) ht
    refine ⟨_, hd, ?_⟩
    have hc₁ : ContinuousOn (fun x => u x t) D.closed := U.continuous.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hm⟩)
    have hc₂ : ContinuousOn (fun x => wx x t) D.closed := U.continuous_dx.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hm⟩)
    have hRay := Q _ _ hc₁ hc₂ (U.dx t ht) (hb t ht).1 (hb t ht).2
    let B := fun x => wx x t * (ε * wx x t) + u x t * (wt x t + (q x * u x t - f x (u x t)))
    have hc₃ : ContinuousOn (fun x => wt x t + (q x * u x t - f x (u x t))) D.closed :=
      (U.continuous_dt.add hg).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hm⟩)
    have hiB : IntervalIntegrable B volume D.a D.b :=
      ((hc₂.mul (continuousOn_const.mul hc₂)).add (hc₁.mul hc₃)).intervalIntegrable_of_Icc D.hab.le
    have hB : (∫ x in D.a..D.b, B x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => u x t * (ε * wx x t)) D.hab.le
        (hc₁.mul (continuousOn_const.mul hc₂)) (fun x hx => (U.dx t ht x hx).fun_mul (hP t ht x hx)) hiB,
        (hb t ht).1, (hb t ht).2, zero_mul, zero_mul, sub_self]
    let A := fun x => ε * wx x t ^ 2 + q x * u x t ^ 2
    have hiA : IntervalIntegrable A volume D.a D.b :=
      ((continuousOn_const.mul (hc₂.pow 2)).add (hq.mul (hc₁.pow 2))).intervalIntegrable_of_Icc D.hab.le
    have hiE : IntervalIntegrable (fun x => u x t ^ 2) volume D.a D.b := (hc₁.pow 2).intervalIntegrable_of_Icc D.hab.le
    have hiF := slice_integrable (D := D) (f := fun x s => 2 * u x s * wt x s) hwt hm
    have hh := intervalIntegral.integral_mono_on D.hab.le (hiF.add (hiA.const_mul 2))
      ((hiE.const_mul (2 * (μ - γ))).add (hiB.const_mul 2)) (fun x hx => by
        change 2 * u x t * wt x t + 2 * A x ≤ 2 * (μ - γ) * u x t ^ 2 + 2 * B x
        dsimp only [A, B]
        nlinarith only [hdamp x hx (u x t)])
    rw [intervalIntegral.integral_add hiF (hiA.const_mul 2),
      intervalIntegral.integral_add (hiE.const_mul (2 * (μ - γ))) (hiB.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hB, mul_zero, add_zero] at hh
    change _ ≤ -(2 * γ) * E t
    dsimp only [E]
    linarith only [hh, hRay]
  simpa only [ZeroL2WindowDecay, E, one_mul] using decay_of_differential_inequality hE hDer

/-- One autonomous Dirichlet equation with a shared zero equilibrium. The escape branch
needs a positive mode and a solution on the escape window; it does not assert
nonlinear well-posedness. The stability branch uses `μ` as a Dirichlet Rayleigh lower bound
and needs the net nonlinear dissipation margin `γ > 0` to supply a fixed-ε certificate
for every classical window. This does not classify the critical zero-spectrum case. -/
theorem zero_solution_principal_eigenvalue_dichotomy (D : Domain1D) {ε : ℝ} (hε : 0 < ε)
    (q : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (μ : ℝ) (hf0 : ∀ x ∈ D.interior, f x 0 = 0) :
    let P := zeroDirichletSpectralProblem D ε hε q f
    (∀ x ∈ D.interior, ∀ t : ℝ, P.stdResidual x t 0 0 0 0 = 0) ∧
    (∀ {ψ : ℝ → ℝ} (M : NegativeEigenmode1D P 0 ψ μ), M.q = q →
      ∀ {σ d η Ω γ : ℝ}, 0 < σ → 0 < d → d < η → Ω < -μ - σ →
      (∀ x ∈ D.interior, ∀ a ∈ Icc d η, |f x (a * ψ x)| ≤ Ω * a * ψ x) →
      ∀ {u : ℝ → ℝ → ℝ} (U : WeakParabolicWindowOn D 0 (escapeTime σ η d) u),
      (∀ x ∈ D.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
        P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) →
      (∀ t ∈ Ioc 0 (escapeTime σ η d), 0 ≤ u D.a t ∧ 0 ≤ u D.b t) →
      (∀ x ∈ D.closed, d * ψ x ≤ u x 0) →
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 (escapeTime σ η d),
        let l := growingAmplitude σ d t * ψ x
        u x t < l → γ * (l - u x t) ≤ P.reaction x t l - P.reaction x t (u x t)) →
      (∀ t ∈ Icc 0 (escapeTime σ η d), ∀ x ∈ D.closed, growingAmplitude σ d t * ψ x ≤ u x t) ∧
      η ≤ u M.peak (escapeTime σ η d) ∧ μ < 0) ∧
    (DirichletRayleighLowerBound D ε q μ → ContinuousOn q D.closed →
      ∀ {γ : ℝ}, 0 < γ → (∀ x ∈ D.closed, ∀ z, z * f x z ≤ (μ - γ) * z ^ 2) →
      ∀ {t₀ t₁ : ℝ} {u wt wx : ℝ → ℝ → ℝ}, ClassicalDifferenceJet D t₀ t₁ u wt wx →
      ContinuousOn (fun p : ℝ × ℝ => q p.1 * u p.1 p.2 - f p.1 (u p.1 p.2)) (D.closed ×ˢ Icc t₀ t₁) →
      (∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior, HasDerivAt (fun y => ε * wx y t)
        (wt x t + (q x * u x t - f x (u x t))) x) →
      (∀ t ∈ Ioo t₀ t₁, u D.a t = 0 ∧ u D.b t = 0) →
      ZeroL2WindowDecay D t₀ t₁ u 1 (2 * γ) ∧
      Nonempty (FixedEpsExpStable .continuous ε (ZeroL2WindowDecay D t₀ t₁ u))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t
    simp [zeroDirichletSpectralProblem, Parabolic1DProblem.stdResidual, hf0 x hx]
  · intro ψ M hMq σ d η Ω γ hσ hd hdη hgap hN u U hu hb hi hs
    let P := zeroDirichletSpectralProblem D ε hε q f
    have hD : QuadraticBarrierDriftBound P := by
      refine ⟨0, ?_⟩
      simp [P, zeroDirichletSpectralProblem]
    have hRem (x) (hx : x ∈ D.interior) (t) (a) (ha : a ∈ Icc d η) :
        |P.reaction x t ((0 : ℝ → ℝ) x) - P.reaction x t ((0 : ℝ → ℝ) x + a * ψ x) + M.q x * (a * ψ x)| ≤ Ω * a * ψ x := by
      have he : P.reaction x t ((0 : ℝ → ℝ) x) - P.reaction x t ((0 : ℝ → ℝ) x + a * ψ x) +
          M.q x * (a * ψ x) = f x (a * ψ x) := by
        simp [P, zeroDirichletSpectralProblem, hMq, hf0 x hx]
      rw [he]
      exact hN x hx a ha
    obtain ⟨h₁, h₂, h₃⟩ := a5_spec_1d_negative_eigenvalue_escape (γ := γ) (ω := fun _ => Ω)
      M hσ hd hdη hgap (fun _ _ => le_rfl) hRem hD U hu hb
      (by simpa only [zeroDirichletSpectralProblem, Pi.zero_apply, zero_add] using hi)
      (by simpa only [zeroDirichletSpectralProblem, Pi.zero_apply, zero_add] using hs)
    exact ⟨by simpa only [zeroDirichletSpectralProblem, Pi.zero_apply, zero_add] using h₁,
      by simpa only [Pi.zero_apply, sub_zero] using h₂, by linarith only [hσ, h₃]⟩
  · intro Q hq γ hγ hdam t₀ t₁ u wt wx U hg hP hb
    have hh := dirichlet_zero_l2_decay Q U hg hP hb hq hdam
    exact ⟨hh, ⟨⟨hε, 1, 2 * γ, zero_lt_one, show 0 < 2 * γ by positivity, hh⟩⟩⟩





end
end M6bSpecCtrl
