/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.ExistenceContract

/-!
# Infinite Cosine/Sine Series Solver on a 2π-Periodic Strip

General reusable engine for `-(ε²) Δu + c u = F(x, y)` on `[0, 1] × ℝ` (`2π`-periodic in `y`)
with Dirichlet boundary values `u(0, y) = G(y)`, `u(1, y) = H(y)`, driven by Fourier mode
source sequences `src k : ℝ → ℝ` and boundary mode sequences `l k, r k : ℝ` with summable
`T k` and `(1 + k²) B k`. Supplies `ContDiff ℝ 2` mode profiles via `screenedPoisson1D`,
termwise derivative exchange (`dx`, `dxx`, `dy`, `dy2`, `mixedDeriv`), classical `StripEllipticJet2D`,
existence (`solve`), and uniqueness (`unique`).
-/

set_option autoImplicit false

namespace M6a2D.StripSeries

open M6a2D Set Function Real Filter
open scoped Topology

noncomputable section

/-- Canonical `[0, 1] × (ℝ / 2πℤ)` periodic strip. -/
def unitStrip : Strip2D := ⟨⟨0, 1, zero_lt_one⟩, 2 * Real.pi, by positivity⟩

/-- One-dimensional Green-function mode profile for `-(ε²) w'' + (c + ε² k²) w = h`. -/
def amp (ε c : ℝ) (k : ℕ) (h : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  screenedPoisson1D unitStrip.domX (ε ^ 2) (c + ε ^ 2 * (k : ℝ) ^ 2) h a b

/-- Classical `C²` regularity, boundary values, ODE residual, and maximum bound for a single mode. -/
theorem modal {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (k : ℕ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 1)) (a b H : ℝ) (hH : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ H) :
    let μ := c + ε ^ 2 * (k : ℝ) ^ 2
    let w := amp ε c k h a b
    ContDiff ℝ 2 w ∧ w 0 = a ∧ w 1 = b ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      -(ε ^ 2) * deriv (deriv w) x + μ * w x = h x ∧
      HasDerivWithinAt w (deriv w x) (Icc 0 1) x ∧
      HasDerivWithinAt (deriv w) ((μ * w x - h x) / ε ^ 2) (Icc 0 1) x ∧
      |w x| ≤ max (max |a| |b|) (H / μ) := by
  have hn := pow_pos he 2
  have hm : 0 < c + ε ^ 2 * (k : ℝ) ^ 2 := by positivity
  exact ⟨screenedPoisson1D_contDiff unitStrip.domX hn hm hh a b,
    screenedPoisson1D_left unitStrip.domX hn hm h a b,
    screenedPoisson1D_right unitStrip.domX hn hm h a b,
    fun x hx => ⟨screenedPoisson1D_equation unitStrip.domX hn hm hh a b hx,
    ((screenedPoisson1D_within_jet unitStrip.domX hn hm hh a b).1 x hx).1,
    ((screenedPoisson1D_within_jet unitStrip.domX hn hm hh a b).1 x hx).2,
    screenedPoisson1D_abs_le unitStrip.domX hn hm hh hH hx⟩⟩

theorem dyCos (a : ℕ → ℝ) (ha : Summable a) (hk : Summable fun k => |a k * k|) (y : ℝ) :
    HasDerivAt (fun z => ∑' k : ℕ, a k * cos (k * z))
      (∑' k : ℕ, a k * (-sin (k * y) * k)) y := by
  refine hasDerivAt_tsum (g := fun k z => a k * cos (k * z))
    (g' := fun k z => a k * (-sin (k * z) * k)) (y₀ := 0) hk
    (fun k z => (((hasDerivAt_id' z).const_mul (k : ℝ)).cos.const_mul (a k)).congr_deriv (by simp))
    (fun k z => ?_) (by simpa using ha) y
  rw [Real.norm_eq_abs, mul_comm (-sin _), ← mul_assoc, abs_mul, abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem dySin (a : ℕ → ℝ) (hk : Summable fun k => |a k * k|) (y : ℝ) :
    HasDerivAt (fun z => ∑' k : ℕ, a k * sin (k * z))
      (∑' k : ℕ, a k * (cos (k * y) * k)) y := by
  refine hasDerivAt_tsum (g := fun k z => a k * sin (k * z))
    (g' := fun k z => a k * (cos (k * z) * k)) (y₀ := 0) hk
    (fun k z => (((hasDerivAt_id' z).const_mul (k : ℝ)).sin.const_mul (a k)).congr_deriv (by simp))
    (fun k z => ?_) (by simp) y
  rw [Real.norm_eq_abs, mul_comm (cos _), ← mul_assoc, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem normal (a b : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (hu : Summable u)
    (hd : ∀ k x, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt (a k) (b k x) x)
    (hb : ∀ k x, x ∈ Ioo (0 : ℝ) 1 → |b k x| ≤ u k)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : Summable fun k => a k x) :
    HasDerivAt (fun z => ∑' k, a k z) (∑' k, b k x) x :=
  hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd
    (fun k z hz => (Real.norm_eq_abs _).trans_le (hb k z hz)) hx ha hx

theorem seam (a b : ℕ → ℝ) :
    Periodic (fun y => ∑' k : ℕ, (a k * cos (k * y) + b k * sin (k * y))) (2 * π) :=
  fun y => tsum_congr fun k => by rw [mul_add, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

theorem poly (m : ℕ) : Summable fun n : ℕ => (n : ℝ) ^ m * (1 / 3 : ℝ) ^ n :=
  summable_pow_mul_geometric_of_norm_lt_one m (by norm_num)

theorem geometricRe {r : ℝ} (hr : |r| < 1) (y : ℝ) :
    HasSum (fun k : ℕ => r ^ k * cos (k * y)) ((1 - (r : ℂ) * Complex.exp (y * Complex.I))⁻¹).re := by
  have hn : ‖(r : ℂ) * Complex.exp (y * Complex.I)‖ < 1 := by
    simpa [norm_mul, Complex.norm_exp_mul_I] using hr
  convert Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hn) using 1
  funext k
  rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_mul_I,
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem dyy (a : ℕ → ℝ) (h : Summable fun k : ℕ => |a k * k * k|) (y : ℝ) :
    HasDerivAt (fun z => ∑' k : ℕ, a k * (-sin (k * z) * k))
      (∑' k : ℕ, -(k : ℝ) ^ 2 * a k * cos (k * y)) y := by
  have t := dySin (fun k => -(a k * k)) (by simpa only [neg_mul, abs_neg] using h) y
  convert t using 1
  · funext z; exact tsum_congr fun k => by ring
  · exact tsum_congr fun k => by ring

theorem mixed (a b : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (hu : Summable u)
    (hd : ∀ k x, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt (a k) (b k x) x)
    (hb : ∀ k x, x ∈ Ioo (0 : ℝ) 1 → |b k x * k| ≤ u k)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : Summable fun k => |a k x * k|)
    (hb0 : Summable fun k => b k x) (y : ℝ) :
    let m := ∑' k : ℕ, b k x * (-sin (k * y) * k)
    HasDerivAt (fun z => ∑' k : ℕ, a k z * (-sin (k * y) * k)) m x ∧
    HasDerivAt (fun z => ∑' k : ℕ, b k x * cos (k * z)) m y := by
  have aux (w : ℝ) (k : ℕ) : |w * (-sin (k * y) * k)| ≤ |w * k| := by
    rw [mul_comm (-sin _), ← mul_assoc, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  exact ⟨normal (fun k z => a k z * (-sin (k * y) * k)) (fun k z => b k z * (-sin (k * y) * k)) u hu
      (fun k z hz => (hd k z hz).mul_const _) (fun k z hz => (aux _ _).trans (hb k z hz)) hx
      (Summable.of_norm_bounded ha (fun k => (Real.norm_eq_abs _).trans_le (aux _ _))),
    dyCos _ hb0 (Summable.of_norm_bounded hu (fun k => by simpa using hb k x hx)) y⟩

theorem ends {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt a (b x) x) :
    HasDerivWithinAt a (b 0) (Icc 0 1) 0 ∧ HasDerivWithinAt a (b 1) (Icc 0 1) 1 := by
  have h : DifferentiableOn ℝ a (Ioo 0 1) := fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have z : (0 : ℝ) < 1 := zero_lt_one
  constructor
  · refine (hasDerivWithinAt_Ici_of_tendsto_deriv h ((ha 0 ⟨le_rfl, z.le⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT z) ?_).mono Icc_subset_Ici_self
    apply ((hb 0 ⟨le_rfl, z.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT z)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsGT z] with x hx using (hd x hx).deriv.symm
  · refine (hasDerivWithinAt_Iic_of_tendsto_deriv h ((ha 1 ⟨z.le, le_rfl⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT z) ?_).mono Icc_subset_Iic_self
    apply ((hb 1 ⟨z.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT z)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT z] with x hx using (hd x hx).deriv.symm

/-- Input specification for a cosine or sine channel of mode sources `src k` and boundary data
`l k, r k` with summable envelopes `T k` and `(1 + k²) B k`. -/
structure Raw where
  src : ℕ → ℝ → ℝ
  l : ℕ → ℝ
  r : ℕ → ℝ
  T : ℕ → ℝ
  B : ℕ → ℝ
  cont : ∀ k, ContinuousOn (src k) (Icc 0 1)
  srcB : ∀ k x, x ∈ Icc (0 : ℝ) 1 → |src k x| ≤ T k
  leftB : ∀ k, |l k| ≤ B k
  rightB : ∀ k, |r k| ≤ B k
  srcSum : Summable T
  traceSum : Summable fun k : ℕ => (1 + (k : ℝ) ^ 2) * B k

/-- Identically zero Fourier channel. -/
def silent : Raw where
  src := fun _ _ => 0
  l := fun _ => 0
  r := fun _ => 0
  T := fun _ => 0
  B := fun _ => 0
  cont := fun _ => continuousOn_const
  srcB := fun _ _ _ => by simp
  leftB := fun _ => by simp
  rightB := fun _ => by simp
  srcSum := summable_zero
  traceSum := by simp

section Bounds

variable (D : Raw)
def w (ε c : ℝ) (k : ℕ) := amp ε c k (D.src k) (D.l k) (D.r k)
def M₀ (ε c : ℝ) (k : ℕ) := D.B k + D.T k / (c + ε ^ 2 * (k : ℝ) ^ 2)
def M₂ (ε c : ℝ) (k : ℕ) := ((c + ε ^ 2 * (k : ℝ) ^ 2) * M₀ D ε c k + D.T k) / ε ^ 2
def M₁ (ε c : ℝ) (k : ℕ) := 2 * M₀ D ε c k + M₂ D ε c k

theorem posT (k : ℕ) : 0 ≤ D.T k := (abs_nonneg _).trans (D.srcB k 0 ⟨le_rfl, zero_le_one⟩)
theorem posB (k : ℕ) : 0 ≤ D.B k := (abs_nonneg _).trans (D.leftB k)

variable {ε c : ℝ} (he : 0 < ε) (hc : 0 < c)
include he hc

theorem smooth (k : ℕ) : ContDiff ℝ 2 (w D ε c k) :=
  (modal he hc k (D.cont k) (D.l k) (D.r k) _ (D.srcB k)).1

theorem b0 (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |w D ε c k x| ≤ M₀ D ε c k := by
  have t := (modal he hc k (D.cont k) (D.l k) (D.r k) _ (D.srcB k)).2.2.2 x hx
  exact t.2.2.2.trans (max_le ((max_le (D.leftB k) (D.rightB k)).trans
    (le_add_of_nonneg_right (div_nonneg (posT D k) (by positivity)))) (le_add_of_nonneg_left (posB D k)))

theorem b2 (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv (deriv (w D ε c k)) x| ≤ M₂ D ε c k := by
  let μ := c + ε ^ 2 * (k : ℝ) ^ 2
  have hm : 0 ≤ μ := by unfold μ; positivity
  have eq : deriv (deriv (w D ε c k)) x * ε ^ 2 = μ * w D ε c k x - D.src k x := by
    have ode : -(ε ^ 2) * deriv (deriv (w D ε c k)) x + μ * w D ε c k x = D.src k x :=
      ((modal he hc k (D.cont k) (D.l k) (D.r k) _ (D.srcB k)).2.2.2 x hx).1
    linarith
  unfold M₂
  rw [le_div_iff₀ (pow_pos he 2)]
  nth_rw 1 [← abs_of_pos (pow_pos he 2)]
  rw [← abs_mul, eq]
  refine (abs_sub _ _).trans (add_le_add ?_ (D.srcB k x hx))
  rw [abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (b0 D he hc k x hx) hm

theorem b1 (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv (w D ε c k) x| ≤ M₁ D ε c k := by
  have hs := smooth D he hc k
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (w D ε c k) (deriv (w D ε c k))
    zero_lt_one hs.continuous.continuousOn (fun t _ => (hs.differentiable (by decide) t).hasDerivAt)
  have t : |deriv (w D ε c k) z| ≤ 2 * M₀ D ε c k := by
    rw [hz', sub_zero, div_one, two_mul]
    exact (abs_sub _ _).trans (add_le_add (b0 D he hc k 1 ⟨zero_le_one, le_rfl⟩)
      (b0 D he hc k 0 ⟨le_rfl, zero_le_one⟩))
  have v := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hs.differentiable_deriv_two s)
    (fun s h => (Real.norm_eq_abs _).trans_le (b2 D he hc k s h))
    (convex_Icc (0 : ℝ) 1) (Ioo_subset_Icc_self hz) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at v
  have r : |x - z| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
  have q := v.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (b2 D he hc k x hx)) r)
  unfold M₁
  linarith [abs_sub_abs_le_abs_sub (deriv (w D ε c k) x) (deriv (w D ε c k) z)]

theorem mass (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (ht : Summable fun k => v k * D.T k)
    (hb : Summable fun k : ℕ => v k * ((1 + (k : ℝ) ^ 2) * D.B k)) :
    Summable (fun k => v k * M₀ D ε c k) ∧
    Summable (fun k : ℕ => v k * ((k : ℝ) ^ 2 * M₀ D ε c k)) ∧
    Summable (fun k => v k * M₁ D ε c k) ∧ Summable (fun k => v k * M₂ D ε c k) := by
  have s : Summable (fun k : ℕ => v k * ((1 + (k : ℝ) ^ 2) * M₀ D ε c k)) := by
    refine Summable.of_norm_bounded (hb.add (ht.mul_right (1 / c + 1 / ε ^ 2))) fun k => ?_
    let μ := c + ε ^ 2 * (k : ℝ) ^ 2
    have hp : 0 < μ := by unfold μ; positivity
    have h : (1 + (k : ℝ) ^ 2) / μ ≤ 1 / c + 1 / ε ^ 2 := by
      rw [add_div]
      refine add_le_add (div_le_div_of_nonneg_left zero_le_one hc (le_add_of_nonneg_right (by positivity))) ?_
      rw [div_le_div_iff₀ hp (pow_pos he 2)]
      unfold μ; linarith
    have hm : 0 ≤ M₀ D ε c k := add_nonneg (posB D k) (div_nonneg (posT D k) hp.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv k) (mul_nonneg (by positivity) hm))]
    calc
      _ = v k * ((1 + (k : ℝ) ^ 2) * D.B k) + v k * D.T k * ((1 + (k : ℝ) ^ 2) / μ) := by unfold M₀ μ; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left h (mul_nonneg (hv k) (posT D k)))
  have pos (k : ℕ) : 0 ≤ M₀ D ε c k := (abs_nonneg _).trans (b0 D he hc k 0 ⟨le_rfl, zero_le_one⟩)
  have s0 : Summable (fun k => v k * M₀ D ε c k) := by
    refine Summable.of_norm_bounded s fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv k) (pos k))]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pos k) (le_add_of_nonneg_right (sq_nonneg _))) (hv k)
  have sy : Summable (fun k : ℕ => v k * ((k : ℝ) ^ 2 * M₀ D ε c k)) :=
    (s.sub s0).congr fun k => by ring
  have s2 : Summable (fun k => v k * M₂ D ε c k) := by
    apply ((((s0.mul_left c).add (sy.mul_left (ε ^ 2))).add ht).mul_right (ε ^ 2)⁻¹).congr
    intro k; unfold M₂; ring
  exact ⟨s0, sy, ((s0.mul_left 2).add s2).congr fun k => by unfold M₁; ring, s2⟩

theorem pureMass : Summable (M₀ D ε c) ∧ Summable (fun k : ℕ => (k : ℝ) ^ 2 * M₀ D ε c k) ∧
    Summable (M₁ D ε c) ∧ Summable (M₂ D ε c) := by
  simpa only [one_mul] using mass D he hc (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [one_mul] using D.srcSum) (by simpa only [one_mul] using D.traceSum)

theorem firstMass : Summable (fun k : ℕ => (k : ℝ) * M₀ D ε c k) := by
  obtain ⟨h, t, _⟩ := pureMass D he hc
  refine Summable.of_norm_bounded (h.add t) fun k => ?_
  have p := (abs_nonneg _).trans (b0 D he hc k 0 ⟨le_rfl, zero_le_one⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) p), ← one_mul (M₀ D ε c k)]
  nlinarith [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 by nlinarith [sq_nonneg ((k : ℝ) - 1)]) p]

end Bounds

section Jet

def cs (δ : ℝ) (a : ℕ → ℝ → ℝ) (x y : ℝ) := ∑' k : ℕ, a k x * cos (k * y - δ)
def sy (δ : ℝ) (a : ℕ → ℝ → ℝ) (x y : ℝ) := ∑' k : ℕ, a k x * (-sin (k * y - δ) * k)

theorem cosBound (a y : ℝ) : |a * cos y| ≤ |a| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem sinBound (δ : ℝ) {a M : ℝ} (k : ℕ) (y : ℝ) (ha : |a| ≤ M) :
    |a * (-sin (k * y - δ) * k)| ≤ (k : ℝ) * M := by
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), mul_comm]
  exact mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg k) (abs_sin_le_one _)) ha (abs_nonneg _) (Nat.cast_nonneg k)

theorem csSum (δ : ℝ) {a : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : Summable M)
    {x : ℝ} (ha : ∀ k, |a k x| ≤ M k) (y : ℝ) : Summable fun k : ℕ => a k x * cos (k * y - δ) :=
  Summable.of_norm_bounded h fun k => (Real.norm_eq_abs _).trans_le ((cosBound _ _).trans (ha k))

theorem csC (δ : ℝ) {a : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : Summable M)
    (ha : ∀ k x, x ∈ Icc (0 : ℝ) 1 → |a k x| ≤ M k) (ht : ∀ k, Continuous (a k)) :
    ContinuousOn (fun p : ℝ × ℝ => cs δ a p.1 p.2) unitStrip.closed := by
  refine continuousOn_tsum (f := fun k (p : ℝ × ℝ) => a k p.1 * cos (k * p.2 - δ))
    (fun k => ((ht k).comp continuous_fst |>.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_snd).sub continuous_const))).continuousOn) h (fun k p hp => ?_)
  exact (Real.norm_eq_abs _).trans_le ((cosBound _ _).trans (ha k _ hp.1))

theorem csDx (δ : ℝ) {a b : ℕ → ℝ → ℝ} {M N : ℕ → ℝ} (h : Summable M) (h' : Summable N)
    (ha : ∀ k x, x ∈ Icc (0 : ℝ) 1 → |a k x| ≤ M k)
    (hb : ∀ k x, x ∈ Icc (0 : ℝ) 1 → |b k x| ≤ N k)
    (hd : ∀ k x, HasDerivAt (a k) (b k x) x) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => cs δ a z y) (cs δ b x y) x :=
  normal (fun k z => a k z * cos (k * y - δ)) (fun k z => b k z * cos (k * y - δ)) N h'
    (fun k z _ => (hd k z).mul_const _) (fun k z hz => (cosBound _ _).trans (hb k z (Ioo_subset_Icc_self hz)))
    hx (csSum δ (a := a) h (fun k => ha k x (Ioo_subset_Icc_self hx)) y)

theorem csDy (δ : ℝ) {a : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : Summable M)
    (hw : Summable fun k : ℕ => (k : ℝ) * M k) {x : ℝ} (ha : ∀ k, |a k x| ≤ M k) (y : ℝ) :
    HasDerivAt (cs δ a x) (sy δ a x y) y := by
  refine hasDerivAt_tsum (g := fun k z => a k x * cos (k * z - δ))
    (g' := fun k z => a k x * (-sin (k * z - δ) * k)) (y₀ := 0) hw
    (fun k z => ((((hasDerivAt_id' z).const_mul (k : ℝ)).sub_const δ).cos.const_mul (a k x)).congr_deriv (by simp))
    (fun k z => (Real.norm_eq_abs _).trans_le (sinBound δ k z (ha k))) (csSum δ (a := a) h ha 0) y

theorem csPeriodic (δ : ℝ) (a : ℕ → ℝ → ℝ) (x : ℝ) : Function.Periodic (cs δ a x) unitStrip.periodY :=
  fun y => tsum_congr fun k => by
    change a k x * cos (k * (y + 2 * π) - δ) = _
    rw [mul_add, add_sub_right_comm, cos_add_nat_mul_two_pi]

theorem syPeriodic (δ : ℝ) (a : ℕ → ℝ → ℝ) (x : ℝ) : Function.Periodic (sy δ a x) unitStrip.periodY :=
  fun y => tsum_congr fun k => by
    change a k x * (-sin (k * (y + 2 * π) - δ) * k) = _
    rw [mul_add, add_sub_right_comm, sin_add_nat_mul_two_pi]

theorem sliceC {v : ℝ → ℝ → ℝ} (hv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) unitStrip.closed) (y : ℝ) :
    ContinuousOn (fun z => v z y) (Icc 0 1) :=
  hv.comp (f := fun z => (z, y)) (continuousOn_id.prodMk continuousOn_const) (fun _ hz => ⟨hz, mem_univ _⟩)

variable (δ : ℝ) (D : Raw)
def wx (ε c : ℝ) (k : ℕ) := deriv (w D ε c k)
def wxx (ε c : ℝ) (k : ℕ) := deriv (wx D ε c k)
def wyy (ε c : ℝ) (k : ℕ) (x : ℝ) := -(k : ℝ) ^ 2 * w D ε c k x
def u (ε c : ℝ) := cs δ (w D ε c)

variable {ε c : ℝ} (he : 0 < ε) (hc : 0 < c)
include he hc

theorem dx {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => u δ D ε c z y) (cs δ (wx D ε c) x y) x :=
  csDx δ (a := w D ε c) (b := wx D ε c) (pureMass D he hc).1 (pureMass D he hc).2.2.1 (b0 D he hc) (b1 D he hc)
    (fun k t => ((smooth D he hc k).differentiable (by decide) t).hasDerivAt) hx y

theorem dxx {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun z => cs δ (wx D ε c) z y) (cs δ (wxx D ε c) x y) x :=
  csDx δ (a := wx D ε c) (b := wxx D ε c) (pureMass D he hc).2.2.1 (pureMass D he hc).2.2.2 (b1 D he hc) (b2 D he hc)
    (fun k t => ((smooth D he hc k).differentiable_deriv_two t).hasDerivAt) hx y

theorem dy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) : HasDerivAt (u δ D ε c x) (sy δ (w D ε c) x y) y :=
  csDy δ (a := w D ε c) (pureMass D he hc).1 (firstMass D he hc) (fun k => b0 D he hc k x hx) y

theorem yyBound (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |wyy D ε c k x| ≤ (k : ℝ) ^ 2 * M₀ D ε c k := by
  rw [wyy, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b0 D he hc k x hx) (sq_nonneg _)

theorem dy2 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (sy δ (w D ε c) x) (cs δ (wyy D ε c) x y) y := by
  refine hasDerivAt_tsum (g := fun k z => w D ε c k x * (-sin (k * z - δ) * k))
    (g' := fun k z => wyy D ε c k x * cos (k * z - δ)) (y₀ := 0) (pureMass D he hc).2.1
    (fun k z => ?_) (fun k z => (Real.norm_eq_abs _).trans_le ((cosBound _ _).trans (yyBound D he hc k x hx)))
    (Summable.of_norm_bounded (firstMass D he hc) fun k => (Real.norm_eq_abs _).trans_le
      (sinBound δ k 0 (b0 D he hc k x hx))) y
  exact (((((hasDerivAt_id' z).const_mul (k : ℝ)).sub_const δ).sin.neg.mul_const (k : ℝ)).const_mul
    (w D ε c k x)).congr_deriv (by unfold wyy; ring)

theorem uC : ContinuousOn (fun p : ℝ × ℝ => u δ D ε c p.1 p.2) unitStrip.closed :=
  csC δ (a := w D ε c) (pureMass D he hc).1 (b0 D he hc) (fun k => (smooth D he hc k).continuous)

theorem uxC : ContinuousOn (fun p : ℝ × ℝ => cs δ (wx D ε c) p.1 p.2) unitStrip.closed :=
  csC δ (a := wx D ε c) (pureMass D he hc).2.2.1 (b1 D he hc) (fun k => (smooth D he hc k).differentiable_deriv_two.continuous)

theorem tracesDx (y : ℝ) :
    HasDerivWithinAt (fun z => u δ D ε c z y) (cs δ (wx D ε c) 0 y) (Icc 0 1) 0 ∧
    HasDerivWithinAt (fun z => u δ D ε c z y) (cs δ (wx D ε c) 1 y) (Icc 0 1) 1 :=
  ends (a := fun z => u δ D ε c z y) (b := fun z => cs δ (wx D ε c) z y)
    (sliceC (v := u δ D ε c) (uC δ D he hc) y) (sliceC (v := cs δ (wx D ε c)) (uxC δ D he hc) y)
    (fun _ hx => dx δ D he hc hx y)

def jet : StripEllipticJet2D unitStrip (u δ D ε c) where
  ux := cs δ (wx D ε c)
  uxx := cs δ (wxx D ε c)
  uy := sy δ (w D ε c)
  uyy := cs δ (wyy D ε c)
  dx _ y h := dx δ D he hc h.1 y
  dxx _ y h := dxx δ D he hc h.1 y
  dy _ y h := dy δ D he hc (Ioo_subset_Icc_self h.1) y
  dyy _ y h := dy2 δ D he hc (Ioo_subset_Icc_self h.1) y
  left y := (tracesDx δ D he hc y).1
  right y := (tracesDx δ D he hc y).2
  continuousOn := uC δ D he hc
  periodicY x _ := csPeriodic δ _ x

theorem mixedDeriv (ht : Summable fun k : ℕ => (k : ℝ) * D.T k)
    (hb : Summable fun k : ℕ => (k : ℝ) * ((1 + (k : ℝ) ^ 2) * D.B k)) :
    ContinuousOn (fun p : ℝ × ℝ => sy δ (wx D ε c) p.1 p.2) unitStrip.closed ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ,
      HasDerivAt (fun z => sy δ (w D ε c) z y) (sy δ (wx D ε c) x y) x ∧
      HasDerivAt (cs δ (wx D ε c) x) (sy δ (wx D ε c) x y) y := by
  have hw := (mass D he hc (fun k => k) (fun k => Nat.cast_nonneg k) ht hb).2.2.1
  constructor
  · refine continuousOn_tsum (f := fun k (p : ℝ × ℝ) => wx D ε c k p.1 * (-sin (k * p.2 - δ) * k))
      (fun k => ?_) hw (fun k p hp => (Real.norm_eq_abs _).trans_le (sinBound δ k p.2 (b1 D he hc k _ hp.1)))
    have h : Continuous (wx D ε c k) := (smooth D he hc k).differentiable_deriv_two.continuous
    fun_prop
  intro x hx y
  have t := Ioo_subset_Icc_self hx
  exact ⟨normal (fun k z => w D ε c k z * (-sin (k * y - δ) * k))
    (fun k z => wx D ε c k z * (-sin (k * y - δ) * k)) _ hw
    (fun k z _ => ((smooth D he hc k).differentiable (by decide) z).hasDerivAt.mul_const _)
    (fun k z hz => sinBound δ k y (b1 D he hc k z (Ioo_subset_Icc_self hz))) hx
    (Summable.of_norm_bounded (firstMass D he hc) fun k => (Real.norm_eq_abs _).trans_le
      (sinBound δ k y (b0 D he hc k x t))),
    csDy δ (a := wx D ε c) (pureMass D he hc).2.2.1 hw (fun k => b1 D he hc k x t) y⟩

end Jet

section Solution

/-- Screened Poisson problem `-(ε²) Δu + c u = F(x, y)` on `unitStrip.interior`. -/
def problem {ε : ℝ} (he : 0 < ε) (c : ℝ) (F : ℝ → ℝ → ℝ) : Elliptic2DProblem unitStrip.interior :=
  ⟨fun _ _ => ε ^ 2, fun _ _ => ε ^ 2, fun _ _ => 0, fun _ _ => 0, fun _ _ z => c * z,
    F, fun _ _ _ => pow_pos he 2, fun _ _ _ => pow_pos he 2⟩

/-- Dirichlet boundary operator `u(·, y) = G(y)`. -/
def edge (G : ℝ → ℝ) : BoundaryOp2D := BoundaryOp2D.dirichlet (fun y _ => G y)

/-- Superposition of cosine channel `C` and sine channel `N`. -/
def combine (C N : Raw) (ε c x y : ℝ) : ℝ := u 0 C ε c x y + u (π / 2) N ε c x y

/-- Combined classical second-order strip jet for `combine C N ε c`. -/
def pairJet (C N : Raw) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    StripEllipticJet2D unitStrip (combine C N ε c) :=
  let U := jet 0 C he hc
  let V := jet (π / 2) N he hc
  { ux := fun x y => U.ux x y + V.ux x y
    uxx := fun x y => U.uxx x y + V.uxx x y
    uy := fun x y => U.uy x y + V.uy x y
    uyy := fun x y => U.uyy x y + V.uyy x y
    dx := fun x y h => (U.dx x y h).add (V.dx x y h)
    dxx := fun x y h => (U.dxx x y h).add (V.dxx x y h)
    dy := fun x y h => (U.dy x y h).add (V.dy x y h)
    dyy := fun x y h => (U.dyy x y h).add (V.dyy x y h)
    left := fun y => (U.left y).add (V.left y)
    right := fun y => (U.right y).add (V.right y)
    continuousOn := U.continuousOn.add V.continuousOn
    periodicY := fun x hx y => congrArg₂ (· + ·) (U.periodicY x hx y) (V.periodicY x hx y) }

/-- Pointwise Fourier series recovery hypothesis for interior source `F` and boundary traces `G, H`. -/
def Recovers (C N : Raw) (F : ℝ → ℝ → ℝ) (G H : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ y, HasSum (fun k : ℕ => C.src k x * cos (k * y) + N.src k x * sin (k * y)) (F x y)) ∧
  (∀ y, HasSum (fun k : ℕ => C.l k * cos (k * y) + N.l k * sin (k * y)) (G y)) ∧
  (∀ y, HasSum (fun k : ℕ => C.r k * cos (k * y) + N.r k * sin (k * y)) (H y))

variable {ε c : ℝ} (he : 0 < ε) (hc : 0 < c)
include he hc

theorem modalEquation (δ : ℝ) (D : Raw) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    HasSum (fun k : ℕ => D.src k x * cos (k * y - δ))
      (-(ε ^ 2) * cs δ (wxx D ε c) x y - ε ^ 2 * cs δ (wyy D ε c) x y + c * u δ D ε c x y) := by
  obtain ⟨h, hy, _, hx2⟩ := pureMass D he hc
  have hxx := csSum δ (a := wxx D ε c) hx2 (fun k => b2 D he hc k x hx) y
  have hyy := csSum δ (a := wyy D ε c) hy (fun k => yyBound D he hc k x hx) y
  have h0 := csSum δ (a := w D ε c) h (fun k => b0 D he hc k x hx) y
  have t := ((hxx.hasSum.mul_left (-(ε ^ 2))).sub (hyy.hasSum.mul_left (ε ^ 2))).add (h0.hasSum.mul_left c)
  convert t using 1
  funext k
  have ode : -(ε ^ 2) * wxx D ε c k x + (c + ε ^ 2 * (k : ℝ) ^ 2) * w D ε c k x = D.src k x :=
    ((modal he hc k (D.cont k) (D.l k) (D.r k) _ (D.srcB k)).2.2.2 x hx).1
  rw [← ode, wyy]; ring
  rfl

theorem modalTraces (δ : ℝ) (D : Raw) (y : ℝ) :
    HasSum (fun k : ℕ => D.l k * cos (k * y - δ)) (u δ D ε c 0 y) ∧
    HasSum (fun k : ℕ => D.r k * cos (k * y - δ)) (u δ D ε c 1 y) := by
  have t (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :=
    (csSum δ (a := w D ε c) (pureMass D he hc).1 (fun k => b0 D he hc k x hx) y).hasSum
  have l (k : ℕ) : w D ε c k 0 = D.l k := (modal he hc k (D.cont k) (D.l k) (D.r k) _ (D.srcB k)).2.1
  have r (k : ℕ) : w D ε c k 1 = D.r k := (modal he hc k (D.cont k) (D.l k) (D.r k) _ (D.srcB k)).2.2.1
  constructor
  · convert t 0 ⟨le_rfl, zero_le_one⟩ using 1; funext k; rw [l]; rfl
  · convert t 1 ⟨zero_le_one, le_rfl⟩ using 1; funext k; rw [r]; rfl

variable {C N : Raw} {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} (data : Recovers C N F G H)
include data

theorem equation (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    let J := pairJet C N he hc;
    -(ε ^ 2) * J.uxx x y - ε ^ 2 * J.uyy x y + c * combine C N ε c x y = F x y := by
  have t := (modalEquation he hc 0 C x hx y).add (modalEquation he hc (π / 2) N x hx y)
  simp only [sub_zero, Real.cos_sub_pi_div_two] at t
  rw [← t.unique (data.1 x hx y)]
  simp only [pairJet, jet, combine]; ring

theorem traceValues (y : ℝ) : combine C N ε c 0 y = G y ∧ combine C N ε c 1 y = H y := by
  obtain ⟨l, r⟩ := modalTraces he hc 0 C y
  obtain ⟨s, t⟩ := modalTraces he hc (π / 2) N y
  simp only [sub_zero, Real.cos_sub_pi_div_two] at l r s t
  exact ⟨(l.add s).unique (data.2.1 y), (r.add t).unique (data.2.2 y)⟩

/-- Classical `StripEllipticSolution` for any data satisfying `Recovers C N F G H`. -/
theorem solve : StripEllipticSolution (problem he c F) (edge G) (edge H) (pairJet C N he hc) := by
  let J := pairJet C N he hc
  refine ⟨fun x hx y => ?_, fun y => ?_, fun y => ?_⟩
  · change -(ε ^ 2) * J.uxx x y - ε ^ 2 * J.uyy x y + 0 * J.ux x y + 0 * J.uy x y +
      c * combine C N ε c x y - F x y = 0
    rw [zero_mul, zero_mul, add_zero, add_zero]
    exact sub_eq_zero.mpr (equation he hc data x (Ioo_subset_Icc_self hx) y)
  · simpa [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalLeft, unitStrip] using sub_eq_zero.mpr (traceValues he hc data y).1
  · simpa [edge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalRight, unitStrip] using sub_eq_zero.mpr (traceValues he hc data y).2

/-- Closed-strip uniqueness among all classical `StripEllipticJet2D` solutions. -/
theorem unique {v : ℝ → ℝ → ℝ} {J : StripEllipticJet2D unitStrip v}
    (hv : StripEllipticSolution (problem he c F) (edge G) (edge H) J) :
    ∀ x ∈ unitStrip.domX.closed, ∀ y, combine C N ε c x y = v x y := by
  have hu := solve he hc data
  refine strip_elliptic_uniqueness (problem he c F) (Bl := edge G) (Br := edge H) ⟨zero_lt_one, le_rfl⟩
    ⟨zero_lt_one, le_rfl⟩ (U := pairJet C N he hc) (V := J) ?_ ?_ (fun _ _ _ _ _ h => mul_lt_mul_of_pos_left h hc)
  · exact ⟨fun x hx y => ((hu.residual x hx y).trans (hv.residual x hx y).symm).le,
      fun y => ((hu.left y).trans (hv.left y).symm).le, fun y => ((hu.right y).trans (hv.right y).symm).le⟩
  · exact ⟨fun x hx y => ((hv.residual x hx y).trans (hu.residual x hx y).symm).le,
      fun y => ((hv.left y).trans (hu.left y).symm).le, fun y => ((hv.right y).trans (hu.right y).symm).le⟩

end Solution

end
end M6a2D.StripSeries
