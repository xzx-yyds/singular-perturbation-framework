/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.AnnulusFourierSeries

/-! # Asymmetric radial layers on a genuine polar annulus -/

set_option autoImplicit false

namespace M6a2D.AdvectiveAnnulus

open M6a2D M6a2D.StripSeries M7a1D Set Function Real Filter MeasureTheory
open scoped Topology ContDiff Interval NNReal

noncomputable section

/-- Inner-circle rate for `-ε²Δ+ε*a_r*∂r+c`. -/
def lambdaIn (a c : ℝ) : ℝ := (-a + Real.sqrt (a ^ 2 + 4 * c)) / 2
/-- Outer-circle rate; at constant drift it differs from the inner rate by exactly `a`. -/
def lambdaOut (a c : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + 4 * c)) / 2

theorem lambdaIn_pos {a c : ℝ} (hc : 0 < c) : 0 < lambdaIn a c := by
  have hs : |a| < Real.sqrt (a ^ 2 + 4 * c) := by
    apply (sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith
  unfold lambdaIn
  have ha := (abs_lt.mp hs).2
  exact div_pos (by linarith) (by norm_num)

theorem lambdaOut_pos {a c : ℝ} (hc : 0 < c) : 0 < lambdaOut a c := by
  have hs : |a| < Real.sqrt (a ^ 2 + 4 * c) := by
    apply (sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith
  unfold lambdaOut
  have ha := (abs_lt.mp hs).1
  exact div_pos (by linarith) (by norm_num)

theorem lambdaIn_char {a c : ℝ} (hc : 0 < c) :
    lambdaIn a c ^ 2 + a * lambdaIn a c - c = 0 := by
  let s := Real.sqrt (a ^ 2 + 4 * c)
  have hs : s ^ 2 = a ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
  unfold lambdaIn
  change ((-a + s) / 2) ^ 2 + a * ((-a + s) / 2) - c = 0
  nlinarith

theorem lambdaOut_char {a c : ℝ} (hc : 0 < c) :
    lambdaOut a c ^ 2 - a * lambdaOut a c - c = 0 := by
  let s := Real.sqrt (a ^ 2 + 4 * c)
  have hs : s ^ 2 = a ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
  unfold lambdaOut
  change ((a + s) / 2) ^ 2 - a * ((a + s) / 2) - c = 0
  nlinarith

theorem lambdaOut_sub_lambdaIn (a c : ℝ) : lambdaOut a c - lambdaIn a c = a := by
  unfold lambdaOut lambdaIn
  ring

theorem lambda_asymmetric_of_pos {a c : ℝ} (ha : 0 < a) :
    lambdaIn a c < lambdaOut a c ∧ lambdaOut a c - lambdaIn a c = a := by
  exact ⟨by linarith [lambdaOut_sub_lambdaIn a c], lambdaOut_sub_lambdaIn a c⟩

/-- Nonpositive-exponential layer factors on the two circles. -/
def layerEL (A : Annulus2D) (a c ε r : ℝ) : ℝ := Real.exp (-(lambdaIn a c * (r - A.r1) / ε))
def layerER (A : Annulus2D) (a c ε r : ℝ) : ℝ := Real.exp (-(lambdaOut a c * (A.r2 - r) / ε))

theorem layerEL_deriv (A : Annulus2D) (a c ε r : ℝ) :
    HasDerivAt (layerEL A a c ε) (layerEL A a c ε r * (-(lambdaIn a c / ε))) r := by
  exact (((((hasDerivAt_id' r).sub_const A.r1).const_mul (lambdaIn a c)).div_const ε).neg.exp).congr_deriv
    (by simp [layerEL])

theorem layerER_deriv (A : Annulus2D) (a c ε r : ℝ) :
    HasDerivAt (layerER A a c ε) (layerER A a c ε r * (lambdaOut a c / ε)) r := by
  exact (((((hasDerivAt_id' r).const_sub A.r2).const_mul (lambdaOut a c)).div_const ε).neg.exp).congr_deriv
    (by simp [layerER, neg_div])

theorem layerEL_bound_of {A : Annulus2D} {a c ε r : ℝ}
    (he : 0 < ε) (hc : 0 < c) (hr : A.r1 ≤ r) : |layerEL A a c ε r| ≤ 1 := by
  rw [layerEL, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (lambdaIn_pos hc).le (sub_nonneg.mpr hr)) he.le)

theorem layerER_bound {A : Annulus2D} {a c ε r : ℝ}
    (he : 0 < ε) (hc : 0 < c) (hr : r ≤ A.r2) : |layerER A a c ε r| ≤ 1 := by
  rw [layerER, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (lambdaOut_pos hc).le (sub_nonneg.mpr hr)) he.le)

theorem layerEL_weight (A : Annulus2D) {a c ε r : ℝ}
    (he : 0 < ε) (hc : 0 < c) (hr : A.r1 ≤ r) :
    (r - A.r1) * |layerEL A a c ε r| ≤ ε / lambdaIn a c := by
  have hLambda := lambdaIn_pos (a := a) hc
  have hx : 0 ≤ lambdaIn a c * (r - A.r1) / ε :=
    div_nonneg (mul_nonneg hLambda.le (sub_nonneg.mpr hr)) he.le
  have ht := Real.pow_div_factorial_le_exp (lambdaIn a c * (r - A.r1) / ε) hx 1
  norm_num [Nat.factorial] at ht
  rw [layerEL, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_eq_one_div]
  apply (le_div_iff₀ hLambda).mpr
  have he0 := he.ne'
  have hLambda0 := hLambda.ne'
  field_simp at ht ⊢
  nlinarith

theorem layerER_weight (A : Annulus2D) {a c ε r : ℝ}
    (he : 0 < ε) (hc : 0 < c) (hr : r ≤ A.r2) :
    (A.r2 - r) * |layerER A a c ε r| ≤ ε / lambdaOut a c := by
  have hLambda := lambdaOut_pos (a := a) hc
  have hx : 0 ≤ lambdaOut a c * (A.r2 - r) / ε :=
    div_nonneg (mul_nonneg hLambda.le (sub_nonneg.mpr hr)) he.le
  have ht := Real.pow_div_factorial_le_exp (lambdaOut a c * (A.r2 - r) / ε) hx 1
  norm_num [Nat.factorial] at ht
  rw [layerER, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_eq_one_div]
  apply (le_div_iff₀ hLambda).mpr
  have he0 := he.ne'
  have hLambda0 := hLambda.ne'
  field_simp at ht ⊢
  nlinarith

theorem layerEL_variable_budget (A : Annulus2D) {a c ε r K A₀ ar₀ ar₁ amp : ℝ}
    (he : 0 < ε) (hc : 0 < c) (hr : A.r1 ≤ r)
    (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hd : |ar₀ - ar₁| ≤ K * (r - A.r1))
    (hA : |amp| ≤ A₀) :
    |lambdaIn a c * (ar₀ - ar₁) * (amp * layerEL A a c ε r)| ≤ ε * (K * A₀) := by
  have hLambda := lambdaIn_pos (a := a) hc
  have hw := layerEL_weight A he hc (a := a) (c := c) hr
  have hweight : lambdaIn a c * ((r - A.r1) * |layerEL A a c ε r|) ≤ ε := by
    exact (mul_le_mul_of_nonneg_left hw hLambda.le).trans_eq (by field_simp [hLambda.ne'])
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hLambda]
  calc
    _ ≤ lambdaIn a c * (K * (r - A.r1)) * (|amp| * |layerEL A a c ε r|) := by
      have hn : 0 ≤ lambdaIn a c * (|amp| * |layerEL A a c ε r|) :=
        mul_nonneg hLambda.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hd hn
    _ ≤ lambdaIn a c * (K * (r - A.r1)) * (A₀ * |layerEL A a c ε r|) := by
      have hn : 0 ≤ lambdaIn a c * (K * (r - A.r1)) :=
        mul_nonneg hLambda.le (mul_nonneg hK (sub_nonneg.mpr hr))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) hn
    _ = lambdaIn a c * (K * (r - A.r1)) * A₀ * |layerEL A a c ε r| := by ring
    _ = (K * A₀) * (lambdaIn a c * ((r - A.r1) * |layerEL A a c ε r|)) := by ring
    _ ≤ (K * A₀) * ε := mul_le_mul_of_nonneg_left hweight (mul_nonneg hK hA₀)
    _ = ε * (K * A₀) := by ring

theorem layerER_variable_budget (A : Annulus2D) {a c ε r K A₀ ar₀ ar₂ amp : ℝ}
    (he : 0 < ε) (hc : 0 < c) (hr : r ≤ A.r2)
    (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hd : |ar₀ - ar₂| ≤ K * (A.r2 - r))
    (hA : |amp| ≤ A₀) :
    |lambdaOut a c * (ar₀ - ar₂) * (amp * layerER A a c ε r)| ≤ ε * (K * A₀) := by
  have hLambda := lambdaOut_pos (a := a) hc
  have hw := layerER_weight A he hc (a := a) (c := c) hr
  have hweight : lambdaOut a c * ((A.r2 - r) * |layerER A a c ε r|) ≤ ε := by
    exact (mul_le_mul_of_nonneg_left hw hLambda.le).trans_eq (by field_simp [hLambda.ne'])
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hLambda]
  calc
    _ ≤ lambdaOut a c * (K * (A.r2 - r)) * (|amp| * |layerER A a c ε r|) := by
      have hn : 0 ≤ lambdaOut a c * (|amp| * |layerER A a c ε r|) :=
        mul_nonneg hLambda.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hd hn
    _ ≤ lambdaOut a c * (K * (A.r2 - r)) * (A₀ * |layerER A a c ε r|) := by
      have hn : 0 ≤ lambdaOut a c * (K * (A.r2 - r)) :=
        mul_nonneg hLambda.le (mul_nonneg hK (sub_nonneg.mpr hr))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) hn
    _ = lambdaOut a c * (K * (A.r2 - r)) * A₀ * |layerER A a c ε r| := by ring
    _ = (K * A₀) * (lambdaOut a c * ((A.r2 - r) * |layerER A a c ε r|)) := by ring
    _ ≤ (K * A₀) * ε := mul_le_mul_of_nonneg_left hweight (mul_nonneg hK hA₀)
    _ = ε * (K * A₀) := by ring

theorem layerEL_tail (A : Annulus2D) {a c ε : ℝ} (he : 0 < ε) (hc : 0 < c) :
    |layerEL A a c ε A.r2| ≤ 2 * ε ^ 2 / (lambdaIn a c * A.domR.length) ^ 2 := by
  have hrate := lambdaIn_pos (a := a) hc
  have hlen : 0 < A.domR.length := sub_pos.mpr A.hr12
  have ht := Real.pow_div_factorial_le_exp (lambdaIn a c * A.domR.length / ε) (by positivity) 2
  have heq : lambdaIn a c * (A.r2 - A.r1) / ε = lambdaIn a c * A.domR.length / ε := by
    simp [Annulus2D.domR, Domain1D.length]
  rw [layerEL, heq, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (pow_pos (mul_pos hrate hlen) 2), one_mul]
  field_simp at ht
  nlinarith

theorem layerER_tail (A : Annulus2D) {a c ε : ℝ} (he : 0 < ε) (hc : 0 < c) :
    |layerER A a c ε A.r1| ≤ 2 * ε ^ 2 / (lambdaOut a c * A.domR.length) ^ 2 := by
  have hrate := lambdaOut_pos (a := a) hc
  have hlen : 0 < A.domR.length := sub_pos.mpr A.hr12
  have ht := Real.pow_div_factorial_le_exp (lambdaOut a c * A.domR.length / ε) (by positivity) 2
  have heq : lambdaOut a c * (A.r2 - A.r1) / ε = lambdaOut a c * A.domR.length / ε := by
    simp [Annulus2D.domR, Domain1D.length]
  rw [layerER, heq, abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (pow_pos (mul_pos hrate hlen) 2), one_mul]
  field_simp at ht
  nlinarith

/-- Smooth second-order data for the balanced two-sided annulus composite. -/
structure AnnulusBalancedData (A : Annulus2D) where
  ar : ℝ → ℝ
  har : ContDiffOn ℝ 1 ar A.domR.closed
  c : ℝ
  hc : 0 < c
  f : ℝ → ℝ → ℝ
  fr : ℝ → ℝ → ℝ
  frr : ℝ → ℝ → ℝ
  fθ : ℝ → ℝ → ℝ
  fθθ : ℝ → ℝ → ℝ
  gIn : ℝ → ℝ
  gInθ : ℝ → ℝ
  gInθθ : ℝ → ℝ
  gOut : ℝ → ℝ
  gOutθ : ℝ → ℝ
  gOutθθ : ℝ → ℝ
  normal : ∀ r ∈ A.domR.closed, ∀ θ,
    HasDerivAt (fun z => f z θ) (fr r θ) r ∧ HasDerivAt (fun z => fr z θ) (frr r θ) r
  tangent : ∀ r ∈ A.domR.closed, ∀ θ,
    HasDerivAt (f r) (fθ r θ) θ ∧ HasDerivAt (fθ r) (fθθ r θ) θ
  left : ∀ θ, HasDerivAt gIn (gInθ θ) θ ∧ HasDerivAt gInθ (gInθθ θ) θ
  right : ∀ θ, HasDerivAt gOut (gOutθ θ) θ ∧ HasDerivAt gOutθ (gOutθθ θ) θ
  continuous : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) A.toStrip.closed
  periodicF : ∀ r, Periodic (f r) (2 * π)
  periodicIn : Periodic gIn (2 * π)
  periodicOut : Periodic gOut (2 * π)
  M : ℝ
  hM : 0 ≤ M
  fB : ∀ r ∈ A.domR.closed, ∀ θ, |f r θ| ≤ M
  frB : ∀ r ∈ A.domR.closed, ∀ θ, |fr r θ| ≤ M
  frrB : ∀ r ∈ A.domR.closed, ∀ θ, |frr r θ| ≤ M
  fθθB : ∀ r ∈ A.domR.closed, ∀ θ, |fθθ r θ| ≤ M
  gInB : ∀ θ, |gIn θ| ≤ M
  gOutB : ∀ θ, |gOut θ| ≤ M
  gInθθB : ∀ θ, |gInθθ θ| ≤ M
  gOutθθB : ∀ θ, |gOutθθ θ| ≤ M

/-- Circular mismatch amplitudes and their second angular derivatives. -/
def layerA {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) := D.gIn θ - D.f A.r1 θ / D.c
def layerB {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) := D.gOut θ - D.f A.r2 θ / D.c
def layerA2 {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) := D.gInθθ θ - D.fθθ A.r1 θ / D.c
def layerB2 {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) := D.gOutθθ θ - D.fθθ A.r2 θ / D.c

/-- Zero-order outer solution with exact non-asymmetric exponential rates. -/
def balancedComposite {A : Annulus2D} (D : AnnulusBalancedData A) (ε r θ : ℝ) : ℝ :=
  D.f r θ / D.c + layerA D θ * layerEL A (D.ar A.r1) D.c ε r +
    layerB D θ * layerER A (D.ar A.r2) D.c ε r

def balancedR {A : Annulus2D} (D : AnnulusBalancedData A) (ε r θ : ℝ) : ℝ :=
  D.fr r θ / D.c + layerA D θ * (layerEL A (D.ar A.r1) D.c ε r * (-(lambdaIn (D.ar A.r1) D.c / ε))) +
    layerB D θ * (layerER A (D.ar A.r2) D.c ε r * (lambdaOut (D.ar A.r2) D.c / ε))

def balancedRR {A : Annulus2D} (D : AnnulusBalancedData A) (ε r θ : ℝ) : ℝ :=
  D.frr r θ / D.c + (lambdaIn (D.ar A.r1) D.c / ε) ^ 2 *
      (layerA D θ * layerEL A (D.ar A.r1) D.c ε r) +
    (lambdaOut (D.ar A.r2) D.c / ε) ^ 2 * (layerB D θ * layerER A (D.ar A.r2) D.c ε r)

def balancedΘ {A : Annulus2D} (D : AnnulusBalancedData A) (ε r θ : ℝ) : ℝ :=
  D.fθ r θ / D.c + (D.gInθ θ - D.fθ A.r1 θ / D.c) * layerEL A (D.ar A.r1) D.c ε r +
    (D.gOutθ θ - D.fθ A.r2 θ / D.c) * layerER A (D.ar A.r2) D.c ε r

def balancedΘΘ {A : Annulus2D} (D : AnnulusBalancedData A) (ε r θ : ℝ) : ℝ :=
  D.fθθ r θ / D.c + layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r +
    layerB2 D θ * layerER A (D.ar A.r2) D.c ε r

theorem layerA_jet {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) :
    HasDerivAt (layerA D) (D.gInθ θ - D.fθ A.r1 θ / D.c) θ ∧
      HasDerivAt (fun z => D.gInθ z - D.fθ A.r1 z / D.c) (layerA2 D θ) θ := by
  exact ⟨(D.left θ).1.sub ((D.tangent A.r1 ⟨le_rfl, A.hr12.le⟩ θ).1.div_const D.c),
    (D.left θ).2.sub ((D.tangent A.r1 ⟨le_rfl, A.hr12.le⟩ θ).2.div_const D.c)⟩

theorem layerB_jet {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) :
    HasDerivAt (layerB D) (D.gOutθ θ - D.fθ A.r2 θ / D.c) θ ∧
      HasDerivAt (fun z => D.gOutθ z - D.fθ A.r2 z / D.c) (layerB2 D θ) θ := by
  exact ⟨(D.right θ).1.sub ((D.tangent A.r2 ⟨A.hr12.le, le_rfl⟩ θ).1.div_const D.c),
    (D.right θ).2.sub ((D.tangent A.r2 ⟨A.hr12.le, le_rfl⟩ θ).2.div_const D.c)⟩

theorem balanced_normal {A : Annulus2D} (D : AnnulusBalancedData A) (ε : ℝ)
    {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (fun z => balancedComposite D ε z θ) (balancedR D ε r θ) r ∧
      HasDerivAt (fun z => balancedR D ε z θ) (balancedRR D ε r θ) r := by
  obtain ⟨hf, hf'⟩ := D.normal r hr θ
  have hl := layerEL_deriv A (D.ar A.r1) D.c ε r
  have hr' := layerER_deriv A (D.ar A.r2) D.c ε r
  refine ⟨((hf.div_const D.c).add (hl.const_mul (layerA D θ))).add (hr'.const_mul (layerB D θ)), ?_⟩
  exact (((hf'.div_const D.c).add
    ((hl.mul_const (-(lambdaIn (D.ar A.r1) D.c / ε))).const_mul (layerA D θ))).add
    ((hr'.mul_const (lambdaOut (D.ar A.r2) D.c / ε)).const_mul (layerB D θ))).congr_deriv (by
      unfold balancedRR
      ring)

theorem balanced_tangent {A : Annulus2D} (D : AnnulusBalancedData A) (ε : ℝ)
    {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (balancedComposite D ε r) (balancedΘ D ε r θ) θ ∧
      HasDerivAt (balancedΘ D ε r) (balancedΘΘ D ε r θ) θ := by
  obtain ⟨hf, hf'⟩ := D.tangent r hr θ
  obtain ⟨hl, hl'⟩ := layerA_jet D θ
  obtain ⟨hr, hr'⟩ := layerB_jet D θ
  exact ⟨((hf.div_const D.c).add (hl.mul_const (layerEL A (D.ar A.r1) D.c ε r))).add
      (hr.mul_const (layerER A (D.ar A.r2) D.c ε r)),
    ((hf'.div_const D.c).add (hl'.mul_const (layerEL A (D.ar A.r1) D.c ε r))).add
      (hr'.mul_const (layerER A (D.ar A.r2) D.c ε r))⟩

theorem balanced_continuous {A : Annulus2D} (D : AnnulusBalancedData A) (ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => balancedComposite D ε p.1 p.2) A.toStrip.closed := by
  have hgL : Continuous D.gIn := continuous_iff_continuousAt.mpr fun θ => (D.left θ).1.continuousAt
  have hgR : Continuous D.gOut := continuous_iff_continuousAt.mpr fun θ => (D.right θ).1.continuousAt
  have hf0 : Continuous (fun θ => D.f A.r1 θ) := D.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨le_rfl, A.hr12.le⟩, mem_univ _⟩)
  have hf1 : Continuous (fun θ => D.f A.r2 θ) := D.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨A.hr12.le, le_rfl⟩, mem_univ _⟩)
  have hE : Continuous (fun p : ℝ × ℝ => layerEL A (D.ar A.r1) D.c ε p.1) := by
    unfold layerEL
    fun_prop
  have hEr : Continuous (fun p : ℝ × ℝ => layerER A (D.ar A.r2) D.c ε p.1) := by
    unfold layerER
    fun_prop
  apply ContinuousOn.congr ((D.continuous.div_const D.c).add
    (((((hgL.sub (hf0.div_const D.c)).comp continuous_snd).mul hE).add
      (((hgR.sub (hf1.div_const D.c)).comp continuous_snd).mul hEr)).continuousOn))
  intro p _
  simp [balancedComposite, layerA, layerB]
  ring

theorem balanced_periodic {A : Annulus2D} (D : AnnulusBalancedData A) (ε r : ℝ) :
    Periodic (balancedComposite D ε r) A.toStrip.periodY := by
  intro θ
  change balancedComposite D ε r (θ + 2 * π) = balancedComposite D ε r θ
  simp only [balancedComposite, layerA, layerB]
  rw [D.periodicF r θ, D.periodicF A.r1 θ, D.periodicF A.r2 θ, D.periodicIn θ, D.periodicOut θ]

def balancedJet {A : Annulus2D} (D : AnnulusBalancedData A) (ε : ℝ) :
    StripEllipticJet2D A.toStrip (balancedComposite D ε) where
  ux := balancedR D ε
  uxx := balancedRR D ε
  uy := balancedΘ D ε
  uyy := balancedΘΘ D ε
  dx _ θ h := (balanced_normal D ε (Ioo_subset_Icc_self h.1) θ).1
  dxx _ θ h := (balanced_normal D ε (Ioo_subset_Icc_self h.1) θ).2
  dy _ θ h := (balanced_tangent D ε (Ioo_subset_Icc_self h.1) θ).1
  dyy _ θ h := (balanced_tangent D ε (Ioo_subset_Icc_self h.1) θ).2
  left θ := (balanced_normal D ε (r := A.r1) ⟨le_rfl, A.hr12.le⟩ θ).1.hasDerivWithinAt
  right θ := (balanced_normal D ε (r := A.r2) ⟨A.hr12.le, le_rfl⟩ θ).1.hasDerivWithinAt
  continuousOn := balanced_continuous D ε
  periodicY r _ := balanced_periodic D ε r

/-- Balanced problem `-ε²Δu+ε*a_r(r)*u_r+c*u=f`. -/
def balancedProblem {A : Annulus2D} (D : AnnulusBalancedData A) {ε : ℝ} (he : 0 < ε) :=
  problem A (pow_pos he 2) (fun r => ε * D.ar r) D.c D.f

theorem scaledDrift_contDiffOn {A : Annulus2D} (D : AnnulusBalancedData A) (ε : ℝ) :
    ContDiffOn ℝ 1 (fun r => ε * D.ar r) A.domR.closed :=
  contDiffOn_const.mul D.har

/-- Exact polar residual.  The two linear terms contain both curvature and variable drift. -/
theorem balanced_residual {A : Annulus2D} (D : AnnulusBalancedData A) {ε : ℝ}
    (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    (balancedProblem D he).residualOn (balancedJet D ε).toInteriorJet2D r θ =
      ε * D.ar r * D.fr r θ / D.c +
        (lambdaIn (D.ar A.r1) D.c * (D.ar A.r1 - D.ar r) +
          ε * (lambdaIn (D.ar A.r1) D.c / r)) *
          (layerA D θ * layerEL A (D.ar A.r1) D.c ε r) +
        (lambdaOut (D.ar A.r2) D.c * (D.ar r - D.ar A.r2) -
          ε * (lambdaOut (D.ar A.r2) D.c / r)) *
          (layerB D θ * layerER A (D.ar A.r2) D.c ε r) -
        ε ^ 2 * ((D.frr r θ + r⁻¹ * D.fr r θ + r⁻¹ ^ 2 * D.fθθ r θ) / D.c +
          r⁻¹ ^ 2 * layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r +
          r⁻¹ ^ 2 * layerB2 D θ * layerER A (D.ar A.r2) D.c ε r) := by
  have hL := lambdaIn_char (a := D.ar A.r1) D.hc
  have hR := lambdaOut_char (a := D.ar A.r2) D.hc
  have hr0 : 0 < r := A.hr1.trans_le hr.1
  simp only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, balancedProblem,
    problem, annulusProblem, balancedJet, balancedComposite, balancedR, balancedRR, balancedΘΘ]
  field_simp [he.ne', D.hc.ne', hr0.ne']
  have hL' := congrArg (fun q => D.c * (layerA D θ * layerEL A (D.ar A.r1) D.c ε r) * r ^ 2 * q) hL
  have hR' := congrArg (fun q => D.c * (layerB D θ * layerER A (D.ar A.r2) D.c ε r) * r ^ 2 * q) hR
  ring_nf at hL' hR' ⊢
  linarith

theorem balanced_traces {A : Annulus2D} (D : AnnulusBalancedData A) (ε θ : ℝ) :
    balancedComposite D ε A.r1 θ - D.gIn θ = layerB D θ * layerER A (D.ar A.r2) D.c ε A.r1 ∧
      balancedComposite D ε A.r2 θ - D.gOut θ = layerA D θ * layerEL A (D.ar A.r1) D.c ε A.r2 := by
  simp [balancedComposite, layerA, layerB, layerEL, layerER]
  ring

/-- Constants fixed before `ε`. -/
def dataScale {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ := D.M + 1
def arEnvelope {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ :=
  Classical.choose (exists_annulus_abs_bound A D.har.continuousOn)
def layerBound {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ := dataScale D + dataScale D / D.c
def linearOuter {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ := arEnvelope D * dataScale D / D.c
theorem dataScale_pos {A : Annulus2D} (D : AnnulusBalancedData A) : 0 < dataScale D := by
  unfold dataScale
  linarith [D.hM]

theorem arEnvelope_nonneg {A : Annulus2D} (D : AnnulusBalancedData A) : 0 ≤ arEnvelope D :=
  (Classical.choose_spec (exists_annulus_abs_bound A D.har.continuousOn)).1

theorem arEnvelope_bound {A : Annulus2D} (D : AnnulusBalancedData A) :
    ∀ r ∈ A.domR.closed, |D.ar r| ≤ arEnvelope D :=
  (Classical.choose_spec (exists_annulus_abs_bound A D.har.continuousOn)).2

/-- A compactly `C¹` radial drift has a canonical Lipschitz envelope. -/
def arLipschitz {A : Annulus2D} (D : AnnulusBalancedData A) : NNReal :=
  Classical.choose (D.har.exists_lipschitzOnWith (by norm_num) (convex_Icc A.r1 A.r2) isCompact_Icc)

theorem arLipschitz_spec {A : Annulus2D} (D : AnnulusBalancedData A) :
    LipschitzOnWith (arLipschitz D) D.ar A.domR.closed :=
  Classical.choose_spec (D.har.exists_lipschitzOnWith (by norm_num)
    (convex_Icc A.r1 A.r2) isCompact_Icc)

theorem ar_sub_left_bound {A : Annulus2D} (D : AnnulusBalancedData A)
    {r : ℝ} (hr : r ∈ A.domR.closed) :
    |D.ar r - D.ar A.r1| ≤ (arLipschitz D : ℝ) * (r - A.r1) := by
  have H := (arLipschitz_spec D).dist_le_mul r hr A.r1 ⟨le_rfl, A.hr12.le⟩
  change |D.ar r - D.ar A.r1| ≤ (arLipschitz D : ℝ) * |r - A.r1| at H
  calc
    _ ≤ (arLipschitz D : ℝ) * |r - A.r1| := H
    _ = (arLipschitz D : ℝ) * (r - A.r1) := by rw [abs_of_nonneg (sub_nonneg.mpr (show A.r1 ≤ r from hr.1))]

theorem ar_sub_right_bound {A : Annulus2D} (D : AnnulusBalancedData A)
    {r : ℝ} (hr : r ∈ A.domR.closed) :
    |D.ar r - D.ar A.r2| ≤ (arLipschitz D : ℝ) * (A.r2 - r) := by
  have H := (arLipschitz_spec D).dist_le_mul r hr A.r2 ⟨A.hr12.le, le_rfl⟩
  change |D.ar r - D.ar A.r2| ≤ (arLipschitz D : ℝ) * |r - A.r2| at H
  calc
    _ ≤ (arLipschitz D : ℝ) * |r - A.r2| := H
    _ = (arLipschitz D : ℝ) * (A.r2 - r) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (show r ≤ A.r2 from hr.2)), neg_sub]

def linearIn {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ :=
  (lambdaIn (D.ar A.r1) D.c / A.r1 + (arLipschitz D : ℝ)) * layerBound D
def linearOut {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ :=
  (lambdaOut (D.ar A.r2) D.c / A.r1 + (arLipschitz D : ℝ)) * layerBound D
def residualLinear {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ :=
  linearOuter D + linearIn D + linearOut D
def residualQuadratic {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ :=
  (dataScale D + dataScale D * A.r1⁻¹ + dataScale D * A.r1⁻¹ ^ 2) / D.c +
    2 * layerBound D * A.r1⁻¹ ^ 2
def errorLinear {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ := residualLinear D / D.c
def errorQuadratic {A : Annulus2D} (D : AnnulusBalancedData A) : ℝ :=
  max (residualQuadratic D / D.c)
    (2 * layerBound D * (1 / (lambdaIn (D.ar A.r1) D.c * A.domR.length) ^ 2 +
      1 / (lambdaOut (D.ar A.r2) D.c * A.domR.length) ^ 2))

theorem layerBound_pos {A : Annulus2D} (D : AnnulusBalancedData A) : 0 < layerBound D :=
  add_pos_of_pos_of_nonneg (dataScale_pos D) (div_nonneg (dataScale_pos D).le D.hc.le)

theorem linearOuter_nonneg {A : Annulus2D} (D : AnnulusBalancedData A) : 0 ≤ linearOuter D := by
  unfold linearOuter
  exact div_nonneg (mul_nonneg (arEnvelope_nonneg D) (dataScale_pos D).le) D.hc.le

theorem linearIn_nonneg {A : Annulus2D} (D : AnnulusBalancedData A) : 0 ≤ linearIn D := by
  unfold linearIn
  exact mul_nonneg (add_nonneg (div_nonneg (lambdaIn_pos D.hc).le A.hr1.le)
    (by positivity)) (layerBound_pos D).le

theorem linearOut_nonneg {A : Annulus2D} (D : AnnulusBalancedData A) : 0 ≤ linearOut D := by
  unfold linearOut
  exact mul_nonneg (add_nonneg (div_nonneg (lambdaOut_pos D.hc).le A.hr1.le)
    (by positivity)) (layerBound_pos D).le

theorem errorLinear_nonneg {A : Annulus2D} (D : AnnulusBalancedData A) : 0 ≤ errorLinear D :=
  div_nonneg (add_nonneg (add_nonneg (linearOuter_nonneg D) (linearIn_nonneg D))
    (linearOut_nonneg D)) D.hc.le

theorem errorQuadratic_pos {A : Annulus2D} (D : AnnulusBalancedData A) : 0 < errorQuadratic D := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have hL : 0 < A.domR.length := sub_pos.mpr A.hr12
  exact mul_pos (mul_pos (by norm_num) (layerBound_pos D))
    (add_pos (div_pos zero_lt_one (pow_pos (mul_pos (lambdaIn_pos D.hc) hL) 2))
      (div_pos zero_lt_one (pow_pos (mul_pos (lambdaOut_pos D.hc) hL) 2)))

theorem layer_amplitude_bound {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) :
    |layerA D θ| ≤ layerBound D ∧ |layerB D θ| ≤ layerBound D := by
  have h0 : |D.f A.r1 θ / D.c| ≤ dataScale D / D.c := by
    rw [abs_div, abs_of_pos D.hc]
    exact div_le_div_of_nonneg_right ((D.fB A.r1 ⟨le_rfl, A.hr12.le⟩ θ).trans
      (by unfold dataScale; linarith)) D.hc.le
  have h1 : |D.f A.r2 θ / D.c| ≤ dataScale D / D.c := by
    rw [abs_div, abs_of_pos D.hc]
    exact div_le_div_of_nonneg_right ((D.fB A.r2 ⟨A.hr12.le, le_rfl⟩ θ).trans
      (by unfold dataScale; linarith)) D.hc.le
  constructor
  · exact (abs_sub _ _).trans (add_le_add ((D.gInB θ).trans (by unfold dataScale; linarith)) h0)
  · exact (abs_sub _ _).trans (add_le_add ((D.gOutB θ).trans (by unfold dataScale; linarith)) h1)

theorem layer_second_bound {A : Annulus2D} (D : AnnulusBalancedData A) (θ : ℝ) :
    |layerA2 D θ| ≤ layerBound D ∧ |layerB2 D θ| ≤ layerBound D := by
  have h0 : |D.fθθ A.r1 θ / D.c| ≤ dataScale D / D.c := by
    rw [abs_div, abs_of_pos D.hc]
    exact div_le_div_of_nonneg_right ((D.fθθB A.r1 ⟨le_rfl, A.hr12.le⟩ θ).trans
      (by unfold dataScale; linarith)) D.hc.le
  have h1 : |D.fθθ A.r2 θ / D.c| ≤ dataScale D / D.c := by
    rw [abs_div, abs_of_pos D.hc]
    exact div_le_div_of_nonneg_right ((D.fθθB A.r2 ⟨A.hr12.le, le_rfl⟩ θ).trans
      (by unfold dataScale; linarith)) D.hc.le
  exact ⟨(abs_sub _ _).trans (add_le_add ((D.gInθθB θ).trans (by unfold dataScale; linarith)) h0),
    (abs_sub _ _).trans (add_le_add ((D.gOutθθB θ).trans (by unfold dataScale; linarith)) h1)⟩

theorem balanced_boundary_budget {A : Annulus2D} (D : AnnulusBalancedData A)
    {ε : ℝ} (he : 0 < ε) (θ : ℝ) :
    |balancedComposite D ε A.r1 θ - D.gIn θ| ≤ errorQuadratic D * ε ^ 2 ∧
      |balancedComposite D ε A.r2 θ - D.gOut θ| ≤ errorQuadratic D * ε ^ 2 := by
  rw [(balanced_traces D ε θ).1, (balanced_traces D ε θ).2]
  have hL : |layerA D θ * layerEL A (D.ar A.r1) D.c ε A.r2| ≤ errorQuadratic D * ε ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ layerBound D * (2 * ε ^ 2 / (lambdaIn (D.ar A.r1) D.c * A.domR.length) ^ 2) :=
        mul_le_mul (layer_amplitude_bound D θ).1 (layerEL_tail A he D.hc) (abs_nonneg _)
          ((abs_nonneg _).trans (layer_amplitude_bound D θ).1)
      _ = (2 * layerBound D * (1 / (lambdaIn (D.ar A.r1) D.c * A.domR.length) ^ 2)) * ε ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
        exact (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (div_nonneg zero_le_one (sq_nonneg _)))
          (mul_nonneg (by norm_num) (layerBound_pos D).le)).trans (le_max_right _ _)
  have hR : |layerB D θ * layerER A (D.ar A.r2) D.c ε A.r1| ≤ errorQuadratic D * ε ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ layerBound D * (2 * ε ^ 2 / (lambdaOut (D.ar A.r2) D.c * A.domR.length) ^ 2) :=
        mul_le_mul (layer_amplitude_bound D θ).2 (layerER_tail A he D.hc) (abs_nonneg _)
          ((abs_nonneg _).trans (layer_amplitude_bound D θ).2)
      _ = (2 * layerBound D * (1 / (lambdaOut (D.ar A.r2) D.c * A.domR.length) ^ 2)) * ε ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
        exact (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (div_nonneg zero_le_one (sq_nonneg _)))
          (mul_nonneg (by norm_num) (layerBound_pos D).le)).trans (le_max_right _ _)
  exact ⟨hR, hL⟩

/-- Exact residual budget with separate curvature, variable-drift, angular, and outer parts. -/
theorem balanced_residual_budget {A : Annulus2D} (D : AnnulusBalancedData A)
    {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    |(balancedProblem D he).residualOn (balancedJet D ε).toInteriorJet2D r θ| ≤
      D.c * (errorLinear D * ε + errorQuadratic D * ε ^ 2) := by
  have hr0 : 0 < r := A.hr1.trans_le hr.1
  have hQ := arEnvelope_nonneg D
  have hfr : |D.fr r θ| ≤ dataScale D := (D.frB r hr θ).trans (by unfold dataScale; linarith)
  have hfrr : |D.frr r θ| ≤ dataScale D := (D.frrB r hr θ).trans (by unfold dataScale; linarith)
  have hfθθ : |D.fθθ r θ| ≤ dataScale D := (D.fθθB r hr θ).trans (by unfold dataScale; linarith)
  have hcurv : r⁻¹ ^ 2 ≤ A.r1⁻¹ ^ 2 := (annulus_curvature_term_bound A hr).2.2
  have hdrift : |D.ar A.r1 - D.ar r| ≤ 2 * arEnvelope D := by
    calc
      _ ≤ |D.ar A.r1| + |D.ar r| := abs_sub _ _
      _ ≤ arEnvelope D + arEnvelope D := add_le_add
        (arEnvelope_bound D A.r1 ⟨le_rfl, A.hr12.le⟩) (arEnvelope_bound D r hr)
      _ = 2 * arEnvelope D := by ring
  have hdrift2 : |D.ar r - D.ar A.r2| ≤ 2 * arEnvelope D := by
    calc
      _ ≤ |D.ar r| + |D.ar A.r2| := abs_sub _ _
      _ ≤ arEnvelope D + arEnvelope D := add_le_add
        (arEnvelope_bound D r hr) (arEnvelope_bound D A.r2 ⟨A.hr12.le, le_rfl⟩)
      _ = 2 * arEnvelope D := by ring
  have hout : |ε * D.ar r * D.fr r θ / D.c| ≤ ε * linearOuter D := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos he, abs_of_pos D.hc]
    have h := mul_le_mul (arEnvelope_bound D r hr) hfr (abs_nonneg _) (arEnvelope_nonneg D)
    calc
      _ = ε * (|D.ar r| * |D.fr r θ| / D.c) := by ring
      _ ≤ ε * (arEnvelope D * dataScale D / D.c) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h D.hc.le) he.le
      _ = ε * linearOuter D := by unfold linearOuter; ring
  have hin : |(lambdaIn (D.ar A.r1) D.c * (D.ar A.r1 - D.ar r) +
      ε * (lambdaIn (D.ar A.r1) D.c / r)) *
      (layerA D θ * layerEL A (D.ar A.r1) D.c ε r)| ≤ ε * linearIn D := by
    have hd : |D.ar A.r1 - D.ar r| ≤ (arLipschitz D : ℝ) * (r - A.r1) := by
      simpa only [abs_sub_comm] using ar_sub_left_bound D hr
    have hvar : |lambdaIn (D.ar A.r1) D.c * (D.ar A.r1 - D.ar r) *
        (layerA D θ * layerEL A (D.ar A.r1) D.c ε r)| ≤
        ε * ((arLipschitz D : ℝ) * layerBound D) := by
      exact layerEL_variable_budget A he D.hc hr.1
        (by exact_mod_cast (arLipschitz D).2) (layerBound_pos D).le hd
        (layer_amplitude_bound D θ).1
    have hRate : |lambdaIn (D.ar A.r1) D.c / r| ≤ lambdaIn (D.ar A.r1) D.c / A.r1 := by
      rw [abs_div, abs_of_pos hr0, abs_of_pos (lambdaIn_pos D.hc)]
      exact (div_le_div_iff₀ hr0 A.hr1).2
        (mul_le_mul_of_nonneg_left hr.1 (lambdaIn_pos D.hc).le)
    have hlayer : |layerA D θ * layerEL A (D.ar A.r1) D.c ε r| ≤ layerBound D := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (layerEL_bound_of he D.hc hr.1)).trans
        (layer_amplitude_bound D θ).1
    have hcurv : |ε * (lambdaIn (D.ar A.r1) D.c / r) *
        (layerA D θ * layerEL A (D.ar A.r1) D.c ε r)| ≤
        ε * (lambdaIn (D.ar A.r1) D.c / A.r1 * layerBound D) := by
      rw [abs_mul, abs_mul, abs_of_pos he]
      have H := mul_le_mul hRate hlayer (abs_nonneg _)
        (div_nonneg (lambdaIn_pos D.hc).le A.hr1.le)
      simpa only [mul_assoc, abs_neg] using mul_le_mul_of_nonneg_left H he.le
    rw [add_mul]
    calc
      _ ≤ |lambdaIn (D.ar A.r1) D.c * (D.ar A.r1 - D.ar r) *
          (layerA D θ * layerEL A (D.ar A.r1) D.c ε r)| +
          |ε * (lambdaIn (D.ar A.r1) D.c / r) *
          (layerA D θ * layerEL A (D.ar A.r1) D.c ε r)| := abs_add_le _ _
      _ ≤ _ := by unfold linearIn; linarith
  have hout2 : |(lambdaOut (D.ar A.r2) D.c * (D.ar r - D.ar A.r2) -
      ε * (lambdaOut (D.ar A.r2) D.c / r)) *
      (layerB D θ * layerER A (D.ar A.r2) D.c ε r)| ≤ ε * linearOut D := by
    have hvar : |lambdaOut (D.ar A.r2) D.c * (D.ar r - D.ar A.r2) *
        (layerB D θ * layerER A (D.ar A.r2) D.c ε r)| ≤
        ε * ((arLipschitz D : ℝ) * layerBound D) := by
      exact layerER_variable_budget A he D.hc hr.2
        (by exact_mod_cast (arLipschitz D).2) (layerBound_pos D).le
        (ar_sub_right_bound D hr) (layer_amplitude_bound D θ).2
    have hRate : |lambdaOut (D.ar A.r2) D.c / r| ≤ lambdaOut (D.ar A.r2) D.c / A.r1 := by
      rw [abs_div, abs_of_pos (lambdaOut_pos D.hc), abs_of_pos hr0]
      exact (div_le_div_iff₀ hr0 A.hr1).2
        (mul_le_mul_of_nonneg_left hr.1 (lambdaOut_pos D.hc).le)
    have hlayer : |layerB D θ * layerER A (D.ar A.r2) D.c ε r| ≤ layerBound D := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (layerER_bound he D.hc hr.2)).trans
        (layer_amplitude_bound D θ).2
    have hcurv : |ε * (lambdaOut (D.ar A.r2) D.c / r) *
        (layerB D θ * layerER A (D.ar A.r2) D.c ε r)| ≤
        ε * (lambdaOut (D.ar A.r2) D.c / A.r1 * layerBound D) := by
      have H : |ε * (lambdaOut (D.ar A.r2) D.c / r) *
          (layerB D θ * layerER A (D.ar A.r2) D.c ε r)| ≤
          ε * (lambdaOut (D.ar A.r2) D.c / A.r1 * layerBound D) := by
        rw [abs_mul, abs_mul, abs_of_pos he]
        have H := mul_le_mul hRate hlayer (abs_nonneg _)
          (div_nonneg (lambdaOut_pos D.hc).le A.hr1.le)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H he.le
      convert H using 1
    rw [sub_mul, sub_eq_add_neg]
    exact (abs_sub _ _).trans (by unfold linearOut; linarith)
  have hquad : |ε ^ 2 * ((D.frr r θ + r⁻¹ * D.fr r θ + r⁻¹ ^ 2 * D.fθθ r θ) / D.c +
      r⁻¹ ^ 2 * layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r +
      r⁻¹ ^ 2 * layerB2 D θ * layerER A (D.ar A.r2) D.c ε r)| ≤
      D.c * (errorQuadratic D * ε ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have hinv : r⁻¹ ≤ A.r1⁻¹ := (annulus_curvature_term_bound A hr).1.2
    have hfrinv : |r⁻¹ * D.fr r θ| ≤ dataScale D * A.r1⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)]
      calc
        r⁻¹ * |D.fr r θ| ≤ A.r1⁻¹ * |D.fr r θ| :=
          mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
        _ ≤ A.r1⁻¹ * dataScale D := mul_le_mul_of_nonneg_left hfr (inv_nonneg.mpr A.hr1.le)
        _ = dataScale D * A.r1⁻¹ := by ring
    have hθinv : |r⁻¹ ^ 2 * D.fθθ r θ| ≤ dataScale D * A.r1⁻¹ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc
        r⁻¹ ^ 2 * |D.fθθ r θ| ≤ A.r1⁻¹ ^ 2 * |D.fθθ r θ| :=
          mul_le_mul_of_nonneg_right hcurv (abs_nonneg _)
        _ ≤ A.r1⁻¹ ^ 2 * dataScale D := mul_le_mul_of_nonneg_left hfθθ (sq_nonneg _)
        _ = dataScale D * A.r1⁻¹ ^ 2 := by ring
    have hnum : |D.frr r θ + r⁻¹ * D.fr r θ + r⁻¹ ^ 2 * D.fθθ r θ| ≤
        dataScale D + dataScale D * A.r1⁻¹ + dataScale D * A.r1⁻¹ ^ 2 := by
      calc
        _ ≤ |D.frr r θ| + |r⁻¹ * D.fr r θ| + |r⁻¹ ^ 2 * D.fθθ r θ| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
    have houter : |(D.frr r θ + r⁻¹ * D.fr r θ + r⁻¹ ^ 2 * D.fθθ r θ) / D.c| ≤
        (dataScale D + dataScale D * A.r1⁻¹ + dataScale D * A.r1⁻¹ ^ 2) / D.c := by
      rw [abs_div, abs_of_pos D.hc]
      exact div_le_div_of_nonneg_right hnum D.hc.le
    have hA : |r⁻¹ ^ 2 * layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r| ≤
        layerBound D * A.r1⁻¹ ^ 2 := by
      have hlayer : |layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r| ≤ layerBound D := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (layerEL_bound_of he D.hc hr.1)).trans
          (layer_second_bound D θ).1
      calc
        _ = r⁻¹ ^ 2 * |layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r| := by
          simp only [abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
          ring
        _ ≤ A.r1⁻¹ ^ 2 * |layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r| :=
          mul_le_mul_of_nonneg_right hcurv (abs_nonneg _)
        _ ≤ A.r1⁻¹ ^ 2 * layerBound D := mul_le_mul_of_nonneg_left hlayer (sq_nonneg _)
        _ = layerBound D * A.r1⁻¹ ^ 2 := by ring
    have hB : |r⁻¹ ^ 2 * layerB2 D θ * layerER A (D.ar A.r2) D.c ε r| ≤
        layerBound D * A.r1⁻¹ ^ 2 := by
      have hlayer : |layerB2 D θ * layerER A (D.ar A.r2) D.c ε r| ≤ layerBound D := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (layerER_bound he D.hc hr.2)).trans
          (layer_second_bound D θ).2
      calc
        _ = r⁻¹ ^ 2 * |layerB2 D θ * layerER A (D.ar A.r2) D.c ε r| := by
          simp only [abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
          ring
        _ ≤ A.r1⁻¹ ^ 2 * |layerB2 D θ * layerER A (D.ar A.r2) D.c ε r| :=
          mul_le_mul_of_nonneg_right hcurv (abs_nonneg _)
        _ ≤ A.r1⁻¹ ^ 2 * layerBound D := mul_le_mul_of_nonneg_left hlayer (sq_nonneg _)
        _ = layerBound D * A.r1⁻¹ ^ 2 := by ring
    have hq : |(D.frr r θ + r⁻¹ * D.fr r θ + r⁻¹ ^ 2 * D.fθθ r θ) / D.c +
        r⁻¹ ^ 2 * layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r +
        r⁻¹ ^ 2 * layerB2 D θ * layerER A (D.ar A.r2) D.c ε r| ≤ residualQuadratic D := by
      calc
        _ ≤ |(D.frr r θ + r⁻¹ * D.fr r θ + r⁻¹ ^ 2 * D.fθθ r θ) / D.c| +
            |r⁻¹ ^ 2 * layerA2 D θ * layerEL A (D.ar A.r1) D.c ε r| +
            |r⁻¹ ^ 2 * layerB2 D θ * layerER A (D.ar A.r2) D.c ε r| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by unfold residualQuadratic; linarith
    have hmax : residualQuadratic D / D.c ≤ errorQuadratic D := le_max_left _ _
    have hmax' := (div_le_iff₀ D.hc).mp hmax
    calc
      ε ^ 2 * _ ≤ ε ^ 2 * residualQuadratic D := mul_le_mul_of_nonneg_left hq (sq_nonneg ε)
      _ ≤ ε ^ 2 * (D.c * errorQuadratic D) := by nlinarith [sq_nonneg ε]
      _ = D.c * (errorQuadratic D * ε ^ 2) := by ring
  rw [balanced_residual D he hr θ]
  have hlin : |ε * D.ar r * D.fr r θ / D.c +
      (lambdaIn (D.ar A.r1) D.c * (D.ar A.r1 - D.ar r) +
        ε * (lambdaIn (D.ar A.r1) D.c / r)) *
        (layerA D θ * layerEL A (D.ar A.r1) D.c ε r) +
      (lambdaOut (D.ar A.r2) D.c * (D.ar r - D.ar A.r2) -
        ε * (lambdaOut (D.ar A.r2) D.c / r)) *
        (layerB D θ * layerER A (D.ar A.r2) D.c ε r)| ≤ ε * residualLinear D := by
    calc
      _ ≤ |ε * D.ar r * D.fr r θ / D.c| +
          |(lambdaIn (D.ar A.r1) D.c * (D.ar A.r1 - D.ar r) +
            ε * (lambdaIn (D.ar A.r1) D.c / r)) *
            (layerA D θ * layerEL A (D.ar A.r1) D.c ε r)| +
          |(lambdaOut (D.ar A.r2) D.c * (D.ar r - D.ar A.r2) -
            ε * (lambdaOut (D.ar A.r2) D.c / r)) *
            (layerB D θ * layerER A (D.ar A.r2) D.c ε r)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ε * linearOuter D + ε * linearIn D + ε * linearOut D :=
        add_le_add (add_le_add hout hin) hout2
      _ = ε * residualLinear D := by unfold residualLinear; ring
  have hsplit : D.c * (errorLinear D * ε + errorQuadratic D * ε ^ 2) =
      ε * residualLinear D + D.c * (errorQuadratic D * ε ^ 2) := by
    unfold errorLinear
    field_simp [D.hc.ne']
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add hlin hquad)

/-- Conditional balanced-layer error for any classical solution. -/
theorem balanced_error {A : Annulus2D} (D : AnnulusBalancedData A) {ε : ℝ} (he : 0 < ε)
    {u : ℝ → ℝ → ℝ} {U : StripEllipticJet2D A.toStrip u}
    (hu : StripEllipticSolution (balancedProblem D he) (annulusEdge A D.gIn)
      (annulusEdge A D.gOut) U) :
    ∀ r ∈ A.domR.closed, ∀ θ, |u r θ - balancedComposite D ε r θ| ≤
      errorLinear D * ε + errorQuadratic D * ε ^ 2 := by
  apply annulus_polar_dirichlet_error_bound (A := A) (ν := ε ^ 2) (c₀ := D.c)
    (δ := errorLinear D * ε + errorQuadratic D * ε ^ 2)
    (pow_pos he 2) D.hc
    (add_nonneg (mul_nonneg (errorLinear_nonneg D) he.le)
      (mul_nonneg (errorQuadratic_pos D).le (sq_nonneg ε)))
    (fun r _ => ε * D.ar r) (fun _ _ => 0) (fun _ _ => D.c) D.f (fun _ _ _ => le_rfl) hu
    (balancedJet D ε)
  · intro r hr θ
    exact balanced_residual_budget D he (Ioo_subset_Icc_self hr) θ
  · intro θ
    exact ((balanced_boundary_budget D he θ).1).trans
      (le_add_of_nonneg_left (mul_nonneg (errorLinear_nonneg D) he.le))
  · intro θ
    exact ((balanced_boundary_budget D he θ).2).trans
      (le_add_of_nonneg_left (mul_nonneg (errorLinear_nonneg D) he.le))

/-- Single-entry balanced annulus theorem: existence, uniqueness, and exact all-positive
`K₁*ε+K₂*ε²` error from polynomially recovered data. -/
theorem annulus_balanced_allPositive {A : Annulus2D} (D : AnnulusBalancedData A)
    (P Q : PolyDecay A) (data : Recovers P.raw Q.raw D.f D.gIn D.gOut) :
    ∃ K₁ K₂ : ℝ, K₁ = errorLinear D ∧ K₂ = errorQuadratic D ∧ 0 ≤ K₁ ∧ 0 < K₂ ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (balancedProblem D he) (annulusEdge A D.gIn)
          (annulusEdge A D.gOut) (pairJet P.raw Q.raw (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε))) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D A.toStrip v),
          StripEllipticSolution (balancedProblem D he) (annulusEdge A D.gIn)
            (annulusEdge A D.gOut) J →
            ∀ r ∈ A.domR.closed, ∀ θ,
              combine P.raw Q.raw (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε)) r θ = v r θ) ∧
        (∀ r ∈ A.domR.closed, ∀ θ,
          |combine P.raw Q.raw (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε)) r θ -
            balancedComposite D ε r θ| ≤ K₁ * ε + K₂ * ε ^ 2) := by
  refine ⟨errorLinear D, errorQuadratic D, rfl, rfl,
    errorLinear_nonneg D, errorQuadratic_pos D, ?_⟩
  intro ε he
  have hu := annulus_advective_solve (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε)) data
  have huniq := fun v J hv => annulus_advective_unique (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε))
    data (v := v) (J := J) hv
  exact ⟨hu, huniq, balanced_error D he hu⟩

/-- On `0 < ε ≤ 1`, the exact hybrid bound is a uniform `O(ε)` bound. -/
theorem annulus_balanced_smallEpsilon {A : Annulus2D} (D : AnnulusBalancedData A)
    (P Q : PolyDecay A) (data : Recovers P.raw Q.raw D.f D.gIn D.gOut) :
    ∃ K : ℝ, K = errorLinear D + errorQuadratic D ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
        StripEllipticSolution (balancedProblem D he) (annulusEdge A D.gIn)
          (annulusEdge A D.gOut) (pairJet P.raw Q.raw (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε))) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D A.toStrip v),
          StripEllipticSolution (balancedProblem D he) (annulusEdge A D.gIn)
            (annulusEdge A D.gOut) J →
            ∀ r ∈ A.domR.closed, ∀ θ,
              combine P.raw Q.raw (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε)) r θ = v r θ) ∧
        (∀ r ∈ A.domR.closed, ∀ θ,
          |combine P.raw Q.raw (pow_pos he 2) D.hc ((scaledDrift_contDiffOn D ε)) r θ -
            balancedComposite D ε r θ| ≤ K * ε) := by
  refine ⟨errorLinear D + errorQuadratic D, rfl,
    add_pos_of_nonneg_of_pos (errorLinear_nonneg D) (errorQuadratic_pos D), ?_⟩
  intro ε he hε1
  obtain ⟨K₁, K₂, hK₁, hK₂, _, _, H⟩ := annulus_balanced_allPositive D P Q data
  refine ⟨(H ε he).1, (H ε he).2.1, fun r hr θ => ((H ε he).2.2 r hr θ).trans ?_⟩
  subst K₁
  subst K₂
  have hquad : errorQuadratic D * ε ^ 2 ≤ errorQuadratic D * ε := by
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_left hε2 (errorQuadratic_pos D).le
  nlinarith [mul_nonneg (errorLinear_nonneg D) he.le]

/-- Strong-advection data `-εΔu+a_r(r)*u_r+c*u=f` with a classical transport outer solution. -/
structure AnnulusStrongData (A : Annulus2D) where
  ar : ℝ → ℝ
  har : ContDiffOn ℝ 1 ar A.domR.closed
  a0 : ℝ
  ha0 : 0 < a0
  lower : ∀ r ∈ A.domR.closed, a0 ≤ ar r
  c : ℝ
  hc : 0 < c
  f : ℝ → ℝ → ℝ
  u0 : ℝ → ℝ → ℝ
  u0r : ℝ → ℝ → ℝ
  u0rr : ℝ → ℝ → ℝ
  u0θ : ℝ → ℝ → ℝ
  u0θθ : ℝ → ℝ → ℝ
  gIn : ℝ → ℝ
  gOut : ℝ → ℝ
  gOutθ : ℝ → ℝ
  gOutθθ : ℝ → ℝ
  normal : ∀ r ∈ A.domR.closed, ∀ θ,
    HasDerivAt (fun z => u0 z θ) (u0r r θ) r ∧ HasDerivAt (fun z => u0r z θ) (u0rr r θ) r
  tangent : ∀ r ∈ A.domR.closed, ∀ θ,
    HasDerivAt (u0 r) (u0θ r θ) θ ∧ HasDerivAt (u0θ r) (u0θθ r θ) θ
  right : ∀ θ, HasDerivAt gOut (gOutθ θ) θ ∧ HasDerivAt gOutθ (gOutθθ θ) θ
  transport : ∀ r ∈ A.domR.closed, ∀ θ, ar r * u0r r θ + c * u0 r θ = f r θ
  left : ∀ θ, u0 A.r1 θ = gIn θ
  continuous : ContinuousOn (fun p : ℝ × ℝ => u0 p.1 p.2) A.toStrip.closed
  periodicU : ∀ r, Periodic (u0 r) (2 * π)
  periodicOut : Periodic gOut (2 * π)
  M : ℝ
  hM : 0 ≤ M
  u0rB : ∀ r ∈ A.domR.closed, ∀ θ, |u0r r θ| ≤ M
  u0rrB : ∀ r ∈ A.domR.closed, ∀ θ, |u0rr r θ| ≤ M
  u0θθB : ∀ r ∈ A.domR.closed, ∀ θ, |u0θθ r θ| ≤ M
  mismatchB : ∀ θ, |gOut θ - u0 A.r2 θ| ≤ M
  mismatch2B : ∀ θ, |gOutθθ θ - u0θθ A.r2 θ| ≤ M

/-- Strong problem with diffusion `ε` and radial drift `a_r`. -/
def strongProblem {A : Annulus2D} (D : AnnulusStrongData A) {ε : ℝ} (he : 0 < ε) :=
  problem A he D.ar D.c D.f

/-- Outer-circle exponential with exact rate `a_r(r₂)`. -/
def outflowER (A : Annulus2D) (a ε r : ℝ) : ℝ := Real.exp (-a * (A.r2 - r) / ε)

theorem outflowER_deriv (A : Annulus2D) (a ε r : ℝ) :
    HasDerivAt (outflowER A a ε) (outflowER A a ε r * (a / ε)) r := by
  exact (((((hasDerivAt_id' r).const_sub A.r2).const_mul (-a)).div_const ε).exp).congr_deriv
    (by simp [outflowER])

theorem outflowER_bound {A : Annulus2D} {a ε r : ℝ}
    (ha : 0 < a) (he : 0 < ε) (hr : r ≤ A.r2) : |outflowER A a ε r| ≤ 1 := by
  rw [outflowER, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hr)) he.le

theorem outflowER_weight (A : Annulus2D) {a ε r : ℝ}
    (ha : 0 < a) (he : 0 < ε) (hr : r ≤ A.r2) :
    (A.r2 - r) * |outflowER A a ε r| ≤ ε / a := by
  have hx : 0 ≤ a * (A.r2 - r) / ε :=
    div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hr)) he.le
  have ht := Real.pow_div_factorial_le_exp (a * (A.r2 - r) / ε) hx 1
  norm_num [Nat.factorial] at ht
  rw [outflowER, show -a * (A.r2 - r) / ε = -(a * (A.r2 - r) / ε) by ring,
    abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_eq_one_div]
  apply (le_div_iff₀ ha).mpr
  field_simp at ht ⊢
  nlinarith

theorem outflowER_leak (A : Annulus2D) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    outflowER A a ε A.r1 ≤ 2 * ε / (a * A.domR.length) := by
  have hlen : 0 < A.domR.length := sub_pos.mpr A.hr12
  have ht := Real.pow_div_factorial_le_exp (a * A.domR.length / ε) (by positivity) 1
  norm_num [Nat.factorial] at ht
  have heq : outflowER A a ε A.r1 = Real.exp (-(a * A.domR.length / ε)) := by
    unfold outflowER Domain1D.length
    congr 1
    simp only [Annulus2D.domR]
    ring
  rw [heq, Real.exp_neg, inv_eq_one_div]
  rw [div_le_div_iff₀ (Real.exp_pos _) (mul_pos ha hlen), one_mul]
  field_simp at ht
  nlinarith

def outflowB {A : Annulus2D} (D : AnnulusStrongData A) (θ : ℝ) := D.gOut θ - D.u0 A.r2 θ
def outflowB2 {A : Annulus2D} (D : AnnulusStrongData A) (θ : ℝ) := D.gOutθθ θ - D.u0θθ A.r2 θ

def strongComposite {A : Annulus2D} (D : AnnulusStrongData A) (ε r θ : ℝ) : ℝ :=
  D.u0 r θ + outflowB D θ * outflowER A (D.ar A.r2) ε r

def strongR {A : Annulus2D} (D : AnnulusStrongData A) (ε r θ : ℝ) : ℝ :=
  D.u0r r θ + outflowB D θ * (outflowER A (D.ar A.r2) ε r * (D.ar A.r2 / ε))
def strongRR {A : Annulus2D} (D : AnnulusStrongData A) (ε r θ : ℝ) : ℝ :=
  D.u0rr r θ + (D.ar A.r2 / ε) ^ 2 * (outflowB D θ * outflowER A (D.ar A.r2) ε r)
def strongΘ {A : Annulus2D} (D : AnnulusStrongData A) (ε r θ : ℝ) : ℝ :=
  D.u0θ r θ + (D.gOutθ θ - D.u0θ A.r2 θ) * outflowER A (D.ar A.r2) ε r
def strongΘΘ {A : Annulus2D} (D : AnnulusStrongData A) (ε r θ : ℝ) : ℝ :=
  D.u0θθ r θ + outflowB2 D θ * outflowER A (D.ar A.r2) ε r

theorem outflowB_jet {A : Annulus2D} (D : AnnulusStrongData A) (θ : ℝ) :
    HasDerivAt (outflowB D) (D.gOutθ θ - D.u0θ A.r2 θ) θ ∧
      HasDerivAt (fun z => D.gOutθ z - D.u0θ A.r2 z) (outflowB2 D θ) θ := by
  exact ⟨(D.right θ).1.sub (D.tangent A.r2 ⟨A.hr12.le, le_rfl⟩ θ).1,
    (D.right θ).2.sub (D.tangent A.r2 ⟨A.hr12.le, le_rfl⟩ θ).2⟩

theorem strong_normal {A : Annulus2D} (D : AnnulusStrongData A) (ε : ℝ)
    {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (fun z => strongComposite D ε z θ) (strongR D ε r θ) r ∧
      HasDerivAt (fun z => strongR D ε z θ) (strongRR D ε r θ) r := by
  obtain ⟨hf, hf'⟩ := D.normal r hr θ
  have hl := outflowER_deriv A (D.ar A.r2) ε r
  refine ⟨(hf.add (hl.const_mul (outflowB D θ))), ?_⟩
  exact (hf'.add ((hl.mul_const (D.ar A.r2 / ε)).const_mul (outflowB D θ))).congr_deriv (by
    unfold strongRR
    ring)

theorem strong_tangent {A : Annulus2D} (D : AnnulusStrongData A) (ε : ℝ)
    {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (strongComposite D ε r) (strongΘ D ε r θ) θ ∧
      HasDerivAt (strongΘ D ε r) (strongΘΘ D ε r θ) θ := by
  obtain ⟨hf, hf'⟩ := D.tangent r hr θ
  obtain ⟨hl, hl'⟩ := outflowB_jet D θ
  exact ⟨hf.add (hl.mul_const (outflowER A (D.ar A.r2) ε r)),
    hf'.add (hl'.mul_const (outflowER A (D.ar A.r2) ε r))⟩

theorem strong_continuous {A : Annulus2D} (D : AnnulusStrongData A) (ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => strongComposite D ε p.1 p.2) A.toStrip.closed := by
  have hgR : Continuous D.gOut := continuous_iff_continuousAt.mpr fun θ => (D.right θ).1.continuousAt
  have hu1 : Continuous (fun θ => D.u0 A.r2 θ) := D.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨A.hr12.le, le_rfl⟩, mem_univ _⟩)
  have hE : Continuous (fun p : ℝ × ℝ => outflowER A (D.ar A.r2) ε p.1) := by
    unfold outflowER
    fun_prop
  exact D.continuous.add (((hgR.sub hu1).comp continuous_snd).mul hE).continuousOn

theorem strong_periodic {A : Annulus2D} (D : AnnulusStrongData A) (ε r : ℝ) :
    Periodic (strongComposite D ε r) A.toStrip.periodY := by
  intro θ
  change strongComposite D ε r (θ + 2 * π) = strongComposite D ε r θ
  simp only [strongComposite, outflowB]
  rw [D.periodicU r θ, D.periodicU A.r2 θ, D.periodicOut θ]

def strongJet {A : Annulus2D} (D : AnnulusStrongData A) (ε : ℝ) :
    StripEllipticJet2D A.toStrip (strongComposite D ε) where
  ux := strongR D ε
  uxx := strongRR D ε
  uy := strongΘ D ε
  uyy := strongΘΘ D ε
  dx _ θ h := (strong_normal D ε (Ioo_subset_Icc_self h.1) θ).1
  dxx _ θ h := (strong_normal D ε (Ioo_subset_Icc_self h.1) θ).2
  dy _ θ h := (strong_tangent D ε (Ioo_subset_Icc_self h.1) θ).1
  dyy _ θ h := (strong_tangent D ε (Ioo_subset_Icc_self h.1) θ).2
  left θ := (strong_normal D ε (r := A.r1) ⟨le_rfl, A.hr12.le⟩ θ).1.hasDerivWithinAt
  right θ := (strong_normal D ε (r := A.r2) ⟨A.hr12.le, le_rfl⟩ θ).1.hasDerivWithinAt
  continuousOn := strong_continuous D ε
  periodicY r _ := strong_periodic D ε r

/-- Exact strong-composite residual, including curvature and the variable-drift weighted term. -/
theorem strongComposite_residual {A : Annulus2D} (D : AnnulusStrongData A) {ε : ℝ}
    (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    (strongProblem D he).residualOn (strongJet D ε).toInteriorJet2D r θ =
      -ε * (D.u0rr r θ + r⁻¹ * D.u0r r θ + r⁻¹ ^ 2 * D.u0θθ r θ +
        r⁻¹ ^ 2 * outflowB2 D θ * outflowER A (D.ar A.r2) ε r) +
      (D.ar A.r2 * (D.ar r - D.ar A.r2) / ε + D.c - D.ar A.r2 / r) *
        (outflowB D θ * outflowER A (D.ar A.r2) ε r) := by
  have hr0 : 0 < r := A.hr1.trans_le hr.1
  simp only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, strongProblem,
    problem, annulusProblem, strongJet, strongComposite, strongR, strongRR, strongΘΘ, outflowB2]
  rw [← D.transport r hr θ]
  field_simp [he.ne', hr0.ne']
  ring

/-- Compact `C¹` Lipschitz constant for strong variable drift. -/
def strongLipschitz {A : Annulus2D} (D : AnnulusStrongData A) : NNReal :=
  Classical.choose (D.har.exists_lipschitzOnWith (by norm_num) (convex_Icc A.r1 A.r2) isCompact_Icc)

theorem strongLipschitz_spec {A : Annulus2D} (D : AnnulusStrongData A) :
    LipschitzOnWith (strongLipschitz D) D.ar A.domR.closed :=
  Classical.choose_spec (D.har.exists_lipschitzOnWith (by norm_num)
    (convex_Icc A.r1 A.r2) isCompact_Icc)

theorem strong_ar_sub_right {A : Annulus2D} (D : AnnulusStrongData A)
    {r : ℝ} (hr : r ∈ A.domR.closed) :
    |D.ar r - D.ar A.r2| ≤ (strongLipschitz D : ℝ) * (A.r2 - r) := by
  have H := (strongLipschitz_spec D).dist_le_mul r hr A.r2 ⟨A.hr12.le, le_rfl⟩
  change |D.ar r - D.ar A.r2| ≤ (strongLipschitz D : ℝ) * |r - A.r2| at H
  calc
    _ ≤ (strongLipschitz D : ℝ) * |r - A.r2| := H
    _ = (strongLipschitz D : ℝ) * (A.r2 - r) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (show r ≤ A.r2 from hr.2)), neg_sub]

/-- A rate below both the drift floor and `c*r₁`; this makes the barrier coercive for all `ε>0`. -/
def strongGamma {A : Annulus2D} (D : AnnulusStrongData A) : ℝ :=
  min D.a0 (D.c * A.r1) / 2

theorem strongGamma_pos {A : Annulus2D} (D : AnnulusStrongData A) : 0 < strongGamma D := by
  unfold strongGamma
  exact half_pos (lt_min D.ha0 (mul_pos D.hc A.hr1))

theorem strongGamma_le_a0 {A : Annulus2D} (D : AnnulusStrongData A) : strongGamma D ≤ D.a0 := by
  have h := min_le_left D.a0 (D.c * A.r1)
  unfold strongGamma
  linarith [D.ha0]

theorem strongGamma_le_a2 {A : Annulus2D} (D : AnnulusStrongData A) : strongGamma D ≤ D.ar A.r2 :=
  (strongGamma_le_a0 D).trans (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)

theorem strongGamma_lt_cr1 {A : Annulus2D} (D : AnnulusStrongData A) : strongGamma D < D.c * A.r1 := by
  have h := min_le_right D.a0 (D.c * A.r1)
  have hp := mul_pos D.hc A.hr1
  unfold strongGamma
  linarith

theorem strongGamma_lt_ar {A : Annulus2D} (D : AnnulusStrongData A) :
    ∀ r ∈ A.domR.closed, strongGamma D < D.ar r := by
  intro r hr
  have hmin : min D.a0 (D.c * A.r1) ≤ D.ar r :=
    (min_le_left _ _).trans (D.lower r hr)
  have hp : 0 < min D.a0 (D.c * A.r1) := lt_min D.ha0 (mul_pos D.hc A.hr1)
  unfold strongGamma
  linarith

theorem outflowER_le_strongGamma {A : Annulus2D} (D : AnnulusStrongData A)
    {ε r : ℝ} (he : 0 < ε) (hr : r ≤ A.r2) :
    outflowER A (D.ar A.r2) ε r ≤ outflowER A (strongGamma D) ε r := by
  apply Real.exp_le_exp.mpr
  have hnon : 0 ≤ (D.ar A.r2 - strongGamma D) * (A.r2 - r) :=
    mul_nonneg (sub_nonneg.mpr (strongGamma_le_a2 D)) (sub_nonneg.mpr hr)
  have hdiv : 0 ≤ ((D.ar A.r2 - strongGamma D) * (A.r2 - r)) / ε := div_nonneg hnon he.le
  rw [show -D.ar A.r2 * (A.r2 - r) / ε =
    -(strongGamma D * (A.r2 - r) / ε) - ((D.ar A.r2 - strongGamma D) * (A.r2 - r)) / ε by ring]
  rw [show -strongGamma D * (A.r2 - r) / ε = -(strongGamma D * (A.r2 - r) / ε) by ring]
  linarith

/-- Full-rate outflow is dominated by the slower barrier with an explicit constant. -/
theorem outflow_exp_ratio_bound (A : Annulus2D) {a g ε r : ℝ}
    (hg : 0 < g) (hga : g < a) (he : 0 < ε) (hr : r ≤ A.r2) :
    a * ((A.r2 - r) / ε) * outflowER A a ε r ≤
      (a / (a - g)) * outflowER A g ε r := by
  have hd : 0 < a - g := sub_pos.mpr hga
  have hx : 0 ≤ (a - g) * (A.r2 - r) / ε :=
    div_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hr)) he.le
  have ht := Real.pow_div_factorial_le_exp ((a - g) * (A.r2 - r) / ε) hx 1
  norm_num [Nat.factorial] at ht
  have hsmall : (a - g) * (A.r2 - r) / ε * Real.exp (-((a - g) * (A.r2 - r) / ε)) ≤ 1 := by
    rw [Real.exp_neg, inv_eq_one_div]
    rw [mul_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith
  calc
    a * ((A.r2 - r) / ε) * outflowER A a ε r =
        (a / (a - g)) * outflowER A g ε r *
          ((a - g) * (A.r2 - r) / ε * Real.exp (-((a - g) * (A.r2 - r) / ε))) := by
      have hexp : outflowER A g ε r * Real.exp (-((a - g) * (A.r2 - r) / ε)) =
          outflowER A a ε r := by
        unfold outflowER
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hexp]
      field_simp [hd.ne', he.ne']
    _ ≤ (a / (a - g)) * outflowER A g ε r * 1 := by
      apply mul_le_mul_of_nonneg_left hsmall
      have ha : 0 < a := hg.trans hga
      exact mul_nonneg (div_nonneg ha.le hd.le) (Real.exp_pos _).le
    _ = (a / (a - g)) * outflowER A g ε r := by ring

/-- The conversion constant from full-rate to `γ`-rate domination. -/
def strongVarFactor {A : Annulus2D} (D : AnnulusStrongData A) : ℝ :=
  D.ar A.r2 / (D.ar A.r2 - strongGamma D)

theorem strongVarFactor_pos {A : Annulus2D} (D : AnnulusStrongData A) : 0 < strongVarFactor D := by
  have ha2 : 0 < D.ar A.r2 := D.ha0.trans_le (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)
  have hg : strongGamma D < D.ar A.r2 := strongGamma_lt_ar D A.r2 ⟨A.hr12.le, le_rfl⟩
  exact div_pos ha2 (sub_pos.mpr hg)

/-- Uniform variable-drift estimate for the full-rate outflow layer. -/
theorem strong_variable_budget {A : Annulus2D} (D : AnnulusStrongData A)
    {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    |D.ar A.r2 * (D.ar r - D.ar A.r2) / ε *
      (outflowB D θ * outflowER A (D.ar A.r2) ε r)| ≤
      ((strongLipschitz D : ℝ) * strongVarFactor D * (D.M + 1)) *
        outflowER A (strongGamma D) ε r := by
  have ha2 : 0 < D.ar A.r2 := D.ha0.trans_le (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)
  have hg : strongGamma D < D.ar A.r2 := strongGamma_lt_ar D A.r2 ⟨A.hr12.le, le_rfl⟩
  have hdom := outflow_exp_ratio_bound A (strongGamma_pos D) hg he hr.2
  have hd := strong_ar_sub_right D hr
  have hB : |outflowB D θ| ≤ D.M + 1 := (D.mismatchB θ).trans (by linarith)
  have hK : 0 ≤ (strongLipschitz D : ℝ) := by exact_mod_cast (strongLipschitz D).2
  have hS : 0 ≤ D.M + 1 := by linarith [D.hM]
  have hq : 0 ≤ D.ar A.r2 * ((A.r2 - r) / ε) * outflowER A (D.ar A.r2) ε r := by
    exact mul_nonneg (mul_nonneg ha2.le (div_nonneg (sub_nonneg.mpr hr.2) he.le))
      (Real.exp_pos _).le
  calc
    |D.ar A.r2 * (D.ar r - D.ar A.r2) / ε *
        (outflowB D θ * outflowER A (D.ar A.r2) ε r)| =
        |D.ar r - D.ar A.r2| * |outflowB D θ| *
          (D.ar A.r2 / ε * outflowER A (D.ar A.r2) ε r) := by
      simp only [abs_mul, abs_div, abs_of_pos he, abs_of_pos ha2]
      rw [show |outflowER A (D.ar A.r2) ε r| = outflowER A (D.ar A.r2) ε r from
        abs_of_pos (Real.exp_pos _)]
      ring
    _ ≤ ((strongLipschitz D : ℝ) *
          (D.ar A.r2 * ((A.r2 - r) / ε) * outflowER A (D.ar A.r2) ε r)) * (D.M + 1) := by
      have h1 : |D.ar r - D.ar A.r2| * |outflowB D θ| ≤
          ((strongLipschitz D : ℝ) * (A.r2 - r)) * |outflowB D θ| :=
        mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      calc
        _ = (D.ar A.r2 / ε * outflowER A (D.ar A.r2) ε r) *
            (|D.ar r - D.ar A.r2| * |outflowB D θ|) := by ring
        _ ≤ (D.ar A.r2 / ε * outflowER A (D.ar A.r2) ε r) *
            (((strongLipschitz D : ℝ) * (A.r2 - r)) * |outflowB D θ|) :=
          mul_le_mul_of_nonneg_left h1
            (mul_nonneg (div_nonneg ha2.le he.le) (Real.exp_pos _).le)
        _ = ((strongLipschitz D : ℝ) *
            (D.ar A.r2 * ((A.r2 - r) / ε) * outflowER A (D.ar A.r2) ε r)) * |outflowB D θ| := by ring
        _ ≤ ((strongLipschitz D : ℝ) *
            (D.ar A.r2 * ((A.r2 - r) / ε) * outflowER A (D.ar A.r2) ε r)) * (D.M + 1) :=
          mul_le_mul_of_nonneg_left hB (mul_nonneg hK hq)
    _ ≤ ((strongLipschitz D : ℝ) * (D.M + 1)) *
        ((D.ar A.r2 / (D.ar A.r2 - strongGamma D)) * outflowER A (strongGamma D) ε r) := by
      have H := mul_le_mul_of_nonneg_left hdom (mul_nonneg hK hS)
      convert H using 1
      ring
    _ = ((strongLipschitz D : ℝ) * strongVarFactor D * (D.M + 1)) *
        outflowER A (strongGamma D) ε r := by
      unfold strongVarFactor
      ring

/-- The `ε`-scaled exponential barrier and its exact radial jet. -/
def strongBarrier {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ r : ℝ) : ℝ :=
  ε * M₀ + ε * M₁ * outflowER A (strongGamma D) ε r
def strongBarrierR {A : Annulus2D} (D : AnnulusStrongData A) (ε M₁ r : ℝ) : ℝ :=
  ε * M₁ * (outflowER A (strongGamma D) ε r * (strongGamma D / ε))
def strongBarrierRR {A : Annulus2D} (D : AnnulusStrongData A) (ε M₁ r : ℝ) : ℝ :=
  ε * M₁ * ((strongGamma D / ε) ^ 2 * outflowER A (strongGamma D) ε r)

theorem strongBarrier_normal {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ r : ℝ) :
    HasDerivAt (strongBarrier D ε M₀ M₁) (strongBarrierR D ε M₁ r) r ∧
      HasDerivAt (strongBarrierR D ε M₁) (strongBarrierRR D ε M₁ r) r := by
  have h := outflowER_deriv A (strongGamma D) ε r
  exact ⟨((h.const_mul (ε * M₁)).const_add (ε * M₀)),
    (h.mul_const (strongGamma D / ε)).const_mul (ε * M₁) |>.congr_deriv (by
      unfold strongBarrierRR
      ring)⟩

def strongCandidate {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ s r θ : ℝ) : ℝ :=
  strongComposite D ε r θ + s * strongBarrier D ε M₀ M₁ r
def strongCandidateR {A : Annulus2D} (D : AnnulusStrongData A) (ε _M₀ M₁ s r θ : ℝ) : ℝ :=
  strongR D ε r θ + s * strongBarrierR D ε M₁ r
def strongCandidateRR {A : Annulus2D} (D : AnnulusStrongData A) (ε _M₀ M₁ s r θ : ℝ) : ℝ :=
  strongRR D ε r θ + s * strongBarrierRR D ε M₁ r

theorem strongCandidate_normal {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ s : ℝ)
    {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (fun z => strongCandidate D ε M₀ M₁ s z θ) (strongCandidateR D ε M₀ M₁ s r θ) r ∧
      HasDerivAt (fun z => strongCandidateR D ε M₀ M₁ s z θ)
        (strongCandidateRR D ε M₀ M₁ s r θ) r := by
  obtain ⟨h, h'⟩ := strong_normal D ε hr θ
  obtain ⟨b, b'⟩ := strongBarrier_normal D ε M₀ M₁ r
  exact ⟨h.add (b.const_mul s), h'.add (b'.const_mul s)⟩

theorem strongCandidate_tangent {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ s : ℝ)
    {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (strongCandidate D ε M₀ M₁ s r) (strongΘ D ε r θ) θ ∧
      HasDerivAt (strongΘ D ε r) (strongΘΘ D ε r θ) θ := by
  exact ⟨(strong_tangent D ε hr θ).1.add_const (s * strongBarrier D ε M₀ M₁ r),
    (strong_tangent D ε hr θ).2⟩

theorem strongCandidate_continuous {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ s : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => strongCandidate D ε M₀ M₁ s p.1 p.2) A.toStrip.closed := by
  have hB : Continuous (fun p : ℝ × ℝ => strongBarrier D ε M₀ M₁ p.1) := by
    unfold strongBarrier outflowER
    fun_prop
  exact (strong_continuous D ε).add (hB.continuousOn.const_mul s)

theorem strongCandidate_periodic {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ s r : ℝ) :
    Periodic (strongCandidate D ε M₀ M₁ s r) A.toStrip.periodY := by
  intro θ
  exact congrArg (· + s * strongBarrier D ε M₀ M₁ r) (strong_periodic D ε r θ)

def strongCandidateJet {A : Annulus2D} (D : AnnulusStrongData A) (ε M₀ M₁ s : ℝ) :
    StripEllipticJet2D A.toStrip (strongCandidate D ε M₀ M₁ s) where
  ux := strongCandidateR D ε M₀ M₁ s
  uxx := strongCandidateRR D ε M₀ M₁ s
  uy := strongΘ D ε
  uyy := strongΘΘ D ε
  dx _ θ h := (strongCandidate_normal D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) θ).1
  dxx _ θ h := (strongCandidate_normal D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) θ).2
  dy _ θ h := (strongCandidate_tangent D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) θ).1
  dyy _ θ h := (strongCandidate_tangent D ε M₀ M₁ s (Ioo_subset_Icc_self h.1) θ).2
  left θ := (strongCandidate_normal D ε M₀ M₁ s (r := A.r1) ⟨le_rfl, A.hr12.le⟩ θ).1.hasDerivWithinAt
  right θ := (strongCandidate_normal D ε M₀ M₁ s (r := A.r2) ⟨A.hr12.le, le_rfl⟩ θ).1.hasDerivWithinAt
  continuousOn := strongCandidate_continuous D ε M₀ M₁ s
  periodicY r _ := strongCandidate_periodic D ε M₀ M₁ s r

theorem strongCandidate_residual {A : Annulus2D} (D : AnnulusStrongData A) {ε : ℝ}
    (he : 0 < ε) (M₀ M₁ s : ℝ) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    (strongProblem D he).residualOn (strongCandidateJet D ε M₀ M₁ s).toInteriorJet2D r θ =
      ((-ε * (D.u0rr r θ + r⁻¹ * D.u0r r θ + r⁻¹ ^ 2 * D.u0θθ r θ +
          r⁻¹ ^ 2 * outflowB2 D θ * outflowER A (D.ar A.r2) ε r) +
        (D.ar A.r2 * (D.ar r - D.ar A.r2) / ε + D.c - D.ar A.r2 / r) *
          (outflowB D θ * outflowER A (D.ar A.r2) ε r)) +
        s * (ε * D.c * M₀ + M₁ * (strongGamma D * (D.ar r - strongGamma D) +
          ε * (D.c - strongGamma D / r)) * outflowER A (strongGamma D) ε r)) := by
  simp only [Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual, strongProblem,
    problem, annulusProblem, strongCandidateJet, strongCandidate, strongCandidateR,
    strongCandidateRR, strongR, strongRR, strongBarrier, strongBarrierR, strongBarrierRR,
    strongComposite, outflowB, outflowB2, strongΘΘ]
  rw [← D.transport r hr θ]
  have hr0 : 0 < r := A.hr1.trans_le hr.1
  field_simp [he.ne', hr0.ne']
  ring

def strongScale {A : Annulus2D} (D : AnnulusStrongData A) : ℝ := D.M + 1
def strongOuterBudget {A : Annulus2D} (D : AnnulusStrongData A) : ℝ :=
  strongScale D + strongScale D * A.r1⁻¹ + 2 * strongScale D * A.r1⁻¹ ^ 2 + 1
def strongLayerBudget {A : Annulus2D} (D : AnnulusStrongData A) : ℝ :=
  ((strongLipschitz D : ℝ) * strongVarFactor D + D.c + D.ar A.r2 / A.r1) * strongScale D
def strongM0 {A : Annulus2D} (D : AnnulusStrongData A) : ℝ :=
  strongOuterBudget D / D.c + 2 * strongScale D / (D.ar A.r2 * A.domR.length) + 1
def strongM1 {A : Annulus2D} (D : AnnulusStrongData A) : ℝ :=
  strongLayerBudget D / (strongGamma D * (D.a0 - strongGamma D)) + 1

theorem strongGamma_lt_a0 {A : Annulus2D} (D : AnnulusStrongData A) : strongGamma D < D.a0 := by
  have h := min_le_left D.a0 (D.c * A.r1)
  have hp : 0 < min D.a0 (D.c * A.r1) := lt_min D.ha0 (mul_pos D.hc A.hr1)
  unfold strongGamma
  linarith

theorem strongScale_pos {A : Annulus2D} (D : AnnulusStrongData A) : 0 < strongScale D := by
  unfold strongScale
  linarith [D.hM]

theorem strongOuterBudget_pos {A : Annulus2D} (D : AnnulusStrongData A) : 0 < strongOuterBudget D := by
  have h1 := strongScale_pos D
  have h2 : 0 ≤ A.r1⁻¹ := inv_nonneg.mpr A.hr1.le
  unfold strongOuterBudget
  positivity

theorem strongLayerBudget_nonneg {A : Annulus2D} (D : AnnulusStrongData A) :
    0 ≤ strongLayerBudget D := by
  have hK : 0 ≤ (strongLipschitz D : ℝ) := by exact_mod_cast (strongLipschitz D).2
  have ha2 : 0 < D.ar A.r2 := D.ha0.trans_le (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)
  have hvar := strongVarFactor_pos D
  unfold strongLayerBudget
  exact mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hK hvar.le) D.hc.le)
    (div_nonneg ha2.le A.hr1.le)) (strongScale_pos D).le

theorem strongM0_pos {A : Annulus2D} (D : AnnulusStrongData A) : 0 < strongM0 D := by
  have ha2 : 0 < D.ar A.r2 := D.ha0.trans_le (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)
  have hlen : 0 < A.domR.length := sub_pos.mpr A.hr12
  have hout := strongOuterBudget_pos D
  have hs := strongScale_pos D
  unfold strongM0
  exact add_pos_of_nonneg_of_pos (add_nonneg (div_nonneg hout.le D.hc.le)
    (div_nonneg (mul_nonneg (by norm_num) hs.le) (mul_pos ha2 hlen).le)) zero_lt_one

theorem strongM1_pos {A : Annulus2D} (D : AnnulusStrongData A) : 0 < strongM1 D := by
  have hg := strongGamma_pos D
  have hga := strongGamma_lt_a0 D
  have hlayer := strongLayerBudget_nonneg D
  unfold strongM1
  positivity

/-- Composite residual bounded by a constant outer part and the slower exponential. -/
theorem strongComposite_residual_budget {A : Annulus2D} (D : AnnulusStrongData A)
    {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    |(strongProblem D he).residualOn (strongJet D ε).toInteriorJet2D r θ| ≤
      ε * strongOuterBudget D + strongLayerBudget D * outflowER A (strongGamma D) ε r := by
  have hr0 : 0 < r := A.hr1.trans_le hr.1
  have ha2 : 0 < D.ar A.r2 := D.ha0.trans_le (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)
  have hS := strongScale_pos D
  have hcurv := (annulus_curvature_term_bound A hr).2.2
  have hinv := (annulus_curvature_term_bound A hr).1.2
  have hE : outflowER A (D.ar A.r2) ε r ≤ outflowER A (strongGamma D) ε r :=
    outflowER_le_strongGamma D he hr.2
  have houter : |-ε * (D.u0rr r θ + r⁻¹ * D.u0r r θ + r⁻¹ ^ 2 * D.u0θθ r θ +
      r⁻¹ ^ 2 * outflowB2 D θ * outflowER A (D.ar A.r2) ε r)| ≤ ε * strongOuterBudget D := by
    have h1 : |D.u0rr r θ| ≤ strongScale D := (D.u0rrB r hr θ).trans (by unfold strongScale; linarith)
    have h2 : |r⁻¹ * D.u0r r θ| ≤ strongScale D * A.r1⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)]
      have h := (D.u0rB r hr θ).trans (show D.M ≤ strongScale D by unfold strongScale; linarith)
      calc
        _ ≤ A.r1⁻¹ * |D.u0r r θ| := mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
        _ ≤ A.r1⁻¹ * strongScale D := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr A.hr1.le)
        _ = strongScale D * A.r1⁻¹ := by ring
    have h3 : |r⁻¹ ^ 2 * D.u0θθ r θ| ≤ strongScale D * A.r1⁻¹ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h := (D.u0θθB r hr θ).trans (show D.M ≤ strongScale D by unfold strongScale; linarith)
      calc
        _ ≤ A.r1⁻¹ ^ 2 * |D.u0θθ r θ| := mul_le_mul_of_nonneg_right hcurv (abs_nonneg _)
        _ ≤ A.r1⁻¹ ^ 2 * strongScale D := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = strongScale D * A.r1⁻¹ ^ 2 := by ring
    have h4 : |r⁻¹ ^ 2 * outflowB2 D θ * outflowER A (D.ar A.r2) ε r| ≤
        strongScale D * A.r1⁻¹ ^ 2 := by
      have hB : |outflowB2 D θ * outflowER A (D.ar A.r2) ε r| ≤ strongScale D := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (outflowER_bound ha2 he hr.2)).trans
          ((D.mismatch2B θ).trans (by unfold strongScale; linarith))
      calc
        _ = r⁻¹ ^ 2 * |outflowB2 D θ * outflowER A (D.ar A.r2) ε r| := by
          simp only [abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
          ring
        _ ≤ A.r1⁻¹ ^ 2 * |outflowB2 D θ * outflowER A (D.ar A.r2) ε r| :=
          mul_le_mul_of_nonneg_right hcurv (abs_nonneg _)
        _ ≤ A.r1⁻¹ ^ 2 * strongScale D := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
        _ = strongScale D * A.r1⁻¹ ^ 2 := by ring
    rw [abs_mul, abs_neg, abs_of_pos he]
    have hsum : |D.u0rr r θ + r⁻¹ * D.u0r r θ + r⁻¹ ^ 2 * D.u0θθ r θ +
        r⁻¹ ^ 2 * outflowB2 D θ * outflowER A (D.ar A.r2) ε r| ≤ strongOuterBudget D := by
      calc
        _ ≤ |D.u0rr r θ| + |r⁻¹ * D.u0r r θ| + |r⁻¹ ^ 2 * D.u0θθ r θ| +
            |r⁻¹ ^ 2 * outflowB2 D θ * outflowER A (D.ar A.r2) ε r| := by
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ strongScale D + strongScale D * A.r1⁻¹ +
            2 * strongScale D * A.r1⁻¹ ^ 2 + 1 := by linarith
    exact mul_le_mul_of_nonneg_left hsum he.le
  have hvar := strong_variable_budget D he hr θ
  have hvar' : |D.ar A.r2 * (D.ar r - D.ar A.r2) / ε *
      (outflowB D θ * outflowER A (D.ar A.r2) ε r)| ≤
      ((strongLipschitz D : ℝ) * strongVarFactor D * strongScale D) *
        outflowER A (strongGamma D) ε r := by
    simpa only [strongScale] using hvar
  have hreaction : |(D.c - D.ar A.r2 / r) * (outflowB D θ * outflowER A (D.ar A.r2) ε r)| ≤
      ((D.c + D.ar A.r2 / A.r1) * strongScale D) * outflowER A (strongGamma D) ε r := by
    have hRate : |D.ar A.r2 / r| ≤ D.ar A.r2 / A.r1 := by
      rw [abs_div, abs_of_pos ha2, abs_of_pos hr0]
      exact (div_le_div_iff₀ hr0 A.hr1).2 (mul_le_mul_of_nonneg_left hr.1 ha2.le)
    have hB : |outflowB D θ| ≤ strongScale D := (D.mismatchB θ).trans (by unfold strongScale; linarith)
    have hEabs : |outflowER A (D.ar A.r2) ε r| = outflowER A (D.ar A.r2) ε r :=
      abs_of_pos (Real.exp_pos _)
    have hsum : |D.c - D.ar A.r2 / r| ≤ D.c + D.ar A.r2 / A.r1 := by
      calc
        _ ≤ |D.c| + |D.ar A.r2 / r| := abs_sub _ _
        _ = D.c + |D.ar A.r2 / r| := by rw [abs_of_pos D.hc]
        _ ≤ _ := add_le_add le_rfl hRate
    have hCoef0 : 0 ≤ D.c + D.ar A.r2 / A.r1 :=
      add_nonneg D.hc.le (div_nonneg ha2.le A.hr1.le)
    have hCoef : 0 ≤ (D.c + D.ar A.r2 / A.r1) * strongScale D := mul_nonneg hCoef0 hS.le
    have H : |D.c - D.ar A.r2 / r| * |outflowB D θ| ≤
        (D.c + D.ar A.r2 / A.r1) * strongScale D :=
      mul_le_mul hsum hB (abs_nonneg _) hCoef0
    calc
      |(D.c - D.ar A.r2 / r) * (outflowB D θ * outflowER A (D.ar A.r2) ε r)| =
          |D.c - D.ar A.r2 / r| * |outflowB D θ| * outflowER A (D.ar A.r2) ε r := by
        rw [abs_mul, abs_mul, hEabs]
        ring
      _ ≤ (D.c + D.ar A.r2 / A.r1) * strongScale D * outflowER A (D.ar A.r2) ε r :=
        mul_le_mul_of_nonneg_right H (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hCoef
  rw [strongComposite_residual D he hr θ]
  have hadd : (D.ar A.r2 * (D.ar r - D.ar A.r2) / ε + D.c - D.ar A.r2 / r) *
      (outflowB D θ * outflowER A (D.ar A.r2) ε r) =
      D.ar A.r2 * (D.ar r - D.ar A.r2) / ε * (outflowB D θ * outflowER A (D.ar A.r2) ε r) +
      (D.c - D.ar A.r2 / r) * (outflowB D θ * outflowER A (D.ar A.r2) ε r) := by ring
  have hsum : |D.ar A.r2 * (D.ar r - D.ar A.r2) / ε *
        (outflowB D θ * outflowER A (D.ar A.r2) ε r) +
      (D.c - D.ar A.r2 / r) * (outflowB D θ * outflowER A (D.ar A.r2) ε r)| ≤
      strongLayerBudget D * outflowER A (strongGamma D) ε r := by
    calc
      _ ≤ |D.ar A.r2 * (D.ar r - D.ar A.r2) / ε *
          (outflowB D θ * outflowER A (D.ar A.r2) ε r)| +
          |(D.c - D.ar A.r2 / r) * (outflowB D θ * outflowER A (D.ar A.r2) ε r)| := abs_add_le _ _
      _ ≤ ((strongLipschitz D : ℝ) * strongVarFactor D * strongScale D) *
          outflowER A (strongGamma D) ε r +
          ((D.c + D.ar A.r2 / A.r1) * strongScale D) * outflowER A (strongGamma D) ε r :=
        add_le_add hvar' hreaction
      _ = strongLayerBudget D * outflowER A (strongGamma D) ε r := by
        unfold strongLayerBudget strongScale
        ring
  rw [hadd]
  exact (abs_add_le _ _).trans (add_le_add houter hsum)

/-- The all-positive `ε` barrier residual signs. -/
theorem strongCandidate_residual_bounds {A : Annulus2D} (D : AnnulusStrongData A)
    {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    (strongProblem D he).residualOn
        (strongCandidateJet D ε (strongM0 D) (strongM1 D) (-1)).toInteriorJet2D r θ ≤ 0 ∧
      0 ≤ (strongProblem D he).residualOn
        (strongCandidateJet D ε (strongM0 D) (strongM1 D) 1).toInteriorJet2D r θ := by
  rw [strongCandidate_residual D he _ _ _ hr, strongCandidate_residual D he _ _ _ hr]
  have hR := strongComposite_residual_budget D he hr θ
  have hR1 := (abs_le.mp hR).1
  have hR2 := (abs_le.mp hR).2
  rw [strongComposite_residual D he hr θ] at hR1 hR2
  have hr0 : 0 < r := A.hr1.trans_le hr.1
  have hg := strongGamma_pos D
  have hga := strongGamma_lt_a0 D
  have harg : 0 ≤ strongGamma D * (D.ar r - strongGamma D) :=
    mul_nonneg hg.le (sub_nonneg.mpr (strongGamma_lt_ar D r hr).le)
  have hcr : 0 ≤ D.c - strongGamma D / r := by
    have hgi : strongGamma D / r < D.c := by
      have hgi : strongGamma D / r ≤ strongGamma D / A.r1 :=
        (div_le_div_iff₀ hr0 A.hr1).2 (mul_le_mul_of_nonneg_left hr.1 hg.le)
      exact hgi.trans_lt ((div_lt_iff₀ A.hr1).mpr (strongGamma_lt_cr1 D))
    linarith
  have hH : 0 < outflowER A (strongGamma D) ε r := Real.exp_pos _
  have hbase : ε * strongOuterBudget D + strongLayerBudget D * outflowER A (strongGamma D) ε r ≤
      ε * D.c * strongM0 D + strongM1 D * (strongGamma D * (D.ar r - strongGamma D) +
        ε * (D.c - strongGamma D / r)) * outflowER A (strongGamma D) ε r := by
    have hout : strongOuterBudget D ≤ D.c * strongM0 D := by
      have hm : strongOuterBudget D / D.c ≤ strongM0 D := by
        unfold strongM0
        have ha2 : 0 < D.ar A.r2 := D.ha0.trans_le (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)
        have hlen : 0 < A.domR.length := sub_pos.mpr A.hr12
        have hs := strongScale_pos D
        have hnon : 0 ≤ 2 * strongScale D / (D.ar A.r2 * A.domR.length) + 1 := by positivity
        linarith
      simpa only [mul_comm] using (div_le_iff₀ D.hc).mp hm
    have hout' : ε * strongOuterBudget D ≤ ε * D.c * strongM0 D := by
      have houtc : strongOuterBudget D ≤ D.c * strongM0 D := hout
      nlinarith [he.le]
    have hlayer : strongLayerBudget D * outflowER A (strongGamma D) ε r ≤
        strongM1 D * (strongGamma D * (D.ar r - strongGamma D) +
          ε * (D.c - strongGamma D / r)) * outflowER A (strongGamma D) ε r := by
      have hcoef : strongLayerBudget D ≤ strongM1 D * (strongGamma D * (D.a0 - strongGamma D)) := by
        have hm : strongLayerBudget D / (strongGamma D * (D.a0 - strongGamma D)) ≤ strongM1 D := by
          unfold strongM1
          linarith
        exact (div_le_iff₀ (mul_pos hg (sub_pos.mpr hga))).mp hm
      have hcoef' : strongLayerBudget D ≤ strongM1 D * (strongGamma D * (D.ar r - strongGamma D)) :=
        hcoef.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sub_le_sub (D.lower r hr) le_rfl) hg.le) (strongM1_pos D).le)
      have hadd : 0 ≤ strongM1 D * (ε * (D.c - strongGamma D / r)) :=
        mul_nonneg (strongM1_pos D).le (mul_nonneg he.le hcr)
      have hmain : strongLayerBudget D ≤ strongM1 D * (strongGamma D * (D.ar r - strongGamma D) +
          ε * (D.c - strongGamma D / r)) := by
        have H := add_le_add hcoef' hadd
        rw [add_zero] at H
        convert H using 1
        ring
      exact mul_le_mul_of_nonneg_right hmain hH.le
    exact add_le_add hout' hlayer
  simp only [neg_one_mul, one_mul]
  constructor <;> linarith only [hR1, hR2, hbase]

theorem strongCandidate_residual_lower {A : Annulus2D} (D : AnnulusStrongData A)
    {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    (strongProblem D he).residualOn
      (strongCandidateJet D ε (strongM0 D) (strongM1 D) (-1)).toInteriorJet2D r θ ≤ 0 :=
  (strongCandidate_residual_bounds D he hr θ).1

theorem strongCandidate_residual_upper {A : Annulus2D} (D : AnnulusStrongData A)
    {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : r ∈ A.domR.closed) (θ : ℝ) :
    0 ≤ (strongProblem D he).residualOn
      (strongCandidateJet D ε (strongM0 D) (strongM1 D) 1).toInteriorJet2D r θ :=
  (strongCandidate_residual_bounds D he hr θ).2

theorem strongBarrier_nonneg {A : Annulus2D} (D : AnnulusStrongData A)
    {ε M₀ M₁ r : ℝ} (he : 0 < ε) (h0 : 0 ≤ M₀) (h1 : 0 ≤ M₁) :
    0 ≤ strongBarrier D ε M₀ M₁ r := by
  unfold strongBarrier
  exact add_nonneg (mul_nonneg he.le h0)
    (mul_nonneg (mul_nonneg he.le h1) (Real.exp_pos _).le)

theorem strongBarrier_lower_const {A : Annulus2D} (D : AnnulusStrongData A)
    {ε M₀ M₁ r : ℝ} (he : 0 < ε) (h1 : 0 ≤ M₁) :
    ε * M₀ ≤ strongBarrier D ε M₀ M₁ r := by
  unfold strongBarrier
  have hh : 0 ≤ ε * M₁ * outflowER A (strongGamma D) ε r :=
    mul_nonneg (mul_nonneg he.le h1) (Real.exp_pos _).le
  linarith

theorem strong_left_leak {A : Annulus2D} (D : AnnulusStrongData A)
    {ε : ℝ} (he : 0 < ε) (θ : ℝ) :
    |outflowB D θ * outflowER A (D.ar A.r2) ε A.r1| ≤ strongBarrier D ε (strongM0 D) (strongM1 D) A.r1 := by
  have ha2 : 0 < D.ar A.r2 := D.ha0.trans_le (D.lower A.r2 ⟨A.hr12.le, le_rfl⟩)
  have hlen : 0 < A.domR.length := sub_pos.mpr A.hr12
  have hB : |outflowB D θ| ≤ strongScale D := (D.mismatchB θ).trans (by unfold strongScale; linarith)
  rw [abs_mul, show |outflowER A (D.ar A.r2) ε A.r1| = outflowER A (D.ar A.r2) ε A.r1 from
    abs_of_pos (Real.exp_pos _)]
  calc
    |outflowB D θ| * outflowER A (D.ar A.r2) ε A.r1 ≤
        strongScale D * (2 * ε / (D.ar A.r2 * A.domR.length)) :=
      mul_le_mul hB (outflowER_leak A ha2 he) (Real.exp_pos _).le (strongScale_pos D).le
    _ ≤ ε * strongM0 D := by
      have hm : 2 * strongScale D / (D.ar A.r2 * A.domR.length) ≤ strongM0 D := by
        unfold strongM0
        have hout := strongOuterBudget_pos D
        have hc := D.hc
        have hnon : 0 ≤ strongOuterBudget D / D.c + 1 := by positivity
        linarith
      calc
        strongScale D * (2 * ε / (D.ar A.r2 * A.domR.length)) =
            ε * (2 * strongScale D / (D.ar A.r2 * A.domR.length)) := by ring
        _ ≤ ε * strongM0 D := mul_le_mul_of_nonneg_left hm he.le
    _ ≤ strongBarrier D ε (strongM0 D) (strongM1 D) A.r1 :=
      strongBarrier_lower_const D he (strongM1_pos D).le

/-- Conditional strong-advection uniform error on the closed annulus. -/
theorem strong_error {A : Annulus2D} (D : AnnulusStrongData A) {ε : ℝ} (he : 0 < ε)
    {u : ℝ → ℝ → ℝ} {U : StripEllipticJet2D A.toStrip u}
    (hu : StripEllipticSolution (strongProblem D he) (annulusEdge A D.gIn)
      (annulusEdge A D.gOut) U) :
    ∀ r ∈ A.domR.closed, ∀ θ, |u r θ - strongComposite D ε r θ| ≤
      ε * (strongM0 D + strongM1 D) := by
  have hul (θ : ℝ) : u A.r1 θ = D.gIn θ := by
    apply sub_eq_zero.mp
    simpa [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
      BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, Annulus2D.domR, Annulus2D.toStrip] using hu.left θ
  have hur (θ : ℝ) : u A.r2 θ = D.gOut θ := by
    apply sub_eq_zero.mp
    simpa [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
      BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, Annulus2D.domR, Annulus2D.toStrip] using hu.right θ
  have hV0 (θ : ℝ) : strongComposite D ε A.r1 θ = D.gIn θ + outflowB D θ * outflowER A (D.ar A.r2) ε A.r1 := by
    rw [strongComposite, D.left θ]
  have hV1 (θ : ℝ) : strongComposite D ε A.r2 θ = D.gOut θ := by
    simp [strongComposite, outflowB, outflowER]
  have hbar (z : ℝ) : 0 ≤ strongBarrier D ε (strongM0 D) (strongM1 D) z :=
    strongBarrier_nonneg D he (strongM0_pos D).le (strongM1_pos D).le
  have hlo : StripEllipticOrder (strongProblem D he) (annulusEdge A D.gIn)
      (annulusEdge A D.gOut) (strongCandidateJet D ε (strongM0 D) (strongM1 D) (-1)) U := by
    refine ⟨fun r hr θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · rw [hu.residual r hr θ]
      exact strongCandidate_residual_lower D he (Ioo_subset_Icc_self hr) θ
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, strongCandidateJet,
        strongCandidate, Annulus2D.domR, Annulus2D.toStrip, one_mul, zero_mul, sub_zero]
      rw [hul θ, hV0]
      have hh := abs_le.mp (strong_left_leak D he θ)
      linarith [hh.1, hh.2, hbar A.r1]
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, strongCandidateJet,
        strongCandidate, Annulus2D.domR, Annulus2D.toStrip, one_mul, zero_mul, add_zero]
      rw [hur θ, hV1]
      linarith [hbar A.r2]
  have hhi : StripEllipticOrder (strongProblem D he) (annulusEdge A D.gIn)
      (annulusEdge A D.gOut) U (strongCandidateJet D ε (strongM0 D) (strongM1 D) 1) := by
    refine ⟨fun r hr θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · rw [hu.residual r hr θ]
      exact strongCandidate_residual_upper D he (Ioo_subset_Icc_self hr) θ
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, strongCandidateJet,
        strongCandidate, Annulus2D.domR, Annulus2D.toStrip, one_mul, zero_mul, sub_zero]
      rw [hul θ, hV0]
      have hh := abs_le.mp (strong_left_leak D he θ)
      linarith [hh.1, hh.2, hbar A.r1]
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, strongCandidateJet,
        strongCandidate, Annulus2D.domR, Annulus2D.toStrip, one_mul, zero_mul, add_zero]
      rw [hur θ, hV1]
      linarith [hbar A.r2]
  have pl : (annulusEdge A D.gIn).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have pr : (annulusEdge A D.gOut).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have mono (r : ℝ) (_ : r ∈ A.domR.interior) (θ : ℝ) :
      StrictMono ((strongProblem D he).reaction r θ) := by
    intro z w hzw
    exact mul_lt_mul_of_pos_left hzw D.hc
  intro r hr θ
  have hlo' := strip_elliptic_comparison _ pl pr hlo (fun a ha b h => mono a ha b h) r hr θ
  have hhi' := strip_elliptic_comparison _ pl pr hhi (fun a ha b h => mono a ha b h) r hr θ
  have hhalf1 : outflowER A (strongGamma D) ε r ≤ 1 := by
    have hg := strongGamma_pos D
    exact (le_abs_self _).trans (outflowER_bound hg he hr.2)
  have hB : strongBarrier D ε (strongM0 D) (strongM1 D) r ≤ ε * (strongM0 D + strongM1 D) := by
    unfold strongBarrier
    have h := mul_le_mul_of_nonneg_left hhalf1 (mul_nonneg he.le (strongM1_pos D).le)
    nlinarith [strongM0_pos D, strongM1_pos D]
  change strongCandidate D ε (strongM0 D) (strongM1 D) (-1) r θ ≤ u r θ at hlo'
  change u r θ ≤ strongCandidate D ε (strongM0 D) (strongM1 D) 1 r θ at hhi'
  dsimp only [strongCandidate] at hlo' hhi'
  exact abs_le.mpr ⟨by linarith [hbar r], by linarith⟩

/-- Single-entry strong-advection theorem: the same Fourier true solution exists and is
unique, with all-positive uniform `O(ε)` outflow-layer error. -/
theorem annulus_strong_outflow_uniform_error {A : Annulus2D} (D : AnnulusStrongData A)
    (P Q : PolyDecay A) (data : Recovers P.raw Q.raw D.f D.gIn D.gOut) :
    ∃ K : ℝ, K = strongM0 D + strongM1 D ∧ 0 < K ∧
      ∀ ε : ℝ, ∀ he : 0 < ε,
        StripEllipticSolution (strongProblem D he) (annulusEdge A D.gIn)
          (annulusEdge A D.gOut) (pairJet P.raw Q.raw he D.hc D.har) ∧
        (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D A.toStrip v),
          StripEllipticSolution (strongProblem D he) (annulusEdge A D.gIn)
            (annulusEdge A D.gOut) J →
            ∀ r ∈ A.domR.closed, ∀ θ, combine P.raw Q.raw he D.hc D.har r θ = v r θ) ∧
        (∀ r ∈ A.domR.closed, ∀ θ,
          |combine P.raw Q.raw he D.hc D.har r θ - strongComposite D ε r θ| ≤ K * ε) := by
  refine ⟨strongM0 D + strongM1 D, rfl, add_pos (strongM0_pos D) (strongM1_pos D), ?_⟩
  intro ε he
  have hu := annulus_advective_solve he D.hc D.har data
  have huniq := fun v J hv => annulus_advective_unique he D.hc D.har data (v := v) (J := J) hv
  exact ⟨hu, huniq, by simpa only [mul_comm] using strong_error D he hu⟩

end
end M6a2D.AdvectiveAnnulus
