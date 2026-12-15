/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.DriftDirichlet
import SingularPerturbation.Framework.TwoDim.Comparison
import SingularPerturbation.Framework.TwoDim.StripFourierSeries
import SingularPerturbation.Framework.TwoDim.AdvectiveStripSeries
import SingularPerturbation.Framework.TwoDim.NonlinearComparison

/-!
# Weighted Fourier Banach algebra and semilinear strip existence

We define the weighted `ℓ¹` Fourier algebra `Wq q D` on a closed interval
`[a,b]`, with exact norm
`∑ k, (1+k)^q * (‖c_k‖ + ‖s_k‖)`.
Multiplication is written as an absolutely convergent series of finite
product-to-sum mode pairs, giving exact submultiplicativity with constant one,
completeness, and pointwise evaluation homomorphism.  Linear modal resolution
through `M7a1D.elliptic_1d_drift_linear_exists_unique` yields a `ν`-uniform
linear inverse on `Wq`, and a Banach contraction produces the unique classical
semilinear strip solution with original nonlinear PDE.
-/

set_option autoImplicit false

namespace M6a2D.Nonlinear2D

open M6a2D M7a1D Set Function Filter Real
open scoped Topology ContDiff lp BigOperators

noncomputable section

abbrev Idx := ℕ × Bool

/-- Polynomial weight `(1+k)^q`. -/
def weight (q : ℕ) (k : ℕ) : ℝ := (1 + (k : ℝ)) ^ q

theorem weight_pos (q k : ℕ) : 0 < weight q k := by
  unfold weight
  positivity

theorem weight_nonneg (q k : ℕ) : 0 ≤ weight q k := (weight_pos q k).le

theorem weight_one_le (q k : ℕ) : 1 ≤ weight q k := by
  unfold weight
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Weighted `ℓ¹` Fourier coefficient space; the `lp` coordinates store
`(1+k)^q` times the actual cosine/sine coefficients. -/
abbrev Wq (_q : ℕ) (D : Domain1D) : Type :=
  lp (fun _ : Idx => ContinuousMap (Set.Icc D.a D.b) ℝ) 1

/-- Actual cosine mode coefficients. -/
def coeffC {q : ℕ} {D : Domain1D} (u : Wq q D) (k : ℕ) : ContinuousMap (Set.Icc D.a D.b) ℝ :=
  (weight q k)⁻¹ • u (k, false)

/-- Actual sine mode coefficients. -/
def coeffS {q : ℕ} {D : Domain1D} (u : Wq q D) (k : ℕ) : ContinuousMap (Set.Icc D.a D.b) ℝ :=
  (weight q k)⁻¹ • u (k, true)

/-- Exact weighted `ℓ¹` norm formula. -/
theorem norm_weighted {q : ℕ} {D : Domain1D} (u : Wq q D) :
    ‖u‖ = ∑' k, weight q k * (‖coeffC u k‖ + ‖coeffS u k‖) := by
  have hp : 0 < (1 : ENNReal).toReal := by norm_num
  have hsum : Summable fun i : Idx => ‖u i‖ := by
    have h := (lp.memℓp u).summable hp
    simpa only [ENNReal.toReal_one, Real.rpow_one] using h
  have hnorm : ‖u‖ = ∑' i : Idx, ‖u i‖ := by
    rw [lp.norm_eq_tsum_rpow hp]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
  rw [hnorm, Summable.tsum_prod hsum]
  apply tsum_congr
  intro k
  rw [tsum_fintype]
  simp only [Fintype.sum_bool]
  have hc : u (k, false) = weight q k • coeffC u k := by
    unfold coeffC
    rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
  have hs : u (k, true) = weight q k • coeffS u k := by
    unfold coeffS
    rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
  rw [hc, hs]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos q k)]
  ring

theorem summable_weighted {q : ℕ} {D : Domain1D} (u : Wq q D) :
    Summable fun k => weight q k * (‖coeffC u k‖ + ‖coeffS u k‖) := by
  have hp : 0 < (1 : ENNReal).toReal := by norm_num
  have hsum : Summable fun i : Idx => ‖u i‖ := by
    have h := (lp.memℓp u).summable hp
    simpa only [ENNReal.toReal_one, Real.rpow_one] using h
  have hprod := hsum.prod
  refine hprod.congr fun k => ?_
  rw [tsum_fintype]
  simp only [Fintype.sum_bool]
  have hc : u (k, false) = weight q k • coeffC u k := by
    unfold coeffC
    rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
  have hs : u (k, true) = weight q k • coeffS u k := by
    unfold coeffS
    rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
  rw [hc, hs]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos q k)]
  ring

theorem summable_coeff_sum {q : ℕ} {D : Domain1D} (u : Wq q D) :
    Summable fun k => ‖coeffC u k‖ + ‖coeffS u k‖ := by
  refine Summable.of_nonneg_of_le (fun k => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun k => ?_) (summable_weighted u)
  have hw := weight_one_le q k
  have hnon : 0 ≤ ‖coeffC u k‖ + ‖coeffS u k‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖coeffC u k‖ + ‖coeffS u k‖ = 1 * (‖coeffC u k‖ + ‖coeffS u k‖) := by ring
    _ ≤ weight q k * (‖coeffC u k‖ + ‖coeffS u k‖) :=
      mul_le_mul_of_nonneg_right hw hnon

/-- Build an element of `Wq` from explicit continuous modes with weighted
summability. -/
def ofCoeffs {q : ℕ} {D : Domain1D} (c s : ℕ → ContinuousMap (Set.Icc D.a D.b) ℝ)
    (h : Summable fun k => weight q k * (‖c k‖ + ‖s k‖)) : Wq q D :=
  ⟨fun i => if i.2 then weight q i.1 • s i.1 else weight q i.1 • c i.1, by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one]
    let F : Idx → ℝ := fun i => if i.2 then weight q i.1 * ‖s i.1‖ else weight q i.1 * ‖c i.1‖
    have hFn : 0 ≤ F := by
      intro i
      dsimp [F]
      split <;> exact mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
    have hFsum : Summable F := by
      refine (summable_prod_of_nonneg (f := F) hFn).2 ⟨?_, ?_⟩
      · intro k
        exact Summable.of_finite
      · refine h.congr fun k => ?_
        rw [tsum_fintype]
        simp only [Fintype.sum_bool]
        dsimp [F]
        ring
    refine hFsum.congr fun i => ?_
    dsimp [F]
    split <;> simp [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos q i.1)]⟩

@[simp] theorem coeffC_ofCoeffs {q : ℕ} {D : Domain1D}
    (c s : ℕ → ContinuousMap (Set.Icc D.a D.b) ℝ)
    (h : Summable fun k => weight q k * (‖c k‖ + ‖s k‖)) (k : ℕ) :
    coeffC (ofCoeffs c s h) k = c k := by
  unfold coeffC ofCoeffs
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [smul_smul, inv_mul_cancel₀ (weight_pos q k).ne', one_smul]

@[simp] theorem coeffS_ofCoeffs {q : ℕ} {D : Domain1D}
    (c s : ℕ → ContinuousMap (Set.Icc D.a D.b) ℝ)
    (h : Summable fun k => weight q k * (‖c k‖ + ‖s k‖)) (k : ℕ) :
    coeffS (ofCoeffs c s h) k = s k := by
  unfold coeffS ofCoeffs
  dsimp only
  simp only [↓reduceIte]
  rw [smul_smul, inv_mul_cancel₀ (weight_pos q k).ne', one_smul]

/-- Cosine-mode generator: a single mode with coefficient `f`. -/
def singleC {q : ℕ} {D : Domain1D} (m : ℕ) (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    Wq q D :=
  lp.single 1 (m, false) (weight q m • f)

/-- Sine-mode generator. -/
def singleS {q : ℕ} {D : Domain1D} (m : ℕ) (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    Wq q D :=
  lp.single 1 (m, true) (weight q m • f)

@[simp] theorem coeffC_singleC_self {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    coeffC (singleC (q := q) (D := D) m f) m = f := by
  unfold coeffC singleC
  rw [lp.single_apply_self, smul_smul, inv_mul_cancel₀ (weight_pos q m).ne', one_smul]

@[simp] theorem coeffS_singleC {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) (k : ℕ) :
    coeffS (singleC (q := q) (D := D) m f) k = 0 := by
  unfold coeffS singleC
  by_cases hk : k = m
  · subst hk
    rw [lp.single_apply_ne 1 _ _ (by simp)]
    simp
  · rw [lp.single_apply_ne 1 _ _ (by
      intro h
      apply hk
      exact congrArg Prod.fst h)]
    simp

@[simp] theorem coeffC_singleC_ne {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) {k : ℕ} (hk : k ≠ m) :
    coeffC (singleC (q := q) (D := D) m f) k = 0 := by
  unfold coeffC singleC
  rw [lp.single_apply_ne 1 _ _ (by
    intro h
    apply hk
    exact congrArg Prod.fst h)]
  simp

@[simp] theorem coeffC_singleS {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) (k : ℕ) :
    coeffC (singleS (q := q) (D := D) m f) k = 0 := by
  unfold coeffC singleS
  rw [lp.single_apply_ne 1 _ _ (by intro h; exact Bool.noConfusion (congrArg Prod.snd h))]
  simp

@[simp] theorem coeffS_singleS_self {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    coeffS (singleS (q := q) (D := D) m f) m = f := by
  unfold coeffS singleS
  rw [lp.single_apply_self, smul_smul, inv_mul_cancel₀ (weight_pos q m).ne', one_smul]

@[simp] theorem coeffS_singleS_ne {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) {k : ℕ} (hk : k ≠ m) :
    coeffS (singleS (q := q) (D := D) m f) k = 0 := by
  unfold coeffS singleS
  rw [lp.single_apply_ne 1 _ _ (by
    intro h
    apply hk
    exact congrArg Prod.fst h)]
  simp

theorem norm_weighted_singleC {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    ‖singleC (q := q) (D := D) m f‖ = weight q m * ‖f‖ := by
  rw [norm_weighted]
  have hterm : ∀ k, weight q k * (‖coeffC (singleC (q := q) (D := D) m f) k‖ +
      ‖coeffS (singleC (q := q) (D := D) m f) k‖) =
      if k = m then weight q m * ‖f‖ else 0 := by
    intro k
    by_cases hk : k = m
    · subst hk
      simp
    · simp [hk]
  simp_rw [hterm]
  rw [tsum_ite_eq]

theorem norm_weighted_singleS {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    ‖singleS (q := q) (D := D) m f‖ = weight q m * ‖f‖ := by
  rw [norm_weighted]
  have hterm : ∀ k, weight q k * (‖coeffC (singleS (q := q) (D := D) m f) k‖ +
      ‖coeffS (singleS (q := q) (D := D) m f) k‖) =
      if k = m then weight q m * ‖f‖ else 0 := by
    intro k
    by_cases hk : k = m
    · subst hk
      simp
    · simp [hk]
  simp_rw [hterm]
  rw [tsum_ite_eq]

theorem weight_add_le_mul {q : ℕ} (j k : ℕ) :
    weight q (j + k) ≤ weight q j * weight q k := by
  unfold weight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  nlinarith

theorem weight_dist_le_mul {q : ℕ} (j k : ℕ) :
    weight q (Nat.dist j k) ≤ weight q j * weight q k := by
  have hdist : Nat.dist j k ≤ j + k := by
    unfold Nat.dist
    omega
  have hle : (1 : ℝ) + (Nat.dist j k : ℝ) ≤ (1 + (j : ℝ)) * (1 + (k : ℝ)) := by
    have hcast : (Nat.dist j k : ℝ) ≤ (j : ℝ) + (k : ℝ) := by exact_mod_cast hdist
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  unfold weight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact hle


/-- Finite product-to-sum contribution of mode `j` of `u` and mode `k` of `v`. -/
def pairTerm {q : ℕ} {D : Domain1D} (u v : Wq q D) (j k : ℕ) : Wq q D :=
  singleC (q := q) (D := D) (j + k)
      ((1 / 2 : ℝ) • (coeffC u j * coeffC v k - coeffS u j * coeffS v k)) +
    singleC (q := q) (D := D) (Nat.dist j k)
      ((1 / 2 : ℝ) • (coeffC u j * coeffC v k + coeffS u j * coeffS v k)) +
    singleS (q := q) (D := D) (j + k)
      ((1 / 2 : ℝ) • (coeffC u j * coeffS v k + coeffS u j * coeffC v k)) +
    (if j < k then
      singleS (q := q) (D := D) (k - j)
        ((1 / 2 : ℝ) • (coeffC u j * coeffS v k - coeffS u j * coeffC v k))
    else if k < j then
      singleS (q := q) (D := D) (j - k)
        ((1 / 2 : ℝ) • (coeffS u j * coeffC v k - coeffC u j * coeffS v k))
    else 0)

/-- Norm bound for a single product-to-sum term. -/
theorem norm_pairTerm_le {q : ℕ} {D : Domain1D} (u v : Wq q D) (j k : ℕ) :
    ‖pairTerm u v j k‖ ≤
      weight q j * (‖coeffC u j‖ + ‖coeffS u j‖) *
        (weight q k * (‖coeffC v k‖ + ‖coeffS v k‖)) := by
  let a := ‖coeffC u j‖
  let b := ‖coeffS u j‖
  let c := ‖coeffC v k‖
  let d := ‖coeffS v k‖
  let Wj := weight q j
  let Wk := weight q k
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hWj : 0 ≤ Wj := weight_nonneg q j
  have hWk : 0 ≤ Wk := weight_nonneg q k
  have hws : weight q (j + k) ≤ Wj * Wk := weight_add_le_mul j k
  have hwd : weight q (Nat.dist j k) ≤ Wj * Wk := weight_dist_le_mul j k
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hf1 : ‖(1 / 2 : ℝ) • (coeffC u j * coeffC v k - coeffS u j * coeffS v k)‖ ≤
      (1 / 2 : ℝ) * (a * c + b * d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ hhalf
    calc
      ‖coeffC u j * coeffC v k - coeffS u j * coeffS v k‖
          ≤ ‖coeffC u j * coeffC v k‖ + ‖coeffS u j * coeffS v k‖ := norm_sub_le _ _
      _ ≤ ‖coeffC u j‖ * ‖coeffC v k‖ + ‖coeffS u j‖ * ‖coeffS v k‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = a * c + b * d := rfl
  have hf2 : ‖(1 / 2 : ℝ) • (coeffC u j * coeffC v k + coeffS u j * coeffS v k)‖ ≤
      (1 / 2 : ℝ) * (a * c + b * d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ hhalf
    calc
      ‖coeffC u j * coeffC v k + coeffS u j * coeffS v k‖
          ≤ ‖coeffC u j * coeffC v k‖ + ‖coeffS u j * coeffS v k‖ := norm_add_le _ _
      _ ≤ ‖coeffC u j‖ * ‖coeffC v k‖ + ‖coeffS u j‖ * ‖coeffS v k‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = a * c + b * d := rfl
  have hf3 : ‖(1 / 2 : ℝ) • (coeffC u j * coeffS v k + coeffS u j * coeffC v k)‖ ≤
      (1 / 2 : ℝ) * (a * d + b * c) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ hhalf
    calc
      ‖coeffC u j * coeffS v k + coeffS u j * coeffC v k‖
          ≤ ‖coeffC u j * coeffS v k‖ + ‖coeffS u j * coeffC v k‖ := norm_add_le _ _
      _ ≤ ‖coeffC u j‖ * ‖coeffS v k‖ + ‖coeffS u j‖ * ‖coeffC v k‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = a * d + b * c := rfl
  have hf4 : ‖(1 / 2 : ℝ) • (coeffC u j * coeffS v k - coeffS u j * coeffC v k)‖ ≤
      (1 / 2 : ℝ) * (a * d + b * c) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ hhalf
    calc
      ‖coeffC u j * coeffS v k - coeffS u j * coeffC v k‖
          ≤ ‖coeffC u j * coeffS v k‖ + ‖coeffS u j * coeffC v k‖ := norm_sub_le _ _
      _ ≤ ‖coeffC u j‖ * ‖coeffS v k‖ + ‖coeffS u j‖ * ‖coeffC v k‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = a * d + b * c := rfl
  have hf5 : ‖(1 / 2 : ℝ) • (coeffS u j * coeffC v k - coeffC u j * coeffS v k)‖ ≤
      (1 / 2 : ℝ) * (a * d + b * c) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ hhalf
    calc
      ‖coeffS u j * coeffC v k - coeffC u j * coeffS v k‖
          ≤ ‖coeffS u j * coeffC v k‖ + ‖coeffC u j * coeffS v k‖ := norm_sub_le _ _
      _ ≤ ‖coeffS u j‖ * ‖coeffC v k‖ + ‖coeffC u j‖ * ‖coeffS v k‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = b * c + a * d := rfl
      _ = a * d + b * c := by ring
  have ht1 : ‖singleC (q := q) (D := D) (j + k)
      ((1 / 2 : ℝ) • (coeffC u j * coeffC v k - coeffS u j * coeffS v k))‖ ≤
      (1 / 2 : ℝ) * (Wj * Wk) * (a * c + b * d) := by
    rw [norm_weighted_singleC]
    calc
      weight q (j + k) *
          ‖(1 / 2 : ℝ) • (coeffC u j * coeffC v k - coeffS u j * coeffS v k)‖
          ≤ weight q (j + k) * ((1 / 2 : ℝ) * (a * c + b * d)) :=
        mul_le_mul_of_nonneg_left hf1 (weight_nonneg _ _)
      _ ≤ (Wj * Wk) * ((1 / 2 : ℝ) * (a * c + b * d)) :=
        mul_le_mul_of_nonneg_right hws (mul_nonneg hhalf (by nlinarith))
      _ = (1 / 2 : ℝ) * (Wj * Wk) * (a * c + b * d) := by ring
  have ht2 : ‖singleC (q := q) (D := D) (Nat.dist j k)
      ((1 / 2 : ℝ) • (coeffC u j * coeffC v k + coeffS u j * coeffS v k))‖ ≤
      (1 / 2 : ℝ) * (Wj * Wk) * (a * c + b * d) := by
    rw [norm_weighted_singleC]
    calc
      weight q (Nat.dist j k) *
          ‖(1 / 2 : ℝ) • (coeffC u j * coeffC v k + coeffS u j * coeffS v k)‖
          ≤ weight q (Nat.dist j k) * ((1 / 2 : ℝ) * (a * c + b * d)) :=
        mul_le_mul_of_nonneg_left hf2 (weight_nonneg _ _)
      _ ≤ (Wj * Wk) * ((1 / 2 : ℝ) * (a * c + b * d)) :=
        mul_le_mul_of_nonneg_right hwd (mul_nonneg hhalf (by nlinarith))
      _ = (1 / 2 : ℝ) * (Wj * Wk) * (a * c + b * d) := by ring
  have ht3 : ‖singleS (q := q) (D := D) (j + k)
      ((1 / 2 : ℝ) • (coeffC u j * coeffS v k + coeffS u j * coeffC v k))‖ ≤
      (1 / 2 : ℝ) * (Wj * Wk) * (a * d + b * c) := by
    rw [norm_weighted_singleS]
    calc
      weight q (j + k) *
          ‖(1 / 2 : ℝ) • (coeffC u j * coeffS v k + coeffS u j * coeffC v k)‖
          ≤ weight q (j + k) * ((1 / 2 : ℝ) * (a * d + b * c)) :=
        mul_le_mul_of_nonneg_left hf3 (weight_nonneg _ _)
      _ ≤ (Wj * Wk) * ((1 / 2 : ℝ) * (a * d + b * c)) :=
        mul_le_mul_of_nonneg_right hws (mul_nonneg hhalf (by nlinarith))
      _ = (1 / 2 : ℝ) * (Wj * Wk) * (a * d + b * c) := by ring
  have ht4 : ‖(if j < k then
      singleS (q := q) (D := D) (k - j)
        ((1 / 2 : ℝ) • (coeffC u j * coeffS v k - coeffS u j * coeffC v k))
    else if k < j then
      singleS (q := q) (D := D) (j - k)
        ((1 / 2 : ℝ) • (coeffS u j * coeffC v k - coeffC u j * coeffS v k))
    else 0)‖ ≤ (1 / 2 : ℝ) * (Wj * Wk) * (a * d + b * c) := by
    by_cases hjk : j < k
    · rw [ite_eq_left hjk, norm_weighted_singleS]
      have hwd2 : weight q (k - j) ≤ Wj * Wk := by
        have hdist : Nat.dist j k = k - j := Nat.dist_eq_sub_of_le hjk.le
        simpa [hdist] using hwd
      calc
        weight q (k - j) *
            ‖(1 / 2 : ℝ) • (coeffC u j * coeffS v k - coeffS u j * coeffC v k)‖
            ≤ weight q (k - j) * ((1 / 2 : ℝ) * (a * d + b * c)) :=
          mul_le_mul_of_nonneg_left hf4 (weight_nonneg _ _)
        _ ≤ (Wj * Wk) * ((1 / 2 : ℝ) * (a * d + b * c)) :=
          mul_le_mul_of_nonneg_right hwd2 (mul_nonneg hhalf (by nlinarith))
        _ = (1 / 2 : ℝ) * (Wj * Wk) * (a * d + b * c) := by ring
    · rw [ite_eq_right hjk]
      by_cases hkj : k < j
      · rw [ite_eq_left hkj, norm_weighted_singleS]
        have hwd2 : weight q (j - k) ≤ Wj * Wk := by
          have hdist : Nat.dist j k = j - k := Nat.dist_eq_sub_of_le_right hkj.le
          simpa [hdist] using hwd
        calc
          weight q (j - k) *
              ‖(1 / 2 : ℝ) • (coeffS u j * coeffC v k - coeffC u j * coeffS v k)‖
              ≤ weight q (j - k) * ((1 / 2 : ℝ) * (a * d + b * c)) :=
            mul_le_mul_of_nonneg_left hf5 (weight_nonneg _ _)
          _ ≤ (Wj * Wk) * ((1 / 2 : ℝ) * (a * d + b * c)) :=
            mul_le_mul_of_nonneg_right hwd2 (mul_nonneg hhalf (by nlinarith))
          _ = (1 / 2 : ℝ) * (Wj * Wk) * (a * d + b * c) := by ring
      · rw [ite_eq_right hkj, norm_zero]
        positivity
  calc
    ‖pairTerm u v j k‖
        ≤ ‖singleC (q := q) (D := D) (j + k)
              ((1 / 2 : ℝ) • (coeffC u j * coeffC v k - coeffS u j * coeffS v k))‖ +
          ‖singleC (q := q) (D := D) (Nat.dist j k)
              ((1 / 2 : ℝ) • (coeffC u j * coeffC v k + coeffS u j * coeffS v k))‖ +
          ‖singleS (q := q) (D := D) (j + k)
              ((1 / 2 : ℝ) • (coeffC u j * coeffS v k + coeffS u j * coeffC v k))‖ +
          ‖(if j < k then
              singleS (q := q) (D := D) (k - j)
                ((1 / 2 : ℝ) • (coeffC u j * coeffS v k - coeffS u j * coeffC v k))
            else if k < j then
              singleS (q := q) (D := D) (j - k)
                ((1 / 2 : ℝ) • (coeffS u j * coeffC v k - coeffC u j * coeffS v k))
            else 0)‖ := by
      unfold pairTerm
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (1 / 2 : ℝ) * (Wj * Wk) * (a * c + b * d) +
          (1 / 2 : ℝ) * (Wj * Wk) * (a * c + b * d) +
          (1 / 2 : ℝ) * (Wj * Wk) * (a * d + b * c) +
          (1 / 2 : ℝ) * (Wj * Wk) * (a * d + b * c) := by
      linarith [ht1, ht2, ht3, ht4]
    _ = Wj * (a + b) * (Wk * (c + d)) := by ring

private theorem summable_mul_prod {A B : ℕ → ℝ} (hA : Summable A) (hB : Summable B)
    (hAn : ∀ j, 0 ≤ A j) (hBn : ∀ k, 0 ≤ B k) :
    Summable fun p : ℕ × ℕ => A p.1 * B p.2 := by
  let F : ℕ × ℕ → ℝ := fun p => A p.1 * B p.2
  have hFn : 0 ≤ F := by intro p; exact mul_nonneg (hAn p.1) (hBn p.2)
  refine (summable_prod_of_nonneg (f := F) hFn).2 ⟨?_, ?_⟩
  · intro j
    simpa only [F] using hB.mul_left (A j)
  · have hS : Summable fun j => A j * (∑' k, B k) := hA.mul_right _
    refine hS.congr fun j => ?_
    dsimp only [F]
    rw [Summable.tsum_mul_left (A j) hB]

/-- Product in the weighted Fourier algebra, defined by an absolutely
convergent series of finite product-to-sum terms. -/
def mul {q : ℕ} {D : Domain1D} (u v : Wq q D) : Wq q D :=
  ∑' p : ℕ × ℕ, pairTerm u v p.1 p.2

instance {q : ℕ} {D : Domain1D} : Mul (Wq q D) := ⟨mul⟩

theorem summable_pairTerm {q : ℕ} {D : Domain1D} (u v : Wq q D) :
    Summable fun p : ℕ × ℕ => ‖pairTerm u v p.1 p.2‖ := by
  let A : ℕ → ℝ := fun j => weight q j * (‖coeffC u j‖ + ‖coeffS u j‖)
  let B : ℕ → ℝ := fun k => weight q k * (‖coeffC v k‖ + ‖coeffS v k‖)
  have hA : Summable A := summable_weighted u
  have hB : Summable B := summable_weighted v
  have hAn : ∀ j, 0 ≤ A j := fun j =>
    mul_nonneg (weight_nonneg _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hBn : ∀ k, 0 ≤ B k := fun k =>
    mul_nonneg (weight_nonneg _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hAB := summable_mul_prod hA hB hAn hBn
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hAB
  have h := norm_pairTerm_le u v p.1 p.2
  have hA' : A p.1 = weight q p.1 * (‖coeffC u p.1‖ + ‖coeffS u p.1‖) := rfl
  have hB' : B p.2 = weight q p.2 * (‖coeffC v p.2‖ + ‖coeffS v p.2‖) := rfl
  rw [hA', hB']
  exact h

/-- Exact submultiplicativity with constant one. -/
theorem norm_mul_le_Wq {q : ℕ} {D : Domain1D} (u v : Wq q D) :
    ‖u * v‖ ≤ ‖u‖ * ‖v‖ := by
  let A : ℕ → ℝ := fun j => weight q j * (‖coeffC u j‖ + ‖coeffS u j‖)
  let B : ℕ → ℝ := fun k => weight q k * (‖coeffC v k‖ + ‖coeffS v k‖)
  have hA : Summable A := summable_weighted u
  have hB : Summable B := summable_weighted v
  have hAn : ∀ j, 0 ≤ A j := fun j =>
    mul_nonneg (weight_nonneg _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hBn : ∀ k, 0 ≤ B k := fun k =>
    mul_nonneg (weight_nonneg _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hAB := summable_mul_prod hA hB hAn hBn
  have hnorm := summable_pairTerm u v
  have hpair := hnorm.of_norm (E := Wq q D)
  change ‖mul u v‖ ≤ ‖u‖ * ‖v‖
  unfold mul
  calc
    ‖∑' p : ℕ × ℕ, pairTerm u v p.1 p.2‖
        ≤ ∑' p : ℕ × ℕ, ‖pairTerm u v p.1 p.2‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' p : ℕ × ℕ, A p.1 * B p.2 :=
      Summable.tsum_le_tsum (fun p => norm_pairTerm_le u v p.1 p.2) hnorm hAB
    _ = (∑' j, A j) * (∑' k, B k) := (Summable.tsum_mul_tsum hA hB hAB).symm
    _ = ‖u‖ * ‖v‖ := by rw [norm_weighted u, norm_weighted v]

/-- Multiplication by a continuous radial coefficient (only `x`-dependent). -/
def mulRadial {q : ℕ} {D : Domain1D} (b : ContinuousMap (Set.Icc D.a D.b) ℝ)
    (u : Wq q D) : Wq q D :=
  ofCoeffs (fun k => b * coeffC u k) (fun k => b * coeffS u k) (by
    let A : ℕ → ℝ := fun k => weight q k * (‖coeffC u k‖ + ‖coeffS u k‖)
    have hA : Summable A := summable_weighted u
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hA.mul_left ‖b‖)
    · exact mul_nonneg (weight_nonneg _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · have h1 : ‖b * coeffC u k‖ ≤ ‖b‖ * ‖coeffC u k‖ := norm_mul_le _ _
      have h2 : ‖b * coeffS u k‖ ≤ ‖b‖ * ‖coeffS u k‖ := norm_mul_le _ _
      have h3 : 0 ≤ weight q k := weight_nonneg _ _
      have hb : 0 ≤ ‖b‖ := norm_nonneg _
      have h4 : ‖b * coeffC u k‖ + ‖b * coeffS u k‖ ≤
          ‖b‖ * (‖coeffC u k‖ + ‖coeffS u k‖) := by nlinarith
      calc
        weight q k * (‖b * coeffC u k‖ + ‖b * coeffS u k‖)
            ≤ weight q k * (‖b‖ * (‖coeffC u k‖ + ‖coeffS u k‖)) :=
          mul_le_mul_of_nonneg_left h4 h3
        _ = ‖b‖ * A k := by dsimp [A]; ring)

theorem mulRadial_coeffC {q : ℕ} {D : Domain1D} (b : ContinuousMap (Set.Icc D.a D.b) ℝ)
    (u : Wq q D) (k : ℕ) : coeffC (mulRadial b u) k = b * coeffC u k := by
  simp [mulRadial]

theorem mulRadial_coeffS {q : ℕ} {D : Domain1D} (b : ContinuousMap (Set.Icc D.a D.b) ℝ)
    (u : Wq q D) (k : ℕ) : coeffS (mulRadial b u) k = b * coeffS u k := by
  simp [mulRadial]

theorem norm_mulRadial_le {q : ℕ} {D : Domain1D} (b : ContinuousMap (Set.Icc D.a D.b) ℝ)
    (u : Wq q D) : ‖mulRadial b u‖ ≤ ‖b‖ * ‖u‖ := by
  let A : ℕ → ℝ := fun k => weight q k * (‖coeffC u k‖ + ‖coeffS u k‖)
  have hA : Summable A := summable_weighted u
  have hnorm := summable_weighted (mulRadial b u)
  unfold mulRadial
  rw [norm_weighted, norm_weighted u]
  calc
    ∑' k, weight q k * (‖coeffC (ofCoeffs _ _ _) k‖ +
        ‖coeffS (ofCoeffs _ _ _) k‖)
        ≤ ∑' k, ‖b‖ * A k := by
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_weighted _) (hA.mul_left ‖b‖)
      simp only [coeffC_ofCoeffs, coeffS_ofCoeffs]
      have h1 : ‖b * coeffC u k‖ ≤ ‖b‖ * ‖coeffC u k‖ := norm_mul_le _ _
      have h2 : ‖b * coeffS u k‖ ≤ ‖b‖ * ‖coeffS u k‖ := norm_mul_le _ _
      have h3 : 0 ≤ weight q k := weight_nonneg _ _
      have hb : 0 ≤ ‖b‖ := norm_nonneg _
      have h4 : ‖b * coeffC u k‖ + ‖b * coeffS u k‖ ≤
          ‖b‖ * (‖coeffC u k‖ + ‖coeffS u k‖) := by nlinarith
      calc
        weight q k * (‖b * coeffC u k‖ + ‖b * coeffS u k‖)
            ≤ weight q k * (‖b‖ * (‖coeffC u k‖ + ‖coeffS u k‖)) :=
          mul_le_mul_of_nonneg_left h4 h3
        _ = ‖b‖ * A k := by dsimp [A]; ring
    _ = ‖b‖ * ∑' k, A k := Summable.tsum_mul_left ‖b‖ hA


/-- Pointwise value of a single Fourier mode at `(x,y)`. -/
def evalMode {q : ℕ} {D : Domain1D} (u : Wq q D) (k : ℕ)
    (x : Set.Icc D.a D.b) (y : ℝ) : ℝ :=
  coeffC u k x * Real.cos ((k : ℝ) * y) + coeffS u k x * Real.sin ((k : ℝ) * y)

theorem abs_evalMode_le {q : ℕ} {D : Domain1D} (u : Wq q D) (k : ℕ)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    |evalMode u k x y| ≤ ‖coeffC u k‖ + ‖coeffS u k‖ := by
  unfold evalMode
  calc
    |coeffC u k x * Real.cos ((k : ℝ) * y) +
        coeffS u k x * Real.sin ((k : ℝ) * y)|
        ≤ |coeffC u k x * Real.cos ((k : ℝ) * y)| +
          |coeffS u k x * Real.sin ((k : ℝ) * y)| := abs_add_le _ _
    _ = |coeffC u k x| * |Real.cos ((k : ℝ) * y)| +
          |coeffS u k x| * |Real.sin ((k : ℝ) * y)| := by rw [abs_mul, abs_mul]
    _ ≤ ‖coeffC u k‖ * 1 + ‖coeffS u k‖ * 1 := by
      apply add_le_add
      · have hx : |coeffC u k x| ≤ ‖coeffC u k‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (coeffC u k) x
        exact mul_le_mul hx (Real.abs_cos_le_one _) (abs_nonneg _) (norm_nonneg _)
      · have hx : |coeffS u k x| ≤ ‖coeffS u k‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (coeffS u k) x
        exact mul_le_mul hx (Real.abs_sin_le_one _) (abs_nonneg _) (norm_nonneg _)
    _ = ‖coeffC u k‖ + ‖coeffS u k‖ := by ring

theorem summable_abs_evalMode {q : ℕ} {D : Domain1D} (u : Wq q D)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    Summable fun k => |evalMode u k x y| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_evalMode_le u k x y)
    (summable_coeff_sum u)

theorem summable_evalMode {q : ℕ} {D : Domain1D} (u : Wq q D)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    Summable fun k => evalMode u k x y := by
  refine Summable.of_norm_bounded (summable_abs_evalMode u x y) (fun k => ?_)
  rw [Real.norm_eq_abs]

/-- Evaluation at a point of the closed interval and a real angle. -/
def evalAt {q : ℕ} {D : Domain1D} (u : Wq q D) (x : Set.Icc D.a D.b) (y : ℝ) : ℝ :=
  ∑' k, evalMode u k x y

/-- Total pointwise evaluation, defined to be zero outside the interval. -/
def eval {q : ℕ} {D : Domain1D} (u : Wq q D) (x y : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc D.a D.b then evalAt u ⟨x, hx⟩ y else 0

theorem coeffC_add {q : ℕ} {D : Domain1D} (u v : Wq q D) (k : ℕ) :
    coeffC (u + v) k = coeffC u k + coeffC v k := by
  ext x
  simp [coeffC]

theorem coeffS_add {q : ℕ} {D : Domain1D} (u v : Wq q D) (k : ℕ) :
    coeffS (u + v) k = coeffS u k + coeffS v k := by
  ext x
  simp [coeffS]

theorem coeffC_smul {q : ℕ} {D : Domain1D} (c : ℝ) (u : Wq q D) (k : ℕ) :
    coeffC (c • u) k = c • coeffC u k := by
  ext x
  simp [coeffC, smul_smul, mul_comm, mul_assoc]

theorem coeffS_smul {q : ℕ} {D : Domain1D} (c : ℝ) (u : Wq q D) (k : ℕ) :
    coeffS (c • u) k = c • coeffS u k := by
  ext x
  simp [coeffS, smul_smul, mul_comm, mul_assoc]

theorem evalMode_add {q : ℕ} {D : Domain1D} (u v : Wq q D) (k : ℕ)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    evalMode (u + v) k x y = evalMode u k x y + evalMode v k x y := by
  unfold evalMode
  rw [coeffC_add, coeffS_add]
  simp only [ContinuousMap.add_apply]
  ring

theorem evalMode_smul {q : ℕ} {D : Domain1D} (c : ℝ) (u : Wq q D) (k : ℕ)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    evalMode (c • u) k x y = c * evalMode u k x y := by
  unfold evalMode
  rw [coeffC_smul, coeffS_smul]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem evalAt_add {q : ℕ} {D : Domain1D} (u v : Wq q D) (x : Set.Icc D.a D.b) (y : ℝ) :
    evalAt (u + v) x y = evalAt u x y + evalAt v x y := by
  unfold evalAt
  simp_rw [evalMode_add]
  exact Summable.tsum_add (summable_evalMode u x y) (summable_evalMode v x y)

theorem evalAt_smul {q : ℕ} {D : Domain1D} (c : ℝ) (u : Wq q D) (x : Set.Icc D.a D.b) (y : ℝ) :
    evalAt (c • u) x y = c * evalAt u x y := by
  unfold evalAt
  simp_rw [evalMode_smul]
  exact tsum_mul_left

theorem abs_evalAt_le_norm {q : ℕ} {D : Domain1D} (u : Wq q D) (x : Set.Icc D.a D.b) (y : ℝ) :
    |evalAt u x y| ≤ ‖u‖ := by
  unfold evalAt
  calc
    |∑' k, evalMode u k x y| ≤ ∑' k, |evalMode u k x y| := by
      have h := norm_tsum_le_tsum_norm (f := fun k => evalMode u k x y)
        (summable_abs_evalMode u x y)
      simpa only [Real.norm_eq_abs] using h
    _ ≤ ∑' k, (‖coeffC u k‖ + ‖coeffS u k‖) :=
      Summable.tsum_le_tsum (fun k => abs_evalMode_le u k x y)
        (summable_abs_evalMode u x y) (summable_coeff_sum u)
    _ ≤ ∑' k, weight q k * (‖coeffC u k‖ + ‖coeffS u k‖) := by
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_coeff_sum u)
        (summable_weighted u)
      have hw := weight_one_le q k
      have hnon : 0 ≤ ‖coeffC u k‖ + ‖coeffS u k‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      calc
        ‖coeffC u k‖ + ‖coeffS u k‖ = 1 * (‖coeffC u k‖ + ‖coeffS u k‖) := by ring
        _ ≤ weight q k * (‖coeffC u k‖ + ‖coeffS u k‖) :=
          mul_le_mul_of_nonneg_right hw hnon
    _ = ‖u‖ := (norm_weighted u).symm

/-- Linear evaluation functional at fixed `(x,y)`. -/
def evalLin {q : ℕ} {D : Domain1D} (x : Set.Icc D.a D.b) (y : ℝ) :
    Wq q D →ₗ[ℝ] ℝ where
  toFun u := evalAt u x y
  map_add' u v := evalAt_add u v x y
  map_smul' c u := evalAt_smul c u x y

/-- Continuous linear evaluation functional with operator norm at most one. -/
def evalCLM {q : ℕ} {D : Domain1D} (x : Set.Icc D.a D.b) (y : ℝ) :
    Wq q D →L[ℝ] ℝ :=
  LinearMap.mkContinuous (evalLin x y) 1 (fun u => by
    rw [one_mul, Real.norm_eq_abs]
    exact abs_evalAt_le_norm u x y)

@[simp] theorem evalCLM_apply {q : ℕ} {D : Domain1D} (x : Set.Icc D.a D.b) (y : ℝ)
    (u : Wq q D) : evalCLM x y u = evalAt u x y := rfl

theorem evalCLM_singleC {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) (x : Set.Icc D.a D.b) (y : ℝ) :
    evalCLM x y (singleC (q := q) (D := D) m f) = f x * Real.cos ((m : ℝ) * y) := by
  simp only [evalCLM_apply, evalAt]
  have hzero : ∀ k ≠ m, evalMode (singleC (q := q) (D := D) m f) k x y = 0 := by
    intro k hk
    simp [evalMode, hk]
  rw [tsum_eq_single m (fun k hk => hzero k hk)]
  simp [evalMode]

theorem evalCLM_singleS {q : ℕ} {D : Domain1D} (m : ℕ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) (x : Set.Icc D.a D.b) (y : ℝ) :
    evalCLM x y (singleS (q := q) (D := D) m f) = f x * Real.sin ((m : ℝ) * y) := by
  simp only [evalCLM_apply, evalAt]
  have hzero : ∀ k ≠ m, evalMode (singleS (q := q) (D := D) m f) k x y = 0 := by
    intro k hk
    simp [evalMode, hk]
  rw [tsum_eq_single m (fun k hk => hzero k hk)]
  simp [evalMode]

theorem coeffC_smul_half_apply {q : ℕ} {D : Domain1D} (u : Wq q D) (k : ℕ)
    (x : Set.Icc D.a D.b) :
    coeffC u k x = (weight q k)⁻¹ * u (k, false) x := by
  rfl

theorem cos_mul_cos_identity (j k : ℕ) (y : ℝ) :
    Real.cos ((j : ℝ) * y) * Real.cos ((k : ℝ) * y) =
      (1 / 2 : ℝ) * (Real.cos (((j + k : ℕ) : ℝ) * y) +
        Real.cos ((Nat.dist j k : ℕ) * y)) := by
  rcases le_total j k with hjk | hkj
  · have hdist : Nat.dist j k = k - j := Nat.dist_eq_sub_of_le hjk
    rw [hdist]
    have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by exact Nat.cast_sub hjk
    have hsum : (((j + k : ℕ) : ℝ) * y) = (j : ℝ) * y + (k : ℝ) * y := by push_cast; ring
    have hdiff : (((k - j : ℕ) : ℝ) * y) = (k : ℝ) * y - (j : ℝ) * y := by rw [hcast]; ring
    rw [hsum, hdiff, Real.cos_add, Real.cos_sub]
    ring
  · have hdist : Nat.dist j k = j - k := Nat.dist_eq_sub_of_le_right hkj
    rw [hdist]
    have hcast : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := by exact Nat.cast_sub hkj
    have hsum : (((j + k : ℕ) : ℝ) * y) = (j : ℝ) * y + (k : ℝ) * y := by push_cast; ring
    have hdiff : (((j - k : ℕ) : ℝ) * y) = (j : ℝ) * y - (k : ℝ) * y := by rw [hcast]; ring
    rw [hsum, hdiff, Real.cos_add, Real.cos_sub]
    ring

theorem sin_mul_sin_identity (j k : ℕ) (y : ℝ) :
    Real.sin ((j : ℝ) * y) * Real.sin ((k : ℝ) * y) =
      (1 / 2 : ℝ) * (Real.cos ((Nat.dist j k : ℕ) * y) -
        Real.cos (((j + k : ℕ) : ℝ) * y)) := by
  have hsum : (((j + k : ℕ) : ℝ) * y) = (j : ℝ) * y + (k : ℝ) * y := by push_cast; ring
  rcases le_total j k with hjk | hkj
  · have hdist : Nat.dist j k = k - j := Nat.dist_eq_sub_of_le hjk
    have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
    have hdiff : (((k - j : ℕ) : ℝ) * y) = (k : ℝ) * y - (j : ℝ) * y := by rw [hcast]; ring
    rw [hdist, hdiff, hsum, Real.cos_sub, Real.cos_add]
    ring
  · have hdist : Nat.dist j k = j - k := Nat.dist_eq_sub_of_le_right hkj
    have hcast : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := Nat.cast_sub hkj
    have hdiff : (((j - k : ℕ) : ℝ) * y) = (j : ℝ) * y - (k : ℝ) * y := by rw [hcast]; ring
    rw [hdist, hdiff, hsum, Real.cos_sub, Real.cos_add]
    ring

theorem cos_mul_sin_identity (j k : ℕ) (y : ℝ) :
    Real.cos ((j : ℝ) * y) * Real.sin ((k : ℝ) * y) =
      (1 / 2 : ℝ) * (Real.sin (((j + k : ℕ) : ℝ) * y) +
        (if j < k then Real.sin (((k - j : ℕ) : ℝ) * y)
         else if k < j then -Real.sin (((j - k : ℕ) : ℝ) * y)
         else 0)) := by
  have hsum : (((j + k : ℕ) : ℝ) * y) = (j : ℝ) * y + (k : ℝ) * y := by push_cast; ring
  by_cases hjk : j < k
  · have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk.le
    have hdiff : (((k - j : ℕ) : ℝ) * y) = (k : ℝ) * y - (j : ℝ) * y := by rw [hcast]; ring
    rw [ite_eq_left hjk, hsum, hdiff, Real.sin_add, Real.sin_sub]
    ring
  · rw [ite_eq_right hjk]
    by_cases hkj : k < j
    · have hcast : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := Nat.cast_sub hkj.le
      have hdiff : (((j - k : ℕ) : ℝ) * y) = (j : ℝ) * y - (k : ℝ) * y := by rw [hcast]; ring
      rw [ite_eq_left hkj, hsum, hdiff, Real.sin_add, Real.sin_sub]
      ring
    · have heq : j = k := le_antisymm (le_of_not_gt hkj) (le_of_not_gt hjk)
      subst heq
      rw [ite_eq_right hkj, hsum, Real.sin_add]
      ring

theorem sin_mul_cos_identity (j k : ℕ) (y : ℝ) :
    Real.sin ((j : ℝ) * y) * Real.cos ((k : ℝ) * y) =
      (1 / 2 : ℝ) * (Real.sin (((j + k : ℕ) : ℝ) * y) +
        (if k < j then Real.sin (((j - k : ℕ) : ℝ) * y)
         else if j < k then -Real.sin (((k - j : ℕ) : ℝ) * y)
         else 0)) := by
  have hsum : (((j + k : ℕ) : ℝ) * y) = (j : ℝ) * y + (k : ℝ) * y := by push_cast; ring
  by_cases hkj : k < j
  · have hcast : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := Nat.cast_sub hkj.le
    have hdiff : (((j - k : ℕ) : ℝ) * y) = (j : ℝ) * y - (k : ℝ) * y := by rw [hcast]; ring
    rw [ite_eq_left hkj, hsum, hdiff, Real.sin_add, Real.sin_sub]
    ring
  · rw [ite_eq_right hkj]
    by_cases hjk : j < k
    · have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk.le
      have hdiff : (((k - j : ℕ) : ℝ) * y) = (k : ℝ) * y - (j : ℝ) * y := by rw [hcast]; ring
      rw [ite_eq_left hjk, hsum, hdiff, Real.sin_add, Real.sin_sub]
      ring
    · have heq : j = k := le_antisymm (le_of_not_gt hkj) (le_of_not_gt hjk)
      subst heq
      rw [ite_eq_right hjk, hsum, Real.sin_add]
      ring


theorem singleC_smul_coeff {q : ℕ} {D : Domain1D} (m : ℕ) (c : ℝ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    singleC (q := q) (D := D) m (c • f) = c • singleC (q := q) (D := D) m f := by
  unfold singleC
  rw [← lp.single_smul]
  congr 1
  ext x
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem singleS_smul_coeff {q : ℕ} {D : Domain1D} (m : ℕ) (c : ℝ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) :
    singleS (q := q) (D := D) m (c • f) = c • singleS (q := q) (D := D) m f := by
  unfold singleS
  rw [← lp.single_smul]
  congr 1
  ext x
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem evalCLM_singleC_smul {q : ℕ} {D : Domain1D} (m : ℕ) (c : ℝ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) (x : Set.Icc D.a D.b) (y : ℝ) :
    evalCLM x y (singleC (q := q) (D := D) m (c • f)) =
      c * (f x * Real.cos ((m : ℝ) * y)) := by
  rw [singleC_smul_coeff, map_smul, evalCLM_singleC]
  simp only [smul_eq_mul]

theorem evalCLM_singleS_smul {q : ℕ} {D : Domain1D} (m : ℕ) (c : ℝ)
    (f : ContinuousMap (Set.Icc D.a D.b) ℝ) (x : Set.Icc D.a D.b) (y : ℝ) :
    evalCLM x y (singleS (q := q) (D := D) m (c • f)) =
      c * (f x * Real.sin ((m : ℝ) * y)) := by
  rw [singleS_smul_coeff, map_smul, evalCLM_singleS]
  simp only [smul_eq_mul]

theorem evalCLM_pairTerm {q : ℕ} {D : Domain1D} (u v : Wq q D) (j k : ℕ)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    evalCLM x y (pairTerm u v j k) = evalMode u j x y * evalMode v k x y := by
  unfold evalMode
  by_cases hjk : j < k
  · unfold pairTerm
    rw [ite_eq_left hjk]
    simp only [map_add, evalCLM_singleC_smul, evalCLM_singleS_smul,
      ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply]
    have hcos := cos_mul_cos_identity j k y
    have hsin := sin_mul_sin_identity j k y
    have hcs := cos_mul_sin_identity j k y
    have hsc := sin_mul_cos_identity j k y
    have hlt : ¬ k < j := not_lt.mpr hjk.le
    simp only [hjk, ↓reduceIte] at hcs
    simp only [hjk, hlt, ↓reduceIte] at hsc
    linear_combination
      -(coeffC u j x * coeffC v k x) * hcos -
      (coeffS u j x * coeffS v k x) * hsin -
      (coeffC u j x * coeffS v k x) * hcs -
      (coeffS u j x * coeffC v k x) * hsc
  · by_cases hkj : k < j
    · unfold pairTerm
      rw [ite_eq_right hjk, ite_eq_left hkj]
      simp only [map_add, evalCLM_singleC_smul, evalCLM_singleS_smul,
        ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply]
      have hcos := cos_mul_cos_identity j k y
      have hsin := sin_mul_sin_identity j k y
      have hcs := cos_mul_sin_identity j k y
      have hsc := sin_mul_cos_identity j k y
      simp only [hjk, hkj, ↓reduceIte] at hcs
      simp only [hkj, ↓reduceIte] at hsc
      linear_combination
        -(coeffC u j x * coeffC v k x) * hcos -
        (coeffS u j x * coeffS v k x) * hsin -
        (coeffC u j x * coeffS v k x) * hcs -
        (coeffS u j x * coeffC v k x) * hsc
    · have heq : j = k := le_antisymm (le_of_not_gt hkj) (le_of_not_gt hjk)
      subst k
      unfold pairTerm
      rw [ite_eq_right (lt_irrefl j), ite_eq_right (lt_irrefl j)]
      simp only [map_add, evalCLM_singleC_smul, evalCLM_singleS_smul,
        ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply]
      have hcos := cos_mul_cos_identity j j y
      have hsin := sin_mul_sin_identity j j y
      have hcs := cos_mul_sin_identity j j y
      have hsc := sin_mul_cos_identity j j y
      have hlt : ¬ j < j := lt_irrefl j
      simp only [hlt, ↓reduceIte] at hcs
      simp only [hlt, ↓reduceIte] at hsc
      have hdist0 : Nat.dist j j = 0 := Nat.dist_self j
      have hcos' : Real.cos ((j : ℝ) * y) * Real.cos ((j : ℝ) * y) =
          (1 / 2 : ℝ) * (Real.cos (((j + j : ℕ) : ℝ) * y) + 1) := by
        rw [hcos, hdist0]
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
      have hsin' : Real.sin ((j : ℝ) * y) * Real.sin ((j : ℝ) * y) =
          (1 / 2 : ℝ) * (1 - Real.cos (((j + j : ℕ) : ℝ) * y)) := by
        rw [hsin, hdist0]
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
      have hsinadd : Real.sin (((j + j : ℕ) : ℝ) * y) =
          2 * Real.sin ((j : ℝ) * y) * Real.cos ((j : ℝ) * y) := by
        have h2j : (((j + j : ℕ) : ℝ) * y) =
            (j : ℝ) * y + (j : ℝ) * y := by push_cast; ring
        rw [h2j, Real.sin_add]
        ring
      simp only [hdist0, Nat.cast_zero, zero_mul, Real.cos_zero]
      simp only [map_zero, add_zero]
      rw [hsinadd] at hcs hsc ⊢
      linear_combination
        -(coeffC u j x * coeffC v j x) * hcos' -
        (coeffS u j x * coeffS v j x) * hsin' -
        (coeffC u j x * coeffS v j x) * hcs -
        (coeffS u j x * coeffC v j x) * hsc

theorem evalAt_mul {q : ℕ} {D : Domain1D} (u v : Wq q D)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    evalAt (u * v) x y = evalAt u x y * evalAt v x y := by
  have hsum : Summable fun p : ℕ × ℕ => pairTerm u v p.1 p.2 :=
    (summable_pairTerm u v).of_norm
  have hmap := ContinuousLinearMap.map_tsum (evalCLM x y) hsum
  change evalCLM x y (u * v) = _
  rw [show (u * v) = ∑' p : ℕ × ℕ, pairTerm u v p.1 p.2 from rfl]
  rw [hmap]
  simp_rw [evalCLM_pairTerm]
  have hu : Summable fun j => evalMode u j x y := summable_evalMode u x y
  have hv : Summable fun k => evalMode v k x y := summable_evalMode v x y
  have huabs := summable_abs_evalMode u x y
  have hvabs := summable_abs_evalMode v x y
  have hprodsum : Summable fun p : ℕ × ℕ =>
      |evalMode u p.1 x y| * |evalMode v p.2 x y| :=
    summable_mul_prod huabs hvabs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have huv : Summable fun p : ℕ × ℕ => evalMode u p.1 x y * evalMode v p.2 x y := by
    refine hprodsum.of_norm_bounded (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
  exact (Summable.tsum_mul_tsum hu hv huv).symm

theorem eval_mul {q : ℕ} {D : Domain1D} (u v : Wq q D) (x y : ℝ) :
    eval (u * v) x y = eval u x y * eval v x y := by
  unfold eval
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx]
    exact evalAt_mul u v ⟨x, hx⟩ y
  · simp only [dite_eq_right hx, mul_zero]

theorem evalMode_mulRadial {q : ℕ} {D : Domain1D}
    (b : ContinuousMap (Set.Icc D.a D.b) ℝ) (u : Wq q D) (k : ℕ)
    (x : Set.Icc D.a D.b) (y : ℝ) :
    evalMode (mulRadial b u) k x y = b x * evalMode u k x y := by
  unfold evalMode
  rw [mulRadial_coeffC, mulRadial_coeffS]
  simp only [ContinuousMap.mul_apply]
  ring

theorem eval_mulRadial {q : ℕ} {D : Domain1D}
    (b : ContinuousMap (Set.Icc D.a D.b) ℝ) (u : Wq q D) (x y : ℝ) :
    eval (mulRadial b u) x y =
      (if hx : x ∈ Set.Icc D.a D.b then b ⟨x, hx⟩ else 0) * eval u x y := by
  unfold eval
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx]
    unfold evalAt
    simp_rw [evalMode_mulRadial]
    rw [tsum_mul_left]
  · simp only [dite_eq_right hx, mul_zero]

theorem eval_add {q : ℕ} {D : Domain1D} (u v : Wq q D) (x y : ℝ) :
    eval (u + v) x y = eval u x y + eval v x y := by
  unfold eval
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx]
    exact evalAt_add u v ⟨x, hx⟩ y
  · simp only [dite_eq_right hx, add_zero]

theorem eval_sub {q : ℕ} {D : Domain1D} (u v : Wq q D) (x y : ℝ) :
    eval (u - v) x y = eval u x y - eval v x y := by
  unfold eval
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx]
    rw [sub_eq_add_neg]
    unfold evalAt
    simp_rw [evalMode_add]
    have hu := summable_evalMode u ⟨x, hx⟩ y
    have hv := summable_evalMode (-v) ⟨x, hx⟩ y
    rw [Summable.tsum_add hu hv]
    have hneg : (∑' k, evalMode (-v) k ⟨x, hx⟩ y) =
        -∑' k, evalMode v k ⟨x, hx⟩ y := by
      have : ∀ k, evalMode (-v) k ⟨x, hx⟩ y = -evalMode v k ⟨x, hx⟩ y := by
        intro k
        unfold evalMode
        have hc : coeffC (-v) k = -coeffC v k := by
          ext z; simp [coeffC]
        have hs : coeffS (-v) k = -coeffS v k := by
          ext z; simp [coeffS]
        rw [hc, hs]
        simp only [ContinuousMap.neg_apply]
        ring
      simp_rw [this]
      rw [tsum_neg]
    rw [hneg]
    ring
  · simp only [dite_eq_right hx, sub_zero]

theorem eval_smul {q : ℕ} {D : Domain1D} (c : ℝ) (u : Wq q D) (x y : ℝ) :
    eval (c • u) x y = c * eval u x y := by
  unfold eval
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx]
    exact evalAt_smul c u ⟨x, hx⟩ y
  · simp only [dite_eq_right hx, mul_zero]


/-! ### Closed-side coefficient maps and modal resolution -/

/-- Continuous maps on the closed interval `[D.a,D.b]`. -/
abbrev CC (D : Domain1D) : Type := ContinuousMap (Set.Icc D.a D.b) ℝ

/-- Extension of a closed-interval continuous function by zero outside. -/
def closedFun {D : Domain1D} (f : CC D) : ℝ → ℝ :=
  fun x => if hx : x ∈ Set.Icc D.a D.b then f ⟨x, hx⟩ else 0

theorem continuousOn_closedFun {D : Domain1D} (f : CC D) :
    ContinuousOn (closedFun f) (Set.Icc D.a D.b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun x : Set.Icc D.a D.b => closedFun f x.1
  simpa [closedFun] using f.continuous

/-- Restriction of a continuous closed-interval function to a `ContinuousMap`. -/
def closedMap {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc D.a D.b)) : CC D :=
  ⟨fun x => f x.1, by
    have h := (continuousOn_iff_continuous_domRestrict).mp hf
    convert h using 1
    ext x
    rfl⟩

@[simp] theorem closedMap_apply {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc D.a D.b)) (x : Set.Icc D.a D.b) :
    closedMap hf x = f x.1 := rfl

/-- Version of `closedMap` for a continuity statement on `D.closed`. -/
def closedMapClosed {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) : CC D :=
  closedMap (by simpa only [M7a1D.Domain1D.closed] using hf)

@[simp] theorem closedMapClosed_apply {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) (x : Set.Icc D.a D.b) :
    closedMapClosed hf x = f x.1 := rfl

/-- Boundary Fourier data in the weighted algebra. -/
structure BoundaryModes (q : ℕ) (D : Domain1D) where
  lC : ℕ → ℝ
  lS : ℕ → ℝ
  rC : ℕ → ℝ
  rS : ℕ → ℝ
  summable : Summable fun k => weight q k * (|lC k| + |lS k| + |rC k| + |rS k|)

/-- Zero boundary data. -/
def zeroBoundary (q : ℕ) (D : Domain1D) : BoundaryModes q D where
  lC := fun _ => 0
  lS := fun _ => 0
  rC := fun _ => 0
  rS := fun _ => 0
  summable := by simp

/-- Weighted boundary norm. -/
def bdyNorm {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) : ℝ :=
  ∑' k, weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|)

theorem bdyNorm_nonneg {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) : 0 ≤ bdyNorm B := by
  unfold bdyNorm
  exact tsum_nonneg fun k => mul_nonneg (weight_nonneg _ _) (by positivity)

theorem summable_bdy_abs {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) :
    Summable fun k => |B.lC k| + |B.lS k| + |B.rC k| + |B.rS k| := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) B.summable
  have hw := weight_one_le q k
  have hnon : 0 ≤ |B.lC k| + |B.lS k| + |B.rC k| + |B.rS k| := by positivity
  calc
    _ = 1 * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) := by ring
    _ ≤ weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) :=
      mul_le_mul_of_nonneg_right hw hnon

/-- Left boundary function encoded by the boundary modes. -/
def bdyLeftFun {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) (y : ℝ) : ℝ :=
  ∑' k, (B.lC k * Real.cos ((k : ℝ) * y) + B.lS k * Real.sin ((k : ℝ) * y))

/-- Right boundary function encoded by the boundary modes. -/
def bdyRightFun {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) (y : ℝ) : ℝ :=
  ∑' k, (B.rC k * Real.cos ((k : ℝ) * y) + B.rS k * Real.sin ((k : ℝ) * y))

theorem summable_bdy_left_terms {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) (y : ℝ) :
    Summable fun k => B.lC k * Real.cos ((k : ℝ) * y) + B.lS k * Real.sin ((k : ℝ) * y) := by
  have h := summable_bdy_abs B
  refine Summable.of_norm_bounded (h.mul_left (1 : ℝ)) (fun k => ?_)
  rw [Real.norm_eq_abs]
  calc
    |B.lC k * Real.cos ((k : ℝ) * y) + B.lS k * Real.sin ((k : ℝ) * y)|
        ≤ |B.lC k * Real.cos ((k : ℝ) * y)| + |B.lS k * Real.sin ((k : ℝ) * y)| := abs_add_le _ _
    _ = |B.lC k| * |Real.cos ((k : ℝ) * y)| + |B.lS k| * |Real.sin ((k : ℝ) * y)| := by
      rw [abs_mul, abs_mul]
    _ ≤ |B.lC k| * 1 + |B.lS k| * 1 := by
      gcongr
      · exact Real.abs_cos_le_one _
      · exact Real.abs_sin_le_one _
    _ = |B.lC k| + |B.lS k| := by ring
    _ ≤ 1 * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) := by
      have : 0 ≤ |B.rC k| + |B.rS k| := by positivity
      linarith

theorem summable_bdy_right_terms {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) (y : ℝ) :
    Summable fun k => B.rC k * Real.cos ((k : ℝ) * y) + B.rS k * Real.sin ((k : ℝ) * y) := by
  have h := summable_bdy_abs B
  refine Summable.of_norm_bounded (h.mul_left (1 : ℝ)) (fun k => ?_)
  rw [Real.norm_eq_abs]
  calc
    |B.rC k * Real.cos ((k : ℝ) * y) + B.rS k * Real.sin ((k : ℝ) * y)|
        ≤ |B.rC k * Real.cos ((k : ℝ) * y)| + |B.rS k * Real.sin ((k : ℝ) * y)| := abs_add_le _ _
    _ = |B.rC k| * |Real.cos ((k : ℝ) * y)| + |B.rS k| * |Real.sin ((k : ℝ) * y)| := by
      rw [abs_mul, abs_mul]
    _ ≤ |B.rC k| * 1 + |B.rS k| * 1 := by
      gcongr
      · exact Real.abs_cos_le_one _
      · exact Real.abs_sin_le_one _
    _ = |B.rC k| + |B.rS k| := by ring
    _ ≤ 1 * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) := by
      have : 0 ≤ |B.lC k| + |B.lS k| := by positivity
      linarith

theorem bdyLeftFun_periodic {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) :
    Periodic (bdyLeftFun B) (2 * Real.pi) := by
  intro y
  unfold bdyLeftFun
  apply tsum_congr
  intro k
  rw [mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem bdyRightFun_periodic {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) :
    Periodic (bdyRightFun B) (2 * Real.pi) := by
  intro y
  unfold bdyRightFun
  apply tsum_congr
  intro k
  rw [mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-! ### Modal one-dimensional resolution and uniform bounds -/

/-- Chosen classical solution of the modal BVP
`-ν w'' + drift(x) w' + (c + ν k²) w = h` with endpoints `l,r`. -/
noncomputable def modalAmp {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) : ℝ → ℝ :=
  Classical.choose (elliptic_1d_drift_linear_exists_unique (D := D) (ν := ν)
    (a := fun x => -drift x) (b := fun _ => c + ν * (k : ℝ) ^ 2)
    (g := closedFun h) (ga := l) (gb := r) hν hdrift.neg continuousOn_const
    (fun x _ => by
      have hβ : 0 < c + ν * (k : ℝ) ^ 2 := by positivity
      exact hβ.le)
    (continuousOn_closedFun h))

theorem modalAmp_isSolution {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) :
    IsDriftLinearDirichlet D ν (fun x => -drift x) (fun _ => c + ν * (k : ℝ) ^ 2)
      (closedFun h) l r (modalAmp hν hc drift hdrift k h l r) :=
  (Classical.choose_spec (elliptic_1d_drift_linear_exists_unique (D := D) (ν := ν)
    (a := fun x => -drift x) (b := fun _ => c + ν * (k : ℝ) ^ 2)
    (g := closedFun h) (ga := l) (gb := r) hν hdrift.neg continuousOn_const
    (fun x _ => by
      have hβ : 0 < c + ν * (k : ℝ) ^ 2 := by positivity
      exact hβ.le)
    (continuousOn_closedFun h))).1

/-- The closed-side `C²` jet of the chosen modal solution. -/
noncomputable def modalJet {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) :
    StrongSpaceC2On D (modalAmp hν hc drift hdrift k h l r) :=
  Classical.choose (modalAmp_isSolution hν hc drift hdrift k h l r)

theorem modalAmp_left {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) :
    modalAmp hν hc drift hdrift k h l r D.a = l :=
  (Classical.choose_spec (modalAmp_isSolution hν hc drift hdrift k h l r)).1

theorem modalAmp_right {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) :
    modalAmp hν hc drift hdrift k h l r D.b = r :=
  (Classical.choose_spec (modalAmp_isSolution hν hc drift hdrift k h l r)).2.1

theorem modalAmp_equation {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) {x : ℝ} (hx : x ∈ D.interior) :
    -ν * (modalJet hν hc drift hdrift k h l r).fxx x +
        drift x * (modalJet hν hc drift hdrift k h l r).fx x +
        (c + ν * (k : ℝ) ^ 2) * modalAmp hν hc drift hdrift k h l r x =
      closedFun h x := by
  let J := modalJet hν hc drift hdrift k h l r
  have H := (Classical.choose_spec (modalAmp_isSolution hν hc drift hdrift k h l r)).2.2 x hx
  change -ν * J.fxx x - (-drift x) * J.fx x + (c + ν * (k : ℝ) ^ 2) *
      modalAmp hν hc drift hdrift k h l r x = closedFun h x at H
  change -ν * J.fxx x + drift x * J.fx x + (c + ν * (k : ℝ) ^ 2) *
      modalAmp hν hc drift hdrift k h l r x = closedFun h x
  have H' : -ν * J.fxx x + drift x * J.fx x + (c + ν * (k : ℝ) ^ 2) *
      modalAmp hν hc drift hdrift k h l r x = closedFun h x := by
    linear_combination H
  exact H' 

theorem modalAmp_continuousOn {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) :
    ContinuousOn (modalAmp hν hc drift hdrift k h l r) (Set.Icc D.a D.b) :=
  (modalJet hν hc drift hdrift k h l r).continuousOn

theorem modalJet_continuousOn_fx {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) :
    ContinuousOn (modalJet hν hc drift hdrift k h l r).fx (Set.Icc D.a D.b) :=
  (modalJet hν hc drift hdrift k h l r).continuousOn_fx

/-- Uniform maximum-principle bound for a modal solution, independent of `k`
and of `ν`. -/
theorem modalAmp_abs_le {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) {x : ℝ} (hx : x ∈ Set.Icc D.a D.b) :
    |modalAmp hν hc drift hdrift k h l r x| ≤ max |l| |r| + ‖h‖ / c := by
  let M := max |l| |r| + ‖h‖ / c
  let β := c + ν * (k : ℝ) ^ 2
  have hM0 : 0 ≤ max |l| |r| := le_max_of_le_left (abs_nonneg l)
  have hT0 : 0 ≤ ‖h‖ := norm_nonneg h
  have hM : 0 ≤ M := add_nonneg hM0 (div_nonneg hT0 hc.le)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have ha := hdrift.continuousOn.neg
  have hw_cont : ContinuousOn (fun x => modalAmp hν hc drift hdrift k h l r x)
      (Set.Icc D.a D.b) := modalAmp_continuousOn hν hc drift hdrift k h l r
  let hJ := modalJet hν hc drift hdrift k h l r
  have hsource (z : ℝ) (hz : z ∈ Set.Icc D.a D.b) :
      |closedFun h z| ≤ ‖h‖ := by
    dsimp [closedFun]
    rw [dite_eq_left hz]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h ⟨z, hz⟩
  have hβM : ‖h‖ ≤ β * M := by
    have hcM : c * M = c * max |l| |r| + ‖h‖ := by
      dsimp [M]
      field_simp [hc.ne']
    have hc_le_beta : c ≤ β := by
      dsimp [β]
      have hk2 : 0 ≤ ν * (k : ℝ) ^ 2 := mul_nonneg hν.le (sq_nonneg _)
      linarith
    have hge : c * M ≤ β * M := mul_le_mul_of_nonneg_right hc_le_beta hM
    have hmax_nonneg : 0 ≤ max |l| |r| := hM0
    have hcM_ge : ‖h‖ ≤ c * M := by
      have hc' : 0 ≤ c * max |l| |r| := mul_nonneg hc.le hmax_nonneg
      linarith
    linarith
  have hlow := elliptic_1d_drift_weak_comparison (D := D) (ν := ν)
    (a := fun x => -drift x) (b := fun _ => β) hν ha
    (fun x hx' => hβ) (StrongSpaceC2On.constant D (-M)) hJ
    (hends := ⟨by
      rw [modalAmp_left]
      have h3 : 0 ≤ ‖h‖ / c := div_nonneg hT0 hc.le
      have hMge : max |l| |r| ≤ M := by dsimp [M]; linarith
      have h1 : -l ≤ |l| := neg_le_abs l
      have h2 : |l| ≤ max |l| |r| := le_max_left _ _
      linarith,
      by
      rw [modalAmp_right]
      have h3 : 0 ≤ ‖h‖ / c := div_nonneg hT0 hc.le
      have hMge : max |l| |r| ≤ M := by dsimp [M]; linarith
      have h1 : -r ≤ |r| := neg_le_abs r
      have h2 : |r| ≤ max |l| |r| := le_max_right _ _
      linarith⟩)
    (hres := fun z hz => by
      change -ν * (0 : ℝ) - (-drift z) * (0 : ℝ) + β * (-M) ≤
        -ν * hJ.fxx z - (-drift z) * hJ.fx z + β * modalAmp hν hc drift hdrift k h l r z
      simp only [mul_zero, sub_zero, zero_add]
      have heq : -ν * (modalJet hν hc drift hdrift k h l r).fxx z -
          (-drift z) * (modalJet hν hc drift hdrift k h l r).fx z +
          β * modalAmp hν hc drift hdrift k h l r z = closedFun h z := by
        have h0 := modalAmp_equation hν hc drift hdrift k h l r hz
        dsimp only [β] at h0 ⊢
        ring_nf at h0 ⊢
        exact h0
      dsimp only [hJ] at *
      rw [show β * (-M) = -(β * M) by ring, heq]
      have hs := (abs_le.mp (hsource z (Ioo_subset_Icc_self hz))).1
      have hneg : -(β * M) ≤ -‖h‖ := neg_le_neg hβM
      linarith)
  have hhi := elliptic_1d_drift_weak_comparison (D := D) (ν := ν)
    (a := fun x => -drift x) (b := fun _ => β) hν ha
    (fun x hx' => hβ) hJ (StrongSpaceC2On.constant D M)
    (hends := ⟨by
      rw [modalAmp_left]
      have h1 : l ≤ |l| := le_abs_self l
      have h2 : |l| ≤ max |l| |r| := le_max_left _ _
      have h3 : 0 ≤ ‖h‖ / c := div_nonneg hT0 hc.le
      linarith,
      by
      rw [modalAmp_right]
      have h1 : r ≤ |r| := le_abs_self r
      have h2 : |r| ≤ max |l| |r| := le_max_right _ _
      have h3 : 0 ≤ ‖h‖ / c := div_nonneg hT0 hc.le
      linarith⟩)
    (hres := fun z hz => by
      change -ν * hJ.fxx z - (-drift z) * hJ.fx z + β * modalAmp hν hc drift hdrift k h l r z ≤
        -ν * (0 : ℝ) - (-drift z) * (0 : ℝ) + β * M
      simp only [mul_zero, sub_zero, zero_add]
      have heq : -ν * (modalJet hν hc drift hdrift k h l r).fxx z -
          (-drift z) * (modalJet hν hc drift hdrift k h l r).fx z +
          β * modalAmp hν hc drift hdrift k h l r z = closedFun h z := by
        have h0 := modalAmp_equation hν hc drift hdrift k h l r hz
        dsimp only [β] at h0 ⊢
        ring_nf at h0 ⊢
        exact h0
      dsimp only [hJ] at *
      rw [heq]
      have hs := (abs_le.mp (hsource z (Ioo_subset_Icc_self hz))).2
      linarith [hs, hβM])
  have h1 := hlow x hx
  have h2 := hhi x hx
  change -M ≤ modalAmp hν hc drift hdrift k h l r x at h1
  change modalAmp hν hc drift hdrift k h l r x ≤ M at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Linear inverse on `Wq` with `ν`-uniform operator bound -/

theorem norm_closedMap_modal_le {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) :
    ‖closedMap (modalAmp_continuousOn hν hc drift hdrift k h l r)‖ ≤
      max |l| |r| + ‖h‖ / c := by
  have hnon : 0 ≤ max |l| |r| + ‖h‖ / c :=
    add_nonneg (le_max_of_le_left (abs_nonneg l)) (div_nonneg (norm_nonneg h) hc.le)
  rw [ContinuousMap.norm_le _ hnon]
  intro x
  rw [Real.norm_eq_abs, closedMap_apply]
  exact modalAmp_abs_le hν hc drift hdrift k h l r x.2

noncomputable def linCoeffC {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (source : Wq q D) (B : BoundaryModes q D) : CC D :=
  closedMap (modalAmp_continuousOn hν hc drift hdrift k (coeffC source k) (B.lC k) (B.rC k))

noncomputable def linCoeffS {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (source : Wq q D) (B : BoundaryModes q D) : CC D :=
  closedMap (modalAmp_continuousOn hν hc drift hdrift k (coeffS source k) (B.lS k) (B.rS k))

theorem norm_linCoeffC_le {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (source : Wq q D) (B : BoundaryModes q D) :
    ‖linCoeffC hν hc drift hdrift k source B‖ ≤
      max |B.lC k| |B.rC k| + ‖coeffC source k‖ / c := by
  unfold linCoeffC
  exact norm_closedMap_modal_le hν hc drift hdrift k (coeffC source k) (B.lC k) (B.rC k)

theorem norm_linCoeffS_le {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (source : Wq q D) (B : BoundaryModes q D) :
    ‖linCoeffS hν hc drift hdrift k source B‖ ≤
      max |B.lS k| |B.rS k| + ‖coeffS source k‖ / c := by
  unfold linCoeffS
  exact norm_closedMap_modal_le hν hc drift hdrift k (coeffS source k) (B.lS k) (B.rS k)

theorem summable_linCoeffs {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D)
    (B : BoundaryModes q D) :
    Summable fun k => weight q k *
      (‖linCoeffC hν hc drift hdrift k source B‖ +
        ‖linCoeffS hν hc drift hdrift k source B‖) := by
  let g : ℕ → ℝ := fun k =>
    weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
      (1 / c) * (weight q k * (‖coeffC source k‖ + ‖coeffS source k‖))
  have hg : Summable g := by
    have h1 : Summable fun k =>
        (1 / c) * (weight q k * (‖coeffC source k‖ + ‖coeffS source k‖)) :=
      (summable_weighted source).mul_left (1 / c)
    exact B.summable.add h1
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hg
  · exact mul_nonneg (weight_nonneg _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · have hC := norm_linCoeffC_le hν hc drift hdrift k source B
    have hS := norm_linCoeffS_le hν hc drift hdrift k source B
    have hmaxC : max |B.lC k| |B.rC k| ≤ |B.lC k| + |B.rC k| :=
      max_le (by linarith [abs_nonneg (B.rC k)]) (by linarith [abs_nonneg (B.lC k)])
    have hmaxS : max |B.lS k| |B.rS k| ≤ |B.lS k| + |B.rS k| :=
      max_le (by linarith [abs_nonneg (B.rS k)]) (by linarith [abs_nonneg (B.lS k)])
    have hsum : ‖linCoeffC hν hc drift hdrift k source B‖ +
        ‖linCoeffS hν hc drift hdrift k source B‖ ≤
        (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
          (‖coeffC source k‖ + ‖coeffS source k‖) / c := by
      have h1 : max |B.lC k| |B.rC k| + ‖coeffC source k‖ / c +
          (max |B.lS k| |B.rS k| + ‖coeffS source k‖ / c) ≤
          (|B.lC k| + |B.rC k|) + ‖coeffC source k‖ / c +
            ((|B.lS k| + |B.rS k|) + ‖coeffS source k‖ / c) := by
        linarith [hC, hS, hmaxC, hmaxS]
      have hre : (|B.lC k| + |B.rC k|) + ‖coeffC source k‖ / c +
          ((|B.lS k| + |B.rS k|) + ‖coeffS source k‖ / c) =
          (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
            (‖coeffC source k‖ + ‖coeffS source k‖) / c := by
        rw [add_div]; ring
      linarith
    have hw := weight_nonneg q k
    calc
      weight q k * (‖linCoeffC hν hc drift hdrift k source B‖ +
          ‖linCoeffS hν hc drift hdrift k source B‖)
          ≤ weight q k * ((|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
              (‖coeffC source k‖ + ‖coeffS source k‖) / c) :=
        mul_le_mul_of_nonneg_left hsum hw
      _ = weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
            (1 / c) * (weight q k * (‖coeffC source k‖ + ‖coeffS source k‖)) := by
        field_simp [hc.ne']

noncomputable def linSolution {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D)
    (B : BoundaryModes q D) : Wq q D :=
  ofCoeffs (linCoeffC hν hc drift hdrift · source B)
    (linCoeffS hν hc drift hdrift · source B)
    (summable_linCoeffs hν hc drift hdrift source B)

@[simp] theorem coeffC_linSolution {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D)
    (B : BoundaryModes q D) (k : ℕ) :
    coeffC (linSolution hν hc drift hdrift source B) k =
      linCoeffC hν hc drift hdrift k source B := by
  simp [linSolution]

@[simp] theorem coeffS_linSolution {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D)
    (B : BoundaryModes q D) (k : ℕ) :
    coeffS (linSolution hν hc drift hdrift source B) k =
      linCoeffS hν hc drift hdrift k source B := by
  simp [linSolution]

theorem norm_linSolution_le {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D)
    (B : BoundaryModes q D) :
    ‖linSolution hν hc drift hdrift source B‖ ≤ bdyNorm B + (1 / c) * ‖source‖ := by
  let g : ℕ → ℝ := fun k =>
    weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
      (1 / c) * (weight q k * (‖coeffC source k‖ + ‖coeffS source k‖))
  have hg2 : Summable fun k =>
      (1 / c) * (weight q k * (‖coeffC source k‖ + ‖coeffS source k‖)) :=
    (summable_weighted source).mul_left (1 / c)
  have hg : Summable g := B.summable.add hg2
  have hle : ∀ k, weight q k *
      (‖coeffC (linSolution hν hc drift hdrift source B) k‖ +
        ‖coeffS (linSolution hν hc drift hdrift source B) k‖) ≤ g k := by
    intro k
    simp only [coeffC_linSolution, coeffS_linSolution]
    have hC := norm_linCoeffC_le hν hc drift hdrift k source B
    have hS := norm_linCoeffS_le hν hc drift hdrift k source B
    have hmaxC : max |B.lC k| |B.rC k| ≤ |B.lC k| + |B.rC k| :=
      max_le (by linarith [abs_nonneg (B.rC k)]) (by linarith [abs_nonneg (B.lC k)])
    have hmaxS : max |B.lS k| |B.rS k| ≤ |B.lS k| + |B.rS k| :=
      max_le (by linarith [abs_nonneg (B.rS k)]) (by linarith [abs_nonneg (B.lS k)])
    have hsum : ‖linCoeffC hν hc drift hdrift k source B‖ +
        ‖linCoeffS hν hc drift hdrift k source B‖ ≤
        (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
          (‖coeffC source k‖ + ‖coeffS source k‖) / c := by
      have h1 : max |B.lC k| |B.rC k| + ‖coeffC source k‖ / c +
          (max |B.lS k| |B.rS k| + ‖coeffS source k‖ / c) ≤
          (|B.lC k| + |B.rC k|) + ‖coeffC source k‖ / c +
            ((|B.lS k| + |B.rS k|) + ‖coeffS source k‖ / c) := by
        linarith [hC, hS, hmaxC, hmaxS]
      have hre : (|B.lC k| + |B.rC k|) + ‖coeffC source k‖ / c +
          ((|B.lS k| + |B.rS k|) + ‖coeffS source k‖ / c) =
          (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
            (‖coeffC source k‖ + ‖coeffS source k‖) / c := by
        rw [add_div]; ring
      linarith
    have hw := weight_nonneg q k
    calc
      weight q k * (‖linCoeffC hν hc drift hdrift k source B‖ +
          ‖linCoeffS hν hc drift hdrift k source B‖)
          ≤ weight q k * ((|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
              (‖coeffC source k‖ + ‖coeffS source k‖) / c) :=
        mul_le_mul_of_nonneg_left hsum hw
      _ = g k := by
        dsimp [g]
        field_simp [hc.ne']
  have htsum := Summable.tsum_le_tsum hle (summable_weighted _) hg
  rw [norm_weighted]
  calc
    ∑' k, weight q k * (‖coeffC (linSolution hν hc drift hdrift source B) k‖ +
        ‖coeffS (linSolution hν hc drift hdrift source B) k‖)
        ≤ ∑' k, g k := htsum
    _ = bdyNorm B + (1 / c) * ‖source‖ := by
      dsimp [g]
      rw [Summable.tsum_add B.summable hg2]
      rw [Summable.tsum_mul_left (1 / c) (summable_weighted source)]
      rw [norm_weighted source]
      rfl

noncomputable def linInvZero {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D) : Wq q D :=
  linSolution hν hc drift hdrift source (zeroBoundary q D)

theorem bdyNorm_zeroBoundary {q : ℕ} {D : Domain1D} :
    bdyNorm (zeroBoundary q D) = 0 := by
  simp [bdyNorm, zeroBoundary]

theorem norm_linInvZero_le {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D) :
    ‖linInvZero hν hc drift hdrift source‖ ≤ (1 / c) * ‖source‖ := by
  unfold linInvZero
  have h := norm_linSolution_le hν hc drift hdrift source (zeroBoundary q D)
  rw [bdyNorm_zeroBoundary] at h
  linarith

/-! ### One-dimensional derivative interpolation and modal gradient bounds -/

private theorem strong_first_deriv_bound_sub {D : Domain1D} {w : ℝ → ℝ}
    (J : StrongSpaceC2On D w) {a b M0 M2 : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Icc D.a D.b)
    (h0 : ∀ z ∈ Set.Icc D.a D.b, |w z| ≤ M0)
    (h2 : ∀ z ∈ Set.Icc D.a D.b, |J.fxx z| ≤ M2) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    |J.fx x| ≤ 2 * M0 / (b - a) + (b - a) * M2 := by
  have hsubD : Set.Icc a b ⊆ D.closed := hsub
  have hi : ∀ t ∈ Set.Ioo a b, t ∈ D.interior := by
    intro t ht
    have htD := hsub (Set.Ioo_subset_Icc_self ht)
    have ta : D.a ≤ a := (hsub ⟨le_rfl, hab.le⟩).1
    have tb : b ≤ D.b := (hsub ⟨hab.le, le_rfl⟩).2
    exact ⟨lt_of_le_of_lt ta ht.1, lt_of_lt_of_le ht.2 tb⟩
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w J.fx hab
    (J.continuousOn.mono hsubD)
    (fun t ht => (J.toSpaceJet2On.interior_deriv t (hi t ht)).1)
  have hzD : z ∈ Set.Icc D.a D.b := hsub (Set.Ioo_subset_Icc_self hz)
  have hpoint : |J.fx z| ≤ 2 * M0 / (b - a) := by
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab)]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le
    exact (abs_sub _ _).trans (by
      have hb := h0 b (hsub ⟨hab.le, le_rfl⟩)
      have ha := h0 a (hsub ⟨le_rfl, hab.le⟩)
      linarith)
  have hdiff : |J.fx x - J.fx z| ≤ M2 * |x - z| := by
    have hxD : x ∈ Set.Icc D.a D.b := hsub hx
    rcases le_total z x with hzx | hxz
    · have H := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := J.fx) (f' := J.fxx) (a := z) (b := x) (C := M2)
        (fun t ht => by
          have htD : t ∈ Set.Icc D.a D.b :=
            Set.Icc_subset_Icc hzD.1 hxD.2 ht
          have hd := J.deriv2 t htD
          change HasDerivWithinAt J.fx (J.fxx t) (Set.Icc D.a D.b) t at hd
          exact hd.mono (Set.Icc_subset_Icc hzD.1 hxD.2))
        (fun t ht => (Real.norm_eq_abs _).trans_le
          (h2 t (Set.Icc_subset_Icc hzD.1 hxD.2 (Set.Ico_subset_Icc_self ht))))
        x ⟨hzx, le_rfl⟩
      rw [Real.norm_eq_abs] at H
      calc
        |J.fx x - J.fx z| ≤ M2 * (x - z) := H
        _ = M2 * |x - z| := by rw [abs_of_nonneg (sub_nonneg.mpr hzx)]
    · have H := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := J.fx) (f' := J.fxx) (a := x) (b := z) (C := M2)
        (fun t ht => by
          have htD : t ∈ Set.Icc D.a D.b :=
            Set.Icc_subset_Icc hxD.1 hzD.2 ht
          have hd := J.deriv2 t htD
          change HasDerivWithinAt J.fx (J.fxx t) (Set.Icc D.a D.b) t at hd
          exact hd.mono (Set.Icc_subset_Icc hxD.1 hzD.2))
        (fun t ht => (Real.norm_eq_abs _).trans_le
          (h2 t (Set.Icc_subset_Icc hxD.1 hzD.2 (Set.Ico_subset_Icc_self ht))))
        z ⟨hxz, le_rfl⟩
      rw [Real.norm_eq_abs] at H
      calc
        |J.fx x - J.fx z| = |J.fx z - J.fx x| := abs_sub_comm _ _
        _ ≤ M2 * (z - x) := H
        _ = M2 * |x - z| := by rw [abs_of_nonpos (sub_nonpos.mpr hxz)]; ring
  have hlen : |x - z| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
  calc
    |J.fx x| ≤ |J.fx z| + |J.fx x - J.fx z| := by
      calc
        |J.fx x| = |J.fx z + (J.fx x - J.fx z)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * M0 / (b - a) + M2 * |x - z| := add_le_add hpoint hdiff
    _ ≤ 2 * M0 / (b - a) + (b - a) * M2 := by
      have hM2 : 0 ≤ M2 := (abs_nonneg _).trans (h2 z hzD)
      nlinarith

/-- Arbitrary-interval first-derivative interpolation bound. -/
theorem strong_first_derivative_bound_D {D : Domain1D} {w : ℝ → ℝ}
    (J : StrongSpaceC2On D w) {η M0 M2 : ℝ} (hη : 0 < η) (hηL : η ≤ D.length)
    (h0 : ∀ z ∈ D.closed, |w z| ≤ M0)
    (h2 : ∀ z ∈ D.closed, |J.fxx z| ≤ M2) {x : ℝ} (hx : x ∈ D.closed) :
    |J.fx x| ≤ 2 * M0 / η + η * M2 := by
  have hηL' : η ≤ D.b - D.a := hηL
  have hx' : D.a ≤ x ∧ x ≤ D.b := hx
  by_cases hxle : x ≤ D.b - η
  · have hsub : Set.Icc x (x + η) ⊆ Set.Icc D.a D.b := by
      intro t ht
      refine ⟨?_, ?_⟩
      · exact hx'.1.trans ht.1
      · have ht2 : t ≤ x + η := ht.2
        have : x + η ≤ D.b := by linarith
        exact ht2.trans this
    have H := strong_first_deriv_bound_sub J (by linarith) hsub h0 h2
      (x := x) ⟨le_rfl, by linarith⟩
    simpa only [add_sub_cancel_left] using H
  · have hxge : D.b - η ≤ x := by linarith
    have hsub : Set.Icc (D.b - η) D.b ⊆ Set.Icc D.a D.b := by
      intro t ht
      refine ⟨?_, ht.2⟩
      have h1 : D.a ≤ D.b - η := by linarith [D.hab]
      exact h1.trans ht.1
    have H := strong_first_deriv_bound_sub J (by linarith) hsub h0 h2
      (x := x) ⟨hxge, hx'.2⟩
    have he : D.b - (D.b - η) = η := by ring
    rw [he] at H
    exact H

theorem modal_eta_pos {D : Domain1D} {ν A : ℝ} (hν : 0 < ν) (hA : 0 ≤ A) :
    0 < min (D.length / 2) (ν / (2 * (A + 1))) := by
  apply lt_min
  · exact half_pos D.length_pos
  · positivity

theorem modal_eta_le_length (D : Domain1D) {ν A : ℝ} :
    min (D.length / 2) (ν / (2 * (A + 1))) ≤ D.length := by
  have h1 : D.length / 2 ≤ D.length := by linarith [D.length_pos]
  exact (min_le_left _ _).trans h1

theorem modal_eta_drift {D : Domain1D} {ν A : ℝ} (hν : 0 < ν) (hA : 0 ≤ A) :
    A * min (D.length / 2) (ν / (2 * (A + 1))) ≤ ν / 2 := by
  calc
    A * min (D.length / 2) (ν / (2 * (A + 1)))
        ≤ A * (ν / (2 * (A + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hA
    _ = (A / (A + 1)) * (ν / 2) := by
      field_simp
    _ ≤ 1 * (ν / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_one (by linarith : (0 : ℝ) < A + 1)]
      linarith
    _ = ν / 2 := one_mul _

/-- Explicit first/second normal derivative bounds for a modal solution,
independent of the mode `k` in the form needed for absolute Fourier convergence. -/
theorem modalAmp_derivative_bounds {D : Domain1D} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) {A M0 T : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ D.closed, |drift x| ≤ A)
    (hM0 : 0 ≤ M0) (hM0b : ∀ x ∈ D.closed,
      |modalAmp hν hc drift hdrift k h l r x| ≤ M0)
    (hT0 : 0 ≤ T) (hTb : ∀ x ∈ D.closed, |closedFun h x| ≤ T) :
    let J := modalJet hν hc drift hdrift k h l r
    let η := min (D.length / 2) (ν / (2 * (A + 1)))
    let C := (2 / ν) * (A * (2 * M0 / η) + (c + ν * (k : ℝ) ^ 2) * M0 + T)
    (∀ x ∈ D.closed, |J.fx x| ≤ 2 * M0 / η + η * C) ∧
      (∀ x ∈ D.closed, |J.fxx x| ≤ C) := by
  intro J η C
  let β := c + ν * (k : ℝ) ^ 2
  have hβ : 0 < β := by
    dsimp [β]
    have hk2 : 0 ≤ ν * (k : ℝ) ^ 2 := mul_nonneg hν.le (sq_nonneg _)
    linarith
  have hη : 0 < η := modal_eta_pos hν hA0
  have hηL : η ≤ D.length := modal_eta_le_length D
  have hAeta : A * η ≤ ν / 2 := modal_eta_drift hν hA0
  have hD0non : 0 ≤ A * (2 * M0 / η) + β * M0 + T := by
    have h1 : 0 ≤ 2 * M0 / η := div_nonneg (by linarith) hη.le
    have h2 : 0 ≤ A * (2 * M0 / η) := mul_nonneg hA0 h1
    have h3 : 0 ≤ β * M0 := mul_nonneg hβ.le hM0
    linarith
  have hCnon : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (div_nonneg (by norm_num) hν.le) hD0non
  have hcont_fxx : ContinuousOn (fun x => |J.fxx x|) (Set.Icc D.a D.b) :=
    J.continuous_fxx.abs
  obtain ⟨z, hzD, hZmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := fun x => |J.fxx x|) ⟨D.a, le_rfl, D.hab.le⟩ hcont_fxx
  let Z := |J.fxx z|
  have hZ_bound : ∀ x ∈ D.closed, |J.fxx x| ≤ Z := by
    intro x hx
    exact hZmax hx
  have hZnon : 0 ≤ Z := abs_nonneg _
  have hfx_bound : ∀ x ∈ D.closed, |J.fx x| ≤ 2 * M0 / η + η * Z := by
    intro x hx
    exact strong_first_derivative_bound_D J hη hηL hM0b hZ_bound hx
  have hC_eq_D0 : ν * C = 2 * (A * (2 * M0 / η) + β * M0 + T) := by
    dsimp [C, β]
    field_simp [hν.ne']
  have hinterior : ∀ y ∈ D.interior, |J.fxx y| ≤ (C + Z) / 2 := by
    intro y hy
    have hy_closed : y ∈ D.closed := Set.Ioo_subset_Icc_self hy
    have heq := modalAmp_equation hν hc drift hdrift k h l r hy
    have heq' : ν * J.fxx y = drift y * J.fx y + β *
        modalAmp hν hc drift hdrift k h l r y - closedFun h y := by
      dsimp [β]
      linarith [heq]
    have hEqAbs : ν * |J.fxx y| = |drift y * J.fx y + β *
        modalAmp hν hc drift hdrift k h l r y - closedFun h y| := by
      calc
        ν * |J.fxx y| = |ν| * |J.fxx y| := by rw [abs_of_pos hν]
        _ = |ν * J.fxx y| := (abs_mul ν (J.fxx y)).symm
        _ = |drift y * J.fx y + β * modalAmp hν hc drift hdrift k h l r y -
            closedFun h y| := by rw [heq']
    have hbase : |drift y * J.fx y + β * modalAmp hν hc drift hdrift k h l r y -
        closedFun h y| ≤
        A * (2 * M0 / η + η * Z) + β * M0 + T := by
      have htri : |drift y * J.fx y + β * modalAmp hν hc drift hdrift k h l r y -
          closedFun h y| ≤
          |drift y * J.fx y| + |β * modalAmp hν hc drift hdrift k h l r y| +
            |closedFun h y| := by
        calc
          _ ≤ |drift y * J.fx y + β * modalAmp hν hc drift hdrift k h l r y| +
              |closedFun h y| := abs_sub _ _
          _ ≤ (|drift y * J.fx y| + |β * modalAmp hν hc drift hdrift k h l r y|) +
              |closedFun h y| := add_le_add (abs_add_le _ _) le_rfl
      have h1 : |drift y * J.fx y| ≤ A * (2 * M0 / η + η * Z) := by
        rw [abs_mul]
        exact mul_le_mul (hA y hy_closed) (hfx_bound y hy_closed) (abs_nonneg _) hA0
      have h2 : |β * modalAmp hν hc drift hdrift k h l r y| ≤ β * M0 := by
        rw [abs_mul, abs_of_pos hβ]
        exact mul_le_mul_of_nonneg_left (hM0b y hy_closed) hβ.le
      have h3 := hTb y hy_closed
      linarith
    have hZterm : A * (2 * M0 / η + η * Z) + β * M0 + T =
        (A * (2 * M0 / η) + β * M0 + T) + A * η * Z := by ring
    have hAZ : A * η * Z ≤ (ν / 2) * Z :=
      mul_le_mul_of_nonneg_right hAeta hZnon
    have hbound := hbase
    rw [hZterm] at hbound
    have hD0_le : A * (2 * M0 / η) + β * M0 + T ≤ ν * C / 2 := by
      rw [hC_eq_D0]
      linarith
    have hνabs : ν * |J.fxx y| ≤ ν * ((C + Z) / 2) := by
      rw [hEqAbs]
      calc
        |drift y * J.fx y + β * modalAmp hν hc drift hdrift k h l r y - closedFun h y|
            ≤ (A * (2 * M0 / η) + β * M0 + T) + A * η * Z := hbound
        _ ≤ ν * C / 2 + (ν / 2) * Z := add_le_add hD0_le hAZ
        _ = ν * ((C + Z) / 2) := by ring
    nlinarith [hν, hνabs]
  have hZleC : Z ≤ C := by
    by_contra! hgt
    have hZpos : 0 < Z := lt_of_le_of_lt hCnon hgt
    -- find an interior point with |J.fxx| > (C+Z)/2
    have hfind : ∃ y ∈ D.interior, (C + Z) / 2 < |J.fxx y| := by
      by_cases hza : z = D.a
      · subst z
        have hcont_at : ContinuousWithinAt (fun x => |J.fxx x|) (Set.Icc D.a D.b) D.a :=
          hcont_fxx.continuousWithinAt ⟨le_rfl, D.hab.le⟩
        obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuousWithinAt_iff.mp hcont_at)
          ((Z - C) / 2) (by linarith)
        let ub := min D.b (D.a + δ)
        have hub : D.a < ub := lt_min D.hab (by linarith)
        obtain ⟨y, hy1, hy2⟩ := exists_between hub
        have hyclosed : y ∈ Set.Icc D.a D.b :=
          ⟨hy1.le, (hy2.trans_le (min_le_left _ _)).le⟩
        have hydist : dist y D.a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hy1])]
          have hyδ : y < D.a + δ := hy2.trans_le (min_le_right _ _)
          linarith
        have happrox := hδ hyclosed hydist
        rw [Real.dist_eq] at happrox
        rw [abs_lt] at happrox
        have hZeq : |J.fxx D.a| = Z := rfl
        have hgt2 : (C + Z) / 2 < |J.fxx y| := by linarith [happrox.1, hZeq]
        refine ⟨y, ⟨hy1, (hy2.trans_le (min_le_left _ _))⟩, hgt2⟩
      · by_cases hzb : z = D.b
        · subst z
          have hcont_at : ContinuousWithinAt (fun x => |J.fxx x|) (Set.Icc D.a D.b) D.b :=
            hcont_fxx.continuousWithinAt ⟨D.hab.le, le_rfl⟩
          obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuousWithinAt_iff.mp hcont_at)
            ((Z - C) / 2) (by linarith)
          let lb := max D.a (D.b - δ)
          have hlb : lb < D.b := max_lt D.hab (by linarith)
          obtain ⟨y, hy1, hy2⟩ := exists_between hlb
          have hyclosed : y ∈ Set.Icc D.a D.b :=
            ⟨((le_max_left _ _).trans hy1.le), hy2.le⟩
          have hydist : dist y D.b < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hy2.le])]
            have hyδ : D.b - δ < y := (le_max_right _ _).trans_lt hy1
            linarith
          have happrox := hδ hyclosed hydist
          have hgt2 : (C + Z) / 2 < |J.fxx y| := by
            have hZeq : |J.fxx D.b| = Z := rfl
            rw [Real.dist_eq] at happrox
            rw [abs_lt] at happrox
            linarith [happrox.1, hZeq]
          refine ⟨y, ⟨((le_max_left _ _).trans_lt hy1), hy2⟩, hgt2⟩
        · have hzint : z ∈ D.interior := by
            refine ⟨lt_of_le_of_ne hzD.1 ?_, lt_of_le_of_ne hzD.2 ?_⟩
            · intro hz; exact hza hz.symm
            · intro hz; exact hzb hz
          refine ⟨z, hzint, ?_⟩
          have hZeq : |J.fxx z| = Z := rfl
          linarith
    obtain ⟨y, hyint, hygt⟩ := hfind
    have hle := hinterior y hyint
    linarith
  constructor
  · intro x hx
    have hfx := hfx_bound x hx
    have hZle := hZleC
    have hηnon : 0 ≤ η := hη.le
    nlinarith
  · intro x hx
    exact (hZ_bound x hx).trans hZleC

@[simp] theorem coeffC_zero {q : ℕ} {D : Domain1D} (k : ℕ) :
    coeffC (0 : Wq q D) k = 0 := by
  ext x
  simp [coeffC]

@[simp] theorem coeffS_zero {q : ℕ} {D : Domain1D} (k : ℕ) :
    coeffS (0 : Wq q D) k = 0 := by
  ext x
  simp [coeffS]

@[simp] theorem coeffC_linInvZero {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D) (k : ℕ) :
    coeffC (linInvZero hν hc drift hdrift source) k =
      closedMap (modalAmp_continuousOn hν hc drift hdrift k (coeffC source k) 0 0) := by
  simp [linInvZero, linCoeffC, zeroBoundary]

@[simp] theorem coeffS_linInvZero {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (source : Wq q D) (k : ℕ) :
    coeffS (linInvZero hν hc drift hdrift source) k =
      closedMap (modalAmp_continuousOn hν hc drift hdrift k (coeffS source k) 0 0) := by
  simp [linInvZero, linCoeffS, zeroBoundary]


theorem singleC_add {q : ℕ} {D : Domain1D} (m : ℕ) (f g : CC D) :
    singleC (q := q) (D := D) m (f + g) =
      singleC (q := q) (D := D) m f + singleC (q := q) (D := D) m g := by
  unfold singleC
  rw [← lp.single_add]
  congr 1
  exact smul_add (weight q m) f g

theorem singleS_add {q : ℕ} {D : Domain1D} (m : ℕ) (f g : CC D) :
    singleS (q := q) (D := D) m (f + g) =
      singleS (q := q) (D := D) m f + singleS (q := q) (D := D) m g := by
  unfold singleS
  rw [← lp.single_add]
  congr 1
  exact smul_add (weight q m) f g

private theorem pairTerm_add_left_lt {q : ℕ} {D : Domain1D} (u v z : Wq q D) (j k : ℕ)
    (hjk : j < k) :
    pairTerm (u + v) z j k = pairTerm u z j k + pairTerm v z j k := by
  unfold pairTerm
  rw [ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hjk]
  have e1 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffC z k - (coeffS (u + v) j) * coeffS z k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC v j * coeffC z k - coeffS v j * coeffS z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffC z k - (coeffS u j + coeffS v j) * coeffS z k = (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (coeffC v j * coeffC z k - coeffS v j * coeffS z k) := by ring
    rw [hr, smul_add]
  have e2 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffC z k + (coeffS (u + v) j) * coeffS z k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC v j * coeffC z k + coeffS v j * coeffS z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffC z k + (coeffS u j + coeffS v j) * coeffS z k = (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (coeffC v j * coeffC z k + coeffS v j * coeffS z k) := by ring
    rw [hr, smul_add]
  have e3 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffS z k + (coeffS (u + v) j) * coeffC z k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC v j * coeffS z k + coeffS v j * coeffC z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffS z k + (coeffS u j + coeffS v j) * coeffC z k = (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (coeffC v j * coeffS z k + coeffS v j * coeffC z k) := by ring
    rw [hr, smul_add]
  have e4 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffS z k - (coeffS (u + v) j) * coeffC z k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k - coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC v j * coeffS z k - coeffS v j * coeffC z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffS z k - (coeffS u j + coeffS v j) * coeffC z k = (coeffC u j * coeffS z k - coeffS u j * coeffC z k) + (coeffC v j * coeffS z k - coeffS v j * coeffC z k) := by ring
    rw [hr, smul_add]
  rw [e1, singleC_add, e2, singleC_add, e3, singleS_add, e4, singleS_add]
  abel

private theorem pairTerm_add_left_kj {q : ℕ} {D : Domain1D} (u v z : Wq q D) (j k : ℕ)
    (hjk : ¬ j < k) (hkj : k < j) :
    pairTerm (u + v) z j k = pairTerm u z j k + pairTerm v z j k := by
  unfold pairTerm
  rw [ite_eq_right hjk, ite_eq_left hkj, ite_eq_right hjk, ite_eq_left hkj, ite_eq_right hjk, ite_eq_left hkj]
  have e1 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffC z k - (coeffS (u + v) j) * coeffS z k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC v j * coeffC z k - coeffS v j * coeffS z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffC z k - (coeffS u j + coeffS v j) * coeffS z k = (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (coeffC v j * coeffC z k - coeffS v j * coeffS z k) := by ring
    rw [hr, smul_add]
  have e2 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffC z k + (coeffS (u + v) j) * coeffS z k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC v j * coeffC z k + coeffS v j * coeffS z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffC z k + (coeffS u j + coeffS v j) * coeffS z k = (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (coeffC v j * coeffC z k + coeffS v j * coeffS z k) := by ring
    rw [hr, smul_add]
  have e3 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffS z k + (coeffS (u + v) j) * coeffC z k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC v j * coeffS z k + coeffS v j * coeffC z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffS z k + (coeffS u j + coeffS v j) * coeffC z k = (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (coeffC v j * coeffS z k + coeffS v j * coeffC z k) := by ring
    rw [hr, smul_add]
  have e4 : (1 / 2 : ℝ) • ((coeffS (u + v) j) * coeffC z k - (coeffC (u + v) j) * coeffS z k) = (1 / 2 : ℝ) • (coeffS u j * coeffC z k - coeffC u j * coeffS z k) + (1 / 2 : ℝ) • (coeffS v j * coeffC z k - coeffC v j * coeffS z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffS u j + coeffS v j) * coeffC z k - (coeffC u j + coeffC v j) * coeffS z k = (coeffS u j * coeffC z k - coeffC u j * coeffS z k) + (coeffS v j * coeffC z k - coeffC v j * coeffS z k) := by ring
    rw [hr, smul_add]
  rw [e1, singleC_add, e2, singleC_add, e3, singleS_add, e4, singleS_add]
  abel

private theorem pairTerm_add_left_ne {q : ℕ} {D : Domain1D} (u v z : Wq q D) (j k : ℕ)
    (hjk : ¬ j < k) (hkj : ¬ k < j) :
    pairTerm (u + v) z j k = pairTerm u z j k + pairTerm v z j k := by
  unfold pairTerm
  rw [ite_eq_right hjk, ite_eq_right hkj, ite_eq_right hjk, ite_eq_right hkj, ite_eq_right hjk, ite_eq_right hkj]
  have e1 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffC z k - (coeffS (u + v) j) * coeffS z k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC v j * coeffC z k - coeffS v j * coeffS z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffC z k - (coeffS u j + coeffS v j) * coeffS z k = (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (coeffC v j * coeffC z k - coeffS v j * coeffS z k) := by ring
    rw [hr, smul_add]
  have e2 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffC z k + (coeffS (u + v) j) * coeffS z k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC v j * coeffC z k + coeffS v j * coeffS z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffC z k + (coeffS u j + coeffS v j) * coeffS z k = (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (coeffC v j * coeffC z k + coeffS v j * coeffS z k) := by ring
    rw [hr, smul_add]
  have e3 : (1 / 2 : ℝ) • ((coeffC (u + v) j) * coeffS z k + (coeffS (u + v) j) * coeffC z k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC v j * coeffS z k + coeffS v j * coeffC z k) := by
    rw [coeffC_add, coeffS_add]
    have hr : (coeffC u j + coeffC v j) * coeffS z k + (coeffS u j + coeffS v j) * coeffC z k = (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (coeffC v j * coeffS z k + coeffS v j * coeffC z k) := by ring
    rw [hr, smul_add]
  rw [e1, singleC_add, e2, singleC_add, e3, singleS_add]
  abel

private theorem pairTerm_add_left {q : ℕ} {D : Domain1D} (u v z : Wq q D) (j k : ℕ) :
    pairTerm (u + v) z j k = pairTerm u z j k + pairTerm v z j k := by
  by_cases hjk : j < k
  · exact pairTerm_add_left_lt u v z j k hjk
  · by_cases hkj : k < j
    · exact pairTerm_add_left_kj u v z j k hjk hkj
    · exact pairTerm_add_left_ne u v z j k hjk hkj


private theorem pairTerm_add_right_lt {q : ℕ} {D : Domain1D} (u z w : Wq q D) (j k : ℕ)
    (hjk : j < k) :
    pairTerm u (z + w) j k = pairTerm u z j k + pairTerm u w j k := by
  unfold pairTerm
  rw [ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hjk]
  have e1 : (1 / 2 : ℝ) • (coeffC u j * coeffC (z + w) k - coeffS u j * coeffS (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC u j * coeffC w k - coeffS u j * coeffS w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffC z k + coeffC w k) - coeffS u j * (coeffS z k + coeffS w k) = (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (coeffC u j * coeffC w k - coeffS u j * coeffS w k) := by ring
    rw [hr, smul_add]
  have e2 : (1 / 2 : ℝ) • (coeffC u j * coeffC (z + w) k + coeffS u j * coeffS (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC u j * coeffC w k + coeffS u j * coeffS w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffC z k + coeffC w k) + coeffS u j * (coeffS z k + coeffS w k) = (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (coeffC u j * coeffC w k + coeffS u j * coeffS w k) := by ring
    rw [hr, smul_add]
  have e3 : (1 / 2 : ℝ) • (coeffC u j * coeffS (z + w) k + coeffS u j * coeffC (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC u j * coeffS w k + coeffS u j * coeffC w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffS z k + coeffS w k) + coeffS u j * (coeffC z k + coeffC w k) = (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (coeffC u j * coeffS w k + coeffS u j * coeffC w k) := by ring
    rw [hr, smul_add]
  have e4 : (1 / 2 : ℝ) • (coeffC u j * coeffS (z + w) k - coeffS u j * coeffC (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k - coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC u j * coeffS w k - coeffS u j * coeffC w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffS z k + coeffS w k) - coeffS u j * (coeffC z k + coeffC w k) = (coeffC u j * coeffS z k - coeffS u j * coeffC z k) + (coeffC u j * coeffS w k - coeffS u j * coeffC w k) := by ring
    rw [hr, smul_add]
  rw [e1, singleC_add, e2, singleC_add, e3, singleS_add, e4, singleS_add]
  abel

private theorem pairTerm_add_right_kj {q : ℕ} {D : Domain1D} (u z w : Wq q D) (j k : ℕ)
    (hjk : ¬ j < k) (hkj : k < j) :
    pairTerm u (z + w) j k = pairTerm u z j k + pairTerm u w j k := by
  unfold pairTerm
  rw [ite_eq_right hjk, ite_eq_left hkj, ite_eq_right hjk, ite_eq_left hkj, ite_eq_right hjk, ite_eq_left hkj]
  have e1 : (1 / 2 : ℝ) • (coeffC u j * coeffC (z + w) k - coeffS u j * coeffS (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC u j * coeffC w k - coeffS u j * coeffS w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffC z k + coeffC w k) - coeffS u j * (coeffS z k + coeffS w k) = (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (coeffC u j * coeffC w k - coeffS u j * coeffS w k) := by ring
    rw [hr, smul_add]
  have e2 : (1 / 2 : ℝ) • (coeffC u j * coeffC (z + w) k + coeffS u j * coeffS (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC u j * coeffC w k + coeffS u j * coeffS w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffC z k + coeffC w k) + coeffS u j * (coeffS z k + coeffS w k) = (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (coeffC u j * coeffC w k + coeffS u j * coeffS w k) := by ring
    rw [hr, smul_add]
  have e3 : (1 / 2 : ℝ) • (coeffC u j * coeffS (z + w) k + coeffS u j * coeffC (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC u j * coeffS w k + coeffS u j * coeffC w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffS z k + coeffS w k) + coeffS u j * (coeffC z k + coeffC w k) = (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (coeffC u j * coeffS w k + coeffS u j * coeffC w k) := by ring
    rw [hr, smul_add]
  have e4 : (1 / 2 : ℝ) • (coeffS u j * coeffC (z + w) k - coeffC u j * coeffS (z + w) k) = (1 / 2 : ℝ) • (coeffS u j * coeffC z k - coeffC u j * coeffS z k) + (1 / 2 : ℝ) • (coeffS u j * coeffC w k - coeffC u j * coeffS w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffS u j * (coeffC z k + coeffC w k) - coeffC u j * (coeffS z k + coeffS w k) = (coeffS u j * coeffC z k - coeffC u j * coeffS z k) + (coeffS u j * coeffC w k - coeffC u j * coeffS w k) := by ring
    rw [hr, smul_add]
  rw [e1, singleC_add, e2, singleC_add, e3, singleS_add, e4, singleS_add]
  abel

private theorem pairTerm_add_right_ne {q : ℕ} {D : Domain1D} (u z w : Wq q D) (j k : ℕ)
    (hjk : ¬ j < k) (hkj : ¬ k < j) :
    pairTerm u (z + w) j k = pairTerm u z j k + pairTerm u w j k := by
  unfold pairTerm
  rw [ite_eq_right hjk, ite_eq_right hkj, ite_eq_right hjk, ite_eq_right hkj, ite_eq_right hjk, ite_eq_right hkj]
  have e1 : (1 / 2 : ℝ) • (coeffC u j * coeffC (z + w) k - coeffS u j * coeffS (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC u j * coeffC w k - coeffS u j * coeffS w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffC z k + coeffC w k) - coeffS u j * (coeffS z k + coeffS w k) = (coeffC u j * coeffC z k - coeffS u j * coeffS z k) + (coeffC u j * coeffC w k - coeffS u j * coeffS w k) := by ring
    rw [hr, smul_add]
  have e2 : (1 / 2 : ℝ) • (coeffC u j * coeffC (z + w) k + coeffS u j * coeffS (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (1 / 2 : ℝ) • (coeffC u j * coeffC w k + coeffS u j * coeffS w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffC z k + coeffC w k) + coeffS u j * (coeffS z k + coeffS w k) = (coeffC u j * coeffC z k + coeffS u j * coeffS z k) + (coeffC u j * coeffC w k + coeffS u j * coeffS w k) := by ring
    rw [hr, smul_add]
  have e3 : (1 / 2 : ℝ) • (coeffC u j * coeffS (z + w) k + coeffS u j * coeffC (z + w) k) = (1 / 2 : ℝ) • (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (1 / 2 : ℝ) • (coeffC u j * coeffS w k + coeffS u j * coeffC w k) := by
    rw [coeffC_add, coeffS_add]
    have hr : coeffC u j * (coeffS z k + coeffS w k) + coeffS u j * (coeffC z k + coeffC w k) = (coeffC u j * coeffS z k + coeffS u j * coeffC z k) + (coeffC u j * coeffS w k + coeffS u j * coeffC w k) := by ring
    rw [hr, smul_add]
  rw [e1, singleC_add, e2, singleC_add, e3, singleS_add]
  abel

private theorem pairTerm_add_right {q : ℕ} {D : Domain1D} (u z w : Wq q D) (j k : ℕ) :
    pairTerm u (z + w) j k = pairTerm u z j k + pairTerm u w j k := by
  by_cases hjk : j < k
  · exact pairTerm_add_right_lt u z w j k hjk
  · by_cases hkj : k < j
    · exact pairTerm_add_right_kj u z w j k hjk hkj
    · exact pairTerm_add_right_ne u z w j k hjk hkj

theorem mul_add_left {q : ℕ} {D : Domain1D} (u v z : Wq q D) :
    (u + v) * z = u * z + v * z := by
  change mul (u + v) z = mul u z + mul v z
  unfold mul
  have h2 := (summable_pairTerm u z).of_norm
  have h3 := (summable_pairTerm v z).of_norm
  rw [show (∑' p : ℕ × ℕ, pairTerm (u + v) z p.1 p.2) =
      ∑' p : ℕ × ℕ, (pairTerm u z p.1 p.2 + pairTerm v z p.1 p.2) from by
    apply tsum_congr
    intro p
    exact pairTerm_add_left u v z p.1 p.2]
  exact Summable.tsum_add h2 h3

theorem mul_add_right {q : ℕ} {D : Domain1D} (u v z : Wq q D) :
    u * (v + z) = u * v + u * z := by
  change mul u (v + z) = mul u v + mul u z
  unfold mul
  have h2 := (summable_pairTerm u v).of_norm
  have h3 := (summable_pairTerm u z).of_norm
  rw [show (∑' p : ℕ × ℕ, pairTerm u (v + z) p.1 p.2) =
      ∑' p : ℕ × ℕ, (pairTerm u v p.1 p.2 + pairTerm u z p.1 p.2) from by
    apply tsum_congr
    intro p
    exact pairTerm_add_right u v z p.1 p.2]
  exact Summable.tsum_add h2 h3

theorem mul_zero_left {q : ℕ} {D : Domain1D} (z : Wq q D) :
    (0 : Wq q D) * z = 0 := by
  have h := mul_add_left (0 : Wq q D) 0 z
  rw [add_zero] at h
  have h' : (0 : Wq q D) * z + 0 = (0 : Wq q D) * z + (0 : Wq q D) * z := by
    calc
      (0 : Wq q D) * z + 0 = (0 : Wq q D) * z := add_zero _
      _ = (0 : Wq q D) * z + (0 : Wq q D) * z := h
  have hc := add_left_cancel h'
  exact hc.symm

theorem mul_zero_right {q : ℕ} {D : Domain1D} (u : Wq q D) :
    u * (0 : Wq q D) = 0 := by
  have h := mul_add_right u (0 : Wq q D) 0
  rw [add_zero] at h
  have h' : u * (0 : Wq q D) + 0 = u * (0 : Wq q D) + u * (0 : Wq q D) := by
    calc
      u * (0 : Wq q D) + 0 = u * (0 : Wq q D) := add_zero _
      _ = u * (0 : Wq q D) + u * (0 : Wq q D) := h
  have hc := add_left_cancel h'
  exact hc.symm

theorem mul_neg_left {q : ℕ} {D : Domain1D} (u v : Wq q D) :
    (-u) * v = -(u * v) := by
  have h := mul_add_left u (-u) v
  rw [add_neg_cancel, mul_zero_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem mul_neg_right {q : ℕ} {D : Domain1D} (u v : Wq q D) :
    u * (-v) = -(u * v) := by
  have h := mul_add_right u v (-v)
  rw [add_neg_cancel, mul_zero_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem mul_sub_left {q : ℕ} {D : Domain1D} (u v z : Wq q D) :
    (u - v) * z = u * z - v * z := by
  rw [sub_eq_add_neg, mul_add_left, mul_neg_left, sub_eq_add_neg]

theorem mul_sub_right {q : ℕ} {D : Domain1D} (u v z : Wq q D) :
    u * (v - z) = u * v - u * z := by
  rw [sub_eq_add_neg, mul_add_right, mul_neg_right, sub_eq_add_neg]

/-! ### Extensionality and linearity of the zero-boundary inverse -/

theorem Wq.ext {q : ℕ} {D : Domain1D} {u v : Wq q D}
    (hC : ∀ k, coeffC u k = coeffC v k) (hS : ∀ k, coeffS u k = coeffS v k) : u = v := by
  apply lp.ext
  funext i
  rcases i with ⟨k, b⟩
  cases b
  · have hu : u (k, false) = weight q k • coeffC u k := by
      unfold coeffC
      rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
    have hv : v (k, false) = weight q k • coeffC v k := by
      unfold coeffC
      rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
    rw [hu, hv, hC k]
  · have hu : u (k, true) = weight q k • coeffS u k := by
      unfold coeffS
      rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
    have hv : v (k, true) = weight q k • coeffS v k := by
      unfold coeffS
      rw [smul_smul, mul_inv_cancel₀ (weight_pos q k).ne', one_smul]
    rw [hu, hv, hS k]

theorem closedFun_add {D : Domain1D} (f g : CC D) :
    closedFun (f + g) = fun x => closedFun f x + closedFun g x := by
  funext x
  unfold closedFun
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx, ContinuousMap.add_apply]
  · simp only [dite_eq_right hx, add_zero]

theorem closedFun_smul {D : Domain1D} (c : ℝ) (f : CC D) :
    closedFun (c • f) = fun x => c * closedFun f x := by
  funext x
  unfold closedFun
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx, ContinuousMap.smul_apply, smul_eq_mul]
  · simp only [dite_eq_right hx, mul_zero]

/-- Uniqueness of a classical modal solution with prescribed source and boundary values. -/
theorem modalAmp_unique {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h : CC D) (l r : ℝ) {w : ℝ → ℝ} (J : StrongSpaceC2On D w)
    (hwl : w D.a = l) (hwr : w D.b = r)
    (heq : ∀ x ∈ D.interior,
      -ν * J.fxx x + drift x * J.fx x + (c + ν * (k : ℝ) ^ 2) * w x = closedFun h x) :
    ∀ x ∈ D.closed, w x = modalAmp hν hc drift hdrift k h l r x := by
  let β := c + ν * (k : ℝ) ^ 2
  have hβ : 0 < β := by
    dsimp [β]
    have hk2 : 0 ≤ ν * (k : ℝ) ^ 2 := mul_nonneg hν.le (sq_nonneg _)
    linarith
  have hsol : IsDriftLinearDirichlet D ν (fun x => -drift x) (fun _ => β)
      (closedFun h) l r w := by
    refine ⟨J, hwl, hwr, fun x hx => ?_⟩
    have H := heq x hx
    dsimp only [β]
    linear_combination H
  have hspec := modalAmp_isSolution hν hc drift hdrift k h l r
  exact hsol.eqOn hν hdrift.continuousOn.neg (fun x _ => hβ.le) hspec

theorem modalAmp_eq_zero {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ) :
    ∀ x ∈ D.closed,
      modalAmp hν hc drift hdrift k (0 : CC D) 0 0 x = 0 := by
  intro x hx
  have hsol := modalAmp_unique hν hc drift hdrift k (0 : CC D) 0 0
    (StrongSpaceC2On.constant D 0) (by simp) (by simp)
    (by
      intro y hy
      have h0 : closedFun (0 : CC D) y = 0 := by
        unfold closedFun
        split_ifs <;> simp
      simp only [StrongSpaceC2On.constant]
      rw [h0]
      ring)
  have hxeq := hsol x hx
  simpa [StrongSpaceC2On.constant] using hxeq.symm

theorem modalAmp_add_zero {D : Domain1D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (k : ℕ)
    (h1 h2 : CC D) {x : ℝ} (hx : x ∈ Set.Icc D.a D.b) :
    modalAmp hν hc drift hdrift k h1 0 0 x +
        modalAmp hν hc drift hdrift k h2 0 0 x =
      modalAmp hν hc drift hdrift k (h1 + h2) 0 0 x := by
  let J1 := modalJet hν hc drift hdrift k h1 0 0
  let J2 := modalJet hν hc drift hdrift k h2 0 0
  let J12 := J1.addScaled J2 1
  have hsol := modalAmp_unique hν hc drift hdrift k (h1 + h2) 0 0 J12
    (by simp [modalAmp_left])
    (by simp [modalAmp_right])
    (by
      intro y hy
      have e1 := modalAmp_equation hν hc drift hdrift k h1 0 0 hy
      have e2 := modalAmp_equation hν hc drift hdrift k h2 0 0 hy
      have hsum : closedFun (h1 + h2) y = closedFun h1 y + closedFun h2 y := by
        rw [closedFun_add]
      dsimp only [J12, StrongSpaceC2On.addScaled, J1, J2]
      simp only [one_mul]
      rw [hsum]
      linear_combination e1 + e2)
  have hres := hsol x hx
  simpa only [J12, J1, J2, StrongSpaceC2On.addScaled, one_mul] using hres

theorem linInvZero_add {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (s1 s2 : Wq q D) :
    linInvZero hν hc drift hdrift (s1 + s2) =
      linInvZero hν hc drift hdrift s1 + linInvZero hν hc drift hdrift s2 := by
  refine Wq.ext (fun k => ?_) (fun k => ?_)
  · ext x
    rw [coeffC_add, coeffC_linInvZero, coeffC_linInvZero, coeffC_linInvZero]
    simp only [ContinuousMap.add_apply, closedMap_apply]
    rw [coeffC_add]
    exact (modalAmp_add_zero hν hc drift hdrift k (coeffC s1 k) (coeffC s2 k) x.2).symm
  · ext x
    rw [coeffS_add, coeffS_linInvZero, coeffS_linInvZero, coeffS_linInvZero]
    simp only [ContinuousMap.add_apply, closedMap_apply]
    rw [coeffS_add]
    exact (modalAmp_add_zero hν hc drift hdrift k (coeffS s1 k) (coeffS s2 k) x.2).symm

theorem linInvZero_zero {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) :
    linInvZero hν hc drift hdrift (0 : Wq q D) = 0 := by
  refine Wq.ext (fun k => ?_) (fun k => ?_)
  · ext x
    rw [coeffC_linInvZero, coeffC_zero, closedMap_apply]
    simpa using (modalAmp_eq_zero hν hc drift hdrift k x.1 x.2)
  · ext x
    rw [coeffS_linInvZero, coeffS_zero, closedMap_apply]
    simpa using (modalAmp_eq_zero hν hc drift hdrift k x.1 x.2)

theorem linInvZero_neg {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (s : Wq q D) :
    linInvZero hν hc drift hdrift (-s) = -linInvZero hν hc drift hdrift s := by
  have h := linInvZero_add hν hc drift hdrift s (-s)
  rw [add_neg_cancel, linInvZero_zero] at h
  have h' : linInvZero hν hc drift hdrift s + linInvZero hν hc drift hdrift (-s) = 0 := h.symm
  exact eq_neg_of_add_eq_zero_right h'

theorem linInvZero_sub {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b)) (s1 s2 : Wq q D) :
    linInvZero hν hc drift hdrift (s1 - s2) =
      linInvZero hν hc drift hdrift s1 - linInvZero hν hc drift hdrift s2 := by
  rw [sub_eq_add_neg, linInvZero_add, linInvZero_neg, sub_eq_add_neg]

/-! ### Abstract Banach fixed point for the semilinear equation -/

theorem norm_le_closedBall_iff {E : Type*} [NormedAddCommGroup E] {u : E} {R : ℝ} :
    u ∈ Metric.closedBall (0 : E) R ↔ ‖u‖ ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right]

/-- Abstract contraction step: if `N` is Lipschitz on the ball of radius `R`
and the linear base plus the reaction bound fits in the ball, then there is a
unique fixed point in the ball, independent of `ν > 0`. -/
theorem fixed_point_of_contraction {D : Domain1D} {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (drift : ℝ → ℝ)
    (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b))
    (F : Wq q D) (B : BoundaryModes q D) (N : Wq q D → Wq q D)
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hN_bound : ∀ u : Wq q D, ‖u‖ ≤ R → ‖N u‖ ≤ M)
    (hN_lip : ∀ u v : Wq q D, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖N u - N v‖ ≤ L * ‖u - v‖)
    (hRmap : ‖linSolution hν hc drift hdrift F B‖ + (1 / c) * M ≤ R)
    (hLc : L / c < 1) :
    ∃ uStar : Wq q D, ‖uStar‖ ≤ R ∧
      uStar = linSolution hν hc drift hdrift F B -
        linInvZero hν hc drift hdrift (N uStar) ∧
      (∀ v : Wq q D, ‖v‖ ≤ R →
        v = linSolution hν hc drift hdrift F B -
          linInvZero hν hc drift hdrift (N v) → v = uStar) := by
  let uLin := linSolution hν hc drift hdrift F B
  let S : Wq q D → Wq q D := fun h => linInvZero hν hc drift hdrift h
  let T : Wq q D → Wq q D := fun u => uLin - S (N u)
  have hmap : ∀ u : Wq q D, ‖u‖ ≤ R → ‖T u‖ ≤ R := by
    intro u hu
    have h1 : ‖T u‖ ≤ ‖uLin‖ + ‖S (N u)‖ := norm_sub_le _ _
    have h2 := norm_linInvZero_le hν hc drift hdrift (N u)
    have h3 := hN_bound u hu
    have h4 : (1 / c) * ‖N u‖ ≤ (1 / c) * M :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hM0 : 0 ≤ M := hM
    dsimp only [T, S, uLin]
    linarith
  have hT_lip : ∀ u v : Wq q D, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖T u - T v‖ ≤ (L / c) * ‖u - v‖ := by
    intro u v hu hv
    have hdiff : T u - T v = -(S (N u - N v)) := by
      dsimp only [T, S]
      rw [linInvZero_sub]
      abel
    rw [hdiff, norm_neg]
    have h1 := norm_linInvZero_le hν hc drift hdrift (N u - N v)
    have h2 := hN_lip u v hu hv
    have hcp : 0 ≤ 1 / c := by positivity
    calc
      ‖linInvZero hν hc drift hdrift (N u - N v)‖
          ≤ (1 / c) * ‖N u - N v‖ := h1
      _ ≤ (1 / c) * (L * ‖u - v‖) := mul_le_mul_of_nonneg_left h2 hcp
      _ = (L / c) * ‖u - v‖ := by ring
  let s : Set (Wq q D) := Metric.closedBall 0 R
  have h0mem : (0 : Wq q D) ∈ s := by
    rw [norm_le_closedBall_iff]
    simpa using hR
  let T' : s → s := fun u => ⟨T u.1, by
    rw [norm_le_closedBall_iff]
    exact hmap u.1 ((norm_le_closedBall_iff).mp u.2)⟩
  let θ : NNReal := ⟨L / c, div_nonneg hL hc.le⟩
  have hθ : θ < 1 := by
    change (L / c : ℝ) < 1
    exact hLc
  have hcontr : ContractingWith θ T' := by
    refine ⟨hθ, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖T u.1 - T v.1‖ ≤ (L / c) * ‖u.1 - v.1‖
    exact hT_lip u.1 v.1 ((norm_le_closedBall_iff).mp u.2)
      ((norm_le_closedBall_iff).mp v.2)
  have hcomp : CompleteSpace s :=
    (Metric.isClosed_closedBall.isComplete).completeSpace_coe
  have hne : Nonempty s := ⟨⟨0, h0mem⟩⟩
  let uStarS : s := ContractingWith.fixedPoint T' hcontr
  refine ⟨uStarS.1, (norm_le_closedBall_iff).mp uStarS.2, ?_, ?_⟩
  · have hfix := ContractingWith.fixedPoint_isFixedPt hcontr
    have hfix' : T uStarS.1 = uStarS.1 := congrArg Subtype.val hfix
    exact hfix'.symm
  · intro v hv hfixv
    let vs : s := ⟨v, (norm_le_closedBall_iff).mpr hv⟩
    have hfixed' : Function.IsFixedPt T' vs := by
      show T' vs = vs
      apply Subtype.ext
      exact hfixv.symm
    have heq : vs = ContractingWith.fixedPoint T' hcontr :=
      ContractingWith.fixedPoint_unique hcontr hfixed'
    exact congrArg Subtype.val heq

/-! ### Polynomial reactions and their Lipschitz bounds -/

/-- Iterated product `u^n` for `n ≥ 1`; `wpow u 0` is declared as zero and never used. -/
def wpow {q : ℕ} {D : Domain1D} (u : Wq q D) : ℕ → Wq q D
  | 0 => 0
  | n + 1 => Nat.rec u (fun _ acc => acc * u) n

@[simp] theorem wpow_one {q : ℕ} {D : Domain1D} (u : Wq q D) :
    wpow u 1 = u := rfl

theorem wpow_succ_succ {q : ℕ} {D : Domain1D} (u : Wq q D) (n : ℕ) :
    wpow u (n + 2) = wpow u (n + 1) * u := rfl

theorem eval_wpow {q : ℕ} {D : Domain1D} (u : Wq q D) {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    eval (wpow u n) x y = (eval u x y) ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [wpow_one]
    | succ n =>
      rw [wpow_succ_succ, eval_mul, ih (by omega)]
      rw [show (eval u x y) ^ (n + 1 + 1) = (eval u x y) ^ (n + 1) * eval u x y by
        rw [pow_succ]]

theorem norm_wpow_le {q : ℕ} {D : Domain1D} (u : Wq q D) {R : ℝ}
    (hu : ‖u‖ ≤ R) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    ‖wpow u n‖ ≤ R ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [wpow_one] using hu
    | succ n =>
      rw [wpow_succ_succ]
      calc
        ‖wpow u (n + 1) * u‖ ≤ ‖wpow u (n + 1)‖ * ‖u‖ := norm_mul_le_Wq _ _
        _ ≤ R ^ (n + 1) * R :=
          mul_le_mul (ih (by omega)) hu (norm_nonneg _) (by positivity)
        _ = R ^ (n + 2) := by
          rw [show R ^ (n + 2) = R ^ (n + 1) * R from by rw [pow_succ]]

theorem norm_wpow_sub_le {q : ℕ} {D : Domain1D} (u v : Wq q D) {R : ℝ}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hR : 0 ≤ R) (m : ℕ) :
    ‖wpow u (m + 1) - wpow v (m + 1)‖ ≤
      ((m : ℝ) + 1) * R ^ m * ‖u - v‖ := by
  induction m with
  | zero =>
    simp only [wpow_one, pow_zero, Nat.cast_zero, zero_add, one_mul]
    simp
  | succ m ih =>
    have hstep : wpow u (m + 2) - wpow v (m + 2) =
        (wpow u (m + 1) - wpow v (m + 1)) * u + wpow v (m + 1) * (u - v) := by
      change wpow u (m + 1) * u - wpow v (m + 1) * v = _
      rw [mul_sub_left, mul_sub_right]
      abel
    rw [hstep]
    have h1 : ‖(wpow u (m + 1) - wpow v (m + 1)) * u‖ ≤
        (((m : ℝ) + 1) * R ^ m * ‖u - v‖) * R := by
      have h := norm_mul_le_Wq (wpow u (m + 1) - wpow v (m + 1)) u
      have hih := ih
      have hnon : 0 ≤ R := hR
      exact h.trans (mul_le_mul hih hu (norm_nonneg _) (by positivity))
    have h2 : ‖wpow v (m + 1) * (u - v)‖ ≤ R ^ (m + 1) * ‖u - v‖ := by
      have h := norm_mul_le_Wq (wpow v (m + 1)) (u - v)
      have hpow := norm_wpow_le v hv hR (n := m + 1) (by omega)
      exact h.trans (mul_le_mul hpow (le_refl _) (norm_nonneg _) (by positivity))
    have hsum := norm_add_le ((wpow u (m + 1) - wpow v (m + 1)) * u)
      (wpow v (m + 1) * (u - v))
    have hRpow : R ^ (m + 1) = R ^ m * R := by rw [pow_succ]
    have hpow2 : R ^ (m + 2) = R ^ (m + 1) * R := by rw [pow_succ]
    calc
      ‖(wpow u (m + 1) - wpow v (m + 1)) * u + wpow v (m + 1) * (u - v)‖
          ≤ ‖(wpow u (m + 1) - wpow v (m + 1)) * u‖ +
              ‖wpow v (m + 1) * (u - v)‖ := hsum
      _ ≤ (((m : ℝ) + 1) * R ^ m * ‖u - v‖) * R + R ^ (m + 1) * ‖u - v‖ :=
        add_le_add h1 h2
      _ = (((m : ℝ) + 1) + 1) * R ^ (m + 1) * ‖u - v‖ := by
        rw [hRpow]
        ring
      _ = ((↑(m + 1) : ℝ) + 1) * R ^ (m + 1) * ‖u - v‖ := by
        push_cast
        ring

/-- Polynomial reaction `∑_{m<d} β_m u^{m+1}` in the Banach algebra. -/
noncomputable def polyReaction {q : ℕ} {D : Domain1D} (d : ℕ) (β : ℕ → Wq q D)
    (u : Wq q D) : Wq q D :=
  ∑ m ∈ Finset.range d, β m * wpow u (m + 1)

theorem eval_zero {q : ℕ} {D : Domain1D} (x y : ℝ) :
    eval (0 : Wq q D) x y = 0 := by
  unfold eval
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx]
    have hcoeff : ∀ k, evalMode (0 : Wq q D) k ⟨x, hx⟩ y = 0 := by
      intro k; simp [evalMode]
    simp only [evalAt]
    simp_rw [hcoeff]
    simp
  · simp only [dite_eq_right hx]

theorem eval_finset_sum {q : ℕ} {D : Domain1D} (s : Finset ℕ) (f : ℕ → Wq q D)
    (x y : ℝ) :
    eval (∑ i ∈ s, f i) x y = ∑ i ∈ s, eval (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

theorem eval_polyReaction {q : ℕ} {D : Domain1D} (d : ℕ) (β : ℕ → Wq q D)
    (u : Wq q D) (x y : ℝ) :
    eval (polyReaction d β u) x y =
      ∑ m ∈ Finset.range d, eval (β m) x y * (eval u x y) ^ (m + 1) := by
  unfold polyReaction
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [eval_mul, eval_wpow _ (by omega)]

theorem polyReaction_norm_le {q : ℕ} {D : Domain1D} (d : ℕ) (β : ℕ → Wq q D)
    (u : Wq q D) {R : ℝ} (hu : ‖u‖ ≤ R) (hR : 0 ≤ R) :
    ‖polyReaction d β u‖ ≤
      ∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1) := by
  unfold polyReaction
  calc
    ‖∑ m ∈ Finset.range d, β m * wpow u (m + 1)‖
        ≤ ∑ m ∈ Finset.range d, ‖β m * wpow u (m + 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1) := by
      apply Finset.sum_le_sum
      intro m hm
      have h := norm_mul_le_Wq (β m) (wpow u (m + 1))
      have hp := norm_wpow_le u hu hR (n := m + 1) (by omega)
      exact h.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

theorem polyReaction_lipschitz {q : ℕ} {D : Domain1D} (d : ℕ) (β : ℕ → Wq q D)
    (u v : Wq q D) {R : ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hR : 0 ≤ R) :
    ‖polyReaction d β u - polyReaction d β v‖ ≤
      (∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m)) * ‖u - v‖ := by
  unfold polyReaction
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ m ∈ Finset.range d,
      ‖β m * wpow u (m + 1) - β m * wpow v (m + 1)‖ ≤
        (‖β m‖ * (((m : ℝ) + 1) * R ^ m)) * ‖u - v‖ := by
    intro m hm
    rw [← mul_sub_right]
    have h := norm_mul_le_Wq (β m) (wpow u (m + 1) - wpow v (m + 1))
    have hsub := norm_wpow_sub_le u v hu hv hR m
    calc
      ‖β m * (wpow u (m + 1) - wpow v (m + 1))‖
          ≤ ‖β m‖ * ‖wpow u (m + 1) - wpow v (m + 1)‖ := h
      _ ≤ ‖β m‖ * ((((m : ℝ) + 1) * R ^ m) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
      _ = (‖β m‖ * (((m : ℝ) + 1) * R ^ m)) * ‖u - v‖ := by ring
  calc
    ‖∑ m ∈ Finset.range d, (β m * wpow u (m + 1) - β m * wpow v (m + 1))‖
        ≤ ∑ m ∈ Finset.range d, ‖β m * wpow u (m + 1) - β m * wpow v (m + 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range d, (‖β m‖ * (((m : ℝ) + 1) * R ^ m)) * ‖u - v‖ :=
      Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m)) * ‖u - v‖ := by
      rw [← Finset.sum_mul]

theorem polyReaction_lipschitz_const_nonneg {q : ℕ} {D : Domain1D} (d : ℕ)
    (β : ℕ → Wq q D) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ ∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m) := by
  apply Finset.sum_nonneg
  intro m hm
  exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hR m))

theorem polyReaction_norm_bound_const_nonneg {q : ℕ} {D : Domain1D} (d : ℕ)
    (β : ℕ → Wq q D) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ ∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1) := by
  apply Finset.sum_nonneg
  intro m hm
  exact mul_nonneg (norm_nonneg _) (pow_nonneg hR _)

/-! ### Termwise series regularity on general closed intervals -/

theorem abs_closedFun_le {D : Domain1D} (f : CC D) (x : ℝ) :
    |closedFun f x| ≤ ‖f‖ := by
  unfold closedFun
  by_cases hx : x ∈ Set.Icc D.a D.b
  · rw [dite_eq_left hx]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
  · rw [dite_eq_right hx, abs_zero]
    exact norm_nonneg _

theorem summable_coeff_k_mul {q : ℕ} {D : Domain1D} (hq : 1 ≤ q) (u : Wq q D) :
    Summable fun (k : ℕ) => (k : ℝ) * (‖coeffC u k‖ + ‖coeffS u k‖) := by
  refine Summable.of_nonneg_of_le (fun (k : ℕ) =>
    mul_nonneg (Nat.cast_nonneg k) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (fun k => ?_)
    (summable_weighted u)
  have hbase : 1 ≤ 1 + (k : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : (1 + (k : ℝ)) ^ 1 ≤ (1 + (k : ℝ)) ^ q :=
    pow_le_pow_right₀ hbase hq
  have hk : (k : ℝ) ≤ weight q k := by
    unfold weight
    calc
      (k : ℝ) ≤ 1 + (k : ℝ) := by linarith
      _ = (1 + (k : ℝ)) ^ 1 := by ring
      _ ≤ (1 + (k : ℝ)) ^ q := hpow
  exact mul_le_mul_of_nonneg_right hk (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem summable_coeff_k2_mul {q : ℕ} {D : Domain1D} (hq : 2 ≤ q) (u : Wq q D) :
    Summable fun (k : ℕ) => (k : ℝ) ^ 2 * (‖coeffC u k‖ + ‖coeffS u k‖) := by
  refine Summable.of_nonneg_of_le (fun (k : ℕ) =>
    mul_nonneg (sq_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (fun k => ?_)
    (summable_weighted u)
  have hbase : 1 ≤ 1 + (k : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : (1 + (k : ℝ)) ^ 2 ≤ (1 + (k : ℝ)) ^ q :=
    pow_le_pow_right₀ hbase hq
  have hk2 : (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 2 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hkw : (k : ℝ) ^ 2 ≤ weight q k := by
    unfold weight
    exact hk2.trans hpow
  exact mul_le_mul_of_nonneg_right hkw (add_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem normalD {D : Domain1D} {a b : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hd : ∀ k x, x ∈ D.interior → HasDerivAt (a k) (b k x) x)
    (hb : ∀ k x, x ∈ D.interior → |b k x| ≤ u k)
    {x : ℝ} (hx : x ∈ D.interior) (ha : Summable fun k => a k x) :
    HasDerivAt (fun z => ∑' k, a k z) (∑' k, b k x) x := by
  have hx' : x ∈ Set.Ioo D.a D.b := hx
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k z hz => hd k z hz)
    (fun k z hz => (Real.norm_eq_abs _).trans_le (hb k z hz)) hx' ha hx'

theorem csContinuousOnD {D : Domain1D} (δ : ℝ) {a : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hM : Summable M)
    (ha : ∀ k x, x ∈ D.closed → |a k x| ≤ M k)
    (hc : ∀ k, ContinuousOn (a k) D.closed) :
    ContinuousOn (fun p : ℝ × ℝ => StripSeries.cs δ a p.1 p.2) (D.closed ×ˢ univ) := by
  refine continuousOn_tsum (f := fun k (p : ℝ × ℝ) => a k p.1 * Real.cos ((k : ℝ) * p.2 - δ))
    (fun k => ?_) hM (fun k p hp => ?_)
  · exact (((hc k).comp continuous_fst.continuousOn (fun p hp => hp.1)).mul
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_snd).sub continuous_const)).continuousOn)
  · rw [Real.norm_eq_abs]
    exact (StripSeries.cosBound _ _).trans (ha k p.1 hp.1)

theorem csDxOnD {D : Domain1D} (δ : ℝ) {a b : ℕ → ℝ → ℝ} {M N : ℕ → ℝ}
    (hM : Summable M) (hN : Summable N)
    (ha : ∀ k x, x ∈ D.closed → |a k x| ≤ M k)
    (hb : ∀ k x, x ∈ D.interior → |b k x| ≤ N k)
    (hd : ∀ k x, x ∈ D.interior → HasDerivAt (a k) (b k x) x)
    {x : ℝ} (hx : x ∈ D.interior) (y : ℝ) :
    HasDerivAt (fun z => StripSeries.cs δ a z y) (StripSeries.cs δ b x y) x := by
  refine normalD hN (fun k z hz => (hd k z hz).mul_const _)
    (fun k z hz => ?_) hx ?_
  · exact (StripSeries.cosBound _ _).trans (hb k z hz)
  · exact StripSeries.csSum δ hM (fun k => ha k x (Set.Ioo_subset_Icc_self hx)) y

theorem csDy2D (δ : ℝ) {a : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hkM : Summable fun (k : ℕ) => (k : ℝ) * M k)
    (hk2M : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M k)
    {x : ℝ} (ha : ∀ k, |a k x| ≤ M k) (y : ℝ) :
    HasDerivAt (StripSeries.sy δ a x)
      (StripSeries.cs δ (fun k _ => -((k : ℝ) ^ 2) * a k x) x y) y := by
  refine hasDerivAt_tsum (g := fun k z => a k x * (-Real.sin ((k : ℝ) * z - δ) * (k : ℝ)))
    (g' := fun k z => (-((k : ℝ) ^ 2) * a k x) * Real.cos ((k : ℝ) * z - δ))
    (y₀ := 0) hk2M ?_ ?_ ?_ y
  · intro k z
    have h1 : HasDerivAt (fun w : ℝ => (k : ℝ) * w - δ) (k : ℝ) z := by
      simpa using (((hasDerivAt_id z).const_mul (k : ℝ)).sub_const δ)
    have h2 := ((h1.sin.neg).mul_const (k : ℝ)).const_mul (a k x)
    convert h2 using 1
    ring
  · intro k z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (k : ℝ))]
    have hcos : |Real.cos ((k : ℝ) * z - δ)| ≤ 1 := Real.abs_cos_le_one _
    have hMk : 0 ≤ M k := (abs_nonneg _).trans (ha k)
    calc
      (k : ℝ) ^ 2 * |a k x| * |Real.cos ((k : ℝ) * z - δ)|
          ≤ (k : ℝ) ^ 2 * M k * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ha k) (sq_nonneg _))
          hcos (abs_nonneg _) (mul_nonneg (sq_nonneg _) hMk)
      _ = (k : ℝ) ^ 2 * M k := by ring
  · refine Summable.of_norm_bounded hkM (fun (k : ℕ) => ?_)
    have hkabs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, hkabs]
    have hsin : |Real.sin ((k : ℝ) * 0 - δ)| ≤ 1 := Real.abs_sin_le_one _
    have hMk : 0 ≤ M k := (abs_nonneg _).trans (ha k)
    calc
      |a k x| * (|Real.sin ((k : ℝ) * 0 - δ)| * (k : ℝ))
          ≤ M k * (1 * (k : ℝ)) := by
        exact mul_le_mul (ha k) (mul_le_mul hsin le_rfl (Nat.cast_nonneg k) zero_le_one)
          (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg k)) hMk
      _ = (k : ℝ) * M k := by ring

theorem endsD {D : Domain1D} {a b : ℝ → ℝ}
    (ha : ContinuousOn a D.closed) (hb : ContinuousOn b D.closed)
    (hd : ∀ x ∈ D.interior, HasDerivAt a (b x) x) :
    HasDerivWithinAt a (b D.a) D.closed D.a ∧
      HasDerivWithinAt a (b D.b) D.closed D.b := by
  have hdiff : DifferentiableOn ℝ a D.interior :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  constructor
  · refine (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((ha D.a ⟨le_rfl, D.hab.le⟩).mono Set.Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT D.hab) ?_).mono Set.Icc_subset_Ici_self
    apply ((hb D.a ⟨le_rfl, D.hab.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT D.hab)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsGT D.hab] with x hx using (hd x hx).deriv.symm
  · refine (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
      ((ha D.b ⟨D.hab.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT D.hab) ?_).mono Set.Icc_subset_Iic_self
    apply ((hb D.b ⟨D.hab.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT D.hab)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT D.hab] with x hx using (hd x hx).deriv.symm

/-! ### Reconstruction of a classical strip jet from modal data -/

/-- The `2π`-periodic strip over a general closed interval `[D.a,D.b]`. -/
def stripOfDomain (D : Domain1D) : Strip2D :=
  ⟨D, 2 * Real.pi, by positivity⟩

theorem stripOfDomain_closed (D : Domain1D) :
    (stripOfDomain D).closed = D.closed ×ˢ univ := rfl

/-- Extended continuous cosine coefficients on all of `ℝ` (zero outside the interval). -/
def coeffCFun {q : ℕ} {D : Domain1D} (u : Wq q D) : ℕ → ℝ → ℝ :=
  fun k x => closedFun (coeffC u k) x

/-- Extended continuous sine coefficients on all of `ℝ` (zero outside the interval). -/
def coeffSFun {q : ℕ} {D : Domain1D} (u : Wq q D) : ℕ → ℝ → ℝ :=
  fun k x => closedFun (coeffS u k) x

theorem csClosedFun_continuousOn {D : Domain1D} (δ : ℝ) {F : ℕ → CC D}
    (hsum : Summable fun k => ‖F k‖) :
    ContinuousOn (fun p : ℝ × ℝ => StripSeries.cs δ (fun k z => closedFun (F k) z) p.1 p.2)
      (D.closed ×ˢ univ) :=
  csContinuousOnD δ hsum (fun k x _ => abs_closedFun_le (F k) x)
    (fun k => continuousOn_closedFun (F k))

theorem hasDerivAt_closedMap_fx {D : Domain1D} {w : ℝ → ℝ} (J : StrongSpaceC2On D w)
    {x : ℝ} (hx : x ∈ D.interior) :
    HasDerivAt (fun z => closedFun (closedMapClosed J.continuousOn_fx) z) (J.fxx x) x := by
  have hder := (J.toSpaceJet2On.interior_deriv x hx).2
  have heq : (fun z => closedFun (closedMapClosed J.continuousOn_fx) z) =ᶠ[𝓝 x] J.fx := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    unfold closedFun
    rw [dite_eq_left (Set.Ioo_subset_Icc_self hz), closedMapClosed_apply]
  exact hder.congr_of_eventuallyEq heq

theorem closedMap_fx_apply {D : Domain1D} {w : ℝ → ℝ} (J : StrongSpaceC2On D w)
    {x : ℝ} (hx : x ∈ Set.Icc D.a D.b) :
    closedFun (closedMapClosed J.continuousOn_fx) x = J.fx x := by
  unfold closedFun
  rw [dite_eq_left hx, closedMapClosed_apply]

/-- Transport a classical strip jet along an equality on the closed strip. -/
def StripEllipticJet2D.congrOn {S : Strip2D} {v : ℝ → ℝ → ℝ}
    (J : StripEllipticJet2D S v) {u : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ S.domX.closed, ∀ y, u x y = v x y) : StripEllipticJet2D S u where
  ux := J.ux
  uxx := J.uxx
  uy := J.uy
  uyy := J.uyy
  dx x y hxy := by
    have hne := Ioo_mem_nhds hxy.1.1 hxy.1.2
    have heq : (fun z => u z y) =ᶠ[𝓝 x] (fun z => v z y) := by
      filter_upwards [hne] with z hz
      exact h z (Set.Ioo_subset_Icc_self hz) y
    exact (J.dx x y hxy).congr_of_eventuallyEq heq
  dxx := J.dxx
  dy x y hxy := by
    have heq : (fun z => u x z) =ᶠ[𝓝 y] (fun z => v x z) := by
      filter_upwards with z
      exact h x (Set.Ioo_subset_Icc_self hxy.1) z
    exact (J.dy x y hxy).congr_of_eventuallyEq heq
  dyy := J.dyy
  left y := (J.left y).congr_of_mem (fun z hz => h z hz y) ⟨le_rfl, S.domX.hab.le⟩
  right y := (J.right y).congr_of_mem (fun z hz => h z hz y) ⟨S.domX.hab.le, le_rfl⟩
  continuousOn := J.continuousOn.congr (fun p hp => h p.1 hp.1 p.2)
  periodicY x hx y := by
    rw [h x hx (y + S.periodY), h x hx y]
    exact J.periodicY x hx y

theorem summable_coeffC_norm {q : ℕ} {D : Domain1D} (u : Wq q D) :
    Summable fun k => ‖coeffC u k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_coeff_sum u)
  have : 0 ≤ ‖coeffS u k‖ := norm_nonneg _
  linarith

theorem summable_coeffS_norm {q : ℕ} {D : Domain1D} (u : Wq q D) :
    Summable fun k => ‖coeffS u k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_coeff_sum u)
  have : 0 ≤ ‖coeffC u k‖ := norm_nonneg _
  linarith

/-- The Fourier function represented by `u` on the closed interval (and zero
outside it). -/
def modeFunction {q : ℕ} {D : Domain1D} (u : Wq q D) : ℝ → ℝ → ℝ :=
  fun x y => StripSeries.cs 0 (coeffCFun u) x y +
    StripSeries.cs (π / 2) (coeffSFun u) x y

theorem eval_eq_modeFunction {q : ℕ} {D : Domain1D} (u : Wq q D)
    {x : ℝ} (hx : x ∈ Set.Icc D.a D.b) (y : ℝ) :
    eval u x y = modeFunction u x y := by
  unfold eval
  rw [dite_eq_left hx]
  unfold evalAt
  have hc : Summable fun k => coeffCFun u k x * Real.cos ((k : ℝ) * y - 0) := by
    refine Summable.of_norm_bounded (summable_coeffC_norm u) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos ((k : ℝ) * y - 0)| ≤ 1 := Real.abs_cos_le_one _
    calc
      |coeffCFun u k x| * |Real.cos ((k : ℝ) * y - 0)|
          ≤ ‖coeffC u k‖ * 1 := by
        exact mul_le_mul (by simpa [coeffCFun] using abs_closedFun_le (coeffC u k) x)
          hcos (abs_nonneg _) (norm_nonneg _)
      _ = ‖coeffC u k‖ := by ring
  have hs : Summable fun k => coeffSFun u k x * Real.cos ((k : ℝ) * y - π / 2) := by
    refine Summable.of_norm_bounded (summable_coeffS_norm u) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos ((k : ℝ) * y - π / 2)| ≤ 1 := Real.abs_cos_le_one _
    calc
      |coeffSFun u k x| * |Real.cos ((k : ℝ) * y - π / 2)|
          ≤ ‖coeffS u k‖ * 1 := by
        exact mul_le_mul (by simpa [coeffSFun] using abs_closedFun_le (coeffS u k) x)
          hcos (abs_nonneg _) (norm_nonneg _)
      _ = ‖coeffS u k‖ := by ring
  unfold modeFunction StripSeries.cs
  calc
    (∑' k : ℕ, evalMode u k ⟨x, hx⟩ y)
        = ∑' k : ℕ, (coeffCFun u k x * Real.cos ((k : ℝ) * y - 0) +
            coeffSFun u k x * Real.cos ((k : ℝ) * y - π / 2)) := by
      apply tsum_congr
      intro k
      unfold evalMode coeffCFun coeffSFun closedFun
      rw [dite_eq_left hx, dite_eq_left hx]
      have hcos : Real.cos ((k : ℝ) * y - π / 2) = Real.sin ((k : ℝ) * y) :=
        Real.cos_sub_pi_div_two ((k : ℝ) * y)
      rw [sub_zero, hcos]
    _ = (∑' k : ℕ, coeffCFun u k x * Real.cos ((k : ℝ) * y - 0)) +
          (∑' k : ℕ, coeffSFun u k x * Real.cos ((k : ℝ) * y - π / 2)) :=
      Summable.tsum_add hc hs


theorem closedMap_fxx_apply {D : Domain1D} {w : ℝ → ℝ} (J : StrongSpaceC2On D w)
    {x : ℝ} (hx : x ∈ Set.Icc D.a D.b) :
    closedFun (closedMapClosed J.continuous_fxx) x = J.fxx x := by
  unfold closedFun
  rw [dite_eq_left hx, closedMapClosed_apply]

theorem abs_fx_strong_le {D : Domain1D} {w : ℝ → ℝ} (J : StrongSpaceC2On D w)
    {x : ℝ} (hx : x ∈ D.closed) :
    |J.fx x| ≤ ‖closedMapClosed J.continuousOn_fx‖ := by
  have hxI : x ∈ Set.Icc D.a D.b := hx
  have hval := closedMap_fx_apply J hxI
  have hnorm : |closedFun (closedMapClosed J.continuousOn_fx) x| ≤
      ‖closedMapClosed J.continuousOn_fx‖ := abs_closedFun_le _ x
  simpa [hval] using hnorm

theorem abs_fxx_strong_le {D : Domain1D} {w : ℝ → ℝ} (J : StrongSpaceC2On D w)
    {x : ℝ} (hx : x ∈ D.closed) :
    |J.fxx x| ≤ ‖closedMapClosed J.continuous_fxx‖ := by
  have hxI : x ∈ Set.Icc D.a D.b := hx
  have hval := closedMap_fxx_apply J hxI
  have hnorm : |closedFun (closedMapClosed J.continuous_fxx) x| ≤
      ‖closedMapClosed J.continuous_fxx‖ := abs_closedFun_le _ x
  simpa [hval] using hnorm

private theorem tsum_linear4 {f g h l : ℕ → ℝ}
    (hf : Summable f) (hg : Summable g) (hh : Summable h) (hl : Summable l)
    (a b c d : ℝ) :
    a * (∑' k, f k) + b * (∑' k, g k) + c * (∑' k, h k) + d * (∑' k, l k) =
      ∑' k, (a * f k + b * g k + c * h k + d * l k) := by
  have h1 : Summable fun k => a * f k := hf.mul_left a
  have h2 : Summable fun k => b * g k := hg.mul_left b
  have h3 : Summable fun k => c * h k := hh.mul_left c
  have h4 : Summable fun k => d * l k := hl.mul_left d
  have h12 : (∑' k, a * f k) + (∑' k, b * g k) = ∑' k, (a * f k + b * g k) :=
    (Summable.tsum_add h1 h2).symm
  have h34 : (∑' k, c * h k) + (∑' k, d * l k) = ∑' k, (c * h k + d * l k) :=
    (Summable.tsum_add h3 h4).symm
  have h1234 : (∑' k, (a * f k + b * g k)) + (∑' k, (c * h k + d * l k)) =
      ∑' k, ((a * f k + b * g k) + (c * h k + d * l k)) :=
    (Summable.tsum_add (h1.add h2) (h3.add h4)).symm
  calc
    a * (∑' k, f k) + b * (∑' k, g k) + c * (∑' k, h k) + d * (∑' k, l k)
        = (a * (∑' k, f k) + b * (∑' k, g k)) +
            (c * (∑' k, h k) + d * (∑' k, l k)) := by abel
    _ = ((∑' k, a * f k) + (∑' k, b * g k)) +
            ((∑' k, c * h k) + (∑' k, d * l k)) := by
      rw [← Summable.tsum_mul_left a hf, ← Summable.tsum_mul_left b hg,
        ← Summable.tsum_mul_left c hh, ← Summable.tsum_mul_left d hl]
    _ = ∑' k, (a * f k + b * g k + c * h k + d * l k) := by
      rw [h12, h34, h1234]
      apply tsum_congr
      intro k
      ring

/-- Reconstruction of a classical `StripEllipticJet2D` from a `Wq` element whose
modal coefficients satisfy the prescribed one-dimensional ODEs. -/
theorem stripJet_of_modal_jets {D : Domain1D} {q : ℕ} (hq : 2 ≤ q) {ν c : ℝ}
    (drift : ℝ → ℝ) (u source : Wq q D) (B : BoundaryModes q D)
    (Jc : ∀ k : ℕ, StrongSpaceC2On D (coeffCFun u k))
    (Js : ∀ k : ℕ, StrongSpaceC2On D (coeffSFun u k))
    (hJc_left : ∀ k, coeffCFun u k D.a = B.lC k)
    (hJc_right : ∀ k, coeffCFun u k D.b = B.rC k)
    (hJs_left : ∀ k, coeffSFun u k D.a = B.lS k)
    (hJs_right : ∀ k, coeffSFun u k D.b = B.rS k)
    (hJc_eq : ∀ k x, x ∈ D.interior →
      -ν * (Jc k).fxx x + drift x * (Jc k).fx x +
          (c + ν * (k : ℝ) ^ 2) * coeffCFun u k x = closedFun (coeffC source k) x)
    (hJs_eq : ∀ k x, x ∈ D.interior →
      -ν * (Js k).fxx x + drift x * (Js k).fx x +
          (c + ν * (k : ℝ) ^ 2) * coeffSFun u k x = closedFun (coeffS source k) x)
    (hsum_fx : Summable fun k =>
      ‖closedMapClosed (Jc k).continuousOn_fx‖ + ‖closedMapClosed (Js k).continuousOn_fx‖)
    (hsum_fxx : Summable fun k =>
      ‖closedMapClosed (Jc k).continuous_fxx‖ + ‖closedMapClosed (Js k).continuous_fxx‖) :
    let S := stripOfDomain D
    let uFun := modeFunction u
    ∃ J : StripEllipticJet2D S uFun,
      (∀ x ∈ D.closed, ∀ y, eval u x y = uFun x y) ∧
      (∀ x ∈ D.interior, ∀ y,
        -ν * J.uxx x y - ν * J.uyy x y + drift x * J.ux x y + c * uFun x y =
          eval source x y) ∧
      (∀ y, uFun D.a y = bdyLeftFun B y) ∧
      (∀ y, uFun D.b y = bdyRightFun B y) := by
  intro S uFun
  let cFun := coeffCFun u
  let sFun := coeffSFun u
  let fxC : ℕ → CC D := fun k => closedMapClosed (Jc k).continuousOn_fx
  let fxS : ℕ → CC D := fun k => closedMapClosed (Js k).continuousOn_fx
  let fxxC : ℕ → CC D := fun k => closedMapClosed (Jc k).continuous_fxx
  let fxxS : ℕ → CC D := fun k => closedMapClosed (Js k).continuous_fxx
  let fxCF : ℕ → ℝ → ℝ := fun k x => closedFun (fxC k) x
  let fxSF : ℕ → ℝ → ℝ := fun k x => closedFun (fxS k) x
  let fxxCF : ℕ → ℝ → ℝ := fun k x => closedFun (fxxC k) x
  let fxxSF : ℕ → ℝ → ℝ := fun k x => closedFun (fxxS k) x
  let ux : ℝ → ℝ → ℝ := fun x y =>
    StripSeries.cs 0 fxCF x y + StripSeries.cs (π / 2) fxSF x y
  let uxx : ℝ → ℝ → ℝ := fun x y =>
    StripSeries.cs 0 fxxCF x y + StripSeries.cs (π / 2) fxxSF x y
  let uy : ℝ → ℝ → ℝ := fun x y =>
    StripSeries.sy 0 cFun x y + StripSeries.sy (π / 2) sFun x y
  let uyy : ℝ → ℝ → ℝ := fun x y =>
    StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
      StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y
  have hq1 : 1 ≤ q := by omega
  have hsumC : Summable fun k => ‖coeffC u k‖ := summable_coeffC_norm u
  have hsumS : Summable fun k => ‖coeffS u k‖ := summable_coeffS_norm u
  have hsum_fxC : Summable fun k => ‖fxC k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_fx
    have : 0 ≤ ‖fxS k‖ := norm_nonneg _
    linarith
  have hsum_fxS : Summable fun k => ‖fxS k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_fx
    have : 0 ≤ ‖fxC k‖ := norm_nonneg _
    linarith
  have hsum_fxxC : Summable fun k => ‖fxxC k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_fxx
    have : 0 ≤ ‖fxxS k‖ := norm_nonneg _
    linarith
  have hsum_fxxS : Summable fun k => ‖fxxS k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_fxx
    have : 0 ≤ ‖fxxC k‖ := norm_nonneg _
    linarith
  have hsumKC : Summable fun (k : ℕ) => (k : ℝ) * ‖coeffC u k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      (fun k => ?_) (summable_coeff_k_mul hq1 u)
    have h : 0 ≤ (k : ℝ) * ‖coeffS u k‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    nlinarith
  have hsumKS : Summable fun (k : ℕ) => (k : ℝ) * ‖coeffS u k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      (fun k => ?_) (summable_coeff_k_mul hq1 u)
    have h : 0 ≤ (k : ℝ) * ‖coeffC u k‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    nlinarith
  have hsumK2C : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * ‖coeffC u k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (fun k => ?_) (summable_coeff_k2_mul hq u)
    have h : 0 ≤ (k : ℝ) ^ 2 * ‖coeffS u k‖ :=
      mul_nonneg (sq_nonneg _) (norm_nonneg _)
    nlinarith
  have hsumK2S : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * ‖coeffS u k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (fun k => ?_) (summable_coeff_k2_mul hq u)
    have h : 0 ≤ (k : ℝ) ^ 2 * ‖coeffC u k‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
    nlinarith
  have huCont : ContinuousOn (fun p : ℝ × ℝ => uFun p.1 p.2) (D.closed ×ˢ univ) := by
    have h1 := csClosedFun_continuousOn (D := D) 0 (F := fun k => coeffC u k) hsumC
    have h2 := csClosedFun_continuousOn (D := D) (π / 2) (F := fun k => coeffS u k) hsumS
    convert h1.add h2 using 1
    funext p
    rfl
  have huxCont : ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (D.closed ×ˢ univ) := by
    have h1 := csClosedFun_continuousOn (D := D) 0 (F := fxC) hsum_fxC
    have h2 := csClosedFun_continuousOn (D := D) (π / 2) (F := fxS) hsum_fxS
    convert h1.add h2 using 1
  have huCOn : ∀ y, ContinuousOn (fun z => uFun z y) D.closed := by
    intro y
    exact huCont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_univ _⟩)
  have huxCOn : ∀ y, ContinuousOn (fun z => ux z y) D.closed := by
    intro y
    exact huxCont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_univ _⟩)
  have hfxCF_val : ∀ x ∈ D.closed, ∀ k, fxCF k x = (Jc k).fx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc D.a D.b := hx
    simpa [fxCF, fxC] using closedMap_fx_apply (Jc k) hxI
  have hfxSF_val : ∀ x ∈ D.closed, ∀ k, fxSF k x = (Js k).fx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc D.a D.b := hx
    simpa [fxSF, fxS] using closedMap_fx_apply (Js k) hxI
  have hfxxCF_val : ∀ x ∈ D.closed, ∀ k, fxxCF k x = (Jc k).fxx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc D.a D.b := hx
    simpa [fxxCF, fxxC] using closedMap_fxx_apply (Jc k) hxI
  have hfxxSF_val : ∀ x ∈ D.closed, ∀ k, fxxSF k x = (Js k).fxx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc D.a D.b := hx
    simpa [fxxSF, fxxS] using closedMap_fxx_apply (Js k) hxI
  have hdxC : ∀ (y : ℝ), ∀ x ∈ D.interior,
      HasDerivAt (fun z => StripSeries.cs 0 cFun z y) (StripSeries.cs 0 fxCF x y) x := by
    intro y x hx
    refine csDxOnD 0 hsumC hsum_fxC (fun k z hz => ?_) (fun k z hz => ?_) (fun k z hz => ?_) hx y
    · exact abs_closedFun_le (coeffC u k) z
    · simpa [fxCF] using abs_closedFun_le (fxC k) z
    · have h := (Jc k).toSpaceJet2On.interior_deriv z hz |>.1
      have heq : fxCF k z = (Jc k).fx z := by
        have hzI : z ∈ Set.Icc D.a D.b := Set.Ioo_subset_Icc_self hz
        simpa [fxCF, fxC] using closedMap_fx_apply (Jc k) hzI
      dsimp only [cFun]
      rw [heq]
      exact h
  have hdxS : ∀ (y : ℝ), ∀ x ∈ D.interior,
      HasDerivAt (fun z => StripSeries.cs (π / 2) sFun z y)
        (StripSeries.cs (π / 2) fxSF x y) x := by
    intro y x hx
    refine csDxOnD (π / 2) hsumS hsum_fxS (fun k z hz => ?_) (fun k z hz => ?_) (fun k z hz => ?_) hx y
    · exact abs_closedFun_le (coeffS u k) z
    · simpa [fxSF] using abs_closedFun_le (fxS k) z
    · have h := (Js k).toSpaceJet2On.interior_deriv z hz |>.1
      have heq : fxSF k z = (Js k).fx z := by
        have hzI : z ∈ Set.Icc D.a D.b := Set.Ioo_subset_Icc_self hz
        simpa [fxSF, fxS] using closedMap_fx_apply (Js k) hzI
      dsimp only [sFun]
      rw [heq]
      exact h
  have hdxAll : ∀ (y : ℝ), ∀ x ∈ D.interior,
      HasDerivAt (fun z => uFun z y) (ux x y) x := by
    intro y x hx
    have h := (hdxC y x hx).add (hdxS y x hx)
    convert h using 1
    · funext z; rfl
  have hdxxC : ∀ (y : ℝ), ∀ x ∈ D.interior,
      HasDerivAt (fun z => StripSeries.cs 0 fxCF z y) (StripSeries.cs 0 fxxCF x y) x := by
    intro y x hx
    refine csDxOnD 0 hsum_fxC hsum_fxxC (fun k z hz => ?_) (fun k z hz => ?_)
      (fun k z hz => ?_) hx y
    · simpa [fxCF] using abs_closedFun_le (fxC k) z
    · simpa [fxxCF] using abs_closedFun_le (fxxC k) z
    · have h := hasDerivAt_closedMap_fx (Jc k) hz
      have heq : fxxCF k z = (Jc k).fxx z := by
        have hzI : z ∈ Set.Icc D.a D.b := Set.Ioo_subset_Icc_self hz
        simpa [fxxCF, fxxC] using closedMap_fxx_apply (Jc k) hzI
      rw [heq]
      simpa only [fxCF, fxC] using h
  have hdxxS : ∀ (y : ℝ), ∀ x ∈ D.interior,
      HasDerivAt (fun z => StripSeries.cs (π / 2) fxSF z y)
        (StripSeries.cs (π / 2) fxxSF x y) x := by
    intro y x hx
    refine csDxOnD (π / 2) hsum_fxS hsum_fxxS (fun k z hz => ?_) (fun k z hz => ?_)
      (fun k z hz => ?_) hx y
    · simpa [fxSF] using abs_closedFun_le (fxS k) z
    · simpa [fxxSF] using abs_closedFun_le (fxxS k) z
    · have h := hasDerivAt_closedMap_fx (Js k) hz
      have heq : fxxSF k z = (Js k).fxx z := by
        have hzI : z ∈ Set.Icc D.a D.b := Set.Ioo_subset_Icc_self hz
        simpa [fxxSF, fxxS] using closedMap_fxx_apply (Js k) hzI
      rw [heq]
      simpa only [fxSF, fxS] using h
  have hdxxAll : ∀ (y : ℝ), ∀ x ∈ D.interior,
      HasDerivAt (fun z => ux z y) (uxx x y) x := by
    intro y x hx
    have h := (hdxxC y x hx).add (hdxxS y x hx)
    convert h using 1
  have hdyC : ∀ x y : ℝ,
      HasDerivAt (fun z => StripSeries.cs 0 cFun x z) (StripSeries.sy 0 cFun x y) y := by
    intro x y
    refine StripSeries.csDy 0 hsumC hsumKC (x := x) (M := fun k => ‖coeffC u k‖)
      (fun k => ?_) y
    simpa [cFun, coeffCFun] using abs_closedFun_le (coeffC u k) x
  have hdyS : ∀ x y : ℝ,
      HasDerivAt (fun z => StripSeries.cs (π / 2) sFun x z)
        (StripSeries.sy (π / 2) sFun x y) y := by
    intro x y
    refine StripSeries.csDy (π / 2) hsumS hsumKS (x := x) (M := fun k => ‖coeffS u k‖)
      (fun k => ?_) y
    simpa [sFun, coeffSFun] using abs_closedFun_le (coeffS u k) x
  have hdyAll : ∀ x y : ℝ, HasDerivAt (fun z => uFun x z) (uy x y) y := by
    intro x y
    have h := (hdyC x y).add (hdyS x y)
    convert h using 1
    funext z
    rfl
  have hdyyC : ∀ x y : ℝ,
      HasDerivAt (fun z => StripSeries.sy 0 cFun x z)
        (StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y) y := by
    intro x y
    exact csDy2D 0 (a := cFun) (M := fun k => ‖coeffC u k‖) hsumKC hsumK2C
      (x := x) (fun k => by
        simpa [cFun, coeffCFun] using abs_closedFun_le (coeffC u k) x) y
  have hdyyS : ∀ x y : ℝ,
      HasDerivAt (fun z => StripSeries.sy (π / 2) sFun x z)
        (StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y) y := by
    intro x y
    exact csDy2D (π / 2) (a := sFun) (M := fun k => ‖coeffS u k‖) hsumKS hsumK2S
      (x := x) (fun k => by
        simpa [sFun, coeffSFun] using abs_closedFun_le (coeffS u k) x) y
  have hdyyAll : ∀ x y : ℝ, HasDerivAt (fun z => uy x z) (uyy x y) y := by
    intro x y
    have h := (hdyyC x y).add (hdyyS x y)
    convert h using 1
  let J : StripEllipticJet2D S uFun :=
    { ux := ux
      uxx := uxx
      uy := uy
      uyy := uyy
      dx := fun x y hxy => hdxAll y x hxy.1
      dxx := fun x y hxy => hdxxAll y x hxy.1
      dy := fun x y hxy => hdyAll x y
      dyy := fun x y hxy => hdyyAll x y
      left := fun y => by
        have hend := endsD (huCOn y) (huxCOn y) (fun x hx => hdxAll y x hx)
        exact hend.1
      right := fun y => by
        have hend := endsD (huCOn y) (huxCOn y) (fun x hx => hdxAll y x hx)
        exact hend.2
      continuousOn := huCont
      periodicY := fun x hx => by
        change Periodic (fun y => StripSeries.cs 0 cFun x y +
          StripSeries.cs (π / 2) sFun x y) (2 * Real.pi)
        intro y
        have h1 : StripSeries.cs 0 cFun x (y + 2 * Real.pi) =
            StripSeries.cs 0 cFun x y := by
          simpa only [StripSeries.unitStrip] using StripSeries.csPeriodic 0 cFun x y
        have h2 : StripSeries.cs (π / 2) sFun x (y + 2 * Real.pi) =
            StripSeries.cs (π / 2) sFun x y := by
          simpa only [StripSeries.unitStrip] using StripSeries.csPeriodic (π / 2) sFun x y
        simp only [h1, h2] }
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · intro x hx y
    exact eval_eq_modeFunction u hx y
  · intro x hx y
    have hx_closed : x ∈ D.closed := Set.Ioo_subset_Icc_self hx
    have hxI : x ∈ Set.Icc D.a D.b := hx_closed
    let cfac : ℕ → ℝ := fun k => Real.cos ((k : ℝ) * y - 0)
    let sfac : ℕ → ℝ := fun k => Real.cos ((k : ℝ) * y - π / 2)
    have hcfac : ∀ k, |cfac k| ≤ 1 := fun k => Real.abs_cos_le_one _
    have hsfac : ∀ k, |sfac k| ≤ 1 := fun k => Real.abs_cos_le_one _
    have hf1 : Summable fun k => fxxCF k x * cfac k := by
      refine Summable.of_norm_bounded hsum_fxxC (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |fxxCF k x| ≤ ‖fxxC k‖ := by
        simpa [fxxCF] using abs_closedFun_le (fxxC k) x
      calc
        |fxxCF k x| * |cfac k| ≤ ‖fxxC k‖ * 1 :=
          mul_le_mul hb (hcfac k) (abs_nonneg _) (norm_nonneg _)
        _ = ‖fxxC k‖ := by ring
    have hf2 : Summable fun (k : ℕ) => (-((k : ℝ) ^ 2) * cFun k x) * cfac k := by
      refine Summable.of_norm_bounded hsumK2C (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (k : ℝ))]
      have hb : |cFun k x| ≤ ‖coeffC u k‖ := by
        simpa [cFun, coeffCFun] using abs_closedFun_le (coeffC u k) x
      calc
        (k : ℝ) ^ 2 * |cFun k x| * |cfac k| ≤ (k : ℝ) ^ 2 * ‖coeffC u k‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (hcfac k)
            (abs_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
        _ = (k : ℝ) ^ 2 * ‖coeffC u k‖ := by ring
    have hf3 : Summable fun k => fxCF k x * cfac k := by
      refine Summable.of_norm_bounded hsum_fxC (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |fxCF k x| ≤ ‖fxC k‖ := by
        simpa [fxCF] using abs_closedFun_le (fxC k) x
      calc
        |fxCF k x| * |cfac k| ≤ ‖fxC k‖ * 1 :=
          mul_le_mul hb (hcfac k) (abs_nonneg _) (norm_nonneg _)
        _ = ‖fxC k‖ := by ring
    have hf4 : Summable fun k => cFun k x * cfac k := by
      refine Summable.of_norm_bounded hsumC (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |cFun k x| ≤ ‖coeffC u k‖ := by
        simpa [cFun, coeffCFun] using abs_closedFun_le (coeffC u k) x
      calc
        |cFun k x| * |cfac k| ≤ ‖coeffC u k‖ * 1 :=
          mul_le_mul hb (hcfac k) (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffC u k‖ := by ring
    have hsrcC : Summable fun k => closedFun (coeffC source k) x * cfac k := by
      refine Summable.of_norm_bounded (summable_coeffC_norm source) (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |closedFun (coeffC source k) x| * |cfac k| ≤ ‖coeffC source k‖ * 1 :=
          mul_le_mul (abs_closedFun_le (coeffC source k) x) (hcfac k)
            (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffC source k‖ := by ring
    have hlinC := tsum_linear4 hf1 hf2 hf3 hf4 (-ν) (-ν) (drift x) c
    have htermC : ∀ k, -ν * (fxxCF k x * cfac k) +
        -ν * ((-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
        drift x * (fxCF k x * cfac k) + c * (cFun k x * cfac k) =
        closedFun (coeffC source k) x * cfac k := by
      intro k
      have hfxx := hfxxCF_val x hx_closed k
      have hfx := hfxCF_val x hx_closed k
      have hmod := hJc_eq k x hx
      have hcval : cFun k x = coeffCFun u k x := rfl
      rw [hfxx, hfx, hcval]
      calc
        -ν * ((Jc k).fxx x * cfac k) +
            -ν * ((-((k : ℝ) ^ 2) * coeffCFun u k x) * cfac k) +
            drift x * ((Jc k).fx x * cfac k) + c * (coeffCFun u k x * cfac k)
            = (-ν * (Jc k).fxx x + drift x * (Jc k).fx x +
                (c + ν * (k : ℝ) ^ 2) * coeffCFun u k x) * cfac k := by ring
        _ = closedFun (coeffC source k) x * cfac k := by rw [hmod]
    have hcosEq : -ν * StripSeries.cs 0 fxxCF x y -
        ν * StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
        drift x * StripSeries.cs 0 fxCF x y + c * StripSeries.cs 0 cFun x y =
        ∑' k, closedFun (coeffC source k) x * cfac k := by
      unfold StripSeries.cs
      change -ν * (∑' k : ℕ, fxxCF k x * cfac k) -
          ν * (∑' k : ℕ, (-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
          drift x * (∑' k : ℕ, fxCF k x * cfac k) +
          c * (∑' k : ℕ, cFun k x * cfac k) =
        ∑' k : ℕ, closedFun (coeffC source k) x * cfac k
      rw [show -ν * (∑' k : ℕ, fxxCF k x * cfac k) -
            ν * (∑' k : ℕ, (-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
            drift x * (∑' k : ℕ, fxCF k x * cfac k) +
            c * (∑' k : ℕ, cFun k x * cfac k) =
          -ν * (∑' k : ℕ, fxxCF k x * cfac k) +
            -ν * (∑' k : ℕ, (-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
            drift x * (∑' k : ℕ, fxCF k x * cfac k) +
            c * (∑' k : ℕ, cFun k x * cfac k) from by ring, hlinC]
      apply tsum_congr
      intro k
      exact htermC k
    have hf5 : Summable fun k => fxxSF k x * sfac k := by
      refine Summable.of_norm_bounded hsum_fxxS (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |fxxSF k x| ≤ ‖fxxS k‖ := by
        simpa [fxxSF] using abs_closedFun_le (fxxS k) x
      calc
        |fxxSF k x| * |sfac k| ≤ ‖fxxS k‖ * 1 :=
          mul_le_mul hb (hsfac k) (abs_nonneg _) (norm_nonneg _)
        _ = ‖fxxS k‖ := by ring
    have hf6 : Summable fun (k : ℕ) => (-((k : ℝ) ^ 2) * sFun k x) * sfac k := by
      refine Summable.of_norm_bounded hsumK2S (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (k : ℝ))]
      have hb : |sFun k x| ≤ ‖coeffS u k‖ := by
        simpa [sFun, coeffSFun] using abs_closedFun_le (coeffS u k) x
      calc
        (k : ℝ) ^ 2 * |sFun k x| * |sfac k| ≤ (k : ℝ) ^ 2 * ‖coeffS u k‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (hsfac k)
            (abs_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
        _ = (k : ℝ) ^ 2 * ‖coeffS u k‖ := by ring
    have hf7 : Summable fun k => fxSF k x * sfac k := by
      refine Summable.of_norm_bounded hsum_fxS (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |fxSF k x| ≤ ‖fxS k‖ := by
        simpa [fxSF] using abs_closedFun_le (fxS k) x
      calc
        |fxSF k x| * |sfac k| ≤ ‖fxS k‖ * 1 :=
          mul_le_mul hb (hsfac k) (abs_nonneg _) (norm_nonneg _)
        _ = ‖fxS k‖ := by ring
    have hf8 : Summable fun k => sFun k x * sfac k := by
      refine Summable.of_norm_bounded hsumS (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |sFun k x| ≤ ‖coeffS u k‖ := by
        simpa [sFun, coeffSFun] using abs_closedFun_le (coeffS u k) x
      calc
        |sFun k x| * |sfac k| ≤ ‖coeffS u k‖ * 1 :=
          mul_le_mul hb (hsfac k) (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffS u k‖ := by ring
    have hsrcS : Summable fun k => closedFun (coeffS source k) x * sfac k := by
      refine Summable.of_norm_bounded (summable_coeffS_norm source) (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |closedFun (coeffS source k) x| * |sfac k| ≤ ‖coeffS source k‖ * 1 :=
          mul_le_mul (abs_closedFun_le (coeffS source k) x) (hsfac k)
            (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffS source k‖ := by ring
    have hlinS := tsum_linear4 hf5 hf6 hf7 hf8 (-ν) (-ν) (drift x) c
    have htermS : ∀ k, -ν * (fxxSF k x * sfac k) +
        -ν * ((-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
        drift x * (fxSF k x * sfac k) + c * (sFun k x * sfac k) =
        closedFun (coeffS source k) x * sfac k := by
      intro k
      have hfxx := hfxxSF_val x hx_closed k
      have hfx := hfxSF_val x hx_closed k
      have hmod := hJs_eq k x hx
      have hsval : sFun k x = coeffSFun u k x := rfl
      rw [hfxx, hfx, hsval]
      calc
        -ν * ((Js k).fxx x * sfac k) +
            -ν * ((-((k : ℝ) ^ 2) * coeffSFun u k x) * sfac k) +
            drift x * ((Js k).fx x * sfac k) + c * (coeffSFun u k x * sfac k)
            = (-ν * (Js k).fxx x + drift x * (Js k).fx x +
                (c + ν * (k : ℝ) ^ 2) * coeffSFun u k x) * sfac k := by ring
        _ = closedFun (coeffS source k) x * sfac k := by rw [hmod]
    have hsinEq : -ν * StripSeries.cs (π / 2) fxxSF x y -
        ν * StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y +
        drift x * StripSeries.cs (π / 2) fxSF x y + c * StripSeries.cs (π / 2) sFun x y =
        ∑' k, closedFun (coeffS source k) x * sfac k := by
      unfold StripSeries.cs
      change -ν * (∑' k : ℕ, fxxSF k x * sfac k) -
          ν * (∑' k : ℕ, (-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
          drift x * (∑' k : ℕ, fxSF k x * sfac k) +
          c * (∑' k : ℕ, sFun k x * sfac k) =
        ∑' k : ℕ, closedFun (coeffS source k) x * sfac k
      rw [show -ν * (∑' k : ℕ, fxxSF k x * sfac k) -
            ν * (∑' k : ℕ, (-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
            drift x * (∑' k : ℕ, fxSF k x * sfac k) +
            c * (∑' k : ℕ, sFun k x * sfac k) =
          -ν * (∑' k : ℕ, fxxSF k x * sfac k) +
            -ν * (∑' k : ℕ, (-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
            drift x * (∑' k : ℕ, fxSF k x * sfac k) +
            c * (∑' k : ℕ, sFun k x * sfac k) from by ring, hlinS]
      apply tsum_congr
      intro k
      exact htermS k
    have hev : eval source x y =
        ∑' k, closedFun (coeffC source k) x * cfac k +
          ∑' k, closedFun (coeffS source k) x * sfac k := by
      unfold eval
      rw [dite_eq_left hxI]
      unfold evalAt
      rw [show (∑' k, evalMode source k ⟨x, hxI⟩ y) =
          ∑' k, (closedFun (coeffC source k) x * cfac k +
            closedFun (coeffS source k) x * sfac k) from by
        apply tsum_congr
        intro k
        unfold evalMode closedFun
        rw [dite_eq_left hxI, dite_eq_left hxI]
        have hcos0 : cfac k = Real.cos ((k : ℝ) * y) := by
          dsimp [cfac]; rw [sub_zero]
        have hcospi : sfac k = Real.sin ((k : ℝ) * y) := by
          dsimp [sfac]; exact Real.cos_sub_pi_div_two ((k : ℝ) * y)
        rw [hcos0, hcospi]]
      exact Summable.tsum_add hsrcC hsrcS
    dsimp only [J]
    change -ν * (StripSeries.cs 0 fxxCF x y + StripSeries.cs (π / 2) fxxSF x y) -
        ν * (StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
          StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y) +
        drift x * (StripSeries.cs 0 fxCF x y + StripSeries.cs (π / 2) fxSF x y) +
        c * (StripSeries.cs 0 cFun x y + StripSeries.cs (π / 2) sFun x y) =
        eval source x y
    rw [hev]
    calc
      -ν * (StripSeries.cs 0 fxxCF x y + StripSeries.cs (π / 2) fxxSF x y) -
          ν * (StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
            StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y) +
          drift x * (StripSeries.cs 0 fxCF x y + StripSeries.cs (π / 2) fxSF x y) +
          c * (StripSeries.cs 0 cFun x y + StripSeries.cs (π / 2) sFun x y)
          = (-ν * StripSeries.cs 0 fxxCF x y -
              ν * StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
              drift x * StripSeries.cs 0 fxCF x y + c * StripSeries.cs 0 cFun x y) +
            (-ν * StripSeries.cs (π / 2) fxxSF x y -
              ν * StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y +
              drift x * StripSeries.cs (π / 2) fxSF x y + c * StripSeries.cs (π / 2) sFun x y) := by
        ring
      _ = _ := by rw [hcosEq, hsinEq]
  · intro y
    have hleft : uFun D.a y = bdyLeftFun B y := by
      have h1 := StripSeries.cs 0 cFun D.a y
      unfold uFun modeFunction bdyLeftFun
      change StripSeries.cs 0 cFun D.a y + StripSeries.cs (π / 2) sFun D.a y =
        ∑' k, (B.lC k * Real.cos ((k : ℝ) * y) + B.lS k * Real.sin ((k : ℝ) * y))
      have hc : Summable fun (k : ℕ) => cFun k D.a * Real.cos ((k : ℝ) * y - 0) := by
        refine Summable.of_norm_bounded hsumC (fun k => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hcos : |Real.cos ((k : ℝ) * y - 0)| ≤ 1 := Real.abs_cos_le_one _
        calc
          |cFun k D.a| * |Real.cos ((k : ℝ) * y - 0)|
              ≤ ‖coeffC u k‖ * 1 := by
            have hb : |cFun k D.a| ≤ ‖coeffC u k‖ := by
              simpa [cFun, coeffCFun] using abs_closedFun_le (D := D) (coeffC u k) D.a
            exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
          _ = ‖coeffC u k‖ := by ring
      have hs : Summable fun (k : ℕ) => sFun k D.a * Real.cos ((k : ℝ) * y - π / 2) := by
        refine Summable.of_norm_bounded hsumS (fun k => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hcos : |Real.cos ((k : ℝ) * y - π / 2)| ≤ 1 := Real.abs_cos_le_one _
        calc
          |sFun k D.a| * |Real.cos ((k : ℝ) * y - π / 2)|
              ≤ ‖coeffS u k‖ * 1 := by
            have hb : |sFun k D.a| ≤ ‖coeffS u k‖ := by
              simpa [sFun, coeffSFun] using abs_closedFun_le (D := D) (coeffS u k) D.a
            exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
          _ = ‖coeffS u k‖ := by ring
      unfold StripSeries.cs
      rw [← Summable.tsum_add hc hs]
      apply tsum_congr
      intro k
      have hc' : cFun k D.a = B.lC k := hJc_left k
      have hs' : sFun k D.a = B.lS k := hJs_left k
      rw [hc', hs', sub_zero, Real.cos_sub_pi_div_two]
    exact hleft
  · intro y
    unfold uFun modeFunction bdyRightFun
    change StripSeries.cs 0 cFun D.b y + StripSeries.cs (π / 2) sFun D.b y =
      ∑' k, (B.rC k * Real.cos ((k : ℝ) * y) + B.rS k * Real.sin ((k : ℝ) * y))
    have hc : Summable fun (k : ℕ) => cFun k D.b * Real.cos ((k : ℝ) * y - 0) := by
      refine Summable.of_norm_bounded hsumC (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * y - 0)| ≤ 1 := Real.abs_cos_le_one _
      calc
        |cFun k D.b| * |Real.cos ((k : ℝ) * y - 0)|
            ≤ ‖coeffC u k‖ * 1 := by
          have hb : |cFun k D.b| ≤ ‖coeffC u k‖ := by
            simpa [cFun, coeffCFun] using abs_closedFun_le (D := D) (coeffC u k) D.b
          exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffC u k‖ := by ring
    have hs : Summable fun (k : ℕ) => sFun k D.b * Real.cos ((k : ℝ) * y - π / 2) := by
      refine Summable.of_norm_bounded hsumS (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * y - π / 2)| ≤ 1 := Real.abs_cos_le_one _
      calc
        |sFun k D.b| * |Real.cos ((k : ℝ) * y - π / 2)|
            ≤ ‖coeffS u k‖ * 1 := by
          have hb : |sFun k D.b| ≤ ‖coeffS u k‖ := by
            simpa [sFun, coeffSFun] using abs_closedFun_le (D := D) (coeffS u k) D.b
          exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffS u k‖ := by ring
    unfold StripSeries.cs
    rw [← Summable.tsum_add hc hs]
    apply tsum_congr
    intro k
    have hc' : cFun k D.b = B.rC k := hJc_right k
    have hs' : sFun k D.b = B.rS k := hJs_right k
    rw [hc', hs', sub_zero, Real.cos_sub_pi_div_two]

theorem coeffC_sub {q : ℕ} {D : Domain1D} (u v : Wq q D) (k : ℕ) :
    coeffC (u - v) k = coeffC u k - coeffC v k := by
  ext x
  simp [coeffC, sub_eq_add_neg]

theorem coeffS_sub {q : ℕ} {D : Domain1D} (u v : Wq q D) (k : ℕ) :
    coeffS (u - v) k = coeffS u k - coeffS v k := by
  ext x
  simp [coeffS, sub_eq_add_neg]

theorem coeffC_neg {q : ℕ} {D : Domain1D} (u : Wq q D) (k : ℕ) :
    coeffC (-u) k = -coeffC u k := by
  ext x
  simp [coeffC]

theorem coeffS_neg {q : ℕ} {D : Domain1D} (u : Wq q D) (k : ℕ) :
    coeffS (-u) k = -coeffS u k := by
  ext x
  simp [coeffS]

theorem closedFun_sub {D : Domain1D} (f g : CC D) :
    closedFun (f - g) = fun x => closedFun f x - closedFun g x := by
  funext x
  unfold closedFun
  by_cases hx : x ∈ Set.Icc D.a D.b
  · simp only [dite_eq_left hx, ContinuousMap.sub_apply]
  · simp only [dite_eq_right hx, sub_zero]

def StrongSpaceC2On.congr {D : Domain1D} {f g : ℝ → ℝ}
    (J : StrongSpaceC2On D f) (h : EqOn g f D.closed) : StrongSpaceC2On D g where
  fx := J.fx
  fxx := J.fxx
  deriv x hx := (J.deriv x hx).congr_of_mem (fun y hy => h (show y ∈ D.closed from hy)) hx
  deriv2 := J.deriv2
  continuous_fxx := J.continuous_fxx

theorem exists_abs_bound_Icc {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc D.a D.b)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ D.closed, |f x| ≤ A := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := fun z => |f z|) ⟨D.a, le_rfl, D.hab.le⟩ hf.abs
  refine ⟨|f x|, abs_nonneg _, fun y hy => ?_⟩
  exact hmax (show y ∈ Set.Icc D.a D.b from hy)

private theorem modal_bound_summable {D : Domain1D} {ν c A : ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) {M0 T : ℕ → ℝ}
    (hM0 : Summable M0)
    (hM02 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0 k)
    (hT : Summable T) :
    let η := min (D.length / 2) (ν / (2 * (A + 1)))
    let C : ℕ → ℝ := fun k =>
      (2 / ν) * (A * (2 * M0 k / η) + (c + ν * (k : ℝ) ^ 2) * M0 k + T k)
    (Summable fun k => 2 * M0 k / η + η * C k) ∧ Summable C := by
  intro η C
  have hη : 0 < η := modal_eta_pos hν hA
  have s1 : Summable fun k => (A * (2 / η)) * M0 k := hM0.mul_left _
  have s2 : Summable fun k => c * M0 k := hM0.mul_left c
  have s3 : Summable fun (k : ℕ) => (ν * (k : ℝ) ^ 2) * M0 k := by
    have h := hM02.mul_left ν
    refine h.congr fun k => by ring
  have s4 : Summable fun k => T k := hT
  have hD : Summable fun k =>
      A * (2 * M0 k / η) + (c + ν * (k : ℝ) ^ 2) * M0 k + T k := by
    have h12 := s1.add s2
    have h123 := h12.add s3
    have h1234 := h123.add s4
    refine h1234.congr fun k => ?_
    field_simp [hη.ne']
    ring
  have hC : Summable C := by
    have h := hD.mul_left (2 / ν)
    refine h.congr fun k => ?_
    dsimp [C]
  have hM1 : Summable fun k => 2 * M0 k / η + η * C k := by
    have h1 : Summable fun k => M0 k * (2 / η) := hM0.mul_right _
    have h1' : Summable fun k => 2 * M0 k / η := h1.congr fun k => by ring
    have h2 : Summable fun k => η * C k := hC.mul_left η
    refine (h1'.add h2).congr fun k => by ring
  exact ⟨hM1, hC⟩

private theorem modal_bound_fx_nonneg {D : Domain1D} {ν c A : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hA : 0 ≤ A) {M0 T : ℕ → ℝ} (k : ℕ)
    (hM0 : 0 ≤ M0 k) (hT : 0 ≤ T k) :
    let η := min (D.length / 2) (ν / (2 * (A + 1)))
    let C : ℝ := (2 / ν) *
      (A * (2 * M0 k / η) + (c + ν * (k : ℝ) ^ 2) * M0 k + T k)
    0 ≤ 2 * M0 k / η + η * C := by
  intro η C
  have hη : 0 < η := modal_eta_pos hν hA
  have hC : 0 ≤ C := by
    apply mul_nonneg (by positivity)
    have h1 : 0 ≤ A * (2 * M0 k / η) :=
      mul_nonneg hA (div_nonneg (by linarith) hη.le)
    have h2 : 0 ≤ (c + ν * (k : ℝ) ^ 2) * M0 k := by
      have hcν : 0 ≤ c + ν * (k : ℝ) ^ 2 := by
        have := mul_nonneg hν.le (sq_nonneg (k : ℝ)); linarith [hc.le]
      exact mul_nonneg hcν hM0
    linarith
  have h1 : 0 ≤ 2 * M0 k / η := div_nonneg (by linarith) hη.le
  have h2 : 0 ≤ η * C := mul_nonneg hη.le hC
  linarith

theorem weight_ge_sq {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (k : ℝ) ^ 2 ≤ weight q k := by
  have hbase : 1 ≤ 1 + (k : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : (1 + (k : ℝ)) ^ 2 ≤ (1 + (k : ℝ)) ^ q :=
    pow_le_pow_right₀ hbase hq
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold weight
  exact (by nlinarith : (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 2).trans hpow

theorem summable_coeffC_k2 {q : ℕ} {D : Domain1D} (hq : 2 ≤ q) (u : Wq q D) :
    Summable fun (k : ℕ) => (k : ℝ) ^ 2 * ‖coeffC u k‖ := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (norm_nonneg _)) (fun k => ?_)
    (summable_coeff_k2_mul hq u)
  have h : 0 ≤ (k : ℝ) ^ 2 * ‖coeffS u k‖ :=
    mul_nonneg (sq_nonneg _) (norm_nonneg _)
  nlinarith

theorem summable_coeffS_k2 {q : ℕ} {D : Domain1D} (hq : 2 ≤ q) (u : Wq q D) :
    Summable fun (k : ℕ) => (k : ℝ) ^ 2 * ‖coeffS u k‖ := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (norm_nonneg _)) (fun k => ?_)
    (summable_coeff_k2_mul hq u)
  have h : 0 ≤ (k : ℝ) ^ 2 * ‖coeffC u k‖ :=
    mul_nonneg (sq_nonneg _) (norm_nonneg _)
  nlinarith

theorem summable_bdy_lC_abs {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) :
    Summable fun k => |B.lC k| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (summable_bdy_abs B)
  have := abs_nonneg (B.lS k)
  have := abs_nonneg (B.rC k)
  have := abs_nonneg (B.rS k)
  linarith

theorem summable_bdy_lS_abs {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) :
    Summable fun k => |B.lS k| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (summable_bdy_abs B)
  have := abs_nonneg (B.lC k)
  have := abs_nonneg (B.rC k)
  have := abs_nonneg (B.rS k)
  linarith

theorem summable_bdy_rC_abs {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) :
    Summable fun k => |B.rC k| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (summable_bdy_abs B)
  have := abs_nonneg (B.lC k)
  have := abs_nonneg (B.lS k)
  have := abs_nonneg (B.rS k)
  linarith

theorem summable_bdy_rS_abs {q : ℕ} {D : Domain1D} (B : BoundaryModes q D) :
    Summable fun k => |B.rS k| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (summable_bdy_abs B)
  have := abs_nonneg (B.lC k)
  have := abs_nonneg (B.lS k)
  have := abs_nonneg (B.rC k)
  linarith

theorem summable_bdy_lC_k2 {q : ℕ} {D : Domain1D} (hq : 2 ≤ q) (B : BoundaryModes q D) :
    Summable fun (k : ℕ) => (k : ℝ) ^ 2 * |B.lC k| := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun k => ?_) B.summable
  have hkw := weight_ge_sq hq k
  have hnon : 0 ≤ |B.lC k| + |B.lS k| + |B.rC k| + |B.rS k| := by positivity
  calc
    (k : ℝ) ^ 2 * |B.lC k| ≤ weight q k * |B.lC k| :=
      mul_le_mul_of_nonneg_right hkw (abs_nonneg _)
    _ ≤ weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) := by
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      linarith [abs_nonneg (B.lS k), abs_nonneg (B.rC k), abs_nonneg (B.rS k)]

theorem summable_bdy_lS_k2 {q : ℕ} {D : Domain1D} (hq : 2 ≤ q) (B : BoundaryModes q D) :
    Summable fun (k : ℕ) => (k : ℝ) ^ 2 * |B.lS k| := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun k => ?_) B.summable
  have hkw := weight_ge_sq hq k
  calc
    (k : ℝ) ^ 2 * |B.lS k| ≤ weight q k * |B.lS k| :=
      mul_le_mul_of_nonneg_right hkw (abs_nonneg _)
    _ ≤ weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) := by
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      linarith [abs_nonneg (B.lC k), abs_nonneg (B.rC k), abs_nonneg (B.rS k)]

theorem summable_bdy_rC_k2 {q : ℕ} {D : Domain1D} (hq : 2 ≤ q) (B : BoundaryModes q D) :
    Summable fun (k : ℕ) => (k : ℝ) ^ 2 * |B.rC k| := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun k => ?_) B.summable
  have hkw := weight_ge_sq hq k
  calc
    (k : ℝ) ^ 2 * |B.rC k| ≤ weight q k * |B.rC k| :=
      mul_le_mul_of_nonneg_right hkw (abs_nonneg _)
    _ ≤ weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) := by
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      linarith [abs_nonneg (B.lC k), abs_nonneg (B.lS k), abs_nonneg (B.rS k)]

theorem summable_bdy_rS_k2 {q : ℕ} {D : Domain1D} (hq : 2 ≤ q) (B : BoundaryModes q D) :
    Summable fun (k : ℕ) => (k : ℝ) ^ 2 * |B.rS k| := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun k => ?_) B.summable
  have hkw := weight_ge_sq hq k
  calc
    (k : ℝ) ^ 2 * |B.rS k| ≤ weight q k * |B.rS k| :=
      mul_le_mul_of_nonneg_right hkw (abs_nonneg _)
    _ ≤ weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) := by
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      linarith [abs_nonneg (B.lC k), abs_nonneg (B.lS k), abs_nonneg (B.rC k)]

private theorem summable_max_add_div {c : ℝ} {l r h : ℕ → ℝ}
    (hl : Summable fun k => |l k|) (hr : Summable fun k => |r k|)
    (hh : Summable h) :
    Summable fun k => max |l k| |r k| + h k / c := by
  have hmax : Summable fun k => max |l k| |r k| := by
    refine Summable.of_nonneg_of_le (fun k => le_max_of_le_left (abs_nonneg _))
      (fun k => ?_) (hl.add hr)
    exact max_le (by linarith [abs_nonneg (r k)]) (by linarith [abs_nonneg (l k)])
  have hdiv : Summable fun k => h k / c := by
    have := hh.mul_left (1 / c)
    refine this.congr fun k => by ring
  refine (hmax.add hdiv).congr fun k => ?_
  ring

private theorem summable_max_add_div_k2 {c : ℝ} {l r h : ℕ → ℝ}
    (hl : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * |l k|)
    (hr : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * |r k|)
    (hh : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * h k) :
    Summable fun (k : ℕ) =>
      (k : ℝ) ^ 2 * (max |l k| |r k| + h k / c) := by
  have hmax : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * max |l k| |r k| := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (sq_nonneg _) (le_max_of_le_left (abs_nonneg _))) (fun k => ?_)
      (hl.add hr)
    have hmaxle : max |l k| |r k| ≤ |l k| + |r k| :=
      max_le (by linarith [abs_nonneg (r k)]) (by linarith [abs_nonneg (l k)])
    calc
      (k : ℝ) ^ 2 * max |l k| |r k| ≤ (k : ℝ) ^ 2 * (|l k| + |r k|) :=
        mul_le_mul_of_nonneg_left hmaxle (sq_nonneg _)
      _ = (k : ℝ) ^ 2 * |l k| + (k : ℝ) ^ 2 * |r k| := by ring
  have hdiv : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * (h k / c) := by
    have := hh.mul_left (1 / c)
    refine this.congr fun k => by ring
  refine (hmax.add hdiv).congr fun k => ?_
  ring

private theorem modal_bound_C_nonneg {D : Domain1D} {ν c A : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hA : 0 ≤ A) {M0 T : ℕ → ℝ} (k : ℕ)
    (hM0 : 0 ≤ M0 k) (hT : 0 ≤ T k) :
    let η := min (D.length / 2) (ν / (2 * (A + 1)))
    0 ≤ (2 / ν) * (A * (2 * M0 k / η) + (c + ν * (k : ℝ) ^ 2) * M0 k + T k) := by
  intro η
  have hη : 0 < η := modal_eta_pos hν hA
  apply mul_nonneg (by positivity)
  have h1 : 0 ≤ A * (2 * M0 k / η) := mul_nonneg hA (div_nonneg (by linarith) hη.le)
  have h2 : 0 ≤ (c + ν * (k : ℝ) ^ 2) * M0 k := by
    have hcν : 0 ≤ c + ν * (k : ℝ) ^ 2 := by
      have := mul_nonneg hν.le (sq_nonneg (k : ℝ)); linarith [hc.le]
    exact mul_nonneg hcν hM0
  linarith

/-- Unconditional semilinear strip existence and uniqueness in `Wq`, with
classical PDE reconstruction and global uniqueness in the contraction ball. -/
theorem semilinear_strip_exists_unique {D : Domain1D} {q : ℕ} (hq : 2 ≤ q)
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b))
    (F : Wq q D) (B : BoundaryModes q D)
    (N : Wq q D → Wq q D) (N_pt : ℝ → ℝ → ℝ → ℝ)
    (hN_eval : ∀ (u : Wq q D) (x y : ℝ), eval (N u) x y = N_pt x y (eval u x y))
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hN_bound : ∀ u : Wq q D, ‖u‖ ≤ R → ‖N u‖ ≤ M)
    (hN_lip : ∀ u v : Wq q D, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖N u - N v‖ ≤ L * ‖u - v‖)
    (hRmap : ‖linSolution hν hc drift hdrift F B‖ + (1 / c) * M ≤ R)
    (hLc : L / c < 1) :
    let S := stripOfDomain D
    ∃ uStar : Wq q D, ‖uStar‖ ≤ R ∧
      uStar = linSolution hν hc drift hdrift F B -
        linInvZero hν hc drift hdrift (N uStar) ∧
      (∀ v : Wq q D, ‖v‖ ≤ R →
        v = linSolution hν hc drift hdrift F B -
          linInvZero hν hc drift hdrift (N v) → v = uStar) ∧
      ∃ J : StripEllipticJet2D S (modeFunction uStar),
        (∀ x ∈ D.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
        (∀ x ∈ D.interior, ∀ y,
          -ν * J.uxx x y - ν * J.uyy x y + drift x * J.ux x y +
            c * modeFunction uStar x y + N_pt x y (modeFunction uStar x y) =
              eval F x y) ∧
        (∀ y, modeFunction uStar D.a y = bdyLeftFun B y) ∧
        (∀ y, modeFunction uStar D.b y = bdyRightFun B y) := by
  intro S
  obtain ⟨uStar, huStar_norm, hfix, huniq⟩ :=
    fixed_point_of_contraction hν hc drift hdrift F B N hR hM hL
      hN_bound hN_lip hRmap hLc
  let uLin := linSolution hν hc drift hdrift F B
  let Sop : Wq q D → Wq q D := fun z => linInvZero hν hc drift hdrift z
  have hfix' : uStar = uLin - Sop (N uStar) := by
    simpa only [uLin, Sop] using hfix
  have hcoeffC : ∀ k, coeffC uStar k = coeffC uLin k - coeffC (Sop (N uStar)) k := by
    intro k
    have h := congrArg (fun z : Wq q D => coeffC z k) hfix'
    rw [coeffC_sub] at h
    exact h
  have hcoeffS : ∀ k, coeffS uStar k = coeffS uLin k - coeffS (Sop (N uStar)) k := by
    intro k
    have h := congrArg (fun z : Wq q D => coeffS z k) hfix'
    rw [coeffS_sub] at h
    exact h
  let w1C : ℕ → ℝ → ℝ := fun k =>
    modalAmp hν hc drift hdrift k (coeffC F k) (B.lC k) (B.rC k)
  let w2C : ℕ → ℝ → ℝ := fun k =>
    modalAmp hν hc drift hdrift k (coeffC (N uStar) k) 0 0
  let w1S : ℕ → ℝ → ℝ := fun k =>
    modalAmp hν hc drift hdrift k (coeffS F k) (B.lS k) (B.rS k)
  let w2S : ℕ → ℝ → ℝ := fun k =>
    modalAmp hν hc drift hdrift k (coeffS (N uStar) k) 0 0
  let J1C : ∀ k, StrongSpaceC2On D (w1C k) := fun k =>
    modalJet hν hc drift hdrift k (coeffC F k) (B.lC k) (B.rC k)
  let J2C : ∀ k, StrongSpaceC2On D (w2C k) := fun k =>
    modalJet hν hc drift hdrift k (coeffC (N uStar) k) 0 0
  let J1S : ∀ k, StrongSpaceC2On D (w1S k) := fun k =>
    modalJet hν hc drift hdrift k (coeffS F k) (B.lS k) (B.rS k)
  let J2S : ∀ k, StrongSpaceC2On D (w2S k) := fun k =>
    modalJet hν hc drift hdrift k (coeffS (N uStar) k) 0 0
  have hEqC : ∀ k, EqOn (coeffCFun uStar k)
      (fun x => w1C k x + (-1) * w2C k x) D.closed := by
    intro k x hx
    have hxI : x ∈ Set.Icc D.a D.b := hx
    have hv1 : coeffC uLin k ⟨x, hxI⟩ = w1C k x := by
      change coeffC (linSolution hν hc drift hdrift F B) k ⟨x, hxI⟩ = w1C k x
      rw [coeffC_linSolution]
      unfold linCoeffC
      rw [closedMap_apply]
    have hv2 : coeffC (Sop (N uStar)) k ⟨x, hxI⟩ = w2C k x := by
      change coeffC (linInvZero hν hc drift hdrift (N uStar)) k ⟨x, hxI⟩ = w2C k x
      rw [coeffC_linInvZero]
      rw [closedMap_apply]
    unfold coeffCFun closedFun
    rw [dite_eq_left hxI]
    rw [hcoeffC k, ContinuousMap.sub_apply, hv1, hv2]
    ring
  have hEqS : ∀ k, EqOn (coeffSFun uStar k)
      (fun x => w1S k x + (-1) * w2S k x) D.closed := by
    intro k x hx
    have hxI : x ∈ Set.Icc D.a D.b := hx
    have hv1 : coeffS uLin k ⟨x, hxI⟩ = w1S k x := by
      change coeffS (linSolution hν hc drift hdrift F B) k ⟨x, hxI⟩ = w1S k x
      rw [coeffS_linSolution]
      unfold linCoeffS
      rw [closedMap_apply]
    have hv2 : coeffS (Sop (N uStar)) k ⟨x, hxI⟩ = w2S k x := by
      change coeffS (linInvZero hν hc drift hdrift (N uStar)) k ⟨x, hxI⟩ = w2S k x
      rw [coeffS_linInvZero]
      rw [closedMap_apply]
    unfold coeffSFun closedFun
    rw [dite_eq_left hxI]
    rw [hcoeffS k, ContinuousMap.sub_apply, hv1, hv2]
    ring
  let Jc : ∀ k, StrongSpaceC2On D (coeffCFun uStar k) := fun k =>
    StrongSpaceC2On.congr ((J1C k).addScaled (J2C k) (-1)) (hEqC k)
  let Js : ∀ k, StrongSpaceC2On D (coeffSFun uStar k) := fun k =>
    StrongSpaceC2On.congr ((J1S k).addScaled (J2S k) (-1)) (hEqS k)
  have hJc_left : ∀ k, coeffCFun uStar k D.a = B.lC k := by
    intro k
    rw [hEqC k (x := D.a) ⟨le_rfl, D.hab.le⟩]
    change w1C k D.a + (-1) * w2C k D.a = B.lC k
    have h1 : w1C k D.a = B.lC k := by
      dsimp [w1C]
      exact modalAmp_left hν hc drift hdrift k (coeffC F k) (B.lC k) (B.rC k)
    have h2 : w2C k D.a = 0 := by
      dsimp [w2C]
      exact modalAmp_left hν hc drift hdrift k (coeffC (N uStar) k) 0 0
    rw [h1, h2]
    ring
  have hJc_right : ∀ k, coeffCFun uStar k D.b = B.rC k := by
    intro k
    rw [hEqC k (x := D.b) ⟨D.hab.le, le_rfl⟩]
    change w1C k D.b + (-1) * w2C k D.b = B.rC k
    have h1 : w1C k D.b = B.rC k := by
      dsimp [w1C]
      exact modalAmp_right hν hc drift hdrift k (coeffC F k) (B.lC k) (B.rC k)
    have h2 : w2C k D.b = 0 := by
      dsimp [w2C]
      exact modalAmp_right hν hc drift hdrift k (coeffC (N uStar) k) 0 0
    rw [h1, h2]
    ring
  have hJs_left : ∀ k, coeffSFun uStar k D.a = B.lS k := by
    intro k
    rw [hEqS k (x := D.a) ⟨le_rfl, D.hab.le⟩]
    change w1S k D.a + (-1) * w2S k D.a = B.lS k
    have h1 : w1S k D.a = B.lS k := by
      dsimp [w1S]
      exact modalAmp_left hν hc drift hdrift k (coeffS F k) (B.lS k) (B.rS k)
    have h2 : w2S k D.a = 0 := by
      dsimp [w2S]
      exact modalAmp_left hν hc drift hdrift k (coeffS (N uStar) k) 0 0
    rw [h1, h2]
    ring
  have hJs_right : ∀ k, coeffSFun uStar k D.b = B.rS k := by
    intro k
    rw [hEqS k (x := D.b) ⟨D.hab.le, le_rfl⟩]
    change w1S k D.b + (-1) * w2S k D.b = B.rS k
    have h1 : w1S k D.b = B.rS k := by
      dsimp [w1S]
      exact modalAmp_right hν hc drift hdrift k (coeffS F k) (B.lS k) (B.rS k)
    have h2 : w2S k D.b = 0 := by
      dsimp [w2S]
      exact modalAmp_right hν hc drift hdrift k (coeffS (N uStar) k) 0 0
    rw [h1, h2]
    ring
  have hJc_fx : ∀ k x, (Jc k).fx x = (J1C k).fx x + (-1) * (J2C k).fx x := by
    intro k x
    rfl
  have hJc_fxx : ∀ k x, (Jc k).fxx x = (J1C k).fxx x + (-1) * (J2C k).fxx x := by
    intro k x
    rfl
  have hJs_fx : ∀ k x, (Js k).fx x = (J1S k).fx x + (-1) * (J2S k).fx x := by
    intro k x
    rfl
  have hJs_fxx : ∀ k x, (Js k).fxx x = (J1S k).fxx x + (-1) * (J2S k).fxx x := by
    intro k x
    rfl
  have hJc_eq : ∀ k x, x ∈ D.interior →
      -ν * (Jc k).fxx x + drift x * (Jc k).fx x +
        (c + ν * (k : ℝ) ^ 2) * coeffCFun uStar k x =
        closedFun (coeffC (F - N uStar) k) x := by
    intro k x hx
    have e1 := modalAmp_equation hν hc drift hdrift k (coeffC F k) (B.lC k) (B.rC k) hx
    have e2 := modalAmp_equation hν hc drift hdrift k (coeffC (N uStar) k) 0 0 hx
    have hval := hEqC k (x := x) (Set.Ioo_subset_Icc_self hx)
    have hsrc : closedFun (coeffC (F - N uStar) k) x =
        closedFun (coeffC F k) x - closedFun (coeffC (N uStar) k) x := by
      rw [coeffC_sub]
      exact congrFun (closedFun_sub (coeffC F k) (coeffC (N uStar) k)) x
    rw [hval, hJc_fx k x, hJc_fxx k x, hsrc]
    dsimp only [J1C, J2C, w1C, w2C] at e1 e2 ⊢
    linear_combination e1 - e2
  have hJs_eq : ∀ k x, x ∈ D.interior →
      -ν * (Js k).fxx x + drift x * (Js k).fx x +
        (c + ν * (k : ℝ) ^ 2) * coeffSFun uStar k x =
        closedFun (coeffS (F - N uStar) k) x := by
    intro k x hx
    have e1 := modalAmp_equation hν hc drift hdrift k (coeffS F k) (B.lS k) (B.rS k) hx
    have e2 := modalAmp_equation hν hc drift hdrift k (coeffS (N uStar) k) 0 0 hx
    have hval := hEqS k (x := x) (Set.Ioo_subset_Icc_self hx)
    have hsrc : closedFun (coeffS (F - N uStar) k) x =
        closedFun (coeffS F k) x - closedFun (coeffS (N uStar) k) x := by
      rw [coeffS_sub]
      exact congrFun (closedFun_sub (coeffS F k) (coeffS (N uStar) k)) x
    rw [hval, hJs_fx k x, hJs_fxx k x, hsrc]
    dsimp only [J1S, J2S, w1S, w2S] at e1 e2 ⊢
    linear_combination e1 - e2
  obtain ⟨A, hA0, hAdrift⟩ := exists_abs_bound_Icc (D := D) (f := drift) hdrift.continuousOn
  let η0 : ℝ := min (D.length / 2) (ν / (2 * (A + 1)))
  let Cbd : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ := fun M0 T k =>
    (2 / ν) * (A * (2 * M0 k / η0) + (c + ν * (k : ℝ) ^ 2) * M0 k + T k)
  let M1bd : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ := fun M0 T k =>
    2 * M0 k / η0 + η0 * Cbd M0 T k
  let M0C1 : ℕ → ℝ := fun k => max |B.lC k| |B.rC k| + ‖coeffC F k‖ / c
  let M0C2 : ℕ → ℝ := fun k => ‖coeffC (N uStar) k‖ / c
  let M0S1 : ℕ → ℝ := fun k => max |B.lS k| |B.rS k| + ‖coeffS F k‖ / c
  let M0S2 : ℕ → ℝ := fun k => ‖coeffS (N uStar) k‖ / c
  let TC1 : ℕ → ℝ := fun k => ‖coeffC F k‖
  let TC2 : ℕ → ℝ := fun k => ‖coeffC (N uStar) k‖
  let TS1 : ℕ → ℝ := fun k => ‖coeffS F k‖
  let TS2 : ℕ → ℝ := fun k => ‖coeffS (N uStar) k‖
  have hM0C1n : ∀ k, 0 ≤ M0C1 k := fun k =>
    add_nonneg (le_max_of_le_left (abs_nonneg _)) (div_nonneg (norm_nonneg _) hc.le)
  have hM0C2n : ∀ k, 0 ≤ M0C2 k := fun k => div_nonneg (norm_nonneg _) hc.le
  have hM0S1n : ∀ k, 0 ≤ M0S1 k := fun k =>
    add_nonneg (le_max_of_le_left (abs_nonneg _)) (div_nonneg (norm_nonneg _) hc.le)
  have hM0S2n : ∀ k, 0 ≤ M0S2 k := fun k => div_nonneg (norm_nonneg _) hc.le
  have hTC1 := summable_coeffC_norm F
  have hTC2 := summable_coeffC_norm (N uStar)
  have hTS1 := summable_coeffS_norm F
  have hTS2 := summable_coeffS_norm (N uStar)
  have hM0C1 : Summable M0C1 := by
    have h := summable_max_add_div (c := c) (l := B.lC) (r := B.rC)
      (h := fun k => ‖coeffC F k‖) (summable_bdy_lC_abs B) (summable_bdy_rC_abs B)
      (summable_coeffC_norm F)
    simpa only [M0C1] using h
  have hM0C1k2 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0C1 k := by
    have h := summable_max_add_div_k2 (c := c) (l := B.lC) (r := B.rC)
      (h := fun k => ‖coeffC F k‖) (summable_bdy_lC_k2 hq B) (summable_bdy_rC_k2 hq B)
      (summable_coeffC_k2 hq F)
    simpa only [M0C1] using h
  have hM0S1 : Summable M0S1 := by
    have h := summable_max_add_div (c := c) (l := B.lS) (r := B.rS)
      (h := fun k => ‖coeffS F k‖) (summable_bdy_lS_abs B) (summable_bdy_rS_abs B)
      (summable_coeffS_norm F)
    simpa only [M0S1] using h
  have hM0S1k2 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0S1 k := by
    have h := summable_max_add_div_k2 (c := c) (l := B.lS) (r := B.rS)
      (h := fun k => ‖coeffS F k‖) (summable_bdy_lS_k2 hq B) (summable_bdy_rS_k2 hq B)
      (summable_coeffS_k2 hq F)
    simpa only [M0S1] using h
  have hM0C2 : Summable M0C2 := by
    have h := (summable_coeffC_norm (N uStar)).mul_left (1 / c)
    refine h.congr fun k => ?_
    dsimp [M0C2]
    ring
  have hM0C2k2 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0C2 k := by
    have h := (summable_coeffC_k2 hq (N uStar)).mul_left (1 / c)
    refine h.congr fun k => ?_
    dsimp [M0C2]
    ring
  have hM0S2 : Summable M0S2 := by
    have h := (summable_coeffS_norm (N uStar)).mul_left (1 / c)
    refine h.congr fun k => ?_
    dsimp [M0S2]
    ring
  have hM0S2k2 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0S2 k := by
    have h := (summable_coeffS_k2 hq (N uStar)).mul_left (1 / c)
    refine h.congr fun k => ?_
    dsimp [M0S2]
    ring
  have hCbC1 := modal_bound_summable (D := D) (ν := ν) (c := c) (A := A)
    hν hA0 hM0C1 hM0C1k2 hTC1
  have hCbC2 := modal_bound_summable (D := D) (ν := ν) (c := c) (A := A)
    hν hA0 hM0C2 hM0C2k2 hTC2
  have hCbS1 := modal_bound_summable (D := D) (ν := ν) (c := c) (A := A)
    hν hA0 hM0S1 hM0S1k2 hTS1
  have hCbS2 := modal_bound_summable (D := D) (ν := ν) (c := c) (A := A)
    hν hA0 hM0S2 hM0S2k2 hTS2
  have hM1C1 : Summable (M1bd M0C1 TC1) := by
    simpa only [M1bd, Cbd, η0] using hCbC1.1
  have hM1C2 : Summable (M1bd M0C2 TC2) := by
    simpa only [M1bd, Cbd, η0] using hCbC2.1
  have hM1S1 : Summable (M1bd M0S1 TS1) := by
    simpa only [M1bd, Cbd, η0] using hCbS1.1
  have hM1S2 : Summable (M1bd M0S2 TS2) := by
    simpa only [M1bd, Cbd, η0] using hCbS2.1
  have hCbC1s : Summable (Cbd M0C1 TC1) := by
    simpa only [Cbd, η0] using hCbC1.2
  have hCbC2s : Summable (Cbd M0C2 TC2) := by
    simpa only [Cbd, η0] using hCbC2.2
  have hCbS1s : Summable (Cbd M0S1 TS1) := by
    simpa only [Cbd, η0] using hCbS1.2
  have hCbS2s : Summable (Cbd M0S2 TS2) := by
    simpa only [Cbd, η0] using hCbS2.2
  have hboundC1 : ∀ k, (∀ x ∈ D.closed, |(J1C k).fx x| ≤ M1bd M0C1 TC1 k) ∧
      (∀ x ∈ D.closed, |(J1C k).fxx x| ≤ Cbd M0C1 TC1 k) := by
    intro k
    have hM0b : ∀ x ∈ D.closed, |w1C k x| ≤ M0C1 k := by
      intro x hx
      dsimp [w1C, M0C1]
      exact modalAmp_abs_le hν hc drift hdrift k (coeffC F k) (B.lC k) (B.rC k) hx
    have hTb : ∀ x ∈ D.closed, |closedFun (coeffC F k) x| ≤ TC1 k :=
      fun x _ => abs_closedFun_le _ x
    have h := modalAmp_derivative_bounds hν hc drift hdrift k (coeffC F k) (B.lC k) (B.rC k)
      hA0 hAdrift (hM0C1n k) hM0b (norm_nonneg _) hTb
    simpa only [M1bd, Cbd, η0, J1C, w1C, TC1] using h
  have hboundC2 : ∀ k, (∀ x ∈ D.closed, |(J2C k).fx x| ≤ M1bd M0C2 TC2 k) ∧
      (∀ x ∈ D.closed, |(J2C k).fxx x| ≤ Cbd M0C2 TC2 k) := by
    intro k
    have hM0b : ∀ x ∈ D.closed, |w2C k x| ≤ M0C2 k := by
      intro x hx
      have h := modalAmp_abs_le hν hc drift hdrift k (coeffC (N uStar) k) 0 0 hx
      simpa only [w2C, M0C2, abs_zero, max_self, zero_add] using h
    have hTb : ∀ x ∈ D.closed, |closedFun (coeffC (N uStar) k) x| ≤ TC2 k :=
      fun x _ => abs_closedFun_le _ x
    have h := modalAmp_derivative_bounds hν hc drift hdrift k (coeffC (N uStar) k) 0 0
      hA0 hAdrift (hM0C2n k) hM0b (norm_nonneg _) hTb
    simpa only [M1bd, Cbd, η0, J2C, w2C, TC2] using h
  have hboundS1 : ∀ k, (∀ x ∈ D.closed, |(J1S k).fx x| ≤ M1bd M0S1 TS1 k) ∧
      (∀ x ∈ D.closed, |(J1S k).fxx x| ≤ Cbd M0S1 TS1 k) := by
    intro k
    have hM0b : ∀ x ∈ D.closed, |w1S k x| ≤ M0S1 k := by
      intro x hx
      dsimp [w1S, M0S1]
      exact modalAmp_abs_le hν hc drift hdrift k (coeffS F k) (B.lS k) (B.rS k) hx
    have hTb : ∀ x ∈ D.closed, |closedFun (coeffS F k) x| ≤ TS1 k :=
      fun x _ => abs_closedFun_le _ x
    have h := modalAmp_derivative_bounds hν hc drift hdrift k (coeffS F k) (B.lS k) (B.rS k)
      hA0 hAdrift (hM0S1n k) hM0b (norm_nonneg _) hTb
    simpa only [M1bd, Cbd, η0, J1S, w1S, TS1] using h
  have hboundS2 : ∀ k, (∀ x ∈ D.closed, |(J2S k).fx x| ≤ M1bd M0S2 TS2 k) ∧
      (∀ x ∈ D.closed, |(J2S k).fxx x| ≤ Cbd M0S2 TS2 k) := by
    intro k
    have hM0b : ∀ x ∈ D.closed, |w2S k x| ≤ M0S2 k := by
      intro x hx
      have h := modalAmp_abs_le hν hc drift hdrift k (coeffS (N uStar) k) 0 0 hx
      simpa only [w2S, M0S2, abs_zero, max_self, zero_add] using h
    have hTb : ∀ x ∈ D.closed, |closedFun (coeffS (N uStar) k) x| ≤ TS2 k :=
      fun x _ => abs_closedFun_le _ x
    have h := modalAmp_derivative_bounds hν hc drift hdrift k (coeffS (N uStar) k) 0 0
      hA0 hAdrift (hM0S2n k) hM0b (norm_nonneg _) hTb
    simpa only [M1bd, Cbd, η0, J2S, w2S, TS2] using h
  have hJc_bounds : ∀ k,
      (∀ x ∈ D.closed, |(Jc k).fx x| ≤ M1bd M0C1 TC1 k + M1bd M0C2 TC2 k) ∧
      (∀ x ∈ D.closed, |(Jc k).fxx x| ≤ Cbd M0C1 TC1 k + Cbd M0C2 TC2 k) := by
    intro k
    constructor
    · intro x hx
      rw [hJc_fx k x]
      have h1 := (hboundC1 k).1 x hx
      have h2 := (hboundC2 k).1 x hx
      calc
        |(J1C k).fx x + (-1) * (J2C k).fx x|
            ≤ |(J1C k).fx x| + |(-1) * (J2C k).fx x| := abs_add_le _ _
        _ = |(J1C k).fx x| + |(J2C k).fx x| := by
          rw [abs_mul, abs_neg, abs_one, one_mul]
        _ ≤ _ := add_le_add h1 h2
    · intro x hx
      rw [hJc_fxx k x]
      have h1 := (hboundC1 k).2 x hx
      have h2 := (hboundC2 k).2 x hx
      calc
        |(J1C k).fxx x + (-1) * (J2C k).fxx x|
            ≤ |(J1C k).fxx x| + |(-1) * (J2C k).fxx x| := abs_add_le _ _
        _ = |(J1C k).fxx x| + |(J2C k).fxx x| := by
          rw [abs_mul, abs_neg, abs_one, one_mul]
        _ ≤ _ := add_le_add h1 h2
  have hJs_bounds : ∀ k,
      (∀ x ∈ D.closed, |(Js k).fx x| ≤ M1bd M0S1 TS1 k + M1bd M0S2 TS2 k) ∧
      (∀ x ∈ D.closed, |(Js k).fxx x| ≤ Cbd M0S1 TS1 k + Cbd M0S2 TS2 k) := by
    intro k
    constructor
    · intro x hx
      rw [hJs_fx k x]
      have h1 := (hboundS1 k).1 x hx
      have h2 := (hboundS2 k).1 x hx
      calc
        |(J1S k).fx x + (-1) * (J2S k).fx x|
            ≤ |(J1S k).fx x| + |(-1) * (J2S k).fx x| := abs_add_le _ _
        _ = |(J1S k).fx x| + |(J2S k).fx x| := by
          rw [abs_mul, abs_neg, abs_one, one_mul]
        _ ≤ _ := add_le_add h1 h2
    · intro x hx
      rw [hJs_fxx k x]
      have h1 := (hboundS1 k).2 x hx
      have h2 := (hboundS2 k).2 x hx
      calc
        |(J1S k).fxx x + (-1) * (J2S k).fxx x|
            ≤ |(J1S k).fxx x| + |(-1) * (J2S k).fxx x| := abs_add_le _ _
        _ = |(J1S k).fxx x| + |(J2S k).fxx x| := by
          rw [abs_mul, abs_neg, abs_one, one_mul]
        _ ≤ _ := add_le_add h1 h2
  have hnorm_fxC : ∀ k,
      ‖closedMapClosed (Jc k).continuousOn_fx‖ ≤ M1bd M0C1 TC1 k + M1bd M0C2 TC2 k := by
    intro k
    have hnon : 0 ≤ M1bd M0C1 TC1 k + M1bd M0C2 TC2 k :=
      add_nonneg (modal_bound_fx_nonneg hν hc hA0 k (hM0C1n k) (norm_nonneg _))
        (modal_bound_fx_nonneg hν hc hA0 k (hM0C2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJc_bounds k).1 x.1 (show x.1 ∈ D.closed from x.2)
  have hnorm_fxS : ∀ k,
      ‖closedMapClosed (Js k).continuousOn_fx‖ ≤ M1bd M0S1 TS1 k + M1bd M0S2 TS2 k := by
    intro k
    have hnon : 0 ≤ M1bd M0S1 TS1 k + M1bd M0S2 TS2 k :=
      add_nonneg (modal_bound_fx_nonneg hν hc hA0 k (hM0S1n k) (norm_nonneg _))
        (modal_bound_fx_nonneg hν hc hA0 k (hM0S2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJs_bounds k).1 x.1 (show x.1 ∈ D.closed from x.2)
  have hnorm_fxxC : ∀ k,
      ‖closedMapClosed (Jc k).continuous_fxx‖ ≤ Cbd M0C1 TC1 k + Cbd M0C2 TC2 k := by
    intro k
    have hnon : 0 ≤ Cbd M0C1 TC1 k + Cbd M0C2 TC2 k :=
      add_nonneg (modal_bound_C_nonneg hν hc hA0 k (hM0C1n k) (norm_nonneg _))
        (modal_bound_C_nonneg hν hc hA0 k (hM0C2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJc_bounds k).2 x.1 (show x.1 ∈ D.closed from x.2)
  have hnorm_fxxS : ∀ k,
      ‖closedMapClosed (Js k).continuous_fxx‖ ≤ Cbd M0S1 TS1 k + Cbd M0S2 TS2 k := by
    intro k
    have hnon : 0 ≤ Cbd M0S1 TS1 k + Cbd M0S2 TS2 k :=
      add_nonneg (modal_bound_C_nonneg hν hc hA0 k (hM0S1n k) (norm_nonneg _))
        (modal_bound_C_nonneg hν hc hA0 k (hM0S2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJs_bounds k).2 x.1 (show x.1 ∈ D.closed from x.2)
  have hsum_fx : Summable fun k =>
      ‖closedMapClosed (Jc k).continuousOn_fx‖ + ‖closedMapClosed (Js k).continuousOn_fx‖ := by
    have hbd : Summable fun k =>
        (M1bd M0C1 TC1 k + M1bd M0C2 TC2 k) +
          (M1bd M0S1 TS1 k + M1bd M0S2 TS2 k) :=
      ((hM1C1.add hM1C2).add (hM1S1.add hM1S2)).congr fun k => by ring
    refine Summable.of_nonneg_of_le (fun k => add_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => ?_) hbd
    have h1 := hnorm_fxC k
    have h2 := hnorm_fxS k
    linarith
  have hsum_fxx : Summable fun k =>
      ‖closedMapClosed (Jc k).continuous_fxx‖ + ‖closedMapClosed (Js k).continuous_fxx‖ := by
    have hbd : Summable fun k =>
        (Cbd M0C1 TC1 k + Cbd M0C2 TC2 k) +
          (Cbd M0S1 TS1 k + Cbd M0S2 TS2 k) :=
      ((hCbC1s.add hCbC2s).add (hCbS1s.add hCbS2s)).congr fun k => by ring
    refine Summable.of_nonneg_of_le (fun k => add_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => ?_) hbd
    have h1 := hnorm_fxxC k
    have h2 := hnorm_fxxS k
    linarith
  have hrec := stripJet_of_modal_jets (D := D) (q := q) hq drift (u := uStar)
    (source := F - N uStar) B Jc Js hJc_left hJc_right hJs_left hJs_right hJc_eq hJs_eq hsum_fx hsum_fxx
  refine ⟨uStar, huStar_norm, by simpa only [uLin, Sop] using hfix', ?_, ?_⟩
  · intro v hv hvf
    exact huniq v hv hvf
  · obtain ⟨J, heval, hpde, hleft, hright⟩ := hrec
    refine ⟨J, heval, ?_, hleft, hright⟩
    intro x hx y
    have hp := hpde x hx y
    have hxI : x ∈ Set.Icc D.a D.b := Set.Ioo_subset_Icc_self hx
    have hsubE : eval (F - N uStar) x y =
        eval F x y - N_pt x y (modeFunction uStar x y) := by
      rw [eval_sub, hN_eval, eval_eq_modeFunction uStar hxI y]
    rw [hsubE] at hp
    linarith

/-- Pointwise polynomial reaction matching `polyReaction`. -/
noncomputable def polyReactionPt {q : ℕ} {D : Domain1D} (d : ℕ) (β : ℕ → Wq q D)
    (x y z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range d, eval (β m) x y * z ^ (m + 1)

/-- Polynomial-reaction specialization of `semilinear_strip_exists_unique` with
explicit uniform bounds and contraction constants. -/
theorem semilinear_strip_exists_unique_poly {D : Domain1D} {q : ℕ} (hq : 2 ≤ q)
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (drift : ℝ → ℝ) (hdrift : ContDiffOn ℝ 1 drift (Set.Icc D.a D.b))
    (F : Wq q D) (B : BoundaryModes q D) (d : ℕ) (β : ℕ → Wq q D)
    {R : ℝ} (hR : 0 ≤ R)
    (hRmap : ‖linSolution hν hc drift hdrift F B‖ +
      (1 / c) * (∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1)) ≤ R)
    (hLc : (∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m)) / c < 1) :
    let S := stripOfDomain D
    ∃ uStar : Wq q D, ‖uStar‖ ≤ R ∧
      uStar = linSolution hν hc drift hdrift F B -
        linInvZero hν hc drift hdrift (polyReaction d β uStar) ∧
      (∀ v : Wq q D, ‖v‖ ≤ R →
        v = linSolution hν hc drift hdrift F B -
          linInvZero hν hc drift hdrift (polyReaction d β v) → v = uStar) ∧
      ∃ J : StripEllipticJet2D S (modeFunction uStar),
        (∀ x ∈ D.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
        (∀ x ∈ D.interior, ∀ y,
          -ν * J.uxx x y - ν * J.uyy x y + drift x * J.ux x y +
            c * modeFunction uStar x y +
              polyReactionPt d β x y (modeFunction uStar x y) = eval F x y) ∧
        (∀ y, modeFunction uStar D.a y = bdyLeftFun B y) ∧
        (∀ y, modeFunction uStar D.b y = bdyRightFun B y) := by
  have hM : 0 ≤ ∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1) :=
    polyReaction_norm_bound_const_nonneg d β hR
  have hL : 0 ≤ ∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m) :=
    polyReaction_lipschitz_const_nonneg d β hR
  have hb : ∀ u : Wq q D, ‖u‖ ≤ R → ‖polyReaction d β u‖ ≤
      ∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1) :=
    fun u hu => polyReaction_norm_le d β u hu hR
  have hl : ∀ u v : Wq q D, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖polyReaction d β u - polyReaction d β v‖ ≤
        (∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m)) * ‖u - v‖ :=
    fun u v hu hv => polyReaction_lipschitz d β u v hu hv hR
  have hev : ∀ (u : Wq q D) (x y : ℝ),
      eval (polyReaction d β u) x y = polyReactionPt d β x y (eval u x y) := by
    intro u x y
    simpa only [polyReactionPt] using eval_polyReaction d β u x y
  exact semilinear_strip_exists_unique hq hν hc drift hdrift F B
    (polyReaction d β) (polyReactionPt d β) hev hR hM hL hb hl hRmap hLc

/-- Global uniqueness among all classical solutions once the total reaction
`z ↦ c z + N_pt(x,y,z)` is strictly increasing. -/
theorem semilinear_strip_classical_uniqueness {D : Domain1D} {q : ℕ}
    {ν c : ℝ} (hν : 0 < ν)
    (drift : ℝ → ℝ) (F : Wq q D) (B : BoundaryModes q D) (N_pt : ℝ → ℝ → ℝ → ℝ)
    {uStar : Wq q D}
    {J : StripEllipticJet2D (stripOfDomain D) (modeFunction uStar)}
    (huPDE : ∀ x ∈ D.interior, ∀ y,
      -ν * J.uxx x y - ν * J.uyy x y + drift x * J.ux x y +
        c * modeFunction uStar x y + N_pt x y (modeFunction uStar x y) = eval F x y)
    (huleft : ∀ y, modeFunction uStar D.a y = bdyLeftFun B y)
    (huright : ∀ y, modeFunction uStar D.b y = bdyRightFun B y)
    {v : ℝ → ℝ → ℝ}
    {Jv : StripEllipticJet2D (stripOfDomain D) v}
    (hvPDE : ∀ x ∈ D.interior, ∀ y,
      -ν * Jv.uxx x y - ν * Jv.uyy x y + drift x * Jv.ux x y +
        c * v x y + N_pt x y (v x y) = eval F x y)
    (hvleft : ∀ y, v D.a y = bdyLeftFun B y)
    (hvright : ∀ y, v D.b y = bdyRightFun B y)
    (hmono : ∀ x ∈ D.interior, ∀ y, ∀ z w : ℝ, z < w →
      c * z + N_pt x y z < c * w + N_pt x y w) :
    ∀ x ∈ D.closed, ∀ y, modeFunction uStar x y = v x y := by
  let Bpt : ℝ → ℝ → ℝ → ℝ := fun x y z => c * z + N_pt x y z
  let Fpt : ℝ → ℝ → ℝ := fun x y => eval F x y
  have hu : NonlinearStripSolution (stripOfDomain D) ν ν
      (fun x y _ => drift x) (fun x y _ => 0) Bpt Fpt
      (bdyLeftFun B) (bdyRightFun B) (modeFunction uStar) :=
    { jet := J
      residual := by
        intro x hx y
        have h := huPDE x hx y
        dsimp only [Bpt, Fpt]
        linarith
      left := huleft
      right := huright }
  have hv : NonlinearStripSolution (stripOfDomain D) ν ν
      (fun x y _ => drift x) (fun x y _ => 0) Bpt Fpt
      (bdyLeftFun B) (bdyRightFun B) v :=
    { jet := Jv
      residual := by
        intro x hx y
        have h := hvPDE x hx y
        dsimp only [Bpt, Fpt]
        linarith
      left := hvleft
      right := hvright }
  exact semilinear_strip_uniqueness hν hν hu hv hmono

/-- Record the public advective strip problem used as the reference interface. -/
theorem advective_strip_reference :
    (M6a2D.AdvectiveStrip.advectiveProblem M6a2D.StripSeries.unitStrip
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)).b1 0 0 = 0 := rfl
end

end M6a2D.Nonlinear2D
