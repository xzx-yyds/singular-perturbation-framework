/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework

/-! # Concrete annulus examples and rejection tests -/

set_option autoImplicit false

namespace AnnulusAsymptoticsExample

open M6a2D M6a2D.StripSeries M6a2D.AdvectiveAnnulus M7a1D Set Function Real Filter MeasureTheory
open scoped Topology ContDiff Interval NNReal

noncomputable section

/-- The concrete unit-thickness annulus. -/
def exampleAnnulus : Annulus2D := ⟨1, 2, by norm_num, by norm_num⟩

/-- Non-geometric `p=4` boundary coefficients. -/
def polyCoeff (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ (4 : ℝ)
def polyCos (θ : ℝ) : ℝ := ∑' k : ℕ, polyCoeff k * Real.cos (k * θ)
def polyCosY (θ : ℝ) : ℝ := ∑' k : ℕ, polyCoeff k * (-Real.sin (k * θ) * k)
def polyCosYY (θ : ℝ) : ℝ := ∑' k : ℕ, -(k : ℝ) ^ 2 * polyCoeff k * Real.cos (k * θ)

theorem summable_poly0 : Summable polyCoeff := summable_shifted_rpow (by norm_num)

theorem summable_poly1 : Summable (fun k : ℕ => |polyCoeff k * k|) := by
  have H := summable_shifted_rpow (p := (3 : ℝ)) (by norm_num)
  refine Summable.of_norm_bounded H fun k => ?_
  have hc : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (Nat.cast_nonneg k))]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  unfold polyCoeff
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))]
  simp only [div_mul_eq_mul_div, one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    (k : ℝ) * ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hk.le 3)
    _ = 1 * ((k : ℝ) + 1) ^ 4 := by ring

theorem summable_poly2 : Summable (fun k : ℕ => |polyCoeff k * k * k|) := by
  have H := summable_shifted_rpow (p := (2 : ℝ)) (by norm_num)
  refine Summable.of_norm_bounded H fun k => ?_
  have hc : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg k))
    (Nat.cast_nonneg k))]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  unfold polyCoeff
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k)) (Nat.cast_nonneg k))]
  simp only [div_mul_eq_mul_div, one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    (k : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ^ 2 ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]) (pow_nonneg hk.le 2)
    _ = 1 * ((k : ℝ) + 1) ^ 4 := by ring

theorem polyCos_normal (θ : ℝ) : HasDerivAt polyCos (polyCosY θ) θ :=
  StripSeries.dyCos polyCoeff summable_poly0 summable_poly1 θ

theorem polyCos_second (θ : ℝ) : HasDerivAt polyCosY (polyCosYY θ) θ := by
  have H := StripSeries.dyy polyCoeff summable_poly2 θ
  exact H

theorem tsum_abs_le_of_bounded {z w : ℕ → ℝ} (hw : Summable w)
    (hz : ∀ k, |z k| ≤ w k) : |∑' k : ℕ, z k| ≤ ∑' k : ℕ, w k := by
  have hnorm : Summable (fun k : ℕ => ‖z k‖) :=
    Summable.of_norm_bounded hw fun k => by simpa only [Real.norm_eq_abs, abs_abs] using hz k
  have H := norm_tsum_le_tsum_norm hnorm
  rw [Real.norm_eq_abs] at H
  exact H.trans (Summable.tsum_le_tsum hz hnorm hw)

theorem polyCos_bound (θ : ℝ) : |polyCos θ| ≤ ∑' k : ℕ, polyCoeff k := by
  apply tsum_abs_le_of_bounded summable_poly0
  intro k
  have hpos : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  have hc : 0 < polyCoeff k := by unfold polyCoeff; positivity
  rw [abs_mul, abs_of_pos hc]
  exact mul_le_of_le_one_right hpos (abs_cos_le_one (k * θ))

theorem polyCosYY_bound (θ : ℝ) :
    |polyCosYY θ| ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k := by
  let w := fun k : ℕ => (k : ℝ) ^ 2 * polyCoeff k
  have hw : Summable w := by
    have H := summable_poly2
    refine H.congr fun k => ?_
    have hc : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
    dsimp [w]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg k)) (Nat.cast_nonneg k))]
    ring
  apply tsum_abs_le_of_bounded hw
  intro k
  have hpos : 0 ≤ w k := by
    dsimp [w]
    exact mul_nonneg (sq_nonneg _) (by unfold polyCoeff; positivity)
  have hc : 0 < polyCoeff k := by unfold polyCoeff; positivity
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos hc]
  exact mul_le_of_le_one_right hpos (abs_cos_le_one (k * θ))

theorem hasSum_single_cos (n : ℕ) (θ : ℝ) :
    HasSum (fun k : ℕ => if k = n then (1 : ℝ) * Real.cos (k * θ) else 0) (Real.cos (n * θ)) := by
  convert hasSum_ite_eq n (Real.cos (n * θ)) using 1
  funext k
  by_cases hk : k = n
  · subst k
    simp
  · simp [hk]

theorem hasSum_single_sin (n : ℕ) (θ : ℝ) :
    HasSum (fun k : ℕ => if k = n then (1 : ℝ) * Real.sin (k * θ) else 0) (Real.sin (n * θ)) := by
  convert hasSum_ite_eq n (Real.sin (n * θ)) using 1
  funext k
  by_cases hk : k = n
  · subst k
    simp
  · simp [hk]

theorem summable_polyCos (θ : ℝ) : Summable (fun k : ℕ => polyCoeff k * Real.cos (k * θ)) := by
  apply Summable.of_norm_bounded summable_poly0
  intro k
  have hpos : 0 ≤ polyCoeff k := by unfold polyCoeff; positivity
  have hc : 0 < polyCoeff k := by unfold polyCoeff; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  exact mul_le_of_le_one_right hpos (abs_cos_le_one (k * θ))

/-- Cosine channel for the balanced annulus example. -/
def balancedC : PolyDecay exampleAnnulus where
  src k := if k = 1 then (fun _ => (1 : ℝ)) else (fun _ => 0)
  l := polyCoeff
  r := fun _ => 0
  p := 4
  M := 16
  hp := by norm_num
  hM := by norm_num
  cont k := by split <;> fun_prop
  srcB k x hx := by
    by_cases hk : k = 1
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity
  leftB k := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [polyCoeff, abs_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1) ^ (4 : ℝ))]
    exact div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hk.le _)
  rightB k := by simp; positivity

/-- Sine channel for the balanced annulus example. -/
def balancedN : PolyDecay exampleAnnulus where
  src := fun _ _ => 0
  l := fun _ => 0
  r k := if k = 1 then (1 : ℝ) else 0
  p := 4
  M := 16
  hp := by norm_num
  hM := by norm_num
  cont k := continuousOn_const
  srcB k x hx := by simp; positivity
  leftB k := by simp; positivity
  rightB k := by
    by_cases hk : k = 1
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity

theorem balancedRecovers : Recovers balancedC.raw balancedN.raw
    (fun _ θ => Real.cos θ) polyCos Real.sin := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx θ
    convert hasSum_single_cos 1 θ using 1
    funext k
    by_cases hk : k = 1
    · subst k
      simp [balancedC, balancedN, PolyDecay.raw]
    · simp [balancedC, balancedN, PolyDecay.raw, hk]
    norm_num
  · intro θ
    simpa [balancedC, balancedN, PolyDecay.raw, polyCos] using (summable_polyCos θ).hasSum
  · intro θ
    simpa [balancedC, balancedN, PolyDecay.raw] using hasSum_single_sin 1 θ

theorem polySum0_nonneg : 0 ≤ ∑' k : ℕ, polyCoeff k :=
  tsum_nonneg fun k => by unfold polyCoeff; positivity

theorem polySum2_nonneg : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k :=
  tsum_nonneg fun k => by unfold polyCoeff; positivity

/-- Balanced data with genuinely radius-dependent drift `a_r(r)=1+r`. -/
def balancedData : AnnulusBalancedData exampleAnnulus where
  ar := fun r => 1 + r
  har := by fun_prop
  c := 1
  hc := zero_lt_one
  f := fun _ θ => Real.cos θ
  fr := fun _ _ => 0
  frr := fun _ _ => 0
  fθ := fun _ θ => -Real.sin θ
  fθθ := fun _ θ => -Real.cos θ
  gIn := polyCos
  gInθ := polyCosY
  gInθθ := polyCosYY
  gOut := Real.sin
  gOutθ := Real.cos
  gOutθθ := fun θ => -Real.sin θ
  normal r hr θ := by
    constructor
    · exact hasDerivAt_const r (Real.cos θ)
    · exact hasDerivAt_const r 0
  tangent r hr θ := by
    constructor
    · exact Real.hasDerivAt_cos θ
    · exact (Real.hasDerivAt_sin θ).neg
  left θ := ⟨polyCos_normal θ, polyCos_second θ⟩
  right θ := ⟨Real.hasDerivAt_sin θ, Real.hasDerivAt_cos θ⟩
  continuous := by fun_prop
  periodicF r := Real.cos_periodic
  periodicIn θ := by
    simp only [polyCos]
    apply tsum_congr
    intro k
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  periodicOut := Real.sin_periodic
  M := 1 + (∑' k : ℕ, polyCoeff k) + ∑' k : ℕ, (k : ℝ) ^ 2 * polyCoeff k
  hM := add_nonneg (add_nonneg zero_le_one polySum0_nonneg) polySum2_nonneg
  fB r hr θ := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    nlinarith [abs_cos_le_one θ]
  frB r hr θ := by
    simp only [abs_zero]
    exact add_nonneg (add_nonneg zero_le_one polySum0_nonneg) polySum2_nonneg
  frrB r hr θ := by
    simp only [abs_zero]
    exact add_nonneg (add_nonneg zero_le_one polySum0_nonneg) polySum2_nonneg
  fθθB r hr θ := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    simp only [abs_neg]
    nlinarith [abs_cos_le_one θ]
  gInB θ := by
    have H := polyCos_bound θ
    have h2 := polySum2_nonneg
    linarith
  gOutB θ := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    nlinarith [abs_sin_le_one θ]
  gInθθB θ := by
    have H := polyCosYY_bound θ
    have h0 := polySum0_nonneg
    linarith
  gOutθθB θ := by
    have h0 := polySum0_nonneg
    have h2 := polySum2_nonneg
    simp only [abs_neg]
    nlinarith [abs_sin_le_one θ]

/-- The two endpoint rates are explicitly asymmetric. -/
theorem balanced_example_rates :
    lambdaIn (balancedData.ar exampleAnnulus.r1) balancedData.c = Real.sqrt 2 - 1 ∧
      lambdaOut (balancedData.ar exampleAnnulus.r2) balancedData.c = (3 + Real.sqrt 13) / 2 ∧
      lambdaIn (balancedData.ar exampleAnnulus.r1) balancedData.c <
        lambdaOut (balancedData.ar exampleAnnulus.r2) balancedData.c := by
  have h1 : lambdaIn (balancedData.ar exampleAnnulus.r1) balancedData.c = Real.sqrt 2 - 1 := by
    unfold lambdaIn balancedData exampleAnnulus
    rw [show (1 + (1 : ℝ)) ^ 2 + 4 * 1 = 2 ^ 2 * 2 by norm_num]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h2 : lambdaOut (balancedData.ar exampleAnnulus.r2) balancedData.c = (3 + Real.sqrt 13) / 2 := by
    unfold lambdaOut balancedData exampleAnnulus
    norm_num
  have h3 : lambdaIn (balancedData.ar exampleAnnulus.r1) balancedData.c <
      lambdaOut (balancedData.ar exampleAnnulus.r2) balancedData.c := by
    rw [h1, h2]
    have hs : Real.sqrt 2 ≤ Real.sqrt 13 := Real.sqrt_le_sqrt (by norm_num)
    have hup : Real.sqrt 2 < 2 := by
      have H := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 4)
      convert H using 1
      norm_num
    have hpos := Real.sqrt_nonneg 13
    nlinarith
  exact ⟨h1, h2, h3⟩

/-- Unconditional balanced annulus existence, uniqueness, and exact hybrid error. -/
theorem balanced_positive_example :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 < K₂ ∧ ∀ ε : ℝ, ∀ he : 0 < ε,
      StripEllipticSolution (balancedProblem balancedData he) (annulusEdge exampleAnnulus polyCos)
        (annulusEdge exampleAnnulus Real.sin)
        (pairJet balancedC.raw balancedN.raw (pow_pos he 2) balancedData.hc
          (scaledDrift_contDiffOn balancedData ε)) ∧
      (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D exampleAnnulus.toStrip v),
        StripEllipticSolution (balancedProblem balancedData he) (annulusEdge exampleAnnulus polyCos)
          (annulusEdge exampleAnnulus Real.sin) J →
          ∀ r ∈ exampleAnnulus.domR.closed, ∀ θ,
            combine balancedC.raw balancedN.raw (pow_pos he 2) balancedData.hc
              (scaledDrift_contDiffOn balancedData ε) r θ = v r θ) ∧
      (∀ r ∈ exampleAnnulus.domR.closed, ∀ θ,
        |combine balancedC.raw balancedN.raw (pow_pos he 2) balancedData.hc
            (scaledDrift_contDiffOn balancedData ε) r θ - balancedComposite balancedData ε r θ| ≤
          K₁ * ε + K₂ * ε ^ 2) := by
  obtain ⟨K₁, K₂, h1, h2, h10, h20, H⟩ := annulus_balanced_allPositive balancedData balancedC balancedN
    balancedRecovers
  exact ⟨K₁, K₂, h10, h20, H⟩

/-- Small-`ε` uniform `O(ε)` corollary for the same true solution. -/
theorem balanced_positive_example_smallEpsilon :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
      ∀ r ∈ exampleAnnulus.domR.closed, ∀ θ,
        |combine balancedC.raw balancedN.raw (pow_pos he 2) balancedData.hc
            (scaledDrift_contDiffOn balancedData ε) r θ - balancedComposite balancedData ε r θ| ≤ K * ε := by
  obtain ⟨K, hK, hK0, H⟩ := annulus_balanced_smallEpsilon balancedData balancedC balancedN balancedRecovers
  exact ⟨K, hK0, fun ε he hε r hr θ => (H ε he hε).2.2 r hr θ⟩

/-- A zero classical polar jet used for the Cartesian semantic smoke test. -/
def zeroAnnulusJet (A : Annulus2D) : StripEllipticJet2D A.toStrip (fun _ _ => 0) where
  ux := fun _ _ => 0
  uxx := fun _ _ => 0
  uy := fun _ _ => 0
  uyy := fun _ _ => 0
  dx x _y _h := hasDerivAt_const x (0 : ℝ)
  dxx x _y _h := hasDerivAt_const x (0 : ℝ)
  dy _x y _h := hasDerivAt_const y (0 : ℝ)
  dyy _x y _h := hasDerivAt_const y (0 : ℝ)
  left _y := (hasDerivAt_const A.r1 (0 : ℝ)).hasDerivWithinAt
  right _y := (hasDerivAt_const A.r2 (0 : ℝ)).hasDerivWithinAt
  continuousOn := continuousOn_const
  periodicY _x _hx _y := rfl

/-- The actual public Cartesian bridge evaluates correctly on the concrete annulus. -/
theorem balanced_cartesian_bridge_example {ε : ℝ} (he : 0 < ε) :
    (annulusProblem exampleAnnulus (pow_pos he 2) (fun r _ => ε * balancedData.ar r)
        (fun _ _ => 0) (fun _ _ => balancedData.c) (fun _ _ => 0)).residualOn
        (zeroAnnulusJet exampleAnnulus).toInteriorJet2D (3 / 2) 0 = 0 := by
  have H := annulus_polar_cartesian_bridge exampleAnnulus (pow_pos he 2)
    (fun r => ε * balancedData.ar r) balancedData.c (fun _ => 0)
    (u := fun _ => 0) (zeroAnnulusJet exampleAnnulus)
    (r := 3 / 2) (θ := 0) (by
      refine ⟨?_, mem_univ 0⟩
      change (3 / 2 : ℝ) ∈ Ioo 1 2
      norm_num) (contDiffAt_const)
  exact H.trans (by
    simp [radialCartesianData, CartesianEllipticData2D.residual, planeLaplacian, planeHessian,
      planeGrad, planeDot])

/-- Nonzero quadratic Cartesian test function `x²+y²`. -/
def quadraticU (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

theorem quadraticPullback_eq (r θ : ℝ) :
    polarPullback quadraticU r θ = r ^ 2 := by
  unfold polarPullback polarMap quadraticU
  calc
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
        r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Exact classical jet of `polarPullback (x²+y²) = r²` on the annulus. -/
def quadraticAnnulusJet :
    StripEllipticJet2D exampleAnnulus.toStrip (polarPullback quadraticU) where
  ux := fun r _ => 2 * r
  uxx := fun _ _ => 2
  uy := fun _ _ => 0
  uyy := fun _ _ => 0
  dx r θ h := by
    have hfun : (fun z => polarPullback quadraticU z θ) = (fun z : ℝ => z ^ 2) := by
      funext z
      exact quadraticPullback_eq z θ
    rw [hfun]
    simpa using hasDerivAt_pow 2 r
  dxx r θ h := by
    have h := (hasDerivAt_id r).const_mul 2
    convert h using 1
    · ext z
      simp
    · norm_num
  dy r θ h := by
    have hfun : polarPullback quadraticU r = (fun _ : ℝ => r ^ 2) := by
      funext z
      exact quadraticPullback_eq r z
    rw [hfun]
    exact hasDerivAt_const θ (r ^ 2)
  dyy r θ h := hasDerivAt_const θ (0 : ℝ)
  left θ := by
    have hfun : (fun z => polarPullback quadraticU z θ) = (fun z : ℝ => z ^ 2) := by
      funext z
      exact quadraticPullback_eq z θ
    rw [hfun]
    have hd : HasDerivAt (fun z : ℝ => z ^ 2)
        (2 * exampleAnnulus.toStrip.domX.a) exampleAnnulus.toStrip.domX.a := by
      have h0 : HasDerivAt (fun z : ℝ => z ^ 2)
          (((2 : ℕ) : ℝ) * exampleAnnulus.toStrip.domX.a ^ (2 - 1))
          exampleAnnulus.toStrip.domX.a := hasDerivAt_pow 2 exampleAnnulus.toStrip.domX.a
      convert h0 using 1
      have hpow : exampleAnnulus.toStrip.domX.a ^ (2 - 1) =
          exampleAnnulus.toStrip.domX.a := by norm_num
      rw [hpow]
      norm_num
    exact hd.hasDerivWithinAt
  right θ := by
    have hfun : (fun z => polarPullback quadraticU z θ) = (fun z : ℝ => z ^ 2) := by
      funext z
      exact quadraticPullback_eq z θ
    rw [hfun]
    have hd : HasDerivAt (fun z : ℝ => z ^ 2)
        (2 * exampleAnnulus.toStrip.domX.b) exampleAnnulus.toStrip.domX.b := by
      have h0 : HasDerivAt (fun z : ℝ => z ^ 2)
          (((2 : ℕ) : ℝ) * exampleAnnulus.toStrip.domX.b ^ (2 - 1))
          exampleAnnulus.toStrip.domX.b := hasDerivAt_pow 2 exampleAnnulus.toStrip.domX.b
      convert h0 using 1
      have hpow : exampleAnnulus.toStrip.domX.b ^ (2 - 1) =
          exampleAnnulus.toStrip.domX.b := by norm_num
      rw [hpow]
      norm_num
    exact hd.hasDerivWithinAt
  continuousOn := by
    have hfun : (fun p : ℝ × ℝ => polarPullback quadraticU p.1 p.2) =
        (fun p : ℝ × ℝ => p.1 ^ 2) := by
      funext p
      exact quadraticPullback_eq p.1 p.2
    rw [hfun]
    exact (continuous_fst.pow 2).continuousOn
  periodicY r hx θ := by
    rw [quadraticPullback_eq, quadraticPullback_eq]

/-- Nonzero Cartesian bridge check: for `u(x,y)=x²+y²`, the concrete polar
residual on `[1,2]` at `(3/2,0)` and the Cartesian residual both equal `23/4`. -/
theorem quadratic_cartesian_bridge_example :
    (annulusProblem exampleAnnulus (by norm_num : (0 : ℝ) < 1) (fun r _ => 1 + r)
        0 1 (fun _ _ => 0)).residualOn
        (quadraticAnnulusJet).toInteriorJet2D (3 / 2) 0 = 23 / 4 ∧
      (radialCartesianData (by norm_num : (0 : ℝ) < 1) (fun r => 1 + r) 1
        (fun _ : Plane => 0)).residual quadraticU (polarMap (3 / 2) 0) = 23 / 4 := by
  have hleft :
      (annulusProblem exampleAnnulus (by norm_num : (0 : ℝ) < 1) (fun r _ => 1 + r)
        0 1 (fun _ _ => 0)).residualOn
        (quadraticAnnulusJet).toInteriorJet2D (3 / 2) 0 = 23 / 4 := by
    unfold Elliptic2DProblem.residualOn Elliptic2DProblem.ellipticResidual
      annulusProblem quadraticAnnulusJet exampleAnnulus
    rw [quadraticPullback_eq]
    norm_num
  have hbridge := annulus_polar_cartesian_bridge exampleAnnulus (by norm_num : (0 : ℝ) < 1)
    (fun r => 1 + r) 1 (fun _ : Plane => 0) (u := quadraticU)
    (quadraticAnnulusJet) (r := 3 / 2) (θ := 0) (by
      refine ⟨?_, mem_univ 0⟩
      change (3 / 2 : ℝ) ∈ Ioo 1 2
      norm_num) (by
        unfold quadraticU
        fun_prop)
  exact ⟨hleft, hbridge.symm.trans hleft⟩

/-- Cosine channel for the strong annulus example `f(r,θ)=r-1`. -/
def strongC : PolyDecay exampleAnnulus where
  src k := if k = 0 then (fun r => r - 1) else (fun _ => 0)
  l := fun _ => 0
  r k := if k = 0 then (1 : ℝ) else 0
  p := 4
  M := 1
  hp := by norm_num
  hM := zero_le_one
  cont k := by split <;> fun_prop
  srcB k x hx := by
    by_cases hk : k = 0
    · subst k
      simp only [ite_true]
      norm_num [Real.rpow_natCast]
      change |x - 1| ≤ 1
      change 1 ≤ x ∧ x ≤ 2 at hx
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp [hk]
      positivity
  leftB k := by simp; positivity
  rightB k := by
    by_cases hk : k = 0
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity

/-- Sine channel for the strong annulus example. -/
def strongN : PolyDecay exampleAnnulus where
  src := fun _ _ => 0
  l := fun _ => 0
  r k := if k = 1 then (1 : ℝ) else 0
  p := 4
  M := 16
  hp := by norm_num
  hM := by norm_num
  cont k := continuousOn_const
  srcB k x hx := by simp; positivity
  leftB k := by simp; positivity
  rightB k := by
    by_cases hk : k = 1
    · subst k
      norm_num [polyCoeff, Real.rpow_natCast]
    · simp [hk]
      positivity

theorem strongRecovers : Recovers strongC.raw strongN.raw
    (fun r _ => r - 1) (fun _ => 0) (fun θ => 1 + Real.sin θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx θ
    convert hasSum_ite_eq (0 : ℕ) (x - 1) using 1
    funext k
    by_cases hk : k = 0
    · subst k
      simp [strongC, strongN, PolyDecay.raw]
    · simp [strongC, strongN, PolyDecay.raw, hk]
  · intro θ
    simp [strongC, strongN, PolyDecay.raw]
  · intro θ
    have hc : HasSum (fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) * Real.cos (k * θ)) 1 := by
      simpa using hasSum_single_cos 0 θ
    have hs : HasSum (fun k : ℕ => (if k = 1 then (1 : ℝ) else 0) * Real.sin (k * θ)) (Real.sin θ) := by
      simpa using hasSum_single_sin 1 θ
    exact hc.add hs

/-- Explicit shifted transport outer solution `s-2+2*exp(-s/2)`, `s=r-1`. -/
def strongOuter (s : ℝ) : ℝ := s - 2 + 2 * Real.exp (-s / 2)
def strongOuterX (s : ℝ) : ℝ := 1 - Real.exp (-s / 2)
def strongOuterXX (s : ℝ) : ℝ := (1 / 2) * Real.exp (-s / 2)

theorem strongOuter_normal (s : ℝ) :
    HasDerivAt strongOuter (strongOuterX s) s ∧ HasDerivAt strongOuterX (strongOuterXX s) s := by
  have he : HasDerivAt (fun z : ℝ => Real.exp (-z / 2)) (-(1 / 2) * Real.exp (-s / 2)) s := by
    exact (((hasDerivAt_id s).neg.div_const 2).exp).congr_deriv (by
      simp only [Pi.neg_apply, id_eq, neg_div]
      ring)
  have h1 : HasDerivAt strongOuter (strongOuterX s) s := by
    exact (((hasDerivAt_id' s).sub_const 2).add (he.const_mul 2)).congr_deriv (by
      unfold strongOuterX
      ring)
  have h2 : HasDerivAt strongOuterX (strongOuterXX s) s := by
    exact ((hasDerivAt_const s 1).sub he).congr_deriv (by unfold strongOuterXX; ring)
  exact ⟨h1, h2⟩

/-- Strong data with nonzero outer transport solution and independent outer-circle data. -/
def strongData : AnnulusStrongData exampleAnnulus where
  ar := fun _ => 2
  har := contDiffOn_const
  a0 := 2
  ha0 := by norm_num
  lower r hr := by norm_num
  c := 1
  hc := zero_lt_one
  f := fun r _ => r - 1
  u0 := fun r _ => strongOuter (r - 1)
  u0r := fun r _ => strongOuterX (r - 1)
  u0rr := fun r _ => strongOuterXX (r - 1)
  u0θ := fun _ _ => 0
  u0θθ := fun _ _ => 0
  gIn := fun _ => 0
  gOut := fun θ => 1 + Real.sin θ
  gOutθ := Real.cos
  gOutθθ := fun θ => -Real.sin θ
  normal r hr θ := by
    have h := strongOuter_normal (r - 1)
    exact ⟨by simpa only [Function.comp_def, id_eq, mul_one] using
        h.1.comp r ((hasDerivAt_id r).sub_const 1),
      by simpa only [Function.comp_def, id_eq, mul_one] using
        h.2.comp r ((hasDerivAt_id r).sub_const 1)⟩
  tangent r hr θ := ⟨hasDerivAt_const θ (strongOuter (r - 1)), hasDerivAt_const θ 0⟩
  right θ := ⟨(Real.hasDerivAt_sin θ).const_add 1, Real.hasDerivAt_cos θ⟩
  transport r hr θ := by
    unfold strongOuter strongOuterX
    ring
  left θ := by norm_num [strongOuter, exampleAnnulus]
  continuous := by
    have hc : Continuous strongOuter := by unfold strongOuter; fun_prop
    exact (hc.comp (continuous_fst.sub continuous_const)).continuousOn
  periodicU r θ := rfl
  periodicOut θ := by
    change 1 + Real.sin (θ + 2 * π) = 1 + Real.sin θ
    rw [Real.sin_periodic θ]
  M := 5
  hM := by norm_num
  u0rB r hr θ := by
    have he : 0 < Real.exp (-(r - 1) / 2) := Real.exp_pos _
    have hr1 : (1 : ℝ) ≤ r := hr.1
    have he1 : Real.exp (-(r - 1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr1])
    rw [strongOuterX, abs_of_nonneg (by linarith)]
    linarith [he.le]
  u0rrB r hr θ := by
    have he : 0 < Real.exp (-(r - 1) / 2) := Real.exp_pos _
    have hr1 : (1 : ℝ) ≤ r := hr.1
    have he1 : Real.exp (-(r - 1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr1])
    rw [strongOuterXX, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos he]
    nlinarith
  u0θθB r hr θ := by simp
  mismatchB θ := by
    have he : 0 < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _
    have he1 : Real.exp (-(1 : ℝ) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hs := abs_sin_le_one θ
    have hdecomp : 1 + Real.sin θ - strongOuter (2 - 1) =
        (2 + Real.sin θ) - 2 * Real.exp (-(1 : ℝ) / 2) := by
      unfold strongOuter
      ring_nf
    change |1 + Real.sin θ - strongOuter (2 - 1)| ≤ 5
    rw [hdecomp]
    calc
      |(2 + Real.sin θ) - 2 * Real.exp (-(1 : ℝ) / 2)| ≤
          |2 + Real.sin θ| + |2 * Real.exp (-(1 : ℝ) / 2)| := abs_sub _ _
      _ ≤ (2 + |Real.sin θ|) + 2 := by
        apply add_le_add
        · exact (abs_add_le _ _).trans (by norm_num)
        · rw [abs_of_pos (mul_pos (by norm_num) he)]
          nlinarith
      _ ≤ 5 := by nlinarith
  mismatch2B θ := by
    simpa using (abs_sin_le_one θ).trans (by norm_num : (1 : ℝ) ≤ 5)

/-- Unconditional strong annulus existence, uniqueness, and uniform `O(ε)` error. -/
theorem strong_positive_example :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, ∀ he : 0 < ε,
      StripEllipticSolution (strongProblem strongData he) (annulusEdge exampleAnnulus (fun _ => 0))
        (annulusEdge exampleAnnulus (fun θ => 1 + Real.sin θ))
        (pairJet strongC.raw strongN.raw he strongData.hc strongData.har) ∧
      (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D exampleAnnulus.toStrip v),
        StripEllipticSolution (strongProblem strongData he) (annulusEdge exampleAnnulus (fun _ => 0))
          (annulusEdge exampleAnnulus (fun θ => 1 + Real.sin θ)) J →
          ∀ r ∈ exampleAnnulus.domR.closed, ∀ θ,
            combine strongC.raw strongN.raw he strongData.hc strongData.har r θ = v r θ) ∧
      (∀ r ∈ exampleAnnulus.domR.closed, ∀ θ,
        |combine strongC.raw strongN.raw he strongData.hc strongData.har r θ -
          strongComposite strongData ε r θ| ≤ K * ε) := by
  obtain ⟨K, hKeq, hKpos, H⟩ := annulus_strong_outflow_uniform_error strongData strongC strongN strongRecovers
  exact ⟨K, hKpos, H⟩



/-! ## Geometric envelope obstruction -/

theorem summable_one_div_shifted_not :
    ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
  intro hs
  have hs' : Summable (fun k : ℕ => 1 / |(k : ℝ) + 1| ^ (1 : ℝ)) := by
    convert hs using 1
    ext k
    rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
    norm_num
  have H := (Real.summable_one_div_nat_add_rpow 1 (1 : ℝ)).1 hs'
  norm_num at H

/-- The infinite `p=4` circular-boundary channel admits no geometric upper
envelope: no `M>0, 0≤r<1` can dominate all coefficients. -/
theorem polyCoeff_not_geometric (M r : ℝ) (_hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ¬ (∀ k : ℕ, |polyCoeff k| ≤ M * r ^ k) := by
  intro H
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h0 := summable_geometric_of_lt_one hr0 hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hr
  have h3 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 hr
  have hsum : Summable (fun k : ℕ => M * (((k : ℝ) + 1) ^ 3 * r ^ k)) := by
    have Hsum := (h3.add ((h2.mul_left 3).add ((h1.mul_left 3).add h0))).mul_left M
    refine Hsum.congr fun k => ?_
    ring
  have hid (k : ℕ) : ((k : ℝ) + 1) ^ 3 * |polyCoeff k| = 1 / ((k : ℝ) + 1) := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [abs_of_pos (by unfold polyCoeff; positivity)]
    unfold polyCoeff
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
    rw [← hid k]
    have hk := mul_le_mul_of_nonneg_left (H k) (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 3)
    convert hk using 1
    ring
  exact summable_one_div_shifted_not hs

/-! ## Explicit radial exponential layers for curvature and rate tests -/

/-- Radial exponential profile `exp((r-1)*(-rate)/ε)` on the concrete annulus. -/
def radExp (rate ε r : ℝ) : ℝ := Real.exp ((r - 1) * (-rate) / ε)

def radExpX (rate ε r : ℝ) : ℝ := radExp rate ε r * ((-rate) / ε)

def radExpXX (rate ε r : ℝ) : ℝ := radExp rate ε r * ((-rate) / ε) ^ 2

theorem radExp_hasDerivAt (rate ε r : ℝ) :
    HasDerivAt (fun z => radExp rate ε z) (radExpX rate ε r) r := by
  have hlin : HasDerivAt (fun z : ℝ => (z - 1) * (-rate) / ε) ((-rate) / ε) r := by
    have h1 : HasDerivAt (fun z : ℝ => z - 1) 1 r := (hasDerivAt_id r).sub_const 1
    have h2 : HasDerivAt (fun z : ℝ => (z - 1) * (-rate)) (1 * (-rate)) r :=
      h1.mul_const (-rate)
    have h3 := h2.div_const ε
    convert h3 using 1
    ring
  have hexp := hlin.exp
  convert hexp using 1
  · ext z
    rfl
  · simp [radExpX, radExp]

theorem radExpX_hasDerivAt (rate ε r : ℝ) :
    HasDerivAt (fun z => radExpX rate ε z) (radExpXX rate ε r) r := by
  have h := (radExp_hasDerivAt rate ε r).mul_const ((-rate) / ε)
  have hfun : (fun z => radExpX rate ε z) =
      (fun z => radExp rate ε z * ((-rate) / ε)) := rfl
  have hder : radExpXX rate ε r =
      radExp rate ε r * ((-rate) / ε) * ((-rate) / ε) := by
    unfold radExpXX
    ring
  rw [hfun, hder]
  exact h

theorem radExp_continuous (rate ε : ℝ) : Continuous (fun r => radExp rate ε r) := by
  unfold radExp
  fun_prop

def radExpJet (rate ε : ℝ) :
    StripEllipticJet2D exampleAnnulus.toStrip (fun r _ => radExp rate ε r) where
  ux := fun r _ => radExpX rate ε r
  uxx := fun r _ => radExpXX rate ε r
  uy := fun _ _ => 0
  uyy := fun _ _ => 0
  dx r θ h := radExp_hasDerivAt rate ε r
  dxx r θ h := radExpX_hasDerivAt rate ε r
  dy r θ h := hasDerivAt_const θ (radExp rate ε r)
  dyy r θ h := hasDerivAt_const θ (0 : ℝ)
  left θ := (radExp_hasDerivAt rate ε exampleAnnulus.r1).hasDerivWithinAt
  right θ := (radExp_hasDerivAt rate ε exampleAnnulus.r2).hasDerivWithinAt
  continuousOn := by
    exact ((radExp_continuous rate ε).comp continuous_fst).continuousOn
  periodicY r hx θ := rfl

/-- Flat-strip zero-order exponential layer jet (symmetric rate `1`). -/
def flatLayerJet (ε : ℝ) :
    StripEllipticJet2D exampleAnnulus.toStrip (fun r _ => radExp 1 ε r) :=
  radExpJet 1 ε

/-- The polar residual of the flat-strip layer with `a_r=0, c=1` is exactly
the curvature term `ε*exp(-(r-1)/ε)/r`. -/
theorem flat_curvature_residual {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (problem exampleAnnulus (pow_pos he 2) (fun _ => 0) 1 (fun _ _ => 0)).residualOn
      (flatLayerJet ε).toInteriorJet2D r θ = ε * radExp 1 ε r / r := by
  unfold Elliptic2DProblem.residualOn Elliptic2DProblem.ellipticResidual
    AdvectiveAnnulus.problem annulusProblem flatLayerJet radExpJet radExpX radExpXX radExp exampleAnnulus
  field_simp [he.ne', hr.ne']
  ring

theorem flat_curvature_residual_at_interior {ε : ℝ} (he : 0 < ε) :
    (problem exampleAnnulus (pow_pos he 2) (fun _ => 0) 1 (fun _ _ => 0)).residualOn
      (flatLayerJet ε).toInteriorJet2D (1 + ε) 0 =
      ε * Real.exp (-1) / (1 + ε) := by
  rw [flat_curvature_residual he (by linarith : (0 : ℝ) < 1 + ε) 0]
  have hrad : radExp 1 ε (1 + ε) = Real.exp (-1) := by
    unfold radExp
    congr 1
    field_simp [he.ne']
    ring
  rw [hrad]

/-- The flat-strip zero-order layer is not even `O(ε²)` consistent on the
curved annulus: the curvature residual is exactly `Θ(ε)` at the interior point
`r=1+ε` (and equal to `ε` at the boundary). -/
theorem curvature_residual_obstruction :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ hε : ε ∈ Ioo 0 (1 / 2 : ℝ),
      |(problem exampleAnnulus (pow_pos hε.1 2) (fun _ => 0) 1 (fun _ _ => 0)).residualOn
        (flatLayerJet ε).toInteriorJet2D (1 + ε) 0| ≤ C * ε ^ 2 := by
  rintro ⟨C, hC, H⟩
  let ε : ℝ := min (1 / 4) (Real.exp (-1) / (4 * C))
  have hE : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hmem : ε ∈ Ioo 0 (1 / 2 : ℝ) := ⟨hε0, hε2⟩
  have hres := H ε hmem
  rw [flat_curvature_residual_at_interior hε0] at hres
  have hpos : 0 < ε * Real.exp (-1) / (1 + ε) :=
    div_pos (mul_pos hε0 hE) (by linarith [hε0])
  rw [abs_of_pos hpos] at hres
  have hεle : ε ≤ Real.exp (-1) / (4 * C) := min_le_right _ _
  have hmul := mul_le_mul_of_nonneg_left hεle hC.le
  have hcalc : C * (Real.exp (-1) / (4 * C)) = Real.exp (-1) / 4 := by
    field_simp [hC.ne']
  rw [hcalc] at hmul
  have hCeps : C * ε ≤ Real.exp (-1) / 4 := hmul
  have hquad : C * ε ^ 2 ≤ (Real.exp (-1) / 4) * ε := by
    have hm := mul_le_mul_of_nonneg_right hCeps hε0.le
    nlinarith
  have hlow : (Real.exp (-1) / 2) * ε ≤ ε * Real.exp (-1) / (1 + ε) := by
    have hden : 1 + ε ≤ 2 := by linarith
    have hfrac : Real.exp (-1) / 2 ≤ Real.exp (-1) / (1 + ε) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith [hε0])]
      nlinarith [hE, hden]
    have hm := mul_le_mul_of_nonneg_left hfrac hε0.le
    calc
      (Real.exp (-1) / 2) * ε = ε * (Real.exp (-1) / 2) := by ring
      _ ≤ ε * (Real.exp (-1) / (1 + ε)) := hm
      _ = ε * Real.exp (-1) / (1 + ε) := by rw [mul_div_assoc]
  nlinarith [hres, hquad, hlow, hε0, hE]

/-! ## Wrong symmetric-rate layer on the balanced-advection annulus -/

/-- No-advection symmetric layer rate `√c`; at `c=1` it is `1`. -/
def symmetricRate (c : ℝ) : ℝ := Real.sqrt c

theorem symmetricRate_one : symmetricRate 1 = 1 := by
  simp [symmetricRate]

/-- Jet using the wrong drift-free symmetric rate `√1 = 1` instead of the true
balanced-advection rates. -/
def symJet (ε : ℝ) : StripEllipticJet2D exampleAnnulus.toStrip
    (fun r _ => radExp (symmetricRate 1) ε r) :=
  radExpJet (symmetricRate 1) ε

theorem sym_residual_at {ε : ℝ} (he : 0 < ε) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (problem exampleAnnulus (pow_pos he 2) (fun _ => ε * 1) 1 (fun _ _ => 0)).residualOn
      (symJet ε).toInteriorJet2D r θ = (ε / r - 1) * radExp 1 ε r := by
  unfold Elliptic2DProblem.residualOn Elliptic2DProblem.ellipticResidual
    AdvectiveAnnulus.problem annulusProblem symJet radExpJet radExpX radExpXX radExp exampleAnnulus
    symmetricRate
  norm_num
  field_simp [he.ne', hr.ne']
  ring

theorem sym_residual_at_explicit {ε : ℝ} (he : 0 < ε) :
    (problem exampleAnnulus (pow_pos he 2) (fun _ => ε * 1) 1 (fun _ _ => 0)).residualOn
      (symJet ε).toInteriorJet2D (1 + ε) 0 = -(Real.exp (-1) / (1 + ε)) := by
  have hr : 0 < 1 + ε := by linarith
  rw [sym_residual_at he hr 0]
  have hrad : radExp 1 ε (1 + ε) = Real.exp (-1) := by
    unfold radExp
    congr 1
    field_simp [he.ne']
    ring
  rw [hrad]
  field_simp [he.ne']
  ring

/-- On every `0<ε<1/2`, the wrong symmetric-rate jet has residual of order
`O(1)` at the interior point `r=1+ε`; in particular it cannot cancel to `O(ε)`. -/
theorem symmetric_approx_residual_fails :
    (∃ δ > 0, ∀ ε : ℝ, ∀ hε : ε ∈ Ioo 0 (1 / 2 : ℝ),
      δ ≤ |(problem exampleAnnulus (pow_pos hε.1 2) (fun _ => ε * 1) 1
        (fun _ _ => 0)).residualOn (symJet ε).toInteriorJet2D (1 + ε) 0|) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ hε : ε ∈ Ioo 0 (1 / 2 : ℝ),
      |(problem exampleAnnulus (pow_pos hε.1 2) (fun _ => ε * 1) 1
        (fun _ _ => 0)).residualOn (symJet ε).toInteriorJet2D (1 + ε) 0| ≤ C * ε := by
  have hE : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hlower {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 2 : ℝ)) :
      Real.exp (-1) / 2 ≤ |(problem exampleAnnulus (pow_pos hε.1 2)
        (fun _ => ε * 1) 1 (fun _ _ => 0)).residualOn
          (symJet ε).toInteriorJet2D (1 + ε) 0| := by
    rw [sym_residual_at_explicit hε.1]
    have hpos : 0 < Real.exp (-1) / (1 + ε) :=
      div_pos hE (by linarith [hε.1])
    rw [abs_neg, abs_of_pos hpos]
    have hdenpos : 0 < 1 + ε := by linarith [hε.1]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenpos]
    nlinarith [hE, hε.2]
  refine ⟨⟨Real.exp (-1) / 2, by positivity, fun ε hε => hlower hε⟩, ?_⟩
  rintro ⟨C, hC, H⟩
  let ε : ℝ := min (1 / 4) (Real.exp (-1) / (4 * C))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hmem : ε ∈ Ioo 0 (1 / 2 : ℝ) := ⟨hε0, hε2⟩
  have hlo := hlower hmem
  have hhi := H ε hmem
  have hεle : ε ≤ Real.exp (-1) / (4 * C) := min_le_right _ _
  have hmul := mul_le_mul_of_nonneg_left hεle hC.le
  have hcalc : C * (Real.exp (-1) / (4 * C)) = Real.exp (-1) / 4 := by
    field_simp [hC.ne']
  rw [hcalc] at hmul
  nlinarith [hlo, hhi, hmul, hE]

/-! ## Strong advection: the same true solution refutes no-advection approximation -/

/-- No-advection outer approximation `f/c = r-1` for the strong example. -/
def noAdvectionApprox (r _θ : ℝ) : ℝ := r - 1

theorem exp_neg_quarter_le : Real.exp (-(1 : ℝ) / 4) ≤ 4 / 5 := by
  have h : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    have H := Real.add_one_le_exp (1 / 4 : ℝ)
    norm_num at H ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(1 : ℝ) / 4)).le
  have heq : Real.exp (1 / 4) * Real.exp (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : (5 / 4 : ℝ) * Real.exp (-(1 : ℝ) / 4) ≤ 1 := by
    calc
      (5 / 4 : ℝ) * Real.exp (-(1 : ℝ) / 4) ≤
          Real.exp (1 / 4) * Real.exp (-(1 : ℝ) / 4) := hmul
      _ = 1 := heq
  nlinarith

theorem exp_neg_ten_le : Real.exp (-10 : ℝ) ≤ 1 / 11 := by
  have h : (11 : ℝ) ≤ Real.exp 10 := by
    have H := Real.add_one_le_exp (10 : ℝ)
    norm_num at H ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-10 : ℝ)).le
  have heq : Real.exp 10 * Real.exp (-10 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : (11 : ℝ) * Real.exp (-10 : ℝ) ≤ 1 := by
    calc
      (11 : ℝ) * Real.exp (-10 : ℝ) ≤ Real.exp 10 * Real.exp (-10 : ℝ) := hmul
      _ = 1 := heq
  nlinarith

theorem strongComposite_at_three_halves (ε : ℝ) :
    strongComposite strongData ε (3 / 2) 0 =
      (1 / 2 - 2 + 2 * Real.exp (-(1 : ℝ) / 4)) +
        (2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε) := by
  unfold strongComposite outflowB outflowER strongData strongOuter exampleAnnulus
  norm_num
  ring

theorem strongComposite_three_halves_lower {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1 / 10) :
    1 / 5 ≤ |strongComposite strongData ε (3 / 2) 0 - 1 / 2| := by
  rw [strongComposite_at_three_halves]
  have hquarter := exp_neg_quarter_le
  have hhalf_pos : 0 < Real.exp (-(1 : ℝ) / 2) := Real.exp_pos _
  have hhalf_le : Real.exp (-(1 : ℝ) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  have hten : (10 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ he]
    nlinarith
  have hExpSmall : Real.exp (-1 / ε) ≤ Real.exp (-10 : ℝ) :=
    Real.exp_le_exp.mpr (by
      have h := neg_le_neg hten
      simpa [neg_div] using h)
  have hE10 := exp_neg_ten_le
  have hfac_nonneg : 0 ≤ 2 - 2 * Real.exp (-(1 : ℝ) / 2) := by linarith
  have hfac_le : 2 - 2 * Real.exp (-(1 : ℝ) / 2) ≤ 2 := by linarith
  have hlayer_le : (2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε) ≤ 2 / 11 := by
    have hmul := mul_le_mul hfac_le hExpSmall (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2)
    have hmul2 : (2 : ℝ) * Real.exp (-10 : ℝ) ≤ 2 / 11 := by linarith
    linarith
  have hlayer_nonneg : 0 ≤ (2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε) :=
    mul_nonneg hfac_nonneg (Real.exp_pos _).le
  have hmain : (2 / 5 : ℝ) ≤ 2 * (1 - Real.exp (-(1 : ℝ) / 4)) := by linarith
  have hvneg : (1 / 2 - 2 + 2 * Real.exp (-(1 : ℝ) / 4)) +
      (2 - 2 * Real.exp (-(1 : ℝ) / 2)) * Real.exp (-1 / ε) - 1 / 2 < 0 := by
    linarith
  rw [abs_of_neg hvneg]
  linarith

/-- The no-advection approximation `r-1` fails uniform `O(ε)` approximation
against the same annulus strong-advection true solution at `(3/2,0)`. -/
theorem strong_no_advection_approx_fails :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ he : 0 < ε,
      ∀ r ∈ exampleAnnulus.domR.closed, ∀ θ,
        |combine strongC.raw strongN.raw he strongData.hc strongData.har r θ -
          noAdvectionApprox r θ| ≤ C * ε := by
  rintro ⟨C, hC, Hbad⟩
  obtain ⟨K, hK, Hs⟩ := strong_positive_example
  let ε : ℝ := min (1 / 10) (1 / (20 * (C + K + 1)))
  have hsumpos : 0 < C + K + 1 := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 10 := min_le_left _ _
  have hεle : ε ≤ 1 / (20 * (C + K + 1)) := min_le_right _ _
  have hclosed : (3 / 2 : ℝ) ∈ exampleAnnulus.domR.closed := by
    change (3 / 2 : ℝ) ∈ Icc 1 2
    norm_num
  have hbad := Hbad ε hε0 (3 / 2) hclosed 0
  simp only [noAdvectionApprox] at hbad
  have hhalf : (3 / 2 - 1 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at hbad
  have herr := (Hs ε hε0).2.2 (3 / 2) hclosed 0
  have hbound : (C + K + 1) * ε ≤ 1 / 20 := by
    have hm := mul_le_mul_of_nonneg_left hεle hsumpos.le
    have hcalc : (C + K + 1) * (1 / (20 * (C + K + 1))) = 1 / 20 := by
      field_simp [hsumpos.ne']
    rw [hcalc] at hm
    exact hm
  have hKeps : K * ε ≤ 1 / 20 := by
    have hle : K ≤ C + K + 1 := by linarith
    have hm := mul_le_mul_of_nonneg_right hle hε0.le
    linarith
  have hCeps : C * ε ≤ 1 / 20 := by
    have hle : C ≤ C + K + 1 := by linarith
    have hm := mul_le_mul_of_nonneg_right hle hε0.le
    linarith
  have hcomp := strongComposite_three_halves_lower hε0 hε1
  have herr' : |strongComposite strongData ε (3 / 2) 0 -
      combine strongC.raw strongN.raw hε0 strongData.hc strongData.har (3 / 2) 0| ≤ 1 / 20 := by
    rw [abs_sub_comm]
    linarith [herr, hKeps]
  have hbad' : |combine strongC.raw strongN.raw hε0 strongData.hc strongData.har (3 / 2) 0 -
      1 / 2| ≤ 1 / 20 := by
    linarith [hbad, hCeps]
  have htri : |strongComposite strongData ε (3 / 2) 0 - 1 / 2| ≤
      |strongComposite strongData ε (3 / 2) 0 -
        combine strongC.raw strongN.raw hε0 strongData.hc strongData.har (3 / 2) 0| +
      |combine strongC.raw strongN.raw hε0 strongData.hc strongData.har (3 / 2) 0 - 1 / 2| := by
    have H := abs_add_le
      (strongComposite strongData ε (3 / 2) 0 -
        combine strongC.raw strongN.raw hε0 strongData.hc strongData.har (3 / 2) 0)
      (combine strongC.raw strongN.raw hε0 strongData.hc strongData.har (3 / 2) 0 - 1 / 2)
    simpa [sub_add_sub_cancel] using H
  have hmid : |strongComposite strongData ε (3 / 2) 0 - 1 / 2| ≤ 1 / 10 := by
    linarith [htri, herr', hbad']
  linarith [hcomp, hmid]

/-! ## Negative-drift refusal and same-scaling existence/uniqueness -/

/-- Constant negative radial drift `a_r=-2`. -/
def negDrift : ℝ → ℝ := fun _ => -2

theorem negDrift_contDiffOn : ContDiffOn ℝ 1 negDrift exampleAnnulus.domR.closed :=
  contDiffOn_const

/-- `AnnulusStrongData` rejects negative drift; nevertheless, in the same
strong-convection `ε`-diffusion scaling, the Fourier solver proves a unique
classical solution for `a_r=-2`. -/
theorem negative_drift_rejected_but_series_solves :
    (¬ ∃ D : AnnulusStrongData exampleAnnulus,
      ∀ r ∈ exampleAnnulus.domR.closed, D.ar r = -2) ∧
    ∀ ε : ℝ, ∀ he : 0 < ε,
      StripEllipticSolution (problem exampleAnnulus he negDrift 1 (fun r _ => r - 1))
        (annulusEdge exampleAnnulus (fun _ => 0))
        (annulusEdge exampleAnnulus (fun θ => 1 + Real.sin θ))
        (pairJet strongC.raw strongN.raw he zero_lt_one negDrift_contDiffOn) ∧
      (∀ (v : ℝ → ℝ → ℝ) (J : StripEllipticJet2D exampleAnnulus.toStrip v),
        StripEllipticSolution (problem exampleAnnulus he negDrift 1 (fun r _ => r - 1))
          (annulusEdge exampleAnnulus (fun _ => 0))
          (annulusEdge exampleAnnulus (fun θ => 1 + Real.sin θ)) J →
          ∀ r ∈ exampleAnnulus.domR.closed, ∀ θ,
            combine strongC.raw strongN.raw he zero_lt_one negDrift_contDiffOn r θ = v r θ) := by
  constructor
  · rintro ⟨D, hD⟩
    have h1 : (1 : ℝ) ∈ exampleAnnulus.domR.closed := by
      change (1 : ℝ) ∈ Icc 1 2
      norm_num
    have hlow := D.lower 1 h1
    have hEq := hD 1 h1
    have ha0 := D.ha0
    linarith
  · intro ε he
    constructor
    · exact annulus_advective_solve he zero_lt_one negDrift_contDiffOn strongRecovers
    · intro v J hv
      exact annulus_advective_unique he zero_lt_one negDrift_contDiffOn strongRecovers hv


end
end AnnulusAsymptoticsExample
