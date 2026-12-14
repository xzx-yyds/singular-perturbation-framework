/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib

/-!
# Third-Order Composite Jet Difference Estimate

Abstract quantitative bound on `iteratedDerivWithin j (fun r => F (z₁ r) - F (z₀ r)) (Icc 0 e) r`
for `0 ≤ j ≤ 3`, preserving exponential decay `exp (-c * |ξ|)` with polynomial growth `(1 + |ξ|)^j`
and a uniform constant `K = M * B * (1 + 7*L + 6*L^2 + L^3)`.
-/

set_option autoImplicit false

namespace M7a1D.CompositeJet

open Set Filter
open scoped Topology

noncomputable section

local notation "E" => (Fin 4 → ℝ)
local notation "D" => fderiv ℝ

lemma first {F : E → ℝ} {z : ℝ → E} {r : ℝ}
    (hz : ContDiffAt ℝ 3 z r) (hf : ContDiffAt ℝ 4 F (z r)) :
    deriv (F ∘ z) r = D F (z r) (deriv z r) :=
  ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r
    (hz.differentiableAt (by decide)).hasDerivAt).deriv

lemma second {F : E → ℝ} {z : ℝ → E} {r : ℝ}
    (hz : ContDiffAt ℝ 3 z r) (hf : ContDiffAt ℝ 4 F (z r)) :
    deriv (deriv (F ∘ z)) r =
      D (D F) (z r) (deriv z r) (deriv z r) + D F (z r) (deriv (deriv z) r) := by
  have hv := (hz.differentiableAt (by decide)).hasDerivAt
  have ha := ((hz.derivWithin (m := 2) (by decide)).differentiableAt (by decide)).hasDerivAt
  have h₁ := ((hf.fderiv_right (m := 3) (by decide)).differentiableAt (by decide)).hasFDerivAt
  refine (((h₁.comp_hasDerivAt r hv).clm_apply ha).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hz.eventually (by decide), hz.continuousAt.eventually (hf.eventually (by decide))]
    with t ht hu using first ht hu

lemma third {F : E → ℝ} {z : ℝ → E} {r : ℝ}
    (hz : ContDiffAt ℝ 3 z r) (hf : ContDiffAt ℝ 4 F (z r)) :
    let v := deriv z r
    let a := deriv (deriv z) r
    let b := deriv (deriv (deriv z)) r
    deriv (deriv (deriv (F ∘ z))) r =
      ((D (D (D F)) (z r) v v v + D (D F) (z r) a v) + D (D F) (z r) v a) +
      (D (D F) (z r) v a + D F (z r) b) := by
  have zv := hz.derivWithin (m := 2) (by decide)
  have hv := (hz.differentiableAt (by decide)).hasDerivAt
  have ha := (zv.differentiableAt (by decide)).hasDerivAt
  have hb := ((zv.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have f₁ := hf.fderiv_right (m := 3) (by decide)
  have f₂ := f₁.fderiv_right (m := 2) (by decide)
  have h₁ := (f₁.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hv
  have h₂ := (f₂.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r hv
  refine ((((h₂.clm_apply ha).clm_apply ha).add (h₁.clm_apply hb)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hz.eventually (by decide), hz.continuousAt.eventually (hf.eventually (by decide))]
    with t ht hu using second ht hu

/-- After some slots have been filled, `s` is the accumulated power of `R`, and `d = B * W`. -/
def Pair {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M d s a p : ℝ) (x y : H) : Prop :=
  ‖x‖ ≤ M * s * a ∧ ‖y - x‖ ≤ M * d * s * p

lemma start {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M d : ℝ} {x y : E} (g : E → H) (hM : 0 ≤ M) (hxy : ‖y - x‖ ≤ d)
    (hg : ‖g x‖ ≤ M) (hd : ∀ u ∈ segment ℝ x y, DifferentiableAt ℝ g u)
    (hb : ∀ u ∈ segment ℝ x y, ‖D g u‖ ≤ M) : Pair M d 1 1 1 (g x) (g y) := by
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hd hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact ⟨by simpa using hg, by simpa using h.trans (mul_le_mul_of_nonneg_left hxy hM)⟩

/-- Telescoping step: `(y - x) v + x (v - u)`. No division by a size bound. -/
lemma Pair.slot {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M d L s t a p : ℝ} {x y : E →L[ℝ] H} {u v : E}
    (h : Pair M d s a p x y) (ht : 1 ≤ t)
    (hu : ‖u‖ ≤ L * t) (hv : ‖v‖ ≤ L * t) (huv : ‖v - u‖ ≤ d) :
    Pair M d (s * t) (a * L) (p * L + a) (x u) (y v) := by
  have h0 := (norm_nonneg _).trans h.1
  have h1 := (norm_nonneg _).trans h.2
  have hd := (norm_nonneg _).trans huv
  constructor
  · calc
      _ ≤ M * s * a * ‖u‖ := x.le_of_opNorm_le h.1 _
      _ ≤ M * s * a * (L * t) := mul_le_mul_of_nonneg_left hu h0
      _ = _ := by ring
  · calc
      _ = ‖(y - x) v + x (v - u)‖ := by rw [sub_apply, map_sub, sub_add_sub_cancel]
      _ ≤ ‖(y - x) v‖ + ‖x (v - u)‖ := norm_add_le _ _
      _ ≤ M * d * s * p * (L * t) + M * s * a * (d * t) :=
        add_le_add (((y - x).le_of_opNorm_le h.2 _).trans (mul_le_mul_of_nonneg_left hv h1))
          ((x.le_of_opNorm_le h.1 _).trans (mul_le_mul_of_nonneg_left
            (huv.trans (le_mul_of_one_le_right hd ht)) h0))
      _ = _ := by ring

lemma sumDiff {x y u v a b : ℝ} (h : ‖y - x‖ ≤ a) (k : ‖v - u‖ ≤ b) :
    ‖(y + v) - (x + u)‖ ≤ a + b := by
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h k)

lemma startD {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M d : ℝ} {x y : E} (g : E → H) (hM : 0 ≤ M) (hxy : ‖y - x‖ ≤ d)
    (hf : ∀ u ∈ segment ℝ x y, ContDiffAt ℝ 2 g u)
    (hb : ∀ u ∈ segment ℝ x y, ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ‖iteratedFDeriv ℝ m g u‖ ≤ M) :
    Pair M d 1 1 1 (D g x) (D g y) := by
  refine start _ hM hxy ?_ (fun u hu => ((hf u hu).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)) ?_
  · rw [← norm_iteratedFDeriv_one]; exact hb x (left_mem_segment ℝ x y) 1 le_rfl (by decide)
  · intro u hu
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb u hu 2 (by decide) le_rfl

/-- Bounds for the value and first two coefficient differences. -/
lemma coeff {F : E → ℝ} {M d : ℝ} {x y : E} (hM : 0 ≤ M) (hxy : ‖y - x‖ ≤ d)
    (hf : ∀ u ∈ segment ℝ x y, ContDiffAt ℝ 4 F u)
    (hb : ∀ u ∈ segment ℝ x y, ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m F u‖ ≤ M) :
    ‖F y - F x‖ ≤ M * d ∧ Pair M d 1 1 1 (D F x) (D F y) ∧
    Pair M d 1 1 1 (D (D F) x) (D (D F) y) := by
  have h₁ : ∀ u ∈ segment ℝ x y, ‖D F u‖ ≤ M := fun u hu => by
    rw [← norm_iteratedFDeriv_one]; exact hb u hu 1 le_rfl (by decide)
  have h₂ : ∀ u ∈ segment ℝ x y, ‖D (D F) u‖ ≤ M := fun u hu => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hb u hu 2 (by decide) (by decide)
  have f₁ := fun u hu => (hf u hu).fderiv_right (m := 3) (by decide)
  have hx := left_mem_segment ℝ x y
  exact ⟨((convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hf u hu).differentiableAt (by decide)) h₁ hx (right_mem_segment ℝ x y)).trans
      (mul_le_mul_of_nonneg_left hxy hM),
    start _ hM hxy (h₁ x hx) (fun u hu => (f₁ u hu).differentiableAt (by decide)) h₂,
    startD (D F) hM hxy (fun u hu => (f₁ u hu).of_le (by decide)) (by
      intro u hu m hm hn
      rw [norm_iteratedFDeriv_fderiv]
      exact hb u hu _ (by omega) (by omega))⟩

set_option maxHeartbeats 1500000 in
/-- Core pointwise third-order composite jet difference estimate without unused `0 ≤ d`. -/
lemma pointCore {F : E → ℝ} {r L d M : ℝ} {z₀ z₁ : ℝ → E} {R : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hz₀ : ContDiffAt ℝ 3 z₀ r) (hz₁ : ContDiffAt ℝ 3 z₁ r)
    (hsize : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ‖iteratedDeriv j z₀ r‖ ≤ L * R^j ∧ ‖iteratedDeriv j z₁ r‖ ≤ L * R^j)
    (hdiff : ∀ j : ℕ, j ≤ 3 → ‖iteratedDeriv j z₁ r - iteratedDeriv j z₀ r‖ ≤ d)
    (hf : ∀ u ∈ segment ℝ (z₀ r) (z₁ r), ContDiffAt ℝ 4 F u)
    (hb : ∀ u ∈ segment ℝ (z₀ r) (z₁ r), ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      ‖iteratedFDeriv ℝ m F u‖ ≤ M) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedDeriv j ((F ∘ z₁) - (F ∘ z₀)) r‖ ≤
      M * d * R^j * (1 + 7*L + 6*L^2 + L^3) := by
  have hd : 0 ≤ d := (norm_nonneg _).trans (hdiff 0 (by decide))
  have h₀ := hf _ (left_mem_segment ℝ _ _)
  have h₁ := hf _ (right_mem_segment ℝ _ _)
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  rw [iteratedDeriv_sub (((h₁.of_le (m := 3) (by decide)).comp r hz₁).of_le hj')
    (((h₀.of_le (m := 3) (by decide)).comp r hz₀).of_le hj')]
  have hxy : ‖z₁ r - z₀ r‖ ≤ d := by simpa only [iteratedDeriv_zero] using hdiff 0 (by decide)
  obtain ⟨b₀, b₁, b₂⟩ := coeff hM hxy hf hb
  have b₃ := startD (D (D F)) hM hxy
    (fun u hu => ((hf u hu).fderiv_right (m := 3) (by decide)).fderiv_right (by decide)) (by
      intro u hu m hm hn
      rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      exact hb u hu _ (by omega) (by omega))
  have hv := hsize 1 (by decide) (by decide)
  have ha := hsize 2 (by decide) (by decide)
  have hc := hsize 3 (by decide) (by decide)
  have dv := hdiff 1 (by decide)
  have da := hdiff 2 (by decide)
  have dc := hdiff 3 (by decide)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, pow_one] at hv ha hc dv da dc
  have hR₂ := one_le_pow₀ hR (n := 2)
  have hR₃ := one_le_pow₀ hR (n := 3)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have v := b₁.slot hR hv.1 hv.2 dv
  have a₂ := b₁.slot hR₂ ha.1 ha.2 da
  have c := b₁.slot hR₃ hc.1 hc.2 dc
  have vv := (b₂.slot hR hv.1 hv.2 dv).slot hR hv.1 hv.2 dv
  have va := (b₂.slot hR hv.1 hv.2 dv).slot hR₂ ha.1 ha.2 da
  have av := (b₂.slot hR₂ ha.1 ha.2 da).slot hR hv.1 hv.2 dv
  have vvv := ((b₃.slot hR hv.1 hv.2 dv).slot hR hv.1 hv.2 dv).slot hR hv.1 hv.2 dv
  interval_cases j
  · simp only [iteratedDeriv_zero, Function.comp_apply, pow_zero, mul_one]
    exact b₀.trans (le_mul_of_one_le_right (by positivity) (by
      linarith [sq_nonneg L, pow_nonneg hL 3]))
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, first hz₀ h₀, first hz₁ h₁]
    refine v.2.trans ?_
    simp only [one_mul, pow_one]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg L, pow_nonneg hL 3]) (by positivity)
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, second hz₀ h₀, second hz₁ h₁]
    refine (sumDiff vv.2 a₂.2).trans ?_
    calc
      _ = M * d * R^2 * (1 + 3*L + L^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg L, pow_nonneg hL 3]) (by positivity)
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, third hz₀ h₀, third hz₁ h₁]
    exact (sumDiff (sumDiff (sumDiff vvv.2 av.2) va.2) (sumDiff va.2 c.2)).trans (by ring_nf; exact le_rfl)

lemma point {F : E → ℝ} {r L d M : ℝ} {z₀ z₁ : ℝ → E} {R : ℝ}
    (hL : 0 ≤ L) (_hd : 0 ≤ d) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hz₀ : ContDiffAt ℝ 3 z₀ r) (hz₁ : ContDiffAt ℝ 3 z₁ r)
    (hsize : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ‖iteratedDeriv j z₀ r‖ ≤ L * R^j ∧ ‖iteratedDeriv j z₁ r‖ ≤ L * R^j)
    (hdiff : ∀ j : ℕ, j ≤ 3 → ‖iteratedDeriv j z₁ r - iteratedDeriv j z₀ r‖ ≤ d)
    (hf : ∀ u ∈ segment ℝ (z₀ r) (z₁ r), ContDiffAt ℝ 4 F u)
    (hb : ∀ u ∈ segment ℝ (z₀ r) (z₁ r), ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      ‖iteratedFDeriv ℝ m F u‖ ≤ M) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedDeriv j ((F ∘ z₁) - (F ∘ z₀)) r‖ ≤
      M * d * R^j * (1 + 7*L + 6*L^2 + L^3) :=
  pointCore hL hM hR hz₀ hz₁ hsize hdiff hf hb j hj

/-- Core uniform third-order composite jet difference bound without unused `0 < c`,
`e ≤ 1`, or coordinate-restriction hypotheses. -/
theorem jetDifferenceCore (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ K : ℝ, K = M * B * (1 + 7*L + 6*L^2 + L^3) ∧ 0 ≤ K ∧
    ∀ (c ξ e : ℝ), 0 < e →
    ∀ (z₀ z₁ : ℝ → Fin 4 → ℝ) (F : (Fin 4 → ℝ) → ℝ),
    let I := Icc 0 e
    let R := 1 + |ξ|
    let W := Real.exp (-c * |ξ|)
    (∀ r ∈ I, ContDiffAt ℝ 3 z₀ r ∧ ContDiffAt ℝ 3 z₁ r) →
    (∀ r ∈ I, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ‖iteratedDeriv j z₀ r‖ ≤ L * R^j ∧ ‖iteratedDeriv j z₁ r‖ ≤ L * R^j) →
    (∀ r ∈ I, ∀ j : ℕ, j ≤ 3 → ‖iteratedDeriv j z₁ r - iteratedDeriv j z₀ r‖ ≤ B * W) →
    (∀ r ∈ I, ∀ θ ∈ Icc (0 : ℝ) 1,
      let x := z₀ r + θ • (z₁ r - z₀ r)
      ContDiffAt ℝ 4 F x ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m F x‖ ≤ M) →
    let G := fun r => F (z₁ r) - F (z₀ r)
    ContDiffOn ℝ 3 G I ∧ (∀ r ∈ I, ContDiffAt ℝ 3 G r) ∧
    ∀ r ∈ I, ∀ j : ℕ, j ≤ 3 →
      iteratedDerivWithin j z₀ I r = iteratedDeriv j z₀ r ∧
      iteratedDerivWithin j z₁ I r = iteratedDeriv j z₁ r ∧
      iteratedDerivWithin j G I r = iteratedDeriv j G r ∧
      |iteratedDerivWithin j G I r| ≤ K * R^j * W := by
  refine ⟨_, rfl, by positivity, ?_⟩
  intro c ξ e he z₀ z₁ F I R W hz hs hd hf G
  have seg : ∀ r ∈ I, ∀ x ∈ segment ℝ (z₀ r) (z₁ r),
      ContDiffAt ℝ 4 F x ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m F x‖ ≤ M := by
    intro r hr x hx
    rw [segment_eq_image'] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    exact hf r hr θ hθ
  have smooth : ∀ r ∈ I, ContDiffAt ℝ 3 G r := by
    intro r hr
    have f₀ := (seg r hr _ (left_mem_segment ℝ _ _)).1.of_le (m := 3) (by decide)
    have f₁ := (seg r hr _ (right_mem_segment ℝ _ _)).1.of_le (m := 3) (by decide)
    exact (f₁.comp r (hz r hr).2).sub (f₀.comp r (hz r hr).1)
  refine ⟨fun r hr => (smooth r hr).contDiffWithinAt, smooth, ?_⟩
  intro r hr j hj
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc he
  have hg := iteratedDerivWithin_eq_iteratedDeriv hu ((smooth r hr).of_le hj') hr
  refine ⟨iteratedDerivWithin_eq_iteratedDeriv hu ((hz r hr).1.of_le hj') hr,
    iteratedDerivWithin_eq_iteratedDeriv hu ((hz r hr).2.of_le hj') hr, hg, ?_⟩
  rw [hg, ← Real.norm_eq_abs]
  have hR : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  exact (pointCore (F := F) hL hM hR (hz r hr).1 (hz r hr).2 (hs r hr)
    (hd r hr) (fun u hu => (seg r hr u hu).1) (fun u hu => (seg r hr u hu).2) j hj).trans
    (le_of_eq (by ring))

/-- Uniform third-order composite jet difference bound with exponential decay preservation.
The coordinate restriction, `c > 0`, and `e ≤ 1` are retained in the interface signature;
the estimate only uses `jetDifferenceCore`. -/
theorem jetDifference (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ K : ℝ, K = M * B * (1 + 7*L + 6*L^2 + L^3) ∧ 0 ≤ K ∧
    ∀ (c ξ e : ℝ), 0 < c → 0 < e → e ≤ 1 →
    ∀ (z₀ z₁ : ℝ → Fin 4 → ℝ) (F : (Fin 4 → ℝ) → ℝ),
    let I := Icc 0 e
    let R := 1 + |ξ|
    let W := Real.exp (-c * |ξ|)
    (∀ r ∈ I, ContDiffAt ℝ 3 z₀ r ∧ ContDiffAt ℝ 3 z₁ r) →
    (∀ r ∈ I, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ‖iteratedDeriv j z₀ r‖ ≤ L * R^j ∧ ‖iteratedDeriv j z₁ r‖ ≤ L * R^j) →
    (∀ r ∈ I, ∀ j : ℕ, j ≤ 3 → ‖iteratedDeriv j z₁ r - iteratedDeriv j z₀ r‖ ≤ B * W) →
    (∀ r ∈ I, ∀ i : Fin 4, i ≠ 0 → z₀ r i = z₁ r i) →
    (∀ r ∈ I, ∀ θ ∈ Icc (0 : ℝ) 1,
      let x := z₀ r + θ • (z₁ r - z₀ r)
      ContDiffAt ℝ 4 F x ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m F x‖ ≤ M) →
    let G := fun r => F (z₁ r) - F (z₀ r)
    ContDiffOn ℝ 3 G I ∧ (∀ r ∈ I, ContDiffAt ℝ 3 G r) ∧
    ∀ r ∈ I, ∀ j : ℕ, j ≤ 3 →
      iteratedDerivWithin j z₀ I r = iteratedDeriv j z₀ r ∧
      iteratedDerivWithin j z₁ I r = iteratedDeriv j z₁ r ∧
      iteratedDerivWithin j G I r = iteratedDeriv j G r ∧
      |iteratedDerivWithin j G I r| ≤ K * R^j * W := by
  obtain ⟨K, hK, hK0, H⟩ := jetDifferenceCore L B M hL hB hM
  exact ⟨K, hK, hK0, fun c ξ e _hc he _he' z₀ z₁ F hz hs hd _hcoord hf =>
    H c ξ e he z₀ z₁ F hz hs hd hf⟩

end
end M7a1D.CompositeJet
