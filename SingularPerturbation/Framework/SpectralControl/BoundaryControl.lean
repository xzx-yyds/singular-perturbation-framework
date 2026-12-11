/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.SpectralControl.Core

namespace M6bSpecCtrl

open Set M7a1D
open scoped NNReal
noncomputable section

/-- Strong monotonicity on the closed control box, in physical control units. -/
def StrongControlSlope (a b m : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → m * (y - x) ≤ f y - f x

private theorem abs_residual {a b m : ℝ} {f : ℝ → ℝ} (hs : StrongControlSlope a b m f)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : m * |y - x| ≤ |f y - f x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hs x hx y hy h).trans (le_abs_self _)
  · rw [abs_sub_comm y x, abs_sub_comm (f y) (f x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hs y hy x hx h).trans (le_abs_self _)

private theorem control_root {a b m : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hc : ContinuousOn f (Icc a b)) (hs : StrongControlSlope a b m f)
    (hb : f a ≤ 0 ∧ 0 ≤ f b) : ∃! g, g ∈ Icc a b ∧ f g = 0 := by
  obtain ⟨g, hg, hz⟩ := intermediate_value_Icc hab hc hb
  refine ⟨g, ⟨hg, hz⟩, fun y hy => ?_⟩
  have h := abs_residual hs hg hy.1
  rw [hz, hy.2, sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hm) (abs_nonneg _)))

/-- The selected feedback is total, with its guarantees restricted to the target set. -/
theorem nonlinear_implicit_control_exists_unique_lipschitz {a b m L : ℝ} {U : Set ℝ}
    {H : ℝ → ℝ → ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hc : ∀ u ∈ U, ContinuousOn (fun g => H g u) (Icc a b))
    (hs : ∀ u ∈ U, StrongControlSlope a b m (fun g => H g u))
    (hb : ∀ u ∈ U, H a u ≤ 0 ∧ 0 ≤ H b u)
    (hL : ∀ g ∈ Icc a b, ∀ u ∈ U, ∀ v ∈ U, |H g v - H g u| ≤ L * |v - u|) :
    ∃ k : ℝ → ℝ,
      (∀ u ∈ U, (k u ∈ Icc a b ∧ H (k u) u = 0) ∧
        (∀ g ∈ Icc a b, H g u = 0 → g = k u) ∧
        ∀ g ∈ Icc a b, |g - k u| ≤ |H g u| / m) ∧
      ∀ u ∈ U, ∀ v ∈ U, |k v - k u| ≤ (L / m) * |v - u| := by
  classical
  have he (u) (hu : u ∈ U) := control_root hab hm (hc u hu) (hs u hu) (hb u hu)
  let k := fun u => if h : u ∈ U then (he u h).exists.choose else a
  have hk (u) (hu : u ∈ U) : k u ∈ Icc a b ∧ H (k u) u = 0 := by
    simpa only [k, dite_eq_left hu] using (he u hu).exists.choose_spec
  have hr (u) (hu : u ∈ U) (g) (hg : g ∈ Icc a b) : |g - k u| ≤ |H g u| / m := by
    apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm _ m, hk u hu |>.2, sub_zero] using abs_residual (hs u hu) (hk u hu).1 hg
  refine ⟨k, fun u hu => ⟨hk u hu, fun g hg hz => ?_, hr u hu⟩, fun u hu v hv => ?_⟩
  · have hh := hr u hu g hg
    rw [hz, abs_zero, zero_div] at hh
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  · have hh := hL (k v) (hk v hv).1 v hv u hu
    rw [(hk v hv).2, sub_zero, abs_sub_comm u v] at hh
    exact (hr u hu (k v) (hk v hv).1).trans (by
      rw [mul_comm (L / m), ← mul_div_assoc, mul_comm]; exact div_le_div_of_nonneg_right hh hm.le)

/-- Inversion at the prescribed interface; the first argument of `H` fixes that
location, and its last argument is the target value there. No front is located here. -/
theorem given_interface_value_control_inversion (R : GivenInterfaceValueControlRole)
    {a b m : ℝ} {T : Set ℝ} {H : ℝ → ℝ → ℝ → ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hc : ∀ t ∈ T, ContinuousOn (fun g => H (R.prescribedInterface t) g
      (R.targetInterfaceValue (R.prescribedInterface t) t)) (Icc a b))
    (hs : ∀ t ∈ T, StrongControlSlope a b m (fun g => H (R.prescribedInterface t) g
      (R.targetInterfaceValue (R.prescribedInterface t) t)))
    (hb : ∀ t ∈ T,
      H (R.prescribedInterface t) a (R.targetInterfaceValue (R.prescribedInterface t) t) ≤ 0 ∧
      0 ≤ H (R.prescribedInterface t) b (R.targetInterfaceValue (R.prescribedInterface t) t)) :
    ∀ t ∈ T, ∃! g, g ∈ Icc a b ∧ H (R.prescribedInterface t) g
      (R.targetInterfaceValue (R.prescribedInterface t) t) = 0 :=
  fun t ht => control_root hab hm (hc t ht) (hs t ht) (hb t ht)

/-- The perturbed problem has its own slope bound. The error constant uses only
 the unperturbed slope and the uniform remainder bound. -/
theorem perturbed_implicit_control_exists_unique_error {a b m mε ε M : ℝ}
    {f R : ℝ → ℝ} (hab : a ≤ b) (hε : 0 < ε) (hm : 0 < m) (hmε : 0 < mε)
    (hc : ContinuousOn f (Icc a b)) (hs : StrongControlSlope a b m f)
    (hb : f a ≤ 0 ∧ 0 ≤ f b)
    (hcε : ContinuousOn (fun g => f g + ε * R g) (Icc a b))
    (hsε : StrongControlSlope a b mε (fun g => f g + ε * R g))
    (hbε : f a + ε * R a ≤ 0 ∧ 0 ≤ f b + ε * R b)
    (hM : ∀ g ∈ Icc a b, |R g| ≤ M) :
    let p := fun g => f g + ε * R g
    (∃! g, g ∈ Icc a b ∧ f g = 0) ∧ (∃! g, g ∈ Icc a b ∧ p g = 0) ∧
    ∀ g₀ ∈ Icc a b, ∀ gε ∈ Icc a b, f g₀ = 0 → p gε = 0 →
      |gε - g₀| ≤ (M / m) * ε := by
  dsimp only
  refine ⟨control_root hab hm hc hs hb, control_root hab hmε hcε hsε hbε, ?_⟩
  intro x hx y hy hfx hpy
  have hz : f y = -(ε * R y) := by linarith
  have hh := abs_residual hs hx hy
  rw [hfx, sub_zero, hz, abs_neg, abs_mul, abs_of_pos hε] at hh
  rw [mul_comm (M / m), ← mul_div_assoc, mul_comm ε M]
  apply (le_div_iff₀ hm).mpr
  nlinarith only [hh, mul_le_mul_of_nonneg_left (hM y hy) hε.le]

/-- Open-loop inversion along prescribed position and velocity data. The second root
in the sensitivity statement may be from any perturbed position and velocity. -/
theorem free_front_velocity_control_inversion (R : FreeFrontPositionControlRole)
    {a b m L t₀ t₁ : ℝ} {G : ℝ → ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hab : a ≤ b) (hm : 0 < m)
    (hc : ∀ t ∈ Icc t₀ t₁, ContinuousOn (G t (R.targetFrontPosition t)) (Icc a b))
    (hs : ∀ t ∈ Icc t₀ t₁, StrongControlSlope a b m (G t (R.targetFrontPosition t)))
    (hb : ∀ t ∈ Icc t₀ t₁, G t (R.targetFrontPosition t) a ≤ V t ∧ V t ≤ G t (R.targetFrontPosition t) b)
    (hL : ∀ t ∈ Icc t₀ t₁, ∀ x, ∀ g ∈ Icc a b,
      |G t x g - G t (R.targetFrontPosition t) g| ≤ L * |x - R.targetFrontPosition t|) :
    ∃ k : ℝ → ℝ, ∀ t ∈ Icc t₀ t₁,
      (k t ∈ Icc a b ∧ G t (R.targetFrontPosition t) (k t) = V t) ∧
      (∀ g ∈ Icc a b, G t (R.targetFrontPosition t) g = V t → g = k t) ∧
      ∀ x v g, g ∈ Icc a b → G t x g = v →
        |g - k t| ≤ (|v - V t| + L * |x - R.targetFrontPosition t|) / m := by
  classical
  have he (t) (ht : t ∈ Icc t₀ t₁) : ∃! g, g ∈ Icc a b ∧ G t (R.targetFrontPosition t) g = V t := by
    simpa only [sub_eq_zero] using control_root (f := fun g => G t (R.targetFrontPosition t) g - V t)
      hab hm ((hc t ht).sub continuousOn_const)
      (fun x hx y hy hxy => by simpa only [sub_sub_sub_cancel_right] using hs t ht x hx y hy hxy)
      ⟨sub_nonpos.mpr (hb t ht).1, sub_nonneg.mpr (hb t ht).2⟩
  let k := fun t => if h : t ∈ Icc t₀ t₁ then (he t h).exists.choose else a
  refine ⟨k, fun t ht => ?_⟩
  have hk : k t ∈ Icc a b ∧ G t (R.targetFrontPosition t) (k t) = V t := by
    simpa only [k, dite_eq_left ht] using (he t ht).exists.choose_spec
  refine ⟨hk, fun g hg hz => (he t ht).unique ⟨hg, hz⟩ hk, fun x v g hg hz => ?_⟩
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm]
  have hh := abs_residual (hs t ht) hk.1 hg
  rw [hk.2] at hh
  refine hh.trans ?_
  rw [← sub_add_sub_cancel (G t (R.targetFrontPosition t) g) (G t x g) (V t)]
  refine (abs_add_le ..).trans ?_
  rw [abs_sub_comm (G t (R.targetFrontPosition t) g), hz]
  have hpos := hL t ht x g hg
  rw [hz] at hpos
  linarith only [hpos]

/-- Both signs of the spatial crossing are supported. Under endpoint straddling,
existence follows at each time, including the initial slice. -/
theorem free_front_pde_level_set_corridor (R : FreeFrontPositionControlRole)
    {P : Parabolic1DProblem} {a u b : ℝ → ℝ → ℝ} {t₀ t₁ γ₁ γ₂ r m : ℝ}
    (A : WeakParabolicWindowOn P.dom t₀ t₁ a) (U : WeakParabolicWindowOn P.dom t₀ t₁ u)
    (B : WeakParabolicWindowOn P.dom t₀ t₁ b)
    (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
    (hD : QuadraticBarrierDriftBound P)
    (hAU : WindowResidualLE (P := P) A U) (hUB : WindowResidualLE (P := P) U B)
    (h₀ : ∀ x ∈ P.dom.closed, a x t₀ ≤ u x t₀ ∧ u x t₀ ≤ b x t₀)
    (h₁ : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc t₀ t₁, u x t < a x t →
      γ₁ * (a x t - u x t) ≤ P.reaction x t (a x t) - P.reaction x t (u x t))
    (h₂ : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc t₀ t₁, b x t < u x t →
      γ₂ * (u x t - b x t) ≤ P.reaction x t (u x t) - P.reaction x t (b x t))
    (hsep : ∀ t ∈ Icc t₀ t₁,
      ((∀ x ∈ P.dom.closed, x < R.targetFrontPosition t - r → b x t < m) ∧
        (∀ x ∈ P.dom.closed, R.targetFrontPosition t + r < x → m < a x t)) ∨
      ((∀ x ∈ P.dom.closed, x < R.targetFrontPosition t - r → m < a x t) ∧
        (∀ x ∈ P.dom.closed, R.targetFrontPosition t + r < x → b x t < m))) :
    ∀ t ∈ Icc t₀ t₁,
      (∀ x ∈ P.dom.closed, a x t ≤ u x t ∧ u x t ≤ b x t) ∧
      (∀ x ∈ P.dom.closed, u x t = m → |x - R.targetFrontPosition t| ≤ r) ∧
      (m ∈ Icc (min (u P.dom.a t) (u P.dom.b t)) (max (u P.dom.a t) (u P.dom.b t)) →
        ∃ x ∈ P.dom.closed, u x t = m ∧ |x - R.targetFrontPosition t| ≤ r) := by
  intro t ht
  have hh (x) (hx : x ∈ P.dom.closed) : a x t ≤ u x t ∧ u x t ≤ b x t :=
    ⟨parabolic_window_comparison A U hl hr hD hAU (fun y hy => (h₀ y hy).1) h₁ x hx t ht,
     parabolic_window_comparison U B hl hr hD hUB (fun y hy => (h₀ y hy).2) h₂ x hx t ht⟩
  have hx (x) (hx : x ∈ P.dom.closed) (h : u x t = m) : |x - R.targetFrontPosition t| ≤ r := by
    obtain ⟨ha, hb⟩ := hh x hx
    rw [h] at ha hb
    apply abs_le.mpr
    rcases hsep t ht with ⟨hleft, hright⟩ | ⟨hleft, hright⟩ <;>
      constructor <;> by_contra! hbad
    · exact (hleft x hx (by linarith)).not_ge hb
    · exact (hright x hx (by linarith)).not_ge ha
    · exact (hleft x hx (by linarith)).not_ge ha
    · exact (hright x hx (by linarith)).not_ge hb
  refine ⟨hh, hx, fun hm => ?_⟩
  have hc : ContinuousOn (fun x => u x t) P.dom.closed :=
    U.continuous.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, ht⟩)
  have hmem : m ∈ (fun x => u x t) '' P.dom.closed := by
    rcases le_total (u P.dom.a t) (u P.dom.b t) with h | h
    · exact intermediate_value_Icc P.dom.hab.le hc (by simpa only [min_eq_left h, max_eq_right h] using hm)
    · exact intermediate_value_Icc' P.dom.hab.le hc (by simpa only [min_eq_right h, max_eq_left h] using hm)
  obtain ⟨x, hxd, he⟩ := hmem
  exact ⟨x, hxd, he, hx x hxd he⟩

private theorem gronwallBound_le_affine_exp {A K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) : gronwallBound A K B s ≤ (A + B * s) * Real.exp (K * s) := by
  rcases hK.eq_or_lt with h | h
  · subst K
    simp [gronwallBound_K0]
  rw [gronwallBound_of_K_ne_0 h.ne']
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * s))) (Real.exp_pos (K * s)).le
  rw [add_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at he
  have hdiv : (Real.exp (K * s) - 1) / K ≤ s * Real.exp (K * s) := by
    apply (div_le_iff₀ h).mpr
    linarith only [he, show s * Real.exp (K * s) * K = K * s * Real.exp (K * s) by ring]
  calc
    A * Real.exp (K * s) + B / K * (Real.exp (K * s) - 1)
        = A * Real.exp (K * s) + B * ((Real.exp (K * s) - 1) / K) := by ring
    _ ≤ A * Real.exp (K * s) + B * (s * Real.exp (K * s)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hdiv hB) _
    _ = _ := by ring

private theorem abs_gronwall_from_interior {z z' : ℝ → ℝ} {a b A K B : ℝ}
    (hc : ContinuousOn z (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt z (z' s) s)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hA : |z a| ≤ A)
    (hbound : ∀ s ∈ Ioo a b, |z' s| ≤ K * |z s| + B) :
    ∀ t ∈ Icc a b, |z t| ≤ (A + B * (t - a)) * Real.exp (K * (t - a)) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · simpa using hA
  have hcb : ContinuousWithinAt (fun s => (|z s| + B * (t - s)) * Real.exp (K * (t - s)))
      (Ioo a t) a := by
    apply ContinuousWithinAt.mul
    · apply ContinuousWithinAt.add
      · exact ((hc a ⟨le_rfl, hat.le.trans ht.2⟩).mono (fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩)).abs
      · fun_prop
    · fun_prop
  have hle (s) (hs : s ∈ Ioo a t) : |z t| ≤ (|z s| + B * (t - s)) * Real.exp (K * (t - s)) := by
    have H := norm_le_gronwallBound_of_norm_deriv_right_le
      (hc.mono (Icc_subset_Icc hs.1.le ht.2))
      (fun r hr => (hd r ⟨hs.1.trans_le hr.1, hr.2.trans_le ht.2⟩).hasDerivWithinAt)
      (le_rfl : ‖z s‖ ≤ ‖z s‖)
      (fun r hr => by simpa only [Real.norm_eq_abs] using hbound r ⟨hs.1.trans_le hr.1, hr.2.trans_le ht.2⟩)
      t ⟨hs.2.le, le_rfl⟩
    exact (by simpa only [Real.norm_eq_abs] using H.trans (gronwallBound_le_affine_exp hK hB))
  have hcl : a ∈ closure (Ioo a t) := by rw [closure_Ioo hat.ne]; exact ⟨le_rfl, hat.le⟩
  have hlim := continuousWithinAt_const.closure_le hcl hcb hle
  exact hlim.trans (mul_le_mul_of_nonneg_right (add_le_add_left hA _) (Real.exp_pos _).le)

/-- Tracking uses actual time derivatives only in the open window. Interior retention
has a uniform threshold depending only on the constants, the time window and the buffer. -/
theorem free_front_ode_tracking_corridor (D : Domain1D) (R : FreeFrontPositionControlRole)
    {t₀ t₁ ε δ C₀ Cr Cg : ℝ} {LX Lg : ℝ≥0} {X X' V g k : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hX : ContinuousOn X (Icc t₀ t₁)) (hRef : ContinuousOn R.targetFrontPosition (Icc t₀ t₁))
    (hXd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt X (X' t) t)
    (hV : ∀ t ∈ Ioo t₀ t₁, HasDerivAt R.targetFrontPosition (V t) t)
    (hk : ∀ t ∈ Ioo t₀ t₁, G t (R.targetFrontPosition t) (k t) = V t)
    (hR : ∀ t ∈ Ioo t₀ t₁, |X' t - G t (X t) (g t)| ≤ Cr * ε)
    (h₀ : |X t₀ - R.targetFrontPosition t₀| ≤ C₀ * ε)
    (hg : ∀ t ∈ Ioo t₀ t₁, |g t - k t| ≤ Cg * ε)
    (hLX : ∀ t ∈ Ioo t₀ t₁, ∀ q, LipschitzWith LX (fun x => G t x q))
    (hLg : ∀ t ∈ Ioo t₀ t₁, ∀ x, LipschitzWith Lg (G t x)) :
    let C := Cr + (Lg : ℝ) * Cg
    let εstar := δ / (1 + max 0 (C₀ + C * (t₁ - t₀)) * Real.exp ((LX : ℝ) * (t₁ - t₀)))
    0 < εstar ∧ ∀ t ∈ Icc t₀ t₁,
      |X t - R.targetFrontPosition t| ≤ (C₀ + C * (t - t₀)) * Real.exp ((LX : ℝ) * (t - t₀)) * ε ∧
      (ε ≤ εstar → R.targetFrontPosition t ∈ Icc (D.a + 2 * δ) (D.b - 2 * δ) →
        X t ∈ Icc (D.a + δ) (D.b - δ)) := by
  dsimp only
  let C := Cr + (Lg : ℝ) * Cg
  let M := max 0 (C₀ + C * (t₁ - t₀)) * Real.exp ((LX : ℝ) * (t₁ - t₀))
  have hM : 0 ≤ M := mul_nonneg (le_max_left ..) (Real.exp_pos _).le
  have hden : 0 < 1 + M := by linarith
  refine ⟨div_pos hδ hden, fun t ht => ?_⟩
  have hC₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h₀) hε
  by_cases hwin : t₀ < t₁
  · have hs : (t₀ + t₁) / 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
    have hCr := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hR _ hs)) hε
    have hCg := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hg _ hs)) hε
    have hC : 0 ≤ C := add_nonneg hCr (mul_nonneg Lg.coe_nonneg hCg)
    have hbound (s) (hs : s ∈ Ioo t₀ t₁) : |X' s - V s| ≤
        (LX : ℝ) * |X s - R.targetFrontPosition s| + C * ε := by
      have hx := (hLX s hs (g s)).dist_le_mul (X s) (R.targetFrontPosition s)
      have hq := (hLg s hs (R.targetFrontPosition s)).dist_le_mul (g s) (k s)
      simp only [Real.dist_eq] at hx hq
      have hq' := hq.trans (mul_le_mul_of_nonneg_left (hg s hs) Lg.coe_nonneg)
      rw [hk s hs] at hq'
      rw [← sub_add_sub_cancel (X' s) (G s (X s) (g s)),
        ← sub_add_sub_cancel (G s (X s) (g s)) (G s (R.targetFrontPosition s) (g s))]
      refine (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _ |>.trans ?_)
      dsimp [C]
      linarith only [hR s hs, hx, hq']
    have H := abs_gronwall_from_interior (hX.sub hRef) (fun s hs => (hXd s hs).sub (hV s hs))
      LX.coe_nonneg (mul_nonneg hC hε.le) h₀ hbound t ht
    have heq : (C₀ * ε + C * ε * (t - t₀)) * Real.exp ((LX : ℝ) * (t - t₀)) =
        (C₀ + C * (t - t₀)) * Real.exp ((LX : ℝ) * (t - t₀)) * ε := by ring
    change |X t - R.targetFrontPosition t| ≤ _ at H
    rw [heq] at H
    refine ⟨H, fun he href => ?_⟩
    have hm : (C₀ + C * (t - t₀)) * Real.exp ((LX : ℝ) * (t - t₀)) ≤ M :=
      mul_le_mul ((add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hC) _).trans
        (le_max_right ..)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) LX.coe_nonneg))
        (Real.exp_pos _).le (le_max_left ..)
    have hh := H.trans ((mul_le_mul_of_nonneg_right hm hε.le).trans
      ((mul_le_mul_of_nonneg_right (show M ≤ 1 + M by linarith) hε.le).trans (by
        have he' : ε ≤ δ / (1 + M) := he
        exact mul_comm ε (1 + M) ▸ (le_div_iff₀ hden).mp he')))
    have hh' := abs_le.mp hh
    exact ⟨by linarith [href.1, hh'.1], by linarith [href.2, hh'.2]⟩
  · have htt : t = t₀ := le_antisymm (ht.2.trans (le_of_not_gt hwin)) ht.1
    have hb : t₁ = t₀ := le_antisymm (le_of_not_gt hwin) (ht.1.trans ht.2)
    subst t
    subst t₁
    simp only [sub_self, mul_zero, add_zero, Real.exp_zero, mul_one]
    refine ⟨h₀, fun he href => ?_⟩
    rw [max_eq_right hC₀] at he
    have hh := abs_le.mp (h₀.trans (show C₀ * ε ≤ δ by
      have hh := (le_div_iff₀ (show 0 < 1 + C₀ by linarith)).mp he
      nlinarith only [hh, hε]))
    exact ⟨by linarith [href.1, hh.1], by linarith [href.2, hh.2]⟩


end
end M6bSpecCtrl
