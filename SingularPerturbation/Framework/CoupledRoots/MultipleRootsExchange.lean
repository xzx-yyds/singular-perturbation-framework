/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.CoupledRoots.Core
import SingularPerturbation.Framework.CoupledRoots.CoupledSystems

/-! Multiple-root boundary layers and intersecting-root stability exchange.
The Dirichlet construction uses the screened barrier engine of this package. -/

set_option autoImplicit false
open Set Filter M7a1D
open scoped Topology Interval NNReal

namespace M8bCoupledRoots

/-! ### Sub-block 1A: Fractional-power scaling `ε ^ (k / m)` -/

noncomputable def fracPow (ε : ℝ) (k m : ℕ) : ℝ :=
  ε ^ ((k : ℝ) / (m : ℝ))

theorem fracPow_pos {ε : ℝ} (hε : 0 < ε) (k m : ℕ) :
    0 < fracPow ε k m :=
  Real.rpow_pos_of_pos hε _

theorem fracPow_mul_add {ε : ℝ} (hε : 0 < ε) {m : ℕ} (k1 k2 : ℕ) :
    fracPow ε k1 m * fracPow ε k2 m = fracPow ε (k1 + k2) m := by
  unfold fracPow
  rw [← Real.rpow_add hε, Nat.cast_add, add_div]

theorem fracPow_pow_m {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    (fracPow ε k m) ^ m = ε ^ k := by
  unfold fracPow
  rw [← Real.rpow_natCast (ε ^ ((k : ℝ) / (m : ℝ))) m, ← Real.rpow_mul hε.le]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [div_mul_cancel₀ (k : ℝ) hm0, Real.rpow_natCast]

theorem fracPow_le_of_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k1 k2 : ℕ} (hk : k1 ≤ k2)
    (m : ℕ) : fracPow ε k2 m ≤ fracPow ε k1 m := by
  unfold fracPow
  apply Real.rpow_le_rpow_of_exponent_ge hε hε1
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg m)

private theorem rpow_tendsto_zero_pos {p : ℝ} (hp : 0 < p) :
    ∀ δ > 0, ∃ ε0 > 0, ∀ ε ∈ Ioo (0 : ℝ) ε0, ε ^ p < δ := by
  intro δ hδ
  refine ⟨min 1 ((δ / 2) ^ (1 / p)), lt_min one_pos (Real.rpow_pos_of_pos (half_pos hδ) _), ?_⟩
  intro ε hε
  have hε0 : 0 < ε := hε.1
  have hε_lt : ε < (δ / 2) ^ (1 / p) := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have h1 : ε ^ p < ((δ / 2) ^ (1 / p)) ^ p :=
    Real.rpow_lt_rpow hε0.le hε_lt hp
  rw [← Real.rpow_mul (half_pos hδ).le, one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  linarith

theorem fracPow_tendsto_zero {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ δ > 0, ∃ ε0 > 0, ∀ ε ∈ Ioo (0 : ℝ) ε0, fracPow ε k m < δ := by
  have hp : 0 < (k : ℝ) / (m : ℝ) := by positivity
  simpa [fracPow] using rpow_tendsto_zero_pos hp

theorem fracPow_ratio_tendsto_zero {k1 k2 m : ℕ} (hk : k1 < k2) (hm : 1 ≤ m) :
    ∀ δ > 0, ∃ ε0 > 0, ∀ ε ∈ Ioo (0 : ℝ) ε0, fracPow ε k2 m / fracPow ε k1 m < δ := by
  intro δ hδ
  have hp : 0 < ((k2 : ℝ) - (k1 : ℝ)) / (m : ℝ) := by
    have hk' : (k1 : ℝ) < (k2 : ℝ) := Nat.cast_lt.mpr hk
    have hm' : (0 : ℝ) < (m : ℝ) := by positivity
    exact div_pos (sub_pos.mpr hk') hm'
  obtain ⟨ε0, hε0, hlt⟩ := rpow_tendsto_zero_pos hp δ hδ
  refine ⟨ε0, hε0, fun ε hε => ?_⟩
  have h_eq : fracPow ε k2 m / fracPow ε k1 m = ε ^ (((k2 : ℝ) - (k1 : ℝ)) / (m : ℝ)) := by
    unfold fracPow
    rw [← Real.rpow_sub hε.1, sub_div]
  rw [h_eq]
  exact hlt ε hε

/-! ### Private real-power helpers -/

private theorem rpow_le_rpow_of_nonpos_exp {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) :
    y ^ p ≤ x ^ p := by
  have hq : 0 ≤ -p := neg_nonneg.mpr hp
  have hpow : x ^ (-p) ≤ y ^ (-p) := Real.rpow_le_rpow hx.le hxy hq
  have hx_pos : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx (-p)
  rw [show p = -(-p) by ring, Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ hx_pos hpow

private theorem hasDerivWithinAt_rpow_comp {f : ℝ → ℝ} {f' x p : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f f' s x) (hfx : 0 < f x) :
    HasDerivWithinAt (fun t => (f t) ^ p) (p * (f x) ^ (p - 1) * f') s x := by
  convert hf.rpow_const (Or.inl hfx.ne') using 1
  ring

/-! ### Sub-block 1B: First-order power-law layer `W' = -h * W^m` (`m ≥ 2`) -/

noncomputable def powerLayer1 (w0 h : ℝ) (m : ℕ) (ξ : ℝ) : ℝ :=
  (w0 ^ (-((m - 1 : ℕ) : ℝ)) + ((m - 1 : ℕ) : ℝ) * h * ξ) ^ (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ))

private theorem m_sub_one_pos {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
  have : 1 ≤ m - 1 := by omega
  positivity

private theorem m_sub_one_cast {m : ℕ} (hm : 2 ≤ m) :
    ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

private theorem powerLayer1_base_pos {w0 h : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hw0 : 0 < w0) (hh : 0 < h) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 < w0 ^ (-((m - 1 : ℕ) : ℝ)) + ((m - 1 : ℕ) : ℝ) * h * ξ := by
  have hm1 : 0 < ((m - 1 : ℕ) : ℝ) := m_sub_one_pos hm
  have h1 : 0 < w0 ^ (-((m - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hw0 _
  have h2 : 0 ≤ ((m - 1 : ℕ) : ℝ) * h * ξ := by positivity
  linarith

theorem first_order_power_law_exact_ode {w0 h : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hw0 : 0 < w0) (hh : 0 < h) :
    powerLayer1 w0 h m 0 = w0 ∧
    (∀ ξ ≥ 0, 0 < powerLayer1 w0 h m ξ) ∧
    (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt (powerLayer1 w0 h m)
      (-h * (powerLayer1 w0 h m ξ) ^ m) (Ici 0) ξ) ∧
    (∃ c1 C1 C1' : ℝ, 0 < c1 ∧ 0 < C1 ∧ 0 < C1' ∧ ∀ ξ ≥ 0,
      c1 * (1 + ξ) ^ (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤ powerLayer1 w0 h m ξ ∧
      powerLayer1 w0 h m ξ ≤ C1 * (1 + ξ) ^ (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ∧
      |-h * (powerLayer1 w0 h m ξ) ^ m| ≤ C1' * (1 + ξ) ^ (-(m : ℝ) / ((m - 1 : ℕ) : ℝ))) := by
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := m_sub_one_pos hm
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := hm1.ne'
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := m_sub_one_cast hm
  have hzero : powerLayer1 w0 h m 0 = w0 := by
    unfold powerLayer1
    rw [mul_zero, add_zero, ← Real.rpow_mul hw0.le]
    rw [show -((m - 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) = 1 by field_simp [hm1_ne] ]
    exact Real.rpow_one w0
  have hpos : ∀ ξ ≥ 0, 0 < powerLayer1 w0 h m ξ := fun ξ hξ =>
    Real.rpow_pos_of_pos (powerLayer1_base_pos hm hw0 hh hξ) _
  have hderiv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt (powerLayer1 w0 h m)
      (-h * (powerLayer1 w0 h m ξ) ^ m) (Ici 0) ξ := by
    intro ξ hξ
    let A : ℝ := w0 ^ (-((m - 1 : ℕ) : ℝ))
    let B : ℝ := ((m - 1 : ℕ) : ℝ) * h
    have hbase : HasDerivWithinAt (fun t => A + B * t) B (Ici 0) ξ := by
      simpa using ((hasDerivWithinAt_id ξ (Ici 0)).const_mul B).const_add A
    have hBpos : 0 < A + B * ξ := powerLayer1_base_pos hm hw0 hh hξ
    have hd := hasDerivWithinAt_rpow_comp (p := -(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) hbase hBpos
    have hpow_m : (powerLayer1 w0 h m ξ) ^ m =
        (A + B * ξ) ^ (-(m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
      unfold powerLayer1
      change ((A + B * ξ) ^ (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ))) ^ m = _
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hBpos.le]
      congr 1
      ring
    have hexp : -(1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 = -(m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
      rw [hm1_eq]
      have : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm]
      field_simp [this]
      ring
    convert hd using 1
    · ext t; rfl
    · rw [hpow_m, hexp]
      dsimp [B]
      field_simp [hm1_ne]
  refine ⟨hzero, hpos, hderiv, ?_⟩
  let A : ℝ := w0 ^ (-((m - 1 : ℕ) : ℝ))
  let B : ℝ := ((m - 1 : ℕ) : ℝ) * h
  have hA : 0 < A := Real.rpow_pos_of_pos hw0 _
  have hB : 0 < B := mul_pos hm1 hh
  let lo := min A B
  let hi := max A B
  have hlo : 0 < lo := lt_min hA hB
  have hhi : 0 < hi := lt_max_of_lt_left hA
  let p : ℝ := -(1 : ℝ) / ((m - 1 : ℕ) : ℝ)
  have hp_nonpos : p ≤ 0 := by
    dsimp [p]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hm1.le
  let c1 : ℝ := hi ^ p
  let C1 : ℝ := lo ^ p
  let C1' : ℝ := h * C1 ^ m
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos hhi p
  have hC1 : 0 < C1 := Real.rpow_pos_of_pos hlo p
  have hC1' : 0 < C1' := mul_pos hh (pow_pos hC1 m)
  refine ⟨c1, C1, C1', hc1, hC1, hC1', fun ξ hξ => ?_⟩
  have h1ξ : 0 < 1 + ξ := by linarith
  have hlo_le : lo * (1 + ξ) ≤ A + B * ξ := by
    nlinarith [min_le_left A B, min_le_right A B]
  have hhi_ge : A + B * ξ ≤ hi * (1 + ξ) := by
    nlinarith [le_max_left A B, le_max_right A B]
  have hlower : c1 * (1 + ξ) ^ p ≤ (A + B * ξ) ^ p := by
    calc
      c1 * (1 + ξ) ^ p = hi ^ p * (1 + ξ) ^ p := rfl
      _ = (hi * (1 + ξ)) ^ p := (Real.mul_rpow hhi.le h1ξ.le).symm
      _ ≤ (A + B * ξ) ^ p :=
        rpow_le_rpow_of_nonpos_exp (powerLayer1_base_pos hm hw0 hh hξ) hhi_ge hp_nonpos
  have hupper : (A + B * ξ) ^ p ≤ C1 * (1 + ξ) ^ p := by
    calc
      (A + B * ξ) ^ p ≤ (lo * (1 + ξ)) ^ p :=
        rpow_le_rpow_of_nonpos_exp (mul_pos hlo h1ξ) hlo_le hp_nonpos
      _ = lo ^ p * (1 + ξ) ^ p := Real.mul_rpow hlo.le h1ξ.le
      _ = C1 * (1 + ξ) ^ p := rfl
  have hlayer_pos : 0 < powerLayer1 w0 h m ξ := hpos ξ hξ
  have hpow_bound : |-h * (powerLayer1 w0 h m ξ) ^ m| ≤ C1' * (1 + ξ) ^ (-(m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
    rw [abs_of_nonpos (by nlinarith [pow_pos hlayer_pos m])]
    have hpow_m : (powerLayer1 w0 h m ξ) ^ m ≤ (C1 * (1 + ξ) ^ p) ^ m :=
      pow_le_pow_left₀ hlayer_pos.le hupper m
    have hexp_m : ((1 + ξ) ^ p) ^ m = (1 + ξ) ^ (-(m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul h1ξ.le]
      congr 1
      dsimp [p]
      ring
    calc
      -(-h * (powerLayer1 w0 h m ξ) ^ m) = h * (powerLayer1 w0 h m ξ) ^ m := by ring
      _ ≤ h * (C1 * (1 + ξ) ^ p) ^ m := mul_le_mul_of_nonneg_left hpow_m hh.le
      _ = C1' * (1 + ξ) ^ (-(m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
        rw [mul_pow, hexp_m]
        dsimp [C1']
        ring
  exact ⟨hlower, hupper, hpow_bound⟩

theorem first_order_power_law_comparison_decay {h : ℝ} {m : ℕ} {W W' : ℝ → ℝ}
    (hm : 2 ≤ m) (hh : 0 < h)
    (hWpos : ∀ ξ ≥ 0, 0 < W ξ)
    (hWderiv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' ξ) (Ici 0) ξ ∧ W' ξ ≤ -h * (W ξ) ^ m) :
    ∀ ξ ≥ 0, W ξ ≤ powerLayer1 (W 0) h m ξ := by
  have hm1 : 0 < ((m - 1 : ℕ) : ℝ) := m_sub_one_pos hm
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := m_sub_one_cast hm
  let F : ℝ → ℝ := fun ξ => (W ξ) ^ (-((m - 1 : ℕ) : ℝ)) - ((m - 1 : ℕ) : ℝ) * h * ξ
  let F' : ℝ → ℝ := fun ξ =>
    -((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * W' ξ - ((m - 1 : ℕ) : ℝ) * h
  have hF_deriv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt F (F' ξ) (Ici 0) ξ := by
    intro ξ hξ
    have hpow := hasDerivWithinAt_rpow_comp (p := -((m - 1 : ℕ) : ℝ)) (hWderiv ξ hξ).1 (hWpos ξ hξ)
    have hexp : -((m - 1 : ℕ) : ℝ) - 1 = -(m : ℝ) := by rw [hm1_eq]; ring
    rw [hexp] at hpow
    have hlin : HasDerivWithinAt (fun t : ℝ => ((m - 1 : ℕ) : ℝ) * h * t)
        (((m - 1 : ℕ) : ℝ) * h) (Ici 0) ξ := by
      simpa using (hasDerivWithinAt_id ξ (Ici 0)).const_mul (((m - 1 : ℕ) : ℝ) * h)
    exact hpow.sub hlin
  have hF_cont : ContinuousOn F (Ici 0) := fun ξ hξ => (hF_deriv ξ hξ).continuousWithinAt
  have hF_nonneg : ∀ ξ ∈ interior (Ici (0 : ℝ)), 0 ≤ F' ξ := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := interior_subset hξ
    have hWξ : 0 < W ξ := hWpos ξ hξ0
    have hineq : W' ξ ≤ -h * (W ξ) ^ m := (hWderiv ξ hξ0).2
    have hpos_prod : 0 ≤ ((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * (-h * (W ξ) ^ m - W' ξ) :=
      mul_nonneg (mul_nonneg hm1.le (Real.rpow_pos_of_pos hWξ _).le) (sub_nonneg.mpr hineq)
    have hcancel : (W ξ) ^ (-(m : ℝ)) * (W ξ) ^ m = 1 := by
      rw [← Real.rpow_natCast (W ξ) m, ← Real.rpow_add hWξ, neg_add_cancel, Real.rpow_zero]
    have heq : F' ξ = ((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * (-h * (W ξ) ^ m - W' ξ) := by
      dsimp [F']
      calc
        -((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * W' ξ - ((m - 1 : ℕ) : ℝ) * h
          = -((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * W' ξ -
              ((m - 1 : ℕ) : ℝ) * h * ((W ξ) ^ (-(m : ℝ)) * (W ξ) ^ m) := by rw [hcancel, mul_one]
        _ = ((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * (-h * (W ξ) ^ m - W' ξ) := by ring
    linarith
  have hF_mono : MonotoneOn F (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hF_cont
      (fun ξ hξ => (hF_deriv ξ (interior_subset hξ)).mono interior_subset) hF_nonneg
  intro ξ hξ
  have hle : F 0 ≤ F ξ := hF_mono (mem_Ici.mpr le_rfl) hξ hξ
  have hbase_le : (W 0) ^ (-((m - 1 : ℕ) : ℝ)) + ((m - 1 : ℕ) : ℝ) * h * ξ ≤
      (W ξ) ^ (-((m - 1 : ℕ) : ℝ)) := by
    dsimp [F] at hle
    linarith
  have hBpos : 0 < (W 0) ^ (-((m - 1 : ℕ) : ℝ)) + ((m - 1 : ℕ) : ℝ) * h * ξ :=
    powerLayer1_base_pos hm (hWpos 0 le_rfl) hh hξ
  have hp_nonpos : -(1 : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hm1.le
  have hpow_le := rpow_le_rpow_of_nonpos_exp hBpos hbase_le hp_nonpos
  have hW_id : ((W ξ) ^ (-((m - 1 : ℕ) : ℝ))) ^ (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) = W ξ := by
    rw [← Real.rpow_mul (hWpos ξ hξ).le]
    rw [show -((m - 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) = 1 by field_simp [hm1.ne'] ]
    exact Real.rpow_one (W ξ)
  rw [hW_id] at hpow_le
  exact hpow_le

theorem first_order_power_law_lower_bound {H : ℝ} {m : ℕ} {W W' : ℝ → ℝ}
    (hm : 2 ≤ m)
    (hWpos : ∀ ξ ≥ 0, 0 < W ξ)
    (hWderiv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' ξ) (Ici 0) ξ ∧ -H * (W ξ) ^ m ≤ W' ξ) :
    ∀ ξ ≥ 0, powerLayer1 (W 0) H m ξ ≤ W ξ := by
  have hm1 : 0 < ((m - 1 : ℕ) : ℝ) := m_sub_one_pos hm
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := m_sub_one_cast hm
  let F : ℝ → ℝ := fun ξ => (W ξ) ^ (-((m - 1 : ℕ) : ℝ)) - ((m - 1 : ℕ) : ℝ) * H * ξ
  let F' : ℝ → ℝ := fun ξ =>
    -((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * W' ξ - ((m - 1 : ℕ) : ℝ) * H
  have hF_deriv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt F (F' ξ) (Ici 0) ξ := by
    intro ξ hξ
    have hpow := hasDerivWithinAt_rpow_comp (p := -((m - 1 : ℕ) : ℝ)) (hWderiv ξ hξ).1 (hWpos ξ hξ)
    have hexp : -((m - 1 : ℕ) : ℝ) - 1 = -(m : ℝ) := by rw [hm1_eq]; ring
    rw [hexp] at hpow
    have hlin : HasDerivWithinAt (fun t : ℝ => ((m - 1 : ℕ) : ℝ) * H * t)
        (((m - 1 : ℕ) : ℝ) * H) (Ici 0) ξ := by
      simpa using (hasDerivWithinAt_id ξ (Ici 0)).const_mul (((m - 1 : ℕ) : ℝ) * H)
    exact hpow.sub hlin
  have hF_cont : ContinuousOn F (Ici 0) := fun ξ hξ => (hF_deriv ξ hξ).continuousWithinAt
  have hF_nonpos : ∀ ξ ∈ interior (Ici (0 : ℝ)), F' ξ ≤ 0 := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := interior_subset hξ
    have hWξ : 0 < W ξ := hWpos ξ hξ0
    have hineq : -H * (W ξ) ^ m ≤ W' ξ := (hWderiv ξ hξ0).2
    have hpos_prod : 0 ≤ ((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * (W' ξ - (-H * (W ξ) ^ m)) :=
      mul_nonneg (mul_nonneg hm1.le (Real.rpow_pos_of_pos hWξ _).le) (sub_nonneg.mpr hineq)
    have hcancel : (W ξ) ^ (-(m : ℝ)) * (W ξ) ^ m = 1 := by
      rw [← Real.rpow_natCast (W ξ) m, ← Real.rpow_add hWξ, neg_add_cancel, Real.rpow_zero]
    have heq : F' ξ = -(((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * (W' ξ - (-H * (W ξ) ^ m))) := by
      dsimp [F']
      calc
        -((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * W' ξ - ((m - 1 : ℕ) : ℝ) * H
          = -((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * W' ξ -
              ((m - 1 : ℕ) : ℝ) * H * ((W ξ) ^ (-(m : ℝ)) * (W ξ) ^ m) := by rw [hcancel, mul_one]
        _ = -(((m - 1 : ℕ) : ℝ) * (W ξ) ^ (-(m : ℝ)) * (W' ξ - (-H * (W ξ) ^ m))) := by ring
    linarith
  have hF_anti : AntitoneOn F (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hF_cont
      (fun ξ hξ => (hF_deriv ξ (interior_subset hξ)).mono interior_subset) hF_nonpos
  intro ξ hξ
  have hle : F ξ ≤ F 0 := hF_anti (mem_Ici.mpr le_rfl) hξ hξ
  have hbase_le : (W ξ) ^ (-((m - 1 : ℕ) : ℝ)) ≤
      (W 0) ^ (-((m - 1 : ℕ) : ℝ)) + ((m - 1 : ℕ) : ℝ) * H * ξ := by
    dsimp [F] at hle
    linarith
  have hW_pow_pos : 0 < (W ξ) ^ (-((m - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (hWpos ξ hξ) _
  have hp_nonpos : -(1 : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hm1.le
  have hpow_le := rpow_le_rpow_of_nonpos_exp hW_pow_pos hbase_le hp_nonpos
  have hW_id : ((W ξ) ^ (-((m - 1 : ℕ) : ℝ))) ^ (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) = W ξ := by
    rw [← Real.rpow_mul (hWpos ξ hξ).le]
    rw [show -((m - 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((m - 1 : ℕ) : ℝ)) = 1 by field_simp [hm1.ne'] ]
    exact Real.rpow_one (W ξ)
  rw [hW_id] at hpow_le
  exact hpow_le

/-! ### Sub-block 1C: Second-order power-law layer `W'' = h * W^m` (`m ≥ 2`) -/

noncomputable def powerLayer2Kappa (h : ℝ) (m : ℕ) : ℝ :=
  (((m - 1 : ℕ) : ℝ) / 2) * Real.sqrt (2 * h / ((m + 1 : ℕ) : ℝ))

noncomputable def powerLayer2 (w0 h : ℝ) (m : ℕ) (ξ : ℝ) : ℝ :=
  (w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2)) + powerLayer2Kappa h m * ξ) ^
    (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ))

private theorem powerLayer2Kappa_pos {h : ℝ} {m : ℕ} (hm : 2 ≤ m) (hh : 0 < h) :
    0 < powerLayer2Kappa h m := by
  unfold powerLayer2Kappa
  have hm1 : 0 < ((m - 1 : ℕ) : ℝ) := m_sub_one_pos hm
  have hm_plus : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  exact mul_pos (half_pos hm1) (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hh) hm_plus))

private theorem powerLayer2_base_pos {w0 h : ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hw0 : 0 < w0) (hh : 0 < h) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 < w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2)) + powerLayer2Kappa h m * ξ := by
  have h1 : 0 < w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2)) := Real.rpow_pos_of_pos hw0 _
  have h2 : 0 ≤ powerLayer2Kappa h m * ξ := mul_nonneg (powerLayer2Kappa_pos hm hh).le hξ
  linarith

theorem second_order_power_law_exact_ode {w0 h : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hw0 : 0 < w0) (hh : 0 < h) :
    powerLayer2 w0 h m 0 = w0 ∧
    (∀ ξ ≥ 0, 0 < powerLayer2 w0 h m ξ) ∧
    (∃ W2' : ℝ → ℝ,
      (∀ ξ ∈ Ici (0 : ℝ),
        HasDerivWithinAt (powerLayer2 w0 h m) (W2' ξ) (Ici 0) ξ ∧
        HasDerivWithinAt W2' (h * (powerLayer2 w0 h m ξ) ^ m) (Ici 0) ξ) ∧
      (∀ ξ ≥ 0, (W2' ξ) ^ 2 = (2 * h / ((m + 1 : ℕ) : ℝ)) * (powerLayer2 w0 h m ξ) ^ (m + 1)) ∧
      (∃ c2 C2 C2' C2'' : ℝ, 0 < c2 ∧ 0 < C2 ∧ 0 < C2' ∧ 0 < C2'' ∧ ∀ ξ ≥ 0,
        c2 * (1 + ξ) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤ powerLayer2 w0 h m ξ ∧
        powerLayer2 w0 h m ξ ≤ C2 * (1 + ξ) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) ∧
        |W2' ξ| ≤ C2' * (1 + ξ) ^ (-((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ∧
        |h * (powerLayer2 w0 h m ξ) ^ m| ≤ C2'' * (1 + ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)))) := by
  have hm1 : 0 < ((m - 1 : ℕ) : ℝ) := m_sub_one_pos hm
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := hm1.ne'
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := m_sub_one_cast hm
  have hm_plus : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm_plus_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm_plus.ne'
  have hm_plus_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  let A : ℝ := w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2))
  let kap : ℝ := powerLayer2Kappa h m
  let s : ℝ := Real.sqrt (2 * h / ((m + 1 : ℕ) : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hh) hm_plus)
  have hs_sq : s ^ 2 = 2 * h / ((m + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (div_pos (mul_pos two_pos hh) hm_plus).le
  have hkap_eq : kap = (((m - 1 : ℕ) : ℝ) / 2) * s := rfl
  have hzero : powerLayer2 w0 h m 0 = w0 := by
    unfold powerLayer2
    rw [mul_zero, add_zero, ← Real.rpow_mul hw0.le]
    rw [show -(((m - 1 : ℕ) : ℝ) / 2) * (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) = 1 by field_simp [hm1_ne] ]
    exact Real.rpow_one w0
  have hpos : ∀ ξ ≥ 0, 0 < powerLayer2 w0 h m ξ := fun ξ hξ =>
    Real.rpow_pos_of_pos (powerLayer2_base_pos hm hw0 hh hξ) _
  let W2' : ℝ → ℝ := fun ξ =>
    -s * (A + kap * ξ) ^ (-((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))
  refine ⟨hzero, hpos, W2', ?_, ?_, ?_⟩
  · intro ξ hξ
    have hBpos : 0 < A + kap * ξ := powerLayer2_base_pos hm hw0 hh hξ
    have hbase : HasDerivWithinAt (fun t => A + kap * t) kap (Ici 0) ξ := by
      simpa using ((hasDerivWithinAt_id ξ (Ici 0)).const_mul kap).const_add A
    have hd1 : HasDerivWithinAt (powerLayer2 w0 h m) (W2' ξ) (Ici 0) ξ := by
      have hd := hasDerivWithinAt_rpow_comp (p := -(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) hbase hBpos
      have hexp1 : -(2 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 =
          -((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
        rw [hm1_eq, hm_plus_eq]
        have : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm]
        field_simp [this]
        ring
      convert hd using 1
      · ext t; rfl
      · rw [hexp1]
        dsimp [W2']
        rw [hkap_eq]
        field_simp [hm1_ne]
    have hd2 : HasDerivWithinAt W2' (h * (powerLayer2 w0 h m ξ) ^ m) (Ici 0) ξ := by
      have hd := (hasDerivWithinAt_rpow_comp
        (p := -((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) hbase hBpos).const_mul (-s)
      convert hd using 1
      have hexp2 : -((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 =
          -(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ) := by
        rw [hm1_eq, hm_plus_eq]
        have : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm]
        field_simp [this]
        ring
      have hpow_m : (powerLayer2 w0 h m ξ) ^ m =
          (A + kap * ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
        unfold powerLayer2
        change ((A + kap * ξ) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ))) ^ m = _
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hBpos.le]
        congr 1
        ring
      rw [hexp2, hpow_m]
      calc
        h * (A + kap * ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ))
          = ((m + 1 : ℕ) : ℝ) / 2 * (2 * h / ((m + 1 : ℕ) : ℝ)) *
              (A + kap * ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
            field_simp [hm_plus_ne]
        _ = ((m + 1 : ℕ) : ℝ) / 2 * s ^ 2 *
              (A + kap * ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by rw [hs_sq]
        _ = -s * (-((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) *
              (A + kap * ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) * kap) := by
            rw [hkap_eq]
            field_simp [hm1_ne]
    exact ⟨hd1, hd2⟩
  · intro ξ hξ
    have hBpos : 0 < A + kap * ξ := powerLayer2_base_pos hm hw0 hh hξ
    have hpow1 : (W2' ξ) ^ 2 = s ^ 2 * (A + kap * ξ) ^ (-(2 * ((m + 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
      dsimp [W2']
      rw [mul_pow, neg_sq]
      rw [← Real.rpow_natCast ((A + kap * ξ) ^ (-((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))) 2]
      rw [← Real.rpow_mul hBpos.le]
      congr 2
      push_cast
      ring
    have hpow2 : (powerLayer2 w0 h m ξ) ^ (m + 1) =
        (A + kap * ξ) ^ (-(2 * ((m + 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
      unfold powerLayer2
      change ((A + kap * ξ) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ))) ^ (m + 1) = _
      rw [← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul hBpos.le]
      congr 1
      ring
    rw [hpow1, hpow2, hs_sq]
  · have hA : 0 < A := Real.rpow_pos_of_pos hw0 _
    have hkap : 0 < kap := powerLayer2Kappa_pos hm hh
    let lo := min A kap
    let hi := max A kap
    have hlo : 0 < lo := lt_min hA hkap
    have hhi : 0 < hi := lt_max_of_lt_left hA
    let p : ℝ := -(2 : ℝ) / ((m - 1 : ℕ) : ℝ)
    let q : ℝ := -((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)
    have hp_nonpos : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hm1.le
    have hq_nonpos : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm1.le
    let c2 : ℝ := hi ^ p
    let C2 : ℝ := lo ^ p
    let C2' : ℝ := s * lo ^ q
    let C2'' : ℝ := h * C2 ^ m
    refine ⟨c2, C2, C2', C2'', Real.rpow_pos_of_pos hhi p, Real.rpow_pos_of_pos hlo p,
      mul_pos hs_pos (Real.rpow_pos_of_pos hlo q), mul_pos hh (pow_pos (Real.rpow_pos_of_pos hlo p) m),
      fun ξ hξ => ?_⟩
    have h1ξ : 0 < 1 + ξ := by linarith
    have hBpos : 0 < A + kap * ξ := powerLayer2_base_pos hm hw0 hh hξ
    have hlo_le : lo * (1 + ξ) ≤ A + kap * ξ := by
      nlinarith [min_le_left A kap, min_le_right A kap]
    have hhi_ge : A + kap * ξ ≤ hi * (1 + ξ) := by
      nlinarith [le_max_left A kap, le_max_right A kap]
    have hlower : c2 * (1 + ξ) ^ p ≤ powerLayer2 w0 h m ξ := by
      calc
        c2 * (1 + ξ) ^ p = hi ^ p * (1 + ξ) ^ p := rfl
        _ = (hi * (1 + ξ)) ^ p := (Real.mul_rpow hhi.le h1ξ.le).symm
        _ ≤ (A + kap * ξ) ^ p := rpow_le_rpow_of_nonpos_exp hBpos hhi_ge hp_nonpos
    have hupper : powerLayer2 w0 h m ξ ≤ C2 * (1 + ξ) ^ p := by
      calc
        (A + kap * ξ) ^ p ≤ (lo * (1 + ξ)) ^ p :=
          rpow_le_rpow_of_nonpos_exp (mul_pos hlo h1ξ) hlo_le hp_nonpos
        _ = lo ^ p * (1 + ξ) ^ p := Real.mul_rpow hlo.le h1ξ.le
        _ = C2 * (1 + ξ) ^ p := rfl
    have hderiv_bound : |W2' ξ| ≤ C2' * (1 + ξ) ^ q := by
      have hpos_q : 0 < (A + kap * ξ) ^ q := Real.rpow_pos_of_pos hBpos q
      have hq_le : (A + kap * ξ) ^ q ≤ lo ^ q * (1 + ξ) ^ q := by
        calc
          (A + kap * ξ) ^ q ≤ (lo * (1 + ξ)) ^ q :=
            rpow_le_rpow_of_nonpos_exp (mul_pos hlo h1ξ) hlo_le hq_nonpos
          _ = lo ^ q * (1 + ξ) ^ q := Real.mul_rpow hlo.le h1ξ.le
      have habs : |W2' ξ| = s * (A + kap * ξ) ^ q := by
        dsimp [W2']
        rw [abs_mul, abs_neg, abs_of_pos hs_pos, abs_of_pos hpos_q]
      rw [habs]
      calc
        s * (A + kap * ξ) ^ q ≤ s * (lo ^ q * (1 + ξ) ^ q) :=
          mul_le_mul_of_nonneg_left hq_le hs_pos.le
        _ = C2' * (1 + ξ) ^ q := by dsimp [C2']; ring
    have h2_bound : |h * (powerLayer2 w0 h m ξ) ^ m| ≤
        C2'' * (1 + ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
      have hlayer_pos : 0 < powerLayer2 w0 h m ξ := hpos ξ hξ
      rw [abs_of_pos (mul_pos hh (pow_pos hlayer_pos m))]
      have hpow_m : (powerLayer2 w0 h m ξ) ^ m ≤ (C2 * (1 + ξ) ^ p) ^ m :=
        pow_le_pow_left₀ hlayer_pos.le hupper m
      have hexp_m : ((1 + ξ) ^ p) ^ m = (1 + ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul h1ξ.le]
        congr 1
        dsimp [p]
        ring
      calc
        h * (powerLayer2 w0 h m ξ) ^ m ≤ h * (C2 * (1 + ξ) ^ p) ^ m :=
          mul_le_mul_of_nonneg_left hpow_m hh.le
        _ = C2'' * (1 + ξ) ^ (-(2 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
          rw [mul_pow, hexp_m]
          dsimp [C2'']
          ring
    exact ⟨hlower, hupper, hderiv_bound, h2_bound⟩

theorem second_order_power_law_comparison_decay {h : ℝ} {m : ℕ} {W W' W'' : ℝ → ℝ}
    (hm : 2 ≤ m) (hh : 0 < h)
    (hW_pos : ∀ ξ ≥ 0, 0 < W ξ)
    (hW_lim : Tendsto W atTop (𝓝 0))
    (hWderiv : ∀ ξ ∈ Ici (0 : ℝ),
      HasDerivWithinAt W (W' ξ) (Ici 0) ξ ∧
      HasDerivWithinAt W' (W'' ξ) (Ici 0) ξ ∧
      h * (W ξ) ^ m ≤ W'' ξ) :
    ∀ ξ ≥ 0, W ξ ≤ powerLayer2 (W 0) h m ξ := by
  have hWc : ContinuousOn W (Ici 0) := fun x hx => (hWderiv x hx).1.continuousWithinAt
  have hW'c : ContinuousOn W' (Ici 0) := fun x hx => (hWderiv x hx).2.1.continuousWithinAt
  have hmW : MonotoneOn W' (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hW'c
    · have hdiff : DifferentiableOn ℝ W' (Ici 0) := fun x hx =>
        (hWderiv x hx).2.1.differentiableWithinAt
      exact hdiff.mono interior_subset
    intro x hx
    rw [interior_Ici] at hx
    have hp : 0 < x := hx
    have H := ((hWderiv x hp.le).2.1.hasDerivAt (Ici_mem_nhds hp)).deriv
    rw [H]
    exact (mul_nonneg hh.le (pow_nonneg (hW_pos x hp.le).le _)).trans (hWderiv x hp.le).2.2
  have hsec (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
      W' x ≤ (W y - W x) / (y - x) ∧ (W y - W x) / (y - x) ≤ W' y := by
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope W W' hxy
      (hWc.mono fun _ h => hx.trans h.1) (fun z hz =>
        ((hWderiv z (hx.trans hz.1.le)).1.hasDerivAt (Ici_mem_nhds (hx.trans_lt hz.1))))
    rw [← he]
    exact ⟨hmW hx (hx.trans hz.1.le) hz.1.le, hmW (hx.trans hz.1.le) (hx.trans hxy.le) hz.2.le⟩
  have hs₁ : Tendsto (fun x => W x - W (x - 1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    simpa only [sub_zero, Function.comp_apply] using hW_lim.sub (hW_lim.comp ht)
  have hs₂ : Tendsto (fun x => W (x + 1) - W x) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id
    simpa only [sub_zero, Function.comp_apply] using (hW_lim.comp ht).sub hW_lim
  have hW'_lim : Tendsto W' atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs₁ hs₂
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have H := (hsec (x - 1) x (by linarith) (by linarith)).2
      rwa [show x - (x - 1) = 1 by ring, div_one] at H
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have H := (hsec x (x + 1) hx (by linarith)).1
      rwa [show x + 1 - x = 1 by ring, div_one] at H
  have hWpos : ∀ ξ ≥ 0, 0 < W ξ ∧ W' ξ ≤ 0 := by
    intro ξ hξ
    exact ⟨hW_pos ξ hξ, ge_of_tendsto hW'_lim
      ((eventually_ge_atTop ξ).mono fun y hy => hmW hξ (hξ.trans hy) hy)⟩
  have hm1 : 0 < ((m - 1 : ℕ) : ℝ) := m_sub_one_pos hm
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := m_sub_one_cast hm
  have hm_plus : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  let c : ℝ := 2 * h / ((m + 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := div_pos (mul_pos two_pos hh) hm_plus
  -- Step 1: Energy E(ξ) = (W'(ξ))^2 - (2h/(m+1)) * (W(ξ))^(m+1) is antitone on [0, ∞) and tends to 0.
  let E : ℝ → ℝ := fun ξ => (W' ξ) ^ 2 - c * (W ξ) ^ (m + 1)
  let E' : ℝ → ℝ := fun ξ => 2 * W' ξ * (W'' ξ - h * (W ξ) ^ m)
  have hE_deriv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt E (E' ξ) (Ici 0) ξ := by
    intro ξ hξ
    have h1 := ((hWderiv ξ hξ).2.1.pow 2)
    have h2 := (((hWderiv ξ hξ).1.pow (m + 1)).const_mul c)
    convert h1.sub h2 using 1
    dsimp [E', c]
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  have hE_cont : ContinuousOn E (Ici 0) := fun ξ hξ => (hE_deriv ξ hξ).continuousWithinAt
  have hE_nonpos : ∀ ξ ∈ interior (Ici (0 : ℝ)), E' ξ ≤ 0 := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := interior_subset hξ
    have hWp : W' ξ ≤ 0 := (hWpos ξ hξ0).2
    have hW2 : 0 ≤ W'' ξ - h * (W ξ) ^ m := sub_nonneg.mpr (hWderiv ξ hξ0).2.2
    dsimp [E']
    nlinarith
  have hE_anti : AntitoneOn E (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hE_cont
      (fun ξ hξ => (hE_deriv ξ (interior_subset hξ)).mono interior_subset) hE_nonpos
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun ξ => (W' ξ) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hW'_lim.pow 2
    have h2 : Tendsto (fun ξ => c * (W ξ) ^ (m + 1)) atTop (𝓝 (c * (0 : ℝ) ^ (m + 1))) :=
      tendsto_const_nhds.mul (hW_lim.pow (m + 1))
    simpa [E, zero_pow (Nat.succ_ne_zero m)] using h1.sub h2
  have hE_nonneg : ∀ ξ ≥ 0, 0 ≤ E ξ := by
    intro ξ hξ
    have hle : ∀ᶠ R in atTop, E R ≤ E ξ := by
      filter_upwards [eventually_ge_atTop ξ] with R hR
      exact hE_anti hξ (hξ.trans hR) hR
    exact le_of_tendsto hE_lim hle
  -- Step 2: From E(ξ) ≥ 0 and W'(ξ) ≤ 0, deduce W'(ξ) ≤ -√(2h/(m+1)) * W(ξ)^((m+1)/2).
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
  have hW'_bound : ∀ ξ ≥ 0, W' ξ ≤ -s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
    intro ξ hξ
    have hWξ : 0 < W ξ := (hWpos ξ hξ).1
    have hWp : W' ξ ≤ 0 := (hWpos ξ hξ).2
    have hEξ : c * (W ξ) ^ (m + 1) ≤ (W' ξ) ^ 2 := by
      have := hE_nonneg ξ hξ
      dsimp [E] at this
      linarith
    have hsq_rhs : (s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2)) ^ 2 = c * (W ξ) ^ (m + 1) := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hWξ.le]
      have hexp : (((m + 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have habs_le : s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) ≤ -W' ξ := by
      have hpos_lhs : 0 ≤ s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
        mul_nonneg hs_pos.le (Real.rpow_pos_of_pos hWξ _).le
      have hsq : (s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2)) ^ 2 ≤ (-W' ξ) ^ 2 := by
        rw [hsq_rhs, neg_sq]; exact hEξ
      exact le_of_sq_le_sq hsq (neg_nonneg.mpr hWp)
    linarith
  -- Step 3: G(ξ) = W(ξ)^(-(m-1)/2) - κ * ξ is monotone on [0, ∞).
  let kap : ℝ := powerLayer2Kappa h m
  have hkap_eq : kap = (((m - 1 : ℕ) : ℝ) / 2) * s := rfl
  let G : ℝ → ℝ := fun ξ => (W ξ) ^ (-(((m - 1 : ℕ) : ℝ) / 2)) - kap * ξ
  let G' : ℝ → ℝ := fun ξ =>
    -(((m - 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * W' ξ - kap
  have hG_deriv : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt G (G' ξ) (Ici 0) ξ := by
    intro ξ hξ
    have hpow := hasDerivWithinAt_rpow_comp (p := -(((m - 1 : ℕ) : ℝ) / 2))
      (hWderiv ξ hξ).1 (hWpos ξ hξ).1
    have hexp : -(((m - 1 : ℕ) : ℝ) / 2) - 1 = -((m + 1 : ℕ) : ℝ) / 2 := by
      rw [hm1_eq, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by simp]; ring
    rw [hexp] at hpow
    have hlin : HasDerivWithinAt (fun t : ℝ => kap * t) kap (Ici 0) ξ := by
      simpa using (hasDerivWithinAt_id ξ (Ici 0)).const_mul kap
    exact hpow.sub hlin
  have hG_cont : ContinuousOn G (Ici 0) := fun ξ hξ => (hG_deriv ξ hξ).continuousWithinAt
  have hG_nonneg : ∀ ξ ∈ interior (Ici (0 : ℝ)), 0 ≤ G' ξ := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := interior_subset hξ
    have hWξ : 0 < W ξ := (hWpos ξ hξ0).1
    have hWp : W' ξ ≤ -s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) := hW'_bound ξ hξ0
    have hcancel : (W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hWξ, show -((m + 1 : ℕ) : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have hpos_diff : 0 ≤ (((m - 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
        (-s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) - W' ξ) :=
      mul_nonneg (mul_nonneg (half_pos hm1).le (Real.rpow_pos_of_pos hWξ _).le)
        (sub_nonneg.mpr hWp)
    have heq : G' ξ = (((m - 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
        (-s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) - W' ξ) := by
      dsimp [G']
      rw [hkap_eq]
      calc
        -(((m - 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * W' ξ -
            (((m - 1 : ℕ) : ℝ) / 2) * s
          = -(((m - 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * W' ξ -
              (((m - 1 : ℕ) : ℝ) / 2) * s *
                ((W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
            rw [hcancel, mul_one]
        _ = (((m - 1 : ℕ) : ℝ) / 2) * (W ξ) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
              (-s * (W ξ) ^ (((m + 1 : ℕ) : ℝ) / 2) - W' ξ) := by ring
    linarith
  have hG_mono : MonotoneOn G (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hG_cont
      (fun ξ hξ => (hG_deriv ξ (interior_subset hξ)).mono interior_subset) hG_nonneg
  intro ξ hξ
  have hle : G 0 ≤ G ξ := hG_mono (mem_Ici.mpr le_rfl) hξ hξ
  have hbase_le : (W 0) ^ (-(((m - 1 : ℕ) : ℝ) / 2)) + kap * ξ ≤
      (W ξ) ^ (-(((m - 1 : ℕ) : ℝ) / 2)) := by
    dsimp [G] at hle
    linarith
  have hBpos : 0 < (W 0) ^ (-(((m - 1 : ℕ) : ℝ) / 2)) + kap * ξ :=
    powerLayer2_base_pos hm (hWpos 0 le_rfl).1 hh hξ
  have hp_nonpos : -(2 : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hm1.le
  have hpow_le := rpow_le_rpow_of_nonpos_exp hBpos hbase_le hp_nonpos
  have hW_id : ((W ξ) ^ (-(((m - 1 : ℕ) : ℝ) / 2))) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) = W ξ := by
    rw [← Real.rpow_mul (hWpos ξ hξ).1.le]
    rw [show -(((m - 1 : ℕ) : ℝ) / 2) * (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) = 1 by field_simp [hm1.ne'] ]
    exact Real.rpow_one (W ξ)
  rw [hW_id] at hpow_le
  exact hpow_le

private theorem exp_beats_inv_pow {A C c p : ℝ} (hA : 0 < A) (hC : 0 < C) (hc : 0 < c) :
    ∃ ξ0 ≥ 0, ∀ ξ ≥ ξ0, C * Real.exp (-c * ξ) < A * (1 + ξ) ^ (-p) := by
  obtain ⟨N, hN⟩ := exists_nat_gt p
  let M : ℝ := (C / A) * (2 : ℝ) ^ N * (((N + 1).factorial : ℝ) / c ^ (N + 1))
  let ξ0 : ℝ := max 1 (M + 1)
  have hξ0 : 1 ≤ ξ0 := le_max_left _ _
  refine ⟨ξ0, by linarith, fun ξ hξ => ?_⟩
  have hξ1 : 1 ≤ ξ := hξ0.trans hξ
  have hξ_pos : 0 < ξ := by linarith
  have h1ξ_pos : 0 < 1 + ξ := by linarith
  have hpow_le : (1 + ξ) ^ p ≤ (1 + ξ) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ξ) hN.le
  have h1ξ_le : 1 + ξ ≤ 2 * ξ := by linarith
  have hpowN : (1 + ξ) ^ (N : ℝ) ≤ (2 * ξ) ^ N := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ h1ξ_pos.le h1ξ_le N
  have hexp_ge : (c * ξ) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp (c * ξ) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hξ_pos.le) (N + 2)
    have hmem : N + 1 ∈ Finset.range (N + 2) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun i => (c * ξ) ^ i / ↑i.factorial)
      (fun i _ => div_nonneg (pow_nonneg (mul_nonneg hc.le hξ_pos.le) i) (Nat.cast_nonneg _))
      hmem
    exact hsingle.trans hsum
  have hM_lt : M < ξ := by
    have h1 : M < M + 1 := by linarith
    exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) hξ)
  have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
  have hcN_pos : 0 < c ^ (N + 1) := pow_pos hc (N + 1)
  have hstep1 : (C / A) * (2 : ℝ) ^ N * ξ ^ N <
      (c * ξ) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    have hmul : M * (c ^ (N + 1) / ((N + 1).factorial : ℝ) * ξ ^ N) <
        ξ * (c ^ (N + 1) / ((N + 1).factorial : ℝ) * ξ ^ N) :=
      mul_lt_mul_of_pos_right hM_lt (mul_pos (div_pos hcN_pos hfac_pos) (pow_pos hξ_pos N))
    have hL : M * (c ^ (N + 1) / ((N + 1).factorial : ℝ) * ξ ^ N) =
        (C / A) * (2 : ℝ) ^ N * ξ ^ N := by
      dsimp [M]
      field_simp [hfac_pos.ne', hcN_pos.ne']
    have hR : ξ * (c ^ (N + 1) / ((N + 1).factorial : ℝ) * ξ ^ N) =
        (c * ξ) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      rw [mul_pow, pow_succ]
      ring
    linarith
  have hstep2 : (C / A) * (1 + ξ) ^ p < Real.exp (c * ξ) := by
    calc
      (C / A) * (1 + ξ) ^ p ≤ (C / A) * (1 + ξ) ^ (N : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le (div_pos hC hA).le
      _ ≤ (C / A) * (2 * ξ) ^ N := mul_le_mul_of_nonneg_left hpowN (div_pos hC hA).le
      _ = (C / A) * (2 : ℝ) ^ N * ξ ^ N := by rw [mul_pow]; ring
      _ < (c * ξ) ^ (N + 1) / ((N + 1).factorial : ℝ) := hstep1
      _ ≤ Real.exp (c * ξ) := hexp_ge
  have hstep3 : C < A * (1 + ξ) ^ (-p) * Real.exp (c * ξ) := by
    have h1 := mul_lt_mul_of_pos_left hstep2 (mul_pos hA (Real.rpow_pos_of_pos h1ξ_pos (-p)))
    have hcancel : (1 + ξ) ^ (-p) * (1 + ξ) ^ p = 1 := by
      rw [← Real.rpow_add h1ξ_pos, neg_add_cancel, Real.rpow_zero]
    have hL : A * (1 + ξ) ^ (-p) * ((C / A) * (1 + ξ) ^ p) = C := by
      calc
        A * (1 + ξ) ^ (-p) * ((C / A) * (1 + ξ) ^ p)
          = (A * (C / A)) * ((1 + ξ) ^ (-p) * (1 + ξ) ^ p) := by ring
        _ = C * 1 := by rw [mul_div_cancel₀ _ hA.ne', hcancel]
        _ = C := mul_one C
    linarith
  rw [show -c * ξ = -(c * ξ) by ring, Real.exp_neg]
  calc
    C * (Real.exp (c * ξ))⁻¹ < (A * (1 + ξ) ^ (-p) * Real.exp (c * ξ)) * (Real.exp (c * ξ))⁻¹ :=
      mul_lt_mul_of_pos_right hstep3 (inv_pos.mpr (Real.exp_pos _))
    _ = A * (1 + ξ) ^ (-p) := by
      rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

private theorem power_law_eventual_strict {w0 h : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hw0 : 0 < w0) (hh : 0 < h) :
    ∀ C > 0, ∀ c > 0, ∃ ξ0 ≥ 0, ∀ ξ ≥ ξ0,
      C * Real.exp (-c * ξ) < powerLayer2 w0 h m ξ ∧
      C * Real.exp (-c * ξ) < powerLayer1 w0 h m ξ := by
  intro C hC c hc
  obtain ⟨_, _, _, c1, _, _, hc1, _, _, h1_bound⟩ := first_order_power_law_exact_ode hm hw0 hh
  obtain ⟨_, _, _, _, _, c2, _, _, _, hc2, _, _, _, h2_bound⟩ :=
    second_order_power_law_exact_ode hm hw0 hh
  obtain ⟨ξ1, hξ1_nn, hξ1⟩ :=
    exp_beats_inv_pow (p := (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) hc1 hC hc
  obtain ⟨ξ2, hξ2_nn, hξ2⟩ :=
    exp_beats_inv_pow (p := (2 : ℝ) / ((m - 1 : ℕ) : ℝ)) hc2 hC hc
  refine ⟨max ξ1 ξ2, le_max_of_le_left hξ1_nn, fun ξ hξ => ?_⟩
  have hξ_ge1 : ξ1 ≤ ξ := (le_max_left _ _).trans hξ
  have hξ_ge2 : ξ2 ≤ ξ := (le_max_right _ _).trans hξ
  have hξ_nn : 0 ≤ ξ := hξ1_nn.trans hξ_ge1
  have hlt1 : C * Real.exp (-c * ξ) < powerLayer1 w0 h m ξ := by
    have ha := hξ1 ξ hξ_ge1
    have hb := (h1_bound ξ hξ_nn).1
    rw [show -(1 : ℝ) / ((m - 1 : ℕ) : ℝ) = -((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) by ring] at hb
    linarith
  have hlt2 : C * Real.exp (-c * ξ) < powerLayer2 w0 h m ξ := by
    have ha := hξ2 ξ hξ_ge2
    have hb := (h2_bound ξ hξ_nn).1
    rw [show -(2 : ℝ) / ((m - 1 : ℕ) : ℝ) = -((2 : ℝ) / ((m - 1 : ℕ) : ℝ)) by ring] at hb
    linarith
  exact ⟨hlt2, hlt1⟩

/-! ### Sub-block 1D: Critical mismatch partition -/

theorem critical_mismatch_exponent_partition {m : ℕ} (hm : 2 ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) :
    let crit : ℝ := 1 / (m : ℝ)
    let innerExp : ℝ := 1 - ((m - 1 : ℕ) : ℝ) * γ / 2
    let outerExp : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
    (γ < crit → 0 < outerExp ∧ outerExp < innerExp ∧ innerExp ≤ 1) ∧
    (γ = crit → innerExp = outerExp) ∧
    (1 / (m : ℝ) < 2 / ((m - 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := m_sub_one_cast hm
  have hm_plus_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨fun hlt => ?_, fun heq => ?_, ?_⟩
  · refine ⟨by positivity, ?_, ?_⟩
    · rw [hm1_eq, hm_plus_eq]
      have hprod : ((m : ℝ) - 1) * γ < ((m : ℝ) - 1) * (1 / (m : ℝ)) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have hdiv : ((m : ℝ) - 1) * (1 / (m : ℝ)) / 2 = 1 - ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']
        ring
      linarith
    · have : 0 ≤ ((m - 1 : ℕ) : ℝ) * γ / 2 := by positivity
      linarith
  · rw [heq, hm1_eq, hm_plus_eq]
    field_simp [hm_pos.ne']
    ring
  · rw [hm1_eq]
    rw [div_lt_div_iff₀ hm_pos (by linarith)]
    linarith

/-- Neither layer admits a global exponential majorant of any strictly positive rate. -/
theorem power_law_slower_than_exp {w0 h γ : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hw0 : 0 < w0) (hh : 0 < h) (hγ : 0 < γ) :
    (¬ ∃ C : ℝ, ∀ ξ ≥ 0, powerLayer1 w0 h m ξ ≤ C * Real.exp (-γ * ξ)) ∧
    (¬ ∃ C : ℝ, ∀ ξ ≥ 0, powerLayer2 w0 h m ξ ≤ C * Real.exp (-γ * ξ)) := by
  constructor <;> rintro ⟨C, hC⟩ <;>
    obtain ⟨t, ht, h⟩ := power_law_eventual_strict hm hw0 hh (max C 1)
      (zero_lt_one.trans_le (le_max_right C 1)) γ hγ
  · exact (not_lt_of_ge ((hC t ht).trans (mul_le_mul_of_nonneg_right
      (le_max_left C 1) (Real.exp_pos _).le))) (h t le_rfl).2
  · exact (not_lt_of_ge ((hC t ht).trans (mul_le_mul_of_nonneg_right
      (le_max_left C 1) (Real.exp_pos _).le))) (h t le_rfl).1

private theorem second_deriv_nonpos_at_interior_max {w w' : ℝ → ℝ} {a b x0 d : ℝ}
    (hx0 : x0 ∈ Ioo a b)
    (hmax : ∀ x ∈ Icc a b, w x ≤ w x0)
    (hw1 : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hw2 : HasDerivAt w' d x0) : d ≤ 0 := by
  by_contra hd_pos
  push Not at hd_pos
  have hlocal : IsLocalMax w x0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Icc_mem_nhds hx0.1 hx0.2] with x hx
    exact hmax x hx
  have hw'0 : w' x0 = 0 := hlocal.hasDerivAt_eq_zero (hw1 x0 hx0)
  have hslope : Tendsto (slope w' x0) (𝓝[≠] x0) (𝓝 d) := hw2.tendsto_slope
  have hpos_ev : ∀ᶠ x in 𝓝[≠] x0, 0 < slope w' x0 x :=
    hslope (Ioi_mem_nhds hd_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hpos_ev
  let δ' := min (δ / 2) ((b - x0) / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hx0.2))
  have hx0_δ'_lt_b : x0 + δ' < b := by
    have : δ' ≤ (b - x0) / 2 := min_le_right _ _
    linarith [hx0.2]
  have hsub : Icc x0 (x0 + δ') ⊆ Ioo a b := fun x hx =>
    ⟨lt_of_lt_of_le hx0.1 hx.1, lt_of_le_of_lt hx.2 hx0_δ'_lt_b⟩
  have hcont : ContinuousOn w (Icc x0 (x0 + δ')) := fun x hx =>
    (hw1 x (hsub hx)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ w (Ioo x0 (x0 + δ')) := fun x hx =>
    (hw1 x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope w (by linarith : x0 < x0 + δ') hcont hdiff
  have hc_mem : c ∈ Metric.ball x0 δ ∩ ({x0}ᶜ : Set ℝ) := by
    refine ⟨?_, ne_of_gt hc.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have : δ' ≤ δ / 2 := min_le_left _ _
    linarith [hc.2]
  have hslope_c : 0 < slope w' x0 c := hδ hc_mem
  rw [slope_def_field, hw'0, sub_zero] at hslope_c
  have hw'_c : 0 < w' c := by
    have hcx0 : 0 < c - x0 := sub_pos.mpr hc.1
    calc
      0 < (w' c / (c - x0)) * (c - x0) := mul_pos hslope_c hcx0
      _ = w' c := div_mul_cancel₀ _ hcx0.ne'
  have hc_in : c ∈ Ioo a b := hsub ⟨hc.1.le, hc.2.le⟩
  rw [(hw1 c hc_in).deriv] at hMVT
  have hw_gt : w x0 < w (x0 + δ') := by
    have hmul : 0 < w' c * (x0 + δ' - x0) := mul_pos hw'_c (by linarith)
    have : w' c * (x0 + δ' - x0) = w (x0 + δ') - w x0 := by
      rw [hMVT, div_mul_cancel₀ _ (by linarith : x0 + δ' - x0 ≠ 0)]
    linarith
  have h_end_le : w (x0 + δ') ≤ w x0 :=
    hmax (x0 + δ') ⟨(hx0.1.trans (by linarith)).le, hx0_δ'_lt_b.le⟩
  linarith

private theorem elliptic_1d_dirichlet_comparison
    {a b : ℝ} (hab : a < b) (f : ℝ → ℝ → ℝ) (P : ℝ → ℝ → Prop)
    (hmono : ∀ x ∈ Icc a b, ∀ y1 y2, P x y1 → P x y2 → y1 ≤ y2 → f x y1 ≤ f x y2)
    {u u' u'' v v' v'' : ℝ → ℝ}
    (hPu : ∀ x ∈ Icc a b, P x (u x)) (hPv : ∀ x ∈ Icc a b, P x (v x))
    (huC : ContinuousOn u (Icc a b)) (hvC : ContinuousOn v (Icc a b))
    (hu1 : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Ioo a b, HasDerivAt u' (u'' x) x)
    (hv1 : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hv2 : ∀ x ∈ Ioo a b, HasDerivAt v' (v'' x) x)
    (hdiff : ∀ x ∈ Ioo a b, v'' x - f x (v x) ≤ u'' x - f x (u x))
    (ha : u a ≤ v a) (hb : u b ≤ v b) :
    ∀ x ∈ Icc a b, u x ≤ v x := by
  by_contra hfail
  push Not at hfail
  obtain ⟨x1, hx1, hgt1⟩ := hfail
  let gap : ℝ := u x1 - v x1
  have hgap : 0 < gap := sub_pos.mpr hgt1
  let Mψ : ℝ := (b - a) ^ 2 + 1
  have hMψ : 0 < Mψ := by positivity
  let η : ℝ := gap / (2 * Mψ)
  have hη : 0 < η := div_pos hgap (by positivity)
  let ψ : ℝ → ℝ := fun x => (x - a) ^ 2 + 1
  let w : ℝ → ℝ := fun x => (u x - v x) + η * ψ x
  let w' : ℝ → ℝ := fun x => (u' x - v' x) + η * (2 * (x - a))
  let w'' : ℝ → ℝ := fun x => (u'' x - v'' x) + 2 * η
  have hwC : ContinuousOn w (Icc a b) :=
    (huC.sub hvC).add (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const))
  have hnonempty : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn hnonempty hwC
  have hmax_all : ∀ x ∈ Icc a b, w x ≤ w x0 := fun x hx => hmax hx
  have hψ_bound : ∀ x ∈ Icc a b, ψ x ≤ Mψ := by
    intro x hx
    have h0 : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have h1 : x - a ≤ b - a := sub_le_sub_right hx.2 a
    have hsq : (x - a) ^ 2 ≤ (b - a) ^ 2 := pow_le_pow_left₀ h0 h1 2
    dsimp [ψ, Mψ]
    linarith
  have hψ_pos : ∀ x, 0 < ψ x := fun x => by dsimp [ψ]; positivity
  have hw_x1 : gap < w x1 := by
    have : 0 < η * ψ x1 := mul_pos hη (hψ_pos x1)
    dsimp [w, gap]
    linarith
  have hw_x0_gt : gap < w x0 := lt_of_lt_of_le hw_x1 (hmax_all x1 hx1)
  have hηMψ_lt : η * Mψ < gap := by
    dsimp [η]
    rw [show gap / (2 * Mψ) * Mψ = gap / 2 by field_simp [hMψ.ne'] ]
    linarith
  have hx0_ne_a : x0 ≠ a := by
    intro h
    have hwa : w a ≤ η * Mψ := by
      have hψa : ψ a ≤ Mψ := hψ_bound a (left_mem_Icc.mpr hab.le)
      have hmul : η * ψ a ≤ η * Mψ := mul_le_mul_of_nonneg_left hψa hη.le
      dsimp [w]
      linarith
    rw [h] at hw_x0_gt
    linarith
  have hx0_ne_b : x0 ≠ b := by
    intro h
    have hwb : w b ≤ η * Mψ := by
      have hψb : ψ b ≤ Mψ := hψ_bound b (right_mem_Icc.mpr hab.le)
      have hmul : η * ψ b ≤ η * Mψ := mul_le_mul_of_nonneg_left hψb hη.le
      dsimp [w]
      linarith
    rw [h] at hw_x0_gt
    linarith
  have hx0_int : x0 ∈ Ioo a b := ⟨lt_of_le_of_ne hx0.1 (Ne.symm hx0_ne_a),
    lt_of_le_of_ne hx0.2 hx0_ne_b⟩
  have hu_gt_v : v x0 < u x0 := by
    have hψ0 : η * ψ x0 ≤ η * Mψ := mul_le_mul_of_nonneg_left (hψ_bound x0 hx0) hη.le
    dsimp [w] at hw_x0_gt
    linarith
  have hf_le : f x0 (v x0) ≤ f x0 (u x0) :=
    hmono x0 hx0 (v x0) (u x0) (hPv x0 hx0) (hPu x0 hx0) hu_gt_v.le
  have hw''_pos : 0 < w'' x0 := by
    have hdiff0 := hdiff x0 hx0_int
    dsimp [w'']
    linarith
  have hw1 : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x := by
    intro x hx
    have hψ1 : HasDerivAt ψ (2 * (x - a)) x := by
      have h1 := ((hasDerivAt_id' x).sub_const a).pow 2
      have h2 := h1.add_const 1
      exact h2.congr_deriv (by simp)
    exact ((hu1 x hx).sub (hv1 x hx)).add (hψ1.const_mul η)
  have hw2 : HasDerivAt w' (w'' x0) x0 := by
    have hψ2 : HasDerivAt (fun x : ℝ => η * (2 * (x - a))) (2 * η) x0 := by
      have h1 := (((hasDerivAt_id' x0).sub_const a).const_mul 2).const_mul η
      exact h1.congr_deriv (by ring)
    exact ((hu2 x0 hx0_int).sub (hv2 x0 hx0_int)).add hψ2
  have hw''_nonpos := second_deriv_nonpos_at_interior_max hx0_int hmax_all hw1 hw2
  linarith

/-- Translate derivative functions and unscaled obstacle inequalities to the screened
Dirichlet engine. Only the core engine constructs a solution. -/
private theorem solveBetween
    {a b μ A B L : ℝ} (hab : a < b) (hμ : 0 < μ)
    (f : ℝ → ℝ → ℝ)
    (α α' α'' β β' β'' : ℝ → ℝ)
    (hαβ : ∀ x ∈ Icc a b, α x ≤ β x)
    (hαw : ∀ x ∈ Icc a b, HasDerivWithinAt α (α' x) (Icc a b) x)
    (hβw : ∀ x ∈ Icc a b, HasDerivWithinAt β (β' x) (Icc a b) x)
    (hα2 : ∀ x ∈ Ioo a b, HasDerivAt α' (α'' x) x)
    (hβ2 : ∀ x ∈ Ioo a b, HasDerivAt β' (β'' x) x)
    (hA : α a ≤ A ∧ A ≤ β a) (hB : α b ≤ B ∧ B ≤ β b)
    (hα_sub : ∀ x ∈ Ioo a b, f x (α x) ≤ μ ^ 2 * α'' x)
    (hβ_sup : ∀ x ∈ Ioo a b, μ ^ 2 * β'' x ≤ f x (β x))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ Icc a b, ∀ y1 y2, α x ≤ y1 → y1 ≤ y2 → y2 ≤ β x → f x y1 ≤ f x y2)
    (hL : 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y1 y2,
      α x ≤ y1 → y1 ≤ β x → α x ≤ y2 → y2 ≤ β x → |f x y1 - f x y2| ≤ L * |y1 - y2|) :
    ∃ u u' : ℝ → ℝ,
      ContinuousOn u (Icc a b) ∧ u a = A ∧ u b = B ∧
      (∀ x ∈ Icc a b, α x ≤ u x ∧ u x ≤ β x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x ∧
        HasDerivWithinAt u' (f x (u x) / μ ^ 2) (Icc a b) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt u (u' x) x ∧ HasDerivAt u' (f x (u x) / μ ^ 2) x) := by
  let D : Domain1D := ⟨a, b, hab⟩
  let JA : SpaceJet2On D α := ⟨α', α'', fun x hx =>
    ⟨(hαw x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2), hα2 x hx⟩,
    hαw a ⟨le_rfl, hab.le⟩, hαw b ⟨hab.le, le_rfl⟩⟩
  let JB : SpaceJet2On D β := ⟨β', β'', fun x hx =>
    ⟨(hβw x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2), hβ2 x hx⟩,
    hβw a ⟨le_rfl, hab.le⟩, hβw b ⟨hab.le, le_rfl⟩⟩
  have hs : ∀ x ∈ D.closed, MonotoneOn (fun y => (L + 1) * y - f x y) (Icc (α x) (β x)) := by
    intro x hx y hy z hz hle
    have H := hL.2 x hx z y hz.1 hz.2 hy.1 hy.2
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at H
    have H' := (le_abs_self (f x z - f x y)).trans H
    dsimp
    linarith
  obtain ⟨u, ⟨J, ha, hb, heq⟩, ht, _⟩ :=
    elliptic_1d_monotone_barrier_exists_unique (sq_pos_of_pos hμ) (by linarith [hL.1] : 0 < L + 1)
      JA JB hαβ hA hB (fun x hx => by dsimp [JA]; linarith [hα_sub x hx])
      (fun x hx => by dsimp [JB]; linarith [hβ_sup x hx]) hf_cont hs
      (fun x hx _ hy _ hz hle => hmono x (Ioo_subset_Icc_self hx) _ _ hy.1 hle hz.2)
  have hi : EqOn J.fxx (fun x => f x (u x) / μ ^ 2) (Ioo a b) := by
    intro x hx
    apply (eq_div_iff (pow_ne_zero _ hμ.ne')).mpr
    linarith [heq x hx]
  have hf : ContinuousOn (fun x => f x (u x) / μ ^ 2) (Icc a b) :=
    (hf_cont.comp (continuousOn_id.prodMk J.continuousOn) (fun x hx => ⟨hx, ht x hx⟩)).div_const _
  have hj : ContinuousOn J.fxx (Icc a b) := J.continuous_fxx
  have he := hi.of_subset_closure hj hf Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])
  exact ⟨u, J.fx, J.continuousOn, ha, hb, ht,
    fun x hx => ⟨J.deriv x hx, (J.deriv2 x hx).congr_deriv (he hx)⟩,
    fun x hx => ⟨(J.toSpaceJet2On.interior_deriv x hx).1,
      (J.toSpaceJet2On.interior_deriv x hx).2.congr_deriv (hi hx)⟩⟩

private theorem add_three_pow_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) :
    a ^ m + b ^ m + c ^ m ≤ (a + b + c) ^ m := by
  have add_two : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ m + y ^ m ≤ (x + y) ^ m := by
    intro x y hx hy
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk1 : x ^ k + y ^ k ≤ (x + y) ^ k := ih
      have hxy : 0 ≤ x + y := add_nonneg hx hy
      have hxk : 0 ≤ x ^ k := pow_nonneg hx k
      have hyk : 0 ≤ y ^ k := pow_nonneg hy k
      calc
        x ^ (k + 1) + y ^ (k + 1) = x * x ^ k + y * y ^ k := by rw [pow_succ', pow_succ']
        _ ≤ (x + y) * x ^ k + (x + y) * y ^ k := by nlinarith
        _ = (x + y) * (x ^ k + y ^ k) := by ring
        _ ≤ (x + y) * (x + y) ^ k := mul_le_mul_of_nonneg_left hk1 hxy
        _ = (x + y) ^ (k + 1) := (pow_succ' (x + y) k).symm
  have h1 := add_two a b ha hb
  have h2 := add_two (a + b) c (add_nonneg ha hb) hc
  linarith

private theorem pow_sub_pow_ge {M a : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    M ^ (m - 1) * (M - a) ≤ M ^ m - a ^ m := by
  have hM : 0 ≤ M := ha.trans haM
  have hsub : 0 ≤ M - a := sub_nonneg.mpr haM
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hdiff : M ^ (k + 1) - a ^ (k + 1) = M * (M ^ k - a ^ k) + a ^ k * (M - a) := by
      rw [pow_succ', pow_succ']
      ring
    have hak : 0 ≤ a ^ k * (M - a) := mul_nonneg (pow_nonneg ha k) hsub
    have hMmul : M * (M ^ (k - 1) * (M - a)) ≤ M * (M ^ k - a ^ k) :=
      mul_le_mul_of_nonneg_left ih hM
    have hpow_eq : M * M ^ (k - 1) = M ^ k := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    rw [Nat.add_sub_cancel, hdiff]
    calc
      M ^ k * (M - a) = (M * M ^ (k - 1)) * (M - a) := by rw [hpow_eq]
      _ = M * (M ^ (k - 1) * (M - a)) := by ring
      _ ≤ M * (M ^ k - a ^ k) := hMmul
      _ ≤ M * (M ^ k - a ^ k) + a ^ k * (M - a) := le_add_of_nonneg_right hak

private theorem cosh_ratio_exp_bound {a b lam δ x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Icc (a + δ) (b - δ)) :
    Real.cosh (lam * (x - (a + b) / 2)) / Real.cosh (lam * (b - a) / 2) ≤ 2 * Real.exp (-lam * δ) := by
  have habs : |x - (a + b) / 2| ≤ (b - a) / 2 - δ :=
    abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcos_num : Real.cosh (lam * (x - (a + b) / 2)) ≤ Real.exp (lam * ((b - a) / 2 - δ)) := by
    have hle_abs : lam * |x - (a + b) / 2| ≤ lam * ((b - a) / 2 - δ) :=
      mul_le_mul_of_nonneg_left habs hlam.le
    calc
      Real.cosh (lam * (x - (a + b) / 2)) = Real.cosh |lam * (x - (a + b) / 2)| := (Real.cosh_abs _).symm
      _ = (Real.exp |lam * (x - (a + b) / 2)| + Real.exp (-|lam * (x - (a + b) / 2)|)) / 2 := Real.cosh_eq _
      _ ≤ (Real.exp |lam * (x - (a + b) / 2)| + Real.exp |lam * (x - (a + b) / 2)|) / 2 := by
        have : Real.exp (-|lam * (x - (a + b) / 2)|) ≤ Real.exp |lam * (x - (a + b) / 2)| :=
          Real.exp_le_exp.mpr (by linarith [abs_nonneg (lam * (x - (a + b) / 2))])
        linarith
      _ = Real.exp |lam * (x - (a + b) / 2)| := by ring
      _ = Real.exp (lam * |x - (a + b) / 2|) := by rw [abs_mul, abs_of_pos hlam]
      _ ≤ Real.exp (lam * ((b - a) / 2 - δ)) := Real.exp_le_exp.mpr hle_abs
  have hcos_den : Real.exp (lam * (b - a) / 2) / 2 ≤ Real.cosh (lam * (b - a) / 2) := by
    rw [Real.cosh_eq]
    have : 0 ≤ Real.exp (-(lam * (b - a) / 2)) := (Real.exp_pos _).le
    linarith
  calc
    Real.cosh (lam * (x - (a + b) / 2)) / Real.cosh (lam * (b - a) / 2)
      ≤ Real.exp (lam * ((b - a) / 2 - δ)) / (Real.exp (lam * (b - a) / 2) / 2) :=
        div_le_div₀ (Real.exp_pos _).le hcos_num (by positivity) hcos_den
    _ = 2 * (Real.exp (lam * ((b - a) / 2 - δ)) * (Real.exp (lam * (b - a) / 2))⁻¹) := by ring
    _ = 2 * Real.exp (lam * ((b - a) / 2 - δ) - lam * (b - a) / 2) := by
        rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    _ = 2 * Real.exp (-lam * δ) := by congr 2; ring

private theorem cosh_profile_derivs {a b u0 lam : ℝ} (hab : a < b) (hlam : 0 < lam) :
    let α : ℝ → ℝ := fun x => u0 * (1 - Real.cosh (lam * (x - (a + b) / 2)) / Real.cosh (lam * (b - a) / 2))
    let α' : ℝ → ℝ := fun x => -u0 * (lam / Real.cosh (lam * (b - a) / 2)) * Real.sinh (lam * (x - (a + b) / 2))
    let α'' : ℝ → ℝ := fun x => -u0 * (lam ^ 2 / Real.cosh (lam * (b - a) / 2)) * Real.cosh (lam * (x - (a + b) / 2))
    ContinuousOn α (Icc a b) ∧
    (0 ≤ u0 → ∀ x ∈ Icc a b, 0 ≤ α x ∧ α x ≤ u0) ∧
    α a = 0 ∧ α b = 0 ∧
    (∀ x, HasDerivAt α (α' x) x ∧ HasDerivAt α' (α'' x) x) := by
  intro α α' α''
  have hc_pos : 0 < Real.cosh (lam * (b - a) / 2) := Real.cosh_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul (continuousOn_const.sub
      ((Real.continuous_cosh.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn.div_const _))
  · intro hu0 x hx
    have hcos_ge1 : 1 ≤ Real.cosh (lam * (x - (a + b) / 2)) := Real.one_le_cosh _
    have hcos_le : Real.cosh (lam * (x - (a + b) / 2)) ≤ Real.cosh (lam * (b - a) / 2) := by
      rw [Real.cosh_le_cosh, abs_of_pos (div_pos (mul_pos hlam (sub_pos.mpr hab)) two_pos), abs_mul, abs_of_pos hlam]
      have habs : |x - (a + b) / 2| ≤ (b - a) / 2 := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      nlinarith
    have hdiv_ge0 : 0 ≤ Real.cosh (lam * (x - (a + b) / 2)) / Real.cosh (lam * (b - a) / 2) :=
      div_nonneg (Real.cosh_pos _).le hc_pos.le
    have hdiv_le1 : Real.cosh (lam * (x - (a + b) / 2)) / Real.cosh (lam * (b - a) / 2) ≤ 1 :=
      div_le_one_of_le₀ hcos_le hc_pos.le
    dsimp [α]
    constructor
    · exact mul_nonneg hu0 (sub_nonneg.mpr hdiv_le1)
    · calc
        u0 * (1 - Real.cosh (lam * (x - (a + b) / 2)) / Real.cosh (lam * (b - a) / 2)) ≤ u0 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hu0
        _ = u0 := mul_one u0
  · dsimp [α]
    rw [show lam * (a - (a + b) / 2) = -(lam * (b - a) / 2) by ring, Real.cosh_neg, div_self hc_pos.ne',
      sub_self, mul_zero]
  · dsimp [α]
    rw [show lam * (b - (a + b) / 2) = lam * (b - a) / 2 by ring, div_self hc_pos.ne', sub_self, mul_zero]
  · intro x
    have h1 : HasDerivAt (fun t => Real.cosh (lam * (t - (a + b) / 2)))
        (lam * Real.sinh (lam * (x - (a + b) / 2))) x := by
      have hlin := ((hasDerivAt_id' x).sub_const ((a + b) / 2)).const_mul lam
      exact hlin.cosh.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => Real.sinh (lam * (t - (a + b) / 2)))
        (lam * Real.cosh (lam * (x - (a + b) / 2))) x := by
      have hlin := ((hasDerivAt_id' x).sub_const ((a + b) / 2)).const_mul lam
      exact hlin.sinh.congr_deriv (by ring)
    constructor
    · convert ((hasDerivAt_const x (1 : ℝ)).sub (h1.div_const (Real.cosh (lam * (b - a) / 2)))).const_mul u0 using 1
      dsimp [α']; ring
    · convert (h2.const_mul (-u0 * (lam / Real.cosh (lam * (b - a) / 2)))) using 1
      dsimp [α'']; ring

private theorem double_layer2_derivs {a b w0 h M ε : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hw0 : 0 < w0) (hh : 0 < h) (hε : 0 < ε) :
    let W := powerLayer2 w0 h m
    let β : ℝ → ℝ := fun x => M + W ((x - a) / ε) + W ((b - x) / ε)
    ContinuousOn β (Icc a b) ∧
    (∃ W2' : ℝ → ℝ,
      (∀ ξ ∈ Ici (0 : ℝ),
        HasDerivWithinAt W (W2' ξ) (Ici 0) ξ ∧
        HasDerivWithinAt W2' (h * (W ξ) ^ m) (Ici 0) ξ) ∧
      let β' : ℝ → ℝ := fun x => (1 / ε) * W2' ((x - a) / ε) - (1 / ε) * W2' ((b - x) / ε)
      let β'' : ℝ → ℝ := fun x =>
        (1 / ε ^ 2) * (h * (W ((x - a) / ε)) ^ m) + (1 / ε ^ 2) * (h * (W ((b - x) / ε)) ^ m)
      (∀ x ∈ Icc a b, HasDerivWithinAt β (β' x) (Icc a b) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt β (β' x) x ∧ HasDerivAt β' (β'' x) x)) := by
  intro W β
  obtain ⟨_, _, W2', hW2_deriv, _, _⟩ := second_order_power_law_exact_ode hm hw0 hh
  have hW_cont : ContinuousOn W (Ici 0) :=
    fun ξ hξ => (hW2_deriv ξ hξ).1.continuousWithinAt
  have hβC : ContinuousOn β (Icc a b) := by
    have hL_cont : ContinuousOn (fun x => W ((x - a) / ε)) (Icc a b) :=
      hW_cont.comp ((continuousOn_id.sub continuousOn_const).div_const ε) (fun x hx => div_nonneg (sub_nonneg.mpr hx.1) hε.le)
    have hR_cont : ContinuousOn (fun x => W ((b - x) / ε)) (Icc a b) :=
      hW_cont.comp ((continuousOn_const.sub continuousOn_id).div_const ε)
        (fun x hx => div_nonneg (sub_nonneg.mpr hx.2) hε.le)
    exact (continuousOn_const.add hL_cont).add hR_cont
  refine ⟨hβC, W2', hW2_deriv, ?_, fun x hx => ?_⟩
  · intro x hx
    have hl (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ (t - a) / ε :=
      div_nonneg (sub_nonneg.mpr ht.1) hε.le
    have hr (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ (b - t) / ε :=
      div_nonneg (sub_nonneg.mpr ht.2) hε.le
    have Hl := ((hasDerivAt_id x).sub_const a).div_const ε
    have Hr := ((hasDerivAt_id x).const_sub b).div_const ε
    have H₁ := (hW2_deriv _ (hl x hx)).1.comp x Hl.hasDerivWithinAt hl
    have H₂ := (hW2_deriv _ (hr x hx)).1.comp x Hr.hasDerivWithinAt hr
    convert (((hasDerivAt_const x M).hasDerivWithinAt.add H₁).add H₂) using 1
    · rfl
    · simp [div_eq_mul_inv]; ring
  have hW_open : ∀ ξ, 0 < ξ → HasDerivAt W (W2' ξ) ξ ∧ HasDerivAt W2' (h * (W ξ) ^ m) ξ := by
    intro ξ hξ
    have hw := hW2_deriv ξ hξ.le
    have hnhds := Ici_mem_nhds hξ
    exact ⟨hw.1.hasDerivAt hnhds, hw.2.hasDerivAt hnhds⟩
  have hL_arg : HasDerivAt (fun t : ℝ => (t - a) / ε) (1 / ε) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const ε
  have hR_arg : HasDerivAt (fun t : ℝ => (b - t) / ε) (-1 / ε) x := by
    simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).div_const ε
  have hL1 := (hW_open ((x - a) / ε) (div_pos (sub_pos.mpr hx.1) hε)).1.comp x hL_arg
  have hR1 := (hW_open ((b - x) / ε) (div_pos (sub_pos.mpr hx.2) hε)).1.comp x hR_arg
  have hL2 := ((hW_open ((x - a) / ε) (div_pos (sub_pos.mpr hx.1) hε)).2.comp x hL_arg).const_mul (1 / ε)
  have hR2 := ((hW_open ((b - x) / ε) (div_pos (sub_pos.mpr hx.2) hε)).2.comp x hR_arg).const_mul (1 / ε)
  constructor
  · convert ((hasDerivAt_const x M).add hL1).add hR1 using 1
    · ext t; simp [β, div_eq_mul_inv]
    · ring
  · convert hL2.sub hR2 using 1
    · ext t; simp [div_eq_mul_inv]
    · ring

theorem multiple_root_bvp_existence_unique
    {m : ℕ} {h q_min q_max A B ε : ℝ} {q : ℝ → ℝ}
    (D : Domain1D)
    (hm : 2 ≤ m) (hh : 0 < h) (hq_min : 0 < q_min)
    (hq_cont : ContinuousOn q D.closed)
    (hq_bounds : ∀ x ∈ D.closed, q x ∈ Icc q_min q_max)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    let a := D.a
    let b := D.b
    let m0 := (q_min / h) ^ (1 / (m : ℝ)) * ε ^ (1 / (m : ℝ))
    let M0 := (q_max / h) ^ (1 / (m : ℝ)) * ε ^ (1 / (m : ℝ))
    let lam := Real.sqrt (h * m0 ^ (m - 1)) / ε
    let w0 := max A B + 1
    let α : ℝ → ℝ := fun x => m0 * (1 - Real.cosh (lam * (x - (a + b) / 2)) / Real.cosh (lam * (b - a) / 2))
    let β : ℝ → ℝ := fun x => M0 + powerLayer2 w0 h m ((x - a) / ε) + powerLayer2 w0 h m ((b - x) / ε)
    ∃ u u' : ℝ → ℝ,
      ContinuousOn u (Icc a b) ∧
      u a = A ∧ u b = B ∧
      (∀ x ∈ Icc a b, 0 ≤ u x ∧ α x ≤ u x ∧ u x ≤ β x) ∧
      (∀ x ∈ Icc a b,
        HasDerivWithinAt u (u' x) (Icc a b) x ∧
        HasDerivWithinAt u' ((h * (u x) ^ m - ε * q x) / ε ^ 2) (Icc a b) x) ∧
      (∀ x ∈ Ioo a b,
        HasDerivAt u (u' x) x ∧
        HasDerivAt u' ((h * (u x) ^ m - ε * q x) / ε ^ 2) x) ∧
      -- Unique in the nonnegative class `∀ x ∈ [0, 1], 0 ≤ v x`
      (∀ v v' : ℝ → ℝ, ContinuousOn v (Icc a b) → v a = A → v b = B →
        (∀ x ∈ Icc a b, 0 ≤ v x) →
        (∀ x ∈ Ioo a b,
          HasDerivAt v (v' x) x ∧ HasDerivAt v' ((h * (v x) ^ m - ε * q x) / ε ^ 2) x) →
        ∀ x ∈ Icc a b, v x = u x) ∧
      -- Constant-source interior asymptotic error on `[δ, 1 - δ]`
      (∀ q0 : ℝ, (∀ x ∈ Icc a b, q x = q0) →
        ∀ δ : ℝ, 0 < δ →
          ∀ x ∈ Icc (a + δ) (b - δ),
            |u x - (q0 / h) ^ (1 / (m : ℝ)) * ε ^ (1 / (m : ℝ))| ≤
              2 * (powerLayer2Kappa h m * δ) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) *
                ε ^ (2 / ((m - 1 : ℕ) : ℝ)) +
              2 * ((q0 / h) ^ (1 / (m : ℝ)) * ε ^ (1 / (m : ℝ))) * Real.exp (-lam * δ)) := by
  intro a b m0 M0 lam w0 α β
  have hab : a < b := D.hab
  have hqa := hq_bounds a (left_mem_Icc.mpr hab.le)
  have hq_le := hqa.1.trans hqa.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm_ge1 : 1 ≤ m := by omega
  have hw0 : 0 < w0 := by dsimp [w0]; linarith [le_max_left A B]
  have hm0_pos : 0 < m0 :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hq_min hh) _) (Real.rpow_pos_of_pos hε _)
  have hM0_pos : 0 < M0 :=
    mul_pos (Real.rpow_pos_of_pos (div_pos (hq_min.trans_le hq_le) hh) _)
      (Real.rpow_pos_of_pos hε _)
  have hm0_pow : h * m0 ^ m = ε * q_min := by
    dsimp [m0]
    rw [mul_pow, ← Real.rpow_natCast _ m, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul (div_pos hq_min hh).le, ← Real.rpow_mul hε.le,
      one_div_mul_cancel hm_ne, Real.rpow_one, Real.rpow_one]
    field_simp [hh.ne']
  have hM0_pow : h * M0 ^ m = ε * q_max := by
    dsimp [M0]
    rw [mul_pow, ← Real.rpow_natCast _ m, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul (div_pos (hq_min.trans_le hq_le) hh).le, ← Real.rpow_mul hε.le,
      one_div_mul_cancel hm_ne, Real.rpow_one, Real.rpow_one]
    field_simp [hh.ne']
  have hm0_le_M0 : m0 ≤ M0 := by
    dsimp [m0, M0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hε _).le
    exact Real.rpow_le_rpow (div_pos hq_min hh).le
      (div_le_div_of_nonneg_right hq_le hh.le) (by positivity)
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr (mul_pos hh (pow_pos hm0_pos _))) hε
  have hlam_sq : lam ^ 2 = h * m0 ^ (m - 1) / ε ^ 2 := by
    dsimp [lam]
    rw [div_pow, Real.sq_sqrt (mul_pos hh (pow_pos hm0_pos _)).le]
  have hc_half_pos : 0 < Real.cosh (lam * (b - a) / 2) := Real.cosh_pos _
  obtain ⟨_, hα_bds, hα0, hα1_end, hα_deriv⟩ := cosh_profile_derivs (u0 := m0) hab hlam_pos
  have hα_bounds : ∀ x ∈ Icc a b, 0 ≤ α x ∧ α x ≤ m0 := hα_bds hm0_pos.le
  obtain ⟨hW0, hWpos, _, _, _, _, C2, _, _, _, hC2, _, _, hW2_bounds⟩ :=
    second_order_power_law_exact_ode hm hw0 hh
  obtain ⟨_, W2', hW2_deriv, hβw, hβ_deriv⟩ := double_layer2_derivs (a := a) (b := b) (M := M0) hm hw0 hh hε
  have hαβ : ∀ x ∈ Icc a b, α x ≤ β x := by
    intro x hx
    have h1 : α x ≤ m0 := (hα_bounds x hx).2
    have hWL : 0 < powerLayer2 w0 h m ((x - a) / ε) :=
      hWpos ((x - a) / ε) (div_nonneg (sub_nonneg.mpr hx.1) hε.le)
    have hWR : 0 < powerLayer2 w0 h m ((b - x) / ε) :=
      hWpos ((b - x) / ε) (div_nonneg (sub_nonneg.mpr hx.2) hε.le)
    dsimp [β]
    linarith
  let α' : ℝ → ℝ := fun x => -m0 * (lam / Real.cosh (lam * (b - a) / 2)) * Real.sinh (lam * (x - (a + b) / 2))
  let α'' : ℝ → ℝ := fun x => -m0 * (lam ^ 2 / Real.cosh (lam * (b - a) / 2)) * Real.cosh (lam * (x - (a + b) / 2))
  let β' : ℝ → ℝ := fun x => (1 / ε) * W2' ((x - a) / ε) - (1 / ε) * W2' ((b - x) / ε)
  let β'' : ℝ → ℝ := fun x =>
    (1 / ε ^ 2) * (h * (powerLayer2 w0 h m ((x - a) / ε)) ^ m) +
    (1 / ε ^ 2) * (h * (powerLayer2 w0 h m ((b - x) / ε)) ^ m)
  have hα_a : α a ≤ A := by
    have h0 : α a = 0 := hα0
    rw [h0]; exact hA
  have hα_b : α b ≤ B := by
    have h1 : α b = 0 := hα1_end
    rw [h1]; exact hB
  have hβ_a : A ≤ β a := by
    have h1 : A ≤ w0 := by dsimp [w0]; linarith [le_max_left A B]
    have h2 : powerLayer2 w0 h m ((a - a) / ε) = w0 := by rw [sub_self, zero_div, hW0]
    have h3 : 0 < powerLayer2 w0 h m ((b - a) / ε) :=
      hWpos _ (div_nonneg (sub_nonneg.mpr hab.le) hε.le)
    dsimp [β]
    linarith
  have hβ_b : B ≤ β b := by
    have h1 : B ≤ w0 := by dsimp [w0]; linarith [le_max_right A B]
    have h2 : powerLayer2 w0 h m ((b - b) / ε) = w0 := by rw [sub_self, zero_div, hW0]
    have h3 : 0 < powerLayer2 w0 h m ((b - a) / ε) :=
      hWpos _ (div_nonneg (sub_nonneg.mpr hab.le) hε.le)
    dsimp [β]
    linarith
  let f : ℝ → ℝ → ℝ := fun x y => h * y ^ m - ε * q x
  have hα_sub : ∀ x ∈ Ioo a b, f x (α x) ≤ ε ^ 2 * α'' x := by
    intro x hx
    have hx_cc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hαx := hα_bounds x hx_cc
    have hqx : q_min ≤ q x := (hq_bounds x hx_cc).1
    have hpow : m0 ^ (m - 1) * (m0 - α x) ≤ m0 ^ m - (α x) ^ m :=
      pow_sub_pow_ge hαx.1 hαx.2 hm_ge1
    have hα''_eq : ε ^ 2 * α'' x = -h * m0 ^ (m - 1) * (m0 - α x) := by
      dsimp [α'', α]
      rw [hlam_sq]
      field_simp [hε.ne', hc_half_pos.ne']
      ring
    have hm_ineq : h * m0 ^ (m - 1) * (m0 - α x) ≤ h * m0 ^ m - h * (α x) ^ m := by
      have := mul_le_mul_of_nonneg_left hpow hh.le
      linarith
    have hq_ineq : ε * q_min ≤ ε * q x := mul_le_mul_of_nonneg_left hqx hε.le
    dsimp [f]
    rw [hα''_eq]
    linarith [hm0_pow]
  have hβ_sup : ∀ x ∈ Ioo a b, ε ^ 2 * β'' x ≤ f x (β x) := by
    intro x hx
    have hx_cc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hqx : q x ≤ q_max := (hq_bounds x hx_cc).2
    have hWL : 0 < powerLayer2 w0 h m ((x - a) / ε) := hWpos _ (div_nonneg (sub_nonneg.mpr hx.1.le) hε.le)
    have hWR : 0 < powerLayer2 w0 h m ((b - x) / ε) :=
      hWpos _ (div_nonneg (sub_nonneg.mpr hx.2.le) hε.le)
    have hpow := add_three_pow_ge hM0_pos.le hWL.le hWR.le hm_ge1
    have hβ''_eq : ε ^ 2 * β'' x =
        h * (powerLayer2 w0 h m ((x - a) / ε)) ^ m + h * (powerLayer2 w0 h m ((b - x) / ε)) ^ m := by
      dsimp [β'']
      field_simp [hε.ne']
    have hm_ineq : h * M0 ^ m + h * (powerLayer2 w0 h m ((x - a) / ε)) ^ m +
        h * (powerLayer2 w0 h m ((b - x) / ε)) ^ m ≤ h * (β x) ^ m := by
      have := mul_le_mul_of_nonneg_left hpow hh.le
      dsimp [β]
      linarith
    have hq_ineq : ε * q x ≤ ε * q_max := mul_le_mul_of_nonneg_left hqx hε.le
    dsimp [f]
    rw [hβ''_eq]
    linarith [hM0_pow]
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => h * p.2 ^ m)
        {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)} :=
      (continuous_const.mul (continuous_snd.pow m)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => ε * q p.1)
        {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)} :=
      continuousOn_const.mul (hq_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1))
    exact h1.sub h2
  have hmono : ∀ x ∈ Icc a b, ∀ y1 y2,
      α x ≤ y1 → y1 ≤ y2 → y2 ≤ β x → f x y1 ≤ f x y2 := by
    intro x hx y1 y2 hy1 h12 _
    have hy1_nn : 0 ≤ y1 := (hα_bounds x hx).1.trans hy1
    have hpow := pow_le_pow_left₀ hy1_nn h12 m
    have hmul := mul_le_mul_of_nonneg_left hpow hh.le
    dsimp [f]
    linarith
  let M_top : ℝ := M0 + 2 * C2
  have hβ_le_M_top : ∀ x ∈ Icc a b, β x ≤ M_top := by
    intro x hx
    have hp_nonpos : -(2 : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (m_sub_one_pos hm).le
    have hL_le : powerLayer2 w0 h m ((x - a) / ε) ≤ C2 := by
      have hb := (hW2_bounds ((x - a) / ε) (div_nonneg (sub_nonneg.mpr hx.1) hε.le)).2.1
      have h1_le : (1 + (x - a) / ε) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg (sub_nonneg.mpr hx.1) hε.le]) hp_nonpos
      calc
        powerLayer2 w0 h m ((x - a) / ε) ≤ C2 * (1 + (x - a) / ε) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) := hb
        _ ≤ C2 * 1 := mul_le_mul_of_nonneg_left h1_le hC2.le
        _ = C2 := mul_one C2
    have hR_le : powerLayer2 w0 h m ((b - x) / ε) ≤ C2 := by
      have hb := (hW2_bounds ((b - x) / ε) (div_nonneg (sub_nonneg.mpr hx.2) hε.le)).2.1
      have h1_le : (1 + (b - x) / ε) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [div_nonneg (sub_nonneg.mpr hx.2) hε.le]) hp_nonpos
      calc
        powerLayer2 w0 h m ((b - x) / ε) ≤
            C2 * (1 + (b - x) / ε) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) := hb
        _ ≤ C2 * 1 := mul_le_mul_of_nonneg_left h1_le hC2.le
        _ = C2 := mul_one C2
    dsimp [β, M_top]
    linarith
  have hM_top_nn : 0 ≤ M_top := by linarith [hM0_pos, hC2]
  let L : ℝ := h * (m : ℝ) * M_top ^ (m - 1)
  have hL_nn : 0 ≤ L := by positivity
  have hLip : ∀ x ∈ Icc a b, ∀ y1 y2,
      α x ≤ y1 → y1 ≤ β x → α x ≤ y2 → y2 ≤ β x → |f x y1 - f x y2| ≤ L * |y1 - y2| := by
    intro x hx y1 y2 hy1_l hy1_u hy2_l hy2_u
    have hy1_nn : 0 ≤ y1 := (hα_bounds x hx).1.trans hy1_l
    have hy2_nn : 0 ≤ y2 := (hα_bounds x hx).1.trans hy2_l
    have hy1_top : y1 ≤ M_top := hy1_u.trans (hβ_le_M_top x hx)
    have hy2_top : y2 ≤ M_top := hy2_u.trans (hβ_le_M_top x hx)
    have hpow_lip : ∀ a1 a2 : ℝ, 0 ≤ a1 → a1 ≤ M_top → 0 ≤ a2 → a2 ≤ M_top →
        |a1 ^ m - a2 ^ m| ≤ (m : ℝ) * M_top ^ (m - 1) * |a1 - a2| := by
      intro a1 a2 ha1_0 ha1_M ha2_0 ha2_M
      have hgeom : (a1 - a2) * ∑ j ∈ Finset.range m, a1 ^ j * a2 ^ (m - 1 - j) =
          a1 ^ m - a2 ^ m := by
        simpa [mul_comm] using Commute.mul_geom_sum₂ (Commute.all a1 a2) m
      rw [← hgeom, abs_mul, mul_comm |a1 - a2|]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hsum_le : |∑ j ∈ Finset.range m, a1 ^ j * a2 ^ (m - 1 - j)| ≤
          ∑ _j ∈ Finset.range m, M_top ^ (m - 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hterm_nn : 0 ≤ a1 ^ j * a2 ^ (m - 1 - j) :=
          mul_nonneg (pow_nonneg ha1_0 j) (pow_nonneg ha2_0 _)
        rw [abs_of_nonneg hterm_nn]
        calc
          a1 ^ j * a2 ^ (m - 1 - j) ≤ M_top ^ j * M_top ^ (m - 1 - j) :=
            mul_le_mul (pow_le_pow_left₀ ha1_0 ha1_M j) (pow_le_pow_left₀ ha2_0 ha2_M _)
              (pow_nonneg ha2_0 _) (pow_nonneg hM_top_nn j)
          _ = M_top ^ (j + (m - 1 - j)) := (pow_add M_top j _).symm
          _ = M_top ^ (m - 1) := by congr 1; omega
      simpa using hsum_le
    have hdiff_eq : f x y1 - f x y2 = h * (y1 ^ m - y2 ^ m) := by dsimp [f]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos hh]
    calc
      h * |y1 ^ m - y2 ^ m| ≤ h * ((m : ℝ) * M_top ^ (m - 1) * |y1 - y2|) :=
        mul_le_mul_of_nonneg_left (hpow_lip y1 y2 hy1_nn hy1_top hy2_nn hy2_top) hh.le
      _ = L * |y1 - y2| := by dsimp [L]; ring
  obtain ⟨u, u', huC, hua, hub, hu_trap, hu_within, hu_open⟩ :=
    solveBetween (μ := ε) hab hε f α α' α'' β β' β''
      hαβ (fun x _ => (hα_deriv x).1.hasDerivWithinAt) hβw
      (fun x _ => (hα_deriv x).2) (fun x hx => (hβ_deriv x hx).2)
      ⟨hα_a, hβ_a⟩ ⟨hα_b, hβ_b⟩
      hα_sub hβ_sup hf_cont hmono ⟨hL_nn, hLip⟩
  have hu_nn : ∀ x ∈ Icc a b, 0 ≤ u x := fun x hx =>
    (hα_bounds x hx).1.trans (hu_trap x hx).1
  have hu_unique_nn : ∀ v v' : ℝ → ℝ, ContinuousOn v (Icc a b) → v a = A → v b = B →
      (∀ x ∈ Icc a b, 0 ≤ v x) →
      (∀ x ∈ Ioo a b,
        HasDerivAt v (v' x) x ∧ HasDerivAt v' ((h * (v x) ^ m - ε * q x) / ε ^ 2) x) →
      ∀ x ∈ Icc a b, v x = u x := by
    intro v v' hvC hva hvb hv_nn hv_eq x hx
    have hmono_nn : ∀ z ∈ Icc a b, ∀ y1 y2, 0 ≤ y1 → 0 ≤ y2 → y1 ≤ y2 →
        f z y1 / ε ^ 2 ≤ f z y2 / ε ^ 2 := by
      intro z _ y1 y2 hy1 _ h12
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy1 h12 m) hh.le
      dsimp [f]; linarith
    have h1 : ∀ z ∈ Icc a b, v z ≤ u z :=
      elliptic_1d_dirichlet_comparison hab (fun z y => f z y / ε ^ 2)
        (fun _ y => 0 ≤ y) hmono_nn hv_nn hu_nn hvC huC
        (fun z hz => (hv_eq z hz).1) (fun z hz => (hv_eq z hz).2)
        (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
        (fun _ _ => by dsimp [f]; rw [sub_self, sub_self]) (by rw [hva, hua]) (by rw [hvb, hub])
    have h2 : ∀ z ∈ Icc a b, u z ≤ v z :=
      elliptic_1d_dirichlet_comparison hab (fun z y => f z y / ε ^ 2)
        (fun _ y => 0 ≤ y) hmono_nn hu_nn hv_nn huC hvC
        (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
        (fun z hz => (hv_eq z hz).1) (fun z hz => (hv_eq z hz).2)
        (fun _ _ => by dsimp [f]; rw [sub_self, sub_self]) (by rw [hua, hva]) (by rw [hub, hvb])
    exact le_antisymm (h1 x hx) (h2 x hx)
  refine ⟨u, u', huC, hua, hub, fun x hx => ⟨hu_nn x hx, (hu_trap x hx).1, (hu_trap x hx).2⟩,
    hu_within, hu_open, hu_unique_nn, ?_⟩
  -- Constant-source interior error bound
  intro q0 hq_const δ hδ_pos
  have hq_min_le_q0 : q_min ≤ q0 := by
    have := hq_bounds a (left_mem_Icc.mpr hab.le)
    rw [hq_const a (left_mem_Icc.mpr hab.le)] at this
    exact this.1
  have hq0 := hq_min.trans_le hq_min_le_q0
  let u_star : ℝ := (q0 / h) ^ (1 / (m : ℝ)) * ε ^ (1 / (m : ℝ))
  let lam0 : ℝ := Real.sqrt (h * u_star ^ (m - 1)) / ε
  have hu_star_pos : 0 < u_star :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hq0 hh) _) (Real.rpow_pos_of_pos hε _)
  have hu_star_pow : h * u_star ^ m = ε * q0 := by
    dsimp [u_star]
    rw [mul_pow, ← Real.rpow_natCast _ m, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul (div_pos hq0 hh).le, ← Real.rpow_mul hε.le,
      one_div_mul_cancel hm_ne, Real.rpow_one, Real.rpow_one]
    field_simp [hh.ne']
  have hm0_le_ustar : m0 ≤ u_star := by
    dsimp [m0, u_star]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (div_pos hq_min hh).le (div_le_div_of_nonneg_right hq_min_le_q0 hh.le)
        (by positivity)) (Real.rpow_pos_of_pos hε _).le
  have hlam_le_lam0 : lam ≤ lam0 := by
    dsimp [lam, lam0]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hε.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0_pos.le hm0_le_ustar _) hh.le
  have hlam0_pos : 0 < lam0 := div_pos (Real.sqrt_pos.mpr (mul_pos hh (pow_pos hu_star_pos _))) hε
  let α0 : ℝ → ℝ := fun x => u_star * (1 - Real.cosh (lam0 * (x - (a + b) / 2)) / Real.cosh (lam0 * (b - a) / 2))
  let β0 : ℝ → ℝ := fun x => u_star + powerLayer2 w0 h m ((x - a) / ε) + powerLayer2 w0 h m ((b - x) / ε)
  have hmono_nn : ∀ z ∈ Icc a b, ∀ y1 y2, 0 ≤ y1 → 0 ≤ y2 → y1 ≤ y2 →
      f z y1 / ε ^ 2 ≤ f z y2 / ε ^ 2 := by
    intro z _ y1 y2 hy1 _ h12
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy1 h12 m) hh.le
    dsimp [f]; linarith
  obtain ⟨hα0C, hα0_bds, hα0_0, hα0_1, hα0_deriv⟩ := cosh_profile_derivs (u0 := u_star) hab hlam0_pos
  have hα0_bounds : ∀ x ∈ Icc a b, 0 ≤ α0 x ∧ α0 x ≤ u_star := hα0_bds hu_star_pos.le
  have hα0_le_u : ∀ x ∈ Icc a b, α0 x ≤ u x := by
    let α0'' : ℝ → ℝ := fun x => -u_star * (lam0 ^ 2 / Real.cosh (lam0 * (b - a) / 2)) * Real.cosh (lam0 * (x - (a + b) / 2))
    refine elliptic_1d_dirichlet_comparison hab (fun z y => f z y / ε ^ 2)
      (fun _ y => 0 ≤ y) hmono_nn
      (fun x hx => (hα0_bounds x hx).1) hu_nn hα0C huC
      (fun x _ => (hα0_deriv x).1) (fun x _ => (hα0_deriv x).2)
      (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
      ?_ (by have h0 : α0 a = 0 := hα0_0; rw [h0, hua]; exact hA)
        (by have h1 : α0 b = 0 := hα0_1; rw [h1, hub]; exact hB)
    intro x hx
    have hx_cc := Ioo_subset_Icc_self hx
    have hαx := hα0_bounds x hx_cc
    have hpow := pow_sub_pow_ge hαx.1 hαx.2 hm_ge1
    have hlam0_sq : lam0 ^ 2 = h * u_star ^ (m - 1) / ε ^ 2 := by
      dsimp [lam0]; rw [div_pow, Real.sq_sqrt (mul_pos hh (pow_pos hu_star_pos _)).le]
    have hα0''_eq : ε ^ 2 * α0'' x = -h * u_star ^ (m - 1) * (u_star - α0 x) := by
      dsimp [α0'', α0]; rw [hlam0_sq]; field_simp [hε.ne', (Real.cosh_pos _).ne']; ring
    have hm_ineq : h * u_star ^ (m - 1) * (u_star - α0 x) ≤ h * u_star ^ m - h * (α0 x) ^ m := by
      have := mul_le_mul_of_nonneg_left hpow hh.le
      linarith
    have h1 : f x (α0 x) ≤ ε ^ 2 * α0'' x := by
      dsimp [f]; rw [hq_const x hx_cc, hα0''_eq]
      linarith [hu_star_pow]
    rw [sub_self, sub_nonneg]
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mpr (by dsimp [α0''] at h1; linarith [h1])
  obtain ⟨hβ0C, _, _, _, hβ0_deriv⟩ := double_layer2_derivs (a := a) (b := b) (M := u_star) hm hw0 hh hε
  have hu_le_β0 : ∀ x ∈ Icc a b, u x ≤ β0 x := by
    have hβ0_nn : ∀ x ∈ Icc a b, 0 ≤ β0 x := fun x hx => by
      have h1 := (hWpos _ (div_nonneg (sub_nonneg.mpr hx.1) hε.le)).le
      have h2 := (hWpos _ (div_nonneg (sub_nonneg.mpr hx.2) hε.le)).le
      dsimp [β0]; linarith
    have hβ0_a : A ≤ β0 a := by
      have h1 : A ≤ w0 := by dsimp [w0]; linarith [le_max_left A B]
      have h2 : powerLayer2 w0 h m ((a - a) / ε) = w0 := by rw [sub_self, zero_div, hW0]
      have h3 : 0 < powerLayer2 w0 h m ((b - a) / ε) :=
        hWpos _ (div_nonneg (sub_nonneg.mpr hab.le) hε.le)
      dsimp [β0]; linarith
    have hβ0_b : B ≤ β0 b := by
      have h1 : B ≤ w0 := by dsimp [w0]; linarith [le_max_right A B]
      have h2 : powerLayer2 w0 h m ((b - b) / ε) = w0 := by rw [sub_self, zero_div, hW0]
      have h3 : 0 < powerLayer2 w0 h m ((b - a) / ε) :=
        hWpos _ (div_nonneg (sub_nonneg.mpr hab.le) hε.le)
      dsimp [β0]; linarith
    refine elliptic_1d_dirichlet_comparison hab (fun z y => f z y / ε ^ 2)
      (fun _ y => 0 ≤ y) hmono_nn hu_nn hβ0_nn huC hβ0C
      (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
      (fun x hx => (hβ0_deriv x hx).1) (fun x hx => (hβ0_deriv x hx).2) ?_
      (by rw [hua]; exact hβ0_a) (by rw [hub]; exact hβ0_b)
    intro x hx
    have hx_cc := Ioo_subset_Icc_self hx
    have hWL := hWpos _ (div_nonneg (sub_nonneg.mpr hx.1.le) hε.le)
    have hWR := hWpos _ (div_nonneg (sub_nonneg.mpr hx.2.le) hε.le)
    have hpow := add_three_pow_ge hu_star_pos.le hWL.le hWR.le hm_ge1
    let β0''_val : ℝ :=
      (1 / ε ^ 2) * (h * (powerLayer2 w0 h m ((x - a) / ε)) ^ m) +
      (1 / ε ^ 2) * (h * (powerLayer2 w0 h m ((b - x) / ε)) ^ m)
    have hβ''_eq : ε ^ 2 * β0''_val =
        h * (powerLayer2 w0 h m ((x - a) / ε)) ^ m + h * (powerLayer2 w0 h m ((b - x) / ε)) ^ m := by
      dsimp [β0''_val]; field_simp [hε.ne']
    have hm_ineq : h * u_star ^ m + h * (powerLayer2 w0 h m ((x - a) / ε)) ^ m +
        h * (powerLayer2 w0 h m ((b - x) / ε)) ^ m ≤ h * (β0 x) ^ m := by
      have := mul_le_mul_of_nonneg_left hpow hh.le
      dsimp [β0]
      linarith
    have h1 : ε ^ 2 * β0''_val ≤ f x (β0 x) := by
      dsimp [f]; rw [hq_const x hx_cc, hβ''_eq]
      linarith [hu_star_pow]
    dsimp [β0''_val] at h1
    rw [sub_self, sub_nonpos]
    exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith [h1])
  -- Interior bound on `[δ, 1 - δ]` with explicit ε-independent constant
  intro x hx
  let p2 : ℝ := 2 / ((m - 1 : ℕ) : ℝ)
  have hp2_nonneg : 0 ≤ p2 := div_nonneg zero_le_two (m_sub_one_pos hm).le
  have hneg_p2_nonpos : -p2 ≤ 0 := neg_nonpos.mpr hp2_nonneg
  have hkap : 0 < powerLayer2Kappa h m := powerLayer2Kappa_pos hm hh
  let C_δ : ℝ := 2 * (powerLayer2Kappa h m * δ) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ))
  have hC_δ : 0 < C_δ := mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos hkap hδ_pos) _)
  have hx_01 : x ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpow_split : (powerLayer2Kappa h m * (δ / ε)) ^ (-p2) =
      (powerLayer2Kappa h m * δ) ^ (-p2) * ε ^ p2 := by
    rw [show powerLayer2Kappa h m * (δ / ε) = (powerLayer2Kappa h m * δ) * ε⁻¹ by ring,
      Real.mul_rpow (mul_pos hkap hδ_pos).le (inv_pos.mpr hε).le,
      Real.inv_rpow hε.le, Real.rpow_neg hε.le, inv_inv]
  have h_up : u x - u_star ≤ C_δ * ε ^ p2 := by
    have h1 := hu_le_β0 x hx_01
    have hkapδ_pos : 0 < powerLayer2Kappa h m * (δ / ε) :=
      mul_pos hkap (div_pos hδ_pos hε)
    have hWL : powerLayer2 w0 h m ((x - a) / ε) ≤ (powerLayer2Kappa h m * (δ / ε)) ^ (-p2) := by
      have hbase_le : powerLayer2Kappa h m * (δ / ε) ≤
          w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2)) + powerLayer2Kappa h m * ((x - a) / ε) := by
        have hA_pos : 0 < w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2)) := Real.rpow_pos_of_pos hw0 _
        have hδx : δ / ε ≤ (x - a) / ε := div_le_div_of_nonneg_right (by linarith [hx.1]) hε.le
        have hmul := mul_le_mul_of_nonneg_left hδx hkap.le
        linarith only [hA_pos, hmul]
      have hpow_le := rpow_le_rpow_of_nonpos_exp hkapδ_pos hbase_le hneg_p2_nonpos
      unfold powerLayer2
      rw [show -(2 : ℝ) / ((m - 1 : ℕ) : ℝ) = -p2 by dsimp [p2]; ring]
      exact hpow_le
    have hWR : powerLayer2 w0 h m ((b - x) / ε) ≤ (powerLayer2Kappa h m * (δ / ε)) ^ (-p2) := by
      have hbase_le : powerLayer2Kappa h m * (δ / ε) ≤
          w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2)) + powerLayer2Kappa h m * ((b - x) / ε) := by
        have hA_pos : 0 < w0 ^ (-(((m - 1 : ℕ) : ℝ) / 2)) := Real.rpow_pos_of_pos hw0 _
        have hδx : δ / ε ≤ (b - x) / ε := div_le_div_of_nonneg_right (by linarith [hx.2]) hε.le
        have hmul := mul_le_mul_of_nonneg_left hδx hkap.le
        linarith only [hA_pos, hmul]
      have hpow_le := rpow_le_rpow_of_nonpos_exp hkapδ_pos hbase_le hneg_p2_nonpos
      unfold powerLayer2
      rw [show -(2 : ℝ) / ((m - 1 : ℕ) : ℝ) = -p2 by dsimp [p2]; ring]
      exact hpow_le
    dsimp [β0] at h1
    rw [hpow_split] at hWL hWR
    have hsum : powerLayer2 w0 h m ((x - a) / ε) + powerLayer2 w0 h m ((b - x) / ε) ≤ C_δ * ε ^ p2 := by
      dsimp [C_δ]
      rw [show -(2 : ℝ) / ((m - 1 : ℕ) : ℝ) = -p2 by dsimp [p2]; ring]
      linarith only [hWL, hWR]
    linarith only [h1, hsum]
  have h_lo : u_star - u x ≤ 2 * u_star * Real.exp (-lam * δ) := by
    have h1 := hα0_le_u x hx_01
    have hratio := cosh_ratio_exp_bound hlam0_pos hx
    have hexp_le : Real.exp (-lam0 * δ) ≤ Real.exp (-lam * δ) := by
      refine Real.exp_le_exp.mpr ?_
      have : lam * δ ≤ lam0 * δ := mul_le_mul_of_nonneg_right hlam_le_lam0 hδ_pos.le
      linarith
    have hmul : u_star * (Real.cosh (lam0 * (x - (a + b) / 2)) / Real.cosh (lam0 * (b - a) / 2)) ≤
        2 * u_star * Real.exp (-lam * δ) := by
      calc
        u_star * (Real.cosh (lam0 * (x - (a + b) / 2)) / Real.cosh (lam0 * (b - a) / 2))
          ≤ u_star * (2 * Real.exp (-lam0 * δ)) := mul_le_mul_of_nonneg_left hratio hu_star_pos.le
        _ ≤ u_star * (2 * Real.exp (-lam * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hu_star_pos.le
        _ = 2 * u_star * Real.exp (-lam * δ) := by ring
    dsimp [α0] at h1
    linarith
  have h1_nn : 0 ≤ C_δ * ε ^ p2 := mul_nonneg hC_δ.le (Real.rpow_pos_of_pos hε p2).le
  have h2_nn : 0 ≤ 2 * u_star * Real.exp (-lam * δ) :=
    mul_nonneg (mul_nonneg zero_le_two hu_star_pos.le) (Real.exp_pos _).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-! ### Part 1: Self-contained 1D Chaplygin Comparison and Strip Existence/Uniqueness -/

private theorem deriv_nonneg_at_right_max {w : ℝ → ℝ} {a b x0 d : ℝ}
    (hax0 : a < x0) (hx0b : x0 ≤ b)
    (hmax : ∀ x ∈ Icc a b, w x ≤ w x0)
    (hw : HasDerivWithinAt w d (Icc a b) x0) : 0 ≤ d := by
  by_contra hd
  push Not at hd
  have htend : Tendsto (slope w x0) (𝓝[Icc a b \ {x0}] x0) (𝓝 d) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hw
  have hev : ∀ᶠ x in 𝓝[Icc a b \ {x0}] x0, slope w x0 x < 0 := htend (Iio_mem_nhds hd)
  have hle_nhds : 𝓝[<] x0 ≤ 𝓝[Icc a b \ {x0}] x0 := by
    rw [nhdsWithin_le_iff, mem_nhdsLT_iff_exists_Ioo_subset]
    exact ⟨a, hax0, fun y hy => ⟨⟨hy.1.le, hy.2.le.trans hx0b⟩, ne_of_lt hy.2⟩⟩
  have hev_lt : ∀ᶠ x in 𝓝[<] x0, slope w x0 x < 0 := hle_nhds hev
  have hev_a : ∀ᶠ x in 𝓝[<] x0, x ∈ Ioo a x0 :=
    (mem_nhdsLT_iff_exists_Ioo_subset).mpr ⟨a, hax0, Subset.rfl⟩
  obtain ⟨x, hx_neg, hx_Ioo⟩ := (hev_lt.and hev_a).exists
  have hx_Icc : x ∈ Icc a b := ⟨hx_Ioo.1.le, hx_Ioo.2.le.trans hx0b⟩
  have hx_sub_neg : x - x0 < 0 := sub_neg.mpr hx_Ioo.2
  have hw_le : w x - w x0 ≤ 0 := sub_nonpos.mpr (hmax x hx_Icc)
  have hslope_nn : 0 ≤ slope w x0 x := by
    rw [slope_def_field]
    exact div_nonneg_of_nonpos hw_le hx_sub_neg.le
  linarith

private theorem cauchy_strip_comparison
    {a b L : ℝ} (hab : a < b) (α β v v' w w' : ℝ → ℝ)
    (F_rhs : ℝ → ℝ → ℝ)
    (hLip : ∀ x ∈ Icc a b, ∀ y1 y2,
      α x ≤ y1 → y1 ≤ β x → α x ≤ y2 → y2 ≤ β x → |F_rhs x y1 - F_rhs x y2| ≤ (L : ℝ) * |y1 - y2|)
    (hvC : ContinuousOn v (Icc a b)) (hwC : ContinuousOn w (Icc a b))
    (hv_trap : ∀ x ∈ Icc a b, α x ≤ v x ∧ v x ≤ β x)
    (hw_trap : ∀ x ∈ Icc a b, α x ≤ w x ∧ w x ≤ β x)
    (hv1 : ∀ x ∈ Icc a b, HasDerivWithinAt v (v' x) (Icc a b) x)
    (hw1 : ∀ x ∈ Icc a b, HasDerivWithinAt w (w' x) (Icc a b) x)
    (hdiff : ∀ x ∈ Icc a b, v' x - F_rhs x (v x) ≤ w' x - F_rhs x (w x))
    (ha : v a ≤ w a) :
    ∀ x ∈ Icc a b, v x ≤ w x := by
  let r : ℝ := L + 1
  let z : ℝ → ℝ := fun x => (v x - w x) * Real.exp (-r * (x - a))
  have hzC : ContinuousOn z (Icc a b) :=
    (hvC.sub hwC).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hnonempty : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn hnonempty hzC
  have hmax_all : ∀ x ∈ Icc a b, z x ≤ z x0 := fun x hx => hmax hx
  have hzx0_le : z x0 ≤ 0 := by
    by_contra hzx0_pos
    push Not at hzx0_pos
    have hza : z a ≤ 0 := by
      dsimp [z]
      rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith
    have hx0_ne_a : x0 ≠ a := by
      intro h
      rw [h] at hzx0_pos
      linarith
    have hax0 : a < x0 := lt_of_le_of_ne hx0.1 (Ne.symm hx0_ne_a)
    have hexp_pos : 0 < Real.exp (-r * (x0 - a)) := Real.exp_pos _
    have hv_gt_w : w x0 < v x0 := by
      have : 0 < v x0 - w x0 := (mul_pos_iff_of_pos_right hexp_pos).mp hzx0_pos
      linarith
    have hexp_deriv : HasDerivWithinAt (fun x => Real.exp (-r * (x - a)))
        (-r * Real.exp (-r * (x0 - a))) (Icc a b) x0 := by
      have hlin : HasDerivWithinAt (fun x => -r * (x - a)) (-r) (Icc a b) x0 := by
        simpa using ((hasDerivWithinAt_id x0 (Icc a b)).sub_const a).const_mul (-r)
      exact hlin.exp.congr_deriv (by ring)
    have hz_deriv : HasDerivWithinAt z
        (((v' x0 - w' x0) - r * (v x0 - w x0)) * Real.exp (-r * (x0 - a))) (Icc a b) x0 := by
      have hsub := (hv1 x0 hx0).sub (hw1 x0 hx0)
      exact (hsub.mul hexp_deriv).congr_deriv (by simp only [Pi.sub_apply]; ring)
    have hz'_nonneg : 0 ≤ ((v' x0 - w' x0) - r * (v x0 - w x0)) * Real.exp (-r * (x0 - a)) :=
      deriv_nonneg_at_right_max hax0 hx0.2 hmax_all hz_deriv
    have hvt := hv_trap x0 hx0
    have hwt := hw_trap x0 hx0
    have hlip := hLip x0 hx0 (v x0) (w x0) hvt.1 hvt.2 hwt.1 hwt.2
    rw [abs_of_pos (sub_pos.mpr hv_gt_w)] at hlip
    have hF_le : F_rhs x0 (v x0) - F_rhs x0 (w x0) ≤ L * (v x0 - w x0) :=
      (le_abs_self _).trans hlip
    have hdiff0 := hdiff x0 hx0
    have hvw_diff : v' x0 - w' x0 ≤ L * (v x0 - w x0) := by linarith
    have hz'_neg : ((v' x0 - w' x0) - r * (v x0 - w x0)) * Real.exp (-r * (x0 - a)) < 0 := by
      have h1 : (v' x0 - w' x0) - r * (v x0 - w x0) ≤ -(v x0 - w x0) := by
        dsimp [r]; linarith
      have h2 : -(v x0 - w x0) < 0 := by linarith
      exact mul_neg_of_neg_of_pos (lt_of_le_of_lt h1 h2) hexp_pos
    linarith
  intro x hx
  have hzx : z x ≤ 0 := (hmax_all x hx).trans hzx0_le
  have hexp_pos : 0 < Real.exp (-r * (x - a)) := Real.exp_pos _
  have hsub_le : v x - w x ≤ 0 := nonpos_of_mul_nonpos_left hzx hexp_pos
  linarith

private theorem clampBar_mem {lo hi y : ℝ} (hle : lo ≤ hi) :
    max lo (min hi y) ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

private theorem clampBar_eq {lo hi y : ℝ} (hy : y ∈ Icc lo hi) :
    max lo (min hi y) = y := by
  rw [min_eq_right hy.2, max_eq_right hy.1]

private theorem clampBar_lip {lo hi y1 y2 : ℝ} :
    |max lo (min hi y1) - max lo (min hi y2)| ≤ |y1 - y2| := by
  have hmin : |min hi y1 - min hi y2| ≤ |y1 - y2| := by
    rcases le_total y1 hi with h1 | h1 <;> rcases le_total y2 hi with h2 | h2
    · rw [min_eq_right h1, min_eq_right h2]
    · rw [min_eq_right h1, min_eq_left h2, abs_sub_comm y1 hi, abs_sub_comm y1 y2,
        abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
      linarith
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (sub_nonneg.mpr h2),
        abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))]
      linarith
    · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]
      exact abs_nonneg _
  rcases le_total lo (min hi y1) with h1 | h1 <;> rcases le_total lo (min hi y2) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; exact hmin
  · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.mpr h1)]
    have h12 : min hi y1 - min hi y2 ≤ |min hi y1 - min hi y2| := le_abs_self _
    have hle1 : min hi y1 - lo ≤ min hi y1 - min hi y2 := by linarith
    exact (hle1.trans h12).trans hmin
  · rw [max_eq_left h1, max_eq_right h2, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h2)]
    have h21 : min hi y2 - min hi y1 ≤ |min hi y1 - min hi y2| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hle2 : min hi y2 - lo ≤ min hi y2 - min hi y1 := by linarith
    exact (hle2.trans h21).trans hmin
  · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
    exact abs_nonneg _

theorem cauchy_strip_comparison_and_existence_unique
    {a b u0 : ℝ} {L : ℝ≥0} (hab : a < b)
    (α α' β β' : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hαβ : ∀ x ∈ Icc a b, α x ≤ β x)
    (hα1 : ∀ x ∈ Icc a b, HasDerivWithinAt α (α' x) (Icc a b) x)
    (hβ1 : ∀ x ∈ Icc a b, HasDerivWithinAt β (β' x) (Icc a b) x)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hLip : ∀ x ∈ Icc a b, ∀ y1 y2,
      α x ≤ y1 → y1 ≤ β x → α x ≤ y2 → y2 ≤ β x → |F x y1 - F x y2| ≤ (L : ℝ) * |y1 - y2|)
    (hα_sub : ∀ x ∈ Icc a b, α' x ≤ F x (α x))
    (hβ_sup : ∀ x ∈ Icc a b, F x (β x) ≤ β' x)
    (hu0 : α a ≤ u0 ∧ u0 ≤ β a) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Icc a b) ∧
      u a = u0 ∧
      (∀ x ∈ Icc a b, α x ≤ u x ∧ u x ≤ β x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt u (F x (u x)) (Icc a b) x) ∧
      (∀ v : ℝ → ℝ, v a = u0 →
        (∀ x ∈ Icc a b, α x ≤ v x ∧ v x ≤ β x) →
        (∀ x ∈ Icc a b, HasDerivWithinAt v (F x (v x)) (Icc a b) x) →
        ∀ x ∈ Icc a b, v x = u x) := by
  have hαC : ContinuousOn α (Icc a b) := fun x hx => (hα1 x hx).continuousWithinAt
  have hβC : ContinuousOn β (Icc a b) := fun x hx => (hβ1 x hx).continuousWithinAt
  let clamp (x y : ℝ) : ℝ := max (α x) (min (β x) y)
  let Fc (x y : ℝ) : ℝ := F x (clamp x y)
  have hFc_lip (s : ℝ) (hs : s ∈ Icc a b) (y1 y2 : ℝ) :
      |Fc s y1 - Fc s y2| ≤ (L : ℝ) * |y1 - y2| := by
    have hm1 := clampBar_mem (hαβ s hs) (y := y1)
    have hm2 := clampBar_mem (hαβ s hs) (y := y2)
    exact (hLip s hs _ _ hm1.1 hm1.2 hm2.1 hm2.2).trans
      (mul_le_mul_of_nonneg_left clampBar_lip (by positivity))
  have hFc_cont (y : ℝ) : ContinuousOn (fun s => Fc s y) (Icc a b) :=
    hF_cont.comp (continuousOn_id.prodMk (continuous_max.comp_continuousOn (hαC.prodMk
      (continuous_min.comp_continuousOn (hβC.prodMk continuousOn_const)))))
      (fun s hs => ⟨hs, clampBar_mem (hαβ s hs)⟩)
  have hn : (Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hn hαC
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hβC
  let rect := Icc a b ×ˢ Icc (α s) (β t)
  have hFc_rect : ContinuousOn (fun p : ℝ × ℝ => Fc p.1 p.2) rect := by
    have hfst : MapsTo Prod.fst rect (Icc a b) := fun _ hp => hp.1
    have hlo := hαC.comp continuous_fst.continuousOn hfst
    have hhi := hβC.comp continuous_fst.continuousOn hfst
    exact hF_cont.comp (continuous_fst.continuousOn.prodMk
      (continuous_max.comp_continuousOn (hlo.prodMk
        (continuous_min.comp_continuousOn (hhi.prodMk continuous_snd.continuousOn)))))
      (fun p hp => ⟨hp.1, clampBar_mem (hαβ p.1 hp.1)⟩)
  have hc : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hc.image_of_continuousOn hFc_rect.abs).bddAbove
  let t₀ : Icc a b := ⟨a, le_rfl, hab.le⟩
  let N : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  let R : ℝ≥0 := ⟨(N : ℝ) * (b - a), mul_nonneg N.2 (sub_nonneg.mpr hab.le)⟩
  have hpl : IsPicardLindelof Fc t₀ u0 R 0 N L := by
    refine ⟨?_, fun y _ => hFc_cont y, ?_, ?_⟩
    · intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_
      simpa only [Real.dist_eq] using hFc_lip s hs y z
    · intro s hs y _
      have hm := clampBar_mem (hαβ s hs) (y := y)
      have hrect : (s, clamp s y) ∈ rect := ⟨hs, (hmin hs).trans hm.1, hm.2.trans (hmax hs)⟩
      have hfix : clamp s (clamp s y) = clamp s y := clampBar_eq hm
      have H := hM (show |Fc s (clamp s y)| ∈ (fun p : ℝ × ℝ => |Fc p.1 p.2|) '' rect from
        ⟨(s, clamp s y), hrect, rfl⟩)
      change ‖Fc s y‖ ≤ max M 0
      rw [Real.norm_eq_abs]
      apply le_trans _ (le_max_left _ _)
      simpa only [Fc, hfix] using H
    · change (N : ℝ) * max (b - a) (a - a) ≤ (N : ℝ) * (b - a) - 0
      simp [max_eq_left (sub_nonneg.mpr hab.le)]
  obtain ⟨u, hua, hu_deriv_Fc⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have huC : ContinuousOn u (Icc a b) := fun x hx => (hu_deriv_Fc x hx).continuousWithinAt
  -- Prove α x ≤ u x ≤ β x via exponential-weighted barrier check on clamped Fc
  let r_w : ℝ := (L : ℝ) + 1
  have hu_ge_α : ∀ x ∈ Icc a b, α x ≤ u x := by
    let z : ℝ → ℝ := fun x => (α x - u x) * Real.exp (-r_w * (x - a))
    have hzC : ContinuousOn z (Icc a b) :=
      (hαC.sub huC).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hzC
    have hmax_all : ∀ x ∈ Icc a b, z x ≤ z x0 := fun x hx => hmax hx
    have hzx0_le : z x0 ≤ 0 := by
      by_contra hzx0_pos
      push Not at hzx0_pos
      have hza : z a ≤ 0 := by
        dsimp [z]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith [hu0.1]
      have hx0_ne_a : x0 ≠ a := fun h => by rw [h] at hzx0_pos; linarith
      have hax0 : a < x0 := lt_of_le_of_ne hx0.1 (Ne.symm hx0_ne_a)
      have hexp_pos : 0 < Real.exp (-r_w * (x0 - a)) := Real.exp_pos _
      have hu_lt_α : u x0 < α x0 := by
        have : 0 < α x0 - u x0 := (mul_pos_iff_of_pos_right hexp_pos).mp hzx0_pos
        linarith
      have hexp_deriv : HasDerivWithinAt (fun x => Real.exp (-r_w * (x - a)))
          (-r_w * Real.exp (-r_w * (x0 - a))) (Icc a b) x0 := by
        have hlin : HasDerivWithinAt (fun x => -r_w * (x - a)) (-r_w) (Icc a b) x0 := by
          simpa using ((hasDerivWithinAt_id x0 (Icc a b)).sub_const a).const_mul (-r_w)
        exact hlin.exp.congr_deriv (by ring)
      have hz_deriv : HasDerivWithinAt z
          (((α' x0 - Fc x0 (u x0)) - r_w * (α x0 - u x0)) * Real.exp (-r_w * (x0 - a)))
          (Icc a b) x0 := by
        have hsub := (hα1 x0 hx0).sub (hu_deriv_Fc x0 hx0)
        exact (hsub.mul hexp_deriv).congr_deriv (by simp only [Pi.sub_apply]; ring)
      have hz'_nn : 0 ≤ ((α' x0 - Fc x0 (u x0)) - r_w * (α x0 - u x0)) *
          Real.exp (-r_w * (x0 - a)) :=
        deriv_nonneg_at_right_max hax0 hx0.2 hmax_all hz_deriv
      have hclamp_eq : clamp x0 (u x0) = α x0 := by
        dsimp [clamp]
        rw [max_eq_left (le_trans (min_le_right _ _) hu_lt_α.le)]
      have hα'_le : α' x0 ≤ Fc x0 (u x0) := by
        dsimp [Fc]; rw [hclamp_eq]; exact hα_sub x0 hx0
      have hz'_neg : ((α' x0 - Fc x0 (u x0)) - r_w * (α x0 - u x0)) *
          Real.exp (-r_w * (x0 - a)) < 0 := by
        have hrw : 0 < r_w := by dsimp [r_w]; positivity
        have h1 : α' x0 - Fc x0 (u x0) - r_w * (α x0 - u x0) < 0 := by
          nlinarith [sub_pos.mpr hu_lt_α]
        exact mul_neg_of_neg_of_pos h1 hexp_pos
      linarith
    intro x hx
    have hzx : z x ≤ 0 := (hmax_all x hx).trans hzx0_le
    have hsub_le : α x - u x ≤ 0 := nonpos_of_mul_nonpos_left hzx (Real.exp_pos _)
    linarith
  have hu_le_β : ∀ x ∈ Icc a b, u x ≤ β x := by
    let z : ℝ → ℝ := fun x => (u x - β x) * Real.exp (-r_w * (x - a))
    have hzC : ContinuousOn z (Icc a b) :=
      (huC.sub hβC).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hzC
    have hmax_all : ∀ x ∈ Icc a b, z x ≤ z x0 := fun x hx => hmax hx
    have hzx0_le : z x0 ≤ 0 := by
      by_contra hzx0_pos
      push Not at hzx0_pos
      have hza : z a ≤ 0 := by
        dsimp [z]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith [hu0.2]
      have hx0_ne_a : x0 ≠ a := fun h => by rw [h] at hzx0_pos; linarith
      have hax0 : a < x0 := lt_of_le_of_ne hx0.1 (Ne.symm hx0_ne_a)
      have hexp_pos : 0 < Real.exp (-r_w * (x0 - a)) := Real.exp_pos _
      have hβ_lt_u : β x0 < u x0 := by
        have : 0 < u x0 - β x0 := (mul_pos_iff_of_pos_right hexp_pos).mp hzx0_pos
        linarith
      have hexp_deriv : HasDerivWithinAt (fun x => Real.exp (-r_w * (x - a)))
          (-r_w * Real.exp (-r_w * (x0 - a))) (Icc a b) x0 := by
        have hlin : HasDerivWithinAt (fun x => -r_w * (x - a)) (-r_w) (Icc a b) x0 := by
          simpa using ((hasDerivWithinAt_id x0 (Icc a b)).sub_const a).const_mul (-r_w)
        exact hlin.exp.congr_deriv (by ring)
      have hz_deriv : HasDerivWithinAt z
          (((Fc x0 (u x0) - β' x0) - r_w * (u x0 - β x0)) * Real.exp (-r_w * (x0 - a)))
          (Icc a b) x0 := by
        have hsub := (hu_deriv_Fc x0 hx0).sub (hβ1 x0 hx0)
        exact (hsub.mul hexp_deriv).congr_deriv (by simp only [Pi.sub_apply]; ring)
      have hz'_nn : 0 ≤ ((Fc x0 (u x0) - β' x0) - r_w * (u x0 - β x0)) *
          Real.exp (-r_w * (x0 - a)) :=
        deriv_nonneg_at_right_max hax0 hx0.2 hmax_all hz_deriv
      have hclamp_eq : clamp x0 (u x0) = β x0 := by
        dsimp [clamp]
        rw [min_eq_left hβ_lt_u.le, max_eq_right (hαβ x0 hx0)]
      have hFc_le : Fc x0 (u x0) ≤ β' x0 := by
        dsimp [Fc]; rw [hclamp_eq]; exact hβ_sup x0 hx0
      have hz'_neg : ((Fc x0 (u x0) - β' x0) - r_w * (u x0 - β x0)) *
          Real.exp (-r_w * (x0 - a)) < 0 := by
        have hrw : 0 < r_w := by dsimp [r_w]; positivity
        have h1 : Fc x0 (u x0) - β' x0 - r_w * (u x0 - β x0) < 0 := by
          nlinarith [sub_pos.mpr hβ_lt_u]
        exact mul_neg_of_neg_of_pos h1 hexp_pos
      linarith
    intro x hx
    have hzx : z x ≤ 0 := (hmax_all x hx).trans hzx0_le
    have hsub_le : u x - β x ≤ 0 := nonpos_of_mul_nonpos_left hzx (Real.exp_pos _)
    linarith
  have hu_trap : ∀ x ∈ Icc a b, α x ≤ u x ∧ u x ≤ β x := fun x hx => ⟨hu_ge_α x hx, hu_le_β x hx⟩
  have hu_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt u (F x (u x)) (Icc a b) x := by
    intro x hx
    have heq : Fc x (u x) = F x (u x) := by
      dsimp [Fc, clamp]
      rw [clampBar_eq (hu_trap x hx)]
    rw [← heq]
    exact hu_deriv_Fc x hx
  have hu_unique : ∀ v : ℝ → ℝ, v a = u0 →
      (∀ x ∈ Icc a b, α x ≤ v x ∧ v x ≤ β x) →
      (∀ x ∈ Icc a b, HasDerivWithinAt v (F x (v x)) (Icc a b) x) →
      ∀ x ∈ Icc a b, v x = u x := by
    intro v hva hv_trap hv_eq x hx
    have hvC : ContinuousOn v (Icc a b) := fun y hy => (hv_eq y hy).continuousWithinAt
    have h1 : ∀ z ∈ Icc a b, v z ≤ u z :=
      cauchy_strip_comparison hab α β v (fun z => F z (v z)) u (fun z => F z (u z)) F
        hLip hvC huC hv_trap hu_trap hv_eq hu_deriv
        (fun z _ => by simp) (by rw [hva, hua])
    have h2 : ∀ z ∈ Icc a b, u z ≤ v z :=
      cauchy_strip_comparison hab α β u (fun z => F z (u z)) v (fun z => F z (v z)) F
        hLip huC hvC hu_trap hv_trap hu_deriv hv_eq
        (fun z _ => by simp) (by rw [hua, hva])
    exact le_antisymm (h1 x hx) (h2 x hx)
  exact ⟨u, huC, hua, hu_trap, hu_deriv, hu_unique⟩

/-! ### Part 2: General Intersecting-Root Stability-Exchange Cauchy Data & Selection Theorems -/

/-- General data for the intersecting-root stability-exchange Cauchy problem
`ε u' = -h(x, u) ((u - m(x))^2 - d(x)^2) + ε g(x, u, ε)` on `[a, b]` with `a < x0 < b`. -/
structure A1ExchangeCauchyData where
  dom : Domain1D
  x0 : ℝ
  crossing_mem : x0 ∈ dom.interior
  m : ℝ → ℝ
  m' : ℝ → ℝ
  d : ℝ → ℝ
  d' : ℝ → ℝ
  hm1 : ∀ x ∈ dom.closed, HasDerivWithinAt m (m' x) (dom.closed) x
  hd1 : ∀ x ∈ dom.closed, HasDerivWithinAt d (d' x) (dom.closed) x
  hd0 : d x0 = 0
  c_d : ℝ
  hc_d : 0 < c_d
  hd_trans : ∀ x ∈ dom.closed, c_d * |x - x0| ≤ |d x|
  M_slope : ℝ
  hslope_bound : ∀ x ∈ dom.closed, |m' x| + |d' x| ≤ M_slope
  h : ℝ → ℝ → ℝ
  g : ℝ → ℝ → ℝ → ℝ
  h_min : ℝ
  h_max : ℝ
  M_g : ℝ
  R0 : ℝ
  ε0 : ℝ
  L : ℝ≥0
  hh_min : 0 < h_min
  hR0 : 0 < R0
  hε0 : 0 < ε0
  hh_cont : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2)
    {p : ℝ × ℝ | p.1 ∈ dom.closed ∧ m p.1 + |d p.1| ≤ p.2 ∧ p.2 ≤ m p.1 + |d p.1| + R0}
  hh_bounds : ∀ x ∈ dom.closed, ∀ u,
    m x + |d x| ≤ u → u ≤ m x + |d x| + R0 → h x u ∈ Icc h_min h_max
  hg_cont : ∀ ε ∈ Ioc 0 ε0, ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2 ε)
    {p : ℝ × ℝ | p.1 ∈ dom.closed ∧ m p.1 + |d p.1| ≤ p.2 ∧ p.2 ≤ m p.1 + |d p.1| + R0}
  hg_bound : ∀ ε ∈ Ioc 0 ε0, ∀ x ∈ dom.closed, ∀ u,
    m x + |d x| ≤ u → u ≤ m x + |d x| + R0 → |g x u ε| ≤ M_g
  hf_lip : ∀ ε ∈ Ioc 0 ε0, ∀ x ∈ dom.closed, ∀ u1 u2,
    m x + |d x| ≤ u1 → u1 ≤ m x + |d x| + R0 →
    m x + |d x| ≤ u2 → u2 ≤ m x + |d x| + R0 →
    |(-h x u1 * ((u1 - m x) ^ 2 - (d x) ^ 2) + ε * g x u1 ε) -
     (-h x u2 * ((u2 - m x) ^ 2 - (d x) ^ 2) + ε * g x u2 ε)| ≤ (L : ℝ) * |u1 - u2|
  η0 : ℝ
  hη0 : 0 < η0
  hslope_select : ∀ ε ∈ Ioc 0 ε0, ∀ x ∈ dom.closed, ∀ u,
    m x + |d x| ≤ u → u ≤ m x + |d x| + R0 →
    m' x + |d' x| + η0 ≤ g x u ε

abbrev A1ExchangeCauchyData.a (P : A1ExchangeCauchyData) : ℝ := P.dom.a

abbrev A1ExchangeCauchyData.b (P : A1ExchangeCauchyData) : ℝ := P.dom.b

private theorem A1ExchangeCauchyData.hax0 (P : A1ExchangeCauchyData) : P.a < P.x0 :=
  P.crossing_mem.1

private theorem A1ExchangeCauchyData.hx0b (P : A1ExchangeCauchyData) : P.x0 < P.b :=
  P.crossing_mem.2

private theorem A1ExchangeCauchyData.hmC (P : A1ExchangeCauchyData) : ContinuousOn P.m P.dom.closed :=
  fun x hx => (P.hm1 x hx).continuousWithinAt

private theorem A1ExchangeCauchyData.hdC (P : A1ExchangeCauchyData) : ContinuousOn P.d P.dom.closed :=
  fun x hx => (P.hd1 x hx).continuousWithinAt

private theorem A1ExchangeCauchyData.hh_le (P : A1ExchangeCauchyData) : P.h_min ≤ P.h_max := by
  have H := P.hh_bounds P.x0 (Ioo_subset_Icc_self P.crossing_mem) (P.m P.x0 + |P.d P.x0|)
    le_rfl (by linarith [P.hR0])
  exact H.1.trans H.2

private theorem A1ExchangeCauchyData.hM_slope (P : A1ExchangeCauchyData) : 0 ≤ P.M_slope :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (P.hslope_bound _ (Ioo_subset_Icc_self P.crossing_mem))

private theorem A1ExchangeCauchyData.hM_g (P : A1ExchangeCauchyData) : 0 ≤ P.M_g :=
  (abs_nonneg _).trans (P.hg_bound P.ε0 ⟨P.hε0, le_rfl⟩ P.x0
    (Ioo_subset_Icc_self P.crossing_mem) _ le_rfl (by linarith [P.hR0]))

/-- The two reduced roots coincide at the distinguished interior crossing. -/
theorem A1ExchangeCauchyData.roots_at_crossing (P : A1ExchangeCauchyData) :
    P.m P.x0 - P.d P.x0 = P.m P.x0 + P.d P.x0 := by rw [P.hd0]; simp

noncomputable def A1ExchangeCauchyData.Amin (P : A1ExchangeCauchyData) : ℝ :=
  P.η0 / (2 * P.h_max)

noncomputable def A1ExchangeCauchyData.Amax (P : A1ExchangeCauchyData) : ℝ :=
  (P.M_g + P.M_slope + 1) / P.h_min

noncomputable def A1ExchangeCauchyData.lowerBarrier (P : A1ExchangeCauchyData)
    (ε x : ℝ) : ℝ :=
  P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amin * ε)

noncomputable def A1ExchangeCauchyData.upperBarrier (P : A1ExchangeCauchyData)
    (ε x : ℝ) : ℝ :=
  P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amax * ε)

noncomputable def A1ExchangeCauchyData.rhs (P : A1ExchangeCauchyData)
    (ε x u : ℝ) : ℝ :=
  -P.h x u * ((u - P.m x) ^ 2 - (P.d x) ^ 2) + ε * P.g x u ε

private theorem A1ExchangeCauchyData.Amin_pos (P : A1ExchangeCauchyData) : 0 < P.Amin :=
  div_pos P.hη0 (mul_pos two_pos (P.hh_min.trans_le P.hh_le))

private theorem A1ExchangeCauchyData.Amax_pos (P : A1ExchangeCauchyData) : 0 < P.Amax :=
  div_pos (by linarith [P.hM_g, P.hM_slope]) P.hh_min

private theorem A1ExchangeCauchyData.Amin_lt_Amax (P : A1ExchangeCauchyData) :
    P.Amin < P.Amax := by
  have hx0 : P.x0 ∈ Icc P.a P.b := ⟨P.hax0.le, P.hx0b.le⟩
  have hu : P.m P.x0 + |P.d P.x0| ≤ P.m P.x0 + |P.d P.x0| := le_rfl
  have huR : P.m P.x0 + |P.d P.x0| ≤ P.m P.x0 + |P.d P.x0| + P.R0 := by linarith [P.hR0]
  have hsel := P.hslope_select P.ε0 (right_mem_Ioc.mpr P.hε0) P.x0 hx0 (P.m P.x0 + |P.d P.x0|) hu huR
  have hgb := P.hg_bound P.ε0 (right_mem_Ioc.mpr P.hε0) P.x0 hx0 (P.m P.x0 + |P.d P.x0|) hu huR
  have hsb := P.hslope_bound P.x0 hx0
  have hm'_le : -P.m' P.x0 ≤ P.M_slope := by
    have : -P.m' P.x0 ≤ |P.m' P.x0| := neg_le_abs _
    have : |P.m' P.x0| ≤ P.M_slope := by linarith [abs_nonneg (P.d' P.x0)]
    linarith
  have hg_le : P.g P.x0 (P.m P.x0 + |P.d P.x0|) P.ε0 ≤ P.M_g := (le_abs_self _).trans hgb
  have hη_le : P.η0 ≤ P.M_g + P.M_slope := by
    have : 0 ≤ |P.d' P.x0| := abs_nonneg _
    linarith
  have hhmax_pos : 0 < P.h_max := P.hh_min.trans_le P.hh_le
  have h1 : P.η0 / (2 * P.h_max) ≤ (P.M_g + P.M_slope) / (2 * P.h_min) :=
    div_le_div₀ (by linarith [P.hη0]) hη_le (mul_pos two_pos P.hh_min) (by linarith [P.hh_le])
  have h2 : (P.M_g + P.M_slope) / (2 * P.h_min) ≤ (P.M_g + P.M_slope) / P.h_min :=
    div_le_div_of_nonneg_left (by linarith [P.hM_g, P.hM_slope]) P.hh_min (by linarith [P.hh_min])
  have h3 : (P.M_g + P.M_slope) / P.h_min < (P.M_g + P.M_slope + 1) / P.h_min :=
    div_lt_div_of_pos_right (by linarith) P.hh_min
  exact lt_of_le_of_lt (h1.trans h2) h3

private theorem sqrt_branch_deriv_and_bounds (P : A1ExchangeCauchyData) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) :
    let w : ℝ → ℝ := fun x => P.m x + Real.sqrt ((P.d x) ^ 2 + A * ε)
    let w' : ℝ → ℝ := fun x =>
      P.m' x + (P.d x * P.d' x) / Real.sqrt ((P.d x) ^ 2 + A * ε)
    ContinuousOn w (Icc P.a P.b) ∧
    (∀ x ∈ Icc P.a P.b, HasDerivWithinAt w (w' x) (Icc P.a P.b) x) ∧
    (∀ x ∈ Icc P.a P.b,
      P.m x + |P.d x| < w x ∧
      w x - (P.m x + |P.d x|) ≤ Real.sqrt (A * ε) ∧
      (∀ δ > 0, δ ≤ |x - P.x0| → w x - (P.m x + |P.d x|) ≤ A / (2 * P.c_d * δ) * ε) ∧
      (w x - P.m x) ^ 2 - (P.d x) ^ 2 = A * ε ∧
      |w' x - P.m' x| ≤ |P.d' x|) := by
  intro w w'
  have hAε : 0 < A * ε := mul_pos hA hε
  have hbase_pos : ∀ x, 0 < (P.d x) ^ 2 + A * ε := fun x => by linarith [sq_nonneg (P.d x), hAε]
  have hwC : ContinuousOn w (Icc P.a P.b) :=
    P.hmC.add (Real.continuous_sqrt.comp_continuousOn ((P.hdC.pow 2).add continuousOn_const))
  have hw_deriv : ∀ x ∈ Icc P.a P.b, HasDerivWithinAt w (w' x) (Icc P.a P.b) x := by
    intro x hx
    have hsq : HasDerivWithinAt (fun t => (P.d t) ^ 2 + A * ε)
        (2 * P.d x * P.d' x) (Icc P.a P.b) x := by
      have h1 := ((P.hd1 x hx).pow 2).add_const (A * ε)
      exact h1.congr_deriv (by ring)
    have hsqrt : HasDerivWithinAt (fun t => Real.sqrt ((P.d t) ^ 2 + A * ε))
        ((2 * P.d x * P.d' x) / (2 * Real.sqrt ((P.d x) ^ 2 + A * ε))) (Icc P.a P.b) x :=
      hsq.sqrt (hbase_pos x).ne'
    have hsum := (P.hm1 x hx).add hsqrt
    refine hsum.congr_deriv ?_
    dsimp [w']
    have hr_ne : Real.sqrt ((P.d x) ^ 2 + A * ε) ≠ 0 := (Real.sqrt_pos.mpr (hbase_pos x)).ne'
    field_simp [hr_ne]
  refine ⟨hwC, hw_deriv, fun x hx => ?_⟩
  let r : ℝ := Real.sqrt ((P.d x) ^ 2 + A * ε)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (hbase_pos x)
  have hr_sq : r ^ 2 = (P.d x) ^ 2 + A * ε := Real.sq_sqrt (hbase_pos x).le
  have hd_lt_r : |P.d x| < r := by
    have h1 : |P.d x| ^ 2 < r ^ 2 := by rw [sq_abs, hr_sq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le h1
  have hw_gt : P.m x + |P.d x| < w x := by dsimp [w]; linarith
  have hw_sub_sqrt : w x - (P.m x + |P.d x|) ≤ Real.sqrt (A * ε) := by
    have hsum_sq : r ^ 2 ≤ (|P.d x| + Real.sqrt (A * ε)) ^ 2 := by
      rw [hr_sq, add_sq, sq_abs, Real.sq_sqrt hAε.le]
      nlinarith [abs_nonneg (P.d x), Real.sqrt_nonneg (A * ε)]
    have h_le : r ≤ |P.d x| + Real.sqrt (A * ε) :=
      le_of_pow_le_pow_left₀ (by norm_num) (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hsum_sq
    dsimp [w]
    linarith
  have hw_far : ∀ δ > 0, δ ≤ |x - P.x0| → w x - (P.m x + |P.d x|) ≤ A / (2 * P.c_d * δ) * ε := by
    intro δ hδ hδx
    have hdx_ge : P.c_d * δ ≤ |P.d x| :=
      (mul_le_mul_of_nonneg_left hδx P.hc_d.le).trans (P.hd_trans x hx)
    have hden_pos : 0 < 2 * P.c_d * δ := mul_pos (mul_pos two_pos P.hc_d) hδ
    have hden_le : 2 * P.c_d * δ ≤ r + |P.d x| := by linarith
    have hprod : (r - |P.d x|) * (r + |P.d x|) = A * ε := by
      calc
        (r - |P.d x|) * (r + |P.d x|) = r ^ 2 - |P.d x| ^ 2 := by ring
        _ = ((P.d x) ^ 2 + A * ε) - (P.d x) ^ 2 := by rw [hr_sq, sq_abs]
        _ = A * ε := by ring
    have h_eq : r - |P.d x| = A * ε / (r + |P.d x|) := by
      rw [← hprod, mul_div_cancel_right₀ _ (by linarith : r + |P.d x| ≠ 0)]
    have h_le : A * ε / (r + |P.d x|) ≤ A * ε / (2 * P.c_d * δ) :=
      div_le_div_of_nonneg_left hAε.le hden_pos hden_le
    dsimp [w]
    linarith [show A * ε / (2 * P.c_d * δ) = A / (2 * P.c_d * δ) * ε by ring]
  have hsq_eq : (w x - P.m x) ^ 2 - (P.d x) ^ 2 = A * ε := by
    dsimp [w]
    rw [add_sub_cancel_left]
    linarith [hr_sq]
  have hslope_le : |w' x - P.m' x| ≤ |P.d' x| := by
    have heq : w' x - P.m' x = (P.d x / r) * P.d' x := by dsimp [w']; ring
    have hdr_le : |P.d x / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos]
      exact div_le_one_of_le₀ hd_lt_r.le hr_pos.le
    rw [heq, abs_mul]
    calc
      |P.d x / r| * |P.d' x| ≤ 1 * |P.d' x| :=
        mul_le_mul_of_nonneg_right hdr_le (abs_nonneg _)
      _ = |P.d' x| := one_mul _
  exact ⟨hw_gt, hw_sub_sqrt, hw_far, hsq_eq, hslope_le⟩

theorem a1_cauchy_exchange_selection (P : A1ExchangeCauchyData) :
    ∃ ε_star ∈ Ioc (0 : ℝ) P.ε0, ∀ ε ∈ Ioc (0 : ℝ) ε_star, ∀ ua : ℝ,
      P.lowerBarrier ε P.a ≤ ua → ua ≤ P.upperBarrier ε P.a →
      ∃ u : ℝ → ℝ,
        ContinuousOn u (Icc P.a P.b) ∧
        u P.a = ua ∧
        (∀ x ∈ Icc P.a P.b, P.lowerBarrier ε x ≤ u x ∧ u x ≤ P.upperBarrier ε x) ∧
        (∀ x ∈ Icc P.a P.b, HasDerivWithinAt u (P.rhs ε x (u x) / ε) (Icc P.a P.b) x) ∧
        (∀ v : ℝ → ℝ, v P.a = ua →
          (∀ x ∈ Icc P.a P.b, P.lowerBarrier ε x ≤ v x ∧ v x ≤ P.upperBarrier ε x) →
          (∀ x ∈ Icc P.a P.b, HasDerivWithinAt v (P.rhs ε x (v x) / ε) (Icc P.a P.b) x) →
          ∀ x ∈ Icc P.a P.b, v x = u x) ∧
        (∀ x ∈ Icc P.a P.b,
          0 < u x - (P.m x + |P.d x|) ∧
          u x - (P.m x + |P.d x|) ≤ Real.sqrt (P.Amax * ε)) ∧
        (∀ δ > 0, ∀ x ∈ Icc P.a P.b, δ ≤ |x - P.x0| →
          0 < u x - (P.m x + |P.d x|) ∧
          u x - (P.m x + |P.d x|) ≤ P.Amax / (2 * P.c_d * δ) * ε) := by
  have hAmax : 0 < P.Amax := P.Amax_pos
  have hAmin : 0 < P.Amin := P.Amin_pos
  have hAmin_lt : P.Amin < P.Amax := P.Amin_lt_Amax
  let ε_star : ℝ := min P.ε0 (P.R0 ^ 2 / P.Amax)
  have hε_star_pos : 0 < ε_star :=
    lt_min P.hε0 (div_pos (sq_pos_of_pos P.hR0) hAmax)
  refine ⟨ε_star, ⟨hε_star_pos, min_le_left _ _⟩, fun ε hε ua hua_l hua_u => ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le_ε0 : ε ≤ P.ε0 := hε.2.trans (min_le_left _ _)
  have hε_in : ε ∈ Ioc 0 P.ε0 := ⟨hε_pos, hε_le_ε0⟩
  have hAmax_ε_le : P.Amax * ε ≤ P.R0 ^ 2 := by
    have : ε ≤ P.R0 ^ 2 / P.Amax := hε.2.trans (min_le_right _ _)
    exact (le_div_iff₀' hAmax).mp this
  have hsqrt_le_R0 : Real.sqrt (P.Amax * ε) ≤ P.R0 :=
    (Real.sqrt_le_sqrt hAmax_ε_le).trans_eq (Real.sqrt_sq P.hR0.le)
  have hα_info := sqrt_branch_deriv_and_bounds P hAmin hε_pos
  have hβ_info := sqrt_branch_deriv_and_bounds P hAmax hε_pos
  let α : ℝ → ℝ := P.lowerBarrier ε
  let β : ℝ → ℝ := P.upperBarrier ε
  let α' : ℝ → ℝ := fun x => P.m' x + (P.d x * P.d' x) / Real.sqrt ((P.d x) ^ 2 + P.Amin * ε)
  let β' : ℝ → ℝ := fun x => P.m' x + (P.d x * P.d' x) / Real.sqrt ((P.d x) ^ 2 + P.Amax * ε)
  have hαβ : ∀ x ∈ Icc P.a P.b, α x ≤ β x := by
    intro x _
    dsimp [α, β, A1ExchangeCauchyData.lowerBarrier, A1ExchangeCauchyData.upperBarrier]
    have hrad : (P.d x) ^ 2 + P.Amin * ε ≤ (P.d x) ^ 2 + P.Amax * ε := by
      linarith [mul_le_mul_of_nonneg_right hAmin_lt.le hε_pos.le]
    have hsq := Real.sqrt_le_sqrt hrad
    linarith only [hsq]
  have hα_in_S : ∀ x ∈ Icc P.a P.b,
      P.m x + |P.d x| ≤ α x ∧ α x ≤ P.m x + |P.d x| + P.R0 := by
    intro x hx
    have hi := hα_info.2.2 x hx
    have hsqrt_mono : Real.sqrt (P.Amin * ε) ≤ Real.sqrt (P.Amax * ε) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAmin_lt.le hε_pos.le)
    change P.m x + |P.d x| ≤ P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amin * ε) ∧
      P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amin * ε) ≤ P.m x + |P.d x| + P.R0
    exact ⟨hi.1.le, by linarith [hi.2.1, hsqrt_mono, hsqrt_le_R0]⟩
  have hβ_in_S : ∀ x ∈ Icc P.a P.b,
      P.m x + |P.d x| ≤ β x ∧ β x ≤ P.m x + |P.d x| + P.R0 := by
    intro x hx
    have hi := hβ_info.2.2 x hx
    change P.m x + |P.d x| ≤ P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amax * ε) ∧
      P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amax * ε) ≤ P.m x + |P.d x| + P.R0
    exact ⟨hi.1.le, by linarith [hi.2.1, hsqrt_le_R0]⟩
  let F : ℝ → ℝ → ℝ := fun x u => P.rhs ε x u / ε
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc P.a P.b ∧ p.2 ∈ Icc (α p.1) (β p.1)} := by
    let S_P : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Icc P.a P.b ∧ P.m p.1 + |P.d p.1| ≤ p.2 ∧ p.2 ≤ P.m p.1 + |P.d p.1| + P.R0}
    have hsub : {p : ℝ × ℝ | p.1 ∈ Icc P.a P.b ∧ p.2 ∈ Icc (α p.1) (β p.1)} ⊆ S_P := by
      intro p hp
      exact ⟨hp.1, (hα_in_S p.1 hp.1).1.trans hp.2.1, hp.2.2.trans (hβ_in_S p.1 hp.1).2⟩
    have hm_fst : ContinuousOn (fun p : ℝ × ℝ => P.m p.1) S_P :=
      P.hmC.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hd_fst : ContinuousOn (fun p : ℝ × ℝ => P.d p.1) S_P :=
      P.hdC.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hrhs_cont : ContinuousOn (fun p : ℝ × ℝ => P.rhs ε p.1 p.2) S_P := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ =>
          -P.h p.1 p.2 * ((p.2 - P.m p.1) ^ 2 - (P.d p.1) ^ 2)) S_P :=
        P.hh_cont.neg.mul (((continuousOn_snd.sub hm_fst).pow 2).sub (hd_fst.pow 2))
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ε * P.g p.1 p.2 ε) S_P :=
        continuousOn_const.mul (P.hg_cont ε hε_in)
      exact h1.add h2
    exact (hrhs_cont.div_const ε).mono hsub
  have hLip : ∀ x ∈ Icc P.a P.b, ∀ y1 y2,
      α x ≤ y1 → y1 ≤ β x → α x ≤ y2 → y2 ≤ β x → |F x y1 - F x y2| ≤ (P.L / ε) * |y1 - y2| := by
    intro x hx y1 y2 hy1_l hy1_u hy2_l hy2_u
    have hy1_S : P.m x + |P.d x| ≤ y1 ∧ y1 ≤ P.m x + |P.d x| + P.R0 :=
      ⟨(hα_in_S x hx).1.trans hy1_l, hy1_u.trans (hβ_in_S x hx).2⟩
    have hy2_S : P.m x + |P.d x| ≤ y2 ∧ y2 ≤ P.m x + |P.d x| + P.R0 :=
      ⟨(hα_in_S x hx).1.trans hy2_l, hy2_u.trans (hβ_in_S x hx).2⟩
    have hfl := P.hf_lip ε hε_in x hx y1 y2 hy1_S.1 hy1_S.2 hy2_S.1 hy2_S.2
    dsimp [F, A1ExchangeCauchyData.rhs]
    rw [← sub_div, abs_div, abs_of_pos hε_pos]
    calc
      |(-P.h x y1 * ((y1 - P.m x) ^ 2 - P.d x ^ 2) + ε * P.g x y1 ε) -
          (-P.h x y2 * ((y2 - P.m x) ^ 2 - P.d x ^ 2) + ε * P.g x y2 ε)| / ε
        ≤ ((P.L : ℝ) * |y1 - y2|) / ε := div_le_div_of_nonneg_right hfl hε_pos.le
      _ = P.L / ε * |y1 - y2| := by ring
  have hα_sub : ∀ x ∈ Icc P.a P.b, α' x ≤ F x (α x) := by
    intro x hx
    have hi := hα_info.2.2 x hx
    have hαS := hα_in_S x hx
    have hhb := P.hh_bounds x hx (α x) hαS.1 hαS.2
    have hsel := P.hslope_select ε hε_in x hx (α x) hαS.1 hαS.2
    have hα'_le : α' x ≤ P.m' x + |P.d' x| := by
      have : α' x - P.m' x ≤ |P.d' x| := (le_abs_self _).trans hi.2.2.2.2
      linarith
    have hF_eq : F x (α x) = -P.h x (α x) * P.Amin + P.g x (α x) ε := by
      dsimp [F, A1ExchangeCauchyData.rhs]
      change (-P.h x (α x) * ((P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amin * ε) - P.m x) ^ 2 -
        P.d x ^ 2) + ε * P.g x (α x) ε) / ε = _
      rw [hi.2.2.2.1]
      field_simp [hε_pos.ne']
    have hh_Amin : P.h x (α x) * P.Amin ≤ P.η0 / 2 := by
      have h1 : P.h x (α x) * P.Amin ≤ P.h_max * P.Amin :=
        mul_le_mul_of_nonneg_right hhb.2 hAmin.le
      have h2 : P.h_max * P.Amin = P.η0 / 2 := by
        dsimp [A1ExchangeCauchyData.Amin]
        have hhmax_ne : P.h_max ≠ 0 := (P.hh_min.trans_le P.hh_le).ne'
        field_simp [hhmax_ne]
      linarith
    rw [hF_eq]
    linarith [P.hη0]
  have hβ_sup : ∀ x ∈ Icc P.a P.b, F x (β x) ≤ β' x := by
    intro x hx
    have hi := hβ_info.2.2 x hx
    have hβS := hβ_in_S x hx
    have hhb := P.hh_bounds x hx (β x) hβS.1 hβS.2
    have hgb := P.hg_bound ε hε_in x hx (β x) hβS.1 hβS.2
    have hsb := P.hslope_bound x hx
    have hβ'_ge : -P.M_slope ≤ β' x := by
      have h1 : -(β' x - P.m' x) ≤ |P.d' x| := (neg_le_abs _).trans hi.2.2.2.2
      have h2 : -P.m' x ≤ |P.m' x| := neg_le_abs _
      linarith
    have hF_eq : F x (β x) = -P.h x (β x) * P.Amax + P.g x (β x) ε := by
      dsimp [F, A1ExchangeCauchyData.rhs]
      change (-P.h x (β x) * ((P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amax * ε) - P.m x) ^ 2 -
        P.d x ^ 2) + ε * P.g x (β x) ε) / ε = _
      rw [hi.2.2.2.1]
      field_simp [hε_pos.ne']
    have hh_Amax : P.M_g + P.M_slope + 1 ≤ P.h x (β x) * P.Amax := by
      have h1 : P.h_min * P.Amax ≤ P.h x (β x) * P.Amax :=
        mul_le_mul_of_nonneg_right hhb.1 hAmax.le
      have h2 : P.h_min * P.Amax = P.M_g + P.M_slope + 1 := by
        dsimp [A1ExchangeCauchyData.Amax]
        field_simp [P.hh_min.ne']
      linarith
    have hg_le : P.g x (β x) ε ≤ P.M_g := (le_abs_self _).trans hgb
    rw [hF_eq]
    linarith
  have hhab : P.a < P.b := P.hax0.trans P.hx0b
  obtain ⟨u, huC, hua, hu_trap, hu_deriv, hu_unique⟩ :=
    cauchy_strip_comparison_and_existence_unique (L := ⟨(P.L : ℝ) / ε, div_nonneg P.L.2 hε_pos.le⟩) hhab α α' β β' F
      hαβ hα_info.2.1 hβ_info.2.1 hF_cont
      hLip hα_sub hβ_sup ⟨hua_l, hua_u⟩
  refine ⟨u, huC, hua, hu_trap, hu_deriv, hu_unique, ?_, ?_⟩
  · intro x hx
    have hlo := (hα_info.2.2 x hx).1
    have hup := (hβ_info.2.2 x hx).2.1
    have htr := hu_trap x hx
    dsimp [α, β, A1ExchangeCauchyData.lowerBarrier, A1ExchangeCauchyData.upperBarrier] at htr
    exact ⟨by linarith, by linarith⟩
  · intro δ hδ x hx hδx
    have hlo := (hα_info.2.2 x hx).1
    have hup := (hβ_info.2.2 x hx).2.2.1 δ hδ hδx
    have htr := hu_trap x hx
    dsimp [α, β, A1ExchangeCauchyData.lowerBarrier, A1ExchangeCauchyData.upperBarrier] at htr
    exact ⟨by linarith, by linarith⟩

theorem a1_cauchy_exchange_with_initial_layer
    (P : A1ExchangeCauchyData) (Δ0 : ℝ) (hΔ0 : 0 < Δ0) (hwidth : Δ0 < P.R0) :
    let Amax' := (P.M_g + P.M_slope + 2) / P.h_min
    let kap := P.h_min * P.c_d * (P.x0 - P.a)
    ∃ ε_star ∈ Ioc (0 : ℝ) P.ε0, ∀ ε ∈ Ioc (0 : ℝ) ε_star, ∀ ua : ℝ,
      P.lowerBarrier ε P.a ≤ ua → ua ≤ P.upperBarrier ε P.a + Δ0 →
      let β_tilde : ℝ → ℝ := fun x =>
        P.m x + Real.sqrt ((P.d x) ^ 2 + Amax' * ε) + Δ0 * Real.exp (-kap * (x - P.a) / ε)
      ∃ u : ℝ → ℝ,
        ContinuousOn u (Icc P.a P.b) ∧
        u P.a = ua ∧
        (∀ x ∈ Icc P.a P.b, P.lowerBarrier ε x ≤ u x ∧ u x ≤ β_tilde x) ∧
        (∀ x ∈ Icc P.a P.b, HasDerivWithinAt u (P.rhs ε x (u x) / ε) (Icc P.a P.b) x) ∧
        (∀ v : ℝ → ℝ, v P.a = ua →
          (∀ x ∈ Icc P.a P.b, P.lowerBarrier ε x ≤ v x ∧ v x ≤ β_tilde x) →
          (∀ x ∈ Icc P.a P.b, HasDerivWithinAt v (P.rhs ε x (v x) / ε) (Icc P.a P.b) x) →
          ∀ x ∈ Icc P.a P.b, v x = u x) ∧
        (∀ δ > 0, ∀ x ∈ Icc (P.a + δ) P.b,
          0 < u x - (P.m x + |P.d x|) ∧
          u x - (P.m x + |P.d x|) ≤ Real.sqrt (Amax' * ε) + Δ0 * Real.exp (-kap * δ / ε)) := by
  intro Amax' kap
  have hAmax' : 0 < Amax' := div_pos (by linarith [P.hM_g, P.hM_slope]) P.hh_min
  have hAmin : 0 < P.Amin := P.Amin_pos
  have hAmax : 0 < P.Amax := P.Amax_pos
  have hAmax_lt : P.Amax < Amax' := by
    dsimp [Amax', A1ExchangeCauchyData.Amax]
    exact div_lt_div_of_pos_right (by linarith) P.hh_min
  have hAmin_lt : P.Amin < Amax' := P.Amin_lt_Amax.trans hAmax_lt
  have hxa : 0 < P.x0 - P.a := sub_pos.mpr P.hax0
  have hkap : 0 < kap := mul_pos (mul_pos P.hh_min P.hc_d) hxa
  -- Explicit ε_star ensuring: (1) √(Amax' * ε) ≤ R0 - Δ0, (2) for x ≥ (a + x0)/2, kap * E(x) ≤ ε
  let ε1 : ℝ := (P.R0 - Δ0) ^ 2 / Amax'
  let ε2 : ℝ := kap * (P.x0 - P.a) ^ 2 / (8 * Δ0)
  let ε_star : ℝ := min P.ε0 (min ε1 ε2)
  have hε1 : 0 < ε1 := div_pos (sq_pos_of_pos (sub_pos.mpr hwidth)) hAmax'
  have hε2 : 0 < ε2 := div_pos (mul_pos hkap (sq_pos_of_pos hxa)) (mul_pos (by norm_num) hΔ0)
  have hε_star : 0 < ε_star := lt_min P.hε0 (lt_min hε1 hε2)
  refine ⟨ε_star, ⟨hε_star, min_le_left _ _⟩, fun ε hε ua hua_l hua_u => ?_⟩
  intro β_tilde
  have hε_pos : 0 < ε := hε.1
  have hε_le_ε0 : ε ≤ P.ε0 := hε.2.trans (min_le_left _ _)
  have hε_in : ε ∈ Ioc 0 P.ε0 := ⟨hε_pos, hε_le_ε0⟩
  have hε_le_1 : ε ≤ ε1 := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_2 : ε ≤ ε2 := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAmax'_ε_le : Amax' * ε ≤ (P.R0 - Δ0) ^ 2 := (le_div_iff₀' hAmax').mp hε_le_1
  have hsqrt_le_R0 : Real.sqrt (Amax' * ε) ≤ P.R0 - Δ0 :=
    (Real.sqrt_le_sqrt hAmax'_ε_le).trans_eq (Real.sqrt_sq (sub_nonneg.mpr hwidth.le))
  have hα_info := sqrt_branch_deriv_and_bounds P hAmin hε_pos
  have hr_info := sqrt_branch_deriv_and_bounds P hAmax' hε_pos
  let α : ℝ → ℝ := P.lowerBarrier ε
  let α' : ℝ → ℝ := fun x => P.m' x + (P.d x * P.d' x) / Real.sqrt ((P.d x) ^ 2 + P.Amin * ε)
  let r : ℝ → ℝ := fun x => Real.sqrt ((P.d x) ^ 2 + Amax' * ε)
  let E : ℝ → ℝ := fun x => Δ0 * Real.exp (-kap * (x - P.a) / ε)
  let β_tilde' : ℝ → ℝ := fun x =>
    P.m' x + (P.d x * P.d' x) / r x - (kap / ε) * E x
  have hβ_deriv : ∀ x ∈ Icc P.a P.b, HasDerivWithinAt β_tilde (β_tilde' x) (Icc P.a P.b) x := by
    intro x hx
    have hE_deriv : HasDerivWithinAt E (-(kap / ε) * E x) (Icc P.a P.b) x := by
      have hlin : HasDerivWithinAt (fun t => -kap * (t - P.a) / ε) (-kap / ε) (Icc P.a P.b) x := by
        simpa using (((hasDerivWithinAt_id x (Icc P.a P.b)).sub_const P.a).const_mul (-kap)).div_const ε
      have hexp := hlin.exp.const_mul Δ0
      exact hexp.congr_deriv (by dsimp [E]; ring)
    have hsum := (hr_info.2.1 x hx).add hE_deriv
    exact hsum.congr_deriv (by dsimp [β_tilde', r]; ring)
  have hE_bounds : ∀ x ∈ Icc P.a P.b, 0 < E x ∧ E x ≤ Δ0 := by
    intro x hx
    have hexp_pos : 0 < Real.exp (-kap * (x - P.a) / ε) := Real.exp_pos _
    have harg_nonpos : -kap * (x - P.a) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hkap.le)
        (sub_nonneg.mpr hx.1)) hε_pos.le
    have hexp_le1 : Real.exp (-kap * (x - P.a) / ε) ≤ 1 := Real.exp_le_one_iff.mpr harg_nonpos
    exact ⟨mul_pos hΔ0 hexp_pos, by dsimp [E]; nlinarith⟩
  have hαβ : ∀ x ∈ Icc P.a P.b, α x ≤ β_tilde x := by
    intro x hx
    have hE_pos := (hE_bounds x hx).1
    have h1 : Real.sqrt ((P.d x) ^ 2 + P.Amin * ε) ≤ r x :=
      Real.sqrt_le_sqrt (by nlinarith [hAmin_lt, hε_pos])
    dsimp [α, A1ExchangeCauchyData.lowerBarrier, β_tilde, r, E]
    linarith
  have hα_in_P : ∀ x ∈ Icc P.a P.b,
      P.m x + |P.d x| ≤ α x ∧ α x ≤ P.m x + |P.d x| + P.R0 := by
    intro x hx
    have hi := hα_info.2.2 x hx
    have hsqrt_mono : Real.sqrt (P.Amin * ε) ≤ Real.sqrt (Amax' * ε) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAmin_lt.le hε_pos.le)
    change P.m x + |P.d x| ≤ P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amin * ε) ∧
      P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amin * ε) ≤ P.m x + |P.d x| + P.R0
    exact ⟨hi.1.le, by linarith [hi.2.1, hsqrt_mono, hsqrt_le_R0]⟩
  have hα_in_ext : ∀ x ∈ Icc P.a P.b,
      P.m x + |P.d x| ≤ α x ∧ α x ≤ P.m x + |P.d x| + P.R0 := fun x hx =>
    ⟨(hα_in_P x hx).1, by linarith [(hα_in_P x hx).2, hΔ0]⟩
  have hβ_in_ext : ∀ x ∈ Icc P.a P.b,
      P.m x + |P.d x| ≤ β_tilde x ∧ β_tilde x ≤ P.m x + |P.d x| + P.R0 := by
    intro x hx
    have hi := hr_info.2.2 x hx
    have hE := hE_bounds x hx
    dsimp [β_tilde, E]
    exact ⟨by linarith [hi.1, hE.1], by linarith [hi.2.1, hsqrt_le_R0, hE.2]⟩
  let F : ℝ → ℝ → ℝ := fun x u => P.rhs ε x u / ε
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc P.a P.b ∧ p.2 ∈ Icc (α p.1) (β_tilde p.1)} := by
    let S_ext : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Icc P.a P.b ∧
        P.m p.1 + |P.d p.1| ≤ p.2 ∧ p.2 ≤ P.m p.1 + |P.d p.1| + P.R0}
    have hsub : {p : ℝ × ℝ | p.1 ∈ Icc P.a P.b ∧ p.2 ∈ Icc (α p.1) (β_tilde p.1)} ⊆ S_ext := by
      intro p hp
      exact ⟨hp.1, (hα_in_ext p.1 hp.1).1.trans hp.2.1, hp.2.2.trans (hβ_in_ext p.1 hp.1).2⟩
    have hm_fst : ContinuousOn (fun p : ℝ × ℝ => P.m p.1) S_ext :=
      P.hmC.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hd_fst : ContinuousOn (fun p : ℝ × ℝ => P.d p.1) S_ext :=
      P.hdC.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hrhs_cont : ContinuousOn (fun p : ℝ × ℝ => P.rhs ε p.1 p.2) S_ext := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ =>
          -P.h p.1 p.2 * ((p.2 - P.m p.1) ^ 2 - (P.d p.1) ^ 2)) S_ext :=
        P.hh_cont.neg.mul (((continuousOn_snd.sub hm_fst).pow 2).sub (hd_fst.pow 2))
      have h2 : ContinuousOn (fun p : ℝ × ℝ => ε * P.g p.1 p.2 ε) S_ext :=
        continuousOn_const.mul (P.hg_cont ε hε_in)
      exact h1.add h2
    exact (hrhs_cont.div_const ε).mono hsub
  have hLip : ∀ x ∈ Icc P.a P.b, ∀ y1 y2,
      α x ≤ y1 → y1 ≤ β_tilde x → α x ≤ y2 → y2 ≤ β_tilde x →
      |F x y1 - F x y2| ≤ ((P.L : ℝ) / ε) * |y1 - y2| := by
    intro x hx y1 y2 hy1_l hy1_u hy2_l hy2_u
    have hy1_S : P.m x + |P.d x| ≤ y1 ∧ y1 ≤ P.m x + |P.d x| + P.R0 :=
      ⟨(hα_in_ext x hx).1.trans hy1_l, hy1_u.trans (hβ_in_ext x hx).2⟩
    have hy2_S : P.m x + |P.d x| ≤ y2 ∧ y2 ≤ P.m x + |P.d x| + P.R0 :=
      ⟨(hα_in_ext x hx).1.trans hy2_l, hy2_u.trans (hβ_in_ext x hx).2⟩
    have hfl := P.hf_lip ε hε_in x hx y1 y2 hy1_S.1 hy1_S.2 hy2_S.1 hy2_S.2
    dsimp [F]
    rw [← sub_div, abs_div, abs_of_pos hε_pos]
    calc
      |P.rhs ε x y1 - P.rhs ε x y2| / ε ≤ ((P.L : ℝ) * |y1 - y2|) / ε :=
        div_le_div_of_nonneg_right hfl hε_pos.le
      _ = (P.L : ℝ) / ε * |y1 - y2| := by ring
  have hα_sub : ∀ x ∈ Icc P.a P.b, α' x ≤ F x (α x) := by
    intro x hx
    have hi := hα_info.2.2 x hx
    have hαS := hα_in_P x hx
    have hhb := P.hh_bounds x hx (α x) hαS.1 hαS.2
    have hsel := P.hslope_select ε hε_in x hx (α x) hαS.1 hαS.2
    have hα'_le : α' x ≤ P.m' x + |P.d' x| := by
      have : α' x - P.m' x ≤ |P.d' x| := (le_abs_self _).trans hi.2.2.2.2
      linarith
    have hF_eq : F x (α x) = -P.h x (α x) * P.Amin + P.g x (α x) ε := by
      dsimp [F, A1ExchangeCauchyData.rhs]
      change (-P.h x (α x) * ((P.m x + Real.sqrt ((P.d x) ^ 2 + P.Amin * ε) - P.m x) ^ 2 -
        P.d x ^ 2) + ε * P.g x (α x) ε) / ε = _
      rw [hi.2.2.2.1]
      field_simp [hε_pos.ne']
    have hh_Amin : P.h x (α x) * P.Amin ≤ P.η0 / 2 := by
      have h1 : P.h x (α x) * P.Amin ≤ P.h_max * P.Amin :=
        mul_le_mul_of_nonneg_right hhb.2 hAmin.le
      have h2 : P.h_max * P.Amin = P.η0 / 2 := by
        dsimp [A1ExchangeCauchyData.Amin]
        have hhmax_ne : P.h_max ≠ 0 := (P.hh_min.trans_le P.hh_le).ne'
        field_simp [hhmax_ne]
      linarith
    rw [hF_eq]
    linarith [P.hη0]
  have hβ_sup : ∀ x ∈ Icc P.a P.b, F x (β_tilde x) ≤ β_tilde' x := by
    intro x hx
    have hi := hr_info.2.2 x hx
    have hβS := hβ_in_ext x hx
    have hhb := P.hh_bounds x hx (β_tilde x) hβS.1 hβS.2
    have hgb := P.hg_bound ε hε_in x hx (β_tilde x) hβS.1 hβS.2
    have hsb := P.hslope_bound x hx
    have hE := hE_bounds x hx
    have hr_pos : 0 < r x := Real.sqrt_pos.mpr (by linarith [sq_nonneg (P.d x), mul_pos hAmax' hε_pos])
    have hβ_sq : (β_tilde x - P.m x) ^ 2 - (P.d x) ^ 2 =
        Amax' * ε + 2 * r x * E x + (E x) ^ 2 := by
      have h1 : β_tilde x - P.m x = r x + E x := by dsimp [β_tilde, r, E]; ring
      rw [h1, add_sq]
      linarith [hi.2.2.2.1]
    have hF_le : F x (β_tilde x) ≤
        -(P.M_slope + 2) - 2 * P.h_min * r x * (E x / ε) := by
      have hF_eq : F x (β_tilde x) =
          -P.h x (β_tilde x) * (Amax' + 2 * r x * (E x / ε) + (E x) ^ 2 / ε) +
            P.g x (β_tilde x) ε := by
        dsimp [F, A1ExchangeCauchyData.rhs]
        rw [hβ_sq]
        field_simp [hε_pos.ne']
      have hh_Amax' : P.M_g + P.M_slope + 2 ≤ P.h x (β_tilde x) * Amax' := by
        have h1 : P.h_min * Amax' ≤ P.h x (β_tilde x) * Amax' :=
          mul_le_mul_of_nonneg_right hhb.1 hAmax'.le
        have h2 : P.h_min * Amax' = P.M_g + P.M_slope + 2 := by
          dsimp [Amax']; field_simp [P.hh_min.ne']
        linarith only [h1, h2]
      have hh_rE : P.h_min * (2 * r x * (E x / ε)) ≤
          P.h x (β_tilde x) * (2 * r x * (E x / ε)) :=
        mul_le_mul_of_nonneg_right hhb.1
          (mul_nonneg (mul_nonneg zero_le_two hr_pos.le) (div_nonneg hE.1.le hε_pos.le))
      have hh_E2 : 0 ≤ P.h x (β_tilde x) * ((E x) ^ 2 / ε) :=
        mul_nonneg (P.hh_min.le.trans hhb.1) (div_nonneg (sq_nonneg _) hε_pos.le)
      have hg_le : P.g x (β_tilde x) ε ≤ P.M_g := (le_abs_self _).trans hgb
      have h_expand : -P.h x (β_tilde x) * (Amax' + 2 * r x * (E x / ε) + (E x) ^ 2 / ε) =
          -(P.h x (β_tilde x) * Amax') - P.h x (β_tilde x) * (2 * r x * (E x / ε)) -
            P.h x (β_tilde x) * ((E x) ^ 2 / ε) := by ring
      have hr_assoc : P.h_min * (2 * r x * (E x / ε)) = 2 * P.h_min * r x * (E x / ε) := by ring
      linarith only [hF_eq, hh_Amax', hh_rE, hh_E2, hg_le, h_expand, hr_assoc]
    have hβ'_ge : -P.M_slope - kap * (E x / ε) ≤ β_tilde' x := by
      have h1 : -(P.m' x + (P.d x * P.d' x) / r x) ≤ |P.m' x| + |P.d' x| := by
        have ha : -P.m' x ≤ |P.m' x| := neg_le_abs _
        have hb0 := hi.2.2.2.2
        dsimp only at hb0
        rw [add_sub_cancel_left] at hb0
        have hb : -((P.d x * P.d' x) / r x) ≤ |P.d' x| := (neg_le_abs _).trans (by simpa [r] using hb0)
        linarith only [ha, hb]
      have hkap_mul : kap * (E x / ε) = (kap / ε) * E x := by ring
      dsimp [β_tilde']
      linarith only [hsb, h1, hkap_mul]
    have hkap_abs : kap * (E x / ε) ≤ 2 + 2 * P.h_min * r x * (E x / ε) := by
      rcases le_total x ((P.a + P.x0) / 2) with hx_left | hx_right
      · have hdist : (P.x0 - P.a) / 2 ≤ |x - P.x0| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have hdr : P.c_d * ((P.x0 - P.a) / 2) ≤ r x := by
          have hd_le : |P.d x| ≤ r x := by
            have := hi.1
            dsimp only at this
            linarith only [this]
          have ht := P.hd_trans x hx
          exact ((mul_le_mul_of_nonneg_left hdist P.hc_d.le).trans ht).trans hd_le
        have hmul := mul_le_mul_of_nonneg_right hdr (mul_nonneg (mul_nonneg zero_le_two P.hh_min.le)
          (div_nonneg hE.1.le hε_pos.le))
        have hkap_eq : P.c_d * ((P.x0 - P.a) / 2) * (2 * P.h_min * (E x / ε)) =
            kap * (E x / ε) := by
          dsimp [kap]; ring
        have hr_eq : r x * (2 * P.h_min * (E x / ε)) = 2 * P.h_min * r x * (E x / ε) := by ring
        linarith only [hmul, hkap_eq, hr_eq]
      · have hxa2 : (P.x0 - P.a) / 2 ≤ x - P.a := by linarith
        let z : ℝ := kap * (P.x0 - P.a) / (2 * ε)
        have hz_pos : 0 < z := div_pos (mul_pos hkap hxa) (mul_pos two_pos hε_pos)
        have hexp_ge : z ^ 2 / 2 ≤ Real.exp z := by
          have hsum := Real.sum_le_exp_of_nonneg hz_pos.le 3
          have hmem : 2 ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
          have hsingle := Finset.single_le_sum (f := fun i => z ^ i / ↑i.factorial)
            (fun i _ => div_nonneg (pow_nonneg hz_pos.le i) (Nat.cast_nonneg _)) hmem
          simpa using hsingle.trans hsum
        have hexp_le_E : E x ≤ Δ0 * Real.exp (-z) := by
          dsimp [E]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hΔ0.le
          have h1 : kap * ((P.x0 - P.a) / 2) ≤ kap * (x - P.a) :=
            mul_le_mul_of_nonneg_left hxa2 hkap.le
          have h2 : z ≤ kap * (x - P.a) / ε := by
            have hz_eq : z = kap * ((P.x0 - P.a) / 2) / ε := by dsimp [z]; ring
            rw [hz_eq]
            exact div_le_div_of_nonneg_right h1 hε_pos.le
          have h3 : -kap * (x - P.a) / ε = -(kap * (x - P.a) / ε) := by ring
          linarith only [h2, h3]
        have hexp_inv : Real.exp (-z) ≤ 2 / z ^ 2 := by
          rw [Real.exp_neg]
          have hpos_z2 : 0 < z ^ 2 / 2 := div_pos (sq_pos_of_pos hz_pos) two_pos
          calc
            (Real.exp z)⁻¹ ≤ (z ^ 2 / 2)⁻¹ := inv_anti₀ hpos_z2 hexp_ge
            _ = 2 / z ^ 2 := inv_div ..
        have hkap_E_le : kap * (E x / ε) ≤ 1 := by
          have hcalc1 : kap * (E x / ε) ≤ kap * Δ0 * (2 / z ^ 2) / ε := by
            have := mul_le_mul_of_nonneg_left (hexp_le_E.trans (mul_le_mul_of_nonneg_left hexp_inv hΔ0.le))
              (div_nonneg hkap.le hε_pos.le)
            have hrearr : kap / ε * (Δ0 * (2 / z ^ 2)) = kap * Δ0 * (2 / z ^ 2) / ε := by ring
            have hrearr2 : kap / ε * E x = kap * (E x / ε) := by ring
            linarith only [this, hrearr, hrearr2]
          have hcalc2 : kap * Δ0 * (2 / z ^ 2) / ε =
              (8 * Δ0 / (kap * (P.x0 - P.a) ^ 2)) * ε := by
            dsimp [z]
            field_simp [hkap.ne', hxa.ne', hε_pos.ne']
            ring
          have hcalc3 : (8 * Δ0 / (kap * (P.x0 - P.a) ^ 2)) * ε ≤ 1 := by
            have : ε ≤ kap * (P.x0 - P.a) ^ 2 / (8 * Δ0) := hε_le_2
            rw [le_div_iff₀ (mul_pos (by norm_num) hΔ0)] at this
            rw [div_mul_eq_mul_div, div_le_one (mul_pos hkap (sq_pos_of_pos hxa))]
            linarith only [this]
          linarith only [hcalc1, hcalc2, hcalc3]
        have hnonneg : 0 ≤ 2 * P.h_min * r x * (E x / ε) :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two P.hh_min.le) hr_pos.le)
            (div_nonneg hE.1.le hε_pos.le)
        linarith only [hkap_E_le, hnonneg]
    linarith only [hF_le, hβ'_ge, hkap_abs]
  have hua_u_tilde : ua ≤ β_tilde P.a := by
    have hE_a : E P.a = Δ0 := by
      dsimp [E]
      rw [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
    have h1 : P.upperBarrier ε P.a ≤ P.m P.a + r P.a := by
      dsimp [A1ExchangeCauchyData.upperBarrier, r]
      have hrad : (P.d P.a) ^ 2 + P.Amax * ε ≤ (P.d P.a) ^ 2 + Amax' * ε := by
        linarith [mul_le_mul_of_nonneg_right hAmax_lt.le hε_pos.le]
      have hsq := Real.sqrt_le_sqrt hrad
      linarith only [hsq]
    dsimp [β_tilde]
    change ua ≤ P.m P.a + r P.a + E P.a
    rw [hE_a]
    linarith only [hua_u, h1]
  have hhab : P.a < P.b := P.hax0.trans P.hx0b
  obtain ⟨u, huC, hua, hu_trap, hu_deriv, hu_unique⟩ :=
    cauchy_strip_comparison_and_existence_unique (L := ⟨(P.L : ℝ) / ε, div_nonneg P.L.2 hε_pos.le⟩) hhab α α' β_tilde β_tilde' F
      hαβ hα_info.2.1 hβ_deriv hF_cont
      hLip hα_sub hβ_sup ⟨hua_l, hua_u_tilde⟩
  refine ⟨u, huC, hua, hu_trap, hu_deriv, hu_unique, ?_⟩
  intro δ hδ x hx_δ
  have hx_ab : x ∈ Icc P.a P.b := ⟨by linarith [hx_δ.1], hx_δ.2⟩
  have hlo := (hα_info.2.2 x hx_ab).1
  have hup := (hr_info.2.2 x hx_ab).2.1
  have htr := hu_trap x hx_ab
  dsimp [α, A1ExchangeCauchyData.lowerBarrier] at htr
  have hE_le : E x ≤ Δ0 * Real.exp (-kap * δ / ε) := by
    dsimp [E]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hΔ0.le
    have hdx : δ ≤ x - P.a := by linarith [hx_δ.1]
    have hmul : kap * δ ≤ kap * (x - P.a) := mul_le_mul_of_nonneg_left hdx hkap.le
    exact div_le_div_of_nonneg_right (by linarith) hε_pos.le
  have hup_x : u x - (P.m x + |P.d x|) ≤
      Real.sqrt (Amax' * ε) + Δ0 * Real.exp (-kap * δ / ε) := by
    have hbt : β_tilde x - (P.m x + |P.d x|) ≤
        Real.sqrt (Amax' * ε) + Δ0 * Real.exp (-kap * δ / ε) := by
      dsimp [β_tilde]
      change P.m x + r x + E x - (P.m x + |P.d x|) ≤ _
      linarith
    linarith [htr.2]
  exact ⟨by linarith [htr.1], hup_x⟩

/-! ### Sub-block 3A: Regularized Root Curvature Peak `μ^(3/2)`, `κ = o(μ^(3/2))`, and Bare Scale `μ^(2/3)` -/

noncomputable def regRoot (q0 μ x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + μ * q0)

noncomputable def regRootDeriv (q0 μ x : ℝ) : ℝ :=
  x / Real.sqrt (x ^ 2 + μ * q0)

noncomputable def regRootSecondDeriv (q0 μ x : ℝ) : ℝ :=
  μ * q0 / (x ^ 2 + μ * q0) ^ ((3 : ℝ) / 2)

private theorem rpow_three_halves_eq {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := by
  have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
  rw [hsplit]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add hy_pos, Real.rpow_one, Real.sqrt_eq_rpow]

theorem a1_bvp_canonical_curvature_and_residual
    {q0 μ : ℝ} (hq0 : 0 < q0) (hμ : 0 < μ) :
    (∀ x : ℝ, HasDerivAt (regRoot q0 μ) (regRootDeriv q0 μ x) x ∧
      HasDerivAt (regRootDeriv q0 μ) (regRootSecondDeriv q0 μ x) x) ∧
    regRootSecondDeriv q0 μ 0 = (μ * q0) ^ (-(1 : ℝ) / 2) ∧
    μ ^ 2 * regRootSecondDeriv q0 μ 0 = q0 ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) ∧
    (∀ x : ℝ, 0 < μ ^ 2 * regRootSecondDeriv q0 μ x ∧
      μ ^ 2 * regRootSecondDeriv q0 μ x ≤ q0 ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2)) ∧
    (∀ x : ℝ, 0 < regRoot q0 μ x - |x| ∧
      regRoot q0 μ x - |x| ≤ Real.sqrt (μ * q0)) ∧
    (∀ δ > 0, ∀ x : ℝ, δ ≤ |x| →
      μ ^ 2 * regRootSecondDeriv q0 μ x ≤ (q0 / δ ^ 3) * μ ^ 3 ∧
      regRoot q0 μ x - |x| ≤ (q0 / (2 * δ)) * μ) := by
  have hμq0 : 0 < μ * q0 := mul_pos hμ hq0
  have hR_pos : ∀ x : ℝ, 0 < x ^ 2 + μ * q0 := fun x => by linarith [sq_nonneg x]
  have hderiv : ∀ x : ℝ, HasDerivAt (regRoot q0 μ) (regRootDeriv q0 μ x) x ∧
      HasDerivAt (regRootDeriv q0 μ) (regRootSecondDeriv q0 μ x) x := by
    intro x
    have hRx : 0 < x ^ 2 + μ * q0 := hR_pos x
    have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + μ * q0) := Real.sqrt_pos.mpr hRx
    have hR : HasDerivAt (fun t : ℝ => t ^ 2 + μ * q0) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (μ * q0))
    have h1 : HasDerivAt (regRoot q0 μ) (regRootDeriv q0 μ x) x := by
      refine (hR.sqrt hRx.ne').congr_deriv ?_
      dsimp [regRootDeriv]
      field_simp [hsqrt_pos.ne']
    have h2 : HasDerivAt (regRootDeriv q0 μ) (regRootSecondDeriv q0 μ x) x := by
      have hdiv := (hasDerivAt_id x).div h1 hsqrt_pos.ne'
      refine hdiv.congr_deriv ?_
      dsimp [regRoot, regRootDeriv, regRootSecondDeriv]
      rw [rpow_three_halves_eq hRx.le]
      have hsq : Real.sqrt (x ^ 2 + μ * q0) ^ 2 = x ^ 2 + μ * q0 := Real.sq_sqrt hRx.le
      field_simp [hsqrt_pos.ne', hRx.ne']
      rw [hsq]
      ring
    exact ⟨h1, h2⟩
  have h0_val : regRootSecondDeriv q0 μ 0 = (μ * q0) ^ (-(1 : ℝ) / 2) := by
    dsimp [regRootSecondDeriv]
    rw [sq, zero_mul, zero_add]
    conv_lhs => lhs; rw [← Real.rpow_one (μ * q0)]
    rw [← Real.rpow_sub hμq0]
    congr 1
    norm_num
  have h0_scaled : μ ^ 2 * regRootSecondDeriv q0 μ 0 = q0 ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) := by
    rw [h0_val, Real.mul_rpow hμ.le hq0.le, ← Real.rpow_natCast μ 2, ← mul_assoc,
      ← Real.rpow_add hμ]
    have hexp : (2 : ℕ) + (-(1 : ℝ) / 2) = (3 : ℝ) / 2 := by norm_num
    rw [hexp, mul_comm]
  have hglobal_curv : ∀ x : ℝ, 0 < μ ^ 2 * regRootSecondDeriv q0 μ x ∧
      μ ^ 2 * regRootSecondDeriv q0 μ x ≤ q0 ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) := by
    intro x
    have hRx : 0 < x ^ 2 + μ * q0 := hR_pos x
    have hpow_pos : 0 < (x ^ 2 + μ * q0) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hRx _
    have hpos : 0 < μ ^ 2 * regRootSecondDeriv q0 μ x :=
      mul_pos (sq_pos_of_pos hμ) (div_pos hμq0 hpow_pos)
    have hle_den : (μ * q0) ^ ((3 : ℝ) / 2) ≤ (x ^ 2 + μ * q0) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hμq0.le (by linarith [sq_nonneg x]) (by norm_num)
    have hle_sec : regRootSecondDeriv q0 μ x ≤ regRootSecondDeriv q0 μ 0 := by
      dsimp [regRootSecondDeriv]
      rw [show (0 : ℝ) ^ 2 + μ * q0 = μ * q0 by norm_num]
      exact div_le_div_of_nonneg_left hμq0.le (Real.rpow_pos_of_pos hμq0 _) hle_den
    have hle : μ ^ 2 * regRootSecondDeriv q0 μ x ≤ q0 ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) := by
      calc
        μ ^ 2 * regRootSecondDeriv q0 μ x ≤ μ ^ 2 * regRootSecondDeriv q0 μ 0 :=
          mul_le_mul_of_nonneg_left hle_sec (sq_nonneg μ)
        _ = q0 ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) := h0_scaled
    exact ⟨hpos, hle⟩
  have hglobal_approx : ∀ x : ℝ, 0 < regRoot q0 μ x - |x| ∧
      regRoot q0 μ x - |x| ≤ Real.sqrt (μ * q0) := by
    intro x
    have hRx : 0 < x ^ 2 + μ * q0 := hR_pos x
    have hr_pos : 0 < regRoot q0 μ x := Real.sqrt_pos.mpr hRx
    have hr_sq : (regRoot q0 μ x) ^ 2 = x ^ 2 + μ * q0 := Real.sq_sqrt hRx.le
    have hgt : |x| < regRoot q0 μ x := by
      have hsq_lt : |x| ^ 2 < (regRoot q0 μ x) ^ 2 := by rw [sq_abs, hr_sq]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 hr_pos.le hsq_lt
    have hsum_sq : (regRoot q0 μ x) ^ 2 ≤ (|x| + Real.sqrt (μ * q0)) ^ 2 := by
      rw [hr_sq, add_sq, sq_abs, Real.sq_sqrt hμq0.le]
      nlinarith [abs_nonneg x, Real.sqrt_nonneg (μ * q0)]
    have hle : regRoot q0 μ x ≤ |x| + Real.sqrt (μ * q0) :=
      le_of_pow_le_pow_left₀ (by norm_num) (add_nonneg (abs_nonneg x) (Real.sqrt_nonneg _)) hsum_sq
    exact ⟨by linarith, by linarith⟩
  have hfar : ∀ δ > 0, ∀ x : ℝ, δ ≤ |x| →
      μ ^ 2 * regRootSecondDeriv q0 μ x ≤ (q0 / δ ^ 3) * μ ^ 3 ∧
      regRoot q0 μ x - |x| ≤ (q0 / (2 * δ)) * μ := by
    intro δ hδ x hδx
    have hRx : 0 < x ^ 2 + μ * q0 := hR_pos x
    have hr_pos : 0 < regRoot q0 μ x := Real.sqrt_pos.mpr hRx
    have hr_sq : (regRoot q0 μ x) ^ 2 = x ^ 2 + μ * q0 := Real.sq_sqrt hRx.le
    have hδ2_le : δ ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hδ.le hδx 2
    have hδ3_eq : (δ ^ 2) ^ ((3 : ℝ) / 2) = δ ^ 3 := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
      norm_num
    have hδ3_le : δ ^ 3 ≤ (x ^ 2 + μ * q0) ^ ((3 : ℝ) / 2) := by
      rw [← hδ3_eq]
      exact Real.rpow_le_rpow (sq_nonneg δ) (by linarith) (by norm_num)
    have hcurv_far : μ ^ 2 * regRootSecondDeriv q0 μ x ≤ (q0 / δ ^ 3) * μ ^ 3 := by
      dsimp [regRootSecondDeriv]
      have h1 : μ * q0 / (x ^ 2 + μ * q0) ^ ((3 : ℝ) / 2) ≤ μ * q0 / δ ^ 3 :=
        div_le_div_of_nonneg_left hμq0.le (pow_pos hδ 3) hδ3_le
      calc
        μ ^ 2 * (μ * q0 / (x ^ 2 + μ * q0) ^ ((3 : ℝ) / 2))
          ≤ μ ^ 2 * (μ * q0 / δ ^ 3) := mul_le_mul_of_nonneg_left h1 (sq_nonneg μ)
        _ = (q0 / δ ^ 3) * μ ^ 3 := by ring
    have happrox_far : regRoot q0 μ x - |x| ≤ (q0 / (2 * δ)) * μ := by
      have hgt : |x| < regRoot q0 μ x := by linarith [(hglobal_approx x).1]
      have hsum_ge : 2 * δ ≤ regRoot q0 μ x + |x| := by linarith
      have hprod : (regRoot q0 μ x - |x|) * (regRoot q0 μ x + |x|) = μ * q0 := by
        calc
          (regRoot q0 μ x - |x|) * (regRoot q0 μ x + |x|)
            = (regRoot q0 μ x) ^ 2 - |x| ^ 2 := by ring
          _ = (x ^ 2 + μ * q0) - x ^ 2 := by rw [hr_sq, sq_abs]
          _ = μ * q0 := by ring
      have heq : regRoot q0 μ x - |x| = μ * q0 / (regRoot q0 μ x + |x|) := by
        rw [← hprod, mul_div_cancel_right₀ _ (by linarith : regRoot q0 μ x + |x| ≠ 0)]
      have hdiv : μ * q0 / (regRoot q0 μ x + |x|) ≤ μ * q0 / (2 * δ) :=
        div_le_div_of_nonneg_left hμq0.le (mul_pos two_pos hδ) hsum_ge
      rw [heq]
      linarith [show μ * q0 / (2 * δ) = (q0 / (2 * δ)) * μ by ring]
    exact ⟨hcurv_far, happrox_far⟩
  exact ⟨hderiv, h0_val, h0_scaled, hglobal_curv, hglobal_approx, hfar⟩

theorem a1_bvp_kappa_threshold_and_bare_two_thirds_scale
    {q0 : ℝ} (hq0 : 0 < q0) :
    (∀ μ > 0, ∀ κ : ℝ,
      κ * regRootSecondDeriv q0 μ 0 / μ = q0 ^ (-(1 : ℝ) / 2) * (κ / μ ^ ((3 : ℝ) / 2))) ∧
    (∀ κ : ℝ → ℝ,
      Tendsto (fun μ => κ μ / μ ^ ((3 : ℝ) / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) →
      Tendsto (fun μ => κ μ * regRootSecondDeriv q0 μ 0 / μ) (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
    (∀ α β : ℝ, (2 - 2 * α + β = 2 * β ∧ 2 * β = 2 * α) ↔ (α = 2 / 3 ∧ β = 2 / 3)) ∧
    (∀ U U' : ℝ → ℝ,
      (∀ ξ : ℝ, HasDerivAt U (U' ξ) ξ ∧ HasDerivAt U' ((U ξ) ^ 2 - ξ ^ 2) ξ) →
      ∀ μ > 0,
        let u : ℝ → ℝ := fun x => μ ^ ((2 : ℝ) / 3) * U (x / μ ^ ((2 : ℝ) / 3))
        let u' : ℝ → ℝ := fun x => U' (x / μ ^ ((2 : ℝ) / 3))
        ∀ x : ℝ, HasDerivAt u (u' x) x ∧ HasDerivAt u' (((u x) ^ 2 - x ^ 2) / μ ^ 2) x) := by
  have hrel : ∀ μ > 0, ∀ κ : ℝ,
      κ * regRootSecondDeriv q0 μ 0 / μ = q0 ^ (-(1 : ℝ) / 2) * (κ / μ ^ ((3 : ℝ) / 2)) := by
    intro μ hμ κ
    have h0 := (a1_bvp_canonical_curvature_and_residual hq0 hμ).2.1
    rw [h0, Real.mul_rpow hμ.le hq0.le]
    have hsplit : μ ^ (-(1 : ℝ) / 2) / μ = (μ ^ ((3 : ℝ) / 2))⁻¹ := by
      have h1 : μ ^ (-(1 : ℝ) / 2) / μ = μ ^ (-(1 : ℝ) / 2 - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one μ]
        exact (Real.rpow_sub hμ _ _).symm
      rw [h1, show -(1 : ℝ) / 2 - 1 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hμ.le]
    calc
      κ * (μ ^ (-(1 : ℝ) / 2) * q0 ^ (-(1 : ℝ) / 2)) / μ
        = q0 ^ (-(1 : ℝ) / 2) * (κ * (μ ^ (-(1 : ℝ) / 2) / μ)) := by ring
      _ = q0 ^ (-(1 : ℝ) / 2) * (κ * (μ ^ ((3 : ℝ) / 2))⁻¹) := by rw [hsplit]
      _ = q0 ^ (-(1 : ℝ) / 2) * (κ / μ ^ ((3 : ℝ) / 2)) := by rw [div_eq_mul_inv]; ring
  have htend : ∀ κ : ℝ → ℝ,
      Tendsto (fun μ => κ μ / μ ^ ((3 : ℝ) / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) →
      Tendsto (fun μ => κ μ * regRootSecondDeriv q0 μ 0 / μ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    intro κ hκ
    have hmul : Tendsto (fun μ => q0 ^ (-(1 : ℝ) / 2) * (κ μ / μ ^ ((3 : ℝ) / 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds (q0 ^ (-(1 : ℝ) / 2) * 0)) :=
      tendsto_const_nhds.mul hκ
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    exact (hrel μ hμ (κ μ)).symm
  have hbal : ∀ α β : ℝ, (2 - 2 * α + β = 2 * β ∧ 2 * β = 2 * α) ↔ (α = 2 / 3 ∧ β = 2 / 3) := by
    intro α β
    constructor <;> intro h <;> constructor <;> linarith
  have hbare : ∀ U U' : ℝ → ℝ,
      (∀ ξ : ℝ, HasDerivAt U (U' ξ) ξ ∧ HasDerivAt U' ((U ξ) ^ 2 - ξ ^ 2) ξ) →
      ∀ μ > 0,
        let u : ℝ → ℝ := fun x => μ ^ ((2 : ℝ) / 3) * U (x / μ ^ ((2 : ℝ) / 3))
        let u' : ℝ → ℝ := fun x => U' (x / μ ^ ((2 : ℝ) / 3))
        ∀ x : ℝ, HasDerivAt u (u' x) x ∧ HasDerivAt u' (((u x) ^ 2 - x ^ 2) / μ ^ 2) x := by
    intro U U' hU μ hμ u u' x
    let s : ℝ := μ ^ ((2 : ℝ) / 3)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hμ _
    have hs_cube : s ^ 3 = μ ^ 2 := by
      dsimp [s]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hμ.le]
      norm_num
    have harg : HasDerivAt (fun t : ℝ => t / s) (1 / s) x := by
      simpa using (hasDerivAt_id x).div_const s
    have h1 : HasDerivAt u (u' x) x := by
      have hc := ((hU (x / s)).1.comp x harg).const_mul s
      refine hc.congr_deriv ?_
      dsimp [u', s]
      field_simp [hs_pos.ne']
    have h2 : HasDerivAt u' (((u x) ^ 2 - x ^ 2) / μ ^ 2) x := by
      have hc := (hU (x / s)).2.comp x harg
      refine hc.congr_deriv ?_
      have hU_eq : U (x / s) = u x / s := by dsimp [u, s]; field_simp [hs_pos.ne']
      rw [hU_eq]
      dsimp [s] at hs_cube ⊢
      calc
        ((u x / μ ^ ((2 : ℝ) / 3)) ^ 2 - (x / μ ^ ((2 : ℝ) / 3)) ^ 2) * (1 / μ ^ ((2 : ℝ) / 3))
          = ((u x) ^ 2 - x ^ 2) / (μ ^ ((2 : ℝ) / 3)) ^ 3 := by ring
        _ = ((u x) ^ 2 - x ^ 2) / μ ^ 2 := by rw [hs_cube]
    exact ⟨h1, h2⟩
  exact ⟨hrel, htend, hbal, hbare⟩

/-! ### Sub-block 3B: Canonical Regularized BVP `μ^2 u'' = u^2 - x^2 - μ` on `[-1, 1]` -/

theorem a1_bvp_canonical_barriers_and_existence
    {μ A B : ℝ} (hμ : 0 < μ)
    (hA : Real.sqrt (1 + μ) ≤ A ∧ A ≤ Real.sqrt (1 + μ + 2 * μ ^ ((3 : ℝ) / 2)))
    (hB : Real.sqrt (1 + μ) ≤ B ∧ B ≤ Real.sqrt (1 + μ + 2 * μ ^ ((3 : ℝ) / 2))) :
    let α_μ : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 + μ)
    let β_μ : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 + μ + 2 * μ ^ ((3 : ℝ) / 2))
    ∃ u u' : ℝ → ℝ,
      ContinuousOn u (Icc (-1) 1) ∧
      u (-1) = A ∧ u 1 = B ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, α_μ x ≤ u x ∧ u x ≤ β_μ x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivWithinAt u (u' x) (Icc (-1) 1) x ∧
        HasDerivWithinAt u' (((u x) ^ 2 - x ^ 2 - μ) / μ ^ 2) (Icc (-1) 1) x) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt u (u' x) x ∧
        HasDerivAt u' (((u x) ^ 2 - x ^ 2 - μ) / μ ^ 2) x) ∧
      -- Unique in the nonnegative class `∀ x ∈ [-1, 1], 0 ≤ v x`
      (∀ v v' : ℝ → ℝ, ContinuousOn v (Icc (-1) 1) → v (-1) = A → v 1 = B →
        (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ v x) →
        (∀ x ∈ Ioo (-1 : ℝ) 1,
          HasDerivAt v (v' x) x ∧ HasDerivAt v' (((v x) ^ 2 - x ^ 2 - μ) / μ ^ 2) x) →
        ∀ x ∈ Icc (-1 : ℝ) 1, v x = u x) ∧
      -- Global near-field and barrier gap bounds
      (∀ x ∈ Icc (-1 : ℝ) 1,
        0 < u x - |x| ∧
        u x - |x| ≤ Real.sqrt (μ + 2 * μ ^ ((3 : ℝ) / 2)) ∧
        0 ≤ u x - α_μ x ∧
        u x - α_μ x ≤ μ) ∧
      -- Fixed far-field bounds (`δ > 0` fixed)
      (∀ δ > 0, ∀ x ∈ Icc (-1 : ℝ) 1, δ ≤ |x| →
        u x - α_μ x ≤ μ ^ ((3 : ℝ) / 2) / δ ∧
        u x - |x| ≤ (μ + 2 * μ ^ ((3 : ℝ) / 2)) / (2 * δ)) := by
  intro α_μ β_μ
  let c_μ : ℝ := μ + 2 * μ ^ ((3 : ℝ) / 2)
  have hc_pos : 0 < c_μ := by positivity
  let q_hi : ℝ := c_μ / μ
  have hq_hi : 0 < q_hi := div_pos hc_pos hμ
  have hc_eq : μ * q_hi = c_μ := mul_div_cancel₀ c_μ hμ.ne'
  have hinfo_lo := a1_bvp_canonical_curvature_and_residual one_pos hμ
  have hinfo_hi := a1_bvp_canonical_curvature_and_residual hq_hi hμ
  have hα_eq : α_μ = regRoot 1 μ := by
    ext x; dsimp [α_μ, regRoot]; rw [mul_one]
  have hβ_eq : β_μ = regRoot q_hi μ := by
    ext x; dsimp [β_μ, regRoot]; rw [hc_eq, add_assoc]
  let α' : ℝ → ℝ := regRootDeriv 1 μ
  let α'' : ℝ → ℝ := regRootSecondDeriv 1 μ
  let β' : ℝ → ℝ := regRootDeriv q_hi μ
  let β'' : ℝ → ℝ := regRootSecondDeriv q_hi μ
  have hαβ : ∀ x ∈ Icc (-1 : ℝ) 1, α_μ x ≤ β_μ x := by
    intro x _
    dsimp [α_μ, β_μ]
    exact Real.sqrt_le_sqrt (by linarith [Real.rpow_pos_of_pos hμ ((3 : ℝ) / 2)])
  have hα1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt α_μ (α' x) (Icc (-1) 1) x := fun x _ => by
    rw [hα_eq]; exact (hinfo_lo.1 x).1.hasDerivWithinAt
  have hα2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt α' (α'' x) x := fun x _ =>
    (hinfo_lo.1 x).2
  have hβ1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt β_μ (β' x) (Icc (-1) 1) x := fun x _ => by
    rw [hβ_eq]; exact (hinfo_hi.1 x).1.hasDerivWithinAt
  have hβ2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt β' (β'' x) x := fun x _ =>
    (hinfo_hi.1 x).2
  have hα_end_m1 : α_μ (-1) = Real.sqrt (1 + μ) := by
    dsimp [α_μ]; norm_num
  have hα_end_1 : α_μ 1 = Real.sqrt (1 + μ) := by
    dsimp [α_μ]; norm_num
  have hβ_end_m1 : β_μ (-1) = Real.sqrt (1 + μ + 2 * μ ^ ((3 : ℝ) / 2)) := by
    dsimp [β_μ]; norm_num
  have hβ_end_1 : β_μ 1 = Real.sqrt (1 + μ + 2 * μ ^ ((3 : ℝ) / 2)) := by
    dsimp [β_μ]; norm_num
  have hA_bar : α_μ (-1) ≤ A ∧ A ≤ β_μ (-1) := by
    rw [hα_end_m1, hβ_end_m1]; exact hA
  have hB_bar : α_μ 1 ≤ B ∧ B ≤ β_μ 1 := by
    rw [hα_end_1, hβ_end_1]; exact hB
  let f : ℝ → ℝ → ℝ := fun x y => y ^ 2 - x ^ 2 - μ
  have hα_sub : ∀ x ∈ Ioo (-1 : ℝ) 1, f x (α_μ x) ≤ μ ^ 2 * α'' x := by
    intro x _
    have hsq : (α_μ x) ^ 2 = x ^ 2 + μ := Real.sq_sqrt (by linarith [sq_nonneg x, hμ])
    have hf0 : f x (α_μ x) = 0 := by dsimp [f]; rw [hsq]; ring
    rw [hf0]
    exact (hinfo_lo.2.2.2.1 x).1.le
  have hβ_sup : ∀ x ∈ Ioo (-1 : ℝ) 1, μ ^ 2 * β'' x ≤ f x (β_μ x) := by
    intro x _
    have hsq : (β_μ x) ^ 2 = x ^ 2 + μ + 2 * μ ^ ((3 : ℝ) / 2) :=
      Real.sq_sqrt (by linarith [sq_nonneg x, hμ, Real.rpow_pos_of_pos hμ ((3 : ℝ) / 2)])
    have hf_val : f x (β_μ x) = 2 * μ ^ ((3 : ℝ) / 2) := by dsimp [f]; rw [hsq]; ring
    have hcurv : μ ^ 2 * β'' x ≤ q_hi ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) :=
      (hinfo_hi.2.2.2.1 x).2
    have hq_ge1 : 1 ≤ q_hi := by
      dsimp [q_hi, c_μ]
      rw [one_le_div hμ]
      linarith [Real.rpow_pos_of_pos hμ ((3 : ℝ) / 2)]
    have hpow_le1 : q_hi ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)
    have hmul : q_hi ^ (-(1 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) ≤ 1 * μ ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hpow_le1 (Real.rpow_pos_of_pos hμ _).le
    rw [hf_val]
    linarith [Real.rpow_pos_of_pos hμ ((3 : ℝ) / 2)]
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (α_μ p.1) (β_μ p.1)} :=
    (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sub continuous_const).continuousOn
  have hα_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ α_μ x := fun x _ => Real.sqrt_nonneg _
  have hmono : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y1 y2,
      α_μ x ≤ y1 → y1 ≤ y2 → y2 ≤ β_μ x → f x y1 ≤ f x y2 := by
    intro x hx y1 y2 hy1 h12 _
    have hy1_nn : 0 ≤ y1 := (hα_nn x hx).trans hy1
    have hsq := pow_le_pow_left₀ hy1_nn h12 2
    dsimp [f]
    linarith
  let M_top : ℝ := Real.sqrt (1 + μ + 2 * μ ^ ((3 : ℝ) / 2))
  have hM_top_nn : 0 ≤ M_top := Real.sqrt_nonneg _
  have hβ_le_top : ∀ x ∈ Icc (-1 : ℝ) 1, β_μ x ≤ M_top := by
    intro x hx
    have hx2 : x ^ 2 ≤ 1 := by
      have : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) this 2
    exact Real.sqrt_le_sqrt (by linarith)
  let L : ℝ := 2 * M_top
  have hL_nn : 0 ≤ L := by positivity
  have hLip : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y1 y2,
      α_μ x ≤ y1 → y1 ≤ β_μ x → α_μ x ≤ y2 → y2 ≤ β_μ x → |f x y1 - f x y2| ≤ L * |y1 - y2| := by
    intro x hx y1 y2 hy1_l hy1_u hy2_l hy2_u
    have hy1_nn : 0 ≤ y1 := (hα_nn x hx).trans hy1_l
    have hy2_nn : 0 ≤ y2 := (hα_nn x hx).trans hy2_l
    have hy1_top : y1 ≤ M_top := hy1_u.trans (hβ_le_top x hx)
    have hy2_top : y2 ≤ M_top := hy2_u.trans (hβ_le_top x hx)
    have hdiff : f x y1 - f x y2 = (y1 + y2) * (y1 - y2) := by dsimp [f]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg hy1_nn hy2_nn)]
    exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
  obtain ⟨u, u', huC, hua, hub, hu_trap, hu_within, hu_open⟩ :=
    solveBetween (by norm_num : (-1 : ℝ) < 1) hμ f
      α_μ α' α'' β_μ β' β''
      hαβ hα1 hβ1 hα2 hβ2 hA_bar hB_bar hα_sub hβ_sup hf_cont hmono ⟨hL_nn, hLip⟩
  have hu_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ u x := fun x hx =>
    (hα_nn x hx).trans (hu_trap x hx).1
  have hu_unique_nn : ∀ v v' : ℝ → ℝ, ContinuousOn v (Icc (-1) 1) → v (-1) = A → v 1 = B →
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ v x) →
      (∀ x ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt v (v' x) x ∧ HasDerivAt v' (((v x) ^ 2 - x ^ 2 - μ) / μ ^ 2) x) →
      ∀ x ∈ Icc (-1 : ℝ) 1, v x = u x := by
    intro v v' hvC hva hvb hv_nn hv_eq x hx
    have hmono_nn : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ y1 y2, 0 ≤ y1 → 0 ≤ y2 → y1 ≤ y2 →
        f z y1 / μ ^ 2 ≤ f z y2 / μ ^ 2 := by
      intro z _ y1 y2 hy1 _ h12
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg μ)
      have := pow_le_pow_left₀ hy1 h12 2
      dsimp [f]; linarith
    have h1 : ∀ z ∈ Icc (-1 : ℝ) 1, v z ≤ u z :=
      elliptic_1d_dirichlet_comparison (by norm_num : (-1 : ℝ) < 1) (fun z y => f z y / μ ^ 2)
        (fun _ y => 0 ≤ y) hmono_nn hv_nn hu_nn hvC huC
        (fun z hz => (hv_eq z hz).1) (fun z hz => (hv_eq z hz).2)
        (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
        (fun _ _ => by dsimp [f]; rw [sub_self, sub_self]) (by rw [hva, hua]) (by rw [hvb, hub])
    have h2 : ∀ z ∈ Icc (-1 : ℝ) 1, u z ≤ v z :=
      elliptic_1d_dirichlet_comparison (by norm_num : (-1 : ℝ) < 1) (fun z y => f z y / μ ^ 2)
        (fun _ y => 0 ≤ y) hmono_nn hu_nn hv_nn huC hvC
        (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
        (fun z hz => (hv_eq z hz).1) (fun z hz => (hv_eq z hz).2)
        (fun _ _ => by dsimp [f]; rw [sub_self, sub_self]) (by rw [hua, hva]) (by rw [hub, hvb])
    exact le_antisymm (h1 x hx) (h2 x hx)
  have hnear : ∀ x ∈ Icc (-1 : ℝ) 1,
      0 < u x - |x| ∧
      u x - |x| ≤ Real.sqrt (μ + 2 * μ ^ ((3 : ℝ) / 2)) ∧
      0 ≤ u x - α_μ x ∧
      u x - α_μ x ≤ μ := by
    intro x hx
    have htr := hu_trap x hx
    have hlo_approx := (hinfo_lo.2.2.2.2.1 x).1
    have hhi_approx := (hinfo_hi.2.2.2.2.1 x).2
    rw [← hα_eq] at hlo_approx
    rw [← hβ_eq, hc_eq] at hhi_approx
    have hα_sq : (α_μ x) ^ 2 = x ^ 2 + μ := Real.sq_sqrt (by linarith [sq_nonneg x, hμ])
    have hβ_sq : (β_μ x) ^ 2 = x ^ 2 + μ + 2 * μ ^ ((3 : ℝ) / 2) :=
      Real.sq_sqrt (by linarith [sq_nonneg x, hμ, Real.rpow_pos_of_pos hμ ((3 : ℝ) / 2)])
    have hα_ge : Real.sqrt μ ≤ α_μ x := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
    have hβ_ge : Real.sqrt μ ≤ β_μ x :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg x, Real.rpow_pos_of_pos hμ ((3 : ℝ) / 2)])
    have hsum_ge : 2 * Real.sqrt μ ≤ β_μ x + α_μ x := by linarith
    have hprod : (β_μ x - α_μ x) * (β_μ x + α_μ x) = 2 * μ ^ ((3 : ℝ) / 2) := by
      calc
        (β_μ x - α_μ x) * (β_μ x + α_μ x) = (β_μ x) ^ 2 - (α_μ x) ^ 2 := by ring
        _ = 2 * μ ^ ((3 : ℝ) / 2) := by rw [hβ_sq, hα_sq]; ring
    have heq : β_μ x - α_μ x = 2 * μ ^ ((3 : ℝ) / 2) / (β_μ x + α_μ x) := by
      rw [← hprod, mul_div_cancel_right₀ _ (by linarith [Real.sqrt_pos.mpr hμ] : β_μ x + α_μ x ≠ 0)]
    have hdiv : 2 * μ ^ ((3 : ℝ) / 2) / (β_μ x + α_μ x) ≤ 2 * μ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt μ) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos (Real.sqrt_pos.mpr hμ)) hsum_ge
    have hratio_eq : 2 * μ ^ ((3 : ℝ) / 2) / (2 * Real.sqrt μ) = μ := by
      rw [Real.sqrt_eq_rpow]
      have hsub : μ ^ ((3 : ℝ) / 2) / μ ^ ((1 : ℝ) / 2) = μ := by
        rw [← Real.rpow_sub hμ]
        norm_num
      calc
        2 * μ ^ ((3 : ℝ) / 2) / (2 * μ ^ ((1 : ℝ) / 2))
          = μ ^ ((3 : ℝ) / 2) / μ ^ ((1 : ℝ) / 2) := by ring
        _ = μ := hsub
    have hgap : β_μ x - α_μ x ≤ μ := by linarith [heq, hdiv, hratio_eq]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hfar : ∀ δ > 0, ∀ x ∈ Icc (-1 : ℝ) 1, δ ≤ |x| →
      u x - α_μ x ≤ μ ^ ((3 : ℝ) / 2) / δ ∧
      u x - |x| ≤ (μ + 2 * μ ^ ((3 : ℝ) / 2)) / (2 * δ) := by
    intro δ hδ x hx hδx
    have htr := hu_trap x hx
    have hlo_gt : |x| < α_μ x := by
      have := (hinfo_lo.2.2.2.2.1 x).1
      rw [← hα_eq] at this
      linarith
    have hβ_gt : |x| < β_μ x := by
      have := (hinfo_hi.2.2.2.2.1 x).1
      rw [← hβ_eq] at this
      linarith
    have hα_sq : (α_μ x) ^ 2 = x ^ 2 + μ := Real.sq_sqrt (by linarith [sq_nonneg x, hμ])
    have hβ_sq : (β_μ x) ^ 2 = x ^ 2 + μ + 2 * μ ^ ((3 : ℝ) / 2) :=
      Real.sq_sqrt (by linarith [sq_nonneg x, hμ, Real.rpow_pos_of_pos hμ ((3 : ℝ) / 2)])
    have hprod_gap : (β_μ x - α_μ x) * (β_μ x + α_μ x) = 2 * μ ^ ((3 : ℝ) / 2) := by
      calc
        (β_μ x - α_μ x) * (β_μ x + α_μ x) = (β_μ x) ^ 2 - (α_μ x) ^ 2 := by ring
        _ = 2 * μ ^ ((3 : ℝ) / 2) := by rw [hβ_sq, hα_sq]; ring
    have heq_gap : β_μ x - α_μ x = 2 * μ ^ ((3 : ℝ) / 2) / (β_μ x + α_μ x) := by
      rw [← hprod_gap, mul_div_cancel_right₀ _ (by linarith : β_μ x + α_μ x ≠ 0)]
    have hsum_ge1 : 2 * δ ≤ β_μ x + α_μ x := by linarith
    have hdiv_gap : 2 * μ ^ ((3 : ℝ) / 2) / (β_μ x + α_μ x) ≤ 2 * μ ^ ((3 : ℝ) / 2) / (2 * δ) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos hδ) hsum_ge1
    have hgap_far : u x - α_μ x ≤ μ ^ ((3 : ℝ) / 2) / δ := by
      have h1 : 2 * μ ^ ((3 : ℝ) / 2) / (2 * δ) = μ ^ ((3 : ℝ) / 2) / δ := by ring
      linarith [htr.2, heq_gap, hdiv_gap, h1]
    have happrox_far : u x - |x| ≤ (μ + 2 * μ ^ ((3 : ℝ) / 2)) / (2 * δ) := by
      have hhi_far := (hinfo_hi.2.2.2.2.2 δ hδ x hδx).2
      rw [← hβ_eq] at hhi_far
      have h1 : (q_hi / (2 * δ)) * μ = (μ + 2 * μ ^ ((3 : ℝ) / 2)) / (2 * δ) := by
        dsimp [q_hi, c_μ]
        field_simp [hμ.ne', hδ.ne']
      linarith [htr.2, hhi_far, h1]
    exact ⟨hgap_far, happrox_far⟩
  exact ⟨u, u', huC, hua, hub, hu_trap, hu_within, hu_open, hu_unique_nn, hnear, hfar⟩

/-! ### Sub-block 3C: Varying-Coefficient `q ∈ C^2([-1, 1])` Normal-Form BVP -/

noncomputable def a1GeneralBarrierConst (h0 q0 Q0 Q1 Q2 : ℝ) : ℝ :=
  ((4 * (Q0 + q0 / 2) + 2 * Q2 + 2 * (Q0 + q0 / 2) * Q2 + 4 * Q1 + Q1 ^ 2) /
    (4 * (q0 / 2) ^ ((3 : ℝ) / 2)) + 1) / h0

theorem a1_bvp_regularized_existence_unique
    {h0 q0 Q0 Q1 Q2 : ℝ} {q q' q'' : ℝ → ℝ}
    (hh0 : 0 < h0) (hq0 : 0 < q0)
    (hq1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt q (q' x) (Icc (-1) 1) x)
    (hq2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt q' (q'' x) x)
    (hq_bounds : ∀ x ∈ Icc (-1 : ℝ) 1, q x ∈ Icc q0 Q0)
    (hq'_bound : ∀ x ∈ Ioo (-1 : ℝ) 1, |q' x| ≤ Q1)
    (hq''_bound : ∀ x ∈ Ioo (-1 : ℝ) 1, |q'' x| ≤ Q2) :
    let CB : ℝ := a1GeneralBarrierConst h0 q0 Q0 Q1 Q2
    let μ_star : ℝ := min 1 ((q0 / (2 * CB)) ^ 2)
    0 < CB ∧ 0 < μ_star ∧
    ∀ μ ∈ Ioc (0 : ℝ) μ_star, ∀ A B : ℝ,
      let α_μ : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 + μ * q x - CB * μ ^ ((3 : ℝ) / 2))
      let β_μ : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2))
      α_μ (-1) ≤ A → A ≤ β_μ (-1) → α_μ 1 ≤ B → B ≤ β_μ 1 →
      ∃ u u' : ℝ → ℝ,
        ContinuousOn u (Icc (-1) 1) ∧
        u (-1) = A ∧ u 1 = B ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, α_μ x ≤ u x ∧ u x ≤ β_μ x) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1,
          HasDerivWithinAt u (u' x) (Icc (-1) 1) x ∧
          HasDerivWithinAt u' (h0 * ((u x) ^ 2 - x ^ 2 - μ * q x) / μ ^ 2) (Icc (-1) 1) x) ∧
        (∀ x ∈ Ioo (-1 : ℝ) 1,
          HasDerivAt u (u' x) x ∧
          HasDerivAt u' (h0 * ((u x) ^ 2 - x ^ 2 - μ * q x) / μ ^ 2) x) ∧
        -- Unique in the nonnegative class `∀ x ∈ [-1, 1], 0 ≤ v x`
        (∀ v v' : ℝ → ℝ, ContinuousOn v (Icc (-1) 1) → v (-1) = A → v 1 = B →
          (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ v x) →
          (∀ x ∈ Ioo (-1 : ℝ) 1,
            HasDerivAt v (v' x) x ∧ HasDerivAt v' (h0 * ((v x) ^ 2 - x ^ 2 - μ * q x) / μ ^ 2) x) →
          ∀ x ∈ Icc (-1 : ℝ) 1, v x = u x) ∧
        -- Global near-field `O(√μ)` and fixed far-field `O_δ(μ)` bounds
        (∀ x ∈ Icc (-1 : ℝ) 1,
          0 < u x - |x| ∧
          |u x - (|x|)| ≤ Real.sqrt ((Q0 + q0 / 2) * μ)) ∧
        (∀ δ > 0, ∀ x ∈ Icc (-1 : ℝ) 1, δ ≤ |x| →
          |u x - (|x|)| ≤ ((Q0 + q0 / 2) / (2 * δ)) * μ) := by
  intro CB μ_star
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hQ1 := (abs_nonneg _).trans (hq'_bound 0 hz)
  have hQ2 := (abs_nonneg _).trans (hq''_bound 0 hz)
  have hq0_le := (hq_bounds 0 (Ioo_subset_Icc_self hz)).1.trans (hq_bounds 0 (Ioo_subset_Icc_self hz)).2
  have hqC : ContinuousOn q (Icc (-1) 1) := fun x hx => (hq1 x hx).continuousWithinAt
  have hq_half : 0 < q0 / 2 := half_pos hq0
  have hQ0_pos : 0 < Q0 := hq0.trans_le hq0_le
  let Q_hi : ℝ := Q0 + q0 / 2
  let N_bound : ℝ := 4 * Q_hi + 2 * Q2 + 2 * Q_hi * Q2 + 4 * Q1 + Q1 ^ 2
  have hN_nn : 0 ≤ N_bound := by dsimp [N_bound, Q_hi]; positivity
  have hden_pos : 0 < 4 * (q0 / 2) ^ ((3 : ℝ) / 2) := by positivity
  have hCB_eq : CB = (N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2)) + 1) / h0 := rfl
  have hCB_pos : 0 < CB := by rw [hCB_eq]; positivity
  have hμ_star_pos : 0 < μ_star := lt_min one_pos (sq_pos_of_pos (div_pos hq0 (mul_pos two_pos hCB_pos)))
  refine ⟨hCB_pos, hμ_star_pos, ?_⟩
  intro μ hμ A B α_μ β_μ hA_l hA_u hB_l hB_u
  have hμ_pos : 0 < μ := hμ.1
  have hμ_le1 : μ ≤ 1 := hμ.2.trans (min_le_left _ _)
  have hμ_le_cb : μ ≤ (q0 / (2 * CB)) ^ 2 := hμ.2.trans (min_le_right _ _)
  have hsqrt_le1 : Real.sqrt μ ≤ 1 := (Real.sqrt_le_sqrt hμ_le1).trans_eq Real.sqrt_one
  have hsqrt_le_cb : Real.sqrt μ ≤ q0 / (2 * CB) :=
    (Real.sqrt_le_sqrt hμ_le_cb).trans_eq (Real.sqrt_sq (div_pos hq0 (mul_pos two_pos hCB_pos)).le)
  have hCB_sqrt : CB * Real.sqrt μ ≤ q0 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le_cb hCB_pos.le
    have h2 : CB * (q0 / (2 * CB)) = q0 / 2 := by field_simp [hCB_pos.ne']
    linarith
  have hμ32_eq : μ ^ ((3 : ℝ) / 2) = μ * Real.sqrt μ := rpow_three_halves_eq hμ_pos.le
  have hCB_μ32 : CB * μ ^ ((3 : ℝ) / 2) ≤ (q0 / 2) * μ := by
    rw [hμ32_eq]
    calc
      CB * (μ * Real.sqrt μ) = (CB * Real.sqrt μ) * μ := by ring
      _ ≤ (q0 / 2) * μ := mul_le_mul_of_nonneg_right hCB_sqrt hμ_pos.le
  -- Common analysis for `w_s(x) = √(x^2 + μ q(x) + s μ^(3/2))` with `|s| ≤ CB`
  have hbranch : ∀ s : ℝ, |s| ≤ CB →
      let R : ℝ → ℝ := fun x => x ^ 2 + μ * q x + s * μ ^ ((3 : ℝ) / 2)
      let w : ℝ → ℝ := fun x => Real.sqrt (R x)
      let w' : ℝ → ℝ := fun x => (2 * x + μ * q' x) / (2 * Real.sqrt (R x))
      let w'' : ℝ → ℝ := fun x =>
        (2 * R x * (2 + μ * q'' x) - (2 * x + μ * q' x) ^ 2) / (4 * (R x) ^ ((3 : ℝ) / 2))
      (∀ x ∈ Icc (-1 : ℝ) 1, x ^ 2 + (q0 / 2) * μ ≤ R x ∧ R x ≤ x ^ 2 + Q_hi * μ) ∧
      ContinuousOn w (Icc (-1) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt w (w' x) (Icc (-1) 1) x) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt w' (w'' x) x) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, |μ ^ 2 * w'' x| ≤ h0 * CB * μ ^ ((3 : ℝ) / 2)) := by
    intro s hs R w w' w''
    have hs_abs_μ32 : |s * μ ^ ((3 : ℝ) / 2)| ≤ (q0 / 2) * μ := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hμ_pos _)]
      exact (mul_le_mul_of_nonneg_right hs (Real.rpow_pos_of_pos hμ_pos _).le).trans hCB_μ32
    have hs_bounds : -(q0 / 2) * μ ≤ s * μ ^ ((3 : ℝ) / 2) ∧ s * μ ^ ((3 : ℝ) / 2) ≤ (q0 / 2) * μ := by
      have hab := abs_le.mp hs_abs_μ32
      exact ⟨by linarith, by linarith⟩
    have hR_bounds : ∀ x ∈ Icc (-1 : ℝ) 1, x ^ 2 + (q0 / 2) * μ ≤ R x ∧ R x ≤ x ^ 2 + Q_hi * μ := by
      intro x hx
      have hqb := hq_bounds x hx
      have hmul_lo : μ * q0 ≤ μ * q x := mul_le_mul_of_nonneg_left hqb.1 hμ_pos.le
      have hmul_hi : μ * q x ≤ μ * Q0 := mul_le_mul_of_nonneg_left hqb.2 hμ_pos.le
      dsimp [R, Q_hi]
      exact ⟨by linarith [hs_bounds.1], by linarith [hs_bounds.2]⟩
    have hwC : ContinuousOn w (Icc (-1) 1) := by
      have hRC : ContinuousOn R (Icc (-1) 1) :=
        ((continuousOn_pow 2).add (continuousOn_const.mul hqC)).add continuousOn_const
      exact Real.continuous_sqrt.comp_continuousOn hRC
    have hw_first (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
        HasDerivWithinAt w (w' x) (Icc (-1) 1) x := by
      have hp : 0 < R x := by linarith [(hR_bounds x hx).1, sq_nonneg x, mul_pos hq_half hμ_pos]
      have H : HasDerivWithinAt R (2 * x + μ * q' x) (Icc (-1) 1) x := by
        have hp' : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact (hp'.hasDerivWithinAt.add ((hq1 x hx).const_mul μ)).add_const _
      exact H.sqrt hp.ne'
    have hw_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt w' (w'' x) x := by
      intro x hx
      have hx_cc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
      have hRx_pos : 0 < R x := by
        linarith [(hR_bounds x hx_cc).1, sq_nonneg x, mul_pos hq_half hμ_pos]
      have hsqrt_pos : 0 < Real.sqrt (R x) := Real.sqrt_pos.mpr hRx_pos
      have hR1 : HasDerivAt R (2 * x + μ * q' x) x := by
        have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + μ * q t) (2 * x + μ * q' x) x :=
          hpow.add (((hq1 x hx_cc).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).const_mul μ)
        exact h1.add_const (s * μ ^ ((3 : ℝ) / 2))
      have hR2 : HasDerivAt (fun t : ℝ => 2 * t + μ * q' t) (2 + μ * q'' x) x := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        exact hlin.add ((hq2 x hx).const_mul μ)
      have hw2 : HasDerivAt w' (w'' x) x := by
        have hden : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (R t))
            (2 * ((2 * x + μ * q' x) / (2 * Real.sqrt (R x)))) x := by
          exact (hR1.sqrt hRx_pos.ne').const_mul 2
        have hdiv := hR2.div hden (mul_pos two_pos hsqrt_pos).ne'
        refine hdiv.congr_deriv ?_
        dsimp [w'']
        rw [rpow_three_halves_eq hRx_pos.le]
        have hsq : Real.sqrt (R x) ^ 2 = R x := Real.sq_sqrt hRx_pos.le
        field_simp [hsqrt_pos.ne', hRx_pos.ne']
        rw [hsq]
        ring
      exact hw2
    have hw_curv : ∀ x ∈ Ioo (-1 : ℝ) 1, |μ ^ 2 * w'' x| ≤ h0 * CB * μ ^ ((3 : ℝ) / 2) := by
      intro x hx
      have hx_cc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx_cc.1], by linarith [hx_cc.2]⟩
      have hx2 : x ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      have hRx_lo : (q0 / 2) * μ ≤ R x := by linarith [(hR_bounds x hx_cc).1, sq_nonneg x]
      have hRx_pos : 0 < R x := lt_of_lt_of_le (mul_pos hq_half hμ_pos) hRx_lo
      have hqb := hq_bounds x hx_cc
      have hq'b := hq'_bound x hx
      have hq''b := hq''_bound x hx
      let Q_x : ℝ := q x + s * Real.sqrt μ
      have hQx_abs : |Q_x| ≤ Q_hi := by
        have h1 : 0 ≤ q x := hq0.le.trans hqb.1
        have h2 : |s * Real.sqrt μ| ≤ q0 / 2 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg μ)]
          exact (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg μ)).trans hCB_sqrt
        have h3 : q x + s * Real.sqrt μ ≤ Q0 + q0 / 2 := by linarith [(abs_le.mp h2).2, hqb.2]
        have h4 : -(Q0 + q0 / 2) ≤ q x + s * Real.sqrt μ := by linarith [(abs_le.mp h2).1, hq0, hQ0_pos]
        exact abs_le.mpr ⟨h4, h3⟩
      let N_x : ℝ :=
        4 * Q_x + 2 * x ^ 2 * q'' x + 2 * μ * Q_x * q'' x - 4 * x * q' x - μ * (q' x) ^ 2
      have hnum_eq : 2 * R x * (2 + μ * q'' x) - (2 * x + μ * q' x) ^ 2 = μ * N_x := by
        dsimp [R, Q_x, N_x]
        rw [hμ32_eq]
        ring
      have hN_le : |N_x| ≤ N_bound := by
        have h_t1 : |4 * Q_x| ≤ 4 * Q_hi := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
        have h_t2 : |2 * x ^ 2 * q'' x| ≤ 2 * Q2 := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg x)]
          calc
            2 * x ^ 2 * |q'' x| ≤ 2 * 1 * Q2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx2 zero_le_two) hq''b (abs_nonneg _) (by positivity)
            _ = 2 * Q2 := by ring
        have h_t3 : |2 * μ * Q_x * q'' x| ≤ 2 * Q_hi * Q2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hμ_pos]
          have h1 : 2 * μ * |Q_x| ≤ 2 * 1 * Q_hi :=
            mul_le_mul (mul_le_mul_of_nonneg_left hμ_le1 zero_le_two) hQx_abs (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 hq''b (abs_nonneg _) (by positivity)
          linarith
        have h_t4 : |4 * x * q' x| ≤ 4 * Q1 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h1 : 4 * |x| ≤ 4 * 1 := mul_le_mul_of_nonneg_left hx_abs (by norm_num)
          have h2 := mul_le_mul h1 hq'b (abs_nonneg _) (by positivity)
          linarith
        have h_t5 : |μ * (q' x) ^ 2| ≤ Q1 ^ 2 := by
          rw [abs_mul, abs_of_pos hμ_pos, abs_pow]
          have hq'2 : |q' x| ^ 2 ≤ Q1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq'b 2
          calc
            μ * |q' x| ^ 2 ≤ 1 * Q1 ^ 2 := mul_le_mul hμ_le1 hq'2 (sq_nonneg _) zero_le_one
            _ = Q1 ^ 2 := one_mul _
        have htri := abs_sub (4 * Q_x + 2 * x ^ 2 * q'' x + 2 * μ * Q_x * q'' x - 4 * x * q' x) (μ * (q' x) ^ 2)
        have htri2 := abs_sub (4 * Q_x + 2 * x ^ 2 * q'' x + 2 * μ * Q_x * q'' x) (4 * x * q' x)
        have htri3 := abs_add_le (4 * Q_x + 2 * x ^ 2 * q'' x) (2 * μ * Q_x * q'' x)
        have htri4 := abs_add_le (4 * Q_x) (2 * x ^ 2 * q'' x)
        dsimp [N_x, N_bound]
        linarith
      have hden_ge : 4 * (q0 / 2) ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) ≤ 4 * (R x) ^ ((3 : ℝ) / 2) := by
        have hrpow : ((q0 / 2) * μ) ^ ((3 : ℝ) / 2) ≤ (R x) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (mul_pos hq_half hμ_pos).le hRx_lo (by norm_num)
        rw [Real.mul_rpow hq_half.le hμ_pos.le] at hrpow
        linarith
      have hden_lb_pos : 0 < 4 * (q0 / 2) ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) := by positivity
      have hw''_eq : μ ^ 2 * w'' x = μ ^ 3 * N_x / (4 * (R x) ^ ((3 : ℝ) / 2)) := by
        dsimp [w'']
        rw [hnum_eq]
        ring
      rw [hw''_eq, abs_div, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.rpow_pos_of_pos hRx_pos _)),
        abs_mul, abs_of_pos (pow_pos hμ_pos 3)]
      have hnum_le : μ ^ 3 * |N_x| ≤ μ ^ 3 * N_bound :=
        mul_le_mul_of_nonneg_left hN_le (pow_nonneg hμ_pos.le 3)
      have hdiv_le : μ ^ 3 * N_bound / (4 * (R x) ^ ((3 : ℝ) / 2)) ≤
          μ ^ 3 * N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hμ_pos.le 3) hN_nn) hden_lb_pos hden_ge
      have h1 : μ ^ 3 * |N_x| / (4 * (R x) ^ ((3 : ℝ) / 2)) ≤
          μ ^ 3 * N_bound / (4 * (R x) ^ ((3 : ℝ) / 2)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      have hsplit_pow : μ ^ 3 / μ ^ ((3 : ℝ) / 2) = μ ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast μ 3, ← Real.rpow_sub hμ_pos]
        congr 1; norm_num
      have h2 : μ ^ 3 * N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2)) =
          (N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2))) * μ ^ ((3 : ℝ) / 2) := by
        calc
          μ ^ 3 * N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2))
            = (N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2))) * (μ ^ 3 / μ ^ ((3 : ℝ) / 2)) := by ring
          _ = (N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2))) * μ ^ ((3 : ℝ) / 2) := by rw [hsplit_pow]
      have h3 : N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2)) ≤ h0 * CB := by
        rw [hCB_eq]
        have heq : h0 * ((N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2)) + 1) / h0) =
            N_bound / (4 * (q0 / 2) ^ ((3 : ℝ) / 2)) + 1 := by field_simp [hh0.ne']
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hμ_pos ((3 : ℝ) / 2)).le
      linarith
    exact ⟨hR_bounds, hwC, hw_first, hw_deriv, hw_curv⟩
  have hlo := hbranch (-CB) (by rw [abs_neg, abs_of_pos hCB_pos])
  have hhi := hbranch CB (by rw [abs_of_pos hCB_pos])
  let α' : ℝ → ℝ := fun x => (2 * x + μ * q' x) / (2 * Real.sqrt (x ^ 2 + μ * q x + (-CB) * μ ^ ((3 : ℝ) / 2)))
  let α'' : ℝ → ℝ := fun x =>
    (2 * (x ^ 2 + μ * q x + (-CB) * μ ^ ((3 : ℝ) / 2)) * (2 + μ * q'' x) - (2 * x + μ * q' x) ^ 2) /
      (4 * (x ^ 2 + μ * q x + (-CB) * μ ^ ((3 : ℝ) / 2)) ^ ((3 : ℝ) / 2))
  let β' : ℝ → ℝ := fun x => (2 * x + μ * q' x) / (2 * Real.sqrt (x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2)))
  let β'' : ℝ → ℝ := fun x =>
    (2 * (x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2)) * (2 + μ * q'' x) - (2 * x + μ * q' x) ^ 2) /
      (4 * (x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2)) ^ ((3 : ℝ) / 2))
  have hα_eq : α_μ = fun x => Real.sqrt (x ^ 2 + μ * q x + (-CB) * μ ^ ((3 : ℝ) / 2)) := by
    ext x; dsimp [α_μ]; ring_nf
  have hα1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt α_μ (α' x) (Icc (-1) 1) x := fun x hx => by
    rw [hα_eq]; exact hlo.2.2.1 x hx
  have hα2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt α' (α'' x) x := hlo.2.2.2.1
  have hβ1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt β_μ (β' x) (Icc (-1) 1) x := hhi.2.2.1
  have hβ2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt β' (β'' x) x := hhi.2.2.2.1
  have hαβ : ∀ x ∈ Icc (-1 : ℝ) 1, α_μ x ≤ β_μ x := by
    intro x _
    dsimp [α_μ, β_μ]
    exact Real.sqrt_le_sqrt (by linarith [mul_pos hCB_pos (Real.rpow_pos_of_pos hμ_pos ((3 : ℝ) / 2))])
  let f : ℝ → ℝ → ℝ := fun x y => h0 * (y ^ 2 - x ^ 2 - μ * q x)
  have hα_sub : ∀ x ∈ Ioo (-1 : ℝ) 1, f x (α_μ x) ≤ μ ^ 2 * α'' x := by
    intro x hx
    have hx_cc := Ioo_subset_Icc_self hx
    have hR_nn : 0 ≤ x ^ 2 + μ * q x - CB * μ ^ ((3 : ℝ) / 2) := by
      have := (hlo.1 x hx_cc).1
      linarith [sq_nonneg x, mul_pos hq_half hμ_pos]
    have hsq : (α_μ x) ^ 2 = x ^ 2 + μ * q x - CB * μ ^ ((3 : ℝ) / 2) := Real.sq_sqrt hR_nn
    have hf_val : f x (α_μ x) = -(h0 * CB * μ ^ ((3 : ℝ) / 2)) := by
      dsimp [f]; rw [hsq]; ring
    have hcurv := (abs_le.mp (hlo.2.2.2.2 x hx)).1
    linarith
  have hβ_sup : ∀ x ∈ Ioo (-1 : ℝ) 1, μ ^ 2 * β'' x ≤ f x (β_μ x) := by
    intro x hx
    have hx_cc := Ioo_subset_Icc_self hx
    have hR_nn : 0 ≤ x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2) := by
      have := (hhi.1 x hx_cc).1
      linarith [sq_nonneg x, mul_pos hq_half hμ_pos]
    have hsq : (β_μ x) ^ 2 = x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2) := Real.sq_sqrt hR_nn
    have hf_val : f x (β_μ x) = h0 * CB * μ ^ ((3 : ℝ) / 2) := by
      dsimp [f]; rw [hsq]; ring
    have hcurv := (abs_le.mp (hhi.2.2.2.2 x hx)).2
    linarith
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (α_μ p.1) (β_μ p.1)} := by
    have hq_fst : ContinuousOn (fun p : ℝ × ℝ => q p.1)
        {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (α_μ p.1) (β_μ p.1)} :=
      hqC.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact continuousOn_const.mul
      (((continuousOn_snd.pow 2).sub (continuousOn_fst.pow 2)).sub (continuousOn_const.mul hq_fst))
  have hα_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ α_μ x := fun x _ => Real.sqrt_nonneg _
  have hmono : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y1 y2,
      α_μ x ≤ y1 → y1 ≤ y2 → y2 ≤ β_μ x → f x y1 ≤ f x y2 := by
    intro x hx y1 y2 hy1 h12 _
    have hy1_nn : 0 ≤ y1 := (hα_nn x hx).trans hy1
    have hsq := pow_le_pow_left₀ hy1_nn h12 2
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right hsq (x ^ 2)) (μ * q x)) hh0.le
  let M_top : ℝ := Real.sqrt (1 + Q_hi * μ)
  have hβ_le_top : ∀ x ∈ Icc (-1 : ℝ) 1, β_μ x ≤ M_top := by
    intro x hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx2 : x ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hR_le := (hhi.1 x hx).2
    exact Real.sqrt_le_sqrt (by linarith)
  let L : ℝ := 2 * h0 * M_top
  have hL_nn : 0 ≤ L := by positivity
  have hLip : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y1 y2,
      α_μ x ≤ y1 → y1 ≤ β_μ x → α_μ x ≤ y2 → y2 ≤ β_μ x → |f x y1 - f x y2| ≤ L * |y1 - y2| := by
    intro x hx y1 y2 hy1_l hy1_u hy2_l hy2_u
    have hy1_nn : 0 ≤ y1 := (hα_nn x hx).trans hy1_l
    have hy2_nn : 0 ≤ y2 := (hα_nn x hx).trans hy2_l
    have hy1_top : y1 ≤ M_top := hy1_u.trans (hβ_le_top x hx)
    have hy2_top : y2 ≤ M_top := hy2_u.trans (hβ_le_top x hx)
    have hdiff : f x y1 - f x y2 = h0 * (y1 + y2) * (y1 - y2) := by dsimp [f]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hh0.le (add_nonneg hy1_nn hy2_nn))]
    have hbound : h0 * (y1 + y2) ≤ L := by
      dsimp [L]
      calc
        h0 * (y1 + y2) ≤ h0 * (2 * M_top) :=
          mul_le_mul_of_nonneg_left (by linarith only [hy1_top, hy2_top]) hh0.le
        _ = 2 * h0 * M_top := by ring
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  obtain ⟨u, u', huC, hua, hub, hu_trap, hu_within, hu_open⟩ :=
    solveBetween (by norm_num : (-1 : ℝ) < 1) hμ_pos f
      α_μ α' α'' β_μ β' β''
      hαβ hα1 hβ1 hα2 hβ2 ⟨hA_l, hA_u⟩ ⟨hB_l, hB_u⟩
      hα_sub hβ_sup hf_cont hmono ⟨hL_nn, hLip⟩
  have hu_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ u x := fun x hx =>
    (hα_nn x hx).trans (hu_trap x hx).1
  have hu_unique_nn : ∀ v v' : ℝ → ℝ, ContinuousOn v (Icc (-1) 1) → v (-1) = A → v 1 = B →
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ v x) →
      (∀ x ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt v (v' x) x ∧ HasDerivAt v' (h0 * ((v x) ^ 2 - x ^ 2 - μ * q x) / μ ^ 2) x) →
      ∀ x ∈ Icc (-1 : ℝ) 1, v x = u x := by
    intro v v' hvC hva hvb hv_nn hv_eq x hx
    have hmono_nn : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ y1 y2, 0 ≤ y1 → 0 ≤ y2 → y1 ≤ y2 →
        f z y1 / μ ^ 2 ≤ f z y2 / μ ^ 2 := by
      intro z _ y1 y2 hy1 _ h12
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg μ)
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (sub_le_sub_right (pow_le_pow_left₀ hy1 h12 2) (z ^ 2)) (μ * q z)) hh0.le
    have h1 : ∀ z ∈ Icc (-1 : ℝ) 1, v z ≤ u z :=
      elliptic_1d_dirichlet_comparison (by norm_num : (-1 : ℝ) < 1) (fun z y => f z y / μ ^ 2)
        (fun _ y => 0 ≤ y) hmono_nn hv_nn hu_nn hvC huC
        (fun z hz => (hv_eq z hz).1) (fun z hz => (hv_eq z hz).2)
        (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
        (fun _ _ => by dsimp [f]; rw [sub_self, sub_self]) (by rw [hva, hua]) (by rw [hvb, hub])
    have h2 : ∀ z ∈ Icc (-1 : ℝ) 1, u z ≤ v z :=
      elliptic_1d_dirichlet_comparison (by norm_num : (-1 : ℝ) < 1) (fun z y => f z y / μ ^ 2)
        (fun _ y => 0 ≤ y) hmono_nn hu_nn hv_nn huC hvC
        (fun z hz => (hu_open z hz).1) (fun z hz => (hu_open z hz).2)
        (fun z hz => (hv_eq z hz).1) (fun z hz => (hv_eq z hz).2)
        (fun _ _ => by dsimp [f]; rw [sub_self, sub_self]) (by rw [hua, hva]) (by rw [hub, hvb])
    exact le_antisymm (h1 x hx) (h2 x hx)
  have hu_gt_abs : ∀ x ∈ Icc (-1 : ℝ) 1, |x| < u x := by
    intro x hx
    have hR_lo : x ^ 2 + (q0 / 2) * μ ≤ x ^ 2 + μ * q x - CB * μ ^ ((3 : ℝ) / 2) := by
      have := (hlo.1 x hx).1; linarith
    have hR_pos : 0 < x ^ 2 + (q0 / 2) * μ := by linarith [sq_nonneg x, mul_pos hq_half hμ_pos]
    have hα_pos : 0 < α_μ x := Real.sqrt_pos.mpr (lt_of_lt_of_le hR_pos hR_lo)
    have hsq_lt : |x| ^ 2 < (α_μ x) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (lt_of_lt_of_le hR_pos hR_lo).le]
      linarith [mul_pos hq_half hμ_pos]
    have hlt : |x| < α_μ x := lt_of_pow_lt_pow_left₀ 2 hα_pos.le hsq_lt
    exact lt_of_lt_of_le hlt (hu_trap x hx).1
  have hnear : ∀ x ∈ Icc (-1 : ℝ) 1,
      0 < u x - |x| ∧
      |u x - (|x|)| ≤ Real.sqrt (Q_hi * μ) := by
    intro x hx
    have hgt := hu_gt_abs x hx
    have hpos_diff : 0 < u x - |x| := sub_pos.mpr hgt
    have hR_hi : x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2) ≤ x ^ 2 + Q_hi * μ := (hhi.1 x hx).2
    have hR_nn : 0 ≤ x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2) := by
      linarith [(hhi.1 x hx).1, sq_nonneg x, mul_pos hq_half hμ_pos]
    have hβ_sq : (β_μ x) ^ 2 ≤ (|x| + Real.sqrt (Q_hi * μ)) ^ 2 := by
      rw [Real.sq_sqrt hR_nn, add_sq, sq_abs, Real.sq_sqrt (mul_pos (by dsimp [Q_hi]; positivity) hμ_pos).le]
      nlinarith [abs_nonneg x, Real.sqrt_nonneg (Q_hi * μ)]
    have hβ_le : β_μ x ≤ |x| + Real.sqrt (Q_hi * μ) :=
      le_of_pow_le_pow_left₀ (by norm_num) (add_nonneg (abs_nonneg x) (Real.sqrt_nonneg _)) hβ_sq
    have hup : u x - |x| ≤ Real.sqrt (Q_hi * μ) := by linarith [(hu_trap x hx).2]
    rw [abs_of_pos hpos_diff]
    exact ⟨hpos_diff, hup⟩
  have hfar : ∀ δ > 0, ∀ x ∈ Icc (-1 : ℝ) 1, δ ≤ |x| →
      |u x - (|x|)| ≤ ((Q0 + q0 / 2) / (2 * δ)) * μ := by
    intro δ hδ x hx hδx
    have hgt := hu_gt_abs x hx
    have hpos_diff : 0 < u x - |x| := sub_pos.mpr hgt
    have hβ_gt : |x| < β_μ x := lt_of_lt_of_le hgt (hu_trap x hx).2
    have hR_nn : 0 ≤ x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2) := by
      linarith [(hhi.1 x hx).1, sq_nonneg x, mul_pos hq_half hμ_pos]
    have hβ_sq : (β_μ x) ^ 2 = x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2) := Real.sq_sqrt hR_nn
    have hprod : (β_μ x - |x|) * (β_μ x + |x|) = μ * (q x + CB * Real.sqrt μ) := by
      calc
        (β_μ x - |x|) * (β_μ x + |x|) = (β_μ x) ^ 2 - |x| ^ 2 := by ring
        _ = (x ^ 2 + μ * q x + CB * μ ^ ((3 : ℝ) / 2)) - x ^ 2 := by rw [hβ_sq, sq_abs]
        _ = μ * (q x + CB * Real.sqrt μ) := by rw [hμ32_eq]; ring
    have heq : β_μ x - |x| = μ * (q x + CB * Real.sqrt μ) / (β_μ x + |x|) := by
      rw [← hprod, mul_div_cancel_right₀ _ (by linarith : β_μ x + |x| ≠ 0)]
    have hqb := hq_bounds x hx
    have hnum_le : μ * (q x + CB * Real.sqrt μ) ≤ μ * (Q0 + CB * Real.sqrt μ) :=
      mul_le_mul_of_nonneg_left (by linarith [hqb.2]) hμ_pos.le
    have hsum_ge : 2 * δ ≤ β_μ x + |x| := by linarith
    have hdiv1 : μ * (q x + CB * Real.sqrt μ) / (β_μ x + |x|) ≤
        μ * (Q0 + CB * Real.sqrt μ) / (β_μ x + |x|) :=
      div_le_div_of_nonneg_right hnum_le (by linarith)
    have hdiv2 : μ * (Q0 + CB * Real.sqrt μ) / (β_μ x + |x|) ≤
        μ * (Q0 + CB * Real.sqrt μ) / (2 * δ) :=
      div_le_div_of_nonneg_left
        (mul_nonneg hμ_pos.le (by positivity)) (mul_pos two_pos hδ) hsum_ge
    rw [abs_of_pos hpos_diff]
    have h1 : u x - |x| ≤ β_μ x - |x| := by linarith [(hu_trap x hx).2]
    have h2 : μ * (Q0 + CB * Real.sqrt μ) / (2 * δ) = ((Q0 + CB * Real.sqrt μ) / (2 * δ)) * μ := by ring
    have hfixed : ((Q0 + CB * Real.sqrt μ) / (2 * δ)) * μ ≤ ((Q0 + q0 / 2) / (2 * δ)) * μ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (mul_pos two_pos hδ).le) hμ_pos.le
    linarith [h1, heq, hdiv1, hdiv2, h2]
  exact ⟨u, u', huC, hua, hub, hu_trap, hu_within, hu_open, hu_unique_nn, hnear, hfar⟩

/-- The two regularized branches of the reduced crossing `m ± |d|`. -/
noncomputable def regRootBranch (m d q : ℝ → ℝ) (μ σ x : ℝ) : ℝ :=
  m x + σ * Real.sqrt (d x ^ 2 + μ * q x)

/-- Exact first and second derivatives; take `σ = 1` or `σ = -1` for the two branches. -/
theorem regRootBranch_derivatives {m d q m' d' q' : ℝ → ℝ} {μ σ x m₂ d₂ q₂ : ℝ}
    (hm : HasDerivAt m (m' x) x) (hd : HasDerivAt d (d' x) x) (hq : HasDerivAt q (q' x) x)
    (hm₂ : HasDerivAt m' m₂ x) (hd₂ : HasDerivAt d' d₂ x) (hq₂ : HasDerivAt q' q₂ x)
    (hR : 0 < d x ^ 2 + μ * q x) :
    let R : ℝ → ℝ := fun t => d t ^ 2 + μ * q t
    let R' : ℝ → ℝ := fun t => 2 * d t * d' t + μ * q' t
    let R₂ := 2 * (d' x ^ 2 + d x * d₂) + μ * q₂
    let w' : ℝ → ℝ := fun t => m' t + σ * (R' t / (2 * Real.sqrt (R t)))
    HasDerivAt (regRootBranch m d q μ σ) (w' x) x ∧
      HasDerivAt w' (m₂ + σ * ((2 * R x * R₂ - R' x ^ 2) / (4 * (R x) ^ ((3 : ℝ)/2)))) x := by
  intro R R' R₂ w'
  have hr : HasDerivAt R (R' x) x := by
    apply ((hd.pow 2).add (hq.const_mul μ)).congr_deriv
    dsimp [R']; ring
  have hr₂ : HasDerivAt R' R₂ x := by
    apply ((((hd.const_mul 2).mul hd₂)).add (hq₂.const_mul μ)).congr_deriv
    dsimp [R₂]; ring
  have hRp : 0 < R x := hR
  have hsq := hr.sqrt hRp.ne'
  have hp : 0 < Real.sqrt (R x) := Real.sqrt_pos.mpr hRp
  refine ⟨hm.add (hsq.const_mul σ), hm₂.add (?_ : HasDerivAt _ _ _)⟩
  apply ((hr₂.div (hsq.const_mul 2) (mul_pos two_pos hp).ne').const_mul σ).congr_deriv
  rw [rpow_three_halves_eq hRp.le]
  field_simp [hp.ne', hRp.ne']
  rw [Real.sq_sqrt hRp.le]
  ring

/-- Place a fixed Cauchy instance in the core crossing record. -/
noncomputable def A1ExchangeCauchyData.toExchangeCauchy1D (P : A1ExchangeCauchyData) {ε : ℝ}
    (hε : 0 < ε) (ua : ℝ) : ExchangeCauchy1D where
  dom := P.dom
  epsilon := ε
  epsilon_pos := hε
  crossing := P.x0
  crossing_mem := P.crossing_mem
  speed := fun _ => 1
  reaction := P.rhs ε
  initial := ua

/-- Specialize core multiple-root data to the constant principal reaction and positive source. -/
def multipleRootPowerProblem (D : Domain1D) (m : ℕ) (hm : 2 ≤ m)
    (h ε A B : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) : MultipleRootBVP1D where
  dom := D
  diffusion := ε ^ 2
  diffusion_pos := sq_pos_of_pos hε
  drift := fun _ => 0
  reaction := fun x y => h * y ^ m - ε * q x
  root := fun _ => 0
  multiplicity := m
  multiple := hm
  left := A
  right := B

/-- The drift-free normalized positive-coefficient regularized crossing. -/
def regularizedCrossingProblem (h₀ μ A B : ℝ) (hμ : 0 < μ) (q : ℝ → ℝ) :
    ExchangeRegularizedBVP1D where
  dom := ⟨-1, 1, by norm_num⟩
  epsilon := μ
  epsilon_pos := hμ
  mu := μ
  mu_pos := hμ
  crossing := 0
  crossing_mem := by change (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1; norm_num
  drift := fun _ => 0
  reaction := fun x y => h₀ * (y ^ 2 - x ^ 2 - μ * q x)
  left := A
  right := B

end M8bCoupledRoots

