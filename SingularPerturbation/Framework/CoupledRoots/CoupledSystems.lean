/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.CoupledRoots.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine

/-! Comparison lemmas for the scalar operators entering the coupled systems. -/

namespace M8bCoupledRoots

open M7a1D Set

noncomputable section

/-- Stationary scalar linear residual, using the same outward trace convention as the system. -/
def ellipticLinearResidual (ν : ℝ) (b c : ℝ → ℝ) (x z zx zxx : ℝ) : ℝ :=
  -ν * zxx + b x * zx + c x * z

private def stationaryPeriodic {D u} (J : SpaceJet2On D u) :
    WeakParabolicPeriodicOn D 1 (fun x _ => u x) where
  periodic _ _ _ := rfl
  continuous := J.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)
  space _ := J
  ut _ _ := 0
  time _ _ t := hasDerivAt_const t _

/-- The stationary case of periodic comparison, without a regularity requirement on the drift. -/
theorem elliptic_1d_strict_robin_comparison {D : Domain1D} {ν : ℝ} {b c u v : ℝ → ℝ}
    {Bl Br : BoundaryOp1D} (hν : 0 < ν) (U : SpaceJet2On D u) (V : SpaceJet2On D v)
    (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    (hmon : ∀ x ∈ D.interior, v x < u x → 0 < c x)
    (hR : ∀ x ∈ D.interior,
      ellipticLinearResidual ν b c x (u x) (U.fx x) (U.fxx x) ≤
        ellipticLinearResidual ν b c x (v x) (V.fx x) (V.fxx x))
    (hL : Bl.evalLeft (u D.a) (U.fx D.a) 0 ≤ Bl.evalLeft (v D.a) (V.fx D.a) 0)
    (hB : Br.evalRight (u D.b) (U.fx D.b) 0 ≤ Br.evalRight (v D.b) (V.fx D.b) 0) :
    ∀ x ∈ D.closed, u x ≤ v x := by
  let P : Parabolic1DProblem := {
    dom := D
    timeMode := .stationary
    eps := 1
    heps := zero_lt_one
    nu := ν
    hnu := hν
    drift := b
    reaction := fun x _ z => c x * z
    source := fun _ _ => 0
    bcLeft := {Bl with g := fun _ => Bl.g 0}
    bcRight := {Br with g := fun _ => Br.g 0} }
  have order : PeriodicResidualLE (P := P) (stationaryPeriodic U) (stationaryPeriodic V) := by
    refine ⟨?_, fun _ => hL, fun _ => hB⟩
    intro x hx _
    simpa only [P, Parabolic1DProblem.stdResidual, stationaryPeriodic,
      WeakParabolicPeriodicOn.ux, WeakParabolicPeriodicOn.uxx, zero_sub, neg_mul,
      sub_zero, ellipticLinearResidual] using hR x hx
  intro x hx
  exact parabolic_periodic_comparison zero_lt_one _ _ hl hr order
    (fun y hy _ h => mul_lt_mul_of_pos_left h (hmon y hy h)) x hx 0

private def constantSpace (D : Domain1D) (r : ℝ) : SpaceJet2On D (fun _ => r) where
  fx _ := 0
  fxx _ := 0
  interior_deriv x _ := ⟨hasDerivAt_const x r, hasDerivAt_const x 0⟩
  left_deriv := (hasDerivAt_const D.a r).hasDerivWithinAt
  right_deriv := (hasDerivAt_const D.b r).hasDerivWithinAt

/-- Constant upper barrier for a positive reaction, with ordered wall residuals. -/
theorem elliptic_1d_positive_max_bound {D : Domain1D} {ν m R A : ℝ} {b c u : ℝ → ℝ}
    {Bl Br : BoundaryOp1D} (hν : 0 < ν) (hm : 0 < m) (U : SpaceJet2On D u)
    (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    (hc : ∀ x ∈ D.interior, m ≤ c x)
    (hA : 0 ≤ A) (hR : ∀ x ∈ D.interior,
      ellipticLinearResidual ν b c x (u x) (U.fx x) (U.fxx x) ≤ R)
    (hL : Bl.evalLeft (u D.a) (U.fx D.a) 0 ≤ Bl.evalLeft A 0 0)
    (hB : Br.evalRight (u D.b) (U.fx D.b) 0 ≤ Br.evalRight A 0 0) :
    ∀ x ∈ D.closed, u x ≤ max A (R / m) := by
  let K := max A (R / m)
  have hK : 0 ≤ K := hA.trans (le_max_left _ _)
  apply elliptic_1d_strict_robin_comparison hν U (constantSpace D K) hl hr
  · intro x hx _
    exact hm.trans_le (hc x hx)
  · intro x hx
    simp only [ellipticLinearResidual, constantSpace, mul_zero, add_zero, zero_add]
    have hRK : R ≤ m * K := by
      rw [mul_comm]
      exact (div_le_iff₀ hm).1 (le_max_right A (R / m))
    exact (hR x hx).trans (hRK.trans (mul_le_mul_of_nonneg_right (hc x hx) hK))
  · refine hL.trans ?_
    simp only [BoundaryOp1D.evalLeft, mul_zero, sub_zero, constantSpace, sub_le_sub_iff_right]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hl.1.le
  · refine hB.trans ?_
    simp only [BoundaryOp1D.evalRight, mul_zero, add_zero, constantSpace, sub_le_sub_iff_right]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hr.1.le

private theorem left_max_deriv {D : Domain1D} {u : ℝ → ℝ} {d : ℝ}
    (hm : IsMaxOn u D.closed D.a) (hd : HasDerivWithinAt u d D.closed D.a) : d ≤ 0 := by
  have hs : segment ℝ D.a D.b ⊆ D.closed := by rw [segment_eq_Icc D.hab.le]; rfl
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hs)
  change (D.b - D.a) * d ≤ 0 at h
  exact nonpos_of_mul_nonpos_right h D.length_pos

private theorem right_max_deriv {D : Domain1D} {u : ℝ → ℝ} {d : ℝ}
    (hm : IsMaxOn u D.closed D.b) (hd : HasDerivWithinAt u d D.closed D.b) : 0 ≤ d := by
  have hs : segment ℝ D.b D.a ⊆ D.closed := by rw [segment_symm, segment_eq_Icc D.hab.le]; rfl
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hs)
  change (D.a - D.b) * d ≤ 0 at h
  by_contra! hneg
  exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (sub_neg.mpr D.hab) hneg)

private def subSpaceJet {D u v} (U : SpaceJet2On D u) (V : SpaceJet2On D v) :
    SpaceJet2On D (fun x => u x - v x) where
  fx x := U.fx x - V.fx x
  fxx x := U.fxx x - V.fxx x
  interior_deriv x hx := ⟨(U.interior_deriv x hx).1.sub (V.interior_deriv x hx).1,
    (U.interior_deriv x hx).2.sub (V.interior_deriv x hx).2⟩
  left_deriv := U.left_deriv.sub V.left_deriv
  right_deriv := U.right_deriv.sub V.right_deriv

private theorem strict_dirichlet_compare {D : Domain1D} {ν : ℝ} {b c u v : ℝ → ℝ}
    (hν : 0 < ν) (U : SpaceJet2On D u) (V : SpaceJet2On D v)
    (ha : u D.a ≤ v D.a) (hb : u D.b ≤ v D.b)
    (hc : ∀ x ∈ D.interior, 0 ≤ c x)
    (he : ∀ x ∈ D.interior, ellipticLinearResidual ν b c x (u x) (U.fx x) (U.fxx x) <
      ellipticLinearResidual ν b c x (v x) (V.fx x) (V.fxx x)) : ∀ x ∈ D.closed, u x ≤ v x := by
  let w := fun x => u x - v x
  let J := subSpaceJet U V
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ J.continuousOn
  have hp : w x ≤ 0 := by
    by_contra! h
    have hi : x ∈ D.interior := by
      refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
      · intro hh
        subst x
        exact (not_lt_of_ge (sub_nonpos.mpr ha)) h
      · intro hh
        subst x
        exact (not_lt_of_ge (sub_nonpos.mpr hb)) h
    obtain ⟨h₁, h₂⟩ := spaceJet2On_at_interior_max J hi hm
    change U.fx x - V.fx x = 0 at h₁
    change U.fxx x - V.fxx x ≤ 0 at h₂
    have hr := he x hi
    unfold ellipticLinearResidual at hr
    nlinarith [mul_nonneg (hc x hi) h.le, mul_nonpos_of_nonneg_of_nonpos hν.le h₂,
      congrArg (b x * ·) h₁]
  exact fun y hy => sub_nonpos.mp ((hm hy).trans hp)

set_option maxHeartbeats 600000 in
/-- Quantitative exponential Hopf estimate at the left endpoint. -/
theorem hopf_1d_elliptic_left_endpoint {D : Domain1D} {ν B C : ℝ} {b c u : ℝ → ℝ}
    (hν : 0 < ν) (U : SpaceJet2On D u)
    (hb : ∀ x ∈ D.interior, |b x| ≤ B) (hc : ∀ x ∈ D.interior, 0 ≤ c x ∧ c x ≤ C)
    (hLu : ∀ x ∈ D.interior, 0 ≤ ellipticLinearResidual ν b c x (u x) (U.fx x) (U.fxx x))
    (ha : u D.a ≤ 0) (hab : u D.a < u D.b) :
    let k := (B + C + 1) / ν + 1
    let θ := (u D.b - u D.a) / (1 - Real.exp (-k * D.length))
    θ * k * Real.exp (-k * D.length) ≤ U.fx D.a ∧ 0 < U.fx D.a := by
  intro k θ
  obtain ⟨y, hy₁, hy₂⟩ := exists_between D.hab
  have hy : y ∈ D.interior := ⟨hy₁, hy₂⟩
  have hB := (abs_nonneg (b y)).trans (hb y hy)
  have hC := (hc y hy).1.trans (hc y hy).2
  have hk₁ : 1 < k := lt_add_of_pos_left 1 (div_pos (by linarith) hν)
  have hk : 0 < k := by linarith
  have hd : 0 < 1 - Real.exp (-k * D.length) := sub_pos.mpr <|
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) D.length_pos)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hab) hd
  have hθd : θ * (1 - Real.exp (-k * D.length)) = u D.b - u D.a := div_mul_cancel₀ _ hd.ne'
  let E := fun x => Real.exp (-k * (D.b - x))
  let w := fun x => u D.a + θ * (E x - Real.exp (-k * D.length))
  have hE (x : ℝ) : HasDerivAt E (k * E x) x := by
    have h := ((((hasDerivAt_id x).const_sub D.b).const_mul (-k)).congr_deriv
      (by simp : -k * (-1 : ℝ) = k)).exp
    simpa [E, mul_comm] using h
  have hw (x : ℝ) := (((hE x).sub_const (Real.exp (-k * D.length))).const_mul θ).const_add (u D.a)
  let W : SpaceJet2On D w := {
    fx := fun x => θ * (k * E x)
    fxx := fun x => θ * (k * (k * E x))
    interior_deriv := fun x _ => ⟨hw x, ((hE x).const_mul k).const_mul θ⟩
    left_deriv := (hw D.a).hasDerivWithinAt
    right_deriv := (hw D.b).hasDerivWithinAt }
  have hwa : w D.a = u D.a := by simp [w, E, Domain1D.length]
  have hwb : w D.b = u D.b := by
    change u D.a + θ * (Real.exp (-k * (D.b - D.b)) - Real.exp (-k * D.length)) = u D.b
    rw [sub_self, mul_zero, Real.exp_zero, hθd]
    ring
  have hkk : ν * k = B + C + 1 + ν := by
    dsimp only [k]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hν.ne']
  have hneg : -(ν * k * k) + B * k + C < 0 := by
    rw [hkk]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hk₁.le), mul_pos hν hk]
  have hW (x : ℝ) (hx : x ∈ D.interior) : ellipticLinearResidual ν b c x (w x) (W.fx x) (W.fxx x) < 0 := by
    have hEx : 0 < E x := Real.exp_pos _
    have hb' : b x ≤ B := (le_abs_self _).trans (hb x hx)
    have hw' : w x ≤ θ * E x := by
      dsimp only [w]
      nlinarith [ha, mul_nonneg hθ.le (Real.exp_pos (-k * D.length)).le]
    have hbr := mul_le_mul_of_nonneg_right hb' (mul_nonneg hθ.le (mul_nonneg hk.le hEx.le))
    have hcr := (mul_le_mul_of_nonneg_left hw' (hc x hx).1).trans
      (mul_le_mul_of_nonneg_right (hc x hx).2 (mul_nonneg hθ.le hEx.le))
    have hlt := mul_neg_of_neg_of_pos hneg (mul_pos hθ hEx)
    change -ν * (θ * (k * (k * E x))) + b x * (θ * (k * E x)) + c x * w x < 0
    linarith only [hbr, hcr, hlt]
  have hle := strict_dirichlet_compare hν W U hwa.le hwb.le (fun x hx => (hc x hx).1)
    (fun x hx => (hW x hx).trans_le (hLu x hx))
  let J := subSpaceJet W U
  have hm : IsMaxOn (fun x => w x - u x) D.closed D.a := by
    intro x hx
    change w x - u x ≤ w D.a - u D.a
    rw [hwa, sub_self]
    exact sub_nonpos.mpr (hle x hx)
  have hs : θ * (k * E D.a) - U.fx D.a ≤ 0 := left_max_deriv hm J.left_deriv
  change θ * (k * Real.exp (-k * D.length)) - U.fx D.a ≤ 0 at hs
  refine ⟨by linarith [hs], ?_⟩
  exact (mul_pos hθ (mul_pos hk (Real.exp_pos _))).trans_le (sub_nonpos.mp hs)

private def reflectDom (D : Domain1D) : Domain1D := ⟨-D.b, -D.a, neg_lt_neg D.hab⟩

private theorem reflect_closed (D : Domain1D) : MapsTo (fun x : ℝ => -x) (reflectDom D).closed D.closed := by
  intro x hx
  change -D.b ≤ x ∧ x ≤ -D.a at hx
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem reflect_interior {D : Domain1D} {x : ℝ} (hx : x ∈ (reflectDom D).interior) : -x ∈ D.interior := by
  change -D.b < x ∧ x < -D.a at hx
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private def reflectJet {D u} (U : SpaceJet2On D u) : SpaceJet2On (reflectDom D) (fun x => u (-x)) := by
  have hn (x : ℝ) : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).fun_neg
  refine { fx := fun x => -U.fx (-x)
           fxx := fun x => U.fxx (-x)
           interior_deriv := ?_
           left_deriv := ?_
           right_deriv := ?_ }
  · intro x hx
    obtain ⟨h₁, h₂⟩ := U.interior_deriv (-x) (reflect_interior hx)
    constructor
    · change HasDerivAt (u ∘ (fun y : ℝ => -y)) (-U.fx (-x)) x
      simpa only [mul_neg, mul_one] using h₁.comp x (hn x)
    · simpa only [Function.comp_apply, mul_neg, mul_one, neg_neg] using (h₂.comp x (hn x)).fun_neg
  · have H : HasDerivWithinAt u (U.fx D.b) D.closed (-(-D.b)) := by simpa using U.right_deriv
    change HasDerivWithinAt (u ∘ (fun y : ℝ => -y)) (-U.fx (-(-D.b))) (reflectDom D).closed (-D.b)
    simpa only [mul_neg, mul_one, neg_neg] using H.comp (-D.b) (hn (-D.b)).hasDerivWithinAt (reflect_closed D)
  · have H : HasDerivWithinAt u (U.fx D.a) D.closed (-(-D.a)) := by simpa using U.left_deriv
    change HasDerivWithinAt (u ∘ (fun y : ℝ => -y)) (-U.fx (-(-D.a))) (reflectDom D).closed (-D.a)
    simpa only [mul_neg, mul_one, neg_neg] using H.comp (-D.a) (hn (-D.a)).hasDerivWithinAt (reflect_closed D)

/-- Quantitative exponential Hopf estimate for the inward derivative at the right endpoint. -/
theorem hopf_1d_elliptic_right_endpoint {D : Domain1D} {ν B C : ℝ} {b c u : ℝ → ℝ}
    (hν : 0 < ν) (U : SpaceJet2On D u)
    (hb : ∀ x ∈ D.interior, |b x| ≤ B) (hc : ∀ x ∈ D.interior, 0 ≤ c x ∧ c x ≤ C)
    (hLu : ∀ x ∈ D.interior, 0 ≤ ellipticLinearResidual ν b c x (u x) (U.fx x) (U.fxx x))
    (hb₀ : u D.b ≤ 0) (hba : u D.b < u D.a) :
    let k := (B + C + 1) / ν + 1
    let θ := (u D.a - u D.b) / (1 - Real.exp (-k * D.length))
    θ * k * Real.exp (-k * D.length) ≤ -U.fx D.b ∧ 0 < -U.fx D.b := by
  let V := reflectJet U
  have hv := hopf_1d_elliptic_left_endpoint (b := fun x => -b (-x)) (c := fun x => c (-x)) hν V
    (fun x hx => by simpa only [abs_neg] using hb (-x) (reflect_interior hx))
    (fun x hx => hc (-x) (reflect_interior hx)) (fun x hx => by
      change 0 ≤ -ν * U.fxx (-x) + (-b (-x)) * (-U.fx (-x)) + c (-x) * u (-x)
      simpa only [neg_mul_neg, ellipticLinearResidual] using hLu (-x) (reflect_interior hx))
    (by simpa only [reflectDom, neg_neg] using hb₀) (by simpa only [reflectDom, neg_neg] using hba)
  have he : (reflectDom D).length = D.length := by simp [reflectDom, Domain1D.length, sub_eq_add_neg, add_comm]
  intro k θ
  dsimp only at hv
  rw [he] at hv
  simpa only [V, reflectJet, reflectDom, neg_neg] using hv

private def restrictSpaceJet {D E u} (U : SpaceJet2On D u) (h₁ : D.a ≤ E.a) (h₂ : E.b ≤ D.b) :
    SpaceJet2On E u where
  fx := U.fx
  fxx := U.fxx
  interior_deriv x hx := U.interior_deriv x ⟨h₁.trans_lt hx.1, hx.2.trans_le h₂⟩
  left_deriv := (U.hasDerivWithinAt ⟨h₁, E.hab.le.trans h₂⟩).mono
    (fun _ hx => ⟨h₁.trans hx.1, hx.2.trans h₂⟩)
  right_deriv := (U.hasDerivWithinAt ⟨h₁.trans E.hab.le, h₂⟩).mono
    (fun _ hx => ⟨h₁.trans hx.1, hx.2.trans h₂⟩)

/-- An interior nonpositive minimum of a supersolution forces constancy on the closed interval. -/
theorem elliptic_1d_strong_minimum_principle {D : Domain1D} {ν B C : ℝ} {b c u : ℝ → ℝ}
    (hν : 0 < ν) (U : SpaceJet2On D u)
    (hb : ∀ x ∈ D.interior, |b x| ≤ B) (hc : ∀ x ∈ D.interior, 0 ≤ c x ∧ c x ≤ C)
    (hLu : ∀ x ∈ D.interior, 0 ≤ ellipticLinearResidual ν b c x (u x) (U.fx x) (U.fxx x))
    {z : ℝ} (hz : z ∈ D.interior) (hz₀ : u z ≤ 0) (hm : IsMinOn u D.closed z) :
    ∀ x ∈ D.closed, u x = u z := by
  have hd := (hm.isLocalMin (Icc_mem_nhds hz.1 hz.2)).hasDerivAt_eq_zero (U.interior_deriv z hz).1
  intro x hx
  apply le_antisymm _ (hm hx)
  by_contra! hgt
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · let E : Domain1D := ⟨z, x, hzx⟩
    let V := restrictSpaceJet (E := E) U hz.1.le hx.2
    have hi (y : ℝ) (hy : y ∈ E.interior) : y ∈ D.interior :=
      ⟨hz.1.trans hy.1, hy.2.trans_le hx.2⟩
    have hp := (hopf_1d_elliptic_left_endpoint hν V (fun y hy => hb y (hi y hy))
      (fun y hy => hc y (hi y hy)) (fun y hy => hLu y (hi y hy)) hz₀ hgt).2
    change 0 < U.fx z at hp
    linarith
  · exact lt_irrefl _ hgt
  · let E : Domain1D := ⟨x, z, hxz⟩
    let V := restrictSpaceJet (E := E) U hx.1 hz.2.le
    have hi (y : ℝ) (hy : y ∈ E.interior) : y ∈ D.interior :=
      ⟨hx.1.trans_lt hy.1, hy.2.trans hz.2⟩
    have hp := (hopf_1d_elliptic_right_endpoint hν V (fun y hy => hb y (hi y hy))
      (fun y hy => hc y (hi y hy)) (fun y hy => hLu y (hi y hy)) hz₀ hgt).2
    change 0 < -U.fx z at hp
    linarith

set_option maxHeartbeats 800000 in
/-- Robin/Neumann weak comparison. Positive reaction at one interior point or a positive
    endpoint value coefficient excludes the constant mode. -/
theorem elliptic_1d_robin_neumann_comparison {D : Domain1D} {ν B C : ℝ} {b c u v : ℝ → ℝ}
    {Bl Br : BoundaryOp1D} (hν : 0 < ν) (U : SpaceJet2On D u) (V : SpaceJet2On D v)
    (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    (hb : ∀ x ∈ D.interior, |b x| ≤ B) (hc : ∀ x ∈ D.interior, 0 ≤ c x ∧ c x ≤ C)
    (hcoercive : (∃ x ∈ D.interior, 0 < c x) ∨ 0 < Bl.alpha ∨ 0 < Br.alpha)
    (hR : ∀ x ∈ D.interior,
      ellipticLinearResidual ν b c x (u x) (U.fx x) (U.fxx x) ≤
        ellipticLinearResidual ν b c x (v x) (V.fx x) (V.fxx x))
    (hL : Bl.evalLeft (u D.a) (U.fx D.a) 0 ≤ Bl.evalLeft (v D.a) (V.fx D.a) 0)
    (hB : Br.evalRight (u D.b) (U.fx D.b) 0 ≤ Br.evalRight (v D.b) (V.fx D.b) 0) :
    ∀ x ∈ D.closed, u x ≤ v x := by
  let w := fun x => v x - u x
  let W := subSpaceJet V U
  have hw (x : ℝ) (hx : x ∈ D.interior) : 0 ≤ ellipticLinearResidual ν b c x (w x) (W.fx x) (W.fxx x) := by
    change 0 ≤ -ν * (V.fxx x - U.fxx x) + b x * (V.fx x - U.fx x) + c x * (v x - u x)
    have he := hR x hx
    unfold ellipticLinearResidual at he
    linarith
  have hwl : 0 ≤ Bl.alpha * w D.a - Bl.beta * W.fx D.a := by
    unfold BoundaryOp1D.evalLeft at hL
    change 0 ≤ Bl.alpha * (v D.a - u D.a) - Bl.beta * (V.fx D.a - U.fx D.a)
    linarith
  have hwr : 0 ≤ Br.alpha * w D.b + Br.beta * W.fx D.b := by
    unfold BoundaryOp1D.evalRight at hB
    change 0 ≤ Br.alpha * (v D.b - u D.b) + Br.beta * (V.fx D.b - U.fx D.b)
    linarith
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMinOn ⟨D.a, le_rfl, D.hab.le⟩ W.continuousOn
  have hmin : 0 ≤ w z := by
    by_contra! hneg
    have hnotconst : ¬ EqOn w (fun _ => w z) D.closed := by
      intro he
      have hd x (hx : x ∈ D.closed) : W.fx x = 0 := W.deriv_eq_of_eqOn (constantSpace D (w z)) he hx
      have hd₂ x (hx : x ∈ D.interior) : W.fxx x = 0 := W.deriv2_eq_of_eqOn (constantSpace D (w z)) he hx
      rcases hcoercive with ⟨x, hx, hp⟩ | hp | hp
      · have heq : w x = w z := he (Ioo_subset_Icc_self hx)
        have h := hw x hx
        rw [ellipticLinearResidual, hd x (Ioo_subset_Icc_self hx), hd₂ x hx, heq, mul_zero, mul_zero,
          zero_add, zero_add] at h
        exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hp hneg)
      · rw [hd D.a ⟨le_rfl, D.hab.le⟩, he (x := D.a) ⟨le_rfl, D.hab.le⟩, mul_zero, sub_zero] at hwl
        exact (not_lt_of_ge hwl) (mul_neg_of_pos_of_neg hp hneg)
      · rw [hd D.b ⟨D.hab.le, le_rfl⟩, he (x := D.b) ⟨D.hab.le, le_rfl⟩, mul_zero, add_zero] at hwr
        exact (not_lt_of_ge hwr) (mul_neg_of_pos_of_neg hp hneg)
    have hpoint : ∃ x ∈ D.closed, w z < w x := by
      by_contra! h
      exact hnotconst (fun x hx => le_antisymm (h x hx) (hm hx))
    rcases eq_or_lt_of_le hz.1 with hza | hza
    · subst z
      obtain ⟨x, hx, hgt⟩ := hpoint
      have hax : D.a < x := by by_contra! h; exact (ne_of_lt hgt) (congrArg w (le_antisymm hx.1 h))
      let E : Domain1D := ⟨D.a, x, hax⟩
      let J := restrictSpaceJet (E := E) W le_rfl hx.2
      have hi (y : ℝ) (hy : y ∈ E.interior) : y ∈ D.interior := ⟨hy.1, hy.2.trans_le hx.2⟩
      have hp := (hopf_1d_elliptic_left_endpoint hν J (fun y hy => hb y (hi y hy))
        (fun y hy => hc y (hi y hy)) (fun y hy => hw y (hi y hy)) hneg.le hgt).2
      change 0 < W.fx D.a at hp
      rcases eq_or_lt_of_le hl.1 with hzero | hpos
      · have hβ : 0 < Bl.beta := by linarith [hl.2.2]
        nlinarith [mul_pos hβ hp]
      · nlinarith [mul_neg_of_pos_of_neg hpos hneg, mul_nonneg hl.2.1 hp.le]
    rcases eq_or_lt_of_le hz.2 with hzb | hzb
    · subst z
      obtain ⟨x, hx, hgt⟩ := hpoint
      have hxb : x < D.b := by by_contra! h; exact (ne_of_lt hgt) (congrArg w (le_antisymm h hx.2))
      let E : Domain1D := ⟨x, D.b, hxb⟩
      let J := restrictSpaceJet (E := E) W hx.1 le_rfl
      have hi (y : ℝ) (hy : y ∈ E.interior) : y ∈ D.interior := ⟨hx.1.trans_lt hy.1, hy.2⟩
      have hp := (hopf_1d_elliptic_right_endpoint hν J (fun y hy => hb y (hi y hy))
        (fun y hy => hc y (hi y hy)) (fun y hy => hw y (hi y hy)) hneg.le hgt).2
      change 0 < -W.fx D.b at hp
      rcases eq_or_lt_of_le hr.1 with hzero | hpos
      · have hβ : 0 < Br.beta := by linarith [hr.2.2]
        nlinarith [mul_pos hβ hp]
      · nlinarith [mul_neg_of_pos_of_neg hpos hneg, mul_nonneg hr.2.1 hp.le]
    exact hnotconst (elliptic_1d_strong_minimum_principle hν W hb hc hw ⟨hza, hzb⟩ hneg.le hm)
  exact fun x hx => sub_nonneg.mp (hmin.trans (hm hx))

private theorem time_max_deriv {f : ℝ → ℝ} {a b t d : ℝ} (ht : t ∈ Ioc a b)
    (hm : IsMaxOn f (Icc a b) t) (hd : HasDerivWithinAt f d (Icc a b) t) : 0 ≤ d := by
  have hs : segment ℝ t a ⊆ Icc a b := by
    rw [segment_symm, segment_eq_Icc ht.1.le]
    exact Icc_subset_Icc_right ht.2
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hs)
  change (a - t) * d ≤ 0 at h
  by_contra! hneg
  exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (sub_neg.mpr ht.1) hneg)

set_option maxHeartbeats 900000 in
/-- Finite-window Hopf estimate with a positive lateral gap from the terminal boundary minimum. -/
theorem hopf_1d_parabolic_left_endpoint {D : Domain1D} {μ ν B C m t₀ t₁ : ℝ}
    {b c u : ℝ → ℝ → ℝ} (ht : t₀ < t₁) (hμ : 0 < μ) (hν : 0 < ν)
    (U : WeakParabolicWindowOn D t₀ t₁ u) (hm : 0 < m)
    (hb : ∀ x ∈ D.interior, ∀ t ∈ Ioc t₀ t₁, |b x t| ≤ B)
    (hc : ∀ x ∈ D.interior, ∀ t ∈ Ioc t₀ t₁, 0 ≤ c x t ∧ c x t ≤ C)
    (hLu : ∀ x ∈ D.interior, ∀ t (hs : t ∈ Ioc t₀ t₁),
      0 ≤ μ * U.ut x t - ν * (U.space t hs).fxx x + b x t * (U.space t hs).fx x + c x t * u x t)
    (ha : u D.a t₁ ≤ 0) (hmin : ∀ x ∈ D.closed, ∀ t ∈ Icc t₀ t₁, u D.a t₁ ≤ u x t)
    (hgap : ∀ t ∈ Icc t₀ t₁, u D.a t₁ + m ≤ u D.b t) :
    let k := (μ * D.length / (t₁ - t₀) + B + C + 1) / ν + 1
    let d := (U.space t₁ ⟨ht, le_rfl⟩).fx D.a
    m * k * Real.exp (-k * D.length) ≤ d ∧ 0 < d := by
  intro k d
  let e := μ * D.length / (t₁ - t₀)
  let lam := k * D.length / (t₁ - t₀)
  have he : 0 < e := div_pos (mul_pos hμ D.length_pos) (sub_pos.mpr ht)
  obtain ⟨y, hy, hy'⟩ := exists_between D.hab
  have hB := (abs_nonneg (b y t₁)).trans (hb y ⟨hy, hy'⟩ t₁ ⟨ht, le_rfl⟩)
  have hC := (hc y ⟨hy, hy'⟩ t₁ ⟨ht, le_rfl⟩).1.trans (hc y ⟨hy, hy'⟩ t₁ ⟨ht, le_rfl⟩).2
  have hk₁ : 1 < k := lt_add_of_pos_left 1 (div_pos (by linarith) hν)
  have hk : 0 < k := by linarith
  have hlam : 0 < lam := div_pos (mul_pos hk D.length_pos) (sub_pos.mpr ht)
  have hlam₀ : lam * (t₁ - t₀) = k * D.length := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
  have hlame : μ * lam = e * k := by dsimp only [lam, e]; ring
  have hνk : ν * k = e + B + C + 1 + ν := by
    change ν * ((e + B + C + 1) / ν + 1) = _
    rw [mul_add, mul_one, mul_div_cancel₀ _ hν.ne']
  have hneg : μ * lam - ν * k * k + B * k + C < 0 := by
    rw [hlame, hνk]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hk₁.le), mul_pos hν hk]
  let E := fun x t => Real.exp (-k * (D.b - x) - lam * (t₁ - t))
  let H := fun x t => u D.a t₁ + m * (E x t - Real.exp (-k * D.length))
  have hxE (x t : ℝ) : HasDerivAt (fun z => E z t) (E x t * k) x := by
    have H₁ := (((hasDerivAt_id x).const_sub D.b).const_mul (-k)).sub_const (lam * (t₁ - t))
    exact (H₁.congr_deriv (by simp : -k * (-1 : ℝ) = k)).exp
  have htE (x t : ℝ) : HasDerivAt (E x) (E x t * lam) t := by
    have H₁ := (((hasDerivAt_id t).const_sub t₁).const_mul lam).const_sub (-k * (D.b - x))
    exact (H₁.congr_deriv (by simp : -(lam * (-1 : ℝ)) = lam)).exp
  have hHx (x t : ℝ) := (((hxE x t).sub_const (Real.exp (-k * D.length))).const_mul m).const_add (u D.a t₁)
  have hHt (x t : ℝ) := (((htE x t).sub_const (Real.exp (-k * D.length))).const_mul m).const_add (u D.a t₁)
  let W (t : ℝ) : SpaceJet2On D (fun x => H x t) := {
    fx := fun x => m * (E x t * k)
    fxx := fun x => m * (E x t * k * k)
    interior_deriv := fun x _ => ⟨hHx x t, ((hxE x t).mul_const k).const_mul m⟩
    left_deriv := (hHx D.a t).hasDerivWithinAt
    right_deriv := (hHx D.b t).hasDerivWithinAt }
  have hleft (t : ℝ) (hs : t ∈ Icc t₀ t₁) : H D.a t ≤ u D.a t := by
    have hE : E D.a t ≤ Real.exp (-k * D.length) := Real.exp_le_exp.mpr (by
      change -k * D.length - lam * (t₁ - t) ≤ -k * D.length
      exact sub_le_self _ (mul_nonneg hlam.le (sub_nonneg.mpr hs.2)))
    have h : H D.a t ≤ u D.a t₁ := by
      dsimp only [H]
      linarith [mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hE)]
    exact h.trans (hmin D.a ⟨le_rfl, D.hab.le⟩ t hs)
  have hbottom (x : ℝ) (hx : x ∈ D.closed) : H x t₀ ≤ u x t₀ := by
    have hE : E x t₀ ≤ Real.exp (-k * D.length) := Real.exp_le_exp.mpr (by
      rw [hlam₀]
      linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sub_nonneg.mpr hx.2)])
    have h : H x t₀ ≤ u D.a t₁ := by
      dsimp only [H]
      linarith [mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hE)]
    exact h.trans (hmin x hx t₀ ⟨le_rfl, ht.le⟩)
  have hright (t : ℝ) (hs : t ∈ Icc t₀ t₁) : H D.b t ≤ u D.b t := by
    have hE : E D.b t ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [sub_self, mul_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg hlam.le (sub_nonneg.mpr hs.2)))
    have h : H D.b t ≤ u D.a t₁ + m := by
      dsimp only [H]
      linarith [mul_le_mul_of_nonneg_left hE hm.le, mul_nonneg hm.le (Real.exp_pos (-k * D.length)).le]
    exact h.trans (hgap t hs)
  have hres (x t : ℝ) (hx : x ∈ D.interior) (hs : t ∈ Ioc t₀ t₁) :
      μ * (m * (E x t * lam)) - ν * (W t).fxx x + b x t * (W t).fx x + c x t * H x t < 0 := by
    have hE : 0 < E x t := Real.exp_pos _
    have hb' := (le_abs_self (b x t)).trans (hb x hx t hs)
    have hp := mul_le_mul_of_nonneg_right hb' (mul_nonneg hm.le (mul_nonneg hE.le hk.le))
    have hH : H x t ≤ m * E x t := by dsimp only [H]; linarith [mul_nonneg hm.le (Real.exp_pos (-k * D.length)).le]
    have hq := (mul_le_mul_of_nonneg_left hH (hc x hx t hs).1).trans
      (mul_le_mul_of_nonneg_right (hc x hx t hs).2 (mul_nonneg hm.le hE.le))
    have hlt := mul_neg_of_neg_of_pos hneg (mul_pos hm hE)
    change μ * (m * (E x t * lam)) - ν * (m * (E x t * k * k)) + b x t * (m * (E x t * k)) + c x t * H x t < 0
    linarith only [hp, hq, hlt]
  let Z := fun p : ℝ × ℝ => H p.1 p.2 - u p.1 p.2
  let S := D.closed ×ˢ Icc t₀ t₁
  have hcont : Continuous fun p : ℝ × ℝ => H p.1 p.2 := by dsimp only [H, E]; fun_prop
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨x, t⟩, hxt, hz⟩ := hcompact.exists_isMaxOn ⟨(D.a, t₀), ⟨⟨le_rfl, D.hab.le⟩, le_rfl, ht.le⟩⟩
    (hcont.continuousOn.sub U.continuous)
  have hmax : Z (x, t) ≤ 0 := by
    by_contra! hzpos
    have hxc : x ∈ D.closed := hxt.1
    have htc : t ∈ Icc t₀ t₁ := hxt.2
    have hxi : x ∈ D.interior := by
      refine ⟨lt_of_le_of_ne hxc.1 ?_, lt_of_le_of_ne hxc.2 ?_⟩
      · intro hh; subst x; exact (not_lt_of_ge (sub_nonpos.mpr (hleft t htc))) hzpos
      · intro hh; subst x; exact (not_lt_of_ge (sub_nonpos.mpr (hright t htc))) hzpos
    have hti : t ∈ Ioc t₀ t₁ := ⟨lt_of_le_of_ne htc.1 (fun hh => by
      subst t; exact (not_lt_of_ge (sub_nonpos.mpr (hbottom x hxc))) hzpos), htc.2⟩
    let J := subSpaceJet (W t) (U.space t hti)
    obtain ⟨hdx, hdxx⟩ := spaceJet2On_at_interior_max J hxi (fun y hy => hz (show (y, t) ∈ S from ⟨hy, htc⟩))
    have hdt := time_max_deriv hti (f := fun s => H x s - u x s)
      (fun s hs => hz (show (x, s) ∈ S from ⟨hxc, hs⟩)) ((hHt x t).hasDerivWithinAt.sub (U.time x hxi t hti))
    change (W t).fx x - (U.space t hti).fx x = 0 at hdx
    change (W t).fxx x - (U.space t hti).fxx x ≤ 0 at hdxx
    nlinarith only [hres x t hxi hti, hLu x hxi t hti, mul_nonneg hμ.le hdt,
      mul_nonpos_of_nonneg_of_nonpos hν.le hdxx, congrArg (b x t * ·) hdx,
      mul_nonneg (hc x hxi t hti).1 hzpos.le]
  let J := subSpaceJet (W t₁) (U.space t₁ ⟨ht, le_rfl⟩)
  have heq : H D.a t₁ = u D.a t₁ := by simp [H, E, Domain1D.length]
  have hM : IsMaxOn (fun x => H x t₁ - u x t₁) D.closed D.a := by
    intro z hz'
    change Z (z, t₁) ≤ H D.a t₁ - u D.a t₁
    rw [heq, sub_self]
    exact (hz (show (z, t₁) ∈ S from ⟨hz', ht.le, le_rfl⟩)).trans hmax
  have hd : m * (E D.a t₁ * k) - d ≤ 0 := left_max_deriv hM J.left_deriv
  have he' : E D.a t₁ = Real.exp (-k * D.length) := by simp [E, Domain1D.length]
  rw [he'] at hd
  exact ⟨by linarith only [hd], (mul_pos hm (mul_pos (Real.exp_pos _) hk)).trans_le (sub_nonpos.mp hd)⟩

private def reflectWindow {D t₀ t₁ u} (U : WeakParabolicWindowOn D t₀ t₁ u) :
    WeakParabolicWindowOn (reflectDom D) t₀ t₁ (fun x t => u (-x) t) where
  continuous := U.continuous.comp
    (Continuous.continuousOn (f := fun p : ℝ × ℝ => (-p.1, p.2)) (by fun_prop))
    (fun p hp => ⟨reflect_closed D hp.1, hp.2⟩)
  space t ht := reflectJet (U.space t ht)
  ut x t := U.ut (-x) t
  time x hx t ht := U.time (-x) (reflect_interior hx) t ht

/-- Finite-window Hopf estimate for the inward derivative on the right. -/
theorem hopf_1d_parabolic_right_endpoint {D : Domain1D} {μ ν B C m t₀ t₁ : ℝ}
    {b c u : ℝ → ℝ → ℝ} (ht : t₀ < t₁) (hμ : 0 < μ) (hν : 0 < ν)
    (U : WeakParabolicWindowOn D t₀ t₁ u) (hm : 0 < m)
    (hb : ∀ x ∈ D.interior, ∀ t ∈ Ioc t₀ t₁, |b x t| ≤ B)
    (hc : ∀ x ∈ D.interior, ∀ t ∈ Ioc t₀ t₁, 0 ≤ c x t ∧ c x t ≤ C)
    (hLu : ∀ x ∈ D.interior, ∀ t (hs : t ∈ Ioc t₀ t₁),
      0 ≤ μ * U.ut x t - ν * (U.space t hs).fxx x + b x t * (U.space t hs).fx x + c x t * u x t)
    (ha : u D.b t₁ ≤ 0) (hmin : ∀ x ∈ D.closed, ∀ t ∈ Icc t₀ t₁, u D.b t₁ ≤ u x t)
    (hgap : ∀ t ∈ Icc t₀ t₁, u D.b t₁ + m ≤ u D.a t) :
    let k := (μ * D.length / (t₁ - t₀) + B + C + 1) / ν + 1
    let d := -(U.space t₁ ⟨ht, le_rfl⟩).fx D.b
    m * k * Real.exp (-k * D.length) ≤ d ∧ 0 < d := by
  let V := reflectWindow U
  have hv := hopf_1d_parabolic_left_endpoint (b := fun x t => -b (-x) t) (c := fun x t => c (-x) t)
    ht hμ hν V hm (fun x hx t hs => by simpa only [abs_neg] using hb (-x) (reflect_interior hx) t hs)
    (fun x hx t hs => hc (-x) (reflect_interior hx) t hs) (fun x hx t hs => by
      change 0 ≤ μ * U.ut (-x) t - ν * (U.space t hs).fxx (-x) +
        (-b (-x) t) * (-(U.space t hs).fx (-x)) + c (-x) t * u (-x) t
      simpa only [neg_mul_neg] using hLu (-x) (reflect_interior hx) t hs)
    (by simpa only [reflectDom, neg_neg] using ha)
    (fun x hx t hs => by simpa only [reflectDom, neg_neg] using hmin (-x) (reflect_closed D hx) t hs)
    (fun t hs => by simpa only [reflectDom, neg_neg] using hgap t hs)
  have he : (reflectDom D).length = D.length := by simp [reflectDom, Domain1D.length, sub_eq_add_neg, add_comm]
  intro k d
  dsimp only at hv
  rw [he] at hv
  simpa only [V, reflectWindow, reflectJet, reflectDom, neg_neg] using hv

end
end M8bCoupledRoots

namespace M8bCoupledRoots

open M7a1D Set

noncomputable section

/-! ## Coupled elliptic comparison -/

/-- Ordered residuals and wall traces for two profiles of the same stationary operator. -/
structure CoupledEllipticResidualLE (P : EllipticCoupled1DProblem)
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} (U₁ : SpaceJet2On P.dom u₁) (V₁ : SpaceJet2On P.dom v₁)
    (U₂ : SpaceJet2On P.dom u₂) (V₂ : SpaceJet2On P.dom v₂) : Prop where
  interior1 : ∀ x ∈ P.dom.interior,
    P.residual1 x (u₁ x) (v₁ x) (U₁.fx x) (U₁.fxx x) ≤
      P.residual1 x (u₂ x) (v₂ x) (U₂.fx x) (U₂.fxx x)
  interior2 : ∀ x ∈ P.dom.interior,
    P.residual2 x (u₁ x) (v₁ x) (V₁.fx x) (V₁.fxx x) ≤
      P.residual2 x (u₂ x) (v₂ x) (V₂.fx x) (V₂.fxx x)
  left1 : P.bcLeft1.evalLeft (u₁ P.dom.a) (U₁.fx P.dom.a) 0 ≤
    P.bcLeft1.evalLeft (u₂ P.dom.a) (U₂.fx P.dom.a) 0
  right1 : P.bcRight1.evalRight (u₁ P.dom.b) (U₁.fx P.dom.b) 0 ≤
    P.bcRight1.evalRight (u₂ P.dom.b) (U₂.fx P.dom.b) 0
  left2 : P.bcLeft2.evalLeft (v₁ P.dom.a) (V₁.fx P.dom.a) 0 ≤
    P.bcLeft2.evalLeft (v₂ P.dom.a) (V₂.fx P.dom.a) 0
  right2 : P.bcRight2.evalRight (v₁ P.dom.b) (V₁.fx P.dom.b) 0 ≤
    P.bcRight2.evalRight (v₂ P.dom.b) (V₂.fx P.dom.b) 0

private theorem stationary_peak_interior {D : Domain1D} {u : ℝ → ℝ} (U : SpaceJet2On D u)
    {Bl Br : BoundaryOp1D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    (ha : Bl.alpha * u D.a - Bl.beta * U.fx D.a ≤ 0)
    (hb : Br.alpha * u D.b + Br.beta * U.fx D.b ≤ 0)
    {x : ℝ} (hx : x ∈ D.closed) (hm : IsMaxOn u D.closed x) (hp : 0 < u x) :
    x ∈ D.interior := by
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · intro h
    subst x
    have hd := left_max_deriv hm U.left_deriv
    linarith [mul_pos hl.1 hp, mul_nonpos_of_nonneg_of_nonpos hl.2 hd]
  · intro h
    subst x
    have hd := right_max_deriv hm U.right_deriv
    linarith [mul_pos hr.1 hp, mul_nonneg hr.2 hd]

/-- Comparison from strict row increase in the positive weighted direction. The reaction
    hypotheses are needed only at the two profiles being compared. -/
theorem nn_coop_elliptic_strict_comparison {P : EllipticCoupled1DProblem}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} {r₁ r₂ : ℝ}
    {U₁ : SpaceJet2On P.dom u₁} {V₁ : SpaceJet2On P.dom v₁}
    {U₂ : SpaceJet2On P.dom u₂} {V₂ : SpaceJet2On P.dom v₂}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hl₁ : P.bcLeft1.IsStrictRobinOrDirichlet) (hb₁ : P.bcRight1.IsStrictRobinOrDirichlet)
    (hl₂ : P.bcLeft2.IsStrictRobinOrDirichlet) (hb₂ : P.bcRight2.IsStrictRobinOrDirichlet)
    (h : CoupledEllipticResidualLE P U₁ V₁ U₂ V₂)
    (h₁ : ∀ x ∈ P.dom.interior, u₂ x < u₁ x →
      (v₁ x - v₂ x) * r₁ ≤ (u₁ x - u₂ x) * r₂ → P.f1 x (u₂ x) (v₂ x) < P.f1 x (u₁ x) (v₁ x))
    (h₂ : ∀ x ∈ P.dom.interior, v₂ x < v₁ x →
      (u₁ x - u₂ x) * r₂ ≤ (v₁ x - v₂ x) * r₁ → P.f2 x (u₂ x) (v₂ x) < P.f2 x (u₁ x) (v₁ x)) :
    ∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x := by
  let U := subSpaceJet U₁ U₂
  let V := subSpaceJet V₁ V₂
  obtain ⟨a, ha, hma⟩ := isCompact_Icc.exists_isMaxOn ⟨P.dom.a, le_rfl, P.dom.hab.le⟩ U.continuousOn
  obtain ⟨b, hb, hmb⟩ := isCompact_Icc.exists_isMaxOn ⟨P.dom.a, le_rfl, P.dom.hab.le⟩ V.continuousOn
  change IsMaxOn (fun x => u₁ x - u₂ x) P.dom.closed a at hma
  change IsMaxOn (fun x => v₁ x - v₂ x) P.dom.closed b at hmb
  suffices hh : u₁ a - u₂ a ≤ 0 ∧ v₁ b - v₂ b ≤ 0 by
    intro x hx
    exact ⟨sub_nonpos.mp ((hma hx).trans hh.1), sub_nonpos.mp ((hmb hx).trans hh.2)⟩
  rcases le_total ((v₁ b - v₂ b) * r₁) ((u₁ a - u₂ a) * r₂) with hw | hw
  · have hn : u₁ a - u₂ a ≤ 0 := by
      by_contra! hp
      have hi := stationary_peak_interior U hl₁ hb₁ (by
        have e := h.left1
        dsimp [BoundaryOp1D.evalLeft, U, subSpaceJet] at e ⊢
        linarith) (by
        have e := h.right1
        dsimp [BoundaryOp1D.evalRight, U, subSpaceJet] at e ⊢
        linarith) ha hma hp
      obtain ⟨hf, hs⟩ := spaceJet2On_at_interior_max U hi hma
      have e := h.interior1 a hi
      have hg := h₁ a hi (sub_pos.mp hp) ((mul_le_mul_of_nonneg_right (hmb ha) hr₁.le).trans hw)
      simp only [EllipticCoupled1DProblem.residual1] at e
      change U₁.fx a - U₂.fx a = 0 at hf
      change U₁.fxx a - U₂.fxx a ≤ 0 at hs
      rw [sub_eq_zero.mp hf] at e
      nlinarith [mul_nonpos_of_nonneg_of_nonpos P.hnu1.le hs]
    exact ⟨hn, nonpos_of_mul_nonpos_left
      (hw.trans (mul_nonpos_of_nonpos_of_nonneg hn hr₂.le)) hr₁⟩
  · have hn : v₁ b - v₂ b ≤ 0 := by
      by_contra! hp
      have hi := stationary_peak_interior V hl₂ hb₂ (by
        have e := h.left2
        dsimp [BoundaryOp1D.evalLeft, V, subSpaceJet] at e ⊢
        linarith) (by
        have e := h.right2
        dsimp [BoundaryOp1D.evalRight, V, subSpaceJet] at e ⊢
        linarith) hb hmb hp
      obtain ⟨hf, hs⟩ := spaceJet2On_at_interior_max V hi hmb
      have e := h.interior2 b hi
      have hg := h₂ b hi (sub_pos.mp hp) ((mul_le_mul_of_nonneg_right (hma hb) hr₂.le).trans hw)
      simp only [EllipticCoupled1DProblem.residual2] at e
      change V₁.fx b - V₂.fx b = 0 at hf
      change V₁.fxx b - V₂.fxx b ≤ 0 at hs
      rw [sub_eq_zero.mp hf] at e
      nlinarith [mul_nonpos_of_nonneg_of_nonpos P.hnu2.le hs]
    exact ⟨nonpos_of_mul_nonpos_left (hw.trans (mul_nonpos_of_nonpos_of_nonneg hn hr₁.le)) hr₂, hn⟩

private theorem strict_weighted_row {m n L K d e : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 0 ≤ L)
    (hdet : L * K < m * n) (hd : 0 < d)
    (he : e * (n + L) ≤ d * (m + K)) : L * max 0 e < m * d := by
  rcases le_or_gt e 0 with he₀ | he₀
  · simpa only [max_eq_left he₀, mul_zero] using mul_pos hm hd
  · rw [max_eq_right he₀.le]
    apply lt_of_mul_lt_mul_right (a := n + L) _ (add_nonneg hn.le hL)
    nlinarith [mul_le_mul_of_nonneg_left he hL, mul_pos (sub_pos.mpr hdet) hd]

private theorem second_diagonal_pos {m₁ m₂ L₁₂ L₂₁ : ℝ}
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) : 0 < m₂ :=
  pos_of_mul_pos_right ((mul_nonneg hL₁₂ hL₂₁).trans_lt hdet) hm₁.le

/-- Diagonal dominance gives the two strict row inequalities with weights
    `m₂ + L₁₂` and `m₁ + L₂₁`. The one-sided bounds are local to the compared profiles. -/
theorem nn_coop_elliptic_comparison {P : EllipticCoupled1DProblem}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} {m₁ m₂ L₁₂ L₂₁ : ℝ}
    {U₁ : SpaceJet2On P.dom u₁} {V₁ : SpaceJet2On P.dom v₁}
    {U₂ : SpaceJet2On P.dom u₂} {V₂ : SpaceJet2On P.dom v₂}
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂)
    (hl₁ : P.bcLeft1.IsStrictRobinOrDirichlet) (hb₁ : P.bcRight1.IsStrictRobinOrDirichlet)
    (hl₂ : P.bcLeft2.IsStrictRobinOrDirichlet) (hb₂ : P.bcRight2.IsStrictRobinOrDirichlet)
    (h : CoupledEllipticResidualLE P U₁ V₁ U₂ V₂)
    (h₁ : ∀ x ∈ P.dom.interior, u₂ x < u₁ x →
      m₁ * (u₁ x - u₂ x) - L₁₂ * max 0 (v₁ x - v₂ x) ≤
        P.f1 x (u₁ x) (v₁ x) - P.f1 x (u₂ x) (v₂ x))
    (h₂ : ∀ x ∈ P.dom.interior, v₂ x < v₁ x →
      m₂ * (v₁ x - v₂ x) - L₂₁ * max 0 (u₁ x - u₂ x) ≤
        P.f2 x (u₁ x) (v₁ x) - P.f2 x (u₂ x) (v₂ x)) :
    ∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x := by
  have hm₂ := second_diagonal_pos hm₁ hL₁₂ hL₂₁ hdet
  apply nn_coop_elliptic_strict_comparison (add_pos_of_pos_of_nonneg hm₂ hL₁₂)
    (add_pos_of_pos_of_nonneg hm₁ hL₂₁) hl₁ hb₁ hl₂ hb₂ h
  · intro x hx hu hw
    linarith [h₁ x hx hu, strict_weighted_row hm₁ hm₂ hL₁₂ hdet (sub_pos.mpr hu) hw]
  · intro x hx hv hw
    have hdet' : L₂₁ * L₁₂ < m₂ * m₁ := by simpa only [mul_comm] using hdet
    linarith [h₂ x hx hv, strict_weighted_row hm₂ hm₁ hL₂₁ hdet' (sub_pos.mpr hv) hw]

private def negCoupledJet {D u} (J : SpaceJet2On D u) : SpaceJet2On D (fun x => -u x) where
  fx x := -J.fx x
  fxx x := -J.fxx x
  interior_deriv x hx := ⟨(J.interior_deriv x hx).1.neg, (J.interior_deriv x hx).2.neg⟩
  left_deriv := J.left_deriv.neg
  right_deriv := J.right_deriv.neg

/-- `PP` comparison orders the second row in the opposite direction. Its reduction to
    `NN` changes neither diffusion, drift, nor the wall coefficients. -/
theorem pp_coop_elliptic_comparison {P : EllipticCoupled1DProblem}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} {m₁ m₂ L₁₂ L₂₁ : ℝ}
    (U₁ : SpaceJet2On P.dom u₁) (V₁ : SpaceJet2On P.dom v₁)
    (U₂ : SpaceJet2On P.dom u₂) (V₂ : SpaceJet2On P.dom v₂)
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂)
    (hl₁ : P.bcLeft1.IsStrictRobinOrDirichlet) (hb₁ : P.bcRight1.IsStrictRobinOrDirichlet)
    (hl₂ : P.bcLeft2.IsStrictRobinOrDirichlet) (hb₂ : P.bcRight2.IsStrictRobinOrDirichlet)
    (hI₁ : ∀ x ∈ P.dom.interior,
      P.residual1 x (u₁ x) (v₁ x) (U₁.fx x) (U₁.fxx x) ≤
        P.residual1 x (u₂ x) (v₂ x) (U₂.fx x) (U₂.fxx x))
    (hI₂ : ∀ x ∈ P.dom.interior,
      P.residual2 x (u₂ x) (v₂ x) (V₂.fx x) (V₂.fxx x) ≤
        P.residual2 x (u₁ x) (v₁ x) (V₁.fx x) (V₁.fxx x))
    (ha₁ : P.bcLeft1.evalLeft (u₁ P.dom.a) (U₁.fx P.dom.a) 0 ≤
      P.bcLeft1.evalLeft (u₂ P.dom.a) (U₂.fx P.dom.a) 0)
    (hb₁' : P.bcRight1.evalRight (u₁ P.dom.b) (U₁.fx P.dom.b) 0 ≤
      P.bcRight1.evalRight (u₂ P.dom.b) (U₂.fx P.dom.b) 0)
    (ha₂ : P.bcLeft2.evalLeft (v₂ P.dom.a) (V₂.fx P.dom.a) 0 ≤
      P.bcLeft2.evalLeft (v₁ P.dom.a) (V₁.fx P.dom.a) 0)
    (hb₂' : P.bcRight2.evalRight (v₂ P.dom.b) (V₂.fx P.dom.b) 0 ≤
      P.bcRight2.evalRight (v₁ P.dom.b) (V₁.fx P.dom.b) 0)
    (h₁ : ∀ x ∈ P.dom.interior, u₂ x < u₁ x →
      m₁ * (u₁ x - u₂ x) - L₁₂ * max 0 (v₂ x - v₁ x) ≤
        P.f1 x (u₁ x) (v₁ x) - P.f1 x (u₂ x) (v₂ x))
    (h₂ : ∀ x ∈ P.dom.interior, v₁ x < v₂ x →
      m₂ * (v₂ x - v₁ x) - L₂₁ * max 0 (u₁ x - u₂ x) ≤
        P.f2 x (u₂ x) (v₂ x) - P.f2 x (u₁ x) (v₁ x)) :
    ∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₂ x ≤ v₁ x := by
  have h : CoupledEllipticResidualLE P.flipSecondComponent U₁ (negCoupledJet V₁) U₂
      (negCoupledJet V₂) := by
    refine ⟨?_, ?_, ha₁, hb₁', ?_, ?_⟩
    · intro x hx
      simpa only [EllipticCoupled1DProblem.residual1, EllipticCoupled1DProblem.flipSecondComponent,
        neg_neg] using hI₁ x hx
    · intro x hx
      have e := hI₂ x hx
      simp only [EllipticCoupled1DProblem.residual2] at e
      simp only [EllipticCoupled1DProblem.residual2, EllipticCoupled1DProblem.flipSecondComponent,
        negCoupledJet, neg_neg]
      linarith
    · simp [EllipticCoupled1DProblem.flipSecondComponent, negateBoundary,
        BoundaryOp1D.evalLeft, negCoupledJet] at ha₂ ⊢
      linarith
    · simp [EllipticCoupled1DProblem.flipSecondComponent, negateBoundary,
        BoundaryOp1D.evalRight, negCoupledJet] at hb₂' ⊢
      linarith
  have hle := nn_coop_elliptic_comparison (P := P.flipSecondComponent)
    hm₁ hL₁₂ hL₂₁ hdet hl₁ hb₁ hl₂ hb₂ h ?_ ?_
  · intro x hx
    exact ⟨(hle x hx).1, neg_le_neg_iff.mp (hle x hx).2⟩
  · intro x hx hu
    simpa only [EllipticCoupled1DProblem.flipSecondComponent, neg_neg, neg_sub_neg] using h₁ x hx hu
  · intro x hx hv
    simpa only [EllipticCoupled1DProblem.flipSecondComponent, neg_neg, neg_sub_neg] using
      h₂ x hx (neg_lt_neg_iff.mp hv)

/-! ## Green iteration in a product of ordered function intervals -/

open Filter MeasureTheory
open scoped Topology

/-- The state box over the closed spatial interval, with the pointwise product order. -/
def coupledGreenBox {ι : Type*} (D : Domain1D) (α β : ι → ℝ → ℝ) : Set (ℝ × (ι → ℝ)) :=
  {p | p.1 ∈ D.closed ∧ (fun i => α i p.1) ≤ p.2 ∧ p.2 ≤ (fun i => β i p.1)}

set_option maxHeartbeats 1500000 in
/-- Least and greatest fixed points of a Green operator on a product of Dirichlet
    barrier intervals. `G` is the reaction after diagonal screening. -/
theorem coupled_green_dirichlet_extremal {ι : Type*} {D : Domain1D}
    {ν c ga gb : ι → ℝ} {α β : ι → ℝ → ℝ} {G : ι → ℝ × (ι → ℝ) → ℝ}
    (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (α i)) (B : ∀ i, SpaceJet2On D (β i))
    (hab : ∀ x ∈ D.closed, ∀ i, α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ ga i ∧ ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ gb i ∧ gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -ν i * (A i).fxx x + c i * α i x ≤ G i (x, fun j => α j x))
    (hB : ∀ i x, x ∈ D.interior → G i (x, fun j => β j x) ≤ -ν i * (B i).fxx x + c i * β i x)
    (hcont : ∀ i, ContinuousOn (G i) (coupledGreenBox D α β))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => G i (x, s))
      (Icc (fun j => α j x) (fun j => β j x))) :
    ∃ lo hi : ι → ℝ → ℝ,
      (∀ i, ContinuousOn (lo i) D.closed ∧ ContinuousOn (hi i) D.closed) ∧
      (∀ i x, x ∈ D.closed → α i x ≤ lo i x ∧ lo i x ≤ hi i x ∧ hi i x ≤ β i x) ∧
      (∀ i, EqOn (lo i) (screenedGreenSolve D (ν i) (c i) (ga i) (gb i)
        (fun x => G i (x, fun j => lo j x))) D.closed ∧
        EqOn (hi i) (screenedGreenSolve D (ν i) (c i) (ga i) (gb i)
        (fun x => G i (x, fun j => hi j x))) D.closed) ∧
      (∀ w : ι → ℝ → ℝ, (∀ i, ContinuousOn (w i) D.closed) →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        (∀ i, EqOn (w i) (screenedGreenSolve D (ν i) (c i) (ga i) (gb i)
          (fun x => G i (x, fun j => w j x))) D.closed) →
        ∀ i x, x ∈ D.closed → lo i x ≤ w i x ∧ w i x ≤ hi i x) := by
  let f (z : ι → ℝ → ℝ) (i : ι) (x : ℝ) := G i (x, fun j => z j x)
  let T (z : ι → ℝ → ℝ) (i : ι) := screenedGreenSolve D (ν i) (c i) (ga i) (gb i) (f z i)
  let Band (z : ι → ℝ → ℝ) := ∀ i x, x ∈ D.closed → α i x ≤ z i x ∧ z i x ≤ β i x
  let S := {z : ι → ℝ → ℝ | (∀ i, ContinuousOn (z i) D.closed) ∧ Band z}
  let LE (u v : ι → ℝ → ℝ) := ∀ i x, x ∈ D.closed → u i x ≤ v i x
  have hmap {z} (hz : Band z) : MapsTo (fun x => (x, fun j => z j x)) D.closed (coupledGreenBox D α β) :=
    fun x hx => ⟨hx, fun i => (hz i x hx).1, fun i => (hz i x hx).2⟩
  have hfc {z} (hz : z ∈ S) (i : ι) : ContinuousOn (f z i) D.closed :=
    (hcont i).comp (continuous_id.continuousOn.prodMk (continuousOn_pi.2 hz.1)) (hmap hz.2)
  have hfmono {u v} (hu : Band u) (hv : Band v) (hle : LE u v) (i x) (hx : x ∈ D.closed) :
      f u i x ≤ f v i x := hmono i x hx (hmap hu hx).2 (hmap hv hx).2 (fun j => hle j x hx)
  have hα : α ∈ S := ⟨fun i => (A i).continuousOn, fun i x hx => ⟨le_rfl, hab x hx i⟩⟩
  have hβ : β ∈ S := ⟨fun i => (B i).continuousOn, fun i x hx => ⟨hab x hx i, le_rfl⟩⟩
  have hTs : MapsTo T S S := by
    intro z hz
    refine ⟨fun i => (screenedGreenSolveJet D (hν i) (hc i) (ga i) (gb i) (hfc hz i)).continuousOn, ?_⟩
    intro i
    let J := (screenedGreenSolveJet D (hν i) (hc i) (ga i) (gb i) (hfc hz i)).toSpaceJet2On
    obtain ⟨he, ha, hb⟩ := screenedGreenSolve_equation D (hν i) (hc i) (ga i) (gb i) (hfc hz i)
    have he' (x : ℝ) (hx : x ∈ D.interior) : -ν i * J.fxx x +
        c i * screenedGreenSolve D (ν i) (c i) (ga i) (gb i) (f z i) x = f z i x :=
      he x (Ioo_subset_Icc_self hx)
    have h₁ := elliptic_1d_dirichlet_residual_comparison (hν i) (b := fun _ => 0) (c := fun _ => c i)
      (A i) J ⟨(hla i).1.trans_eq ha.symm, (hlb i).1.trans_eq hb.symm⟩ (fun _ _ => hc i) (fun x hx => by
        simp only [zero_mul, add_zero, he' x hx]
        exact (hA i x hx).trans (hfmono hα.2 hz.2 (fun j y hy => (hz.2 j y hy).1) i x (Ioo_subset_Icc_self hx)))
    have h₂ := elliptic_1d_dirichlet_residual_comparison (hν i) (b := fun _ => 0) (c := fun _ => c i)
      J (B i) ⟨ha.trans_le (hla i).2, hb.trans_le (hlb i).2⟩ (fun _ _ => hc i) (fun x hx => by
        simp only [zero_mul, add_zero, he' x hx]
        exact (hfmono hz.2 hβ.2 (fun j y hy => (hz.2 j y hy).2) i x (Ioo_subset_Icc_self hx)).trans (hB i x hx))
    exact fun x hx => ⟨h₁ x hx, h₂ x hx⟩
  have hTmono {u v} (hu : u ∈ S) (hv : v ∈ S) (hle : LE u v) : LE (T u) (T v) :=
    fun i => screenedGreenSolve_mono (hν i) (hc i) (hfc hu i) (hfc hv i) le_rfl le_rfl (hfmono hu.2 hv.2 hle i)
  let a := fun n => T^[n] α
  let b := fun n => T^[n] β
  have ha (n : ℕ) : a n ∈ S := hTs.iterate n hα
  have hb (n : ℕ) : b n ∈ S := hTs.iterate n hβ
  have hasucc (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' T n α
  have hbsucc (n : ℕ) : b (n+1) = T (b n) := Function.iterate_succ_apply' T n β
  have hinc (n : ℕ) : LE (a n) (a (n+1)) := by
    induction n with
    | zero => exact fun i x hx => ((ha 1).2 i x hx).1
    | succ n ih => simpa only [hasucc (n + 1), hasucc n] using hTmono (ha n) (ha (n+1)) ih
  have hdec (n : ℕ) : LE (b (n+1)) (b n) := by
    induction n with
    | zero => exact fun i x hx => ((hb 1).2 i x hx).2
    | succ n ih => simpa only [hbsucc (n + 1), hbsucc n] using hTmono (hb (n+1)) (hb n) ih
  let lo (i : ι) (x : ℝ) := ⨆ n, a n i x
  let hi (i : ι) (x : ℝ) := ⨅ n, b n i x
  have hlo i x (hx : x ∈ D.closed) : Tendsto (fun n => a n i x) atTop (𝓝 (lo i x)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hinc n i x hx)
      ⟨β i x, by rintro _ ⟨n, rfl⟩; exact ((ha n).2 i x hx).2⟩
  have hhi i x (hx : x ∈ D.closed) : Tendsto (fun n => b n i x) atTop (𝓝 (hi i x)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => hdec n i x hx)
      ⟨α i x, by rintro _ ⟨n, rfl⟩; exact ((hb n).2 i x hx).1⟩
  have hlimBand {z : ℕ → ι → ℝ → ℝ} {w} (hz : ∀ n, z n ∈ S)
      (ht : ∀ i x, x ∈ D.closed → Tendsto (fun n => z n i x) atTop (𝓝 (w i x))) : Band w :=
    fun i x hx => ⟨ge_of_tendsto (ht i x hx) (Eventually.of_forall fun n => ((hz n).2 i x hx).1),
      le_of_tendsto (ht i x hx) (Eventually.of_forall fun n => ((hz n).2 i x hx).2)⟩
  have hfix {z : ℕ → ι → ℝ → ℝ} {w} (hz : ∀ n, z n ∈ S) (hs : ∀ n, z (n+1) = T (z n))
      (ht : ∀ i x, x ∈ D.closed → Tendsto (fun n => z n i x) atTop (𝓝 (w i x))) (i : ι) :
      ContinuousOn (w i) D.closed ∧ EqOn (w i) (T w i) D.closed := by
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact D.closed).exists_bound_of_continuousOn (hfc hα i)
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc : IsCompact D.closed).exists_bound_of_continuousOn (hfc hβ i)
    have hM (n : ℕ) (x : ℝ) (hx : x ∈ D.closed) : |f (z n) i x| ≤ max M₁ M₂ := by
      have hl := hfmono hα.2 (hz n).2 (fun j y hy => ((hz n).2 j y hy).1) i x hx
      have hr := hfmono (hz n).2 hβ.2 (fun j y hy => ((hz n).2 j y hy).2) i x hx
      exact abs_le.mpr ⟨(neg_le_neg ((hM₁ x hx).trans (le_max_left _ _))).trans ((neg_abs_le _).trans hl),
        hr.trans ((le_abs_self _).trans ((hM₂ x hx).trans (le_max_right _ _)))⟩
    have hshift (x : ℝ) (hx : x ∈ D.closed) : Tendsto (fun n => T (z n) i x) atTop (𝓝 (w i x)) := by
      simp only [← hs]
      exact (ht i x hx).comp (tendsto_add_atTop_nat 1)
    refine ⟨screenedGreenSolve_continuousOn_of_sequence (hν i) (hc i) (fun n => hfc (hz n) i) hM hshift, ?_⟩
    intro x hx
    apply tendsto_nhds_unique (hshift x hx)
    have hm (n : ℕ) : AEStronglyMeasurable (f (z n) i) (volume.restrict D.closed) :=
      ((hfc (hz n) i).integrableOn_compact isCompact_Icc).aestronglyMeasurable
    refine screenedGreenSolve_tendsto_of_pointwise hm hM (fun y hy => ?_) x
    exact Tendsto.comp (hcont i (y, fun j => w j y) (hmap (hlimBand hz ht) hy))
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun n => (y, fun j => z n j y))
        (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun j => ht j y hy))
        (Eventually.of_forall fun n => hmap (hz n).2 hy))
  have L := hfix ha hasucc hlo
  have H := hfix hb hbsucc hhi
  have trap (w : ι → ℝ → ℝ) (hw : w ∈ S) (hW : ∀ i, EqOn (w i) (T w i) D.closed) :
      ∀ i x, x ∈ D.closed → lo i x ≤ w i x ∧ w i x ≤ hi i x := by
    have hs (n : ℕ) : LE (a n) w ∧ LE w (b n) := by
      induction n with
      | zero => exact ⟨fun i x hx => (hw.2 i x hx).1, fun i x hx => (hw.2 i x hx).2⟩
      | succ n ih =>
        rw [hasucc, hbsucc]
        exact ⟨fun i x hx => (hTmono (ha n) hw ih.1 i x hx).trans_eq (hW i hx).symm,
          fun i x hx => (hW i hx).trans_le (hTmono hw (hb n) ih.2 i x hx)⟩
    exact fun i x hx => ⟨le_of_tendsto (hlo i x hx) (Eventually.of_forall fun n => (hs n).1 i x hx),
      ge_of_tendsto (hhi i x hx) (Eventually.of_forall fun n => (hs n).2 i x hx)⟩
  have hloB := hlimBand ha hlo
  have hhiB := hlimBand hb hhi
  exact ⟨lo, hi, fun i => ⟨(L i).1, (H i).1⟩,
    fun i x hx => ⟨(hloB i x hx).1, (trap hi ⟨fun j => (H j).1, hhiB⟩ (fun j => (H j).2) i x hx).1,
      (hhiB i x hx).2⟩, fun i => ⟨(L i).2, (H i).2⟩, fun w hw hbnd => trap w ⟨hw, hbnd⟩⟩

/-- Classical Dirichlet equations with one diagonal diffusion for each component. -/
def IsProductDirichletSolution {ι : Type*} (D : Domain1D) (ν ga gb : ι → ℝ)
    (F : ι → ℝ × (ι → ℝ) → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  ∀ i, ∃ J : StrongSpaceC2On D (u i), u i D.a = ga i ∧ u i D.b = gb i ∧
    ∀ x ∈ D.interior, -ν i * J.fxx x + F i (x, fun j => u j x) = 0

set_option maxHeartbeats 1500000 in
/-- The order on the components is the ordinary product order. Signed changes of variables
    allow the same iteration to be applied to systems with reversed coordinates. -/
theorem product_dirichlet_existence_extremal {ι : Type*} {D : Domain1D}
    {ν c ga gb : ι → ℝ} {α β : ι → ℝ → ℝ} {F : ι → ℝ × (ι → ℝ) → ℝ}
    (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (α i)) (B : ∀ i, SpaceJet2On D (β i))
    (hab : ∀ x ∈ D.closed, ∀ i, α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ ga i ∧ ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ gb i ∧ gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -ν i * (A i).fxx x + F i (x, fun j => α j x) ≤ 0)
    (hB : ∀ i x, x ∈ D.interior → 0 ≤ -ν i * (B i).fxx x + F i (x, fun j => β j x))
    (hcont : ∀ i, ContinuousOn (F i) (coupledGreenBox D α β))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => c i * s i - F i (x, s))
      (Icc (fun j => α j x) (fun j => β j x))) :
    ∃ lo hi : ι → ℝ → ℝ, IsProductDirichletSolution D ν ga gb F lo ∧
      IsProductDirichletSolution D ν ga gb F hi ∧
      (∀ i x, x ∈ D.closed → α i x ≤ lo i x ∧ lo i x ≤ hi i x ∧ hi i x ≤ β i x) ∧
      (∀ w, IsProductDirichletSolution D ν ga gb F w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i x, x ∈ D.closed → lo i x ≤ w i x ∧ w i x ≤ hi i x) := by
  let G (i : ι) (p : ℝ × (ι → ℝ)) := c i * p.2 i - F i p
  have hGc (i : ι) : ContinuousOn (G i) (coupledGreenBox D α β) :=
    (((continuous_apply i).comp continuous_snd).continuousOn.const_mul (c i)).sub (hcont i)
  obtain ⟨lo, hi, hC, hbox, hEq, htrap⟩ := coupled_green_dirichlet_extremal (G := G) hν hc A B
    hab hla hlb (fun i x hx => by dsimp [G]; linarith [hA i x hx])
    (fun i x hx => by dsimp [G]; linarith [hB i x hx]) hGc hmono
  have hfc {w : ι → ℝ → ℝ} (hw : ∀ i, ContinuousOn (w i) D.closed)
      (hwb : ∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) (i : ι) :
      ContinuousOn (fun x => G i (x, fun j => w j x)) D.closed :=
    (hGc i).comp (continuous_id.continuousOn.prodMk (continuousOn_pi.2 hw))
      (fun x hx => ⟨hx, fun j => (hwb j x hx).1, fun j => (hwb j x hx).2⟩)
  have solid {w : ι → ℝ → ℝ} (hw : ∀ i, ContinuousOn (w i) D.closed)
      (hwb : ∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x)
      (he : ∀ i, EqOn (w i) (screenedGreenSolve D (ν i) (c i) (ga i) (gb i)
        (fun x => G i (x, fun j => w j x))) D.closed) : IsProductDirichletSolution D ν ga gb F w := by
    intro i
    let J := screenedGreenSolveJet D (hν i) (hc i) (ga i) (gb i) (hfc hw hwb i)
    let K : StrongSpaceC2On D (w i) := {
      fx := J.fx
      fxx := J.fxx
      deriv := fun x hx => (J.deriv x hx).congr_of_mem (fun y hy => he i hy) hx
      deriv2 := J.deriv2
      continuous_fxx := J.continuous_fxx }
    obtain ⟨hode, ha, hb⟩ := screenedGreenSolve_equation D (hν i) (hc i) (ga i) (gb i) (hfc hw hwb i)
    refine ⟨K, (he i ⟨le_rfl, D.hab.le⟩).trans ha, (he i ⟨D.hab.le, le_rfl⟩).trans hb, ?_⟩
    intro x hx
    have H := hode x (Ioo_subset_Icc_self hx)
    change -ν i * K.fxx x + c i * screenedGreenSolve D (ν i) (c i) (ga i) (gb i)
      (fun x => G i (x, fun j => w j x)) x = c i * w i x - F i (x, fun j => w j x) at H
    rw [← he i (Ioo_subset_Icc_self hx)] at H
    linarith
  refine ⟨lo, hi, solid (fun i => (hC i).1) (fun i x hx => ⟨(hbox i x hx).1,
    (hbox i x hx).2.1.trans (hbox i x hx).2.2⟩) (fun i => (hEq i).1),
    solid (fun i => (hC i).2) (fun i x hx => ⟨(hbox i x hx).1.trans (hbox i x hx).2.1,
      (hbox i x hx).2.2⟩) (fun i => (hEq i).2), hbox, ?_⟩
  intro w hW hbnd
  have hw (i : ι) := (hW i).choose.continuousOn
  apply htrap w hw hbnd
  intro i
  obtain ⟨J, ha, hb, hj⟩ := hW i
  apply screenedGreenSolve_eq_of_jet (hν i) (hc i) (hfc hw hbnd i) J.toSpaceJet2On ha hb
  intro x hx
  change -ν i * J.fxx x + c i * w i x = c i * w i x - F i (x, fun j => w j x)
  linarith [hj x hx]

/-- Indexing of a pair of components: `false` is first and `true` is second. -/
def components2 {α : Type*} (a b : α) : Bool → α
  | false => a
  | true => b

/-- The order on the two arguments of both reactions is `(u,v)`. -/
def reaction2 (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) (i : Bool) (p : ℝ × (Bool → ℝ)) : ℝ :=
  components2 f₁ f₂ i p.1 (p.2 false) (p.2 true)

/-- Cooperative Dirichlet extremals: the two screened reactions are increasing in
    the ordinary product order on the barrier box. -/
theorem nn_coop_elliptic_existence_extremal {D : Domain1D}
    {ν c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (α i)) (B : ∀ i, SpaceJet2On D (β i))
    (hab : ∀ x ∈ D.closed, ∀ i, α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ ga i ∧ ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ gb i ∧ gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -ν i * (A i).fxx x + reaction2 f₁ f₂ i (x, fun j => α j x) ≤ 0)
    (hB : ∀ i x, x ∈ D.interior → 0 ≤ -ν i * (B i).fxx x + reaction2 f₁ f₂ i (x, fun j => β j x))
    (hcont : ∀ i, ContinuousOn (reaction2 f₁ f₂ i) (coupledGreenBox D α β))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => c i * s i - reaction2 f₁ f₂ i (x, s))
      (Icc (fun j => α j x) (fun j => β j x))) :
    ∃ lo hi : Bool → ℝ → ℝ, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) lo ∧
      IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) hi ∧
      (∀ i x, x ∈ D.closed → α i x ≤ lo i x ∧ lo i x ≤ hi i x ∧ hi i x ≤ β i x) ∧
      (∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i x, x ∈ D.closed → lo i x ≤ w i x ∧ w i x ≤ hi i x) :=
  product_dirichlet_existence_extremal hν hc A B hab hla hlb hA hB hcont hmono

/-- Strictly dominant rows cannot support positive nonnegative widths with zero Dirichlet data. -/
theorem elliptic_two_widths_eq_zero {D : Domain1D} {ν₁ ν₂ m₁ m₂ L₁₂ L₂₁ : ℝ}
    {b₁ b₂ u v : ℝ → ℝ} (U : SpaceJet2On D u) (V : SpaceJet2On D v)
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hm₁ : 0 < m₁)
    (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁) (hdet : L₁₂ * L₂₁ < m₁ * m₂)
    (h0 : ∀ x ∈ D.closed, 0 ≤ u x ∧ 0 ≤ v x)
    (ha : u D.a ≤ 0 ∧ v D.a ≤ 0) (hb : u D.b ≤ 0 ∧ v D.b ≤ 0)
    (h₁ : ∀ x ∈ D.interior, ellipticLinearResidual ν₁ b₁ (fun _ => m₁) x (u x) (U.fx x) (U.fxx x) ≤ L₁₂ * v x)
    (h₂ : ∀ x ∈ D.interior, ellipticLinearResidual ν₂ b₂ (fun _ => m₂) x (v x) (V.fx x) (V.fxx x) ≤ L₂₁ * u x) :
    ∀ x ∈ D.closed, u x = 0 ∧ v x = 0 := by
  let B : BoundaryOp1D := ⟨1, 0, fun _ => 0⟩
  let P : EllipticCoupled1DProblem := ⟨D, ν₁, ν₂, hν₁, hν₂, b₁, b₂,
    fun _ y z => m₁ * y - L₁₂ * z, fun _ y z => m₂ * z - L₂₁ * y, B, B, B, B⟩
  have he : CoupledEllipticResidualLE P U V (constantSpace D 0) (constantSpace D 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have H := h₁ x hx
      simp only [ellipticLinearResidual] at H
      simp [P, EllipticCoupled1DProblem.residual1, constantSpace]
      linarith
    · intro x hx
      have H := h₂ x hx
      simp only [ellipticLinearResidual] at H
      simp [P, EllipticCoupled1DProblem.residual2, constantSpace]
      linarith
    · simpa [P, B, BoundaryOp1D.evalLeft] using ha.1
    · simpa [P, B, BoundaryOp1D.evalRight] using hb.1
    · simpa [P, B, BoundaryOp1D.evalLeft] using ha.2
    · simpa [P, B, BoundaryOp1D.evalRight] using hb.2
  have hw : B.IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have hv := nn_coop_elliptic_comparison hm₁ hL₁₂ hL₂₁ hdet
    (show P.bcLeft1.IsStrictRobinOrDirichlet from hw) hw hw hw he (by
      intro x hx _
      simp [P, max_eq_right (h0 x (Ioo_subset_Icc_self hx)).2]) (by
      intro x hx _
      simp [P, max_eq_right (h0 x (Ioo_subset_Icc_self hx)).1])
  exact fun x hx => ⟨le_antisymm (hv x hx).1 (h0 x hx).1, le_antisymm (hv x hx).2 (h0 x hx).2⟩

/-! ## Alternating `NP` Dirichlet iteration -/

/-- The order on the signed coordinates is `(uLo, vLo, -uHi, -vHi)`. In each row
    the crossed argument is selected to make the screened reaction increasing. -/
def reactionNP (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) (i : Fin 4) (p : ℝ × (Fin 4 → ℝ)) : ℝ :=
  ![f₁ p.1 (p.2 0) (p.2 1), f₂ p.1 (-p.2 2) (p.2 1),
    -f₁ p.1 (-p.2 2) (-p.2 3), -f₂ p.1 (p.2 0) (-p.2 3)] i

/-- Duplicate a two-component coefficient into the four equations. -/
def duplicateNP (a : Bool → ℝ) : Fin 4 → ℝ := ![a false, a true, a false, a true]

/-- Duplicate Dirichlet data with the signs of the lifted coordinates. -/
def signedNP (a : Bool → ℝ) : Fin 4 → ℝ := ![a false, a true, -a false, -a true]

/-- Lower obstacle of the signed system. -/
def lowerNP (α β : Bool → ℝ → ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  ![α false x, α true x, -β false x, -β true x] i

/-- Upper obstacle of the signed system. -/
def upperNP (α β : Bool → ℝ → ℝ) := lowerNP β α

private def transportCoupledJet {D : Domain1D} {u v : ℝ → ℝ}
    (J : SpaceJet2On D u) (h : u = v) : SpaceJet2On D v where
  fx := J.fx
  fxx := J.fxx
  interior_deriv x hx := ⟨h ▸ (J.interior_deriv x hx).1, (J.interior_deriv x hx).2⟩
  left_deriv := h ▸ J.left_deriv
  right_deriv := h ▸ J.right_deriv

private def flipNP : Fin 4 → Fin 4 := ![2, 3, 0, 1]

private def reflectNP (z : Fin 4 → ℝ → ℝ) (i : Fin 4) (x : ℝ) : ℝ := -z (flipNP i) x

private def negStrongJet {D u} (J : StrongSpaceC2On D u) : StrongSpaceC2On D (fun x => -u x) where
  fx x := -J.fx x
  fxx x := -J.fxx x
  deriv x hx := (J.deriv x hx).neg
  deriv2 x hx := (J.deriv2 x hx).neg
  continuous_fxx := J.continuous_fxx.neg

private theorem reflectNP_reaction (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) (w : Fin 4 → ℝ → ℝ) (i : Fin 4) (x : ℝ) :
    reactionNP f₁ f₂ i (x, fun j => reflectNP w j x) = -reactionNP f₁ f₂ (flipNP i) (x, fun j => w j x) := by
  fin_cases i <;> simp [flipNP, reactionNP, reflectNP]

private theorem reflectNP_solution {D : Domain1D} {ν ga gb : Bool → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {w : Fin 4 → ℝ → ℝ} (h : IsProductDirichletSolution D (duplicateNP ν) (signedNP ga) (signedNP gb)
      (reactionNP f₁ f₂) w) : IsProductDirichletSolution D (duplicateNP ν) (signedNP ga) (signedNP gb)
      (reactionNP f₁ f₂) (reflectNP w) := by
  intro i
  obtain ⟨J, ha, hb, hj⟩ := h (flipNP i)
  have he (v : Bool → ℝ) : -signedNP v (flipNP i) = signedNP v i := by
    fin_cases i <;> simp [flipNP, signedNP]
  have hd : duplicateNP ν (flipNP i) = duplicateNP ν i := by
    fin_cases i <;> rfl
  refine ⟨negStrongJet J, (congrArg Neg.neg ha).trans (he ga), (congrArg Neg.neg hb).trans (he gb), ?_⟩
  intro x hx
  simp only [negStrongJet, reflectNP_reaction]
  have H := hj x hx
  rw [hd] at H
  linarith

private theorem liftNP_solution {D : Domain1D} {ν ga gb : Bool → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {w : Bool → ℝ → ℝ} (h : IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w) :
    IsProductDirichletSolution D (duplicateNP ν) (signedNP ga) (signedNP gb) (reactionNP f₁ f₂) (lowerNP w w) := by
  obtain ⟨U, hua, hub, hu⟩ := h false
  obtain ⟨V, hva, hvb, hv⟩ := h true
  intro i
  fin_cases i
  · refine ⟨U, hua, hub, fun x hx => ?_⟩
    simpa [lowerNP, duplicateNP, reactionNP, reaction2, components2] using hu x hx
  · refine ⟨V, hva, hvb, fun x hx => ?_⟩
    simpa [lowerNP, duplicateNP, reactionNP, reaction2, components2] using hv x hx
  · refine ⟨negStrongJet U, congrArg Neg.neg hua, congrArg Neg.neg hub, fun x hx => ?_⟩
    have he := hu x hx
    simp [lowerNP, duplicateNP, reactionNP, negStrongJet]
    simp [reaction2, components2] at he
    linarith
  · refine ⟨negStrongJet V, congrArg Neg.neg hva, congrArg Neg.neg hvb, fun x hx => ?_⟩
    have he := hv x hx
    simp [lowerNP, duplicateNP, reactionNP, negStrongJet]
    simp [reaction2, components2] at he
    linarith

/-- Four classical quasisolutions, encoded by two ordinary and two negated components. -/
def IsNPEllipticQuasisolution (D : Domain1D) (ν ga gb : Bool → ℝ)
    (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) (uLo vLo uHi vHi : ℝ → ℝ) : Prop :=
  IsProductDirichletSolution D (duplicateNP ν) (signedNP ga) (signedNP gb) (reactionNP f₁ f₂)
    (lowerNP (components2 uLo vLo) (components2 uHi vHi))

set_option maxHeartbeats 1500000 in
/-- Four `NP` quasisolutions, trapped by the given obstacles and trapping every
    classical solution in the same Dirichlet box. -/
theorem np_mixed_coupled_quasisolution_existence {D : Domain1D}
    {ν c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (lowerNP α β i))
    (hab : ∀ i x, x ∈ D.closed → α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ ga i ∧ ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ gb i ∧ gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -(duplicateNP ν) i * (A i).fxx x +
      reactionNP f₁ f₂ i (x, fun j => lowerNP α β j x) ≤ 0)
    (hcont : ∀ i, ContinuousOn (reactionNP f₁ f₂ i) (coupledGreenBox D (lowerNP α β) (upperNP α β)))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => duplicateNP c i * s i - reactionNP f₁ f₂ i (x, s))
      (Icc (fun j => lowerNP α β j x) (fun j => upperNP α β j x))) :
    ∃ uLo vLo uHi vHi : ℝ → ℝ, IsNPEllipticQuasisolution D ν ga gb f₁ f₂ uLo vLo uHi vHi ∧
      (∀ x ∈ D.closed, (α false x ≤ uLo x ∧ uLo x ≤ uHi x ∧ uHi x ≤ β false x) ∧
        (α true x ≤ vLo x ∧ vLo x ≤ vHi x ∧ vHi x ≤ β true x)) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ x ∈ D.closed, (uLo x ≤ w false x ∧ w false x ≤ uHi x) ∧
          (vLo x ≤ w true x ∧ w true x ≤ vHi x) := by
  have hre (i : Fin 4) : (fun x => -lowerNP α β (flipNP i) x) = upperNP α β i := by
    fin_cases i <;> funext x <;> simp [lowerNP, upperNP, flipNP]
  have hred (i : Fin 4) (x : ℝ) : -upperNP α β (flipNP i) x = lowerNP α β i x := by
    fin_cases i <;> simp [lowerNP, upperNP, flipNP]
  let B (i : Fin 4) : SpaceJet2On D (upperNP α β i) :=
    transportCoupledJet (negCoupledJet (A (flipNP i))) (hre i)
  have hB (i : Fin 4) (x : ℝ) (hx : x ∈ D.interior) : 0 ≤
      -(duplicateNP ν) i * (B i).fxx x + reactionNP f₁ f₂ i (x, fun j => upperNP α β j x) := by
    have hb' : (B i).fxx x = -(A (flipNP i)).fxx x := rfl
    have heq : (fun j => upperNP α β j x) = fun j => reflectNP (lowerNP α β) j x := by
      funext j
      exact (congrFun (hre j) x).symm
    have hv : duplicateNP ν (flipNP i) = duplicateNP ν i := by fin_cases i <;> rfl
    rw [hb', heq, reflectNP_reaction]
    linarith only [hA (flipNP i) x hx, congrArg (fun q => q * (A (flipNP i)).fxx x) hv]
  have hp (f : Bool → ℝ) (hf : ∀ i, 0 < f i) (i : Fin 4) : 0 < duplicateNP f i := by
    fin_cases i <;> first | exact hf false | exact hf true
  have hlt (x : ℝ) (hx : x ∈ D.closed) (i : Fin 4) : lowerNP α β i x ≤ upperNP α β i x := by
    fin_cases i <;> simp [lowerNP, upperNP] <;> first | exact hab false x hx | exact hab true x hx
  have hbdy (g : Bool → ℝ) (y : ℝ) (h : ∀ i, α i y ≤ g i ∧ g i ≤ β i y) (i : Fin 4) :
      lowerNP α β i y ≤ signedNP g i ∧ signedNP g i ≤ upperNP α β i y := by
    fin_cases i
    · exact h false
    · exact h true
    · exact ⟨neg_le_neg (h false).2, neg_le_neg (h false).1⟩
    · exact ⟨neg_le_neg (h true).2, neg_le_neg (h true).1⟩
  obtain ⟨l, h, hls, _, hbnd, htrap⟩ := product_dirichlet_existence_extremal (hp ν hν) (hp c hc)
    A B hlt (hbdy _ _ hla) (hbdy _ _ hlb) hA hB hcont hmono
  have hreflect := htrap (reflectNP l) (reflectNP_solution hls) (by
    intro i x hx
    have H := hbnd (flipNP i) x hx
    exact ⟨(hred i x).symm.trans_le (neg_le_neg (H.2.1.trans H.2.2)),
      (neg_le_neg H.1).trans_eq (congrFun (hre i) x)⟩)
  have he : lowerNP (components2 (l 0) (l 1)) (components2 (fun x => -l 2 x) (fun x => -l 3 x)) = l := by
    funext i x
    fin_cases i <;> simp [lowerNP, components2]
  refine ⟨l 0, l 1, (fun x => -l 2 x), (fun x => -l 3 x), ?_, ?_, ?_⟩
  · unfold IsNPEllipticQuasisolution
    rwa [he]
  · intro x hx
    have H₂ : -β false x ≤ l 2 x := (hbnd 2 x hx).1
    have H₃ : -β true x ≤ l 3 x := (hbnd 3 x hx).1
    exact ⟨⟨(hbnd 0 x hx).1, (hreflect 0 x hx).1, by simpa only [neg_neg] using neg_le_neg H₂⟩,
      ⟨(hbnd 1 x hx).1, (hreflect 1 x hx).1, by simpa only [neg_neg] using neg_le_neg H₃⟩⟩
  · intro w hw hbox x hx
    have H := htrap (lowerNP w w) (liftNP_solution hw) (by
      intro i y hy
      fin_cases i
      · exact hbox false y hy
      · exact hbox true y hy
      · exact ⟨neg_le_neg (hbox false y hy).2, neg_le_neg (hbox false y hy).1⟩
      · exact ⟨neg_le_neg (hbox true y hy).2, neg_le_neg (hbox true y hy).1⟩)
    have H₂ : l 2 x ≤ -w false x := (H 2 x hx).1
    have H₃ : l 3 x ≤ -w true x := (H 3 x hx).1
    exact ⟨⟨(H 0 x hx).1, by simpa only [neg_neg] using neg_le_neg H₂⟩,
      ⟨(H 1 x hx).1, by simpa only [neg_neg] using neg_le_neg H₃⟩⟩

/-- Lower slopes in the two own states and absolute Lipschitz bounds in the two
    crossed states, measured on the original (unsigned) Dirichlet box. -/
structure CoupledDiagonalBoundsOn (D : Domain1D) (α β : Bool → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ → ℝ → ℝ) (m₁ m₂ L₁₂ L₂₁ : ℝ) : Prop where
  diagonal1 : ∀ x ∈ D.interior, ∀ {u u' v}, u ∈ Icc (α false x) (β false x) →
    u' ∈ Icc (α false x) (β false x) → v ∈ Icc (α true x) (β true x) → u ≤ u' →
    m₁ * (u' - u) ≤ f₁ x u' v - f₁ x u v
  diagonal2 : ∀ x ∈ D.interior, ∀ {u v v'}, u ∈ Icc (α false x) (β false x) →
    v ∈ Icc (α true x) (β true x) → v' ∈ Icc (α true x) (β true x) → v ≤ v' →
    m₂ * (v' - v) ≤ f₂ x u v' - f₂ x u v
  cross1 : ∀ x ∈ D.interior, ∀ {u v v'}, u ∈ Icc (α false x) (β false x) →
    v ∈ Icc (α true x) (β true x) → v' ∈ Icc (α true x) (β true x) →
    |f₁ x u v' - f₁ x u v| ≤ L₁₂ * |v' - v|
  cross2 : ∀ x ∈ D.interior, ∀ {u u' v}, u ∈ Icc (α false x) (β false x) →
    u' ∈ Icc (α false x) (β false x) → v ∈ Icc (α true x) (β true x) →
    |f₂ x u' v - f₂ x u v| ≤ L₂₁ * |u' - u|

private theorem mixed_widths_close {D : Domain1D} {ν ga gb : Bool → ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} {α β : Bool → ℝ → ℝ} {m₁ m₂ L₁₂ L₂₁ : ℝ}
    {uLo vLo uHi vHi : ℝ → ℝ} (hν : ∀ i, 0 < ν i)
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hd : CoupledDiagonalBoundsOn D α β f₁ f₂ m₁ m₂ L₁₂ L₂₁)
    (hQ : IsNPEllipticQuasisolution D ν ga gb f₁ f₂ uLo vLo uHi vHi)
    (hb : ∀ x ∈ D.closed, (α false x ≤ uLo x ∧ uLo x ≤ uHi x ∧ uHi x ≤ β false x) ∧
      (α true x ≤ vLo x ∧ vLo x ≤ vHi x ∧ vHi x ≤ β true x)) :
    EqOn uLo uHi D.closed ∧ EqOn vLo vHi D.closed ∧
      IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) (components2 uLo vLo) := by
  obtain ⟨A, ha, hb', he₁⟩ := hQ 0
  obtain ⟨B, hc, hd', he₂⟩ := hQ 1
  obtain ⟨C, he, hf, he₃⟩ := hQ 2
  obtain ⟨E, hg, hh, he₄⟩ := hQ 3
  change uLo D.a = ga false at ha
  change uLo D.b = gb false at hb'
  change vLo D.a = ga true at hc
  change vLo D.b = gb true at hd'
  change -uHi D.a = -ga false at he
  change -uHi D.b = -gb false at hf
  change -vHi D.a = -ga true at hg
  change -vHi D.b = -gb true at hh
  let W₁ : SpaceJet2On D (fun x => - -uHi x - uLo x) := subSpaceJet (negCoupledJet C.toSpaceJet2On) A.toSpaceJet2On
  let W₂ : SpaceJet2On D (fun x => - -vHi x - vLo x) := subSpaceJet (negCoupledJet E.toSpaceJet2On) B.toSpaceJet2On
  have hw (x : ℝ) (hx : x ∈ D.closed) :
      (fun x => - -uHi x - uLo x) x = 0 ∧ (fun x => - -vHi x - vLo x) x = 0 := by
    apply elliptic_two_widths_eq_zero (b₁ := fun _ => 0) (b₂ := fun _ => 0) W₁ W₂
      (hν false) (hν true) hm₁ hL₁₂ hL₂₁ hdet
    · intro z hz
      exact ⟨by simpa only [neg_neg] using sub_nonneg.mpr (hb z hz).1.2.1,
        by simpa only [neg_neg] using sub_nonneg.mpr (hb z hz).2.2.1⟩
    · simp only [neg_neg]
      constructor <;> linarith
    · simp only [neg_neg]
      constructor <;> linarith
    · intro z hz
      have H := hb z (Ioo_subset_Icc_self hz)
      have lo : uLo z ∈ Icc (α false z) (β false z) := ⟨H.1.1, H.1.2.1.trans H.1.2.2⟩
      have hi : uHi z ∈ Icc (α false z) (β false z) := ⟨H.1.1.trans H.1.2.1, H.1.2.2⟩
      have lo' : vLo z ∈ Icc (α true z) (β true z) := ⟨H.2.1, H.2.2.1.trans H.2.2.2⟩
      have hi' : vHi z ∈ Icc (α true z) (β true z) := ⟨H.2.1.trans H.2.2.1, H.2.2.2⟩
      have hdiag := hd.diagonal1 z hz lo hi hi' H.1.2.1
      have hcross := neg_abs_le (f₁ z (uLo z) (vHi z) - f₁ z (uLo z) (vLo z))
      have hcross' := hd.cross1 z hz lo lo' hi'
      rw [abs_of_nonneg (sub_nonneg.mpr H.2.2.1)] at hcross'
      have e₁ := he₁ z hz
      have e₃ := he₃ z hz
      simp [duplicateNP, lowerNP, components2, reactionNP] at e₁ e₃
      simp [ellipticLinearResidual, W₁, subSpaceJet, negCoupledJet, StrongSpaceC2On.toSpaceJet2On]
      linarith
    · intro z hz
      have H := hb z (Ioo_subset_Icc_self hz)
      have lo : uLo z ∈ Icc (α false z) (β false z) := ⟨H.1.1, H.1.2.1.trans H.1.2.2⟩
      have hi : uHi z ∈ Icc (α false z) (β false z) := ⟨H.1.1.trans H.1.2.1, H.1.2.2⟩
      have lo' : vLo z ∈ Icc (α true z) (β true z) := ⟨H.2.1, H.2.2.1.trans H.2.2.2⟩
      have hi' : vHi z ∈ Icc (α true z) (β true z) := ⟨H.2.1.trans H.2.2.1, H.2.2.2⟩
      have hdiag := hd.diagonal2 z hz lo lo' hi' H.2.2.1
      have hcross := le_abs_self (f₂ z (uHi z) (vLo z) - f₂ z (uLo z) (vLo z))
      have hcross' := hd.cross2 z hz lo hi lo'
      rw [abs_of_nonneg (sub_nonneg.mpr H.1.2.1)] at hcross'
      have e₂ := he₂ z hz
      have e₄ := he₄ z hz
      simp [duplicateNP, lowerNP, components2, reactionNP] at e₂ e₄
      simp [ellipticLinearResidual, W₂, subSpaceJet, negCoupledJet, StrongSpaceC2On.toSpaceJet2On]
      linarith
    · exact hx
  have hU : EqOn uLo uHi D.closed := fun x hx => (sub_eq_zero.mp (by simpa only [neg_neg] using (hw x hx).1)).symm
  have hV : EqOn vLo vHi D.closed := fun x hx => (sub_eq_zero.mp (by simpa only [neg_neg] using (hw x hx).2)).symm
  refine ⟨hU, hV, ?_⟩
  intro i
  cases i
  · exact ⟨A, ha, hb', fun x hx => by simpa [duplicateNP, lowerNP, components2, reactionNP, reaction2] using he₁ x hx⟩
  · refine ⟨B, hc, hd', fun x hx => ?_⟩
    have heq : uLo x = uHi x := hU (Ioo_subset_Icc_self hx)
    change -ν true * B.fxx x + f₂ x (uLo x) (vLo x) = 0
    simpa [duplicateNP, lowerNP, components2, reactionNP, ← heq] using he₂ x hx

/-- Nonnegative widths between two ordered cooperative solutions vanish in a
    diagonally dominant box. -/
theorem nn_coop_diagonal_coincidence {D : Domain1D}
    {ν ga gb : Bool → ℝ} {α β l h : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {m₁ m₂ L₁₂ L₂₁ : ℝ} (hν : ∀ i, 0 < ν i)
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hd : CoupledDiagonalBoundsOn D α β f₁ f₂ m₁ m₂ L₁₂ L₂₁)
    (hlo : IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) l)
    (hhi : IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) h)
    (hb : ∀ i x, x ∈ D.closed → α i x ≤ l i x ∧ l i x ≤ h i x ∧ h i x ≤ β i x) :
    ∀ i, EqOn (l i) (h i) D.closed := by
  obtain ⟨A, ha, hb', e₁⟩ := hlo false
  obtain ⟨B, hc, hd', e₂⟩ := hlo true
  obtain ⟨C, he, hf, e₃⟩ := hhi false
  obtain ⟨E, hg, hh, e₄⟩ := hhi true
  let W₁ := subSpaceJet C.toSpaceJet2On A.toSpaceJet2On
  let W₂ := subSpaceJet E.toSpaceJet2On B.toSpaceJet2On
  have hw := elliptic_two_widths_eq_zero (b₁ := fun _ => 0) (b₂ := fun _ => 0) W₁ W₂
    (hν false) (hν true) hm₁ hL₁₂ hL₂₁ hdet
    (fun x hx => ⟨sub_nonneg.mpr (hb false x hx).2.1, sub_nonneg.mpr (hb true x hx).2.1⟩)
    (by simp [ha, hc, he, hg]) (by simp [hb', hd', hf, hh]) ?_ ?_
  · intro i x hx
    cases i
    · exact (sub_eq_zero.mp (hw x hx).1).symm
    · exact (sub_eq_zero.mp (hw x hx).2).symm
  · intro z hz
    have H₁ := hb false z (Ioo_subset_Icc_self hz)
    have H₂ := hb true z (Ioo_subset_Icc_self hz)
    have lo : l false z ∈ Icc (α false z) (β false z) := ⟨H₁.1, H₁.2.1.trans H₁.2.2⟩
    have hi : h false z ∈ Icc (α false z) (β false z) := ⟨H₁.1.trans H₁.2.1, H₁.2.2⟩
    have lo' : l true z ∈ Icc (α true z) (β true z) := ⟨H₂.1, H₂.2.1.trans H₂.2.2⟩
    have hi' : h true z ∈ Icc (α true z) (β true z) := ⟨H₂.1.trans H₂.2.1, H₂.2.2⟩
    have hdiag := hd.diagonal1 z hz lo hi hi' H₁.2.1
    have hcross := neg_abs_le (f₁ z (l false z) (h true z) - f₁ z (l false z) (l true z))
    have hcross' := hd.cross1 z hz lo lo' hi'
    rw [abs_of_nonneg (sub_nonneg.mpr H₂.2.1)] at hcross'
    have H := e₁ z hz
    have H' := e₃ z hz
    simp [reaction2, components2] at H H'
    simp [ellipticLinearResidual, W₁, subSpaceJet, StrongSpaceC2On.toSpaceJet2On]
    linarith
  · intro z hz
    have H₁ := hb false z (Ioo_subset_Icc_self hz)
    have H₂ := hb true z (Ioo_subset_Icc_self hz)
    have lo : l false z ∈ Icc (α false z) (β false z) := ⟨H₁.1, H₁.2.1.trans H₁.2.2⟩
    have hi : h false z ∈ Icc (α false z) (β false z) := ⟨H₁.1.trans H₁.2.1, H₁.2.2⟩
    have lo' : l true z ∈ Icc (α true z) (β true z) := ⟨H₂.1, H₂.2.1.trans H₂.2.2⟩
    have hi' : h true z ∈ Icc (α true z) (β true z) := ⟨H₂.1.trans H₂.2.1, H₂.2.2⟩
    have hdiag := hd.diagonal2 z hz hi lo' hi' H₂.2.1
    have hcross := neg_abs_le (f₂ z (h false z) (l true z) - f₂ z (l false z) (l true z))
    have hcross' := hd.cross2 z hz lo hi lo'
    rw [abs_of_nonneg (sub_nonneg.mpr H₁.2.1)] at hcross'
    have H := e₂ z hz
    have H' := e₄ z hz
    simp [reaction2, components2] at H H'
    simp [ellipticLinearResidual, W₂, subSpaceJet, StrongSpaceC2On.toSpaceJet2On]
    linarith

/-- Diagonal dominance upgrades the cooperative extremal theorem to unique
    classical solvability in the box (equality on the closed interval). -/
theorem nn_coop_diagonal_coincidence_unique {D : Domain1D}
    {ν c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {m₁ m₂ L₁₂ L₂₁ : ℝ} (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (α i)) (B : ∀ i, SpaceJet2On D (β i))
    (hab : ∀ x ∈ D.closed, ∀ i, α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ ga i ∧ ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ gb i ∧ gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -ν i * (A i).fxx x + reaction2 f₁ f₂ i (x, fun j => α j x) ≤ 0)
    (hB : ∀ i x, x ∈ D.interior → 0 ≤ -ν i * (B i).fxx x + reaction2 f₁ f₂ i (x, fun j => β j x))
    (hcont : ∀ i, ContinuousOn (reaction2 f₁ f₂ i) (coupledGreenBox D α β))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => c i * s i - reaction2 f₁ f₂ i (x, s))
      (Icc (fun j => α j x) (fun j => β j x)))
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hd : CoupledDiagonalBoundsOn D α β f₁ f₂ m₁ m₂ L₁₂ L₂₁) :
    ∃ z, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) z ∧
      (∀ i x, x ∈ D.closed → α i x ≤ z i x ∧ z i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i, EqOn (w i) (z i) D.closed := by
  obtain ⟨lo, hi, hls, hhs, hbox, htrap⟩ := nn_coop_elliptic_existence_extremal hν hc A B hab hla hlb hA hB hcont hmono
  have he := nn_coop_diagonal_coincidence hν hm₁ hL₁₂ hL₂₁ hdet hd hls hhs hbox
  refine ⟨lo, hls, fun i x hx => ⟨(hbox i x hx).1, (hbox i x hx).2.1.trans (hbox i x hx).2.2⟩, ?_⟩
  intro w hw hbox' i x hx
  obtain ⟨hl, hh⟩ := htrap w hw hbox' i x hx
  exact le_antisymm (hh.trans_eq (he i hx).symm) hl

/-- The four alternating solutions collapse to a true solution, unique in the box. -/
theorem np_mixed_diagonal_coincidence_true_solution {D : Domain1D}
    {ν c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {m₁ m₂ L₁₂ L₂₁ : ℝ} (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (lowerNP α β i))
    (hab : ∀ i x, x ∈ D.closed → α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ ga i ∧ ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ gb i ∧ gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -(duplicateNP ν) i * (A i).fxx x +
      reactionNP f₁ f₂ i (x, fun j => lowerNP α β j x) ≤ 0)
    (hcont : ∀ i, ContinuousOn (reactionNP f₁ f₂ i) (coupledGreenBox D (lowerNP α β) (upperNP α β)))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => duplicateNP c i * s i - reactionNP f₁ f₂ i (x, s))
      (Icc (fun j => lowerNP α β j x) (fun j => upperNP α β j x)))
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hd : CoupledDiagonalBoundsOn D α β f₁ f₂ m₁ m₂ L₁₂ L₂₁) :
    ∃ u v uHi vHi : ℝ → ℝ, IsNPEllipticQuasisolution D ν ga gb f₁ f₂ u v uHi vHi ∧
      EqOn u uHi D.closed ∧ EqOn v vHi D.closed ∧
      IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) (components2 u v) ∧
      (∀ i x, x ∈ D.closed → α i x ≤ components2 u v i x ∧ components2 u v i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i, EqOn (w i) (components2 u v i) D.closed := by
  obtain ⟨u, v, uHi, vHi, hq, hb, htrap⟩ := np_mixed_coupled_quasisolution_existence hν hc A hab hla hlb hA hcont hmono
  obtain ⟨hu, hv, hs⟩ := mixed_widths_close hν hm₁ hL₁₂ hL₂₁ hdet hd hq hb
  refine ⟨u, v, uHi, vHi, hq, hu, hv, hs, ?_, ?_⟩
  · intro i x hx
    obtain ⟨hU, hV⟩ := hb x hx
    cases i
    · exact ⟨hU.1, hU.2.1.trans hU.2.2⟩
    · exact ⟨hV.1, hV.2.1.trans hV.2.2⟩
  · intro w hw hbw i x hx
    obtain ⟨hU, hV⟩ := htrap w hw hbw x hx
    cases i
    · exact le_antisymm (hU.2.trans_eq (hu hx).symm) hU.1
    · exact le_antisymm (hV.2.trans_eq (hv hx).symm) hV.1

/-- Reverse the second state coordinate of the product Dirichlet equations. -/
def flipDirichletSecond (w : Bool → ℝ → ℝ) : Bool → ℝ → ℝ :=
  components2 (w false) (fun x => -w true x)

/-- Reverse the second wall value. -/
def flipDirichletTrace (a : Bool → ℝ) : Bool → ℝ := components2 (a false) (-a true)

theorem product_dirichlet_flip_iff {D : Domain1D} {ν ga gb : Bool → ℝ} {w : Bool → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} : IsProductDirichletSolution D ν (flipDirichletTrace ga)
      (flipDirichletTrace gb) (reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v)))
      (flipDirichletSecond w) ↔ IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w := by
  constructor
  · intro h i
    cases i
    · obtain ⟨J, ha, hb, hj⟩ := h false
      exact ⟨J, ha, hb, fun x hx => by
        simpa [reaction2, components2, flipDirichletSecond] using hj x hx⟩
    · obtain ⟨J, ha, hb, hj⟩ := h true
      let K : StrongSpaceC2On D (w true) := {
        fx x := -J.fx x
        fxx x := -J.fxx x
        deriv x hx := by
          have H : HasDerivWithinAt (fun y => - -w true y) (-J.fx x) D.closed x := (J.deriv x hx).neg
          simpa only [neg_neg] using H
        deriv2 x hx := (J.deriv2 x hx).neg
        continuous_fxx := J.continuous_fxx.neg }
      have ha' : -w true D.a = -ga true := ha
      have hb' : -w true D.b = -gb true := hb
      refine ⟨K, neg_injective ha', neg_injective hb', fun x hx => ?_⟩
      have H := hj x hx
      simp [reaction2, components2, flipDirichletSecond] at H
      simp [reaction2, components2, K]
      linarith
  · intro h i
    cases i
    · obtain ⟨J, ha, hb, hj⟩ := h false
      exact ⟨J, ha, hb, fun x hx => by
        simpa [reaction2, components2, flipDirichletSecond] using hj x hx⟩
    · obtain ⟨J, ha, hb, hj⟩ := h true
      refine ⟨negStrongJet J, congrArg Neg.neg ha, congrArg Neg.neg hb, fun x hx => ?_⟩
      have H := hj x hx
      simp [reaction2, components2] at H
      simp [reaction2, components2, flipDirichletSecond, negStrongJet]
      linarith

/-- Exchange the two components, including all diffusion and Dirichlet data. This
    interchanges the `NP` and `PN` crossed argument patterns. -/
theorem product_dirichlet_swap_iff {D : Domain1D} {ν ga gb : Bool → ℝ} {w : Bool → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} :
    IsProductDirichletSolution D (ν ∘ Bool.not) (ga ∘ Bool.not) (gb ∘ Bool.not)
      (reaction2 (fun x u v => f₂ x v u) (fun x u v => f₁ x v u)) (w ∘ Bool.not) ↔
    IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w := by
  constructor
  · intro h i
    cases i
    · exact h true
    · exact h false
  · intro h i
    cases i
    · exact h true
    · exact h false

private theorem flipDirichletSecond_involutive (w : Bool → ℝ → ℝ) :
    flipDirichletSecond (flipDirichletSecond w) = w := by
  funext i x
  cases i <;> simp [flipDirichletSecond, components2]

/-- `PP` Dirichlet solvability by reflecting the second component. The given
    `α, β` are the reflected box endpoints: these correspond to the ordinary endpoints
    `(α false, -β true)` and `(β false, -α true)`. The ordinary second order is reversed. -/
theorem pp_coop_elliptic_existence_extremal {D : Domain1D}
    {ν c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (α i)) (B : ∀ i, SpaceJet2On D (β i))
    (hab : ∀ x ∈ D.closed, ∀ i, α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ flipDirichletTrace ga i ∧ flipDirichletTrace ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ flipDirichletTrace gb i ∧ flipDirichletTrace gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -ν i * (A i).fxx x + (reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i (x, fun j => α j x) ≤ 0)
    (hB : ∀ i x, x ∈ D.interior → 0 ≤ -ν i * (B i).fxx x + (reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i (x, fun j => β j x))
    (hcont : ∀ i, ContinuousOn ((reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i) (coupledGreenBox D α β))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => c i * s i - (reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i (x, s))
      (Icc (fun j => α j x) (fun j => β j x))) :
    ∃ lo hi : Bool → ℝ → ℝ, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) lo ∧
      IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) hi ∧
      (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond lo i x ∧ flipDirichletSecond lo i x ≤ flipDirichletSecond hi i x ∧ flipDirichletSecond hi i x ≤ β i x) ∧
      (∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond w i x ∧ flipDirichletSecond w i x ≤ β i x) →
        ∀ i x, x ∈ D.closed → flipDirichletSecond lo i x ≤ flipDirichletSecond w i x ∧ flipDirichletSecond w i x ≤ flipDirichletSecond hi i x) := by
  obtain ⟨lo, hi, hls, hhs, hbox, htrap⟩ := nn_coop_elliptic_existence_extremal (ga := flipDirichletTrace ga) (gb := flipDirichletTrace gb) hν hc A B hab hla hlb hA hB hcont hmono
  refine ⟨flipDirichletSecond lo, flipDirichletSecond hi,
    product_dirichlet_flip_iff.mp (by simpa only [flipDirichletSecond_involutive] using hls),
    product_dirichlet_flip_iff.mp (by simpa only [flipDirichletSecond_involutive] using hhs), ?_, ?_⟩
  · simpa only [flipDirichletSecond_involutive] using hbox
  · intro w hw hbox'
    simpa only [flipDirichletSecond_involutive] using
      htrap (flipDirichletSecond w) (product_dirichlet_flip_iff.mpr hw) hbox'
/-- `PP` Dirichlet solvability by reflecting the second component. The given
    `α, β` are the reflected box endpoints: these correspond to the ordinary endpoints
    `(α false, -β true)` and `(β false, -α true)`. The ordinary second order is reversed. -/
theorem pp_coop_diagonal_coincidence_unique {D : Domain1D}
    {ν c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {m₁ m₂ L₁₂ L₂₁ : ℝ} (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (α i)) (B : ∀ i, SpaceJet2On D (β i))
    (hab : ∀ x ∈ D.closed, ∀ i, α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ flipDirichletTrace ga i ∧ flipDirichletTrace ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ flipDirichletTrace gb i ∧ flipDirichletTrace gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -ν i * (A i).fxx x + (reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i (x, fun j => α j x) ≤ 0)
    (hB : ∀ i x, x ∈ D.interior → 0 ≤ -ν i * (B i).fxx x + (reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i (x, fun j => β j x))
    (hcont : ∀ i, ContinuousOn ((reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i) (coupledGreenBox D α β))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => c i * s i - (reaction2 (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v))) i (x, s))
      (Icc (fun j => α j x) (fun j => β j x)))
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hd : CoupledDiagonalBoundsOn D α β (fun x u v => f₁ x u (-v)) (fun x u v => -f₂ x u (-v)) m₁ m₂ L₁₂ L₂₁) :
    ∃ z, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) z ∧
      (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond z i x ∧ flipDirichletSecond z i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond w i x ∧ flipDirichletSecond w i x ≤ β i x) →
        ∀ i, EqOn (w i) (z i) D.closed := by
  obtain ⟨z, hz, hbox, htrap⟩ := nn_coop_diagonal_coincidence_unique (ga := flipDirichletTrace ga) (gb := flipDirichletTrace gb) hν hc A B hab hla hlb hA hB hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd
  have hz' : IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) (flipDirichletSecond z) :=
    product_dirichlet_flip_iff.mp (by simpa only [flipDirichletSecond_involutive] using hz)
  refine ⟨flipDirichletSecond z, hz', ?_, ?_⟩
  · simpa only [flipDirichletSecond_involutive] using hbox
  · intro w hw hbox' i x hx
    have H := htrap (flipDirichletSecond w) (product_dirichlet_flip_iff.mpr hw) hbox' i hx
    cases i
    · exact H
    · have hEq : -w true x = z true x := H
      change w true x = -z true x
      simpa only [neg_neg] using congrArg (fun a : ℝ => -a) hEq

/-- `PN` solves the original Dirichlet equations by exchanging the two components before
    the `NP` iteration and exchanging the output back. The slopes and cross bounds here
    are in the exchanged coordinates. -/
theorem pn_mixed_swap_equivalence_and_true_solution {D : Domain1D}
    {ν c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {m₁ m₂ L₁₂ L₂₁ : ℝ} (hν : ∀ i, 0 < ν i) (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On D (lowerNP (α ∘ Bool.not) (β ∘ Bool.not) i))
    (hab : ∀ i x, x ∈ D.closed → α i x ≤ β i x)
    (hla : ∀ i, α i D.a ≤ ga i ∧ ga i ≤ β i D.a)
    (hlb : ∀ i, α i D.b ≤ gb i ∧ gb i ≤ β i D.b)
    (hA : ∀ i x, x ∈ D.interior → -(duplicateNP (ν ∘ Bool.not)) i * (A i).fxx x +
      reactionNP (fun x u v => f₂ x v u) (fun x u v => f₁ x v u) i (x, fun j => lowerNP (α ∘ Bool.not) (β ∘ Bool.not) j x) ≤ 0)
    (hcont : ∀ i, ContinuousOn (reactionNP (fun x u v => f₂ x v u) (fun x u v => f₁ x v u) i) (coupledGreenBox D (lowerNP (α ∘ Bool.not) (β ∘ Bool.not)) (upperNP (α ∘ Bool.not) (β ∘ Bool.not))))
    (hmono : ∀ i x, x ∈ D.closed → MonotoneOn (fun s => duplicateNP (c ∘ Bool.not) i * s i - reactionNP (fun x u v => f₂ x v u) (fun x u v => f₁ x v u) i (x, s))
      (Icc (fun j => lowerNP (α ∘ Bool.not) (β ∘ Bool.not) j x) (fun j => upperNP (α ∘ Bool.not) (β ∘ Bool.not) j x)))
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hd : CoupledDiagonalBoundsOn D (α ∘ Bool.not) (β ∘ Bool.not) (fun x u v => f₂ x v u) (fun x u v => f₁ x v u) m₁ m₂ L₁₂ L₂₁) :
    ∃ z, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) z ∧
      (∀ i x, x ∈ D.closed → α i x ≤ z i x ∧ z i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i, EqOn (w i) (z i) D.closed := by
  obtain ⟨u, v, _, _, _, _, _, hs, hb, hunique⟩ :=
    np_mixed_diagonal_coincidence_true_solution (ga := ga ∘ Bool.not) (gb := gb ∘ Bool.not)
      (fun i => hν (!i)) (fun i => hc (!i)) A (fun i x hx => hab (!i) x hx)
      (fun i => hla (!i)) (fun i => hlb (!i)) hA hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd
  let z := components2 v u
  have he : z ∘ Bool.not = components2 u v := by funext i; cases i <;> rfl
  have hsol : IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) z :=
    product_dirichlet_swap_iff.mp (by rwa [he])
  refine ⟨z, hsol, ?_, ?_⟩
  · intro i x hx
    cases i
    · exact hb true x hx
    · exact hb false x hx
  · intro w hw hbox i x hx
    have H := hunique (w ∘ Bool.not) (product_dirichlet_swap_iff.mpr hw)
      (fun j y hy => hbox (!j) y hy) (!i) hx
    cases i <;> exact H

/-! ## Weighted parabolic comparison on a closed window -/

set_option maxHeartbeats 1500000 in
/-- A common exponential maximum estimate for a finite collection of parabolic rows.
    The reaction inequality is tested only at a positive weighted maximum of the
    component values. Strict walls mean Dirichlet or Robin with a positive value
    coefficient; Neumann walls are not included in this estimate. -/
theorem parabolic_weighted_window_bound {ι : Type*} [Fintype ι]
    {D : Domain1D} {t₀ t₁ k M : ℝ} {μ ν r : ι → ℝ} {b : ι → ℝ → ℝ → ℝ}
    {Bl Br : ι → BoundaryOp1D} {w : ι → ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hr : ∀ i, 0 < r i) (W : ∀ i, WeakParabolicWindowOn D t₀ t₁ (w i))
    (hl : ∀ i, (Bl i).IsStrictRobinOrDirichlet) (hb : ∀ i, (Br i).IsStrictRobinOrDirichlet)
    (ha : ∀ i t (hs : t ∈ Ioc t₀ t₁),
      (Bl i).alpha * w i D.a t - (Bl i).beta * ((W i).space t hs).fx D.a ≤ 0)
    (hc : ∀ i t (hs : t ∈ Ioc t₀ t₁),
      (Br i).alpha * w i D.b t + (Br i).beta * ((W i).space t hs).fx D.b ≤ 0)
    (hi : ∀ i x, x ∈ D.closed → w i x t₀ ≤ r i * M)
    (hrow : ∀ i x, x ∈ D.interior → ∀ t (hs : t ∈ Ioc t₀ t₁),
      0 < w i x t → (∀ j, w j x t / r j ≤ w i x t / r i) →
      μ i * (W i).ut x t - ν i * ((W i).space t hs).fxx x + b i x t * ((W i).space t hs).fx x <
        μ i * k * w i x t) :
    ∀ i x, x ∈ D.closed → ∀ t ∈ Icc t₀ t₁, w i x t ≤ r i * (M * Real.exp (k * (t - t₀))) := by
  classical
  intro j₀ y hy s₀ hs₀
  have ht := hs₀.1.trans hs₀.2
  let E (t : ℝ) := Real.exp (-k * (t - t₀))
  let Z (i : ι) (p : ℝ × ℝ) := E p.2 * (w i p.1 p.2 / r i)
  let S := D.closed ×ˢ Icc t₀ t₁
  have hC (i : ι) : ContinuousOn (Z i) S := by
    have H : Continuous fun p : ℝ × ℝ => E p.2 := by dsimp [E]; fun_prop
    exact H.continuousOn.mul ((W i).continuous.div_const (r i))
  have hpick (i : ι) : ∃ p ∈ S, IsMaxOn (Z i) S p :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(D.a, t₀), ⟨⟨le_rfl, D.hab.le⟩, le_rfl, ht⟩⟩ (hC i)
  choose p hp hmax using hpick
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (fun j => Z j (p j))
    ⟨j₀, Finset.mem_univ _⟩
  let x := (p i).1
  let t := (p i).2
  have hxt : p i = (x, t) := rfl
  have hP : (x, t) ∈ S := hxt ▸ hp i
  have hX : x ∈ D.closed := hP.1
  have hT : t ∈ Icc t₀ t₁ := hP.2
  have hZ (j : ι) (q : ℝ × ℝ) (hq : q ∈ S) : Z j q ≤ Z i (x,t) :=
    (hmax j hq).trans (hxt ▸ himax j (Finset.mem_univ j))
  have hEm (s : ℝ) : 0 < E s := Real.exp_pos _
  have hB : Z i (x,t) ≤ M := by
    by_contra! hpos
    have hpos' : 0 < w i x t := by
      apply (div_pos_iff_of_pos_right (hr i)).1
      exact pos_of_mul_pos_right (hM.trans_lt hpos) (hEm t).le
    have hTi : t ∈ Ioc t₀ t₁ := ⟨lt_of_le_of_ne hT.1 (fun h => by
      rw [← h] at hpos
      have H : w i x t₀ / r i ≤ M := (div_le_iff₀ (hr i)).2 (by simpa only [mul_comm] using hi i x hX)
      exact (not_lt_of_ge (by simpa [Z, E] using H)) hpos), hT.2⟩
    have hsp : IsMaxOn (fun y => w i y t) D.closed x := by
      intro y hy
      exact (div_le_div_iff_of_pos_right (hr i)).1
        ((mul_le_mul_iff_right₀ (hEm t)).1 (hZ i (y,t) ⟨hy,hT⟩))
    have hXi := stationary_peak_interior ((W i).space t hTi) (hl i) (hb i)
      (ha i t hTi) (hc i t hTi) hX hsp hpos'
    obtain ⟨hf, hs⟩ := spaceJet2On_at_interior_max ((W i).space t hTi) hXi hsp
    have hj (j : ι) : w j x t / r j ≤ w i x t / r i :=
      (mul_le_mul_iff_right₀ (hEm t)).1 (hZ j (x,t) hP)
    have hEt : HasDerivAt E (E t * (-k)) t := (((hasDerivAt_id t).sub_const t₀).const_mul (-k)).exp.congr_deriv
      (by rw [mul_one]; rfl)
    have hD := (hEt.hasDerivWithinAt.mul (((W i).time x hXi t hTi).div_const (r i)))
    have hdt := time_max_deriv hTi (f := fun s => Z i (x,s))
      (fun s hs' => hZ i (x,s) ⟨hX,hs'⟩) hD
    have hdt' : 0 ≤ (W i).ut x t - k * w i x t := by
      have eq : E t * (-k) * (w i x t / r i) + E t * ((W i).ut x t / r i) =
          E t / r i * ((W i).ut x t - k * w i x t) := by ring
      change 0 ≤ E t * (-k) * (w i x t / r i) + E t * ((W i).ut x t / r i) at hdt
      rw [eq] at hdt
      exact nonneg_of_mul_nonneg_right hdt (div_pos (hEm t) (hr i))
    have hR := hrow i x hXi t hTi hpos' hj
    rw [hf, mul_zero, add_zero] at hR
    linarith only [hR, mul_nonneg (hμ i).le hdt', mul_nonpos_of_nonneg_of_nonpos (hν i).le hs]
  have H := (hZ j₀ (y,s₀) ⟨hy,hs₀⟩).trans hB
  change E s₀ * (w j₀ y s₀ / r j₀) ≤ M at H
  have HE : E s₀ * Real.exp (k * (s₀ - t₀)) = 1 := by
    dsimp only [E]
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hQ : w j₀ y s₀ / r j₀ ≤ M * Real.exp (k * (s₀ - t₀)) := by
    apply (mul_le_mul_iff_right₀ (hEm s₀)).1
    rwa [mul_left_comm, HE, mul_one]
  have hF := (div_le_iff₀ (hr j₀)).1 hQ
  rwa [mul_comm] at hF

/-- Time-periodic estimate obtained by applying the window estimate across one full period,
    starting at the time where the comparison is sought. -/
theorem parabolic_weighted_periodic_bound {ι : Type*} [Fintype ι]
    {D : Domain1D} {T k : ℝ} {μ ν r : ι → ℝ} {b : ι → ℝ → ℝ → ℝ}
    {Bl Br : ι → BoundaryOp1D} {w : ι → ℝ → ℝ → ℝ}
    (hT : 0 < T) (hk : k < 0) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hr : ∀ i, 0 < r i) (W : ∀ i, WeakParabolicPeriodicOn D T (w i))
    (hl : ∀ i, (Bl i).IsStrictRobinOrDirichlet) (hb : ∀ i, (Br i).IsStrictRobinOrDirichlet)
    (ha : ∀ i t, (Bl i).alpha * w i D.a t - (Bl i).beta * ((W i).space t).fx D.a ≤ 0)
    (hc : ∀ i t, (Br i).alpha * w i D.b t + (Br i).beta * ((W i).space t).fx D.b ≤ 0)
    (hrow : ∀ i x, x ∈ D.interior → ∀ t,
      0 < w i x t → (∀ j, w j x t / r j ≤ w i x t / r i) →
      μ i * (W i).ut x t - ν i * ((W i).space t).fxx x + b i x t * ((W i).space t).fx x <
        μ i * k * w i x t) :
    ∀ i x, x ∈ D.closed → ∀ t, w i x t ≤ 0 := by
  classical
  intro j y hy s
  have hpick (i : ι) : ∃ x ∈ D.closed, IsMaxOn (fun x => w i x s) D.closed x :=
    isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ ((W i).space s).continuousOn
  choose z hz hm using hpick
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι) (fun u => w u (z u) s / r u)
    ⟨j, Finset.mem_univ _⟩
  let M := max 0 (w i (z i) s / r i)
  have hM : 0 ≤ M := le_max_left _ _
  have hstart (v : ι) (x : ℝ) (hx : x ∈ D.closed) : w v x s ≤ r v * M := by
    rw [mul_comm, ← div_le_iff₀ (hr v)]
    exact ((div_le_div_iff_of_pos_right (hr v)).2 (hm v hx)).trans
      ((hi v (Finset.mem_univ v)).trans (le_max_right _ _))
  have hstep := parabolic_weighted_window_bound (k := k) hM hμ hν hr
    (fun u => (W u).restrictWindow s (s + T)) hl hb (fun u t _ => ha u t) (fun u t _ => hc u t) hstart
    (fun u x hx t _ hp hmax => hrow u x hx t hp hmax)
  have hzero : M = 0 := by
    by_contra hn
    have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hn)
    have he : M = w i (z i) s / r i := max_eq_right (by
      by_contra! h
      exact hn (max_eq_left h.le))
    have H := hstep i (z i) (hz i) (s+T) ⟨le_add_of_nonneg_right hT.le, le_rfl⟩
    rw [(W i).periodic (z i) (hz i) s, add_sub_cancel_left, mul_comm] at H
    have hle : M ≤ M * Real.exp (k*T) := he.trans_le ((div_le_iff₀ (hr i)).2 H)
    have hlt : M * Real.exp (k*T) < M := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hk hT)) hp
    exact (not_lt_of_ge hle) hlt
  simpa only [hzero, mul_zero] using hstart j y hy

private def subCoupledWindow {D t₀ t₁} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicWindowOn D t₀ t₁ u) (V : WeakParabolicWindowOn D t₀ t₁ v) :
    WeakParabolicWindowOn D t₀ t₁ (fun x t => u x t - v x t) where
  continuous := U.continuous.sub V.continuous
  space t ht := subSpaceJet (U.space t ht) (V.space t ht)
  ut x t := U.ut x t - V.ut x t
  time x hx t ht := (U.time x hx t ht).sub (V.time x hx t ht)

/-- Ordered residuals and traces give weighted comparison for a family of semilinear
    equations, provided the row differences have the indicated lower bound at a
    positive maximum. This form applies to two ordinary rows or four signed rows. -/
theorem parabolic_product_window_comparison {ι : Type*} [Fintype ι]
    {D : Domain1D} {t₀ t₁ k M : ℝ} {μ ν r : ι → ℝ} {b : ι → ℝ → ℝ → ℝ}
    {Bl Br : ι → BoundaryOp1D} {u v : ι → ℝ → ℝ → ℝ}
    {F : ι → ℝ → ℝ → (ι → ℝ) → ℝ}
    (hM : 0 ≤ M) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (hr : ∀ i, 0 < r i)
    (U : ∀ i, WeakParabolicWindowOn D t₀ t₁ (u i)) (V : ∀ i, WeakParabolicWindowOn D t₀ t₁ (v i))
    (hl : ∀ i, (Bl i).IsStrictRobinOrDirichlet) (hb : ∀ i, (Br i).IsStrictRobinOrDirichlet)
    (ha : ∀ i t (hs : t ∈ Ioc t₀ t₁),
      (Bl i).evalLeft (u i D.a t) (((U i).space t hs).fx D.a) t ≤
        (Bl i).evalLeft (v i D.a t) (((V i).space t hs).fx D.a) t)
    (hc : ∀ i t (hs : t ∈ Ioc t₀ t₁),
      (Br i).evalRight (u i D.b t) (((U i).space t hs).fx D.b) t ≤
        (Br i).evalRight (v i D.b t) (((V i).space t hs).fx D.b) t)
    (hi : ∀ i x, x ∈ D.closed → u i x t₀ - v i x t₀ ≤ r i * M)
    (he : ∀ i x, x ∈ D.interior → ∀ t (hs : t ∈ Ioc t₀ t₁),
      μ i * (U i).ut x t - ν i * ((U i).space t hs).fxx x + b i x t * ((U i).space t hs).fx x +
          F i x t (fun j => u j x t) ≤
        μ i * (V i).ut x t - ν i * ((V i).space t hs).fxx x + b i x t * ((V i).space t hs).fx x +
          F i x t (fun j => v j x t))
    (hrow : ∀ i x, x ∈ D.interior → ∀ t ∈ Ioc t₀ t₁,
      v i x t < u i x t → (∀ j, (u j x t - v j x t) / r j ≤ (u i x t - v i x t) / r i) →
      μ i * (-k) * (u i x t - v i x t) < F i x t (fun j => u j x t) - F i x t (fun j => v j x t)) :
    ∀ i x, x ∈ D.closed → ∀ t ∈ Icc t₀ t₁,
      u i x t - v i x t ≤ r i * (M * Real.exp (k * (t - t₀))) := by
  refine parabolic_weighted_window_bound (b := b) hM hμ hν hr
    (fun i => subCoupledWindow (U i) (V i)) hl hb ?_ ?_ hi ?_
  · intro i t hs
    have H := ha i t hs
    simp only [BoundaryOp1D.evalLeft] at H
    simp only [subCoupledWindow, subSpaceJet]
    linarith
  · intro i t hs
    have H := hc i t hs
    simp only [BoundaryOp1D.evalRight] at H
    simp only [subCoupledWindow, subSpaceJet]
    linarith
  · intro i x hx t hs hp hm
    have H := he i x hx t hs
    have G := hrow i x hx t hs (sub_pos.mp hp) hm
    simp only [subCoupledWindow, subSpaceJet]
    linarith

/-- Lower row slope and a one-sided crossed-state estimate imply the strict
    weighted row condition at a positive weighted maximum. -/
theorem parabolic_row_gap_of_dominance {ι : Type*} {r : ι → ℝ} {d : ι → ℝ}
    {i j : ι} {m L μ k Δ : ℝ} (hr : ∀ l, 0 < r l)
    (hL : 0 ≤ L) (hp : 0 < d i) (hmax : d j / r j ≤ d i / r i)
    (hgap : L * r j < (m + μ * k) * r i)
    (hΔ : m * d i - L * max 0 (d j) ≤ Δ) : μ * (-k) * d i < Δ := by
  have hi : 0 < d i / r i := div_pos hp (hr i)
  have he : d j ≤ r j * (d i / r i) := by
    simpa only [mul_comm] using (div_le_iff₀ (hr j)).1 hmax
  have hmax' : max 0 (d j) ≤ r j * (d i / r i) := max_le (mul_nonneg (hr j).le hi.le) he
  have H := mul_le_mul_of_nonneg_left hmax' hL
  have H' := mul_lt_mul_of_pos_right hgap hi
  have H'' : r i * (d i / r i) = d i := mul_div_cancel₀ _ (hr i).ne'
  calc
    μ * (-k) * d i < m * d i - L * max 0 (d j) := by
      have H₀ : L * (r j * (d i / r i)) < (m + μ * k) * d i := by
        simpa only [mul_assoc, H''] using H'
      linarith
    _ ≤ Δ := hΔ

/-- The diagonal determinant gives strictly positive weights and a strictly
    negative admissible exponential rate in both rows. -/
theorem two_component_exponential_rate {m₁ m₂ L₁₂ L₂₁ μ₁ μ₂ : ℝ}
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∃ k < 0, L₁₂ * (m₁ + L₂₁) < (m₁ + μ₁ * k) * (m₂ + L₁₂) ∧
      L₂₁ * (m₂ + L₁₂) < (m₂ + μ₂ * k) * (m₁ + L₂₁) := by
  have hm₂ := second_diagonal_pos hm₁ hL₁₂ hL₂₁ hdet
  let r₁ := m₂ + L₁₂
  let r₂ := m₁ + L₂₁
  let δ := m₁ * m₂ - L₁₂ * L₂₁
  have hδ : 0 < δ := sub_pos.mpr hdet
  have h₁ : 0 < μ₁ * r₁ := mul_pos hμ₁ (add_pos_of_pos_of_nonneg hm₂ hL₁₂)
  have h₂ : 0 < μ₂ * r₂ := mul_pos hμ₂ (add_pos_of_pos_of_nonneg hm₁ hL₂₁)
  let q := min (δ / (2 * (μ₁ * r₁))) (δ / (2 * (μ₂ * r₂)))
  have hq : 0 < q := lt_min (div_pos hδ (mul_pos (by norm_num) h₁)) (div_pos hδ (mul_pos (by norm_num) h₂))
  have hq₁ : q * (2 * (μ₁ * r₁)) ≤ δ := (le_div_iff₀ (mul_pos (by norm_num) h₁)).1 (min_le_left _ _)
  have hq₂ : q * (2 * (μ₂ * r₂)) ≤ δ := (le_div_iff₀ (mul_pos (by norm_num) h₂)).1 (min_le_right _ _)
  refine ⟨-q, neg_lt_zero.mpr hq, ?_, ?_⟩
  · dsimp only [r₁, r₂, δ] at hq₁ hδ ⊢
    linarith
  · dsimp only [r₁, r₂, δ] at hq₂ hδ ⊢
    linarith

/-- Coefficients and reactions for semilinear parabolic rows. The wall operators
    in this interface have strictly positive value coefficients. -/
structure ParabolicProductRows (ι : Type*) where
  dom : Domain1D
  mass : ι → ℝ
  diffusion : ι → ℝ
  positive_mass : ∀ i, 0 < mass i
  positive_diffusion : ∀ i, 0 < diffusion i
  drift : ι → ℝ → ℝ → ℝ
  reaction : ι → ℝ → ℝ → (ι → ℝ) → ℝ
  leftWall : ι → BoundaryOp1D
  rightWall : ι → BoundaryOp1D
  left_strict : ∀ i, (leftWall i).IsStrictRobinOrDirichlet
  right_strict : ∀ i, (rightWall i).IsStrictRobinOrDirichlet

def ParabolicProductRows.residual {ι : Type*} (P : ParabolicProductRows ι)
    (i : ι) (x t : ℝ) (s : ι → ℝ) (ut ux uxx : ℝ) : ℝ :=
  P.mass i * ut - P.diffusion i * uxx + P.drift i x t * ux + P.reaction i x t s

structure ProductWindowResidualLE {ι : Type*} (P : ParabolicProductRows ι) {t₀ t₁} {u v : ι → ℝ → ℝ → ℝ}
    (U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i))
    (V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)) : Prop where
  left : ∀ i t (hs : t ∈ Ioc t₀ t₁),
    (P.leftWall i).evalLeft (u i P.dom.a t) (((U i).space t hs).fx P.dom.a) t ≤
      (P.leftWall i).evalLeft (v i P.dom.a t) (((V i).space t hs).fx P.dom.a) t
  right : ∀ i t (hs : t ∈ Ioc t₀ t₁),
    (P.rightWall i).evalRight (u i P.dom.b t) (((U i).space t hs).fx P.dom.b) t ≤
      (P.rightWall i).evalRight (v i P.dom.b t) (((V i).space t hs).fx P.dom.b) t
  interior : ∀ i x, x ∈ P.dom.interior → ∀ t (hs : t ∈ Ioc t₀ t₁),
    P.residual i x t (fun j => u j x t) ((U i).ut x t) (((U i).space t hs).fx x) (((U i).space t hs).fxx x) ≤
      P.residual i x t (fun j => v j x t) ((V i).ut x t) (((V i).space t hs).fx x) (((V i).space t hs).fxx x)

structure ProductPeriodicResidualLE {ι : Type*} (P : ParabolicProductRows ι) {T} {u v : ι → ℝ → ℝ → ℝ}
    (U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i))
    (V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)) : Prop where
  left : ∀ i t,
    (P.leftWall i).evalLeft (u i P.dom.a t) (((U i).space t).fx P.dom.a) t ≤
      (P.leftWall i).evalLeft (v i P.dom.a t) (((V i).space t).fx P.dom.a) t
  right : ∀ i t,
    (P.rightWall i).evalRight (u i P.dom.b t) (((U i).space t).fx P.dom.b) t ≤
      (P.rightWall i).evalRight (v i P.dom.b t) (((V i).space t).fx P.dom.b) t
  interior : ∀ i x, x ∈ P.dom.interior → ∀ t,
    P.residual i x t (fun j => u j x t) ((U i).ut x t) (((U i).space t).fx x) (((U i).space t).fxx x) ≤
      P.residual i x t (fun j => v j x t) ((V i).ut x t) (((V i).space t).fx x) (((V i).space t).fxx x)

/-- Lower row increment on the pairs being compared, at a positive weighted maximum. -/
def ParabolicRowGap {ι : Type*} (P : ParabolicProductRows ι) (k : ℝ) (r : ι → ℝ)
    (I : Set ℝ) (u v : ι → ℝ → ℝ → ℝ) : Prop :=
  ∀ i x, x ∈ P.dom.interior → ∀ t ∈ I, v i x t < u i x t →
    (∀ j, (u j x t - v j x t) / r j ≤ (u i x t - v i x t) / r i) →
    P.mass i * (-k) * (u i x t - v i x t) <
      P.reaction i x t (fun j => u j x t) - P.reaction i x t (fun j => v j x t)

/-- One-sided weighted estimate with ordered walls and residuals. -/
theorem ProductWindowResidualLE.estimate {ι : Type*} [Fintype ι] {P : ParabolicProductRows ι}
    {t₀ t₁ k M : ℝ} {r : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P U V)
    (hM : 0 ≤ M) (hr : ∀ i, 0 < r i)
    (hi : ∀ i x, x ∈ P.dom.closed → u i x t₀ - v i x t₀ ≤ r i * M)
    (hg : ParabolicRowGap P k r (Ioc t₀ t₁) u v) :
    ∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁,
      u i x t - v i x t ≤ r i * (M * Real.exp (k * (t - t₀))) :=
  parabolic_product_window_comparison hM P.positive_mass P.positive_diffusion hr U V
    P.left_strict P.right_strict h.left h.right hi h.interior hg

/-- Finite-window comparison; no sign is required of the exponential rate here. -/
theorem ProductWindowResidualLE.compare {ι : Type*} [Fintype ι] {P : ParabolicProductRows ι}
    {t₀ t₁ k : ℝ} {r : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P U V)
    (hr : ∀ i, 0 < r i) (hi : ∀ i x, x ∈ P.dom.closed → u i x t₀ ≤ v i x t₀)
    (hg : ParabolicRowGap P k r (Ioc t₀ t₁) u v) :
    ∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, u i x t ≤ v i x t := by
  intro i x hx t ht
  have H := h.estimate le_rfl hr (fun j y hy => by simpa only [mul_zero] using sub_nonpos.mpr (hi j y hy)) hg i x hx t ht
  exact sub_nonpos.mp (by simpa only [zero_mul, mul_zero] using H)

private def subCoupledPeriodic {D T} {u v : ℝ → ℝ → ℝ}
    (U : WeakParabolicPeriodicOn D T u) (V : WeakParabolicPeriodicOn D T v) :
    WeakParabolicPeriodicOn D T (fun x t => u x t - v x t) where
  continuous := U.continuous.sub V.continuous
  space t := subSpaceJet (U.space t) (V.space t)
  periodic x hx t := congrArg₂ (· - ·) (U.periodic x hx t) (V.periodic x hx t)
  ut x t := U.ut x t - V.ut x t
  time x hx t := (U.time x hx t).sub (V.time x hx t)

/-- Periodic comparison is a consequence of strict decay across the period. -/
theorem ProductPeriodicResidualLE.compare {ι : Type*} [Fintype ι] {P : ParabolicProductRows ι}
    {T k : ℝ} {r : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i)}
    {V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)} (h : ProductPeriodicResidualLE P U V)
    (hT : 0 < T) (hk : k < 0) (hr : ∀ i, 0 < r i) (hg : ParabolicRowGap P k r univ u v) :
    ∀ i x, x ∈ P.dom.closed → ∀ t, u i x t ≤ v i x t := by
  have he := parabolic_weighted_periodic_bound (b := P.drift) (Bl := P.leftWall) (Br := P.rightWall)
    hT hk P.positive_mass P.positive_diffusion hr (fun i => subCoupledPeriodic (U i) (V i))
    P.left_strict P.right_strict ?_ ?_ ?_
  · exact fun i x hx t => sub_nonpos.mp (he i x hx t)
  · intro i t
    have H := h.left i t
    simp only [BoundaryOp1D.evalLeft] at H
    simp only [subCoupledPeriodic, subSpaceJet]
    linarith
  · intro i t
    have H := h.right i t
    simp only [BoundaryOp1D.evalRight] at H
    simp only [subCoupledPeriodic, subSpaceJet]
    linarith
  · intro i x hx t hp hm
    have H := h.interior i x hx t
    have G := hg i x hx t (mem_univ t) (sub_pos.mp hp) hm
    simp only [subCoupledPeriodic, subSpaceJet, ParabolicProductRows.residual] at H ⊢
    linarith

/-- Use a single crossed coordinate per row. In the two-component system this is
    the other coordinate, while in the four-component lift it can be an upper or lower copy. -/
theorem parabolic_row_gap_of_cross_bounds {ι : Type*} {P : ParabolicProductRows ι}
    {I : Set ℝ} {k : ℝ} {r m L : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ} (cross : ι → ι)
    (hr : ∀ i, 0 < r i) (hl : ∀ i, 0 ≤ L i)
    (hmargin : ∀ i, L i * r (cross i) < (m i + P.mass i * k) * r i)
    (hs : ∀ i x, x ∈ P.dom.interior → ∀ t ∈ I, v i x t < u i x t →
      m i * (u i x t - v i x t) - L i * max 0 (u (cross i) x t - v (cross i) x t) ≤
        P.reaction i x t (fun j => u j x t) - P.reaction i x t (fun j => v j x t)) :
    ParabolicRowGap P k r I u v := by
  intro i x hx t ht hp hm
  exact parabolic_row_gap_of_dominance (d := fun j => u j x t - v j x t) hr (hl i) (sub_pos.mpr hp)
    (hm (cross i)) (hmargin i) (hs i x hx t ht hp)

/-- Exponential contraction when the two orientations of the residual comparison
    both hold (in particular, for two solutions of the same equation and walls). -/
theorem coupled_parabolic_exponential_contraction {ι : Type*} [Fintype ι] {P : ParabolicProductRows ι}
    {t₀ t₁ k M : ℝ} {r : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P U V)
    (h' : ProductWindowResidualLE P V U) (hr : ∀ i, 0 < r i)
    (hi : ∀ i x, x ∈ P.dom.closed → |u i x t₀ - v i x t₀| ≤ r i * M)
    (hg : ParabolicRowGap P k r (Ioc t₀ t₁) u v) (hg' : ParabolicRowGap P k r (Ioc t₀ t₁) v u) :
    ∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁,
      |u i x t - v i x t| ≤ r i * (M * Real.exp (k * (t - t₀))) := by
  intro i x hx t ht
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hi i x hx)) (hr i)
  have H := h.estimate hM hr (fun j y hy => (le_abs_self _).trans (hi j y hy)) hg
  have H' := h'.estimate hM hr (fun j y hy => by
    linarith [neg_abs_le (u j y t₀ - v j y t₀), hi j y hy]) hg'
  exact abs_le.mpr ⟨by linarith [H' i x hx t ht], H i x hx t ht⟩

/-- Decay of the two comparison orientations implies uniqueness of periodic solutions. -/
theorem coupled_parabolic_periodic_unique {ι : Type*} [Fintype ι] {P : ParabolicProductRows ι}
    {T k : ℝ} {r : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i)}
    {V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)}
    (h : ProductPeriodicResidualLE P U V) (h' : ProductPeriodicResidualLE P V U)
    (hT : 0 < T) (hk : k < 0) (hr : ∀ i, 0 < r i)
    (hg : ParabolicRowGap P k r univ u v) (hg' : ParabolicRowGap P k r univ v u) :
    ∀ i x, x ∈ P.dom.closed → ∀ t, u i x t = v i x t :=
  fun i x hx t => le_antisymm (h.compare hT hk hr hg i x hx t) (h'.compare hT hk hr hg' i x hx t)

/-- The box is invariant whenever the bottom traces and both oriented residuals
    order the two barriers and the weak trajectory. -/
theorem parabolic_product_window_box {ι : Type*} [Fintype ι] {P : ParabolicProductRows ι}
    {t₀ t₁ k : ℝ} {r : ι → ℝ} {α u β : ι → ℝ → ℝ → ℝ}
    {A : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (α i)}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {B : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (β i)}
    (ha : ProductWindowResidualLE P A U) (hb : ProductWindowResidualLE P U B)
    (hr : ∀ i, 0 < r i) (hi : ∀ i x, x ∈ P.dom.closed → α i x t₀ ≤ u i x t₀ ∧ u i x t₀ ≤ β i x t₀)
    (hga : ParabolicRowGap P k r (Ioc t₀ t₁) α u) (hgb : ParabolicRowGap P k r (Ioc t₀ t₁) u β) :
    ∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, α i x t ≤ u i x t ∧ u i x t ≤ β i x t :=
  fun i x hx t ht => ⟨ha.compare hr (fun j y hy => (hi j y hy).1) hga i x hx t ht,
    hb.compare hr (fun j y hy => (hi j y hy).2) hgb i x hx t ht⟩

/-- Ordinary two-component parabolic operator, allowing distinct time masses and
    drifts depending on space and time. -/
def ParabolicProductRows.ofTwo (D : Domain1D) (μ ν : Bool → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (b : Bool → ℝ → ℝ → ℝ) (Bl Br : Bool → BoundaryOp1D)
    (hl : ∀ i, (Bl i).IsStrictRobinOrDirichlet) (hr : ∀ i, (Br i).IsStrictRobinOrDirichlet)
    (f₁ f₂ : ℝ → ℝ → ℝ → ℝ → ℝ) : ParabolicProductRows Bool where
  dom := D
  mass := μ
  diffusion := ν
  positive_mass := hμ
  positive_diffusion := hν
  drift := b
  reaction i x t s := components2 f₁ f₂ i x t (s false) (s true)
  leftWall := Bl
  rightWall := Br
  left_strict := hl
  right_strict := hr

/-- Lift an `NP` operator to the signed rows `(uLo,vLo,-uHi,-vHi)`. -/
def ParabolicProductRows.liftNP (P : ParabolicProductRows Bool) : ParabolicProductRows (Fin 4) where
  dom := P.dom
  mass := duplicateNP P.mass
  diffusion := duplicateNP P.diffusion
  positive_mass i := by fin_cases i <;> first | exact P.positive_mass false | exact P.positive_mass true
  positive_diffusion i := by fin_cases i <;> first | exact P.positive_diffusion false | exact P.positive_diffusion true
  drift i := ![P.drift false, P.drift true, P.drift false, P.drift true] i
  reaction i x t s := ![P.reaction false x t (components2 (s 0) (s 1)),
    P.reaction true x t (components2 (-s 2) (s 1)),
    -P.reaction false x t (components2 (-s 2) (-s 3)),
    -P.reaction true x t (components2 (s 0) (-s 3))] i
  leftWall i := ![P.leftWall false, P.leftWall true, negateBoundary (P.leftWall false), negateBoundary (P.leftWall true)] i
  rightWall i := ![P.rightWall false, P.rightWall true, negateBoundary (P.rightWall false), negateBoundary (P.rightWall true)] i
  left_strict i := by fin_cases i <;> first | exact P.left_strict false | exact P.left_strict true
  right_strict i := by fin_cases i <;> first | exact P.right_strict false | exact P.right_strict true

/-- Exchange coordinates before taking the `NP` lift to get the `PN` lift. -/
def ParabolicProductRows.swap (P : ParabolicProductRows Bool) : ParabolicProductRows Bool where
  dom := P.dom
  mass := P.mass ∘ Bool.not
  diffusion := P.diffusion ∘ Bool.not
  positive_mass i := P.positive_mass (!i)
  positive_diffusion i := P.positive_diffusion (!i)
  drift := P.drift ∘ Bool.not
  reaction i x t s := P.reaction (!i) x t (s ∘ Bool.not)
  leftWall := P.leftWall ∘ Bool.not
  rightWall := P.rightWall ∘ Bool.not
  left_strict i := P.left_strict (!i)
  right_strict i := P.right_strict (!i)

/-- Finite-window `NN` comparison under an admissible weighted reaction increment.
    Applies to Dirichlet/strict Robin, not pure Neumann. -/
theorem nn_coop_parabolic_comparison {P : ParabolicProductRows Bool}
    {t₀ t₁ k : ℝ} {r : Bool → ℝ} {u v : Bool → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P U V)
    (hr : ∀ i, 0 < r i) (hi : ∀ i x, x ∈ P.dom.closed → u i x t₀ ≤ v i x t₀)
    (hg : ParabolicRowGap P k r (Ioc t₀ t₁) u v) :
    ∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, u i x t ≤ v i x t := h.compare hr hi hg

/-- Periodic `NN` comparison under strictly negative admissible rate. -/
theorem nn_coop_parabolic_periodic_comparison {P : ParabolicProductRows Bool}
    {T k : ℝ} {r : Bool → ℝ} {u v : Bool → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i)}
    {V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)} (h : ProductPeriodicResidualLE P U V)
    (hT : 0 < T) (hk : k < 0) (hr : ∀ i, 0 < r i) (hg : ParabolicRowGap P k r univ u v) :
    ∀ i x, x ∈ P.dom.closed → ∀ t, u i x t ≤ v i x t := h.compare hT hk hr hg

/-- Finite-window `NP` quasisolution comparison in the signed product order. -/
theorem np_mixed_parabolic_quasisolution_comparison {P : ParabolicProductRows Bool}
    {t₀ t₁ k : ℝ} {r : Fin 4 → ℝ} {u v : Fin 4 → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P.liftNP U V)
    (hr : ∀ i, 0 < r i) (hi : ∀ i x, x ∈ P.dom.closed → u i x t₀ ≤ v i x t₀)
    (hg : ParabolicRowGap P.liftNP k r (Ioc t₀ t₁) u v) :
    ∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, u i x t ≤ v i x t := h.compare hr hi hg

/-- Periodic `NP` quasisolution comparison in the signed product order. -/
theorem np_mixed_parabolic_periodic_quasisolution_comparison {P : ParabolicProductRows Bool}
    {T k : ℝ} {r : Fin 4 → ℝ} {u v : Fin 4 → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i)}
    {V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)} (h : ProductPeriodicResidualLE P.liftNP U V)
    (hT : 0 < T) (hk : k < 0) (hr : ∀ i, 0 < r i) (hg : ParabolicRowGap P.liftNP k r univ u v) :
    ∀ i x, x ∈ P.dom.closed → ∀ t, u i x t ≤ v i x t := h.compare hT hk hr hg

/-- The diagonal embedding of a true trajectory into the signed `NP` comparison. -/
def signedTrajectoryNP (w : Bool → ℝ → ℝ → ℝ) (i : Fin 4) (x t : ℝ) : ℝ :=
  ![w false x t, w true x t, -w false x t, -w true x t] i

private theorem steadyContinuous {D : Domain1D} {u : ℝ → ℝ} (U : SpaceJet2On D u) (t₀ t₁ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => u p.1) (D.closed ×ˢ Icc t₀ t₁) :=
  U.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)

private theorem steadyTime {D : Domain1D} {u : ℝ → ℝ} {t₀ t₁ : ℝ} (x : ℝ) (_ : x ∈ D.interior)
    (t : ℝ) (_ : t ∈ Ioc t₀ t₁) : HasDerivWithinAt (fun _ => u x) 0 (Icc t₀ t₁) t :=
  (hasDerivAt_const t (u x)).hasDerivWithinAt

/-- The stationary spatial jet regarded as a time-independent window profile. -/
def steadyWindow {D t₀ t₁} {u : ℝ → ℝ} (U : SpaceJet2On D u) :
    WeakParabolicWindowOn D t₀ t₁ (fun x _ => u x) :=
  ⟨steadyContinuous U t₀ t₁, fun _ _ => U, fun _ _ => 0, steadyTime⟩

/-- At fixed positive diffusivities, a supplied pair of mixed residual barriers
    gives the unique stationary solution and an error bound for it and any
    parabolic trajectory trapped by the same barriers. -/
theorem lt9_two_scale_mixed_asymptotic_bridge {P : ParabolicProductRows Bool} {t₀ t₁ k : ℝ} {r : Fin 4 → ℝ}
    {c ga gb : Bool → ℝ} {α β : Bool → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ → ℝ}
    {m₁ m₂ L₁₂ L₂₁ : ℝ} (hc : ∀ i, 0 < c i)
    (A : ∀ i, SpaceJet2On P.dom (lowerNP α β i))
    (hab : ∀ i x, x ∈ P.dom.closed → α i x ≤ β i x)
    (hla : ∀ i, α i P.dom.a ≤ ga i ∧ ga i ≤ β i P.dom.a)
    (hlb : ∀ i, α i P.dom.b ≤ gb i ∧ gb i ≤ β i P.dom.b)
    (hA : ∀ i x, x ∈ P.dom.interior → -(duplicateNP P.diffusion) i * (A i).fxx x +
      reactionNP f₁ f₂ i (x, fun j => lowerNP α β j x) ≤ 0)
    (hcont : ∀ i, ContinuousOn (reactionNP f₁ f₂ i) (coupledGreenBox P.dom (lowerNP α β) (upperNP α β)))
    (hmono : ∀ i x, x ∈ P.dom.closed → MonotoneOn (fun s => duplicateNP c i * s i - reactionNP f₁ f₂ i (x, s))
      (Icc (fun j => lowerNP α β j x) (fun j => upperNP α β j x)))
    (hm₁ : 0 < m₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁)
    (hdet : L₁₂ * L₂₁ < m₁ * m₂) (hd : CoupledDiagonalBoundsOn P.dom α β f₁ f₂ m₁ m₂ L₁₂ L₂₁)
    {w : Bool → ℝ → ℝ → ℝ} {approx : Bool → ℝ → ℝ} {err : Bool → ℝ → ℝ}
    (W : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (signedTrajectoryNP w i))
    (hP : ProductWindowResidualLE P.liftNP (fun i => steadyWindow (A i)) W)
    (hr : ∀ i, 0 < r i)
    (hi : ∀ i x, x ∈ P.dom.closed → lowerNP α β i x ≤ signedTrajectoryNP w i x t₀)
    (hg : ParabolicRowGap P.liftNP k r (Ioc t₀ t₁) (fun i x _ => lowerNP α β i x) (signedTrajectoryNP w))
    (hlo : ∀ i x, x ∈ P.dom.closed → approx i x - err i x ≤ α i x)
    (hhi : ∀ i x, x ∈ P.dom.closed → β i x ≤ approx i x + err i x) :
    ∃ z, IsProductDirichletSolution P.dom P.diffusion ga gb (reaction2 f₁ f₂) z ∧
      (∀ w', IsProductDirichletSolution P.dom P.diffusion ga gb (reaction2 f₁ f₂) w' →
        (∀ i x, x ∈ P.dom.closed → α i x ≤ w' i x ∧ w' i x ≤ β i x) →
        ∀ i, EqOn (w' i) (z i) P.dom.closed) ∧
      (∀ i x, x ∈ P.dom.closed → |z i x - approx i x| ≤ err i x) ∧
      (∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, |w i x t - approx i x| ≤ err i x) := by
  obtain ⟨u, v, _, _, _, _, _, hs, hb, hunique⟩ :=
    np_mixed_diagonal_coincidence_true_solution P.positive_diffusion hc A hab hla hlb hA hcont hmono
      hm₁ hL₁₂ hL₂₁ hdet hd
  have hw := np_mixed_parabolic_quasisolution_comparison hP hr hi hg
  have error_from_box (i x) (hx : x ∈ P.dom.closed) (y : ℝ) (ha : α i x ≤ y) (hb' : y ≤ β i x) :
      |y - approx i x| ≤ err i x := by
    have H₁ := (hlo i x hx).trans ha
    have H₂ := hb'.trans (hhi i x hx)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨components2 u v, hs, hunique, fun i x hx =>
    error_from_box i x hx _ (hb i x hx).1 (hb i x hx).2, ?_⟩
  intro i x hx t ht
  cases i
  · have H : -β false x ≤ -w false x t := hw 2 x hx t ht
    exact error_from_box false x hx _ (hw 0 x hx t ht) (neg_le_neg_iff.mp H)
  · have H : -β true x ≤ -w true x t := hw 3 x hx t ht
    exact error_from_box true x hx _ (hw 1 x hx t ht) (neg_le_neg_iff.mp H)

/-- The crossed slot in the four signed `NP` rows. -/
def crossedNP : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- The determinant condition yields an admissible negative rate in all four mixed rows. -/
theorem mixed_np_row_gap_of_dominance {P : ParabolicProductRows Bool} {I : Set ℝ}
    {m L : Bool → ℝ} {u v : Fin 4 → ℝ → ℝ → ℝ}
    (hm₀ : 0 < m false) (hL : ∀ i, 0 ≤ L i)
    (hdet : L false * L true < m false * m true)
    (hs : ∀ i x, x ∈ P.dom.interior → ∀ t ∈ I, v i x t < u i x t →
      duplicateNP m i * (u i x t - v i x t) - duplicateNP L i * max 0 (u (crossedNP i) x t - v (crossedNP i) x t) ≤
        P.liftNP.reaction i x t (fun j => u j x t) - P.liftNP.reaction i x t (fun j => v j x t)) :
    let r := duplicateNP (components2 (m true + L false) (m false + L true))
    (∀ i, 0 < r i) ∧ ∃ k < 0, ParabolicRowGap P.liftNP k r I u v := by
  intro r
  have hm₁ : 0 < m true := second_diagonal_pos hm₀ (hL false) (hL true) hdet
  obtain ⟨k, hk, h₁, h₂⟩ := two_component_exponential_rate hm₀ (hL false) (hL true) hdet
    (P.positive_mass false) (P.positive_mass true)
  have hr (i : Fin 4) : 0 < r i := by
    fin_cases i <;> first | exact add_pos_of_pos_of_nonneg hm₁ (hL false) |
      exact add_pos_of_pos_of_nonneg hm₀ (hL true)
  refine ⟨hr, k, hk, parabolic_row_gap_of_cross_bounds (P := P.liftNP) crossedNP hr ?_ ?_ hs⟩
  · intro i
    fin_cases i <;> first | exact hL false | exact hL true
  · intro i
    fin_cases i <;> first | exact h₁ | exact h₂

end
end M8bCoupledRoots

