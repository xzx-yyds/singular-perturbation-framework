/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.CoupledRoots.Core

/-! Scalar Dirichlet existence on a closed interval with spatial drift. -/

namespace M7a1D

open Set M8bCoupledRoots
open scoped Interval

noncomputable section

private theorem primitive_deriv {D : Domain1D} {q : ℝ → ℝ} (hq : ContinuousOn q D.closed)
    {x : ℝ} (hx : x ∈ D.closed) :
    HasDerivWithinAt (fun y => ∫ s in D.a..y, q s) (q x) D.closed x := by
  have hs : [[D.a,x]] ⊆ D.closed := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  let _ : Fact (x ∈ Icc D.a D.b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc D.a D.b) (t := Icc D.a D.b)
    ((hq.mono hs).intervalIntegrable)
    (hq.stronglyMeasurableAtFilter_nhdsWithin isClosed_Icc.measurableSet x) (hq x hx)

private def gaugeJet {D : Domain1D} {u P q r : ℝ → ℝ}
    (U : StrongSpaceC2On D u)
    (hP : ∀ x ∈ D.closed, HasDerivWithinAt P (q x) D.closed x)
    (hq : ∀ x ∈ D.closed, HasDerivWithinAt q (r x) D.closed x)
    (hr : ContinuousOn r D.closed) :
    StrongSpaceC2On D (fun x => Real.exp (P x) * u x) where
  fx x := Real.exp (P x) * (U.fx x + q x * u x)
  fxx x := Real.exp (P x) * (U.fxx x + 2 * q x * U.fx x + (q x ^ 2 + r x) * u x)
  deriv x hx := (((hP x hx).exp).mul (U.deriv x hx)).congr_deriv (by ring)
  deriv2 x hx :=
    (((hP x hx).exp).mul ((U.deriv2 x hx).add ((hq x hx).mul (U.deriv x hx)))).congr_deriv
      (by simp only [Pi.mul_apply, Pi.add_apply]; ring)
  continuous_fxx :=
    have hPc : ContinuousOn P D.closed := fun x hx => (hP x hx).continuousWithinAt
    have hqc : ContinuousOn q D.closed := fun x hx => (hq x hx).continuousWithinAt
    (Real.continuous_exp.comp_continuousOn hPc).mul ((U.continuous_fxx.add ((hqc.const_mul 2).mul U.continuousOn_fx)).add
      (((hqc.pow 2).add hr).mul U.continuousOn))

private theorem exists_closed_upper {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) : ∃ C, ∀ x ∈ D.closed, f x ≤ C := by
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ hf
  exact ⟨f x, fun y hy => hm hy⟩

/-- Existence between ordered barriers for `-ν u'' - a u' + F(x,u) = 0`.
The primitive, positive exponential weight, and screening parameter are constructed internally. -/
theorem elliptic_1d_drift_semilinear_exists {D : Domain1D} {ν ga gb K : ℝ}
    {a α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hν : 0 < ν) (ha : ContDiffOn ℝ 1 a D.closed)
    (A : StrongSpaceC2On D α) (B : StrongSpaceC2On D β)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hA : ∀ x ∈ D.interior, -ν * A.fxx x - a x * A.fx x + F x (α x) ≤ 0)
    (hB : ∀ x ∈ D.interior, 0 ≤ -ν * B.fxx x - a x * B.fx x + F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hK : ∀ x ∈ D.closed, ∀ s ∈ Icc (α x) (β x), ∀ t ∈ Icc (α x) (β x),
      s ≤ t → F x t - F x s ≤ K * (t - s)) :
    ∃ (u : ℝ → ℝ) (U : StrongSpaceC2On D u), u D.a = ga ∧ u D.b = gb ∧
      (∀ x ∈ D.interior, -ν * U.fxx x - a x * U.fx x + F x (u x) = 0) ∧
      ∀ x ∈ D.closed, u x ∈ Icc (α x) (β x) := by
  let q := fun x => a x / (2 * ν)
  let r := fun x => derivWithin a D.closed x / (2 * ν)
  have hqc : ContinuousOn q D.closed := ha.continuousOn.div_const _
  have hqd (x) (hx : x ∈ D.closed) : HasDerivWithinAt q (r x) D.closed x :=
    (((ha.differentiableOn (by decide)) x hx).hasDerivWithinAt).div_const _
  have hrc : ContinuousOn r D.closed :=
    (ha.continuousOn_derivWithin (uniqueDiffOn_Icc D.hab) le_rfl).div_const _
  let P := fun y => ∫ s in D.a..y, q s
  have hP (x) (hx : x ∈ D.closed) : HasDerivWithinAt P (q x) D.closed x :=
    primitive_deriv hqc hx
  let W := fun x => Real.exp (P x)
  let I := fun x => Real.exp (-P x)
  have hW (x) : 0 < W x := Real.exp_pos _
  have hI (x) : 0 < I x := Real.exp_pos _
  have hIW (x) : I x * W x = 1 := by
    dsimp [I, W]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have unscale (x z : ℝ) : I x * (W x * z) = z := by rw [← mul_assoc, hIW, one_mul]
  have scale (x z : ℝ) : W x * (I x * z) = z := by
    rw [← mul_assoc, mul_comm (W x), hIW, one_mul]
  have hPc : ContinuousOn P D.closed := fun x hx => (hP x hx).continuousWithinAt
  have hWc : ContinuousOn W D.closed := Real.continuous_exp.comp_continuousOn hPc
  have hIc : ContinuousOn I D.closed := Real.continuous_exp.comp_continuousOn hPc.neg
  let V := fun x => ν * (q x ^ 2 + r x)
  have hVc : ContinuousOn V D.closed := ((hqc.pow 2).add hrc).const_mul ν
  let αw := fun x => W x * α x
  let βw := fun x => W x * β x
  let G := fun x z => V x * z + W x * F x (I x * z)
  have hband (x z : ℝ) : z ∈ Icc (αw x) (βw x) ↔ I x * z ∈ Icc (α x) (β x) := by
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨by simpa only [αw, unscale] using mul_le_mul_of_nonneg_left hl (hI x).le,
        by simpa only [βw, unscale] using mul_le_mul_of_nonneg_left hu (hI x).le⟩
    · rintro ⟨hl, hu⟩
      exact ⟨by simpa only [αw, scale] using mul_le_mul_of_nonneg_left hl (hW x).le,
        by simpa only [βw, scale] using mul_le_mul_of_nonneg_left hu (hW x).le⟩
  let S := {p : ℝ × ℝ | p.1 ∈ D.closed ∧ p.2 ∈ Icc (αw p.1) (βw p.1)}
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) S := by
    have hp : MapsTo Prod.fst S D.closed := fun _ h => h.1
    have hw := hWc.comp continuous_fst.continuousOn hp
    have hi := hIc.comp continuous_fst.continuousOn hp
    exact ((hVc.comp continuous_fst.continuousOn hp).mul continuous_snd.continuousOn).add
      (hw.mul (hF.comp (continuous_fst.continuousOn.prodMk (hi.mul continuous_snd.continuousOn))
        (fun p hp => ⟨hp.1, (hband p.1 p.2).mp hp.2⟩)))
  obtain ⟨M, hM⟩ := exists_closed_upper hVc
  let c := max 1 (M + K)
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have hmono (x) (hx : x ∈ D.closed) :
      MonotoneOn (fun z => c * z - G x z) (Icc (αw x) (βw x)) := by
    intro s hs t ht hst
    have h := hK x hx _ ((hband x s).mp hs) _ ((hband x t).mp ht)
      (mul_le_mul_of_nonneg_left hst (hI x).le)
    have h' := mul_le_mul_of_nonneg_left h (hW x).le
    have hw : W x * (K * (I x * t - I x * s)) = K * (t - s) := by
      calc
        _ = K * (W x * (I x * t) - W x * (I x * s)) := by ring
        _ = _ := by rw [scale, scale]
    rw [hw] at h'
    have hC : V x + K ≤ c := by linarith [hM x hx, le_max_right 1 (M + K)]
    dsimp [G]
    nlinarith [mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hst)]
  let Aw := gaugeJet A hP hqd hrc
  let Bw := gaugeJet B hP hqd hrc
  have hqeq (x : ℝ) : 2 * ν * q x = a x := by
    dsimp [q]
    field_simp
  have forward (f : ℝ → ℝ) (J : StrongSpaceC2On D f) (x : ℝ) :
      -ν * (gaugeJet J hP hqd hrc).fxx x + G x (W x * f x) =
        W x * (-ν * J.fxx x - a x * J.fx x + F x (f x)) := by
    change -ν * (W x * (J.fxx x + 2 * q x * J.fx x + (q x ^ 2 + r x) * f x)) +
      (V x * (W x * f x) + W x * F x (I x * (W x * f x))) = _
    rw [unscale, ← hqeq x]
    dsimp only [V]
    ring
  obtain ⟨v, _, ⟨J, hvl, hvr, hv⟩, _, hvband, _⟩ :=
    elliptic_1d_monotone_barrier_extremal hν hc Aw.toSpaceJet2On Bw.toSpaceJet2On
      (fun x hx => mul_le_mul_of_nonneg_left (hαβ x hx) (hW x).le)
      (⟨mul_le_mul_of_nonneg_left hleft.1 (hW _).le, mul_le_mul_of_nonneg_left hleft.2 (hW _).le⟩)
      (⟨mul_le_mul_of_nonneg_left hright.1 (hW _).le, mul_le_mul_of_nonneg_left hright.2 (hW _).le⟩)
      (fun x hx => by
        change -ν * Aw.fxx x + G x (W x * α x) ≤ 0
        rw [forward]
        exact mul_nonpos_of_nonneg_of_nonpos (hW x).le (hA x hx))
      (fun x hx => by
        change 0 ≤ -ν * Bw.fxx x + G x (W x * β x)
        rw [forward]
        exact mul_nonneg (hW x).le (hB x hx))
      hG hmono
  let U := gaugeJet J (fun x hx => (hP x hx).fun_neg)
    (fun x hx => (hqd x hx).fun_neg) hrc.neg
  refine ⟨fun x => I x * v x, U, ?_, ?_, ?_, ?_⟩
  · change I D.a * v D.a = ga
    rw [hvl]
    exact unscale _ _
  · change I D.b * v D.b = gb
    rw [hvr]
    exact unscale _ _
  · intro x hx
    change -ν * (I x * (J.fxx x + 2 * (-q x) * J.fx x + ((-q x) ^ 2 + -r x) * v x)) -
      a x * (I x * (J.fx x + (-q x) * v x)) + F x (I x * v x) = 0
    have he := hv x hx
    change -ν * J.fxx x + (V x * v x + W x * F x (I x * v x)) = 0 at he
    calc
      _ = I x * (-ν * J.fxx x + (V x * v x + W x * F x (I x * v x))) := by
        rw [← hqeq x]
        dsimp only [V]
        rw [mul_add (I x) (-ν * J.fxx x), mul_add (I x) (ν * (q x ^ 2 + r x) * v x), unscale]
        ring
      _ = 0 := by rw [he, mul_zero]
  · intro x hx
    exact (hband x (v x)).mp ⟨(hvband x hx).1, (hvband x hx).2.1.trans (hvband x hx).2.2⟩

/-- Constant functions have zero first and second closed-side jets. -/
def StrongSpaceC2On.constant (D : Domain1D) (c : ℝ) :
    StrongSpaceC2On D (fun _ => c) where
  fx := fun _ => 0
  fxx := fun _ => 0
  deriv x _ := hasDerivWithinAt_const x D.closed c
  deriv2 x _ := hasDerivWithinAt_const x D.closed 0
  continuous_fxx := continuousOn_const

/-- The closed-side jet of a linear combination. -/
def StrongSpaceC2On.addScaled {D : Domain1D} {u v : ℝ → ℝ}
    (U : StrongSpaceC2On D u) (V : StrongSpaceC2On D v) (c : ℝ) :
    StrongSpaceC2On D (fun x => u x + c * v x) where
  fx x := U.fx x + c * V.fx x
  fxx x := U.fxx x + c * V.fxx x
  deriv x hx := (U.deriv x hx).add ((V.deriv x hx).const_mul c)
  deriv2 x hx := (U.deriv2 x hx).add ((V.deriv2 x hx).const_mul c)
  continuous_fxx := U.continuous_fxx.add (V.continuous_fxx.const_mul c)

private theorem exists_closed_abs_bound {D : Domain1D} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.closed) : ∃ C ≥ 0, ∀ x ∈ D.closed, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := exists_closed_upper hf.abs
  exact ⟨C, (abs_nonneg _).trans (hC D.a ⟨le_rfl, D.hab.le⟩), hC⟩

private def driftBarrier (D : Domain1D) (γ x : ℝ) : ℝ :=
  Real.exp (γ * D.length) - Real.exp (γ * (x - D.a))

private theorem driftExp_deriv (D : Domain1D) (γ x : ℝ) :
    HasDerivAt (fun y => Real.exp (γ * (y - D.a))) (γ * Real.exp (γ * (x - D.a))) x :=
  ((((hasDerivAt_id x).sub_const D.a).const_mul γ).exp).congr_deriv (by simp; ring)

private def driftBarrierJet (D : Domain1D) (γ : ℝ) : StrongSpaceC2On D (driftBarrier D γ) where
  fx x := -γ * Real.exp (γ * (x - D.a))
  fxx x := -γ * (γ * Real.exp (γ * (x - D.a)))
  deriv x _ := ((driftExp_deriv D γ x).const_sub _).hasDerivWithinAt.congr_deriv (by ring)
  deriv2 x _ := ((driftExp_deriv D γ x).const_mul (-γ)).hasDerivWithinAt
  continuous_fxx := by fun_prop

private theorem driftBarrier_nonneg {D : Domain1D} {γ x : ℝ} (hγ : 0 ≤ γ)
    (hx : x ∈ D.closed) : 0 ≤ driftBarrier D γ x :=
  sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hγ))

private theorem driftBarrier_coercive {D : Domain1D} {ν A : ℝ} {a b : ℝ → ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (ha : ∀ x ∈ D.closed, |a x| ≤ A)
    (hb : ∀ x ∈ D.closed, 0 ≤ b x) {x : ℝ} (hx : x ∈ D.closed) :
    let γ := A / ν + 1
    let J := driftBarrierJet D γ
    ν * γ ≤ -ν * J.fxx x - a x * J.fx x + b x * driftBarrier D γ x := by
  intro γ J
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγeq : ν * γ = A + ν := by
    dsimp [γ]
    field_simp
  have hL : ν ≤ ν * γ + a x := by
    rw [hγeq]
    linarith [(abs_le.mp (ha x hx)).1]
  have hE : 1 ≤ Real.exp (γ * (x - D.a)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hγ.le (sub_nonneg.mpr hx.1))
  have hm := mul_le_mul hL hE zero_le_one (hν.le.trans hL)
  have he := mul_le_mul_of_nonneg_left hm hγ.le
  have hbE := mul_nonneg (hb x hx) (driftBarrier_nonneg hγ.le hx)
  change ν * γ ≤
    -ν * (-γ * (γ * Real.exp (γ * (x - D.a)))) -
      a x * (-γ * Real.exp (γ * (x - D.a))) + b x * driftBarrier D γ x
  linarith only [show ν * γ ≤ γ * ((ν * γ + a x) * Real.exp (γ * (x - D.a))) by
    simpa only [mul_one, mul_comm ν γ] using he, hbE,
    show -ν * (-γ * (γ * Real.exp (γ * (x - D.a)))) -
        a x * (-γ * Real.exp (γ * (x - D.a))) =
        γ * ((ν * γ + a x) * Real.exp (γ * (x - D.a))) by ring]

/-- Weak Dirichlet comparison with nonnegative damping and continuous drift. -/
theorem elliptic_1d_drift_weak_comparison {D : Domain1D} {ν : ℝ} {a b u v : ℝ → ℝ}
    (hν : 0 < ν) (ha : ContinuousOn a D.closed) (hb : ∀ x ∈ D.closed, 0 ≤ b x)
    (U : StrongSpaceC2On D u) (V : StrongSpaceC2On D v)
    (hends : u D.a ≤ v D.a ∧ u D.b ≤ v D.b)
    (hres : ∀ x ∈ D.interior, -ν * U.fxx x - a x * U.fx x + b x * u x ≤
      -ν * V.fxx x - a x * V.fx x + b x * v x) :
    ∀ x ∈ D.closed, u x ≤ v x := by
  obtain ⟨A, hA, haA⟩ := exists_closed_abs_bound ha
  let γ := A / ν + 1
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let E := driftBarrier D γ
  let J := driftBarrierJet D γ
  intro z hz
  by_contra! h
  let δ := (u z - v z) / (2 * (E z + 1))
  have hEz := driftBarrier_nonneg hγ.le hz
  have hden : 0 < 2 * (E z + 1) := by linarith
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) hden
  let W := V.addScaled J δ
  let w := fun x => u x + (-1) * (v x + δ * E x)
  let N := U.addScaled W (-1)
  have hp : 0 < w z := by
    have he : δ * (2 * (E z + 1)) = u z - v z := div_mul_cancel₀ _ hden.ne'
    dsimp only [w]
    nlinarith
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨D.a, le_rfl, D.hab.le⟩ N.continuousOn
  have hwx : 0 < w x := hp.trans_le (hm hz)
  have hend (y) (hy : y ∈ D.closed) (hle : u y ≤ v y) : w y ≤ 0 := by
    dsimp only [w]
    linarith [mul_nonneg hδ.le (driftBarrier_nonneg hγ.le hy)]
  have hi : x ∈ D.interior := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl
      exact (not_lt_of_ge (hend D.a ⟨le_rfl, D.hab.le⟩ hends.1)) hwx
    · rintro rfl
      exact (not_lt_of_ge (hend D.b ⟨D.hab.le, le_rfl⟩ hends.2)) hwx
  obtain ⟨hd, hd2⟩ := spaceJet2On_at_interior_max N.toSpaceJet2On hi hm
  change N.fx x = 0 at hd
  change N.fxx x ≤ 0 at hd2
  have hpos := (mul_pos hν hγ).trans_le (driftBarrier_coercive hν hA haA hb hx)
  have he : -ν * N.fxx x - a x * N.fx x + b x * w x < 0 := by
    dsimp only [N, StrongSpaceC2On.addScaled, W, w]
    nlinarith only [hres x hi, mul_pos hδ hpos]
  rw [hd, mul_zero, sub_zero] at he
  exact (not_lt_of_ge (add_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hν.le) hd2) (mul_nonneg (hb x hx) hwx.le))) he

/-- Scalar linear drift equation with prescribed endpoint values and a closed-side jet. -/
def IsDriftLinearDirichlet (D : Domain1D) (ν : ℝ) (a b g : ℝ → ℝ)
    (ga gb : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ J : StrongSpaceC2On D u, u D.a = ga ∧ u D.b = gb ∧
    ∀ x ∈ D.interior, -ν * J.fxx x - a x * J.fx x + b x * u x = g x

/-- Two strong Dirichlet solutions with the same data agree on the closed interval. -/
theorem IsDriftLinearDirichlet.eqOn {D : Domain1D} {ν ga gb : ℝ} {a b g u v : ℝ → ℝ}
    (hν : 0 < ν) (ha : ContinuousOn a D.closed) (hb : ∀ x ∈ D.closed, 0 ≤ b x)
    (hu : IsDriftLinearDirichlet D ν a b g ga gb u)
    (hv : IsDriftLinearDirichlet D ν a b g ga gb v) : EqOn u v D.closed := by
  obtain ⟨U, hul, hur, he⟩ := hu
  obtain ⟨V, hvl, hvr, hv⟩ := hv
  intro x hx
  exact le_antisymm
    (elliptic_1d_drift_weak_comparison hν ha hb U V
      ⟨(hul.trans hvl.symm).le, (hur.trans hvr.symm).le⟩ (fun y hy => (he y hy).le.trans (hv y hy).ge) x hx)
    (elliptic_1d_drift_weak_comparison hν ha hb V U
      ⟨(hvl.trans hul.symm).le, (hvr.trans hur.symm).le⟩ (fun y hy => (hv y hy).le.trans (he y hy).ge) x hx)

/-- Linear Dirichlet existence with arbitrary source and traces. The exponential barriers
are constructed from bounds of the drift and source. Uniqueness is on the closed interval. -/
theorem elliptic_1d_drift_linear_exists_unique {D : Domain1D} {ν ga gb : ℝ} {a b g : ℝ → ℝ}
    (hν : 0 < ν) (ha : ContDiffOn ℝ 1 a D.closed) (hb : ContinuousOn b D.closed)
    (hb₀ : ∀ x ∈ D.closed, 0 ≤ b x) (hg : ContinuousOn g D.closed) :
    ∃ u, IsDriftLinearDirichlet D ν a b g ga gb u ∧
      ∀ v, IsDriftLinearDirichlet D ν a b g ga gb v → EqOn u v D.closed := by
  obtain ⟨A, hA, haA⟩ := exists_closed_abs_bound ha.continuousOn
  obtain ⟨R, hR, hgR⟩ := exists_closed_abs_bound hg
  obtain ⟨K, hbK⟩ := exists_closed_upper hb
  let γ := A / ν + 1
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let E := driftBarrier D γ
  let J := driftBarrierJet D γ
  let M₀ := max |ga| |gb|
  let M₁ := R / (ν * γ)
  have h₀ : 0 ≤ M₀ := (abs_nonneg ga).trans (le_max_left _ _)
  have h₁ : 0 ≤ M₁ := div_nonneg hR (mul_nonneg hν.le hγ.le)
  have h₁eq : M₁ * (ν * γ) = R := div_mul_cancel₀ _ (mul_pos hν hγ).ne'
  let β := fun x => M₀ + M₁ * E x
  let α := fun x => -M₀ + (-M₁) * E x
  let B := (StrongSpaceC2On.constant D M₀).addScaled J M₁
  let L := (StrongSpaceC2On.constant D (-M₀)).addScaled J (-M₁)
  have hβ (x) (hx : x ∈ D.closed) : M₀ ≤ β x :=
    le_add_of_nonneg_right (mul_nonneg h₁ (driftBarrier_nonneg hγ.le hx))
  have hα (x) : α x = -β x := by dsimp [α, β]; ring
  have hends (x z) (hx : x ∈ D.closed) (hz : |z| ≤ M₀) : α x ≤ z ∧ z ≤ β x := by
    rw [hα]
    exact abs_le.mp (hz.trans (hβ x hx))
  have hB (x) (hx : x ∈ D.interior) : R ≤ -ν * B.fxx x - a x * B.fx x + b x * β x := by
    have hxc := Ioo_subset_Icc_self hx
    have he := mul_le_mul_of_nonneg_left (driftBarrier_coercive hν hA haA hb₀ hxc) h₁
    dsimp only [B, StrongSpaceC2On.addScaled, StrongSpaceC2On.constant, β, J, E]
    rw [h₁eq] at he
    nlinarith only [he, mul_nonneg (hb₀ x hxc) h₀]
  let F := fun x z => b x * z - g x
  obtain ⟨u, U, hul, hur, hu, _⟩ := elliptic_1d_drift_semilinear_exists
    (F := F) (K := K) hν ha L B
    (fun x hx => by change α x ≤ β x; rw [hα]; linarith [hβ x hx])
    (hends _ _ ⟨le_rfl, D.hab.le⟩ (le_max_left _ _))
    (hends _ _ ⟨D.hab.le, le_rfl⟩ (le_max_right _ _))
    (fun x hx => by
      have he := hB x hx
      have hgx := (abs_le.mp (hgR x (Ioo_subset_Icc_self hx))).1
      change -ν * L.fxx x - a x * L.fx x + (b x * α x - g x) ≤ 0
      rw [hα]
      dsimp only [L, B, StrongSpaceC2On.addScaled, StrongSpaceC2On.constant] at he ⊢
      nlinarith only [he, hgx])
    (fun x hx => by dsimp [F]; linarith [hB x hx, (abs_le.mp (hgR x (Ioo_subset_Icc_self hx))).2])
    (by
      have hm : MapsTo Prod.fst {p : ℝ × ℝ | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)} D.closed :=
        fun _ h => h.1
      exact ((hb.comp continuous_fst.continuousOn hm).mul continuous_snd.continuousOn).sub
        (hg.comp continuous_fst.continuousOn hm))
    (fun x hx s _ t _ hst => by dsimp [F]; nlinarith [mul_le_mul_of_nonneg_right (hbK x hx) (sub_nonneg.mpr hst)])
  have he (x) (hx : x ∈ D.interior) : -ν * U.fxx x - a x * U.fx x + b x * u x = g x := by
    have H := hu x hx
    dsimp [F] at H
    linarith
  have hsol : IsDriftLinearDirichlet D ν a b g ga gb u := ⟨U, hul, hur, he⟩
  exact ⟨u, hsol, fun _ hv => hsol.eqOn hν ha.continuousOn hb₀ hv⟩


end

end M7a1D
