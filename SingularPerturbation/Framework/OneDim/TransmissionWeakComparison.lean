/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.OneDim.Core

/-! # Weak flux comparison for a two-region linear elliptic problem -/

namespace M7a1D.Transmission

open Set Filter
open scoped Topology

noncomputable section

/-- Coefficients of `-diffusion * u'' - drift * u' + reaction * u` on one open side. -/
structure EllipticSide (D : Domain1D) where
  diffusion : ℝ
  diffusion_pos : 0 < diffusion
  drift : ℝ → ℝ
  drift_bounded : ∃ A : ℝ, ∀ x ∈ D.interior, |drift x| ≤ A
  reaction : ℝ → ℝ
  reaction_nonneg : ∀ x ∈ D.interior, 0 ≤ reaction x

/-- Evaluate the one-sided operator from the value and two space derivatives. -/
def EllipticSide.residual {D : Domain1D} (C : EllipticSide D) (x u ux uxx : ℝ) : ℝ :=
  -C.diffusion * uxx - C.drift x * ux + C.reaction x * u

/-- Two positive-length intervals with a common endpoint and positive flux weights. -/
structure Problem (L R : Domain1D) where
  interface_eq : L.b = R.a
  left : EllipticSide L
  right : EllipticSide R
  weightL : ℝ
  weightR : ℝ
  weightL_pos : 0 < weightL
  weightR_pos : 0 < weightR

/-- Separate classical jets on the two sides, with matching values at the common endpoint.
`StrongSpaceC2On.toSpaceJet2On` supplies each jet from closed-side `C²` regularity. -/
structure Profile (L R : Domain1D) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  jetL : SpaceJet2On L left
  jetR : SpaceJet2On R right
  match_value : left L.b = right R.a

/-- The jump of the weighted slopes, using the same spatial orientation on both sides. -/
def Problem.fluxJump {L R : Domain1D} (P : Problem L R) (u : Profile L R) : ℝ :=
  P.weightR * u.jetR.fx R.a - P.weightL * u.jetL.fx L.b

/-- Weak comparison hypotheses for `u ≤ v`. The jump inequality is reversed because
`fluxJump` is the weighted right slope minus the weighted left slope. -/
structure ComparisonLE {L R : Domain1D} (P : Problem L R) (u v : Profile L R) : Prop where
  outerL : u.left L.a ≤ v.left L.a
  outerR : u.right R.b ≤ v.right R.b
  residualL : ∀ x ∈ L.interior,
    P.left.residual x (u.left x) (u.jetL.fx x) (u.jetL.fxx x) ≤
      P.left.residual x (v.left x) (v.jetL.fx x) (v.jetL.fxx x)
  residualR : ∀ x ∈ R.interior,
    P.right.residual x (u.right x) (u.jetR.fx x) (u.jetR.fxx x) ≤
      P.right.residual x (v.right x) (v.jetR.fx x) (v.jetR.fxx x)
  flux : P.fluxJump v ≤ P.fluxJump u

private theorem left_deriv_nonpos_at_max {D : Domain1D} {f : ℝ → ℝ} (F : SpaceJet2On D f)
    (hm : IsMaxOn f D.closed D.a) : F.fx D.a ≤ 0 := by
  have hseg : segment ℝ D.a D.b ⊆ D.closed := by
    rw [segment_eq_Icc D.hab.le, Domain1D.closed]
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos F.left_deriv.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change (D.b - D.a) * F.fx D.a ≤ 0 at h
  exact nonpos_of_mul_nonpos_right h (sub_pos.mpr D.hab)

private theorem right_deriv_nonneg_at_max {D : Domain1D} {f : ℝ → ℝ} (F : SpaceJet2On D f)
    (hm : IsMaxOn f D.closed D.b) : 0 ≤ F.fx D.b := by
  have hseg : segment ℝ D.b D.a ⊆ D.closed := by
    rw [segment_symm, segment_eq_Icc D.hab.le, Domain1D.closed]
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos F.right_deriv.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change (D.a - D.b) * F.fx D.b ≤ 0 at h
  by_contra! hneg
  exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (sub_neg.mpr D.hab) hneg)

-- The one-sided mean-value argument for the second-derivative sign also works
-- with only the pointwise differentiability in `SpaceJet2On`.
private theorem jet_at_interior_max {D : Domain1D} {f : ℝ → ℝ} (F : SpaceJet2On D f)
    {x : ℝ} (hx : x ∈ D.interior) (hm : IsMaxOn f D.closed x) :
    F.fx x = 0 ∧ F.fxx x ≤ 0 := by
  have hloc : IsLocalMax f x := hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hdx := hloc.hasDerivAt_eq_zero (F.interior_deriv x hx).1
  refine ⟨hdx, ?_⟩
  by_contra! hpos
  have hs := (F.interior_deriv x hx).2.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have hnear : ∀ᶠ y in 𝓝[>] x, 0 < slope F.fx x y := hs.eventually (Ioi_mem_nhds hpos)
  obtain ⟨b, hb, hsl⟩ := (nhdsGT_basis x).eventually_iff.mp hnear
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hb hx.2)
  obtain ⟨hzb, hzD⟩ := lt_min_iff.mp hz
  have hclosed : Icc x z ⊆ D.closed := fun _ hy => ⟨hx.1.le.trans hy.1, hy.2.trans hzD.le⟩
  have hopen : Ioo x z ⊆ D.interior := fun _ hy => ⟨hx.1.trans hy.1, hy.2.trans hzD⟩
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope f F.fx hxz
    (F.continuousOn.mono hclosed) (fun y hy => (F.interior_deriv y (hopen hy)).1)
  have hypos := hsl (show y ∈ Ioo x b from ⟨hy.1, hy.2.trans hzb⟩)
  rw [slope_def_field, hdx, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hy.1)] at hypos
  have hzle := hm (hclosed (show z ∈ Icc x z from ⟨hxz.le, le_rfl⟩))
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzle) (sub_nonneg.mpr hxz.le)))
    (he ▸ hypos)

private theorem le_max_endpoints {D : Domain1D} (C : EllipticSide D)
    {f : ℝ → ℝ} (F : SpaceJet2On D f)
    (hres : ∀ x ∈ D.interior, C.residual x (f x) (F.fx x) (F.fxx x) < 0) :
    ∀ x ∈ D.closed, f x ≤ max 0 (max (f D.a) (f D.b)) := by
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr D.hab.le) F.continuousOn
  intro x hx
  apply (hm hx).trans
  by_contra! h
  have ha : f D.a < f z := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt h)
  have hb : f D.b < f z := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt h)
  have hz' : z ∈ D.interior :=
    ⟨lt_of_le_of_ne hz.1 (fun he => ha.ne (congrArg f he)),
      lt_of_le_of_ne hz.2 (fun he => hb.ne (congrArg f he.symm))⟩
  obtain ⟨hfx, hfxx⟩ := jet_at_interior_max F hz' hm
  have hdiff := mul_nonneg (neg_nonneg.mpr hfxx) C.diffusion_pos.le
  have hreact := mul_nonneg (C.reaction_nonneg z hz') ((le_max_left _ _).trans_lt h).le
  have hr := hres z hz'
  rw [EllipticSide.residual, hfx, mul_zero, sub_zero] at hr
  linarith only [hr, hdiff, hreact]

private theorem strict_comparison {L R : Domain1D} (P : Problem L R) (w : Profile L R)
    (ha : w.left L.a ≤ 0) (hb : w.right R.b ≤ 0)
    (hL : ∀ x ∈ L.interior, P.left.residual x (w.left x) (w.jetL.fx x) (w.jetL.fxx x) < 0)
    (hR : ∀ x ∈ R.interior, P.right.residual x (w.right x) (w.jetR.fx x) (w.jetR.fxx x) < 0)
    (hj : 0 < P.fluxJump w) :
    (∀ x ∈ L.closed, w.left x ≤ 0) ∧ (∀ x ∈ R.closed, w.right x ≤ 0) := by
  have boundL : ∀ x ∈ L.closed, w.left x ≤ max 0 (w.left L.b) := by
    intro x hx
    have h := le_max_endpoints P.left w.jetL hL x hx
    rwa [← max_assoc, max_eq_left ha] at h
  have boundR : ∀ x ∈ R.closed, w.right x ≤ max 0 (w.right R.a) := by
    intro x hx
    have h := le_max_endpoints P.right w.jetR hR x hx
    rwa [max_comm (w.right R.a) (w.right R.b), ← max_assoc, max_eq_left hb] at h
  have htrace : w.left L.b ≤ 0 := by
    by_contra! hpos
    have hposR : 0 < w.right R.a := w.match_value ▸ hpos
    have hmaxL : IsMaxOn w.left L.closed L.b := by
      intro x hx
      exact (boundL x hx).trans (max_eq_right hpos.le).le
    have hmaxR : IsMaxOn w.right R.closed R.a := by
      intro x hx
      exact (boundR x hx).trans (max_eq_right hposR.le).le
    have hl := mul_nonneg P.weightL_pos.le (right_deriv_nonneg_at_max w.jetL hmaxL)
    have hr := mul_nonpos_of_nonneg_of_nonpos P.weightR_pos.le (left_deriv_nonpos_at_max w.jetR hmaxR)
    exact (not_lt_of_ge (sub_nonpos.mpr (hr.trans hl))) hj
  simpa [← w.match_value, max_eq_left htrace] using And.intro boundL boundR

private theorem exists_rate {D : Domain1D} (C : EllipticSide D) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ D.interior, |C.drift x| < C.diffusion * γ := by
  obtain ⟨A, hA⟩ := C.drift_bounded
  obtain ⟨x, hax, hxb⟩ := exists_between D.hab
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA x ⟨hax, hxb⟩)
  have hγ : 0 < A / C.diffusion + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg hA₀ C.diffusion_pos.le) zero_lt_one
  refine ⟨A / C.diffusion + 1, hγ, fun y hy => (hA y hy).trans_lt ?_⟩
  rw [mul_add, mul_div_cancel₀ _ C.diffusion_pos.ne', mul_one]
  linarith only [C.diffusion_pos]

-- The signed rate is negative on the left and positive on the right.
private def wall (s d m x : ℝ) : ℝ := 2 + Real.exp (m * (d - s)) - Real.exp (m * (x - s))

private theorem wall_hasDerivAt (s d m x : ℝ) :
    HasDerivAt (wall s d m) (-m * Real.exp (m * (x - s))) x := by
  have he := ((hasDerivAt_id x).sub_const s).const_mul m |>.exp
  unfold wall
  simpa [neg_mul, mul_comm, id] using he.const_sub (2 + Real.exp (m * (d - s)))

private def wallJet (D : Domain1D) (s d m : ℝ) : SpaceJet2On D (wall s d m) where
  fx x := -m * Real.exp (m * (x - s))
  fxx x := -m * (m * Real.exp (m * (x - s)))
  interior_deriv x _ := by
    refine ⟨wall_hasDerivAt s d m x, ?_⟩
    have he := ((hasDerivAt_id x).sub_const s).const_mul m |>.exp |>.const_mul (-m)
    simpa [mul_comm m, id] using he
  left_deriv := (wall_hasDerivAt s d m D.a).hasDerivWithinAt
  right_deriv := (wall_hasDerivAt s d m D.b).hasDerivWithinAt

private theorem wall_pos {s d m x : ℝ} (h : m * (x - s) ≤ 0) : 0 < wall s d m x := by
  have he : Real.exp (m * (x - s)) ≤ 1 := Real.exp_le_one_iff.mpr h
  unfold wall
  linarith only [he, Real.exp_pos (m * (d - s))]

private theorem wall_residual_pos {D : Domain1D} (C : EllipticSide D) {s d m x : ℝ}
    (hx : x ∈ D.interior) (hm : 0 < |m|) (hdom : |C.drift x| < C.diffusion * |m|)
    (hw : 0 < wall s d m x) :
    0 < C.residual x (wall s d m x) ((wallJet D s d m).fx x) ((wallJet D s d m).fxx x) := by
  have hbound := mul_lt_mul_of_pos_right hdom hm
  rw [← abs_mul, mul_assoc, abs_mul_abs_self] at hbound
  have hco : 0 < C.diffusion * m * m + C.drift x * m := by
    linarith only [hbound, neg_abs_le (C.drift x * m)]
  have hdiff := mul_pos hco (Real.exp_pos (m * (x - s)))
  have hreact := mul_nonneg (C.reaction_nonneg x hx) hw.le
  change 0 < -C.diffusion * (-m * (m * Real.exp (m * (x - s)))) -
    C.drift x * (-m * Real.exp (m * (x - s))) + C.reaction x * wall s d m x
  linarith only [hdiff, hreact]

private def perturbJet {D : Domain1D} {u v ψ : ℝ → ℝ} (U : SpaceJet2On D u)
    (V : SpaceJet2On D v) (W : SpaceJet2On D ψ) (δ : ℝ) :
    SpaceJet2On D (fun x => u x - v x - δ * ψ x) where
  fx x := U.fx x - V.fx x - δ * W.fx x
  fxx x := U.fxx x - V.fxx x - δ * W.fxx x
  interior_deriv x hx :=
    ⟨((U.interior_deriv x hx).1.sub (V.interior_deriv x hx).1).sub
      ((W.interior_deriv x hx).1.const_mul δ),
      ((U.interior_deriv x hx).2.sub (V.interior_deriv x hx).2).sub
      ((W.interior_deriv x hx).2.const_mul δ)⟩
  left_deriv := (U.left_deriv.sub V.left_deriv).sub (W.left_deriv.const_mul δ)
  right_deriv := (U.right_deriv.sub V.right_deriv).sub (W.right_deriv.const_mul δ)

private def perturb {L R : Domain1D} (u v ψ : Profile L R) (δ : ℝ) : Profile L R where
  left x := u.left x - v.left x - δ * ψ.left x
  right x := u.right x - v.right x - δ * ψ.right x
  jetL := perturbJet u.jetL v.jetL ψ.jetL δ
  jetR := perturbJet u.jetR v.jetR ψ.jetR δ
  match_value := by rw [u.match_value, v.match_value, ψ.match_value]

private theorem perturb_residual_neg {D : Domain1D} (C : EllipticSide D) {u v ψ : ℝ → ℝ}
    (U : SpaceJet2On D u) (V : SpaceJet2On D v) (W : SpaceJet2On D ψ) {x δ : ℝ}
    (hδ : 0 < δ) (h : C.residual x (u x) (U.fx x) (U.fxx x) ≤ C.residual x (v x) (V.fx x) (V.fxx x))
    (hw : 0 < C.residual x (ψ x) (W.fx x) (W.fxx x)) :
    C.residual x (u x - v x - δ * ψ x) ((perturbJet U V W δ).fx x) ((perturbJet U V W δ).fxx x) < 0 := by
  have hmul := mul_pos hδ hw
  simp only [EllipticSide.residual, perturbJet] at h hmul ⊢
  linarith only [h, hmul]

private theorem le_of_perturb_nonpos {u v ψ : ℝ} (hψ : 0 < ψ)
    (h : ∀ δ > 0, u - v - δ * ψ ≤ 0) : u ≤ v := by
  by_contra! hlt
  have hδ : 0 < (u - v) / (2 * ψ) := div_pos (sub_pos.mpr hlt) (by positivity)
  have hh := h _ hδ
  rw [div_mul_eq_mul_div, mul_comm 2 ψ, ← div_div, mul_div_cancel_right₀ _ hψ.ne'] at hh
  linarith only [hh, hlt]

/-- Weak flux comparison on the two closed intervals. The exponential perturbation is
constructed from the drift bounds and the positive diffusivities inside the proof. -/
theorem comparison {L R : Domain1D} {P : Problem L R} {u v : Profile L R}
    (h : ComparisonLE P u v) :
    (∀ x ∈ L.closed, u.left x ≤ v.left x) ∧ (∀ x ∈ R.closed, u.right x ≤ v.right x) := by
  obtain ⟨γL, hγL, hdomL⟩ := exists_rate P.left
  obtain ⟨γR, hγR, hdomR⟩ := exists_rate P.right
  let ψ : Profile L R :=
    { left := wall L.a L.b (-γL)
      right := wall R.b R.a γR
      jetL := wallJet L L.a L.b (-γL)
      jetR := wallJet R R.b R.a γR
      match_value := by simp [wall] }
  have hψL : ∀ x ∈ L.closed, 0 < ψ.left x := fun x hx =>
    wall_pos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγL.le) (sub_nonneg.mpr hx.1))
  have hψR : ∀ x ∈ R.closed, 0 < ψ.right x := fun x hx =>
    wall_pos (mul_nonpos_of_nonneg_of_nonpos hγR.le (sub_nonpos.mpr hx.2))
  have hrL : ∀ x ∈ L.interior, 0 < P.left.residual x (ψ.left x) (ψ.jetL.fx x) (ψ.jetL.fxx x) := by
    intro x hx
    apply wall_residual_pos P.left hx _ _ (hψL x (Ioo_subset_Icc_self hx))
    · simpa [abs_of_pos hγL] using hγL
    · simpa [abs_of_pos hγL] using hdomL x hx
  have hrR : ∀ x ∈ R.interior, 0 < P.right.residual x (ψ.right x) (ψ.jetR.fx x) (ψ.jetR.fxx x) := by
    intro x hx
    apply wall_residual_pos P.right hx _ _ (hψR x (Ioo_subset_Icc_self hx))
    · simpa [abs_of_pos hγR] using hγR
    · simpa [abs_of_pos hγR] using hdomR x hx
  have hflux : P.fluxJump ψ < 0 := by
    have hL : 0 < ψ.jetL.fx L.b := by
      change 0 < -(-γL) * Real.exp (-γL * (L.b - L.a))
      rw [neg_neg]
      positivity
    have hR : ψ.jetR.fx R.a < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hγR) (Real.exp_pos _)
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg P.weightR_pos hR).trans
      (mul_pos P.weightL_pos hL))
  have hw (δ : ℝ) (hδ : 0 < δ) :
      (∀ x ∈ L.closed, (perturb u v ψ δ).left x ≤ 0) ∧
        (∀ x ∈ R.closed, (perturb u v ψ δ).right x ≤ 0) := by
    have ha := mul_pos hδ (hψL L.a ⟨le_rfl, L.hab.le⟩)
    have hb := mul_pos hδ (hψR R.b ⟨R.hab.le, le_rfl⟩)
    have hj := mul_neg_of_pos_of_neg hδ hflux
    apply strict_comparison P (perturb u v ψ δ)
    · change u.left L.a - v.left L.a - δ * ψ.left L.a ≤ 0
      linarith only [h.outerL, ha]
    · change u.right R.b - v.right R.b - δ * ψ.right R.b ≤ 0
      linarith only [h.outerR, hb]
    · exact fun x hx => perturb_residual_neg P.left u.jetL v.jetL ψ.jetL hδ (h.residualL x hx) (hrL x hx)
    · exact fun x hx => perturb_residual_neg P.right u.jetR v.jetR ψ.jetR hδ (h.residualR x hx) (hrR x hx)
    · have hJ := h.flux
      simp only [Problem.fluxJump, perturb, perturbJet] at hj hJ ⊢
      linarith only [hj, hJ]
  exact ⟨fun x hx => le_of_perturb_nonpos (hψL x hx) (fun δ hδ => (hw δ hδ).1 x hx),
    fun x hx => le_of_perturb_nonpos (hψR x hx) (fun δ hδ => (hw δ hδ).2 x hx)⟩

/-- Squeeze a profile between lower and upper barriers on both closed sides. -/
theorem squeeze {L R : Domain1D} {P : Problem L R} {α u β : Profile L R}
    (hα : ComparisonLE P α u) (hβ : ComparisonLE P u β) :
    (∀ x ∈ L.closed, α.left x ≤ u.left x ∧ u.left x ≤ β.left x) ∧
      (∀ x ∈ R.closed, α.right x ≤ u.right x ∧ u.right x ≤ β.right x) := by
  obtain ⟨lowerL, lowerR⟩ := comparison hα
  obtain ⟨upperL, upperR⟩ := comparison hβ
  exact ⟨fun x hx => ⟨lowerL x hx, upperL x hx⟩, fun x hx => ⟨lowerR x hx, upperR x hx⟩⟩

end

end M7a1D.Transmission
