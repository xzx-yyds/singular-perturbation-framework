/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.TwoDim.Core

/-! # Classical comparison in product and tubular coordinates -/

set_option autoImplicit false

namespace M6a2D

open Set Function Filter
open scoped Topology

noncomputable section

private theorem leftSlope {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hm : IsMinOn f (Icc a b) a) (hd : HasDerivWithinAt f d (Icc a b) a) : 0 ≤ d := by
  have hcone : b - a ∈ posTangentConeAt (Icc a b) a :=
    sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hab.le ▸ Subset.rfl)
  have h := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hcone
  change 0 ≤ (b - a) * d at h
  exact nonneg_of_mul_nonneg_right h (sub_pos.mpr hab)

private theorem rightSlope {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hm : IsMinOn f (Icc a b) b) (hd : HasDerivWithinAt f d (Icc a b) b) : d ≤ 0 := by
  have hcone : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hab.le])
  have h := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hcone
  change 0 ≤ (a - b) * d at h
  exact nonpos_of_mul_nonneg_right h (sub_neg.mpr hab)

private theorem minSigns {f d : ℝ → ℝ} {x dd : ℝ} (hm : IsLocalMin f x)
    (hx : HasDerivAt f (d x) x) (hnear : ∀ᶠ z in 𝓝 x, HasDerivAt f (d z) z)
    (hdd : HasDerivAt d dd x) : d x = 0 ∧ 0 ≤ dd := by
  have hz := hm.hasDerivAt_eq_zero hx
  refine ⟨hz, le_of_not_gt fun hneg => ?_⟩
  have he : deriv f =ᶠ[𝓝 x] d := hnear.mono fun _ h => h.deriv
  have hder : deriv (deriv f) x = dd := (hdd.congr_of_eventuallyEq he).deriv
  have hn := deriv_neg_right_of_sign_deriv
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg (hder ▸ hneg) (hx.deriv ▸ hz)))
  have hev : ∀ᶠ z in 𝓝[>] x, HasDerivAt f (d z) z ∧ f x ≤ f z ∧ deriv f z < 0 :=
    (hnear.filter_mono nhdsWithin_le_nhds).and ((hm.filter_mono nhdsWithin_le_nhds).and hn)
  obtain ⟨b, hxb, H⟩ := (nhdsGT_basis x).eventually_iff.mp hev
  let y := (x + b) / 2
  have hxy : x < y := by dsimp [y]; linarith
  have hyb : y < b := by dsimp [y]; linarith
  have hc : ContinuousOn f (Icc x y) := by
    intro z h
    rcases h.1.eq_or_lt with heq | hlt
    · subst z; exact hx.continuousAt.continuousWithinAt
    · exact (H ⟨hlt, h.2.trans_lt hyb⟩).1.continuousAt.continuousWithinAt
  obtain ⟨z, hz', hsl⟩ := exists_deriv_eq_slope f hxy hc
    (fun z hz' => (H ⟨hz'.1, hz'.2.trans hyb⟩).1.differentiableAt.differentiableWithinAt)
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (H ⟨hxy, hyb⟩).2.1) (sub_pos.mpr hxy).le))
    (hsl ▸ (H ⟨hz'.1, hz'.2.trans hyb⟩).2.2)

private theorem closedCases {D : M7a1D.Domain1D} {x : ℝ} (hx : x ∈ D.closed) :
    x = D.a ∨ x = D.b ∨ x ∈ D.interior := by
  change D.a ≤ x ∧ x ≤ D.b at hx
  change x = D.a ∨ x = D.b ∨ (D.a < x ∧ x < D.b)
  rcases hx.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases hx.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨h, h'⟩)

private theorem periodic_mod {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Periodic f L) (x : ℝ) :
    f (toIcoMod hL 0 x) = f x := by
  conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul hL 0 x]
  exact (hf.zsmul (toIcoDiv hL 0 x) _).symm

private theorem periodic_min {X : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hX : IsCompact X) (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (X ×ˢ univ))
    (hp : ∀ x ∈ X, Periodic (f x) L) {x y : ℝ} (hx : x ∈ X) (hn : f x y < 0) :
    ∃ a ∈ X, ∃ b, f a b < 0 ∧ ∀ z ∈ X, ∀ w, f a b ≤ f z w := by
  let K := X ×ˢ Icc 0 L
  have hsub : K ⊆ X ×ˢ (univ : Set ℝ) := prod_mono_right (subset_univ _)
  have hm (r : ℝ) : toIcoMod hL 0 r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL r)
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := (hX.prod isCompact_Icc).exists_isMinOn
    (show K.Nonempty from ⟨(x, toIcoMod hL 0 y), hx, hm y⟩) (hf.mono hsub)
  have hle (z : ℝ) (hz : z ∈ X) (w : ℝ) : f a b ≤ f z w := by
    rw [← periodic_mod hL (hp z hz) w]
    exact @hmin (z, toIcoMod hL 0 w) ⟨hz, hm w⟩
  exact ⟨a, hab.1, b, (hle x hx y).trans_lt hn, hle⟩

private theorem periodic_product_min_exists {X I : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hX : IsCompact X) (hI : IsCompact I)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (X ×ˢ (univ ×ˢ I)))
    (hp : ∀ x ∈ X, ∀ t ∈ I, Periodic (fun y => f x y t) L)
    {x t : ℝ} (hx : x ∈ X) (ht : t ∈ I) :
    ∃ a ∈ X, ∃ b c, c ∈ I ∧ ∀ z ∈ X, ∀ w τ, τ ∈ I → f a b c ≤ f z w τ := by
  let K := X ×ˢ (Icc 0 L ×ˢ I)
  have hsub : K ⊆ X ×ˢ ((univ : Set ℝ) ×ˢ I) :=
    prod_mono_right (prod_mono_left (subset_univ _))
  have hm (r : ℝ) : toIcoMod hL 0 r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL r)
  obtain ⟨⟨a, b, c⟩, hab, hmin⟩ := (hX.prod (isCompact_Icc.prod hI)).exists_isMinOn
    (show K.Nonempty from ⟨(x, 0, t), hx, ⟨le_rfl, hL.le⟩, ht⟩) (hf.mono hsub)
  have hle (z : ℝ) (hz : z ∈ X) (w τ : ℝ) (hτ : τ ∈ I) : f a b c ≤ f z w τ := by
    rw [← periodic_mod hL (hp z hz τ hτ) w]
    exact @hmin (z, toIcoMod hL 0 w, τ) ⟨hz, hm w, hτ⟩
  exact ⟨a, hab.1, b, c, hab.2.2, hle⟩

private theorem double_periodic_min {X : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hX : IsCompact X)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (X ×ˢ univ))
    (hy : ∀ x ∈ X, ∀ t, Periodic (fun y => f x y t) L)
    (ht : ∀ x ∈ X, ∀ y, Periodic (f x y) T) {x y t : ℝ} (hx : x ∈ X) (hn : f x y t < 0) :
    ∃ a ∈ X, ∃ b c, f a b c < 0 ∧ ∀ z ∈ X, ∀ w τ, f a b c ≤ f z w τ := by
  have hm (r : ℝ) : toIcoMod hT 0 r ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' hT r)
  obtain ⟨a, ha, b, c, _, hmin⟩ := periodic_product_min_exists hL hX isCompact_Icc
    (hf.mono (prod_mono_right (subset_univ _))) (fun z hz τ _ => hy z hz τ) hx (hm t)
  have hneg := (hmin x hx y _ (hm t)).trans_lt
    (show f x y (toIcoMod hT 0 t) < 0 by rwa [periodic_mod hT (ht x hx y)])
  refine ⟨a, ha, b, c, hneg, fun z hz w τ => ?_⟩
  rw [← periodic_mod hT (ht z hz w) τ]
  exact hmin z hz w _ (hm τ)

private def InteriorJet2D.subJet {Ω : Set (ℝ × ℝ)} {u v : ℝ → ℝ → ℝ}
    (V : InteriorJet2D Ω v) (U : InteriorJet2D Ω u) : InteriorJet2D Ω (fun x y => v x y - u x y) where
  ux x y := V.ux x y - U.ux x y
  uxx x y := V.uxx x y - U.uxx x y
  uy x y := V.uy x y - U.uy x y
  uyy x y := V.uyy x y - U.uyy x y
  dx x y h := (V.dx x y h).sub (U.dx x y h)
  dxx x y h := (V.dxx x y h).sub (U.dxx x y h)
  dy x y h := (V.dy x y h).sub (U.dy x y h)
  dyy x y h := (V.dyy x y h).sub (U.dyy x y h)

private theorem spatialSigns {X Y : Set ℝ} {w : ℝ → ℝ → ℝ}
    (J : InteriorJet2D (X ×ˢ Y) w) {x y : ℝ} (hx : X ∈ 𝓝 x) (hy : Y ∈ 𝓝 y)
    (hminX : IsLocalMin (fun z => w z y) x) (hminY : IsLocalMin (w x) y) :
    J.ux x y = 0 ∧ 0 ≤ J.uxx x y ∧ J.uy x y = 0 ∧ 0 ≤ J.uyy x y := by
  have hxy : (x,y) ∈ X ×ˢ Y := ⟨mem_of_mem_nhds hx, mem_of_mem_nhds hy⟩
  have h₁ := minSigns hminX (J.dx x y hxy) (mem_of_superset hx fun z hz => J.dx z y ⟨hz,hxy.2⟩)
    (J.dxx x y hxy)
  have h₂ := minSigns hminY (J.dy x y hxy) (mem_of_superset hy fun z hz => J.dy x z ⟨hxy.1,hz⟩)
    (J.dyy x y hxy)
  exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

private theorem boundaryMinus {B : BoundaryOp2D} (hB : B.IsStrictRobinOrDirichlet)
    {v u vn un y t : ℝ} (h : B.evalMinus u un y t ≤ B.evalMinus v vn y t)
    (hn : v - u < 0) (hd : 0 ≤ vn - un) : False := by
  have h₁ := mul_neg_of_pos_of_neg hB.1 hn
  have h₂ := mul_nonneg hB.2 hd
  change B.alpha * u - B.beta * un - B.g y t ≤ B.alpha * v - B.beta * vn - B.g y t at h
  rw [mul_sub] at h₁ h₂
  linarith only [h, h₁, h₂]

private theorem boundaryPlus {B : BoundaryOp2D} (hB : B.IsStrictRobinOrDirichlet)
    {v u vn un y t : ℝ} (h : B.evalPlus u un y t ≤ B.evalPlus v vn y t)
    (hn : v - u < 0) (hd : vn - un ≤ 0) : False := by
  have h₁ := mul_neg_of_pos_of_neg hB.1 hn
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hB.2 hd
  change B.alpha * u + B.beta * un - B.g y t ≤ B.alpha * v + B.beta * vn - B.g y t at h
  rw [mul_sub] at h₁ h₂
  linarith only [h, h₁, h₂]

private theorem ellipticInterior {X Y : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (P : Elliptic2DProblem (X ×ˢ Y)) (U : InteriorJet2D (X ×ˢ Y) u) (V : InteriorJet2D (X ×ˢ Y) v)
    {x y : ℝ} (hx : X ∈ 𝓝 x) (hy : Y ∈ 𝓝 y) (hminX : IsLocalMin (fun z => v z y - u z y) x)
    (hminY : IsLocalMin (fun z => v x z - u x z) y)
    (hres : P.residualOn U x y ≤ P.residualOn V x y)
    (hreact : P.reaction x y (v x y) < P.reaction x y (u x y)) : False := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := spatialSigns (V.subJet U) hx hy hminX hminY
  have hxy : (x,y) ∈ X ×ˢ Y := ⟨mem_of_mem_nhds hx, mem_of_mem_nhds hy⟩
  dsimp only [InteriorJet2D.subJet] at h₁ h₂ h₃ h₄
  have a₁ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha11_pos x y hxy).le) h₂
  have a₂ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha22_pos x y hxy).le) h₄
  unfold Elliptic2DProblem.residualOn Elliptic2DProblem.ellipticResidual at hres
  rw [sub_eq_zero.mp h₁, sub_eq_zero.mp h₃] at hres
  linarith only [a₁, a₂, hres, hreact,
    show -P.a11 x y * (V.uxx x y - U.uxx x y) = -P.a11 x y * V.uxx x y - (-P.a11 x y * U.uxx x y) by ring,
    show -P.a22 x y * (V.uyy x y - U.uyy x y) = -P.a22 x y * V.uyy x y - (-P.a22 x y * U.uyy x y) by ring]

private theorem parabolicInterior {X Y : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (P : Parabolic2DProblem (X ×ˢ Y)) (U : InteriorJet2D (X ×ˢ Y) u) (V : InteriorJet2D (X ×ˢ Y) v)
    {x y t ut vt : ℝ} (hx : X ∈ 𝓝 x) (hy : Y ∈ 𝓝 y)
    (hminX : IsLocalMin (fun z => v z y - u z y) x) (hminY : IsLocalMin (fun z => v x z - u x z) y)
    (hres : P.residualOn U x y t ut ≤ P.residualOn V x y t vt)
    (ht : vt ≤ ut) (hreact : P.reaction x y t (v x y) < P.reaction x y t (u x y)) : False := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := spatialSigns (V.subJet U) hx hy hminX hminY
  have hxy : (x,y) ∈ X ×ˢ Y := ⟨mem_of_mem_nhds hx, mem_of_mem_nhds hy⟩
  dsimp only [InteriorJet2D.subJet] at h₁ h₂ h₃ h₄
  have a₁ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha11_pos x y hxy).le) h₂
  have a₂ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha22_pos x y hxy).le) h₄
  unfold Parabolic2DProblem.residualOn Parabolic2DProblem.parabolicResidual at hres
  rw [sub_eq_zero.mp h₁, sub_eq_zero.mp h₃] at hres
  linarith only [a₁, a₂, hres, ht, hreact,
    show -P.a11 x y * (V.uxx x y - U.uxx x y) = -P.a11 x y * V.uxx x y - (-P.a11 x y * U.uxx x y) by ring,
    show -P.a22 x y * (V.uyy x y - U.uyy x y) = -P.a22 x y * V.uyy x y - (-P.a22 x y * U.uyy x y) by ring]

structure RectEllipticOrder {R : Rect2D} (P : Elliptic2DProblem R.interior)
    (Bl Br Bb Bt : BoundaryOp2D) {u v : ℝ → ℝ → ℝ}
    (U : RectEllipticJet2D R u) (V : RectEllipticJet2D R v) : Prop where
  residual : ∀ x ∈ R.domX.interior, ∀ y ∈ R.domY.interior,
    P.residualOn U.toInteriorJet2D x y ≤ P.residualOn V.toInteriorJet2D x y
  left : ∀ y ∈ R.domY.closed,
    Bl.evalMinus (u R.domX.a y) (U.ux R.domX.a y) y 0 ≤ Bl.evalMinus (v R.domX.a y) (V.ux R.domX.a y) y 0
  right : ∀ y ∈ R.domY.closed,
    Br.evalPlus (u R.domX.b y) (U.ux R.domX.b y) y 0 ≤ Br.evalPlus (v R.domX.b y) (V.ux R.domX.b y) y 0
  bottom : ∀ x ∈ R.domX.closed,
    Bb.evalMinus (u x R.domY.a) (U.uy x R.domY.a) x 0 ≤ Bb.evalMinus (v x R.domY.a) (V.uy x R.domY.a) x 0
  top : ∀ x ∈ R.domX.closed,
    Bt.evalPlus (u x R.domY.b) (U.uy x R.domY.b) x 0 ≤ Bt.evalPlus (v x R.domY.b) (V.uy x R.domY.b) x 0

theorem rect_elliptic_comparison {R : Rect2D} (P : Elliptic2DProblem R.interior)
    {Bl Br Bb Bt : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    (hb : Bb.IsStrictRobinOrDirichlet) (ht : Bt.IsStrictRobinOrDirichlet)
    {u v : ℝ → ℝ → ℝ} {U : RectEllipticJet2D R u} {V : RectEllipticJet2D R v}
    (ho : RectEllipticOrder P Bl Br Bb Bt U V)
    (hm : ∀ x ∈ R.domX.interior, ∀ y ∈ R.domY.interior, v x y < u x y →
      P.reaction x y (v x y) < P.reaction x y (u x y)) :
    ∀ x ∈ R.domX.closed, ∀ y ∈ R.domY.closed, u x y ≤ v x y := by
  intro x hx y hy
  by_contra! hbad
  obtain ⟨⟨a,b⟩, hab, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show R.closed.Nonempty from ⟨(x,y),hx,hy⟩) (V.continuousOn.sub U.continuousOn)
  have hneg : v a b - u a b < 0 := (hmin (show (x,y) ∈ R.closed from ⟨hx,hy⟩)).trans_lt (sub_neg.mpr hbad)
  have hmx : IsMinOn (fun z => v z b - u z b) R.domX.closed a :=
    fun z hz => @hmin (z,b) ⟨hz,hab.2⟩
  have hmy : IsMinOn (fun z => v a z - u a z) R.domY.closed b :=
    fun z hz => @hmin (a,z) ⟨hab.1,hz⟩
  have ha0 : a ∈ R.domX.closed := hab.1
  have hb0 : b ∈ R.domY.closed := hab.2
  rcases closedCases ha0 with h | h | ha
  · subst a
    exact boundaryMinus hl (ho.left b hab.2) hneg (leftSlope R.domX.hab hmx ((V.left b hab.2).sub (U.left b hab.2)))
  · subst a
    exact boundaryPlus hr (ho.right b hab.2) hneg (rightSlope R.domX.hab hmx ((V.right b hab.2).sub (U.right b hab.2)))
  rcases closedCases hb0 with h | h | hb'
  · subst b
    exact boundaryMinus hb (ho.bottom a hab.1) hneg (leftSlope R.domY.hab hmy ((V.bottom a hab.1).sub (U.bottom a hab.1)))
  · subst b
    exact boundaryPlus ht (ho.top a hab.1) hneg (rightSlope R.domY.hab hmy ((V.top a hab.1).sub (U.top a hab.1)))
  · exact ellipticInterior P U.toInteriorJet2D V.toInteriorJet2D (Ioo_mem_nhds ha.1 ha.2) (Ioo_mem_nhds hb'.1 hb'.2)
      ((hmx.of_subset Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds ha.1 ha.2))
      ((hmy.of_subset Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hb'.1 hb'.2))
      (ho.residual a ha b hb') (hm a ha b hb' (sub_neg.mp hneg))

structure StripEllipticOrder {S : Strip2D} (P : Elliptic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    {u v : ℝ → ℝ → ℝ} (U : StripEllipticJet2D S u) (V : StripEllipticJet2D S v) : Prop where
  residual : ∀ x ∈ S.domX.interior, ∀ y,
    P.residualOn U.toInteriorJet2D x y ≤ P.residualOn V.toInteriorJet2D x y
  left : ∀ y,
    Bl.evalMinus (u S.domX.a y) (U.ux S.domX.a y) y 0 ≤ Bl.evalMinus (v S.domX.a y) (V.ux S.domX.a y) y 0
  right : ∀ y,
    Br.evalPlus (u S.domX.b y) (U.ux S.domX.b y) y 0 ≤ Br.evalPlus (v S.domX.b y) (V.ux S.domX.b y) y 0

theorem strip_elliptic_comparison {S : Strip2D} (P : Elliptic2DProblem S.interior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {u v : ℝ → ℝ → ℝ} {U : StripEllipticJet2D S u} {V : StripEllipticJet2D S v}
    (ho : StripEllipticOrder P Bl Br U V)
    (hm : ∀ x ∈ S.domX.interior, ∀ y, v x y < u x y →
      P.reaction x y (v x y) < P.reaction x y (u x y)) :
    ∀ x ∈ S.domX.closed, ∀ y, u x y ≤ v x y := by
  intro x hx y
  by_contra! hn
  obtain ⟨a, ha, b, hneg, hmin⟩ := periodic_min S.hLy isCompact_Icc (V.continuousOn.sub U.continuousOn)
    (fun z hz => (V.periodicY z hz).sub (U.periodicY z hz)) hx (sub_neg.mpr hn)
  have hmx : IsMinOn (fun z => v z b - u z b) S.domX.closed a := fun z hz => hmin z hz b
  rcases closedCases ha with h | h | hi
  · subst a
    exact boundaryMinus hl (ho.left b) hneg (leftSlope S.domX.hab hmx ((V.left b).sub (U.left b)))
  · subst a
    exact boundaryPlus hr (ho.right b) hneg (rightSlope S.domX.hab hmx ((V.right b).sub (U.right b)))
  · exact ellipticInterior P U.toInteriorJet2D V.toInteriorJet2D (Ioo_mem_nhds hi.1 hi.2) univ_mem
      ((hmx.of_subset Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hi.1 hi.2))
      (Eventually.of_forall (hmin a ha)) (ho.residual a hi b) (hm a hi b (sub_neg.mp hneg))

structure StripPeriodicOrder {S : Strip2D} (P : Parabolic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    {T : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} (U : StripParabolicPeriodicJet2D S T u)
    (V : StripParabolicPeriodicJet2D S T v) : Prop where
  residual : ∀ x ∈ S.domX.interior, ∀ y t,
    P.residualOn (U.space t).toInteriorJet2D x y t (U.ut x y t) ≤
      P.residualOn (V.space t).toInteriorJet2D x y t (V.ut x y t)
  left : ∀ y t,
    Bl.evalMinus (u S.domX.a y t) ((U.space t).ux S.domX.a y) y t ≤
      Bl.evalMinus (v S.domX.a y t) ((V.space t).ux S.domX.a y) y t
  right : ∀ y t,
    Br.evalPlus (u S.domX.b y t) ((U.space t).ux S.domX.b y) y t ≤
      Br.evalPlus (v S.domX.b y t) ((V.space t).ux S.domX.b y) y t

theorem strip_parabolic_periodic_comparison {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {T : ℝ} (hT : 0 < T) {Bl Br : BoundaryOp2D}
    (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicPeriodicJet2D S T u} {V : StripParabolicPeriodicJet2D S T v}
    (ho : StripPeriodicOrder P Bl Br U V)
    (hm : ∀ x ∈ S.domX.interior, ∀ y t, v x y t < u x y t →
      P.reaction x y t (v x y t) < P.reaction x y t (u x y t)) :
    ∀ x ∈ S.domX.closed, ∀ y t, u x y t ≤ v x y t := by
  intro x hx y t
  by_contra! hn
  obtain ⟨a, ha, b, c, hneg, hmin⟩ := double_periodic_min S.hLy hT isCompact_Icc
    (V.continuousOn.sub U.continuousOn) (fun z hz τ => (V.periodicY z hz τ).sub (U.periodicY z hz τ))
    (fun z hz w => (V.periodicT z hz w).sub (U.periodicT z hz w)) hx (sub_neg.mpr hn)
  have hmx : IsMinOn (fun z => v z b c - u z b c) S.domX.closed a := fun z hz => hmin z hz b c
  rcases closedCases ha with h | h | hi
  · subst a
    exact boundaryMinus hl (ho.left b c) hneg (leftSlope S.domX.hab hmx (((V.space c).left b).sub ((U.space c).left b)))
  · subst a
    exact boundaryPlus hr (ho.right b c) hneg (rightSlope S.domX.hab hmx (((V.space c).right b).sub ((U.space c).right b)))
  · have hmt : IsLocalMin (fun τ => v a b τ - u a b τ) c := Eventually.of_forall (hmin a ha b)
    have ht := hmt.hasDerivAt_eq_zero ((V.dt a hi b c).sub (U.dt a hi b c))
    exact parabolicInterior P (U.space c).toInteriorJet2D (V.space c).toInteriorJet2D
      (Ioo_mem_nhds hi.1 hi.2) univ_mem ((hmx.of_subset Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hi.1 hi.2))
      (Eventually.of_forall (fun z => hmin a ha z c)) (ho.residual a hi b c) (sub_nonpos.mp ht.le)
      (hm a hi b c (sub_neg.mp hneg))

theorem rect_elliptic_enclosure {R : Rect2D} (P : Elliptic2DProblem R.interior)
    {Bl Br Bb Bt : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet) (hb : Bb.IsStrictRobinOrDirichlet) (ht : Bt.IsStrictRobinOrDirichlet)
    {l u h : ℝ → ℝ → ℝ} {L : RectEllipticJet2D R l} {U : RectEllipticJet2D R u} {H : RectEllipticJet2D R h}
    (h₁ : RectEllipticOrder P Bl Br Bb Bt L U) (h₂ : RectEllipticOrder P Bl Br Bb Bt U H)
    (hm : ∀ x ∈ R.domX.interior, ∀ y ∈ R.domY.interior, StrictMono (P.reaction x y)) :
    ∀ x ∈ R.domX.closed, ∀ y ∈ R.domY.closed, l x y ≤ u x y ∧ u x y ≤ h x y :=
  fun x hx y hy => ⟨rect_elliptic_comparison P hl hr hb ht h₁ (fun a ha b hb' h => hm a ha b hb' h) x hx y hy,
    rect_elliptic_comparison P hl hr hb ht h₂ (fun a ha b hb' h => hm a ha b hb' h) x hx y hy⟩

theorem rect_elliptic_uniqueness {R : Rect2D} (P : Elliptic2DProblem R.interior)
    {Bl Br Bb Bt : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet) (hb : Bb.IsStrictRobinOrDirichlet) (ht : Bt.IsStrictRobinOrDirichlet)
    {u v : ℝ → ℝ → ℝ} {U : RectEllipticJet2D R u} {V : RectEllipticJet2D R v}
    (h₁ : RectEllipticOrder P Bl Br Bb Bt U V) (h₂ : RectEllipticOrder P Bl Br Bb Bt V U)
    (hm : ∀ x ∈ R.domX.interior, ∀ y ∈ R.domY.interior, StrictMono (P.reaction x y)) :
    ∀ x ∈ R.domX.closed, ∀ y ∈ R.domY.closed, u x y = v x y :=
  fun x hx y hy => le_antisymm
    (rect_elliptic_comparison P hl hr hb ht h₁ (fun a ha b hb' h => hm a ha b hb' h) x hx y hy)
    (rect_elliptic_comparison P hl hr hb ht h₂ (fun a ha b hb' h => hm a ha b hb' h) x hx y hy)

theorem strip_elliptic_enclosure {S : Strip2D} (P : Elliptic2DProblem S.interior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {l u h : ℝ → ℝ → ℝ} {L : StripEllipticJet2D S l} {U : StripEllipticJet2D S u} {H : StripEllipticJet2D S h}
    (h₁ : StripEllipticOrder P Bl Br L U) (h₂ : StripEllipticOrder P Bl Br U H)
    (hm : ∀ x ∈ S.domX.interior, ∀ y, StrictMono (P.reaction x y)) :
    ∀ x ∈ S.domX.closed, ∀ y, l x y ≤ u x y ∧ u x y ≤ h x y :=
  fun x hx y => ⟨strip_elliptic_comparison P hl hr h₁ (fun a ha b h => hm a ha b h) x hx y,
    strip_elliptic_comparison P hl hr h₂ (fun a ha b h => hm a ha b h) x hx y⟩

theorem strip_elliptic_uniqueness {S : Strip2D} (P : Elliptic2DProblem S.interior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {u v : ℝ → ℝ → ℝ} {U : StripEllipticJet2D S u} {V : StripEllipticJet2D S v}
    (h₁ : StripEllipticOrder P Bl Br U V) (h₂ : StripEllipticOrder P Bl Br V U)
    (hm : ∀ x ∈ S.domX.interior, ∀ y, StrictMono (P.reaction x y)) :
    ∀ x ∈ S.domX.closed, ∀ y, u x y = v x y :=
  fun x hx y => le_antisymm (strip_elliptic_comparison P hl hr h₁ (fun a ha b h => hm a ha b h) x hx y)
    (strip_elliptic_comparison P hl hr h₂ (fun a ha b h => hm a ha b h) x hx y)

theorem strip_parabolic_periodic_enclosure {S : Strip2D} (P : Parabolic2DProblem S.interior) {T : ℝ} (hT : 0 < T)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {l u h : ℝ → ℝ → ℝ → ℝ} {L : StripParabolicPeriodicJet2D S T l} {U : StripParabolicPeriodicJet2D S T u} {H : StripParabolicPeriodicJet2D S T h}
    (h₁ : StripPeriodicOrder P Bl Br L U) (h₂ : StripPeriodicOrder P Bl Br U H)
    (hm : ∀ x ∈ S.domX.interior, ∀ y t, StrictMono (P.reaction x y t)) :
    ∀ x ∈ S.domX.closed, ∀ y t, l x y t ≤ u x y t ∧ u x y t ≤ h x y t :=
  fun x hx y t => ⟨strip_parabolic_periodic_comparison P hT hl hr h₁ (fun a ha b τ h => hm a ha b τ h) x hx y t,
    strip_parabolic_periodic_comparison P hT hl hr h₂ (fun a ha b τ h => hm a ha b τ h) x hx y t⟩

theorem strip_parabolic_periodic_uniqueness {S : Strip2D} (P : Parabolic2DProblem S.interior) {T : ℝ} (hT : 0 < T)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicPeriodicJet2D S T u} {V : StripParabolicPeriodicJet2D S T v}
    (h₁ : StripPeriodicOrder P Bl Br U V) (h₂ : StripPeriodicOrder P Bl Br V U)
    (hm : ∀ x ∈ S.domX.interior, ∀ y t, StrictMono (P.reaction x y t)) :
    ∀ x ∈ S.domX.closed, ∀ y t, u x y t = v x y t :=
  fun x hx y t => le_antisymm
    (strip_parabolic_periodic_comparison P hT hl hr h₁ (fun a ha b τ h => hm a ha b τ h) x hx y t)
    (strip_parabolic_periodic_comparison P hT hl hr h₂ (fun a ha b τ h => hm a ha b τ h) x hx y t)

structure TubularEllipticOrder {Γ : ClosedCurve2D}
    (Pm : Elliptic2DProblem Γ.minusInterior) (Pp : Elliptic2DProblem Γ.plusInterior)
    (Bl Br : BoundaryOp2D) {u v : ℝ → ℝ → ℝ}
    (U : TwoRegionTubularEllipticJet2D Γ u) (V : TwoRegionTubularEllipticJet2D Γ v) : Prop where
  minus : ∀ s r, (s,r) ∈ Γ.minusInterior → Pm.residualOn U.minus s r ≤ Pm.residualOn V.minus s r
  plus : ∀ s r, (s,r) ∈ Γ.plusInterior → Pp.residualOn U.plus s r ≤ Pp.residualOn V.plus s r
  left : ∀ s, Bl.evalMinus (u s (-Γ.r0)) (U.urLeft s) s 0 ≤ Bl.evalMinus (v s (-Γ.r0)) (V.urLeft s) s 0
  right : ∀ s, Br.evalPlus (u s Γ.r0) (U.urRight s) s 0 ≤ Br.evalPlus (v s Γ.r0) (V.urRight s) s 0

private theorem tubularCases {Γ : ClosedCurve2D} {r : ℝ} (hr : r ∈ Γ.domR.closed) :
    r = -Γ.r0 ∨ r = Γ.r0 ∨ r = 0 ∨ r ∈ Ioo (-Γ.r0) 0 ∨ r ∈ Ioo 0 Γ.r0 := by
  rcases closedCases hr with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  rcases lt_trichotomy r 0 with hn | hz | hp
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, hn⟩)))
  · exact Or.inr (Or.inr (Or.inl hz))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, h.2⟩)))

private theorem tubularMinSigns {Γ : ClosedCurve2D} {w : ℝ → ℝ} {dm dp : ℝ}
    (hmin : IsMinOn w Γ.domR.closed 0) (hm : HasDerivWithinAt w dm (Iic 0) 0)
    (hp : HasDerivWithinAt w dp (Ici 0) 0) : dm ≤ 0 ∧ 0 ≤ dp := by
  have hsubm : Icc (-Γ.r0) 0 ⊆ Γ.domR.closed := fun _ h => ⟨h.1, h.2.trans Γ.hr0.le⟩
  have hsubp : Icc 0 Γ.r0 ⊆ Γ.domR.closed := fun _ h => ⟨(neg_nonpos.mpr Γ.hr0.le).trans h.1, h.2⟩
  exact ⟨rightSlope (neg_lt_zero.mpr Γ.hr0) (hmin.of_subset hsubm) (hm.mono fun _ h => h.2),
    leftSlope Γ.hr0 (hmin.of_subset hsubp) (hp.mono fun _ h => h.1)⟩

theorem two_region_tubular_elliptic_comparison_strict_jump {Γ : ClosedCurve2D}
    (Pm : Elliptic2DProblem Γ.minusInterior) (Pp : Elliptic2DProblem Γ.plusInterior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
    {u v : ℝ → ℝ → ℝ} {U : TwoRegionTubularEllipticJet2D Γ u} {V : TwoRegionTubularEllipticJet2D Γ v}
    (ho : TubularEllipticOrder Pm Pp Bl Br U V)
    (hm : ∀ s r, (s,r) ∈ Γ.minusInterior → StrictMono (Pm.reaction s r))
    (hp : ∀ s r, (s,r) ∈ Γ.plusInterior → StrictMono (Pp.reaction s r))
    (hDm : ∀ s, 0 ≤ Pm.a22 s 0) (hDp : ∀ s, 0 ≤ Pp.a22 s 0)
    (hj : ∀ s, v s 0 < u s 0 →
      fluxJump (fun z => Pm.a22 z 0) (fun z => Pp.a22 z 0)
        (fun z => V.urMinus z - U.urMinus z) (fun z => V.urPlus z - U.urPlus z) s < 0) :
    ∀ s r, r ∈ Γ.domR.closed → u s r ≤ v s r := by
  intro s r hrc
  by_contra! hbad
  have hc : ContinuousOn (fun p : ℝ × ℝ => v p.2 p.1 - u p.2 p.1) (Γ.domR.closed ×ˢ univ) :=
    (V.continuousOn.sub U.continuousOn).comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)
  obtain ⟨r', hrc', s', hneg, hmin⟩ := periodic_min Γ.hL isCompact_Icc hc
    (fun z hz => (V.periodicS z hz).sub (U.periodicS z hz)) hrc (sub_neg.mpr hbad)
  have hmr : IsMinOn (fun z => v s' z - u s' z) Γ.domR.closed r' := fun z hz => hmin z hz s'
  have hms : IsLocalMin (fun z => v z r' - u z r') s' := Eventually.of_forall (hmin r' hrc')
  rcases tubularCases hrc' with h | h | h | hi | hi
  · subst r'
    exact boundaryMinus hl (ho.left s') hneg (leftSlope Γ.domR.hab hmr ((V.left s').sub (U.left s')))
  · subst r'
    exact boundaryPlus hr (ho.right s') hneg (rightSlope Γ.domR.hab hmr ((V.right s').sub (U.right s')))
  · subst r'
    have hd := tubularMinSigns hmr ((V.dMinus s').sub (U.dMinus s')) ((V.dPlus s').sub (U.dPlus s'))
    exact (not_lt_of_ge (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (hDm s') hd.1).trans
      (mul_nonneg (hDp s') hd.2)))) (hj s' (sub_neg.mp hneg))
  · have hs : Ioo (-Γ.r0) 0 ⊆ Γ.domR.closed := fun _ h => ⟨h.1.le, h.2.le.trans Γ.hr0.le⟩
    exact ellipticInterior Pm U.minus V.minus univ_mem (Ioo_mem_nhds hi.1 hi.2) hms
      ((hmr.of_subset hs).isLocalMin (Ioo_mem_nhds hi.1 hi.2)) (ho.minus s' r' ⟨mem_univ _,hi⟩)
      (hm s' r' ⟨mem_univ _,hi⟩ (sub_neg.mp hneg))
  · have hs : Ioo 0 Γ.r0 ⊆ Γ.domR.closed := fun _ h => ⟨(neg_nonpos.mpr Γ.hr0.le).trans h.1.le, h.2.le⟩
    exact ellipticInterior Pp U.plus V.plus univ_mem (Ioo_mem_nhds hi.1 hi.2) hms
      ((hmr.of_subset hs).isLocalMin (Ioo_mem_nhds hi.1 hi.2)) (ho.plus s' r' ⟨mem_univ _,hi⟩)
      (hp s' r' ⟨mem_univ _,hi⟩ (sub_neg.mp hneg))

structure TubularPeriodicOrder {Γ : ClosedCurve2D} (Pm : Parabolic2DProblem Γ.minusInterior)
    (Pp : Parabolic2DProblem Γ.plusInterior) (Bl Br : BoundaryOp2D) {T : ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    (U : TwoRegionTubularParabolicPeriodicJet2D Γ T u) (V : TwoRegionTubularParabolicPeriodicJet2D Γ T v) : Prop where
  minus : ∀ s r, (s,r) ∈ Γ.minusInterior → ∀ t,
    Pm.residualOn (U.space t).minus s r t (U.ut s r t) ≤ Pm.residualOn (V.space t).minus s r t (V.ut s r t)
  plus : ∀ s r, (s,r) ∈ Γ.plusInterior → ∀ t,
    Pp.residualOn (U.space t).plus s r t (U.ut s r t) ≤ Pp.residualOn (V.space t).plus s r t (V.ut s r t)
  left : ∀ s t, Bl.evalMinus (u s (-Γ.r0) t) ((U.space t).urLeft s) s t ≤
    Bl.evalMinus (v s (-Γ.r0) t) ((V.space t).urLeft s) s t
  right : ∀ s t, Br.evalPlus (u s Γ.r0 t) ((U.space t).urRight s) s t ≤
    Br.evalPlus (v s Γ.r0 t) ((V.space t).urRight s) s t

/-- The uniform bounds concern the signed normal coordinate only. -/
structure TubularCoerciveSide {Ω : Set (ℝ × ℝ)} (P : Parabolic2DProblem Ω) (Dmax Br γ : ℝ) : Prop where
  diffusion : ∀ s r, (s,r) ∈ Ω → P.a22 s r ≤ Dmax
  drift : ∀ s r, (s,r) ∈ Ω → |P.b2 s r| ≤ Br
  secant : ∀ s r, (s,r) ∈ Ω → ∀ t v u : ℝ, v < u → γ * (u - v) ≤ P.reaction s r t u - P.reaction s r t v

private theorem weakBoundaryMinus {B : BoundaryOp2D} (hB : B.IsOutwardNonneg)
    {u v un vn y t : ℝ} (h : B.evalMinus u un y t ≤ B.evalMinus v vn y t)
    (hn : v - u < 0) (hd : 0 < vn - un) : False := by
  have h₀ : 0 < B.alpha ∨ 0 < B.beta := by rcases hB with ⟨_,_,h⟩; by_contra! h'; linarith
  change B.alpha * u - B.beta * un - B.g y t ≤ B.alpha * v - B.beta * vn - B.g y t at h
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hB.1 hn.le
  have h₂ := mul_nonneg hB.2.1 hd.le
  rcases h₀ with h₀ | h₀
  · have hs := mul_neg_of_pos_of_neg h₀ hn
    rw [mul_sub] at hs h₂
    linarith
  · have hs := mul_pos h₀ hd
    rw [mul_sub] at hs h₁
    linarith

private theorem weakBoundaryPlus {B : BoundaryOp2D} (hB : B.IsOutwardNonneg)
    {u v un vn y t : ℝ} (h : B.evalPlus u un y t ≤ B.evalPlus v vn y t)
    (hn : v - u < 0) (hd : vn - un < 0) : False := by
  have h₀ : 0 < B.alpha ∨ 0 < B.beta := by rcases hB with ⟨_,_,h⟩; by_contra! h'; linarith
  change B.alpha * u + B.beta * un - B.g y t ≤ B.alpha * v + B.beta * vn - B.g y t at h
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hB.1 hn.le
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hB.2.1 hd.le
  rcases h₀ with h₀ | h₀
  · have hs := mul_neg_of_pos_of_neg h₀ hn
    rw [mul_sub] at hs h₂
    linarith
  · have hs := mul_neg_of_pos_of_neg h₀ hd
    rw [mul_sub] at hs h₁
    linarith

private def tubeBarrier (r0 C r : ℝ) : ℝ := C - |r| + r ^ 2 / r0

private theorem tubeBarrier_lower {r0 : ℝ} (h : 0 < r0) (C r : ℝ) :
    C - r0 / 4 ≤ tubeBarrier r0 C r := by
  have hs : 0 ≤ (|r| - r0 / 2) ^ 2 := sq_nonneg _
  have he : |r| ^ 2 = r ^ 2 := sq_abs r
  have h' : |r| - r0 / 4 ≤ r ^ 2 / r0 := (le_div_iff₀ h).mpr (by nlinarith only [hs, he])
  unfold tubeBarrier
  linarith

private theorem tubeBarrier_d {r0 C r k : ℝ} (ha : HasDerivAt (fun z : ℝ => |z|) k r) :
    HasDerivAt (tubeBarrier r0 C) (-k + 2 * r / r0) r := by
  refine (((hasDerivAt_const r C).sub ha).add (((hasDerivAt_id r).pow 2).div_const r0)).congr_deriv ?_
  simp [id_eq]

private theorem tubeBarrier_dWithin {r0 C r k : ℝ} {A : Set ℝ}
    (ha : HasDerivWithinAt (fun z : ℝ => |z|) k A r) :
    HasDerivWithinAt (tubeBarrier r0 C) (-k + 2 * r / r0) A r := by
  refine (((hasDerivWithinAt_const r A C).sub ha).add (((hasDerivAt_id r).pow 2).div_const r0).hasDerivWithinAt).congr_deriv ?_
  simp [id_eq]

private theorem abs_left_zero : HasDerivWithinAt (fun z : ℝ => |z|) (-1) (Iic 0) 0 := by
  apply ((hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt (s := Iic 0)).congr
  · intro z hz
    exact abs_of_nonpos hz
  · simp

private theorem abs_right_zero : HasDerivWithinAt (fun z : ℝ => |z|) 1 (Ici 0) 0 := by
  apply ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt (s := Ici 0)).congr
  · intro z hz
    exact abs_of_nonneg hz
  · simp

private def InteriorJet2D.addY {X Y : Set ℝ} {w : ℝ → ℝ → ℝ} (J : InteriorJet2D (X ×ˢ Y) w)
    {f df ddf : ℝ → ℝ} (hf : ∀ y ∈ Y, HasDerivAt f (df y) y)
    (hdf : ∀ y ∈ Y, HasDerivAt df (ddf y) y) :
    InteriorJet2D (X ×ˢ Y) (fun x y => w x y + f y) where
  ux := J.ux
  uxx := J.uxx
  uy x y := J.uy x y + df y
  uyy x y := J.uyy x y + ddf y
  dx x y h := (J.dx x y h).add_const (f y)
  dxx := J.dxx
  dy x y h := (J.dy x y h).add (hf y h.2)
  dyy x y h := (J.dyy x y h).add (hdf y h.2)

private theorem tubeInterior {Y : Set ℝ} {u v : ℝ → ℝ → ℝ} (P : Parabolic2DProblem (univ ×ˢ Y))
    (U : InteriorJet2D (univ ×ˢ Y) u) (V : InteriorJet2D (univ ×ˢ Y) v)
    {r0 C δ γ Dmax Br k : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hr0 : 0 < r0)
    (hb : 2 / r0 * Dmax + Br < γ * (C - r0 / 4))
    (habs : ∀ z ∈ Y, HasDerivAt (fun q : ℝ => |q|) k z)
    (hside : TubularCoerciveSide P Dmax Br γ)
    {s r t ut vt : ℝ} (hr : Y ∈ 𝓝 r) (hk : |-k + 2 * r / r0| ≤ 1)
    (hms : IsLocalMin (fun z => v z r - u z r + δ * tubeBarrier r0 C r) s)
    (hmr : IsLocalMin (fun z => v s z - u s z + δ * tubeBarrier r0 C z) r)
    (hneg : v s r - u s r + δ * tubeBarrier r0 C r < 0) (ht : vt ≤ ut)
    (hres : P.residualOn U s r t ut ≤ P.residualOn V s r t vt) : False := by
  have hf (z : ℝ) (hz : z ∈ Y) : HasDerivAt (fun q => δ * tubeBarrier r0 C q) (δ * (-k + 2 * z / r0)) z :=
    (tubeBarrier_d (r0 := r0) (C := C) (habs z hz)).const_mul δ
  have hdf (z : ℝ) : HasDerivAt (fun q => δ * (-k + 2 * q / r0)) (δ * (2 / r0)) z := by
    simpa only [mul_one, id_eq] using ((((hasDerivAt_id z).const_mul 2).div_const r0).const_add (-k)).const_mul δ
  obtain ⟨hx, hxx, hy, hyy⟩ := spatialSigns ((V.subJet U).addY hf fun z _ => hdf z) univ_mem hr hms hmr
  dsimp only [InteriorJet2D.subJet, InteriorJet2D.addY] at hx hxx hy hyy
  have hsr : (s,r) ∈ (univ : Set ℝ) ×ˢ Y := ⟨mem_univ _, mem_of_mem_nhds hr⟩
  have hdrift : -(P.b2 s r * (-k + 2 * r / r0)) ≤ Br := calc
    _ ≤ |P.b2 s r * (-k + 2 * r / r0)| := neg_le_abs _
    _ ≤ |P.b2 s r| * 1 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ ≤ Br := by rw [mul_one]; exact hside.drift s r hsr
  have hbound := add_le_add (mul_le_mul_of_nonneg_left (hside.diffusion s r hsr) (div_nonneg two_pos.le hr0.le)) hdrift
  have hψ := tubeBarrier_lower hr0 C r
  have hC : 0 < C - r0 / 4 := by
    have hD := (P.ha22_pos s r hsr).le.trans (hside.diffusion s r hsr)
    have hB := (abs_nonneg _).trans (hside.drift s r hsr)
    exact pos_of_mul_pos_right ((add_nonneg (mul_nonneg (div_nonneg two_pos.le hr0.le) hD) hB).trans_lt hb) hγ.le
  have huv : v s r < u s r := by linarith [mul_nonneg hδ.le (hC.le.trans hψ)]
  have hreact := hside.secant s r hsr t (v s r) (u s r) huv
  have hcoerce : δ * (2 / r0 * Dmax + Br) < P.reaction s r t (u s r) - P.reaction s r t (v s r) :=
    (mul_lt_mul_of_pos_left hb hδ).trans_le ((show δ * (γ * (C - r0 / 4)) < γ * (u s r - v s r) from by
      calc
        δ * (γ * (C - r0 / 4)) = γ * (δ * (C - r0 / 4)) := by ring
        _ ≤ γ * (δ * tubeBarrier r0 C r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ hδ.le) hγ.le
        _ < γ * (u s r - v s r) := mul_lt_mul_of_pos_left (by linarith) hγ).le.trans hreact)
  have hxD := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha11_pos s r hsr).le) hxx
  have hyD := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha22_pos s r hsr).le) hyy
  have hyB := congrArg (fun q => P.b2 s r * q) hy
  have hδb := mul_le_mul_of_nonneg_left hbound hδ.le
  unfold Parabolic2DProblem.residualOn Parabolic2DProblem.parabolicResidual at hres
  rw [sub_eq_zero.mp hx] at hres
  ring_nf at hxD hyD hyB hδb hcoerce hres
  linarith only [hxD, hyD, hyB, hδb, hcoerce, hres, ht]

private theorem tubeSlopeBound {r0 r : ℝ} (h : 0 < r0) :
    (r ∈ Ioo (-r0) 0 → |1 + 2 * r / r0| ≤ 1) ∧
    (r ∈ Ioo 0 r0 → |-1 + 2 * r / r0| ≤ 1) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  constructor <;> intro hr <;> rw [abs_le] <;> constructor
  · have H : -2 ≤ 2 * r / r0 := (le_div_iff₀ h).mpr (by linarith [hr.1]); linarith
  · have H : 2 * r / r0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le hr.2.le) h.le
    linarith
  · have H := div_nonneg (mul_nonneg h2.le hr.1.le) h.le; linarith
  · have H : 2 * r / r0 ≤ 2 := (div_le_iff₀ h).mpr (by linarith [hr.2]); linarith

/-- The kink in the continuous normal barrier supplies a strictly negative flux jump
without requiring either unperturbed one-sided derivative to be nonzero. -/
theorem two_region_tubular_parabolic_periodic_comparison {Γ : ClosedCurve2D}
    (Pm : Parabolic2DProblem Γ.minusInterior) (Pp : Parabolic2DProblem Γ.plusInterior)
    {T : ℝ} (hT : 0 < T) {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    {u v : ℝ → ℝ → ℝ → ℝ} {U : TwoRegionTubularParabolicPeriodicJet2D Γ T u}
    {V : TwoRegionTubularParabolicPeriodicJet2D Γ T v} (ho : TubularPeriodicOrder Pm Pp Bl Br U V)
    {Dmax B γ : ℝ} (hγ : 0 < γ) (hm : TubularCoerciveSide Pm Dmax B γ)
    (hp : TubularCoerciveSide Pp Dmax B γ)
    (hDm : ∀ s, 0 < Pm.a22 s 0) (hDp : ∀ s, 0 < Pp.a22 s 0)
    (hj : ∀ s t, fluxJump (fun z => Pm.a22 z 0) (fun z => Pp.a22 z 0)
      (fun z => (V.space t).urMinus z - (U.space t).urMinus z)
      (fun z => (V.space t).urPlus z - (U.space t).urPlus z) s ≤ 0) :
    ∀ s r, r ∈ Γ.domR.closed → ∀ t, u s r t ≤ v s r t := by
  let C := Γ.r0 / 4 + (|2 / Γ.r0 * Dmax + B| + 1) / γ
  have hCeq : γ * (C - Γ.r0 / 4) = |2 / Γ.r0 * Dmax + B| + 1 := by
    dsimp [C]
    field_simp [hγ.ne']
    ring
  have hC : 0 < C - Γ.r0 / 4 := pos_of_mul_pos_right (by rw [hCeq]; positivity) hγ.le
  have hCbound : 2 / Γ.r0 * Dmax + B < γ * (C - Γ.r0 / 4) := by
    rw [hCeq]
    linarith [le_abs_self (2 / Γ.r0 * Dmax + B)]
  let ψ := tubeBarrier Γ.r0 C
  have hψ (r : ℝ) : 0 < ψ r := hC.trans_le (tubeBarrier_lower Γ.hr0 C r)
  have hcψ : Continuous ψ := by unfold ψ tubeBarrier; fun_prop
  have hdL : HasDerivAt ψ (-1) (-Γ.r0) := by
    refine (tubeBarrier_d (hasDerivAt_abs_neg (neg_lt_zero.mpr Γ.hr0))).congr_deriv ?_
    field_simp [Γ.hr0.ne']
    ring
  have hdR : HasDerivAt ψ 1 Γ.r0 := by
    refine (tubeBarrier_d (hasDerivAt_abs_pos Γ.hr0)).congr_deriv ?_
    field_simp [Γ.hr0.ne']
    ring
  have hdM : HasDerivWithinAt ψ 1 (Iic 0) 0 := by simpa using tubeBarrier_dWithin (r0 := Γ.r0) (C := C) abs_left_zero
  have hdP : HasDerivWithinAt ψ (-1) (Ici 0) 0 := by simpa using tubeBarrier_dWithin (r0 := Γ.r0) (C := C) abs_right_zero
  have hnonneg (δ : ℝ) (hδ : 0 < δ) (s r : ℝ) (hrr : r ∈ Γ.domR.closed) (t : ℝ) :
      0 ≤ v s r t - u s r t + δ * ψ r := by
    let w : ℝ → ℝ → ℝ → ℝ := fun r s t => v s r t - u s r t + δ * ψ r
    by_contra! hbad
    have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2) (Γ.domR.closed ×ˢ univ) := by
      let swap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2.1,p.1,p.2.2)
      have hs : Continuous swap := by unfold swap; fun_prop
      exact ((V.continuousOn.sub U.continuousOn).comp hs.continuousOn
        (fun _ h => ⟨mem_univ _,h.1,mem_univ _⟩)).add (continuous_const.mul (hcψ.comp continuous_fst)).continuousOn
    obtain ⟨r', hrc, s', t', hneg, hmin⟩ := double_periodic_min Γ.hL hT isCompact_Icc hc
      (fun z hz τ => ((V.periodicS z hz τ).sub (U.periodicS z hz τ)).add
        (show Periodic (fun _ : ℝ => δ * ψ z) Γ.L from fun _ => rfl))
      (fun z hz y => ((V.periodicT y z hz).sub (U.periodicT y z hz)).add
        (show Periodic (fun _ : ℝ => δ * ψ z) T from fun _ => rfl)) hrr hbad
    have hmr : IsMinOn (fun z => w z s' t') Γ.domR.closed r' := fun z hz => hmin z hz s' t'
    have hms : IsLocalMin (fun z => w r' z t') s' := Eventually.of_forall (fun z => hmin r' hrc z t')
    have hmt : IsLocalMin (fun z => w r' s' z) t' := Eventually.of_forall (hmin r' hrc s')
    have hval : v s' r' t' - u s' r' t' < 0 := by
      change v s' r' t' - u s' r' t' + δ * ψ r' < 0 at hneg
      linarith [mul_pos hδ (hψ r')]
    have ht (hreg : (s',r') ∈ Γ.minusInterior ∨ (s',r') ∈ Γ.plusInterior) : V.ut s' r' t' ≤ U.ut s' r' t' := by
      have hd := ((V.dt s' r' hreg t').sub (U.dt s' r' hreg t')).add_const (δ * ψ r')
      exact sub_nonpos.mp (hmt.hasDerivAt_eq_zero hd).le
    rcases tubularCases hrc with he | he | he | hi | hi
    · subst r'
      have d := leftSlope Γ.domR.hab hmr ((((V.space t').left s').sub ((U.space t').left s')).add
        (hdL.const_mul δ).hasDerivWithinAt)
      exact weakBoundaryMinus hl (ho.left s' t') hval (by linarith)
    · subst r'
      have d := rightSlope Γ.domR.hab hmr ((((V.space t').right s').sub ((U.space t').right s')).add
        (hdR.const_mul δ).hasDerivWithinAt)
      exact weakBoundaryPlus hr (ho.right s' t') hval (by linarith)
    · subst r'
      have hd := tubularMinSigns hmr ((((V.space t').dMinus s').sub ((U.space t').dMinus s')).add (hdM.const_mul δ))
        ((((V.space t').dPlus s').sub ((U.space t').dPlus s')).add (hdP.const_mul δ))
      have hm' : (V.space t').urMinus s' - (U.space t').urMinus s' ≤ -δ := by linarith [hd.1]
      have hp' : δ ≤ (V.space t').urPlus s' - (U.space t').urPlus s' := by linarith [hd.2]
      have h₁ := mul_le_mul_of_nonneg_left hm' (hDm s').le
      have h₂ := mul_le_mul_of_nonneg_left hp' (hDp s').le
      have h₃ := mul_pos (hDm s') hδ
      have h₄ := mul_pos (hDp s') hδ
      have h := hj s' t'
      unfold fluxJump at h
      rw [mul_neg] at h₁
      linarith
    · have hreg : (s',r') ∈ Γ.minusInterior := ⟨mem_univ _,hi⟩
      have hs : Ioo (-Γ.r0) 0 ⊆ Γ.domR.closed := fun _ h => ⟨h.1.le, h.2.le.trans Γ.hr0.le⟩
      exact tubeInterior Pm (U.space t').minus (V.space t').minus hγ hδ Γ.hr0 hCbound
        (fun _ hz => hasDerivAt_abs_neg hz.2) hm (Ioo_mem_nhds hi.1 hi.2)
        (by simpa only [neg_neg] using (tubeSlopeBound Γ.hr0).1 hi) hms
        ((hmr.of_subset hs).isLocalMin (Ioo_mem_nhds hi.1 hi.2)) hneg (ht (Or.inl hreg)) (ho.minus s' r' hreg t')
    · have hreg : (s',r') ∈ Γ.plusInterior := ⟨mem_univ _,hi⟩
      have hs : Ioo 0 Γ.r0 ⊆ Γ.domR.closed := fun _ h => ⟨(neg_nonpos.mpr Γ.hr0.le).trans h.1.le, h.2.le⟩
      exact tubeInterior Pp (U.space t').plus (V.space t').plus hγ hδ Γ.hr0 hCbound
        (fun _ hz => hasDerivAt_abs_pos hz.1) hp (Ioo_mem_nhds hi.1 hi.2) ((tubeSlopeBound Γ.hr0).2 hi)
        hms ((hmr.of_subset hs).isLocalMin (Ioo_mem_nhds hi.1 hi.2)) hneg (ht (Or.inr hreg)) (ho.plus s' r' hreg t')
  intro s r hrr t
  by_contra! hbad
  have hδ : 0 < (u s r t - v s r t) / (2 * ψ r) := div_pos (sub_pos.mpr hbad) (mul_pos two_pos (hψ r))
  have h := hnonneg _ hδ s r hrr t
  have he : (u s r t - v s r t) / (2 * ψ r) * ψ r = (u s r t - v s r t) / 2 := by
    field_simp [(hψ r).ne']
  linarith

private def stationaryProblem {Ω : Set (ℝ × ℝ)} (P : Elliptic2DProblem Ω) : Parabolic2DProblem Ω where
  a11 := P.a11
  a22 := P.a22
  b1 := P.b1
  b2 := P.b2
  reaction x y _ z := P.reaction x y z
  source x y _ := P.source x y
  ha11_pos := P.ha11_pos
  ha22_pos := P.ha22_pos

private def stationaryBoundary (B : BoundaryOp2D) : BoundaryOp2D := {B with g := fun s _ => B.g s 0}

private def stationaryJet {Γ : ClosedCurve2D} {u : ℝ → ℝ → ℝ}
    (J : TwoRegionTubularEllipticJet2D Γ u) : TwoRegionTubularParabolicPeriodicJet2D Γ 1 (fun s r _ => u s r) where
  space _ := J.toTwoRegionTubularSpaceJet2D
  continuousOn := J.continuousOn.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
    (fun _ hp => ⟨mem_univ _,hp.2.1⟩)
  periodicS r hr _ := J.periodicS r hr
  periodicT _ _ _ _ := rfl
  ut _ _ _ := 0
  dt s r _ t := hasDerivAt_const t (u s r)

structure TubularEllipticCoerciveSide {Ω : Set (ℝ × ℝ)} (P : Elliptic2DProblem Ω) (Dmax Br γ : ℝ) : Prop where
  diffusion : ∀ s r, (s,r) ∈ Ω → P.a22 s r ≤ Dmax
  drift : ∀ s r, (s,r) ∈ Ω → |P.b2 s r| ≤ Br
  secant : ∀ s r, (s,r) ∈ Ω → ∀ v u : ℝ, v < u → γ * (u - v) ≤ P.reaction s r u - P.reaction s r v

private theorem stationarySide {Ω : Set (ℝ × ℝ)} {P : Elliptic2DProblem Ω} {Dmax B γ : ℝ}
    (h : TubularEllipticCoerciveSide P Dmax B γ) : TubularCoerciveSide (stationaryProblem P) Dmax B γ :=
  ⟨h.diffusion, h.drift, fun s r hr _ => h.secant s r hr⟩

theorem two_region_tubular_elliptic_comparison_nonstrict_jump {Γ : ClosedCurve2D}
    (Pm : Elliptic2DProblem Γ.minusInterior) (Pp : Elliptic2DProblem Γ.plusInterior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    {u v : ℝ → ℝ → ℝ} {U : TwoRegionTubularEllipticJet2D Γ u} {V : TwoRegionTubularEllipticJet2D Γ v}
    (ho : TubularEllipticOrder Pm Pp Bl Br U V) {Dmax B γ : ℝ} (hγ : 0 < γ)
    (hm : TubularEllipticCoerciveSide Pm Dmax B γ) (hp : TubularEllipticCoerciveSide Pp Dmax B γ)
    (hDm : ∀ s, 0 < Pm.a22 s 0) (hDp : ∀ s, 0 < Pp.a22 s 0)
    (hj : ∀ s, fluxJump (fun z => Pm.a22 z 0) (fun z => Pp.a22 z 0)
      (fun z => V.urMinus z - U.urMinus z) (fun z => V.urPlus z - U.urPlus z) s ≤ 0) :
    ∀ s r, r ∈ Γ.domR.closed → u s r ≤ v s r := by
  have ho' : TubularPeriodicOrder (stationaryProblem Pm) (stationaryProblem Pp)
      (stationaryBoundary Bl) (stationaryBoundary Br) (stationaryJet U) (stationaryJet V) :=
    ⟨fun s r h t => by simpa [stationaryProblem, stationaryJet, Parabolic2DProblem.residualOn,
        Parabolic2DProblem.parabolicResidual, Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual] using ho.minus s r h,
      fun s r h t => by simpa [stationaryProblem, stationaryJet, Parabolic2DProblem.residualOn,
        Parabolic2DProblem.parabolicResidual, Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual] using ho.plus s r h,
      fun s _ => ho.left s, fun s _ => ho.right s⟩
  exact fun s r h => two_region_tubular_parabolic_periodic_comparison (stationaryProblem Pm)
    (stationaryProblem Pp) zero_lt_one (Bl := stationaryBoundary Bl) (Br := stationaryBoundary Br) hl hr ho' hγ (stationarySide hm) (stationarySide hp) hDm hDp
    (fun z _ => hj z) s r h 0

theorem two_region_tubular_parabolic_periodic_uniqueness {Γ : ClosedCurve2D}
    (Pm : Parabolic2DProblem Γ.minusInterior) (Pp : Parabolic2DProblem Γ.plusInterior)
    {T : ℝ} (hT : 0 < T) {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    {u v : ℝ → ℝ → ℝ → ℝ} {U : TwoRegionTubularParabolicPeriodicJet2D Γ T u}
    {V : TwoRegionTubularParabolicPeriodicJet2D Γ T v}
    (ho : TubularPeriodicOrder Pm Pp Bl Br U V) (ho' : TubularPeriodicOrder Pm Pp Bl Br V U)
    {Dmax B γ : ℝ} (hγ : 0 < γ) (hm : TubularCoerciveSide Pm Dmax B γ)
    (hp : TubularCoerciveSide Pp Dmax B γ) (hDm : ∀ s, 0 < Pm.a22 s 0) (hDp : ∀ s, 0 < Pp.a22 s 0)
    (hj : ∀ s t, fluxJump (fun z => Pm.a22 z 0) (fun z => Pp.a22 z 0)
      (fun z => (V.space t).urMinus z - (U.space t).urMinus z)
      (fun z => (V.space t).urPlus z - (U.space t).urPlus z) s = 0) :
    ∀ s r, r ∈ Γ.domR.closed → ∀ t, u s r t = v s r t := by
  intro s r h t
  apply le_antisymm
  · exact two_region_tubular_parabolic_periodic_comparison Pm Pp hT hl hr ho hγ hm hp hDm hDp
      (fun z τ => (hj z τ).le) s r h t
  · apply two_region_tubular_parabolic_periodic_comparison Pm Pp hT hl hr ho' hγ hm hp hDm hDp _ s r h t
    intro z τ
    have H := hj z τ
    unfold fluxJump at H ⊢
    rw [mul_sub, mul_sub] at H ⊢
    linarith

structure StripWindowOrder {S : Strip2D} (P : Parabolic2DProblem S.interior) (Bl Br : BoundaryOp2D)
    {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} (U : StripParabolicWindowJet2D S t0 t1 u)
    (V : StripParabolicWindowJet2D S t0 t1 v) : Prop where
  residual : ∀ x ∈ S.domX.interior, ∀ y t, ∀ ht : t ∈ Ioo t0 t1,
    P.residualOn (U.space t (Ioo_subset_Icc_self ht)).toInteriorJet2D x y t (U.ut x y t) ≤
      P.residualOn (V.space t (Ioo_subset_Icc_self ht)).toInteriorJet2D x y t (V.ut x y t)
  left : ∀ y t, ∀ ht : t ∈ Icc t0 t1,
    Bl.evalMinus (u S.domX.a y t) ((U.space t ht).ux S.domX.a y) y t ≤
      Bl.evalMinus (v S.domX.a y t) ((V.space t ht).ux S.domX.a y) y t
  right : ∀ y t, ∀ ht : t ∈ Icc t0 t1,
    Br.evalPlus (u S.domX.b y t) ((U.space t ht).ux S.domX.b y) y t ≤
      Br.evalPlus (v S.domX.b y t) ((V.space t ht).ux S.domX.b y) y t

/-- An upper bound on the drift contribution of the quadratic normal barrier. -/
def StripQuadraticDriftBound (S : Strip2D) (b : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x ∈ S.domX.interior, ∀ y, -b x y * (2 * x - S.domX.a - S.domX.b) ≤ C

theorem strip_quadratic_drift_bound_of_bounded {S : Strip2D} {b : ℝ → ℝ → ℝ} {B : ℝ}
    (hB : ∀ x ∈ S.domX.interior, ∀ y, |b x y| ≤ B) : StripQuadraticDriftBound S b := by
  refine ⟨B * S.domX.length, fun x hx y => (le_abs_self _).trans ?_⟩
  rw [abs_mul, abs_neg]
  have hlen : |2 * x - S.domX.a - S.domX.b| ≤ S.domX.length := by
    change |2 * x - S.domX.a - S.domX.b| ≤ S.domX.b - S.domX.a
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact mul_le_mul (hB x hx y) hlen (abs_nonneg _) ((abs_nonneg _).trans (hB x hx y))

theorem strip_quadratic_drift_bound_of_continuous_periodic {S : Strip2D} {b : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => b p.1 p.2) S.closed)
    (hp : ∀ x ∈ S.domX.closed, Periodic (b x) S.periodY) : StripQuadraticDriftBound S b := by
  have hK : (S.domX.closed ×ˢ Icc 0 S.periodY).Nonempty :=
    ⟨(S.domX.a,0), ⟨le_rfl,S.domX.hab.le⟩, ⟨le_rfl,S.hLy.le⟩⟩
  obtain ⟨p, _, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK
    (hc.abs.mono (prod_mono_right (subset_univ _)))
  refine strip_quadratic_drift_bound_of_bounded (B := |b p.1 p.2|) fun x hx y => ?_
  have hx' := Ioo_subset_Icc_self hx
  rw [← periodic_mod S.hLy (hp x hx') y]
  exact @hm (x,toIcoMod S.hLy 0 y) ⟨hx',Ico_subset_Icc_self (toIcoMod_mem_Ico' S.hLy y)⟩

private def InteriorJet2D.affineValue {Ω : Set (ℝ × ℝ)} {w : ℝ → ℝ → ℝ}
    (J : InteriorJet2D Ω w) (A B : ℝ) : InteriorJet2D Ω (fun x y => A * w x y + B) where
  ux x y := A * J.ux x y
  uxx x y := A * J.uxx x y
  uy x y := A * J.uy x y
  uyy x y := A * J.uyy x y
  dx x y h := ((J.dx x y h).const_mul A).add_const B
  dxx x y h := (J.dxx x y h).const_mul A
  dy x y h := ((J.dy x y h).const_mul A).add_const B
  dyy x y h := (J.dyy x y h).const_mul A

private def spatialLinear {Ω : Set (ℝ × ℝ)} (P : Parabolic2DProblem Ω) {w : ℝ → ℝ → ℝ}
    (J : InteriorJet2D Ω w) (x y : ℝ) : ℝ :=
  -P.a11 x y * J.uxx x y - P.a22 x y * J.uyy x y + P.b1 x y * J.ux x y + P.b2 x y * J.uy x y

/-- Allows a locally affine correction, so no upper bound on the diffusion is needed. -/
private theorem windowInteriorAtMin {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {w : ℝ → ℝ → ℝ} (J : InteriorJet2D S.interior w) {g : ℝ → ℝ} {x y k : ℝ}
    (hx : x ∈ S.domX.interior) (hdg : ∀ᶠ z in 𝓝 x, HasDerivAt g k z)
    (hminX : IsLocalMin (fun z => w z y + g z) x) (hminY : IsLocalMin (fun z => w x z + g x) y) :
    spatialLinear P J x y ≤ -(P.b1 x y * k) := by
  have hxy : (x,y) ∈ S.interior := ⟨hx,mem_univ _⟩
  have hnx : S.domX.interior ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hdx : HasDerivAt g k x := mem_of_mem_nhds (s := {z | HasDerivAt g k z}) hdg
  have Hx := minSigns (d := fun z => J.ux z y + k) hminX ((J.dx x y hxy).add hdx)
    (by filter_upwards [hnx, hdg] with z hz hg; exact (J.dx z y ⟨hz,mem_univ _⟩).add hg)
    ((J.dxx x y hxy).add_const k)
  have Hy := minSigns hminY ((J.dy x y hxy).add_const (g x))
    (Eventually.of_forall fun z => (J.dy x z ⟨hx,mem_univ _⟩).add_const (g x)) (J.dyy x y hxy)
  have hb := congrArg (fun q => P.b1 x y * q) Hx.1
  have hl := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha11_pos x y hxy).le) Hx.2
  have hr := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.ha22_pos x y hxy).le) Hy.2
  unfold spatialLinear
  rw [Hy.1, mul_zero, add_zero]
  rw [mul_add, mul_zero] at hb
  linarith only [hb,hl,hr]

private theorem window_positive {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {w wt : ℝ → ℝ → ℝ → ℝ} {t0 tq η : ℝ} (hη : 0 < η)
    (J : ∀ t ∈ Icc t0 tq, StripSpaceJet2D S (fun x y => w x y t))
    (hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2) (S.domX.closed ×ˢ (univ ×ˢ Icc t0 tq)))
    (hper : ∀ x ∈ S.domX.closed, ∀ t ∈ Icc t0 tq, Periodic (fun y => w x y t) S.periodY)
    (hdt : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioc t0 tq → HasDerivAt (w x y) (wt x y t) t)
    (hini : ∀ x ∈ S.domX.closed, ∀ y, 0 ≤ w x y t0)
    (hL : ∀ y t, ∀ ht : t ∈ Icc t0 tq, w S.domX.a y t < 0 → (J t ht).ux S.domX.a y ≤ 0)
    (hR : ∀ y t, ∀ ht : t ∈ Icc t0 tq, w S.domX.b y t < 0 → 0 ≤ (J t ht).ux S.domX.b y)
    (hP : ∀ x ∈ S.domX.interior, ∀ y t, ∀ ht : t ∈ Ioc t0 tq, w x y t < 0 →
      η ≤ wt x y t + spatialLinear P (J t (Ioc_subset_Icc_self ht)).toInteriorJet2D x y)
    (hB : StripQuadraticDriftBound S P.b1) : ∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t0 tq → 0 ≤ w x y t := by
  intro x hx y t ht
  by_contra! hbad
  let X := S.domX.closed
  let I := Icc t0 tq
  let mid := (S.domX.a + S.domX.b) / 2
  let rad := S.domX.length / 4
  have hrad : 0 < rad := div_pos S.domX.length_pos (by norm_num)
  let Xc := Icc (mid - rad) (mid + rad)
  have hci : Xc ⊆ S.domX.interior := by
    intro z hz
    change mid - rad ≤ z ∧ z ≤ mid + rad at hz
    constructor <;> dsimp [mid, rad, M7a1D.Domain1D.length] at hz <;> linarith [S.domX.hab, hz.1, hz.2]
  have hcX : Xc ⊆ X := hci.trans Ioo_subset_Icc_self
  have hmid : mid ∈ Xc := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, b, c, hct, hmin⟩ := periodic_product_min_exists S.hLy isCompact_Icc isCompact_Icc hc hper hx ht
  obtain ⟨ac, hac, bc, cc, hcct, hminc⟩ := periodic_product_min_exists S.hLy isCompact_Icc isCompact_Icc
    (hc.mono (prod_mono_left hcX)) (fun z hz => hper z (hcX hz)) hmid ht
  let m := w a b c
  have hneg : m < 0 := (hmin x hx y t ht).trans_lt hbad
  -- A strict time slack first excludes every interior point from the minimizing set.
  have hint {g : ℝ → ℝ} {z j τ k : ℝ} (hz : z ∈ S.domX.interior) (hτ : τ ∈ I)
      (hg0 : ∀ x, 0 ≤ g x) (hg : ∀ᶠ x in 𝓝 z, HasDerivAt g k x)
      (hn : w z j τ + g z < 0)
      (hM : ∀ z' ∈ X, ∀ j' τ', τ' ∈ I → w z j τ + g z ≤ w z' j' τ' + g z') :
      η ≤ -(P.b1 z j * k) := by
    have hτ0 : t0 < τ := lt_of_le_of_ne hτ.1 (by
      intro he; subst τ; linarith [hini z (Ioo_subset_Icc_self hz) j, hg0 z])
    have hτ' : τ ∈ Ioc t0 tq := ⟨hτ0,hτ.2⟩
    have hd := ((hdt z hz j τ hτ').add_const (g z)).hasDerivWithinAt (s := Icc t0 τ)
    have htmin : IsMinOn (fun q => w z j q + g z) (Icc t0 τ) τ := fun q hq =>
      hM z (Ioo_subset_Icc_self hz) j q ⟨hq.1,hq.2.trans hτ.2⟩
    have htime := rightSlope hτ0 htmin hd
    have hmx : IsMinOn (fun q => w q j τ + g q) X z := fun q hq => hM q hq j τ hτ
    have hmy : IsLocalMin (fun q => w z q τ + g z) j :=
      Eventually.of_forall fun q => hM z (Ioo_subset_Icc_self hz) q τ hτ
    have hxx := windowInteriorAtMin P (J τ hτ).toInteriorJet2D hz hg
      ((hmx.of_subset Ioo_subset_Icc_self).isLocalMin (Ioo_mem_nhds hz.1 hz.2)) hmy
    have H := hP z hz j τ hτ' (by linarith [hg0 z])
    linarith only [htime,hxx,H]
  have hgap : m < w ac bc cc := by
    have H := hmin ac (hcX hac) bc cc hcct
    refine H.lt_of_ne ?_
    intro he
    have h := hint (g := fun _ => 0) (k := 0) (hci hac) hcct (fun _ => le_rfl)
      (Eventually.of_forall fun z => hasDerivAt_const z 0)
      (by rw [add_zero, ← he]; exact hneg) (fun z hz j τ hτ => by simpa [← he, m] using hmin z hz j τ hτ)
    simp at h
    linarith
  obtain ⟨C,hC⟩ := hB
  let K := |C| / (2 * rad)
  have hK : 0 ≤ K := div_nonneg (abs_nonneg _) (mul_nonneg two_pos.le hrad.le)
  let gap := min (-m) (w ac bc cc - m)
  have hgap' : 0 < gap := lt_min (neg_pos.mpr hneg) (sub_pos.mpr hgap)
  let δ := min ((gap / 2) / (|a - mid| + 1)) ((η / 2) / (K + 1))
  have hd₁ : 0 < |a - mid| + 1 := by positivity
  have hd₂ : 0 < K + 1 := by linarith
  have hδ : 0 < δ := lt_min (div_pos (half_pos hgap') hd₁) (div_pos (half_pos hη) hd₂)
  have hδα : δ * (|a - mid| + 1) ≤ gap / 2 := (le_div_iff₀ hd₁).mp (min_le_left _ _)
  have hδK : δ * (K + 1) ≤ η / 2 := (le_div_iff₀ hd₂).mp (min_le_right _ _)
  -- The central compact band has a positive gap from the old minimum. A small kink
  -- at its center excludes the Neumann endpoints and is affine at every candidate minimum.
  let g : ℝ → ℝ := fun z => δ * |z - mid|
  have hg (z : ℝ) : 0 ≤ g z := mul_nonneg hδ.le (abs_nonneg _)
  have hg' : Continuous g := by unfold g; fun_prop
  have hsmall : g a < gap := by dsimp [g]; rw [mul_add,mul_one] at hδα; linarith
  let W : ℝ → ℝ → ℝ → ℝ := fun z j τ => w z j τ + g z
  have hwc : ContinuousOn (fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2) (X ×ˢ (univ ×ˢ I)) :=
    hc.add (hg'.comp continuous_fst).continuousOn
  obtain ⟨z,hz,j,τ,hτ,hM⟩ := periodic_product_min_exists S.hLy isCompact_Icc isCompact_Icc hwc
    (fun z hz τ hτ => (hper z hz τ hτ).add (show Periodic (fun _ : ℝ => g z) S.periodY from fun _ => rfl)) hx ht
  have hma : W z j τ ≤ m + g a := hM a ha b c hct
  have hn : w z j τ + g z < 0 := hma.trans_lt (by linarith [hsmall.trans_le (min_le_left _ _)])
  have hnot : z ∉ Xc := by
    intro hz'
    have H := hminc z hz' j τ hτ
    have h' := hsmall.trans_le (min_le_right _ _)
    change w z j τ + g z ≤ m + g a at hma
    linarith [hg z]
  have haMid : S.domX.a < mid := by dsimp [mid]; linarith [S.domX.hab]
  have hbMid : mid < S.domX.b := by dsimp [mid]; linarith [S.domX.hab]
  have hgL {z : ℝ} (hz : z < mid) : HasDerivAt g (-δ) z := by
    have hd := (hasDerivAt_abs_neg (sub_neg.mpr hz)).comp z ((hasDerivAt_id z).sub_const mid)
    simpa [g, Function.comp_def, id_eq] using hd.const_mul δ
  have hgR {z : ℝ} (hz : mid < z) : HasDerivAt g δ z := by
    have hd := (hasDerivAt_abs_pos (sub_pos.mpr hz)).comp z ((hasDerivAt_id z).sub_const mid)
    simpa [g, Function.comp_def, id_eq] using hd.const_mul δ
  rcases closedCases hz with he | he | hi
  · subst z
    have hmx : IsMinOn (fun z => W z j τ) X S.domX.a := fun z hz => hM z hz j τ hτ
    have hsg := leftSlope S.domX.hab hmx (((J τ hτ).left j).add (hgL haMid).hasDerivWithinAt)
    linarith [hL j τ hτ (by linarith [hg S.domX.a])]
  · subst z
    have hmx : IsMinOn (fun z => W z j τ) X S.domX.b := fun z hz => hM z hz j τ hτ
    have hsg := rightSlope S.domX.hab hmx (((J τ hτ).right j).add (hgR hbMid).hasDerivWithinAt)
    linarith [hR j τ hτ (by linarith [hg S.domX.b])]
  · have hbnd {k : ℝ} (hk : k ^ 2 = 1) (hq : 2 * rad ≤ k * (2 * z - S.domX.a - S.domX.b)) :
        -(P.b1 z j * k) ≤ K := by
      by_contra! hb
      have hd := hC z hi j
      have hp := mul_lt_mul_of_pos_right hb (mul_pos two_pos hrad)
      have hr := mul_le_mul_of_nonneg_left hq (hK.trans hb.le)
      have hK_eq : K * (2 * rad) = |C| := div_mul_cancel₀ _ (mul_pos two_pos hrad).ne'
      rw [hK_eq] at hp
      have he : -(P.b1 z j * k) * (k * (2 * z - S.domX.a - S.domX.b)) =
          -P.b1 z j * (2 * z - S.domX.a - S.domX.b) := by linear_combination -(P.b1 z j) * (2*z-S.domX.a-S.domX.b) * hk
      rw [he] at hr
      linarith only [hd,hp,hr,le_abs_self C]
    have hcases : z < mid - rad ∨ mid + rad < z := by
      change ¬(mid - rad ≤ z ∧ z ≤ mid + rad) at hnot
      push Not at hnot
      exact (lt_or_ge z (mid - rad)).elim Or.inl (fun h => Or.inr (hnot h))
    rcases hcases with hq | hq
    · have hzm : z < mid := by linarith
      have hdg := (gt_mem_nhds hzm).mono fun _ hz => hgL hz
      have H := hint hi hτ hg hdg hn hM
      have hb := mul_le_mul_of_nonneg_left (hbnd (k := -1) (by norm_num) (by dsimp [mid] at hq; linarith)) hδ.le
      rw [mul_add,mul_one] at hδK
      ring_nf at H hb
      linarith only [H,hb,hδK,hη,hδ]
    · have hzm : mid < z := by linarith
      have hdg := (lt_mem_nhds hzm).mono fun _ hz => hgR hz
      have H := hint hi hτ hg hdg hn hM
      have hb := mul_le_mul_of_nonneg_left (hbnd (k := 1) (by norm_num) (by dsimp [mid] at hq; linarith)) hδ.le
      rw [mul_add,mul_one] at hδK
      ring_nf at H hb
      linarith only [H,hb,hδK,hη,hδ]

private theorem window_weighted_bound {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicWindowJet2D S t0 t1 u}
    {V : StripParabolicWindowJet2D S t0 t1 v} (ho : StripWindowOrder P Bl Br U V)
    (hb : StripQuadraticDriftBound S P.b1) {γ M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t0 t1 → v x y t < u x y t →
      γ * (u x y t - v x y t) ≤ P.reaction x y t (u x y t) - P.reaction x y t (v x y t))
    (hini : ∀ x ∈ S.domX.closed, ∀ y, 0 ≤ v x y t0 - u x y t0 + M) :
    ∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t0 t1 → 0 ≤ Real.exp (γ * (t - t0)) * (v x y t - u x y t) + M := by
  let E : ℝ → ℝ := fun τ => Real.exp (γ * (τ - t0))
  have he (τ : ℝ) : 0 < E τ := Real.exp_pos _
  have he0 : E t0 = 1 := by simp [E]
  have hce : Continuous E := by unfold E; fun_prop
  have hpre (x : ℝ) (hx : x ∈ S.domX.closed) (y tq : ℝ) (htq : tq ∈ Ico t0 t1) :
      0 ≤ E tq * (v x y tq - u x y tq) + M := by
    rcases htq.1.eq_or_lt with h0 | h0
    · subst tq; simpa only [he0, one_mul] using hini x hx y
    have hsub : Icc t0 tq ⊆ Icc t0 t1 := Icc_subset_Icc_right htq.2.le
    have hsub' : Ioc t0 tq ⊆ Ioo t0 t1 := fun _ h => ⟨h.1,h.2.trans_lt htq.2⟩
    by_contra! hbad
    let η := -(E tq * (v x y tq - u x y tq) + M) / (2 * (1 + (tq - t0)))
    have hη : 0 < η := div_pos (neg_pos.mpr hbad) (by linarith)
    let A : ℝ → ℝ := fun τ => M + η * (1 + (τ - t0))
    have hA (τ : ℝ) (hτ : t0 ≤ τ) : 0 ≤ A τ := add_nonneg hM (mul_nonneg hη.le (by linarith))
    let w : ℝ → ℝ → ℝ → ℝ := fun x y τ => E τ * (v x y τ - u x y τ) + A τ
    let wt : ℝ → ℝ → ℝ → ℝ := fun x y τ => E τ * (V.ut x y τ - U.ut x y τ + γ * (v x y τ - u x y τ)) + η
    let J (τ : ℝ) (hτ : τ ∈ Icc t0 tq) : StripSpaceJet2D S (fun x y => w x y τ) :=
      let U' := U.space τ (hsub hτ)
      let V' := V.space τ (hsub hτ)
      { ((V'.toInteriorJet2D.subJet U'.toInteriorJet2D).affineValue (E τ) (A τ)) with
        left := fun y => ((((V'.left y).sub (U'.left y)).const_mul (E τ)).add_const (A τ))
        right := fun y => ((((V'.right y).sub (U'.right y)).const_mul (E τ)).add_const (A τ)) }
    have hca : Continuous A := by unfold A; fun_prop
    have hwc : ContinuousOn (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2)
        (S.domX.closed ×ˢ (univ ×ˢ Icc t0 tq)) := by
      exact (((hce.comp continuous_snd.snd).continuousOn.mul (V.continuousOn.sub U.continuousOn)).add
        (hca.comp continuous_snd.snd).continuousOn).mono (prod_mono_right (prod_mono_right hsub))
    have hper (z : ℝ) (hz : z ∈ S.domX.closed) (τ : ℝ) (hτ : τ ∈ Icc t0 tq) :
        Periodic (fun y => w z y τ) S.periodY := by
      intro y
      dsimp [w]
      have hv : v z (y + S.periodY) τ = v z y τ := V.periodicY z hz τ (hsub hτ) y
      have hu : u z (y + S.periodY) τ = u z y τ := U.periodicY z hz τ (hsub hτ) y
      rw [hv, hu]
    have hdt (z : ℝ) (hz : z ∈ S.domX.interior) (y τ : ℝ) (hτ : τ ∈ Ioc t0 tq) :
        HasDerivAt (w z y) (wt z y τ) τ := by
      have hdE : HasDerivAt E (E τ * γ) τ := by
        simpa [E, id_eq] using (((hasDerivAt_id τ).sub_const t0).const_mul γ).exp
      have hdA : HasDerivAt A η τ := by
        simpa [A, id_eq] using ((((hasDerivAt_id τ).sub_const t0).const_add 1).const_mul η).const_add M
      refine ((hdE.mul ((V.dt z hz y τ (hsub' hτ)).sub (U.dt z hz y τ (hsub' hτ)))).add hdA).congr_deriv ?_
      unfold wt
      simp only [Pi.sub_apply]
      ring
    have hi (z : ℝ) (hz : z ∈ S.domX.closed) (y : ℝ) : 0 ≤ w z y t0 := by
      dsimp [w,A]
      rw [he0, one_mul, sub_self]
      linarith [hini z hz y]
    have hL (y τ : ℝ) (hτ : τ ∈ Icc t0 tq) (hn : w S.domX.a y τ < 0) :
        (J τ hτ).ux S.domX.a y ≤ 0 := by
      by_contra! hn'
      change 0 < E τ * ((V.space τ (hsub hτ)).ux S.domX.a y - (U.space τ (hsub hτ)).ux S.domX.a y) at hn'
      change E τ * (v S.domX.a y τ - u S.domX.a y τ) + A τ < 0 at hn
      exact weakBoundaryMinus hl (ho.left y τ (hsub hτ))
        (neg_of_mul_neg_right (by linarith [hA τ hτ.1]) (he τ).le) (pos_of_mul_pos_right hn' (he τ).le)
    have hR (y τ : ℝ) (hτ : τ ∈ Icc t0 tq) (hn : w S.domX.b y τ < 0) :
        0 ≤ (J τ hτ).ux S.domX.b y := by
      by_contra! hn'
      change E τ * ((V.space τ (hsub hτ)).ux S.domX.b y - (U.space τ (hsub hτ)).ux S.domX.b y) < 0 at hn'
      change E τ * (v S.domX.b y τ - u S.domX.b y τ) + A τ < 0 at hn
      exact weakBoundaryPlus hr (ho.right y τ (hsub hτ))
        (neg_of_mul_neg_right (by linarith [hA τ hτ.1]) (he τ).le) (neg_of_mul_neg_right hn' (he τ).le)
    have hP (z : ℝ) (hz : z ∈ S.domX.interior) (y τ : ℝ) (hτ : τ ∈ Ioc t0 tq) (hn : w z y τ < 0) :
        η ≤ wt z y τ + spatialLinear P (J τ (Ioc_subset_Icc_self hτ)).toInteriorJet2D z y := by
      change E τ * (v z y τ - u z y τ) + A τ < 0 at hn
      have huv : v z y τ < u z y τ := sub_neg.mp (neg_of_mul_neg_right (by linarith [hA τ hτ.1.le]) (he τ).le)
      have hres := ho.residual z hz y τ (hsub' hτ)
      have hsec := hc z hz y τ (hsub' hτ) huv
      let U' := (U.space τ (Ioo_subset_Icc_self (hsub' hτ))).toInteriorJet2D
      let V' := (V.space τ (Ioo_subset_Icc_self (hsub' hτ))).toInteriorJet2D
      have hlin : 0 ≤ V.ut z y τ - U.ut z y τ + γ * (v z y τ - u z y τ) +
          spatialLinear P (V'.subJet U') z y := by
        dsimp only [U',V',spatialLinear,InteriorJet2D.subJet]
        unfold Parabolic2DProblem.residualOn Parabolic2DProblem.parabolicResidual at hres
        ring_nf at hres hsec ⊢
        linarith only [hres,hsec]
      have h := mul_nonneg (he τ).le hlin
      dsimp only [U',V',spatialLinear,InteriorJet2D.subJet] at h
      dsimp only [wt, spatialLinear,J,InteriorJet2D.affineValue,InteriorJet2D.subJet]
      ring_nf at h ⊢
      linarith only [h]
    have hn := window_positive P hη J hwc hper hdt hi hL hR hP hb x hx y tq ⟨h0.le,le_rfl⟩
    change 0 ≤ E tq * (v x y tq - u x y tq) + A tq at hn
    have heq : η * (1 + (tq - t0)) = -(E tq * (v x y tq - u x y tq) + M) / 2 := by
      dsimp [η]
      field_simp [show 1 + (tq - t0) ≠ 0 by linarith]
    dsimp only [A] at hn
    linarith
  intro x hx y t ht
  rcases ht.1.eq_or_lt with heq | hlt
  · subst t
    change 0 ≤ E t0 * (v x y t0 - u x y t0) + M
    simpa only [he0, one_mul] using hini x hx y
  have hh : t0 < t1 := hlt.trans_le ht.2
  have hct : ContinuousOn (fun τ => E τ * (v x y τ - u x y τ) + M) (Icc t0 t1) := by
    have hmap : MapsTo (fun τ => (x,y,τ)) (Icc t0 t1) (S.domX.closed ×ˢ (univ ×ˢ Icc t0 t1)) :=
      fun _ h => ⟨hx,mem_univ _,h⟩
    have hcmap : Continuous (fun τ : ℝ => (x,y,τ)) := by fun_prop
    exact (hce.continuousOn.mul ((V.continuousOn.sub U.continuousOn).comp hcmap.continuousOn hmap)).add continuousOn_const
  have hcl : t ∈ closure (Ico t0 t1) := (closure_Ico hh.ne).symm ▸ ht
  exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
    ((hct t ht).mono Ico_subset_Icc_self) (hpre x hx y)

theorem strip_parabolic_window_comparison {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicWindowJet2D S t0 t1 u}
    {V : StripParabolicWindowJet2D S t0 t1 v} (ho : StripWindowOrder P Bl Br U V)
    (hb : StripQuadraticDriftBound S P.b1)
    (hm : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t0 t1 → v x y t < u x y t →
      P.reaction x y t (v x y t) ≤ P.reaction x y t (u x y t))
    (hini : ∀ x ∈ S.domX.closed, ∀ y, u x y t0 ≤ v x y t0) :
    ∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t0 t1 → u x y t ≤ v x y t := by
  intro x hx y t ht
  have h := window_weighted_bound P hl hr ho hb (γ := 0) (M := 0) le_rfl
    (fun z hz y τ hτ hv => by simpa using sub_nonneg.mpr (hm z hz y τ hτ hv))
    (fun z hz y => by simpa using sub_nonneg.mpr (hini z hz y)) x hx y t ht
  simpa using h

/-- The rate may have either sign; positive rate gives contraction. -/
theorem strip_parabolic_window_exp_contraction {S : Strip2D} (P : Parabolic2DProblem S.interior)
    {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
    {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicWindowJet2D S t0 t1 u}
    {V : StripParabolicWindowJet2D S t0 t1 v} (ho : StripWindowOrder P Bl Br U V)
    (ho' : StripWindowOrder P Bl Br V U) (hb : StripQuadraticDriftBound S P.b1) {γ M₀ : ℝ}
    (hγ : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t0 t1 → ∀ p q : ℝ, p < q →
      γ * (q - p) ≤ P.reaction x y t q - P.reaction x y t p)
    (hini : ∀ x ∈ S.domX.closed, ∀ y, |u x y t0 - v x y t0| ≤ M₀) :
    ∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t0 t1 → |u x y t - v x y t| ≤ M₀ * Real.exp (-γ * (t - t0)) := by
  intro x hx y t ht
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans (hini x hx y)
  have ha := window_weighted_bound P hl hr ho hb hM
    (fun z hz w τ hτ hv => hγ z hz w τ hτ _ _ hv)
    (fun z hz w => by linarith [(abs_le.mp (hini z hz w)).2]) x hx y t ht
  have hb' := window_weighted_bound P hl hr ho' hb hM
    (fun z hz w τ hτ hv => hγ z hz w τ hτ _ _ hv)
    (fun z hz w => by linarith [(abs_le.mp (hini z hz w)).1]) x hx y t ht
  have h₁ : Real.exp (γ * (t - t0)) * (u x y t - v x y t) ≤ M₀ := by linarith
  have h₂ : -(Real.exp (γ * (t - t0)) * (u x y t - v x y t)) ≤ M₀ := by linarith
  have hh : Real.exp (γ * (t - t0)) * |u x y t - v x y t| ≤ M₀ := by
    rw [← abs_of_pos (Real.exp_pos (γ * (t - t0))), ← abs_mul, abs_le]
    exact ⟨by linarith, h₁⟩
  have he := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-γ * (t - t0))).le
  have heq : Real.exp (γ * (t - t0)) * Real.exp (-γ * (t - t0)) = 1 := by
    rw [← Real.exp_add, show γ * (t - t0) + -γ * (t - t0) = 0 by ring, Real.exp_zero]
  calc
    |u x y t - v x y t| = (Real.exp (γ * (t - t0)) * |u x y t - v x y t|) * Real.exp (-γ * (t - t0)) := by
      rw [mul_right_comm, heq, one_mul]
    _ ≤ _ := he

end

-- Public axiom inventory

end M6a2D
