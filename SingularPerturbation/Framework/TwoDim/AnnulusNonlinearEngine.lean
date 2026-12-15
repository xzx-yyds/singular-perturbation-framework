/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.TwoDim.AnnulusFourierSeries
import SingularPerturbation.Framework.TwoDim.WeightedFourierAlgebra

/-!
# Nonlinear annulus engine: polar comparison, quasilinear barriers,
# polar/cartesian bridge, and weighted Fourier semilinear existence.
-/

set_option autoImplicit false

namespace M6a2D.NonlinearAnnulus

open M6a2D M6a2D.Nonlinear2D M7a1D Set Function Filter Real
open scoped Topology ContDiff BigOperators

noncomputable section

/-! ### Polar nonlinear residual and classical solutions -/

/-- Polar nonlinear RDA residual
`-ν*(u_rr + r⁻¹*u_r + r⁻²*u_θθ) + A₁(r,θ,u)*u_r + A₂(r,θ,u)*u_θ
   + B(r,θ,u) - F(r,θ)`. -/
def annulusPolarResidual (A : Annulus2D) (ν : ℝ)
    (A1 A2 : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (J : StripEllipticJet2D A.toStrip u) (r θ : ℝ) : ℝ :=
  -ν * J.uxx r θ - ν * r⁻¹ ^ 2 * J.uyy r θ +
    (A1 r θ (u r θ) - ν / r) * J.ux r θ + A2 r θ (u r θ) * J.uy r θ +
    B r θ (u r θ) - F r θ

/-- The same polar operator packaged as an `Elliptic2DProblem` on `A.toStrip.interior`
for semilinear drifts independent of `u`. -/
def annulusPolarProblem (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    (ar aθ : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    Elliptic2DProblem A.toStrip.interior where
  a11 _ _ := ν
  a22 r _ := ν * r⁻¹ ^ 2
  b1 r θ := ar r θ - ν / r
  b2 := aθ
  reaction := B
  source := F
  ha11_pos _ _ _ := hν
  ha22_pos _ _ hr := mul_pos hν (sq_pos_of_pos (inv_pos.mpr (A.hr1.trans hr.1.1)))

theorem annulusPolarResidual_eq_residualOn (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    (ar aθ : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (J : StripEllipticJet2D A.toStrip u) (r θ : ℝ) :
    annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ) B F u J r θ =
      (annulusPolarProblem A hν ar aθ B F).residualOn J.toInteriorJet2D r θ := rfl

/-- Classical nonlinear solution on the periodic annulus with Dirichlet traces. -/
structure AnnulusNonlinearSolution (A : Annulus2D) (ν : ℝ)
    (A1 A2 : ℝ → ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (G H : ℝ → ℝ) (u : ℝ → ℝ → ℝ) where
  jet : StripEllipticJet2D A.toStrip u
  residual : ∀ r ∈ A.domR.interior, ∀ θ,
    annulusPolarResidual A ν A1 A2 B F u jet r θ = 0
  left : ∀ θ, u A.r1 θ = G θ
  right : ∀ θ, u A.r2 θ = H θ

/-! ### Classical jet operations on the annulus -/

/-- Sum of two classical annulus jets. -/
def annulusJetAdd {A : Annulus2D} {u v : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D A.toStrip u) (V : StripEllipticJet2D A.toStrip v) :
    StripEllipticJet2D A.toStrip (fun r θ => u r θ + v r θ) where
  ux r θ := U.ux r θ + V.ux r θ
  uxx r θ := U.uxx r θ + V.uxx r θ
  uy r θ := U.uy r θ + V.uy r θ
  uyy r θ := U.uyy r θ + V.uyy r θ
  dx r θ h := (U.dx r θ h).add (V.dx r θ h)
  dxx r θ h := (U.dxx r θ h).add (V.dxx r θ h)
  dy r θ h := (U.dy r θ h).add (V.dy r θ h)
  dyy r θ h := (U.dyy r θ h).add (V.dyy r θ h)
  left θ := (U.left θ).add (V.left θ)
  right θ := (U.right θ).add (V.right θ)
  continuousOn := U.continuousOn.add V.continuousOn
  periodicY r hr θ := congrArg₂ (· + ·) (U.periodicY r hr θ) (V.periodicY r hr θ)

/-- Negation of a classical annulus jet. -/
def annulusJetNeg {A : Annulus2D} {u : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D A.toStrip u) :
    StripEllipticJet2D A.toStrip (fun r θ => -u r θ) where
  ux r θ := -U.ux r θ
  uxx r θ := -U.uxx r θ
  uy r θ := -U.uy r θ
  uyy r θ := -U.uyy r θ
  dx r θ h := (U.dx r θ h).neg
  dxx r θ h := (U.dxx r θ h).neg
  dy r θ h := (U.dy r θ h).neg
  dyy r θ h := (U.dyy r θ h).neg
  left θ := (U.left θ).neg
  right θ := (U.right θ).neg
  continuousOn := U.continuousOn.neg
  periodicY r hr θ := congrArg Neg.neg (U.periodicY r hr θ)

/-- Difference of two classical annulus jets. -/
def annulusJetSub {A : Annulus2D} {u v : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D A.toStrip u) (V : StripEllipticJet2D A.toStrip v) :
    StripEllipticJet2D A.toStrip (fun r θ => u r θ - v r θ) :=
  annulusJetAdd U (annulusJetNeg V)

/-- Translate a classical annulus jet by a constant. -/
def annulusJetTranslate {A : Annulus2D} {u : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D A.toStrip u) (q : ℝ) :
    StripEllipticJet2D A.toStrip (fun r θ => u r θ + q) where
  ux := U.ux
  uxx := U.uxx
  uy := U.uy
  uyy := U.uyy
  dx r θ h := (U.dx r θ h).add_const q
  dxx := U.dxx
  dy r θ h := (U.dy r θ h).add_const q
  dyy := U.dyy
  left θ := (U.left θ).add_const q
  right θ := (U.right θ).add_const q
  continuousOn := U.continuousOn.add continuousOn_const
  periodicY r hr θ := congrArg (· + q) (U.periodicY r hr θ)

/-- Classical annulus jet for a purely radial function. -/
def annulusJetOfRadial (A : Annulus2D) (f f' f'' : ℝ → ℝ)
    (h1 : ∀ r, HasDerivAt f (f' r) r)
    (h2 : ∀ r, HasDerivAt f' (f'' r) r) :
    StripEllipticJet2D A.toStrip (fun r _ => f r) where
  ux r _ := f' r
  uxx r _ := f'' r
  uy _ _ := 0
  uyy _ _ := 0
  dx r θ _ := h1 r
  dxx r θ _ := h2 r
  dy r θ _ := hasDerivAt_const θ (f r)
  dyy r θ _ := hasDerivAt_const θ (0 : ℝ)
  left θ := (h1 A.r1).hasDerivWithinAt
  right θ := (h1 A.r2).hasDerivWithinAt
  continuousOn := by
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun r => (h1 r).continuousAt
    exact (hf.comp continuous_fst).continuousOn
  periodicY _ _ _ := rfl

theorem annulusJet_local_derivs {A : Annulus2D} {v : ℝ → ℝ → ℝ}
    (J : StripEllipticJet2D A.toStrip v) {r θ : ℝ} (hp : (r, θ) ∈ A.toStrip.interior) :
    J.ux r θ = deriv (fun z => v z θ) r ∧
      J.uxx r θ = deriv (deriv (fun z => v z θ)) r ∧
      J.uy r θ = deriv (v r) θ ∧
      J.uyy r θ = deriv (deriv (v r)) θ := by
  have ho : IsOpen A.toStrip.interior := isOpen_Ioo.prod isOpen_univ
  have hx : ∀ᶠ z in 𝓝 r, (z, θ) ∈ A.toStrip.interior :=
    ((continuous_id.prodMk continuous_const).continuousAt) (ho.mem_nhds hp)
  have hy : ∀ᶠ z in 𝓝 θ, (r, z) ∈ A.toStrip.interior :=
    ((continuous_const.prodMk continuous_id).continuousAt) (ho.mem_nhds hp)
  have ex : (fun z => J.ux z θ) =ᶠ[𝓝 r] deriv (fun z => v z θ) :=
    hx.mono fun z hz => (J.dx z θ hz).deriv.symm
  have ey : J.uy r =ᶠ[𝓝 θ] deriv (v r) :=
    hy.mono fun z hz => (J.dy r z hz).deriv.symm
  exact ⟨(J.dx r θ hp).deriv.symm, (J.dxx r θ hp).deriv.symm.trans ex.deriv_eq,
    (J.dy r θ hp).deriv.symm, (J.dyy r θ hp).deriv.symm.trans ey.deriv_eq⟩

/-! ### Semilinear comparison, uniqueness, and error bounds -/

theorem annulus_semilinear_comparison (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    {ar aθ : ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    {U : StripEllipticJet2D A.toStrip u} {V : StripEllipticJet2D A.toStrip v}
    (hres : ∀ r ∈ A.domR.interior, ∀ θ,
      annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ) B F u U r θ ≤
        annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ) B F v V r θ)
    (hleft : ∀ θ, u A.r1 θ ≤ v A.r1 θ)
    (hright : ∀ θ, u A.r2 θ ≤ v A.r2 θ)
    (hmono : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, z < w → B r θ z < B r θ w) :
    ∀ r ∈ A.domR.closed, ∀ θ, u r θ ≤ v r θ := by
  let P := annulusPolarProblem A hν ar aθ B F
  let Bl := M6a2D.AdvectiveAnnulus.annulusEdge A G
  let Br := M6a2D.AdvectiveAnnulus.annulusEdge A H
  have ho : StripEllipticOrder P Bl Br U V := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr θ
      exact hres r hr θ
    · intro θ
      dsimp only [Bl]
      simp only [M6a2D.AdvectiveAnnulus.annulusEdge, BoundaryOp2D.dirichlet,
        BoundaryOp2D.evalMinus, BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft,
        one_mul, zero_mul, sub_zero, Annulus2D.toStrip, Annulus2D.domR]
      linarith [hleft θ]
    · intro θ
      dsimp only [Br]
      simp only [M6a2D.AdvectiveAnnulus.annulusEdge, BoundaryOp2D.dirichlet,
        BoundaryOp2D.evalPlus, BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight,
        one_mul, zero_mul, add_zero, Annulus2D.toStrip, Annulus2D.domR]
      linarith [hright θ]
  intro r hr θ
  exact strip_elliptic_comparison P ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩ ho
    (fun r hr θ hlt => hmono r hr θ (v r θ) (u r θ) hlt) r hr θ

theorem annulus_semilinear_uniqueness (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    {ar aθ : ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : AnnulusNonlinearSolution A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
      B F G H u)
    (hv : AnnulusNonlinearSolution A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
      B F G H v)
    (hmono : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, z < w → B r θ z < B r θ w) :
    ∀ r ∈ A.domR.closed, ∀ θ, u r θ = v r θ := by
  have hle : ∀ r ∈ A.domR.closed, ∀ θ, u r θ ≤ v r θ := by
    refine annulus_semilinear_comparison A hν
      (ar := ar) (aθ := aθ) (B := B) (F := F) (G := G) (H := H)
      (U := hu.jet) (V := hv.jet) ?_ ?_ ?_ hmono
    · intro r hr θ
      rw [hu.residual r hr θ, hv.residual r hr θ]
    · intro θ
      rw [hu.left θ, hv.left θ]
    · intro θ
      rw [hu.right θ, hv.right θ]
  have hge : ∀ r ∈ A.domR.closed, ∀ θ, v r θ ≤ u r θ := by
    refine annulus_semilinear_comparison A hν
      (ar := ar) (aθ := aθ) (B := B) (F := F) (G := G) (H := H)
      (U := hv.jet) (V := hu.jet) ?_ ?_ ?_ hmono
    · intro r hr θ
      rw [hu.residual r hr θ, hv.residual r hr θ]
    · intro θ
      rw [hv.left θ, hu.left θ]
    · intro θ
      rw [hv.right θ, hu.right θ]
  intro r hr θ
  exact le_antisymm (hle r hr θ) (hge r hr θ)

theorem annulus_semilinear_dirichlet_error_bound (A : Annulus2D) {ν c0 δ : ℝ}
    (hν : 0 < ν) (hc0 : 0 < c0) (hδ : 0 ≤ δ)
    {ar aθ : ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : AnnulusNonlinearSolution A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
      B F G H u)
    (V : StripEllipticJet2D A.toStrip v)
    (hB : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, w ≤ z →
      c0 * (z - w) ≤ B r θ z - B r θ w)
    (hres : ∀ r ∈ A.domR.interior, ∀ θ,
      |annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
        B F v V r θ| ≤ c0 * δ)
    (h0 : ∀ θ, |v A.r1 θ - G θ| ≤ δ)
    (h1 : ∀ θ, |v A.r2 θ - H θ| ≤ δ) :
    ∀ r ∈ A.domR.closed, ∀ θ, |u r θ - v r θ| ≤ δ := by
  have hmono : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, z < w → B r θ z < B r θ w := by
    intro r hr θ z w hzw
    have hlb := hB r hr θ w z hzw.le
    have hpos : 0 < c0 * (w - z) := mul_pos hc0 (sub_pos.mpr hzw)
    linarith
  have hupper : ∀ r ∈ A.domR.closed, ∀ θ, u r θ ≤ v r θ + δ := by
    let Vp := annulusJetTranslate V δ
    refine annulus_semilinear_comparison A hν
      (ar := ar) (aθ := aθ) (B := B) (F := F) (G := G) (H := H)
      (U := hu.jet) (V := Vp) ?_ ?_ ?_ hmono
    · intro r hr θ
      have hv := (abs_le.mp (hres r hr θ)).1
      have hdiff : v r θ ≤ v r θ + δ := le_add_of_nonneg_right hδ
      have hm := hB r hr θ (v r θ + δ) (v r θ) hdiff
      have hBinc : c0 * δ ≤ B r θ (v r θ + δ) - B r θ (v r θ) := by
        simpa only [add_sub_cancel_left] using hm
      have hres' : annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
          B F (fun z w => v z w + δ) Vp r θ =
          annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
            B F v V r θ + (B r θ (v r θ + δ) - B r θ (v r θ)) := by
        unfold annulusPolarResidual
        dsimp only [Vp, annulusJetTranslate]
        ring
      have hlu : annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
          B F u hu.jet r θ = 0 := hu.residual r hr θ
      rw [hlu, hres']
      linarith
    · intro θ
      have hv := (abs_le.mp (h0 θ)).1
      rw [hu.left θ]
      change G θ ≤ v A.r1 θ + δ
      linarith
    · intro θ
      have hv := (abs_le.mp (h1 θ)).1
      rw [hu.right θ]
      change H θ ≤ v A.r2 θ + δ
      linarith
  have hlower : ∀ r ∈ A.domR.closed, ∀ θ, v r θ - δ ≤ u r θ := by
    let Vm := annulusJetTranslate V (-δ)
    refine annulus_semilinear_comparison A hν
      (ar := ar) (aθ := aθ) (B := B) (F := F) (G := G) (H := H)
      (U := Vm) (V := hu.jet) ?_ ?_ ?_ hmono
    · intro r hr θ
      have hv := (abs_le.mp (hres r hr θ)).2
      have hdiff : v r θ - δ ≤ v r θ := sub_le_self _ hδ
      have hm := hB r hr θ (v r θ) (v r θ - δ) hdiff
      have hBdec : c0 * δ ≤ B r θ (v r θ) - B r θ (v r θ - δ) := by
        simpa only [sub_sub_cancel] using hm
      have hres' : annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
          B F (fun z w => v z w - δ) Vm r θ =
          annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
            B F v V r θ + (B r θ (v r θ - δ) - B r θ (v r θ)) := by
        unfold annulusPolarResidual
        dsimp only [Vm, annulusJetTranslate]
        ring
      have hlu : annulusPolarResidual A ν (fun r θ _ => ar r θ) (fun r θ _ => aθ r θ)
          B F u hu.jet r θ = 0 := hu.residual r hr θ
      rw [hlu, hres']
      linarith
    · intro θ
      have hv := (abs_le.mp (h0 θ)).2
      rw [hu.left θ]
      change v A.r1 θ - δ ≤ G θ
      linarith
    · intro θ
      have hv := (abs_le.mp (h1 θ)).2
      rw [hu.right θ]
      change v A.r2 θ - δ ≤ H θ
      linarith
  intro r hr θ
  have h1' := hupper r hr θ
  have h2' := hlower r hr θ
  have hval : v r θ + -δ = v r θ - δ := by ring
  rw [← hval] at h2'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Quasilinear barrier comparison with known-barrier gradients -/

theorem annulus_localMaxSigns {f d : ℝ → ℝ} {dd : ℝ} {x₀ : ℝ} (hm : IsLocalMax f x₀)
    (hx : HasDerivAt f (d x₀) x₀)
    (hnear : ∀ᶠ z in 𝓝 x₀, HasDerivAt f (d z) z)
    (hdd : HasDerivAt d dd x₀) : d x₀ = 0 ∧ dd ≤ 0 := by
  have hz : d x₀ = 0 := hm.hasDerivAt_eq_zero hx
  refine ⟨hz, le_of_not_gt fun hpos => ?_⟩
  have he : deriv f =ᶠ[𝓝 x₀] d := hnear.mono fun _ h => h.deriv
  have hder : deriv (deriv f) x₀ = dd := (hdd.congr_of_eventuallyEq he).deriv
  have hz' : deriv f x₀ = 0 := by rw [hx.deriv, hz]
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := deriv f) (x₀ := x₀) (by linarith : 0 < deriv (deriv f) x₀) hz'
  have hpos' : ∀ᶠ z in 𝓝[>] x₀, deriv f z > 0 :=
    deriv_pos_right_of_sign_deriv (nhdsWithin_le_nhds hsign)
  have hev : ∀ᶠ z in 𝓝[>] x₀, HasDerivAt f (d z) z ∧ f z ≤ f x₀ ∧ deriv f z > 0 := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      (hm.filter_mono nhdsWithin_le_nhds), hpos'] with z hz' hmax hdz
    exact ⟨hz', hmax, hdz⟩
  obtain ⟨b, hxb, H⟩ := (nhdsGT_basis x₀).eventually_iff.mp hev
  let y := (x₀ + b) / 2
  have hxy : x₀ < y := by dsimp [y]; linarith
  have hyb : y < b := by dsimp [y]; linarith
  have hc : ContinuousOn f (Icc x₀ y) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hlt
    · exact hx.continuousAt.continuousWithinAt
    · have hbd : z < b := lt_of_le_of_lt hz.2 hyb
      exact (H ⟨hlt, hbd⟩).1.continuousAt.continuousWithinAt
  obtain ⟨z, hz', hsl⟩ := exists_deriv_eq_slope f hxy hc
    (fun z hz' => (H ⟨hz'.1, lt_trans hz'.2 hyb⟩).1.differentiableAt.differentiableWithinAt)
  have hderpos : deriv f z > 0 := (H ⟨hz'.1, lt_trans hz'.2 hyb⟩).2.2
  have hnum : f y - f x₀ ≤ 0 := sub_nonpos.mpr (H ⟨hxy, hyb⟩).2.1
  have hden : 0 < y - x₀ := sub_pos.mpr hxy
  have hsl' : (f y - f x₀) / (y - x₀) > 0 := hsl ▸ hderpos
  exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hnum hden.le) hsl'

theorem toIcoMod_periodic_eq {f : ℝ → ℝ} {L : ℝ} {hL : 0 < L} (hf : Periodic f L) (x : ℝ) :
    f (toIcoMod hL 0 x) = f x := by
  have hx : toIcoMod hL 0 x + toIcoDiv hL 0 x • L = x :=
    toIcoMod_add_toIcoDiv_zsmul hL 0 x
  have hstep : f (toIcoMod hL 0 x + toIcoDiv hL 0 x • L) = f (toIcoMod hL 0 x) :=
    (hf.zsmul (toIcoDiv hL 0 x)) _
  rw [hx] at hstep
  exact hstep.symm

theorem annulus_quasilinear_compare_generic (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    {A1 A2 : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D A.toStrip u) (V' : StripEllipticJet2D A.toStrip v)
    (hres : ∀ r ∈ A.domR.interior, ∀ θ,
      annulusPolarResidual A ν A1 A2 B F u U r θ ≤
        annulusPolarResidual A ν A1 A2 B F v V' r θ)
    (hleft : ∀ θ, u A.r1 θ ≤ v A.r1 θ)
    (hright : ∀ θ, u A.r2 θ ≤ v A.r2 θ)
    (hmargin : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, w < z →
      B r θ z - B r θ w >
        |A1 r θ z - A1 r θ w| * |V'.ux r θ| +
          |A2 r θ z - A2 r θ w| * |V'.uy r θ|) :
    ∀ r ∈ A.domR.closed, ∀ θ, u r θ ≤ v r θ := by
  intro r₀ hr₀ θ₀
  by_contra! hbad
  let w : ℝ → ℝ → ℝ := fun r θ => u r θ - v r θ
  have hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) A.toStrip.closed :=
    U.continuousOn.sub V'.continuousOn
  have hper : ∀ r ∈ A.domR.closed, Periodic (w r) A.toStrip.periodY :=
    fun r hr => (U.periodicY r hr).sub (V'.periodicY r hr)
  have hpos : 0 < w r₀ θ₀ := by dsimp [w]; linarith
  -- Reuse the periodic extremum principle directly via strip_elliptic-style maximum argument.
  let K : Set (ℝ × ℝ) := A.domR.closed ×ˢ Icc 0 A.toStrip.periodY
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ A.toStrip.closed := prod_mono_right (subset_univ _)
  have hm (z : ℝ) : toIcoMod A.toStrip.hLy 0 z ∈ Icc 0 A.toStrip.periodY :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' A.toStrip.hLy z)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := hK.exists_isMaxOn
    ⟨(r₀, toIcoMod A.toStrip.hLy 0 θ₀), hr₀, hm θ₀⟩ (hcont.mono hsub)
  have hwpos : 0 < w a b := by
    have hle : w r₀ (toIcoMod A.toStrip.hLy 0 θ₀) ≤ w a b :=
      hmax (show (r₀, toIcoMod A.toStrip.hLy 0 θ₀) ∈ K from ⟨hr₀, hm θ₀⟩)
    have hmod' : w r₀ (toIcoMod A.toStrip.hLy 0 θ₀) = w r₀ θ₀ :=
      toIcoMod_periodic_eq (hper r₀ hr₀) θ₀
    linarith
  have hmaxall : ∀ r ∈ A.domR.closed, ∀ θ, w r θ ≤ w a b := by
    intro r hr θ
    have hle : w r (toIcoMod A.toStrip.hLy 0 θ) ≤ w a b :=
      hmax (show (r, toIcoMod A.toStrip.hLy 0 θ) ∈ K from ⟨hr, hm θ⟩)
    have hmod' : w r (toIcoMod A.toStrip.hLy 0 θ) = w r θ :=
      toIcoMod_periodic_eq (hper r hr) θ
    linarith
  have hbndl : ∀ θ, w A.r1 θ ≤ 0 := fun θ => by
    dsimp [w]; exact sub_nonpos.mpr (hleft θ)
  have hbndr : ∀ θ, w A.r2 θ ≤ 0 := fun θ => by
    dsimp [w]; exact sub_nonpos.mpr (hright θ)
  have hai : a ∈ A.domR.interior := by
    refine ⟨lt_of_le_of_ne hab.1.1 ?_, lt_of_le_of_ne hab.1.2 ?_⟩
    · intro heq
      have hb : w a b ≤ 0 := by
        rw [← heq]
        exact hbndl b
      linarith
    · intro heq
      have hb : w a b ≤ 0 := by
        rw [heq]
        exact hbndr b
      linarith
  have hmaxx : IsLocalMax (fun z => w z b) a := by
    change ∀ᶠ z in 𝓝 a, w z b ≤ w a b
    filter_upwards [Ioo_mem_nhds hai.1 hai.2] with z hz
    exact hmaxall z (Ioo_subset_Icc_self hz) b
  have hmaxy : IsLocalMax (w a) b := by
    change ∀ᶠ z in 𝓝 b, w a z ≤ w a b
    filter_upwards with z
    exact hmaxall a hab.1 z
  -- local maximum of r-profile gives derivative zero and second derivative nonpositive
  have hdx := annulus_localMaxSigns (f := fun z => w z b)
    (d := fun z => U.ux z b - V'.ux z b)
    (dd := U.uxx a b - V'.uxx a b) hmaxx
    ((U.dx a b ⟨hai, mem_univ _⟩).sub (V'.dx a b ⟨hai, mem_univ _⟩))
    (by
      have hi := Ioo_mem_nhds hai.1 hai.2
      filter_upwards [hi] with z hz
      exact (U.dx z b ⟨hz, mem_univ _⟩).sub (V'.dx z b ⟨hz, mem_univ _⟩))
    ((U.dxx a b ⟨hai, mem_univ _⟩).sub (V'.dxx a b ⟨hai, mem_univ _⟩))
  have hdy := annulus_localMaxSigns (f := w a)
    (d := fun z => U.uy a z - V'.uy a z)
    (dd := U.uyy a b - V'.uyy a b) hmaxy
    ((U.dy a b ⟨hai, mem_univ _⟩).sub (V'.dy a b ⟨hai, mem_univ _⟩))
    (Eventually.of_forall fun z =>
      (U.dy a z ⟨hai, mem_univ _⟩).sub (V'.dy a z ⟨hai, mem_univ _⟩))
    ((U.dyy a b ⟨hai, mem_univ _⟩).sub (V'.dyy a b ⟨hai, mem_univ _⟩))
  have hux_eq : U.ux a b = V'.ux a b := sub_eq_zero.mp hdx.1
  have huy_eq : U.uy a b = V'.uy a b := sub_eq_zero.mp hdy.1
  have huxx_le : U.uxx a b ≤ V'.uxx a b := sub_nonpos.mp hdx.2
  have huyy_le : U.uyy a b ≤ V'.uyy a b := sub_nonpos.mp hdy.2
  have hz_gt : v a b < u a b := by dsimp [w] at hwpos; linarith
  have hm := hmargin a hai b (u a b) (v a b) hz_gt
  have hr0 : 0 < a := A.hr1.trans_le hai.1.le
  have hdiff1 : |A1 a b (u a b) - A1 a b (v a b)| * |V'.ux a b| =
      |A1 a b (u a b) - A1 a b (v a b)| * |U.ux a b| := by rw [hux_eq]
  have hdiff2 : |A2 a b (u a b) - A2 a b (v a b)| * |V'.uy a b| =
      |A2 a b (u a b) - A2 a b (v a b)| * |U.uy a b| := by rw [huy_eq]
  have hlin : -(|A1 a b (u a b) - A1 a b (v a b)| * |U.ux a b| +
      |A2 a b (u a b) - A2 a b (v a b)| * |U.uy a b|) ≤
      (A1 a b (u a b) - A1 a b (v a b)) * U.ux a b +
        (A2 a b (u a b) - A2 a b (v a b)) * U.uy a b := by
    have h1 : -(|A1 a b (u a b) - A1 a b (v a b)| * |U.ux a b|) ≤
        (A1 a b (u a b) - A1 a b (v a b)) * U.ux a b := by
      have := neg_abs_le ((A1 a b (u a b) - A1 a b (v a b)) * U.ux a b)
      rwa [abs_mul] at this
    have h2 : -(|A2 a b (u a b) - A2 a b (v a b)| * |U.uy a b|) ≤
        (A2 a b (u a b) - A2 a b (v a b)) * U.uy a b := by
      have := neg_abs_le ((A2 a b (u a b) - A2 a b (v a b)) * U.uy a b)
      rwa [abs_mul] at this
    linarith
  have hdiff_res : -ν * (U.uxx a b - V'.uxx a b) ≥ 0 := by
    nlinarith [hν, huxx_le]
  have hdiff_res2 : -(ν * a⁻¹ ^ 2) * (U.uyy a b - V'.uyy a b) ≥ 0 := by
    have hcoef : 0 ≤ ν * a⁻¹ ^ 2 := mul_nonneg hν.le (sq_nonneg _)
    nlinarith [hcoef, huyy_le]
  have hdrift : (A1 a b (u a b) - ν / a) * U.ux a b -
        (A1 a b (v a b) - ν / a) * V'.ux a b =
      (A1 a b (u a b) - A1 a b (v a b)) * U.ux a b := by
    rw [hux_eq]; ring
  have hdrift2 : A2 a b (u a b) * U.uy a b - A2 a b (v a b) * V'.uy a b =
      (A2 a b (u a b) - A2 a b (v a b)) * U.uy a b := by
    rw [huy_eq]; ring
  have hstrict : 0 <
      annulusPolarResidual A ν A1 A2 B F u U a b -
        annulusPolarResidual A ν A1 A2 B F v V' a b := by
    have hm' := hm
    rw [hdiff1, hdiff2] at hm'
    unfold annulusPolarResidual
    linarith [hlin, hdiff_res, hdiff_res2, hm', hdrift, hdrift2]
  have hle := hres a hai b
  linarith

theorem annulus_quasilinear_barrier_comparison (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    {A1 A2 : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u b : ℝ → ℝ → ℝ}
    (hu : AnnulusNonlinearSolution A ν A1 A2 B F G H u)
    (Bbar : StripEllipticJet2D A.toStrip b)
    (hres : ∀ r ∈ A.domR.interior, ∀ θ,
      0 ≤ annulusPolarResidual A ν A1 A2 B F b Bbar r θ)
    (hleft : ∀ θ, G θ ≤ b A.r1 θ)
    (hright : ∀ θ, H θ ≤ b A.r2 θ)
    (hmargin : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, w < z →
      B r θ z - B r θ w >
        |A1 r θ z - A1 r θ w| * |Bbar.ux r θ| +
          |A2 r θ z - A2 r θ w| * |Bbar.uy r θ|) :
    ∀ r ∈ A.domR.closed, ∀ θ, u r θ ≤ b r θ := by
  refine annulus_quasilinear_compare_generic A hν (F := F) (u := u) (v := b) hu.jet Bbar ?_ ?_ ?_ hmargin
  · intro r hr θ
    rw [hu.residual r hr θ]
    exact hres r hr θ
  · intro θ
    rw [hu.left θ]
    exact hleft θ
  · intro θ
    rw [hu.right θ]
    exact hright θ

theorem annulus_quasilinear_compare_generic_first (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    {A1 A2 : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ}
    (U : StripEllipticJet2D A.toStrip u) (V' : StripEllipticJet2D A.toStrip v)
    (hres : ∀ r ∈ A.domR.interior, ∀ θ,
      annulusPolarResidual A ν A1 A2 B F u U r θ ≤
        annulusPolarResidual A ν A1 A2 B F v V' r θ)
    (hleft : ∀ θ, u A.r1 θ ≤ v A.r1 θ)
    (hright : ∀ θ, u A.r2 θ ≤ v A.r2 θ)
    (hmargin : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, w < z →
      B r θ z - B r θ w >
        |A1 r θ z - A1 r θ w| * |U.ux r θ| +
          |A2 r θ z - A2 r θ w| * |U.uy r θ|) :
    ∀ r ∈ A.domR.closed, ∀ θ, u r θ ≤ v r θ := by
  intro r₀ hr₀ θ₀
  by_contra! hbad
  let w : ℝ → ℝ → ℝ := fun r θ => u r θ - v r θ
  have hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) A.toStrip.closed :=
    U.continuousOn.sub V'.continuousOn
  have hper : ∀ r ∈ A.domR.closed, Periodic (w r) A.toStrip.periodY :=
    fun r hr => (U.periodicY r hr).sub (V'.periodicY r hr)
  have hpos : 0 < w r₀ θ₀ := by dsimp [w]; linarith
  let K : Set (ℝ × ℝ) := A.domR.closed ×ˢ Icc 0 A.toStrip.periodY
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ A.toStrip.closed := prod_mono_right (subset_univ _)
  have hm (z : ℝ) : toIcoMod A.toStrip.hLy 0 z ∈ Icc 0 A.toStrip.periodY :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' A.toStrip.hLy z)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := hK.exists_isMaxOn
    ⟨(r₀, toIcoMod A.toStrip.hLy 0 θ₀), hr₀, hm θ₀⟩ (hcont.mono hsub)
  have hwpos : 0 < w a b := by
    have hle : w r₀ (toIcoMod A.toStrip.hLy 0 θ₀) ≤ w a b :=
      hmax (show (r₀, toIcoMod A.toStrip.hLy 0 θ₀) ∈ K from ⟨hr₀, hm θ₀⟩)
    have hmod' : w r₀ (toIcoMod A.toStrip.hLy 0 θ₀) = w r₀ θ₀ :=
      toIcoMod_periodic_eq (hper r₀ hr₀) θ₀
    linarith
  have hmaxall : ∀ r ∈ A.domR.closed, ∀ θ, w r θ ≤ w a b := by
    intro r hr θ
    have hle : w r (toIcoMod A.toStrip.hLy 0 θ) ≤ w a b :=
      hmax (show (r, toIcoMod A.toStrip.hLy 0 θ) ∈ K from ⟨hr, hm θ⟩)
    have hmod' : w r (toIcoMod A.toStrip.hLy 0 θ) = w r θ :=
      toIcoMod_periodic_eq (hper r hr) θ
    linarith
  have hbndl : ∀ θ, w A.r1 θ ≤ 0 := fun θ => by
    dsimp [w]; exact sub_nonpos.mpr (hleft θ)
  have hbndr : ∀ θ, w A.r2 θ ≤ 0 := fun θ => by
    dsimp [w]; exact sub_nonpos.mpr (hright θ)
  have hai : a ∈ A.domR.interior := by
    refine ⟨lt_of_le_of_ne hab.1.1 ?_, lt_of_le_of_ne hab.1.2 ?_⟩
    · intro heq
      have hb : w a b ≤ 0 := by
        rw [← heq]
        exact hbndl b
      linarith
    · intro heq
      have hb : w a b ≤ 0 := by
        rw [heq]
        exact hbndr b
      linarith
  have hmaxx : IsLocalMax (fun z => w z b) a := by
    change ∀ᶠ z in 𝓝 a, w z b ≤ w a b
    filter_upwards [Ioo_mem_nhds hai.1 hai.2] with z hz
    exact hmaxall z (Ioo_subset_Icc_self hz) b
  have hmaxy : IsLocalMax (w a) b := by
    change ∀ᶠ z in 𝓝 b, w a z ≤ w a b
    filter_upwards with z
    exact hmaxall a hab.1 z
  have hdx := annulus_localMaxSigns (f := fun z => w z b)
    (d := fun z => U.ux z b - V'.ux z b)
    (dd := U.uxx a b - V'.uxx a b) hmaxx
    ((U.dx a b ⟨hai, mem_univ _⟩).sub (V'.dx a b ⟨hai, mem_univ _⟩))
    (by
      have hi := Ioo_mem_nhds hai.1 hai.2
      filter_upwards [hi] with z hz
      exact (U.dx z b ⟨hz, mem_univ _⟩).sub (V'.dx z b ⟨hz, mem_univ _⟩))
    ((U.dxx a b ⟨hai, mem_univ _⟩).sub (V'.dxx a b ⟨hai, mem_univ _⟩))
  have hdy := annulus_localMaxSigns (f := w a)
    (d := fun z => U.uy a z - V'.uy a z)
    (dd := U.uyy a b - V'.uyy a b) hmaxy
    ((U.dy a b ⟨hai, mem_univ _⟩).sub (V'.dy a b ⟨hai, mem_univ _⟩))
    (Eventually.of_forall fun z =>
      (U.dy a z ⟨hai, mem_univ _⟩).sub (V'.dy a z ⟨hai, mem_univ _⟩))
    ((U.dyy a b ⟨hai, mem_univ _⟩).sub (V'.dyy a b ⟨hai, mem_univ _⟩))
  have hux_eq : U.ux a b = V'.ux a b := sub_eq_zero.mp hdx.1
  have huy_eq : U.uy a b = V'.uy a b := sub_eq_zero.mp hdy.1
  have huxx_le : U.uxx a b ≤ V'.uxx a b := sub_nonpos.mp hdx.2
  have huyy_le : U.uyy a b ≤ V'.uyy a b := sub_nonpos.mp hdy.2
  have hz_gt : v a b < u a b := by dsimp [w] at hwpos; linarith
  have hm := hmargin a hai b (u a b) (v a b) hz_gt
  have hdiff_res : -ν * (U.uxx a b - V'.uxx a b) ≥ 0 := by
    nlinarith [hν, huxx_le]
  have hdiff_res2 : -(ν * a⁻¹ ^ 2) * (U.uyy a b - V'.uyy a b) ≥ 0 := by
    have hcoef : 0 ≤ ν * a⁻¹ ^ 2 := mul_nonneg hν.le (sq_nonneg _)
    nlinarith [hcoef, huyy_le]
  have hlin : -(|A1 a b (u a b) - A1 a b (v a b)| * |U.ux a b| +
      |A2 a b (u a b) - A2 a b (v a b)| * |U.uy a b|) ≤
      (A1 a b (u a b) - A1 a b (v a b)) * U.ux a b +
        (A2 a b (u a b) - A2 a b (v a b)) * U.uy a b := by
    have h1 : -(|A1 a b (u a b) - A1 a b (v a b)| * |U.ux a b|) ≤
        (A1 a b (u a b) - A1 a b (v a b)) * U.ux a b := by
      have := neg_abs_le ((A1 a b (u a b) - A1 a b (v a b)) * U.ux a b)
      rwa [abs_mul] at this
    have h2 : -(|A2 a b (u a b) - A2 a b (v a b)| * |U.uy a b|) ≤
        (A2 a b (u a b) - A2 a b (v a b)) * U.uy a b := by
      have := neg_abs_le ((A2 a b (u a b) - A2 a b (v a b)) * U.uy a b)
      rwa [abs_mul] at this
    linarith
  have hdrift : (A1 a b (u a b) - ν / a) * U.ux a b -
        (A1 a b (v a b) - ν / a) * V'.ux a b =
      (A1 a b (u a b) - A1 a b (v a b)) * U.ux a b := by
    rw [hux_eq]; ring
  have hdrift2 : A2 a b (u a b) * U.uy a b - A2 a b (v a b) * V'.uy a b =
      (A2 a b (u a b) - A2 a b (v a b)) * U.uy a b := by
    rw [huy_eq]; ring
  have hstrict : 0 <
      annulusPolarResidual A ν A1 A2 B F u U a b -
        annulusPolarResidual A ν A1 A2 B F v V' a b := by
    unfold annulusPolarResidual
    linarith [hlin, hdiff_res, hdiff_res2, hm, hdrift, hdrift2]
  have hle := hres a hai b
  linarith

theorem annulus_quasilinear_lower_barrier_comparison (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    {A1 A2 : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u b : ℝ → ℝ → ℝ}
    (hu : AnnulusNonlinearSolution A ν A1 A2 B F G H u)
    (Bbar : StripEllipticJet2D A.toStrip b)
    (hres : ∀ r ∈ A.domR.interior, ∀ θ,
      annulusPolarResidual A ν A1 A2 B F b Bbar r θ ≤ 0)
    (hleft : ∀ θ, b A.r1 θ ≤ G θ)
    (hright : ∀ θ, b A.r2 θ ≤ H θ)
    (hmargin : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, w < z →
      B r θ z - B r θ w >
        |A1 r θ z - A1 r θ w| * |Bbar.ux r θ| +
          |A2 r θ z - A2 r θ w| * |Bbar.uy r θ|) :
    ∀ r ∈ A.domR.closed, ∀ θ, b r θ ≤ u r θ := by
  refine annulus_quasilinear_compare_generic_first A hν (F := F) (u := b) (v := u) Bbar hu.jet ?_ ?_ ?_ hmargin
  · intro r hr θ
    rw [hu.residual r hr θ]
    exact hres r hr θ
  · intro θ
    rw [hu.left θ]
    exact hleft θ
  · intro θ
    rw [hu.right θ]
    exact hright θ

theorem annulus_quasilinear_barrier_sandwich (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    {A1 A2 : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {G H : ℝ → ℝ} {u l b : ℝ → ℝ → ℝ}
    (hu : AnnulusNonlinearSolution A ν A1 A2 B F G H u)
    (L : StripEllipticJet2D A.toStrip l) (Bbar : StripEllipticJet2D A.toStrip b)
    (hlo : ∀ r ∈ A.domR.interior, ∀ θ,
      annulusPolarResidual A ν A1 A2 B F l L r θ ≤ 0)
    (hhi : ∀ r ∈ A.domR.interior, ∀ θ,
      0 ≤ annulusPolarResidual A ν A1 A2 B F b Bbar r θ)
    (hleftlo : ∀ θ, l A.r1 θ ≤ G θ)
    (hrightlo : ∀ θ, l A.r2 θ ≤ H θ)
    (hlefthi : ∀ θ, G θ ≤ b A.r1 θ)
    (hrighthi : ∀ θ, H θ ≤ b A.r2 θ)
    (hmlo : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, w < z →
      B r θ z - B r θ w >
        |A1 r θ z - A1 r θ w| * |L.ux r θ| +
          |A2 r θ z - A2 r θ w| * |L.uy r θ|)
    (hmhi : ∀ r ∈ A.domR.interior, ∀ θ, ∀ z w : ℝ, w < z →
      B r θ z - B r θ w >
        |A1 r θ z - A1 r θ w| * |Bbar.ux r θ| +
          |A2 r θ z - A2 r θ w| * |Bbar.uy r θ|) :
    ∀ r ∈ A.domR.closed, ∀ θ, l r θ ≤ u r θ ∧ u r θ ≤ b r θ := by
  have h1 := annulus_quasilinear_lower_barrier_comparison A hν hu L hlo hleftlo hrightlo hmlo
  have h2 := annulus_quasilinear_barrier_comparison A hν hu Bbar hhi hlefthi hrighthi hmhi
  exact fun r hr θ => ⟨h1 r hr θ, h2 r hr θ⟩

/-! ### Nonlinear polar / cartesian semantic bridge -/

/-- Radial quasilinear Cartesian residual on a point of the plane. -/
def radialNonlinearCartesianResidual (ν : ℝ) (Ar : ℝ → ℝ → ℝ)
    (B : ℝ → ℝ → ℝ → ℝ) (F : Plane → ℝ) (u : Plane → ℝ) (p : Plane) : ℝ :=
  let ρ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2);
  -ν * planeLaplacian u p +
    Ar ρ (u p) * planeDot (planeGrad u p) (p.1 / ρ, p.2 / ρ) +
    B ρ (Complex.arg (Complex.mk p.1 p.2)) (u p) - F p

theorem complex_arg_polarMap {r θ : ℝ} (hr : 0 < r) :
    Complex.arg (Complex.mk (polarMap r θ).1 (polarMap r θ).2) =
      θ + 2 * Real.pi * (⌊(Real.pi - θ) / (2 * Real.pi)⌋ : ℝ) := by
  have hcos : Complex.cos (θ : ℂ) = (Real.cos θ : ℂ) := (Complex.ofReal_cos θ).symm
  have hsin : Complex.sin (θ : ℂ) = (Real.sin θ : ℂ) := (Complex.ofReal_sin θ).symm
  have hc : Complex.mk (polarMap r θ).1 (polarMap r θ).2 =
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [hcos, hsin]
    apply Complex.ext <;> simp only [polarMap, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
      <;> ring
  rw [hc]
  have h := Complex.arg_mul_cos_add_sin_mul_I_sub (r := r) hr θ
  linarith

theorem periodic_int_mul_eq {f : ℝ → ℝ} {T : ℝ} (hf : Periodic f T) (x : ℝ) (m : ℤ) :
    f (x + m * T) = f x := by
  have h := hf.int_mul (n := m) (x := x)
  simpa only [Int.cast_comm] using h

/-- Exact equivalence of the polar nonlinear residual and the radial Cartesian
residual for every `C²` Cartesian function and interior polar point. -/
theorem annulus_nonlinear_polar_cartesian_bridge (A : Annulus2D) {ν : ℝ} (_hν : 0 < ν)
    (Ar : ℝ → ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (F : Plane → ℝ) {u : Plane → ℝ}
    (U : StripEllipticJet2D A.toStrip (polarPullback u)) {r θ : ℝ}
    (hp : (r, θ) ∈ A.toStrip.interior) (hu : ContDiffAt ℝ 2 u (polarMap r θ))
    (hBper : ∀ ρ z, Periodic (fun t => B ρ t z) (2 * Real.pi)) :
    annulusPolarResidual A ν (fun r _ z => Ar r z) (fun _ _ _ => 0)
        (fun r θ z => B r θ z) (fun r θ => F (polarMap r θ)) (polarPullback u) U r θ =
      radialNonlinearCartesianResidual ν Ar B F u (polarMap r θ) := by
  have hr : 0 < r := A.hr1.trans hp.1.1
  have hd := hu.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  obtain ⟨hx, hxx, hy, hyy⟩ := annulusJet_local_derivs U hp
  unfold annulusPolarResidual radialNonlinearCartesianResidual
  dsimp only [polarPullback]
  rw [hx, hxx, hy, hyy, polarPullback_laplacian_eq hr.ne' hu]
  have hrad : planeDot (planeGrad u (polarMap r θ))
      (((polarMap r θ).1 / Real.sqrt ((polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2)),
        ((polarMap r θ).2 / Real.sqrt ((polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2))) =
      deriv (fun z => polarPullback u z θ) r := by
    rw [polarMap_radius hr.le]
    rw [show deriv (fun z => polarPullback u z θ) r =
        planeDot (planeGrad u (polarMap r θ)) (Real.cos θ, Real.sin θ) from
      (M6a2D.polarPullback_hasDerivAt_r hd).deriv]
    unfold polarMap planeDot
    field_simp [hr.ne']
  rw [hrad]
  have hr2 : Real.sqrt ((polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2) = r :=
    polarMap_radius hr.le
  rw [hr2]
  have harg : B r (Complex.arg (Complex.mk (polarMap r θ).1 (polarMap r θ).2))
        (u (polarMap r θ)) = B r θ (u (polarMap r θ)) := by
    rw [complex_arg_polarMap hr]
    have hper := periodic_int_mul_eq (hBper r (u (polarMap r θ)))
      θ (⌊(Real.pi - θ) / (2 * Real.pi)⌋)
    rw [mul_comm ((⌊(Real.pi - θ) / (2 * Real.pi)⌋ : ℤ) : ℝ) (2 * Real.pi)] at hper
    exact hper
  rw [harg]
  field_simp [hr.ne']
  ring

/-! ### Weighted Fourier linear inverse on the annulus -/

theorem annulus_modalAmp_continuousOn (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ) :
    ContinuousOn (M6a2D.AdvectiveAnnulus.modalAmp A hν hc har h l r hh k) A.domR.closed :=
  (M6a2D.AdvectiveAnnulus.modalJet A hν hc har h l r hh k).continuousOn

theorem annulus_modalAmp_unique (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h : CC A.domR) (l r : ℝ) {w : ℝ → ℝ} (J : StrongSpaceC2On A.domR w)
    (hwl : w A.r1 = l) (hwr : w A.r2 = r)
    (heq : ∀ x ∈ A.domR.interior,
      -ν * J.fxx x + (ar x - ν / x) * J.fx x +
        M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * w x = closedFun h x) :
    ∀ x ∈ A.domR.closed, w x =
      M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun h) l r
        (continuousOn_closedFun h) k x := by
  have hsol : IsDriftLinearDirichlet A.domR ν
      (M6a2D.AdvectiveAnnulus.radialLibraryDrift ν ar)
      (M6a2D.AdvectiveAnnulus.radialModalReaction ν c k) (closedFun h) l r w := by
    refine ⟨J, hwl, hwr, fun x hx => ?_⟩
    have H := heq x hx
    have hlin : -ν * J.fxx x -
        (M6a2D.AdvectiveAnnulus.radialLibraryDrift ν ar x) * J.fx x +
        M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * w x =
        -ν * J.fxx x + (ar x - ν / x) * J.fx x +
        M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * w x := by
      unfold M6a2D.AdvectiveAnnulus.radialLibraryDrift
      ring
    rw [hlin]
    exact H
  let J2 := M6a2D.AdvectiveAnnulus.modalJet A hν hc har (closedFun h) l r
    (continuousOn_closedFun h) k
  have hsol2 : IsDriftLinearDirichlet A.domR ν
      (M6a2D.AdvectiveAnnulus.radialLibraryDrift ν ar)
      (M6a2D.AdvectiveAnnulus.radialModalReaction ν c k) (closedFun h) l r
      (M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun h) l r
        (continuousOn_closedFun h) k) := by
    refine ⟨J2,
      M6a2D.AdvectiveAnnulus.modalAmp_left A hν hc har (closedFun h) l r
        (continuousOn_closedFun h) k,
      M6a2D.AdvectiveAnnulus.modalAmp_right A hν hc har (closedFun h) l r
        (continuousOn_closedFun h) k, fun x hx => ?_⟩
    have H := M6a2D.AdvectiveAnnulus.modalAmp_equation A hν hc har (closedFun h) l r
      (continuousOn_closedFun h) k hx
    have hlin : -ν * J2.fxx x -
        (M6a2D.AdvectiveAnnulus.radialLibraryDrift ν ar x) * J2.fx x +
        M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x *
          M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun h) l r
            (continuousOn_closedFun h) k x =
        -ν * J2.fxx x + (ar x - ν / x) * J2.fx x +
        M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x *
          M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun h) l r
            (continuousOn_closedFun h) k x := by
      unfold M6a2D.AdvectiveAnnulus.radialLibraryDrift
      ring
    rw [hlin]
    exact H
  intro x hx
  exact hsol.eqOn hν
    (M6a2D.AdvectiveAnnulus.radialLibraryDrift_contDiffOn A har).continuousOn
    (M6a2D.AdvectiveAnnulus.radialModalReaction_nonneg A hν hc k) hsol2 hx

noncomputable def annulusLinCoeffC (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) (source : Wq q A.domR) (B : BoundaryModes q A.domR) : CC A.domR :=
  closedMap (annulus_modalAmp_continuousOn A hν hc har (closedFun (coeffC source k))
    (B.lC k) (B.rC k) (continuousOn_closedFun (coeffC source k)) k)

noncomputable def annulusLinCoeffS (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) (source : Wq q A.domR) (B : BoundaryModes q A.domR) : CC A.domR :=
  closedMap (annulus_modalAmp_continuousOn A hν hc har (closedFun (coeffS source k))
    (B.lS k) (B.rS k) (continuousOn_closedFun (coeffS source k)) k)

theorem annulusLinCoeffC_apply (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) (source : Wq q A.domR) (B : BoundaryModes q A.domR)
    (x : Set.Icc A.domR.a A.domR.b) :
    annulusLinCoeffC A hν hc har k source B x =
      M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun (coeffC source k))
        (B.lC k) (B.rC k) (continuousOn_closedFun (coeffC source k)) k x.1 := rfl

theorem annulusLinCoeffS_apply (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) (source : Wq q A.domR) (B : BoundaryModes q A.domR)
    (x : Set.Icc A.domR.a A.domR.b) :
    annulusLinCoeffS A hν hc har k source B x =
      M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun (coeffS source k))
        (B.lS k) (B.rS k) (continuousOn_closedFun (coeffS source k)) k x.1 := rfl

theorem norm_annulusLinCoeffC_le (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) (source : Wq q A.domR) (B : BoundaryModes q A.domR) :
    ‖annulusLinCoeffC A hν hc har k source B‖ ≤
      max |B.lC k| |B.rC k| + ‖coeffC source k‖ / c := by
  have hnon : 0 ≤ max |B.lC k| |B.rC k| + ‖coeffC source k‖ / c :=
    add_nonneg (le_max_of_le_left (abs_nonneg _)) (div_nonneg (norm_nonneg _) hc.le)
  rw [ContinuousMap.norm_le _ hnon]
  intro x
  rw [Real.norm_eq_abs]
  change |M6a2D.AdvectiveAnnulus.modalAmp A hν hc har
      (closedFun (coeffC source k)) (B.lC k) (B.rC k)
      (continuousOn_closedFun (coeffC source k)) k x.1| ≤ _
  exact M6a2D.AdvectiveAnnulus.modalAmp_abs_le A hν hc har
    (closedFun (coeffC source k)) (B.lC k) (B.rC k)
    (continuousOn_closedFun (coeffC source k)) k
    (fun z _ => abs_closedFun_le (coeffC source k) z) x.2

theorem norm_annulusLinCoeffS_le (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) (source : Wq q A.domR) (B : BoundaryModes q A.domR) :
    ‖annulusLinCoeffS A hν hc har k source B‖ ≤
      max |B.lS k| |B.rS k| + ‖coeffS source k‖ / c := by
  have hnon : 0 ≤ max |B.lS k| |B.rS k| + ‖coeffS source k‖ / c :=
    add_nonneg (le_max_of_le_left (abs_nonneg _)) (div_nonneg (norm_nonneg _) hc.le)
  rw [ContinuousMap.norm_le _ hnon]
  intro x
  rw [Real.norm_eq_abs]
  change |M6a2D.AdvectiveAnnulus.modalAmp A hν hc har
      (closedFun (coeffS source k)) (B.lS k) (B.rS k)
      (continuousOn_closedFun (coeffS source k)) k x.1| ≤ _
  exact M6a2D.AdvectiveAnnulus.modalAmp_abs_le A hν hc har
    (closedFun (coeffS source k)) (B.lS k) (B.rS k)
    (continuousOn_closedFun (coeffS source k)) k
    (fun z _ => abs_closedFun_le (coeffS source k) z) x.2

theorem annulus_summable_linCoeffs (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) (B : BoundaryModes q A.domR) :
    Summable fun k => weight q k *
      (‖annulusLinCoeffC A hν hc har k source B‖ +
        ‖annulusLinCoeffS A hν hc har k source B‖) := by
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
  · have hC := norm_annulusLinCoeffC_le A hν hc har k source B
    have hS := norm_annulusLinCoeffS_le A hν hc har k source B
    have hmaxC : max |B.lC k| |B.rC k| ≤ |B.lC k| + |B.rC k| :=
      max_le (by linarith [abs_nonneg (B.rC k)]) (by linarith [abs_nonneg (B.lC k)])
    have hmaxS : max |B.lS k| |B.rS k| ≤ |B.lS k| + |B.rS k| :=
      max_le (by linarith [abs_nonneg (B.rS k)]) (by linarith [abs_nonneg (B.lS k)])
    have hsum : ‖annulusLinCoeffC A hν hc har k source B‖ +
        ‖annulusLinCoeffS A hν hc har k source B‖ ≤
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
      weight q k * (‖annulusLinCoeffC A hν hc har k source B‖ +
          ‖annulusLinCoeffS A hν hc har k source B‖)
          ≤ weight q k * ((|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
              (‖coeffC source k‖ + ‖coeffS source k‖) / c) :=
        mul_le_mul_of_nonneg_left hsum hw
      _ = g k := by
        dsimp [g]
        field_simp [hc.ne']

noncomputable def annulusLinSolution (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) (B : BoundaryModes q A.domR) : Wq q A.domR :=
  ofCoeffs (annulusLinCoeffC A hν hc har · source B)
    (annulusLinCoeffS A hν hc har · source B)
    (annulus_summable_linCoeffs A hν hc har source B)

@[simp] theorem coeffC_annulusLinSolution (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) (B : BoundaryModes q A.domR) (k : ℕ) :
    coeffC (annulusLinSolution A hν hc har source B) k =
      annulusLinCoeffC A hν hc har k source B := by
  simp [annulusLinSolution]

@[simp] theorem coeffS_annulusLinSolution (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) (B : BoundaryModes q A.domR) (k : ℕ) :
    coeffS (annulusLinSolution A hν hc har source B) k =
      annulusLinCoeffS A hν hc har k source B := by
  simp [annulusLinSolution]

theorem norm_annulusLinSolution_le (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) (B : BoundaryModes q A.domR) :
    ‖annulusLinSolution A hν hc har source B‖ ≤ bdyNorm B + (1 / c) * ‖source‖ := by
  let g : ℕ → ℝ := fun k =>
    weight q k * (|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
      (1 / c) * (weight q k * (‖coeffC source k‖ + ‖coeffS source k‖))
  have hg2 : Summable fun k =>
      (1 / c) * (weight q k * (‖coeffC source k‖ + ‖coeffS source k‖)) :=
    (summable_weighted source).mul_left (1 / c)
  have hg : Summable g := B.summable.add hg2
  have hle : ∀ k, weight q k *
      (‖coeffC (annulusLinSolution A hν hc har source B) k‖ +
        ‖coeffS (annulusLinSolution A hν hc har source B) k‖) ≤ g k := by
    intro k
    simp only [coeffC_annulusLinSolution, coeffS_annulusLinSolution]
    have hC := norm_annulusLinCoeffC_le A hν hc har k source B
    have hS := norm_annulusLinCoeffS_le A hν hc har k source B
    have hmaxC : max |B.lC k| |B.rC k| ≤ |B.lC k| + |B.rC k| :=
      max_le (by linarith [abs_nonneg (B.rC k)]) (by linarith [abs_nonneg (B.lC k)])
    have hmaxS : max |B.lS k| |B.rS k| ≤ |B.lS k| + |B.rS k| :=
      max_le (by linarith [abs_nonneg (B.rS k)]) (by linarith [abs_nonneg (B.lS k)])
    have hsum : ‖annulusLinCoeffC A hν hc har k source B‖ +
        ‖annulusLinCoeffS A hν hc har k source B‖ ≤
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
      weight q k * (‖annulusLinCoeffC A hν hc har k source B‖ +
          ‖annulusLinCoeffS A hν hc har k source B‖)
          ≤ weight q k * ((|B.lC k| + |B.lS k| + |B.rC k| + |B.rS k|) +
              (‖coeffC source k‖ + ‖coeffS source k‖) / c) :=
        mul_le_mul_of_nonneg_left hsum hw
      _ = g k := by
        dsimp [g]
        field_simp [hc.ne']
  have htsum := Summable.tsum_le_tsum hle (summable_weighted _) hg
  rw [norm_weighted]
  calc
    ∑' k, weight q k * (‖coeffC (annulusLinSolution A hν hc har source B) k‖ +
        ‖coeffS (annulusLinSolution A hν hc har source B) k‖)
        ≤ ∑' k, g k := htsum
    _ = bdyNorm B + (1 / c) * ‖source‖ := by
      dsimp [g]
      rw [Summable.tsum_add B.summable hg2]
      rw [Summable.tsum_mul_left (1 / c) (summable_weighted source)]
      rw [norm_weighted source]
      rfl

noncomputable def annulusLinInvZero (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) : Wq q A.domR :=
  annulusLinSolution A hν hc har source (zeroBoundary q A.domR)

@[simp] theorem coeffC_annulusLinInvZero (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) (k : ℕ) :
    coeffC (annulusLinInvZero A hν hc har source) k =
      annulusLinCoeffC A hν hc har k source (zeroBoundary q A.domR) := by
  simp [annulusLinInvZero]

@[simp] theorem coeffS_annulusLinInvZero (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) (k : ℕ) :
    coeffS (annulusLinInvZero A hν hc har source) k =
      annulusLinCoeffS A hν hc har k source (zeroBoundary q A.domR) := by
  simp [annulusLinInvZero]

theorem norm_annulusLinInvZero_le (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (source : Wq q A.domR) :
    ‖annulusLinInvZero A hν hc har source‖ ≤ (1 / c) * ‖source‖ := by
  unfold annulusLinInvZero
  have h := norm_annulusLinSolution_le A hν hc har source (zeroBoundary q A.domR)
  rw [bdyNorm_zeroBoundary] at h
  linarith

theorem annulus_modalAmp_eq_zero (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) :
    ∀ x ∈ A.domR.closed,
      M6a2D.AdvectiveAnnulus.modalAmp A hν hc har
        (closedFun (0 : CC A.domR)) 0 0
        (continuousOn_closedFun (0 : CC A.domR)) k x = 0 := by
  intro x hx
  have h0 : closedFun (0 : CC A.domR) = fun _ => (0 : ℝ) := by
    funext z; unfold closedFun; split_ifs <;> simp
  have hsol := annulus_modalAmp_unique A hν hc har k (0 : CC A.domR) 0 0
    (StrongSpaceC2On.constant A.domR 0) (by simp) (by simp)
    (by
      intro y hy
      rw [h0]
      simp [StrongSpaceC2On.constant])
  have hxeq := hsol x hx
  simpa [h0, StrongSpaceC2On.constant] using hxeq.symm

theorem annulus_modalAmp_add_zero (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h1 h2 : CC A.domR) {x : ℝ} (hx : x ∈ Set.Icc A.domR.a A.domR.b) :
    M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun h1) 0 0
        (continuousOn_closedFun h1) k x +
      M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun h2) 0 0
        (continuousOn_closedFun h2) k x =
      M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun (h1 + h2)) 0 0
        (continuousOn_closedFun (h1 + h2)) k x := by
  let J1 := M6a2D.AdvectiveAnnulus.modalJet A hν hc har (closedFun h1) 0 0
    (continuousOn_closedFun h1) k
  let J2 := M6a2D.AdvectiveAnnulus.modalJet A hν hc har (closedFun h2) 0 0
    (continuousOn_closedFun h2) k
  let J12 := J1.addScaled J2 1
  have hsol := annulus_modalAmp_unique A hν hc har k (h1 + h2) 0 0 J12
    (by
      simp only [one_mul]
      rw [M6a2D.AdvectiveAnnulus.modalAmp_left A hν hc har (closedFun h1) 0 0
          (continuousOn_closedFun h1) k,
        M6a2D.AdvectiveAnnulus.modalAmp_left A hν hc har (closedFun h2) 0 0
          (continuousOn_closedFun h2) k]
      ring)
    (by
      simp only [one_mul]
      rw [M6a2D.AdvectiveAnnulus.modalAmp_right A hν hc har (closedFun h1) 0 0
          (continuousOn_closedFun h1) k,
        M6a2D.AdvectiveAnnulus.modalAmp_right A hν hc har (closedFun h2) 0 0
          (continuousOn_closedFun h2) k]
      ring)
    (by
      intro y hy
      have e1 := M6a2D.AdvectiveAnnulus.modalAmp_equation A hν hc har
        (closedFun h1) 0 0 (continuousOn_closedFun h1) k hy
      have e2 := M6a2D.AdvectiveAnnulus.modalAmp_equation A hν hc har
        (closedFun h2) 0 0 (continuousOn_closedFun h2) k hy
      have hsum : closedFun (h1 + h2) y = closedFun h1 y + closedFun h2 y := by
        rw [closedFun_add]
      dsimp only [J12, StrongSpaceC2On.addScaled, J1, J2]
      simp only [one_mul]
      rw [hsum]
      linear_combination e1 + e2)
  have hres := hsol x hx
  simpa only [J12, StrongSpaceC2On.addScaled, J1, J2, one_mul] using hres

theorem annulusLinInvZero_add (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (s1 s2 : Wq q A.domR) :
    annulusLinInvZero A hν hc har (s1 + s2) =
      annulusLinInvZero A hν hc har s1 + annulusLinInvZero A hν hc har s2 := by
  refine Wq.ext (fun k => ?_) (fun k => ?_)
  · ext x
    rw [coeffC_add, coeffC_annulusLinInvZero, coeffC_annulusLinInvZero,
      coeffC_annulusLinInvZero]
    simp only [ContinuousMap.add_apply, annulusLinCoeffC_apply]
    rw [coeffC_add]
    have h := annulus_modalAmp_add_zero A hν hc har k (coeffC s1 k) (coeffC s2 k) x.2
    simpa only [zeroBoundary] using h.symm
  · ext x
    rw [coeffS_add, coeffS_annulusLinInvZero, coeffS_annulusLinInvZero,
      coeffS_annulusLinInvZero]
    simp only [ContinuousMap.add_apply, annulusLinCoeffS_apply]
    rw [coeffS_add]
    have h := annulus_modalAmp_add_zero A hν hc har k (coeffS s1 k) (coeffS s2 k) x.2
    simpa only [zeroBoundary] using h.symm

theorem annulusLinInvZero_zero (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) :
    annulusLinInvZero A hν hc har (0 : Wq q A.domR) = 0 := by
  refine Wq.ext (fun k => ?_) (fun k => ?_)
  · ext x
    rw [coeffC_annulusLinInvZero, coeffC_zero, annulusLinCoeffC_apply]
    have h := annulus_modalAmp_eq_zero A hν hc har k x.1 x.2
    simpa [zeroBoundary] using h
  · ext x
    rw [coeffS_annulusLinInvZero, coeffS_zero, annulusLinCoeffS_apply]
    have h := annulus_modalAmp_eq_zero A hν hc har k x.1 x.2
    simpa [zeroBoundary] using h

theorem annulusLinInvZero_neg (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (s : Wq q A.domR) :
    annulusLinInvZero A hν hc har (-s) = -annulusLinInvZero A hν hc har s := by
  have h := annulusLinInvZero_add A hν hc har s (-s)
  rw [add_neg_cancel, annulusLinInvZero_zero] at h
  have h' : annulusLinInvZero A hν hc har s + annulusLinInvZero A hν hc har (-s) = 0 := h.symm
  exact eq_neg_of_add_eq_zero_right h'

theorem annulusLinInvZero_sub (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (s1 s2 : Wq q A.domR) :
    annulusLinInvZero A hν hc har (s1 - s2) =
      annulusLinInvZero A hν hc har s1 - annulusLinInvZero A hν hc har s2 := by
  rw [sub_eq_add_neg, annulusLinInvZero_add, annulusLinInvZero_neg, sub_eq_add_neg]

theorem annulus_fixed_point_of_contraction (A : Annulus2D) {q : ℕ} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (F : Wq q A.domR) (B : BoundaryModes q A.domR) (N : Wq q A.domR → Wq q A.domR)
    {R M L : ℝ} (hR : 0 ≤ R) (_hM : 0 ≤ M) (hL : 0 ≤ L)
    (hN_bound : ∀ u : Wq q A.domR, ‖u‖ ≤ R → ‖N u‖ ≤ M)
    (hN_lip : ∀ u v : Wq q A.domR, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖N u - N v‖ ≤ L * ‖u - v‖)
    (hRmap : ‖annulusLinSolution A hν hc har F B‖ + (1 / c) * M ≤ R)
    (hLc : L / c < 1) :
    ∃ uStar : Wq q A.domR, ‖uStar‖ ≤ R ∧
      uStar = annulusLinSolution A hν hc har F B -
        annulusLinInvZero A hν hc har (N uStar) ∧
      (∀ v : Wq q A.domR, ‖v‖ ≤ R →
        v = annulusLinSolution A hν hc har F B -
          annulusLinInvZero A hν hc har (N v) → v = uStar) := by
  let uLin := annulusLinSolution A hν hc har F B
  let S : Wq q A.domR → Wq q A.domR := fun h => annulusLinInvZero A hν hc har h
  let T : Wq q A.domR → Wq q A.domR := fun u => uLin - S (N u)
  have hmap : ∀ u : Wq q A.domR, ‖u‖ ≤ R → ‖T u‖ ≤ R := by
    intro u hu
    have h1 : ‖T u‖ ≤ ‖uLin‖ + ‖S (N u)‖ := norm_sub_le _ _
    have h2 := norm_annulusLinInvZero_le A hν hc har (N u)
    have h3 := hN_bound u hu
    have h4 : (1 / c) * ‖N u‖ ≤ (1 / c) * M :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    dsimp only [T, S, uLin]
    linarith
  have hT_lip : ∀ u v : Wq q A.domR, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖T u - T v‖ ≤ (L / c) * ‖u - v‖ := by
    intro u v hu hv
    have hdiff : T u - T v = -(S (N u - N v)) := by
      dsimp only [T, S]
      rw [annulusLinInvZero_sub]
      abel
    rw [hdiff, norm_neg]
    have h1 := norm_annulusLinInvZero_le A hν hc har (N u - N v)
    have h2 := hN_lip u v hu hv
    have hcp : 0 ≤ 1 / c := by positivity
    calc
      ‖annulusLinInvZero A hν hc har (N u - N v)‖
          ≤ (1 / c) * ‖N u - N v‖ := h1
      _ ≤ (1 / c) * (L * ‖u - v‖) := mul_le_mul_of_nonneg_left h2 hcp
      _ = (L / c) * ‖u - v‖ := by ring
  let s : Set (Wq q A.domR) := Metric.closedBall 0 R
  have h0mem : (0 : Wq q A.domR) ∈ s := by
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

theorem annulus_tsum_linear4 {f g h l : ℕ → ℝ}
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

theorem annulusJet_of_modal_jets (A : Annulus2D) {q : ℕ} (hq : 2 ≤ q) {ν c : ℝ}
    (ar : ℝ → ℝ) (u source : Wq q A.domR) (B : BoundaryModes q A.domR)
    (Jc : ∀ k : ℕ, StrongSpaceC2On A.domR (coeffCFun u k))
    (Js : ∀ k : ℕ, StrongSpaceC2On A.domR (coeffSFun u k))
    (hJc_left : ∀ k, coeffCFun u k A.r1 = B.lC k)
    (hJc_right : ∀ k, coeffCFun u k A.r2 = B.rC k)
    (hJs_left : ∀ k, coeffSFun u k A.r1 = B.lS k)
    (hJs_right : ∀ k, coeffSFun u k A.r2 = B.rS k)
    (hJc_eq : ∀ k x, x ∈ A.domR.interior →
      -ν * (Jc k).fxx x + (ar x - ν / x) * (Jc k).fx x +
          M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * coeffCFun u k x =
        closedFun (coeffC source k) x)
    (hJs_eq : ∀ k x, x ∈ A.domR.interior →
      -ν * (Js k).fxx x + (ar x - ν / x) * (Js k).fx x +
          M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * coeffSFun u k x =
        closedFun (coeffS source k) x)
    (hsum_fx : Summable fun k =>
      ‖closedMapClosed (Jc k).continuousOn_fx‖ + ‖closedMapClosed (Js k).continuousOn_fx‖)
    (hsum_fxx : Summable fun k =>
      ‖closedMapClosed (Jc k).continuous_fxx‖ + ‖closedMapClosed (Js k).continuous_fxx‖) :
    let S := A.toStrip
    let uFun := modeFunction u
    ∃ J : StripEllipticJet2D S uFun,
      (∀ x ∈ A.domR.closed, ∀ y, eval u x y = uFun x y) ∧
      (∀ x ∈ A.domR.interior, ∀ y,
        -ν * J.uxx x y - ν * x⁻¹ ^ 2 * J.uyy x y + (ar x - ν / x) * J.ux x y +
          c * uFun x y = eval source x y) ∧
      (∀ y, uFun A.r1 y = bdyLeftFun B y) ∧
      (∀ y, uFun A.r2 y = bdyRightFun B y) :=
by
  intro S uFun
  let cFun := coeffCFun u
  let sFun := coeffSFun u
  let fxC : ℕ → CC A.domR := fun k => closedMapClosed (Jc k).continuousOn_fx
  let fxS : ℕ → CC A.domR := fun k => closedMapClosed (Js k).continuousOn_fx
  let fxxC : ℕ → CC A.domR := fun k => closedMapClosed (Jc k).continuous_fxx
  let fxxS : ℕ → CC A.domR := fun k => closedMapClosed (Js k).continuous_fxx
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
  have huCont : ContinuousOn (fun p : ℝ × ℝ => uFun p.1 p.2) (A.domR.closed ×ˢ univ) := by
    have h1 := csClosedFun_continuousOn (D := A.domR) 0 (F := fun k => coeffC u k) hsumC
    have h2 := csClosedFun_continuousOn (D := A.domR) (π / 2) (F := fun k => coeffS u k) hsumS
    convert h1.add h2 using 1
    funext p
    rfl
  have huxCont : ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (A.domR.closed ×ˢ univ) := by
    have h1 := csClosedFun_continuousOn (D := A.domR) 0 (F := fxC) hsum_fxC
    have h2 := csClosedFun_continuousOn (D := A.domR) (π / 2) (F := fxS) hsum_fxS
    convert h1.add h2 using 1
  have huCOn : ∀ y, ContinuousOn (fun z => uFun z y) A.domR.closed := by
    intro y
    exact huCont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_univ _⟩)
  have huxCOn : ∀ y, ContinuousOn (fun z => ux z y) A.domR.closed := by
    intro y
    exact huxCont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun z hz => ⟨hz, mem_univ _⟩)
  have hfxCF_val : ∀ x ∈ A.domR.closed, ∀ k, fxCF k x = (Jc k).fx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc A.r1 A.r2 := hx
    simpa [fxCF, fxC] using closedMap_fx_apply (Jc k) hxI
  have hfxSF_val : ∀ x ∈ A.domR.closed, ∀ k, fxSF k x = (Js k).fx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc A.r1 A.r2 := hx
    simpa [fxSF, fxS] using closedMap_fx_apply (Js k) hxI
  have hfxxCF_val : ∀ x ∈ A.domR.closed, ∀ k, fxxCF k x = (Jc k).fxx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc A.r1 A.r2 := hx
    simpa [fxxCF, fxxC] using closedMap_fxx_apply (Jc k) hxI
  have hfxxSF_val : ∀ x ∈ A.domR.closed, ∀ k, fxxSF k x = (Js k).fxx x := by
    intro x hx k
    have hxI : x ∈ Set.Icc A.r1 A.r2 := hx
    simpa [fxxSF, fxxS] using closedMap_fxx_apply (Js k) hxI
  have hdxC : ∀ (y : ℝ), ∀ x ∈ A.domR.interior,
      HasDerivAt (fun z => StripSeries.cs 0 cFun z y) (StripSeries.cs 0 fxCF x y) x := by
    intro y x hx
    refine csDxOnD 0 hsumC hsum_fxC (fun k z hz => ?_) (fun k z hz => ?_) (fun k z hz => ?_) hx y
    · exact abs_closedFun_le (coeffC u k) z
    · simpa [fxCF] using abs_closedFun_le (fxC k) z
    · have h := (Jc k).toSpaceJet2On.interior_deriv z hz |>.1
      have heq : fxCF k z = (Jc k).fx z := by
        have hzI : z ∈ Set.Icc A.r1 A.r2 := Set.Ioo_subset_Icc_self hz
        simpa [fxCF, fxC] using closedMap_fx_apply (Jc k) hzI
      dsimp only [cFun]
      rw [heq]
      exact h
  have hdxS : ∀ (y : ℝ), ∀ x ∈ A.domR.interior,
      HasDerivAt (fun z => StripSeries.cs (π / 2) sFun z y)
        (StripSeries.cs (π / 2) fxSF x y) x := by
    intro y x hx
    refine csDxOnD (π / 2) hsumS hsum_fxS (fun k z hz => ?_) (fun k z hz => ?_) (fun k z hz => ?_) hx y
    · exact abs_closedFun_le (coeffS u k) z
    · simpa [fxSF] using abs_closedFun_le (fxS k) z
    · have h := (Js k).toSpaceJet2On.interior_deriv z hz |>.1
      have heq : fxSF k z = (Js k).fx z := by
        have hzI : z ∈ Set.Icc A.r1 A.r2 := Set.Ioo_subset_Icc_self hz
        simpa [fxSF, fxS] using closedMap_fx_apply (Js k) hzI
      dsimp only [sFun]
      rw [heq]
      exact h
  have hdxAll : ∀ (y : ℝ), ∀ x ∈ A.domR.interior,
      HasDerivAt (fun z => uFun z y) (ux x y) x := by
    intro y x hx
    have h := (hdxC y x hx).add (hdxS y x hx)
    convert h using 1
    · funext z; rfl
  have hdxxC : ∀ (y : ℝ), ∀ x ∈ A.domR.interior,
      HasDerivAt (fun z => StripSeries.cs 0 fxCF z y) (StripSeries.cs 0 fxxCF x y) x := by
    intro y x hx
    refine csDxOnD 0 hsum_fxC hsum_fxxC (fun k z hz => ?_) (fun k z hz => ?_)
      (fun k z hz => ?_) hx y
    · simpa [fxCF] using abs_closedFun_le (fxC k) z
    · simpa [fxxCF] using abs_closedFun_le (fxxC k) z
    · have h := hasDerivAt_closedMap_fx (Jc k) hz
      have heq : fxxCF k z = (Jc k).fxx z := by
        have hzI : z ∈ Set.Icc A.r1 A.r2 := Set.Ioo_subset_Icc_self hz
        simpa [fxxCF, fxxC] using closedMap_fxx_apply (Jc k) hzI
      rw [heq]
      simpa only [fxCF, fxC] using h
  have hdxxS : ∀ (y : ℝ), ∀ x ∈ A.domR.interior,
      HasDerivAt (fun z => StripSeries.cs (π / 2) fxSF z y)
        (StripSeries.cs (π / 2) fxxSF x y) x := by
    intro y x hx
    refine csDxOnD (π / 2) hsum_fxS hsum_fxxS (fun k z hz => ?_) (fun k z hz => ?_)
      (fun k z hz => ?_) hx y
    · simpa [fxSF] using abs_closedFun_le (fxS k) z
    · simpa [fxxSF] using abs_closedFun_le (fxxS k) z
    · have h := hasDerivAt_closedMap_fx (Js k) hz
      have heq : fxxSF k z = (Js k).fxx z := by
        have hzI : z ∈ Set.Icc A.r1 A.r2 := Set.Ioo_subset_Icc_self hz
        simpa [fxxSF, fxxS] using closedMap_fxx_apply (Js k) hzI
      rw [heq]
      simpa only [fxSF, fxS] using h
  have hdxxAll : ∀ (y : ℝ), ∀ x ∈ A.domR.interior,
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
    have hx_closed : x ∈ A.domR.closed := Set.Ioo_subset_Icc_self hx
    have hxI : x ∈ Set.Icc A.r1 A.r2 := hx_closed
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
    have hlinC := annulus_tsum_linear4 hf1 hf2 hf3 hf4 (-ν) (-ν * x⁻¹ ^ 2) (ar x - ν / x) c
    have htermC : ∀ k, -ν * (fxxCF k x * cfac k) +
        (-ν * x⁻¹ ^ 2) * ((-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
        (ar x - ν / x) * (fxCF k x * cfac k) + c * (cFun k x * cfac k) =
        closedFun (coeffC source k) x * cfac k := by
      intro k
      have hfxx := hfxxCF_val x hx_closed k
      have hfx := hfxCF_val x hx_closed k
      have hmod := hJc_eq k x hx
      have hcval : cFun k x = coeffCFun u k x := rfl
      rw [hfxx, hfx, hcval]
      calc
        -ν * ((Jc k).fxx x * cfac k) +
            (-ν * x⁻¹ ^ 2) * ((-((k : ℝ) ^ 2) * coeffCFun u k x) * cfac k) +
            (ar x - ν / x) * ((Jc k).fx x * cfac k) + c * (coeffCFun u k x * cfac k)
            = (-ν * (Jc k).fxx x + (ar x - ν / x) * (Jc k).fx x +
                M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * coeffCFun u k x) * cfac k := by
          unfold M6a2D.AdvectiveAnnulus.radialModalReaction
          ring
        _ = closedFun (coeffC source k) x * cfac k := by rw [hmod]
    have hcosEq : -ν * StripSeries.cs 0 fxxCF x y -
        (ν * x⁻¹ ^ 2) * StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
        (ar x - ν / x) * StripSeries.cs 0 fxCF x y + c * StripSeries.cs 0 cFun x y =
        ∑' k, closedFun (coeffC source k) x * cfac k := by
      unfold StripSeries.cs
      change -ν * (∑' k : ℕ, fxxCF k x * cfac k) -
          (ν * x⁻¹ ^ 2) * (∑' k : ℕ, (-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
          (ar x - ν / x) * (∑' k : ℕ, fxCF k x * cfac k) +
          c * (∑' k : ℕ, cFun k x * cfac k) =
        ∑' k : ℕ, closedFun (coeffC source k) x * cfac k
      rw [show -ν * (∑' k : ℕ, fxxCF k x * cfac k) -
            (ν * x⁻¹ ^ 2) * (∑' k : ℕ, (-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
            (ar x - ν / x) * (∑' k : ℕ, fxCF k x * cfac k) +
            c * (∑' k : ℕ, cFun k x * cfac k) =
          -ν * (∑' k : ℕ, fxxCF k x * cfac k) +
            (-ν * x⁻¹ ^ 2) * (∑' k : ℕ, (-((k : ℝ) ^ 2) * cFun k x) * cfac k) +
            (ar x - ν / x) * (∑' k : ℕ, fxCF k x * cfac k) +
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
    have hlinS := annulus_tsum_linear4 hf5 hf6 hf7 hf8 (-ν) (-ν * x⁻¹ ^ 2) (ar x - ν / x) c
    have htermS : ∀ k, -ν * (fxxSF k x * sfac k) +
        (-ν * x⁻¹ ^ 2) * ((-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
        (ar x - ν / x) * (fxSF k x * sfac k) + c * (sFun k x * sfac k) =
        closedFun (coeffS source k) x * sfac k := by
      intro k
      have hfxx := hfxxSF_val x hx_closed k
      have hfx := hfxSF_val x hx_closed k
      have hmod := hJs_eq k x hx
      have hsval : sFun k x = coeffSFun u k x := rfl
      rw [hfxx, hfx, hsval]
      calc
        -ν * ((Js k).fxx x * sfac k) +
            (-ν * x⁻¹ ^ 2) * ((-((k : ℝ) ^ 2) * coeffSFun u k x) * sfac k) +
            (ar x - ν / x) * ((Js k).fx x * sfac k) + c * (coeffSFun u k x * sfac k)
            = (-ν * (Js k).fxx x + (ar x - ν / x) * (Js k).fx x +
                M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * coeffSFun u k x) * sfac k := by
          unfold M6a2D.AdvectiveAnnulus.radialModalReaction
          ring
        _ = closedFun (coeffS source k) x * sfac k := by rw [hmod]
    have hsinEq : -ν * StripSeries.cs (π / 2) fxxSF x y -
        (ν * x⁻¹ ^ 2) * StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y +
        (ar x - ν / x) * StripSeries.cs (π / 2) fxSF x y + c * StripSeries.cs (π / 2) sFun x y =
        ∑' k, closedFun (coeffS source k) x * sfac k := by
      unfold StripSeries.cs
      change -ν * (∑' k : ℕ, fxxSF k x * sfac k) -
          (ν * x⁻¹ ^ 2) * (∑' k : ℕ, (-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
          (ar x - ν / x) * (∑' k : ℕ, fxSF k x * sfac k) +
          c * (∑' k : ℕ, sFun k x * sfac k) =
        ∑' k : ℕ, closedFun (coeffS source k) x * sfac k
      rw [show -ν * (∑' k : ℕ, fxxSF k x * sfac k) -
            (ν * x⁻¹ ^ 2) * (∑' k : ℕ, (-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
            (ar x - ν / x) * (∑' k : ℕ, fxSF k x * sfac k) +
            c * (∑' k : ℕ, sFun k x * sfac k) =
          -ν * (∑' k : ℕ, fxxSF k x * sfac k) +
            (-ν * x⁻¹ ^ 2) * (∑' k : ℕ, (-((k : ℝ) ^ 2) * sFun k x) * sfac k) +
            (ar x - ν / x) * (∑' k : ℕ, fxSF k x * sfac k) +
            c * (∑' k : ℕ, sFun k x * sfac k) from by ring, hlinS]
      apply tsum_congr
      intro k
      exact htermS k
    have hev : eval source x y =
        ∑' k, closedFun (coeffC source k) x * cfac k +
          ∑' k, closedFun (coeffS source k) x * sfac k := by
      have h := eval_eq_modeFunction source hxI y
      rw [h]
      unfold modeFunction StripSeries.cs
      simp only [coeffCFun, coeffSFun, cfac, sfac, sub_zero, Real.cos_sub_pi_div_two]
    dsimp only [J]
    change -ν * (StripSeries.cs 0 fxxCF x y + StripSeries.cs (π / 2) fxxSF x y) -
        (ν * x⁻¹ ^ 2) * (StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
          StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y) +
        (ar x - ν / x) * (StripSeries.cs 0 fxCF x y + StripSeries.cs (π / 2) fxSF x y) +
        c * (StripSeries.cs 0 cFun x y + StripSeries.cs (π / 2) sFun x y) =
        eval source x y
    rw [hev]
    calc
      -ν * (StripSeries.cs 0 fxxCF x y + StripSeries.cs (π / 2) fxxSF x y) -
          (ν * x⁻¹ ^ 2) * (StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
            StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y) +
          (ar x - ν / x) * (StripSeries.cs 0 fxCF x y + StripSeries.cs (π / 2) fxSF x y) +
          c * (StripSeries.cs 0 cFun x y + StripSeries.cs (π / 2) sFun x y)
          = (-ν * StripSeries.cs 0 fxxCF x y -
              (ν * x⁻¹ ^ 2) * StripSeries.cs 0 (fun k _ => -((k : ℝ) ^ 2) * cFun k x) x y +
              (ar x - ν / x) * StripSeries.cs 0 fxCF x y + c * StripSeries.cs 0 cFun x y) +
            (-ν * StripSeries.cs (π / 2) fxxSF x y -
              (ν * x⁻¹ ^ 2) * StripSeries.cs (π / 2) (fun k _ => -((k : ℝ) ^ 2) * sFun k x) x y +
              (ar x - ν / x) * StripSeries.cs (π / 2) fxSF x y + c * StripSeries.cs (π / 2) sFun x y) := by
        ring
      _ = _ := by rw [hcosEq, hsinEq]
  · intro y
    have hleft : uFun A.r1 y = bdyLeftFun B y := by
      have h1 := StripSeries.cs 0 cFun A.r1 y
      unfold uFun modeFunction bdyLeftFun
      change StripSeries.cs 0 cFun A.r1 y + StripSeries.cs (π / 2) sFun A.r1 y =
        ∑' k, (B.lC k * Real.cos ((k : ℝ) * y) + B.lS k * Real.sin ((k : ℝ) * y))
      have hc : Summable fun (k : ℕ) => cFun k A.r1 * Real.cos ((k : ℝ) * y - 0) := by
        refine Summable.of_norm_bounded hsumC (fun k => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hcos : |Real.cos ((k : ℝ) * y - 0)| ≤ 1 := Real.abs_cos_le_one _
        calc
          |cFun k A.r1| * |Real.cos ((k : ℝ) * y - 0)|
              ≤ ‖coeffC u k‖ * 1 := by
            have hb : |cFun k A.r1| ≤ ‖coeffC u k‖ := by
              simpa [cFun, coeffCFun] using abs_closedFun_le (D := A.domR) (coeffC u k) A.r1
            exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
          _ = ‖coeffC u k‖ := by ring
      have hs : Summable fun (k : ℕ) => sFun k A.r1 * Real.cos ((k : ℝ) * y - π / 2) := by
        refine Summable.of_norm_bounded hsumS (fun k => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hcos : |Real.cos ((k : ℝ) * y - π / 2)| ≤ 1 := Real.abs_cos_le_one _
        calc
          |sFun k A.r1| * |Real.cos ((k : ℝ) * y - π / 2)|
              ≤ ‖coeffS u k‖ * 1 := by
            have hb : |sFun k A.r1| ≤ ‖coeffS u k‖ := by
              simpa [sFun, coeffSFun] using abs_closedFun_le (D := A.domR) (coeffS u k) A.r1
            exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
          _ = ‖coeffS u k‖ := by ring
      unfold StripSeries.cs
      rw [← Summable.tsum_add hc hs]
      apply tsum_congr
      intro k
      have hc' : cFun k A.r1 = B.lC k := hJc_left k
      have hs' : sFun k A.r1 = B.lS k := hJs_left k
      rw [hc', hs', sub_zero, Real.cos_sub_pi_div_two]
    exact hleft
  · intro y
    unfold uFun modeFunction bdyRightFun
    change StripSeries.cs 0 cFun A.r2 y + StripSeries.cs (π / 2) sFun A.r2 y =
      ∑' k, (B.rC k * Real.cos ((k : ℝ) * y) + B.rS k * Real.sin ((k : ℝ) * y))
    have hc : Summable fun (k : ℕ) => cFun k A.r2 * Real.cos ((k : ℝ) * y - 0) := by
      refine Summable.of_norm_bounded hsumC (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * y - 0)| ≤ 1 := Real.abs_cos_le_one _
      calc
        |cFun k A.r2| * |Real.cos ((k : ℝ) * y - 0)|
            ≤ ‖coeffC u k‖ * 1 := by
          have hb : |cFun k A.r2| ≤ ‖coeffC u k‖ := by
            simpa [cFun, coeffCFun] using abs_closedFun_le (D := A.domR) (coeffC u k) A.r2
          exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffC u k‖ := by ring
    have hs : Summable fun (k : ℕ) => sFun k A.r2 * Real.cos ((k : ℝ) * y - π / 2) := by
      refine Summable.of_norm_bounded hsumS (fun k => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * y - π / 2)| ≤ 1 := Real.abs_cos_le_one _
      calc
        |sFun k A.r2| * |Real.cos ((k : ℝ) * y - π / 2)|
            ≤ ‖coeffS u k‖ * 1 := by
          have hb : |sFun k A.r2| ≤ ‖coeffS u k‖ := by
            simpa [sFun, coeffSFun] using abs_closedFun_le (D := A.domR) (coeffS u k) A.r2
          exact mul_le_mul hb hcos (abs_nonneg _) (norm_nonneg _)
        _ = ‖coeffS u k‖ := by ring
    unfold StripSeries.cs
    rw [← Summable.tsum_add hc hs]
    apply tsum_congr
    intro k
    have hc' : cFun k A.r2 = B.rC k := hJc_right k
    have hs' : sFun k A.r2 = B.rS k := hJs_right k
    rw [hc', hs', sub_zero, Real.cos_sub_pi_div_two]


theorem annulus_summable_max_add_div {c : ℝ} {l r h : ℕ → ℝ}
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

theorem annulus_summable_max_add_div_k2 {c : ℝ} {l r h : ℕ → ℝ}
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



/-! ### Annulus modal wrappers and derivative summability -/

noncomputable def annulusModalC (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h : CC A.domR) (l r : ℝ) : ℝ → ℝ :=
  M6a2D.AdvectiveAnnulus.modalAmp A hν hc har (closedFun h) l r
    (continuousOn_closedFun h) k

noncomputable def annulusModalJet (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h : CC A.domR) (l r : ℝ) :
    StrongSpaceC2On A.domR (annulusModalC A hν hc har k h l r) :=
  M6a2D.AdvectiveAnnulus.modalJet A hν hc har (closedFun h) l r
    (continuousOn_closedFun h) k

theorem annulusModalC_left (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h : CC A.domR) (l r : ℝ) : annulusModalC A hν hc har k h l r A.r1 = l :=
  M6a2D.AdvectiveAnnulus.modalAmp_left A hν hc har (closedFun h) l r
    (continuousOn_closedFun h) k

theorem annulusModalC_right (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h : CC A.domR) (l r : ℝ) : annulusModalC A hν hc har k h l r A.r2 = r :=
  M6a2D.AdvectiveAnnulus.modalAmp_right A hν hc har (closedFun h) l r
    (continuousOn_closedFun h) k

theorem annulusModalC_equation (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h : CC A.domR) (l r : ℝ) {x : ℝ} (hx : x ∈ A.domR.interior) :
    -ν * (annulusModalJet A hν hc har k h l r).fxx x +
      (ar x - ν / x) * (annulusModalJet A hν hc har k h l r).fx x +
      M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x *
        annulusModalC A hν hc har k h l r x = closedFun h x :=
  M6a2D.AdvectiveAnnulus.modalAmp_equation A hν hc har (closedFun h) l r
    (continuousOn_closedFun h) k hx

theorem annulusModalC_abs_le (A : Annulus2D) {ν c T : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ)
    (h : CC A.domR) (l r : ℝ)
    (hT : ∀ x ∈ A.domR.closed, |closedFun h x| ≤ T) {x : ℝ}
    (hx : x ∈ A.domR.closed) :
    |annulusModalC A hν hc har k h l r x| ≤ max |l| |r| + T / c :=
  M6a2D.AdvectiveAnnulus.modalAmp_abs_le A hν hc har (closedFun h) l r
    (continuousOn_closedFun h) k hT hx

theorem annulusModalC_derivative_bounds (A : Annulus2D) {ν c T B : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) (h : CC A.domR) (l r : ℝ)
    (hT : ∀ x ∈ A.domR.closed, |closedFun h x| ≤ T)
    (hB : max |l| |r| ≤ B) :
    let M0 := B + T / c
    let η := M6a2D.AdvectiveAnnulus.modalEta A ν har.continuousOn
    let Q := M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn
    let Γ := M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k
    let K := 2 * Q / η
    let M2 := 2 / ν * ((Γ + K) * M0 + T)
    let M1 := 2 * M0 / η + η * M2
    (∀ x ∈ A.domR.closed, |(annulusModalJet A hν hc har k h l r).fx x| ≤ M1) ∧
      (∀ x ∈ A.domR.closed, |(annulusModalJet A hν hc har k h l r).fxx x| ≤ M2) := by
  have hres := M6a2D.AdvectiveAnnulus.modalAmp_derivative_bounds A hν hc har
    (closedFun h) l r (continuousOn_closedFun h) k hT hB
  simpa only [annulusModalJet, annulusModalC] using hres

theorem annulus_modal_bound_summable (A : Annulus2D) {ν c : ℝ} (_hν : 0 < ν)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    {M0 T : ℕ → ℝ} (hM0 : Summable M0)
    (hM02 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0 k) (hT : Summable T) :
    let η := M6a2D.AdvectiveAnnulus.modalEta A ν har.continuousOn
    let C : ℕ → ℝ := fun k =>
      (2 / ν) * ((M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k +
          2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η) * M0 k + T k)
    (Summable fun k => 2 * M0 k / η + η * C k) ∧ Summable C := by
  intro η C
  let Q := M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn
  let Kc := 2 * Q / η
  let Cfac := c + Kc
  have hD : Summable fun (k : ℕ) =>
      Cfac * M0 k + (ν * A.r1⁻¹ ^ 2) * ((k : ℝ) ^ 2 * M0 k) + T k := by
    have h1 : Summable fun k => Cfac * M0 k := hM0.mul_left Cfac
    have h2 : Summable fun (k : ℕ) => (ν * A.r1⁻¹ ^ 2) * ((k : ℝ) ^ 2 * M0 k) :=
      hM02.mul_left _
    exact (h1.add h2).add hT
  have hC : Summable C := by
    have h := hD.mul_left (2 / ν)
    refine h.congr fun k => ?_
    dsimp [C]
    unfold M6a2D.AdvectiveAnnulus.radialReactionEnvelope
    dsimp [Cfac, Kc]
    ring
  have hM1 : Summable fun k => 2 * M0 k / η + η * C k := by
    have h1 : Summable fun k => 2 * M0 k / η :=
      (hM0.mul_left (2 / η)).congr fun k => by ring
    have h2 : Summable fun k => η * C k := hC.mul_left η
    exact (h1.add h2).congr fun k => by ring
  exact ⟨hM1, hC⟩

theorem annulus_modal_bound_fx_nonneg (A : Annulus2D) {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) {M0 T : ℝ} (hM0 : 0 ≤ M0) (hT : 0 ≤ T) :
    let η := M6a2D.AdvectiveAnnulus.modalEta A ν har.continuousOn
    let C := (2 / ν) * ((M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k +
        2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η) * M0 + T)
    0 ≤ 2 * M0 / η + η * C := by
  intro η C
  have hη : 0 < η := M6a2D.AdvectiveAnnulus.modalEta_pos A hν har.continuousOn
  have hΓ : 0 ≤ M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k := by
    unfold M6a2D.AdvectiveAnnulus.radialReactionEnvelope
    have hk : 0 ≤ ν * (k : ℝ) ^ 2 * A.r1⁻¹ ^ 2 := by positivity
    linarith
  have hQ : 0 ≤ M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn :=
    M6a2D.AdvectiveAnnulus.driftEnvelope_nonneg A ν har.continuousOn
  have hK : 0 ≤ 2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η :=
    div_nonneg (by linarith) hη.le
  have hC : 0 ≤ C := by
    apply mul_nonneg (by positivity)
    have h1 : 0 ≤ (M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k +
        2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η) * M0 :=
      mul_nonneg (add_nonneg hΓ hK) hM0
    linarith
  exact add_nonneg (div_nonneg (by linarith) hη.le) (mul_nonneg hη.le hC)

theorem annulus_modal_bound_C_nonneg (A : Annulus2D) {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (k : ℕ) {M0 T : ℝ} (hM0 : 0 ≤ M0) (hT : 0 ≤ T) :
    let η := M6a2D.AdvectiveAnnulus.modalEta A ν har.continuousOn
    let C := (2 / ν) * ((M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k +
        2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η) * M0 + T)
    0 ≤ C := by
  intro η C
  have hη : 0 < η := M6a2D.AdvectiveAnnulus.modalEta_pos A hν har.continuousOn
  have hΓ : 0 ≤ M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k := by
    unfold M6a2D.AdvectiveAnnulus.radialReactionEnvelope
    have hk : 0 ≤ ν * (k : ℝ) ^ 2 * A.r1⁻¹ ^ 2 := by positivity
    linarith
  have hQ : 0 ≤ M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn :=
    M6a2D.AdvectiveAnnulus.driftEnvelope_nonneg A ν har.continuousOn
  have hK : 0 ≤ 2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η :=
    div_nonneg (by linarith) hη.le
  have hmain : 0 ≤ (M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k +
      2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η) * M0 + T :=
    add_nonneg (mul_nonneg (add_nonneg hΓ hK) hM0) hT
  exact mul_nonneg (div_nonneg (by norm_num) hν.le) hmain

theorem annulus_semilinear_exists_unique (A : Annulus2D) {q : ℕ} (hq : 2 ≤ q)
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (ar : ℝ → ℝ) (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (F : Wq q A.domR) (B : BoundaryModes q A.domR)
    (N : Wq q A.domR → Wq q A.domR) (N_pt : ℝ → ℝ → ℝ → ℝ)
    (hN_eval : ∀ (u : Wq q A.domR) (x y : ℝ), eval (N u) x y = N_pt x y (eval u x y))
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hN_bound : ∀ u : Wq q A.domR, ‖u‖ ≤ R → ‖N u‖ ≤ M)
    (hN_lip : ∀ u v : Wq q A.domR, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖N u - N v‖ ≤ L * ‖u - v‖)
    (hRmap : ‖annulusLinSolution A hν hc har F B‖ + (1 / c) * M ≤ R)
    (hLc : L / c < 1) :
    let S := A.toStrip
    ∃ uStar : Wq q A.domR, ‖uStar‖ ≤ R ∧
      uStar = annulusLinSolution A hν hc har F B -
        annulusLinInvZero A hν hc har (N uStar) ∧
      (∀ v : Wq q A.domR, ‖v‖ ≤ R →
        v = annulusLinSolution A hν hc har F B -
          annulusLinInvZero A hν hc har (N v) → v = uStar) ∧
      ∃ J : StripEllipticJet2D S (modeFunction uStar),
        (∀ x ∈ A.domR.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
        (∀ x ∈ A.domR.interior, ∀ y,
          -ν * J.uxx x y - ν * x⁻¹ ^ 2 * J.uyy x y + (ar x - ν / x) * J.ux x y +
            c * modeFunction uStar x y + N_pt x y (modeFunction uStar x y) =
              eval F x y) ∧
        (∀ y, modeFunction uStar A.r1 y = bdyLeftFun B y) ∧
        (∀ y, modeFunction uStar A.r2 y = bdyRightFun B y) := by
  intro S
  obtain ⟨uStar, huStar_norm, hfix, huniq⟩ :=
    annulus_fixed_point_of_contraction A hν hc har F B N hR hM hL
      hN_bound hN_lip hRmap hLc
  let uLin := annulusLinSolution A hν hc har F B
  let Sop : Wq q A.domR → Wq q A.domR := fun z => annulusLinInvZero A hν hc har z
  have hfix' : uStar = uLin - Sop (N uStar) := by
    simpa only [uLin, Sop] using hfix
  have hcoeffC : ∀ k, coeffC uStar k = coeffC uLin k - coeffC (Sop (N uStar)) k := by
    intro k
    have h := congrArg (fun z : Wq q A.domR => coeffC z k) hfix'
    rw [coeffC_sub] at h
    exact h
  have hcoeffS : ∀ k, coeffS uStar k = coeffS uLin k - coeffS (Sop (N uStar)) k := by
    intro k
    have h := congrArg (fun z : Wq q A.domR => coeffS z k) hfix'
    rw [coeffS_sub] at h
    exact h
  let w1C : ℕ → ℝ → ℝ := fun k =>
    annulusModalC A hν hc har k (coeffC F k) (B.lC k) (B.rC k)
  let w2C : ℕ → ℝ → ℝ := fun k =>
    annulusModalC A hν hc har k (coeffC (N uStar) k) 0 0
  let w1S : ℕ → ℝ → ℝ := fun k =>
    annulusModalC A hν hc har k (coeffS F k) (B.lS k) (B.rS k)
  let w2S : ℕ → ℝ → ℝ := fun k =>
    annulusModalC A hν hc har k (coeffS (N uStar) k) 0 0
  let J1C : ∀ k, StrongSpaceC2On A.domR (w1C k) := fun k =>
    annulusModalJet A hν hc har k (coeffC F k) (B.lC k) (B.rC k)
  let J2C : ∀ k, StrongSpaceC2On A.domR (w2C k) := fun k =>
    annulusModalJet A hν hc har k (coeffC (N uStar) k) 0 0
  let J1S : ∀ k, StrongSpaceC2On A.domR (w1S k) := fun k =>
    annulusModalJet A hν hc har k (coeffS F k) (B.lS k) (B.rS k)
  let J2S : ∀ k, StrongSpaceC2On A.domR (w2S k) := fun k =>
    annulusModalJet A hν hc har k (coeffS (N uStar) k) 0 0
  have hEqC : ∀ k, EqOn (coeffCFun uStar k)
      (fun x => w1C k x + (-1) * w2C k x) A.domR.closed := by
    intro k x hx
    have hxI : x ∈ Set.Icc A.r1 A.r2 := hx
    have hv1 : coeffC uLin k ⟨x, hxI⟩ = w1C k x := by
      change coeffC (annulusLinSolution A hν hc har F B) k ⟨x, hxI⟩ = w1C k x
      rw [coeffC_annulusLinSolution, annulusLinCoeffC_apply]
      rfl
    have hv2 : coeffC (Sop (N uStar)) k ⟨x, hxI⟩ = w2C k x := by
      change coeffC (annulusLinInvZero A hν hc har (N uStar)) k ⟨x, hxI⟩ = w2C k x
      rw [coeffC_annulusLinInvZero, annulusLinCoeffC_apply]
      simp only [zeroBoundary]
      rfl
    have hxdom : x ∈ Set.Icc A.domR.a A.domR.b := hxI
    simp only [coeffCFun, closedFun]
    rw [dite_eq_left hxdom]
    rw [hcoeffC k, ContinuousMap.sub_apply, hv1, hv2]
    ring
  have hEqS : ∀ k, EqOn (coeffSFun uStar k)
      (fun x => w1S k x + (-1) * w2S k x) A.domR.closed := by
    intro k x hx
    have hxI : x ∈ Set.Icc A.r1 A.r2 := hx
    have hv1 : coeffS uLin k ⟨x, hxI⟩ = w1S k x := by
      change coeffS (annulusLinSolution A hν hc har F B) k ⟨x, hxI⟩ = w1S k x
      rw [coeffS_annulusLinSolution, annulusLinCoeffS_apply]
      rfl
    have hv2 : coeffS (Sop (N uStar)) k ⟨x, hxI⟩ = w2S k x := by
      change coeffS (annulusLinInvZero A hν hc har (N uStar)) k ⟨x, hxI⟩ = w2S k x
      rw [coeffS_annulusLinInvZero, annulusLinCoeffS_apply]
      simp only [zeroBoundary]
      rfl
    have hxdom : x ∈ Set.Icc A.domR.a A.domR.b := hxI
    simp only [coeffSFun, closedFun]
    rw [dite_eq_left hxdom]
    rw [hcoeffS k, ContinuousMap.sub_apply, hv1, hv2]
    ring
  let Jc : ∀ k, StrongSpaceC2On A.domR (coeffCFun uStar k) := fun k =>
    StrongSpaceC2On.congr ((J1C k).addScaled (J2C k) (-1)) (hEqC k)
  let Js : ∀ k, StrongSpaceC2On A.domR (coeffSFun uStar k) := fun k =>
    StrongSpaceC2On.congr ((J1S k).addScaled (J2S k) (-1)) (hEqS k)
  have hJc_left : ∀ k, coeffCFun uStar k A.r1 = B.lC k := by
    intro k
    rw [hEqC k (x := A.r1) ⟨le_rfl, A.hr12.le⟩]
    change w1C k A.r1 + (-1) * w2C k A.r1 = B.lC k
    have h1 : w1C k A.r1 = B.lC k := by
      dsimp [w1C]
      exact annulusModalC_left A hν hc har k (coeffC F k) (B.lC k) (B.rC k)
    have h2 : w2C k A.r1 = 0 := by
      dsimp [w2C]
      exact annulusModalC_left A hν hc har k (coeffC (N uStar) k) 0 0
    rw [h1, h2]
    ring
  have hJc_right : ∀ k, coeffCFun uStar k A.r2 = B.rC k := by
    intro k
    rw [hEqC k (x := A.r2) ⟨A.hr12.le, le_rfl⟩]
    change w1C k A.r2 + (-1) * w2C k A.r2 = B.rC k
    have h1 : w1C k A.r2 = B.rC k := by
      dsimp [w1C]
      exact annulusModalC_right A hν hc har k (coeffC F k) (B.lC k) (B.rC k)
    have h2 : w2C k A.r2 = 0 := by
      dsimp [w2C]
      exact annulusModalC_right A hν hc har k (coeffC (N uStar) k) 0 0
    rw [h1, h2]
    ring
  have hJs_left : ∀ k, coeffSFun uStar k A.r1 = B.lS k := by
    intro k
    rw [hEqS k (x := A.r1) ⟨le_rfl, A.hr12.le⟩]
    change w1S k A.r1 + (-1) * w2S k A.r1 = B.lS k
    have h1 : w1S k A.r1 = B.lS k := by
      dsimp [w1S]
      exact annulusModalC_left A hν hc har k (coeffS F k) (B.lS k) (B.rS k)
    have h2 : w2S k A.r1 = 0 := by
      dsimp [w2S]
      exact annulusModalC_left A hν hc har k (coeffS (N uStar) k) 0 0
    rw [h1, h2]
    ring
  have hJs_right : ∀ k, coeffSFun uStar k A.r2 = B.rS k := by
    intro k
    rw [hEqS k (x := A.r2) ⟨A.hr12.le, le_rfl⟩]
    change w1S k A.r2 + (-1) * w2S k A.r2 = B.rS k
    have h1 : w1S k A.r2 = B.rS k := by
      dsimp [w1S]
      exact annulusModalC_right A hν hc har k (coeffS F k) (B.lS k) (B.rS k)
    have h2 : w2S k A.r2 = 0 := by
      dsimp [w2S]
      exact annulusModalC_right A hν hc har k (coeffS (N uStar) k) 0 0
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
  have hJc_eq : ∀ k x, x ∈ A.domR.interior →
      -ν * (Jc k).fxx x + (ar x - ν / x) * (Jc k).fx x +
        M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * coeffCFun uStar k x =
        closedFun (coeffC (F - N uStar) k) x := by
    intro k x hx
    have e1 := annulusModalC_equation A hν hc har k (coeffC F k) (B.lC k) (B.rC k) hx
    have e2 := annulusModalC_equation A hν hc har k (coeffC (N uStar) k) 0 0 hx
    have hval := hEqC k (x := x) (Set.Ioo_subset_Icc_self hx)
    have hsrc : closedFun (coeffC (F - N uStar) k) x =
        closedFun (coeffC F k) x - closedFun (coeffC (N uStar) k) x := by
      rw [coeffC_sub]
      exact congrFun (closedFun_sub (coeffC F k) (coeffC (N uStar) k)) x
    rw [hval, hJc_fx k x, hJc_fxx k x, hsrc]
    dsimp only [J1C, J2C, w1C, w2C] at e1 e2 ⊢
    linear_combination e1 - e2
  have hJs_eq : ∀ k x, x ∈ A.domR.interior →
      -ν * (Js k).fxx x + (ar x - ν / x) * (Js k).fx x +
        M6a2D.AdvectiveAnnulus.radialModalReaction ν c k x * coeffSFun uStar k x =
        closedFun (coeffS (F - N uStar) k) x := by
    intro k x hx
    have e1 := annulusModalC_equation A hν hc har k (coeffS F k) (B.lS k) (B.rS k) hx
    have e2 := annulusModalC_equation A hν hc har k (coeffS (N uStar) k) 0 0 hx
    have hval := hEqS k (x := x) (Set.Ioo_subset_Icc_self hx)
    have hsrc : closedFun (coeffS (F - N uStar) k) x =
        closedFun (coeffS F k) x - closedFun (coeffS (N uStar) k) x := by
      rw [coeffS_sub]
      exact congrFun (closedFun_sub (coeffS F k) (coeffS (N uStar) k)) x
    rw [hval, hJs_fx k x, hJs_fxx k x, hsrc]
    dsimp only [J1S, J2S, w1S, w2S] at e1 e2 ⊢
    linear_combination e1 - e2
  let η0 : ℝ := M6a2D.AdvectiveAnnulus.modalEta A ν har.continuousOn
  let Cbd : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ := fun M0 T k =>
    (2 / ν) * ((M6a2D.AdvectiveAnnulus.radialReactionEnvelope A ν c k +
        2 * M6a2D.AdvectiveAnnulus.driftEnvelope A ν har.continuousOn / η0) * M0 k + T k)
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
    have h := annulus_summable_max_add_div (c := c) (l := B.lC) (r := B.rC)
      (h := fun k => ‖coeffC F k‖) (summable_bdy_lC_abs B) (summable_bdy_rC_abs B)
      (summable_coeffC_norm F)
    simpa only [M0C1] using h
  have hM0C1k2 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0C1 k := by
    have h := annulus_summable_max_add_div_k2 (c := c) (l := B.lC) (r := B.rC)
      (h := fun k => ‖coeffC F k‖) (summable_bdy_lC_k2 hq B) (summable_bdy_rC_k2 hq B)
      (summable_coeffC_k2 hq F)
    simpa only [M0C1] using h
  have hM0S1 : Summable M0S1 := by
    have h := annulus_summable_max_add_div (c := c) (l := B.lS) (r := B.rS)
      (h := fun k => ‖coeffS F k‖) (summable_bdy_lS_abs B) (summable_bdy_rS_abs B)
      (summable_coeffS_norm F)
    simpa only [M0S1] using h
  have hM0S1k2 : Summable fun (k : ℕ) => (k : ℝ) ^ 2 * M0S1 k := by
    have h := annulus_summable_max_add_div_k2 (c := c) (l := B.lS) (r := B.rS)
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
  have hCbC1 := annulus_modal_bound_summable A hν har (c := c)
     hM0C1 hM0C1k2 hTC1
  have hCbC2 := annulus_modal_bound_summable A hν har (c := c)
     hM0C2 hM0C2k2 hTC2
  have hCbS1 := annulus_modal_bound_summable A hν har (c := c)
     hM0S1 hM0S1k2 hTS1
  have hCbS2 := annulus_modal_bound_summable A hν har (c := c)
     hM0S2 hM0S2k2 hTS2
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
  have hboundC1 : ∀ k, (∀ x ∈ A.domR.closed, |(J1C k).fx x| ≤ M1bd M0C1 TC1 k) ∧
      (∀ x ∈ A.domR.closed, |(J1C k).fxx x| ≤ Cbd M0C1 TC1 k) := by
    intro k
    have hM0b : ∀ x ∈ A.domR.closed, |w1C k x| ≤ M0C1 k := by
      intro x hx
      dsimp [w1C, M0C1]
      exact annulusModalC_abs_le A hν hc har k (coeffC F k) (B.lC k) (B.rC k) (fun z _ => abs_closedFun_le (coeffC F k) z) hx
    have hTb : ∀ x ∈ A.domR.closed, |closedFun (coeffC F k) x| ≤ TC1 k :=
      fun x _ => abs_closedFun_le _ x
    have h := annulusModalC_derivative_bounds A hν hc har k (coeffC F k)
      (B.lC k) (B.rC k) (T := TC1 k) (B := max |B.lC k| |B.rC k|) hTb le_rfl
    simpa only [M1bd, Cbd, η0, J1C, w1C, TC1] using h
  have hboundC2 : ∀ k, (∀ x ∈ A.domR.closed, |(J2C k).fx x| ≤ M1bd M0C2 TC2 k) ∧
      (∀ x ∈ A.domR.closed, |(J2C k).fxx x| ≤ Cbd M0C2 TC2 k) := by
    intro k
    have hM0b : ∀ x ∈ A.domR.closed, |w2C k x| ≤ M0C2 k := by
      intro x hx
      have h := annulusModalC_abs_le A hν hc har k (coeffC (N uStar) k) 0 0
        (fun z _ => abs_closedFun_le (coeffC (N uStar) k) z) hx
      simpa only [w2C, M0C2, abs_zero, max_self, zero_add] using h
    have hTb : ∀ x ∈ A.domR.closed, |closedFun (coeffC (N uStar) k) x| ≤ TC2 k :=
      fun x _ => abs_closedFun_le _ x
    have h := annulusModalC_derivative_bounds A hν hc har k (coeffC (N uStar) k)
      0 0 (T := TC2 k) (B := 0) hTb (by simp)
    simpa only [M1bd, Cbd, η0, J2C, w2C, TC2, M0C2, zero_add] using h
  have hboundS1 : ∀ k, (∀ x ∈ A.domR.closed, |(J1S k).fx x| ≤ M1bd M0S1 TS1 k) ∧
      (∀ x ∈ A.domR.closed, |(J1S k).fxx x| ≤ Cbd M0S1 TS1 k) := by
    intro k
    have hM0b : ∀ x ∈ A.domR.closed, |w1S k x| ≤ M0S1 k := by
      intro x hx
      dsimp [w1S, M0S1]
      exact annulusModalC_abs_le A hν hc har k (coeffS F k) (B.lS k) (B.rS k) (fun z _ => abs_closedFun_le (coeffS F k) z) hx
    have hTb : ∀ x ∈ A.domR.closed, |closedFun (coeffS F k) x| ≤ TS1 k :=
      fun x _ => abs_closedFun_le _ x
    have h := annulusModalC_derivative_bounds A hν hc har k (coeffS F k)
      (B.lS k) (B.rS k) (T := TS1 k) (B := max |B.lS k| |B.rS k|) hTb le_rfl
    simpa only [M1bd, Cbd, η0, J1S, w1S, TS1] using h
  have hboundS2 : ∀ k, (∀ x ∈ A.domR.closed, |(J2S k).fx x| ≤ M1bd M0S2 TS2 k) ∧
      (∀ x ∈ A.domR.closed, |(J2S k).fxx x| ≤ Cbd M0S2 TS2 k) := by
    intro k
    have hM0b : ∀ x ∈ A.domR.closed, |w2S k x| ≤ M0S2 k := by
      intro x hx
      have h := annulusModalC_abs_le A hν hc har k (coeffS (N uStar) k) 0 0
        (fun z _ => abs_closedFun_le (coeffS (N uStar) k) z) hx
      simpa only [w2S, M0S2, abs_zero, max_self, zero_add] using h
    have hTb : ∀ x ∈ A.domR.closed, |closedFun (coeffS (N uStar) k) x| ≤ TS2 k :=
      fun x _ => abs_closedFun_le _ x
    have h := annulusModalC_derivative_bounds A hν hc har k (coeffS (N uStar) k)
      0 0 (T := TS2 k) (B := 0) hTb (by simp)
    simpa only [M1bd, Cbd, η0, J2S, w2S, TS2, M0S2, zero_add] using h
  have hJc_bounds : ∀ k,
      (∀ x ∈ A.domR.closed, |(Jc k).fx x| ≤ M1bd M0C1 TC1 k + M1bd M0C2 TC2 k) ∧
      (∀ x ∈ A.domR.closed, |(Jc k).fxx x| ≤ Cbd M0C1 TC1 k + Cbd M0C2 TC2 k) := by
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
      (∀ x ∈ A.domR.closed, |(Js k).fx x| ≤ M1bd M0S1 TS1 k + M1bd M0S2 TS2 k) ∧
      (∀ x ∈ A.domR.closed, |(Js k).fxx x| ≤ Cbd M0S1 TS1 k + Cbd M0S2 TS2 k) := by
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
      add_nonneg (annulus_modal_bound_fx_nonneg A hν hc har k (hM0C1n k) (norm_nonneg _))
        (annulus_modal_bound_fx_nonneg A hν hc har k (hM0C2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJc_bounds k).1 x.1 (show x.1 ∈ A.domR.closed from x.2)
  have hnorm_fxS : ∀ k,
      ‖closedMapClosed (Js k).continuousOn_fx‖ ≤ M1bd M0S1 TS1 k + M1bd M0S2 TS2 k := by
    intro k
    have hnon : 0 ≤ M1bd M0S1 TS1 k + M1bd M0S2 TS2 k :=
      add_nonneg (annulus_modal_bound_fx_nonneg A hν hc har k (hM0S1n k) (norm_nonneg _))
        (annulus_modal_bound_fx_nonneg A hν hc har k (hM0S2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJs_bounds k).1 x.1 (show x.1 ∈ A.domR.closed from x.2)
  have hnorm_fxxC : ∀ k,
      ‖closedMapClosed (Jc k).continuous_fxx‖ ≤ Cbd M0C1 TC1 k + Cbd M0C2 TC2 k := by
    intro k
    have hnon : 0 ≤ Cbd M0C1 TC1 k + Cbd M0C2 TC2 k :=
      add_nonneg (annulus_modal_bound_C_nonneg A hν hc har k (hM0C1n k) (norm_nonneg _))
        (annulus_modal_bound_C_nonneg A hν hc har k (hM0C2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJc_bounds k).2 x.1 (show x.1 ∈ A.domR.closed from x.2)
  have hnorm_fxxS : ∀ k,
      ‖closedMapClosed (Js k).continuous_fxx‖ ≤ Cbd M0S1 TS1 k + Cbd M0S2 TS2 k := by
    intro k
    have hnon : 0 ≤ Cbd M0S1 TS1 k + Cbd M0S2 TS2 k :=
      add_nonneg (annulus_modal_bound_C_nonneg A hν hc har k (hM0S1n k) (norm_nonneg _))
        (annulus_modal_bound_C_nonneg A hν hc har k (hM0S2n k) (norm_nonneg _))
    rw [ContinuousMap.norm_le _ hnon]
    intro x
    rw [Real.norm_eq_abs, closedMapClosed_apply]
    exact (hJs_bounds k).2 x.1 (show x.1 ∈ A.domR.closed from x.2)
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
  have hrec := annulusJet_of_modal_jets A hq ar (u := uStar)
    (source := F - N uStar) B Jc Js hJc_left hJc_right hJs_left hJs_right hJc_eq hJs_eq hsum_fx hsum_fxx
  refine ⟨uStar, huStar_norm, by simpa only [uLin, Sop] using hfix', ?_, ?_⟩
  · intro v hv hvf
    exact huniq v hv hvf
  · obtain ⟨J, heval, hpde, hleft, hright⟩ := hrec
    refine ⟨J, heval, ?_, hleft, hright⟩
    intro x hx y
    have hp := hpde x hx y
    have hxI : x ∈ Set.Icc A.r1 A.r2 := Set.Ioo_subset_Icc_self hx
    have hsubE : eval (F - N uStar) x y =
        eval F x y - N_pt x y (modeFunction uStar x y) := by
      rw [eval_sub, hN_eval, eval_eq_modeFunction uStar hxI y]
    rw [hsubE] at hp
    linarith


/-- Polynomial-reaction specialization of `annulus_semilinear_exists_unique`. -/
theorem annulus_semilinear_exists_unique_poly (A : Annulus2D) {q : ℕ} (hq : 2 ≤ q)
    {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (ar : ℝ → ℝ) (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (F : Wq q A.domR) (B : BoundaryModes q A.domR) (d : ℕ) (β : ℕ → Wq q A.domR)
    {R : ℝ} (hR : 0 ≤ R)
    (hRmap : ‖annulusLinSolution A hν hc har F B‖ +
      (1 / c) * (∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1)) ≤ R)
    (hLc : (∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m)) / c < 1) :
    let S := A.toStrip
    ∃ uStar : Wq q A.domR, ‖uStar‖ ≤ R ∧
      uStar = annulusLinSolution A hν hc har F B -
        annulusLinInvZero A hν hc har (polyReaction d β uStar) ∧
      (∀ v : Wq q A.domR, ‖v‖ ≤ R →
        v = annulusLinSolution A hν hc har F B -
          annulusLinInvZero A hν hc har (polyReaction d β v) → v = uStar) ∧
      ∃ J : StripEllipticJet2D S (modeFunction uStar),
        (∀ x ∈ A.domR.closed, ∀ y, eval uStar x y = modeFunction uStar x y) ∧
        (∀ x ∈ A.domR.interior, ∀ y,
          -ν * J.uxx x y - ν * x⁻¹ ^ 2 * J.uyy x y + (ar x - ν / x) * J.ux x y +
            c * modeFunction uStar x y +
              polyReactionPt d β x y (modeFunction uStar x y) = eval F x y) ∧
        (∀ y, modeFunction uStar A.r1 y = bdyLeftFun B y) ∧
        (∀ y, modeFunction uStar A.r2 y = bdyRightFun B y) := by
  have hM : 0 ≤ ∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1) :=
    polyReaction_norm_bound_const_nonneg d β hR
  have hL : 0 ≤ ∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m) :=
    polyReaction_lipschitz_const_nonneg d β hR
  have hb : ∀ u : Wq q A.domR, ‖u‖ ≤ R → ‖polyReaction d β u‖ ≤
      ∑ m ∈ Finset.range d, ‖β m‖ * R ^ (m + 1) :=
    fun u hu => polyReaction_norm_le d β u hu hR
  have hl : ∀ u v : Wq q A.domR, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖polyReaction d β u - polyReaction d β v‖ ≤
        (∑ m ∈ Finset.range d, ‖β m‖ * (((m : ℝ) + 1) * R ^ m)) * ‖u - v‖ :=
    fun u v hu hv => polyReaction_lipschitz d β u v hu hv hR
  have hev : ∀ (u : Wq q A.domR) (x y : ℝ),
      eval (polyReaction d β u) x y = polyReactionPt d β x y (eval u x y) := by
    intro u x y
    simpa only [polyReactionPt] using eval_polyReaction d β u x y
  exact annulus_semilinear_exists_unique A hq hν hc ar har F B
    (polyReaction d β) (polyReactionPt d β) hev hR hM hL hb hl hRmap hLc

/-- Global uniqueness among all classical annulus solutions once the total
reaction `z ↦ c z + N_pt(r,θ,z)` is strictly increasing. -/
theorem annulus_semilinear_classical_uniqueness (A : Annulus2D) {q : ℕ}
    {ν c : ℝ} (hν : 0 < ν)
    (ar : ℝ → ℝ) (F : Wq q A.domR) (B : BoundaryModes q A.domR) (N_pt : ℝ → ℝ → ℝ → ℝ)
    {uStar : Wq q A.domR}
    {J : StripEllipticJet2D A.toStrip (modeFunction uStar)}
    (huPDE : ∀ x ∈ A.domR.interior, ∀ y,
      -ν * J.uxx x y - ν * x⁻¹ ^ 2 * J.uyy x y + (ar x - ν / x) * J.ux x y +
        c * modeFunction uStar x y + N_pt x y (modeFunction uStar x y) = eval F x y)
    (huleft : ∀ y, modeFunction uStar A.r1 y = bdyLeftFun B y)
    (huright : ∀ y, modeFunction uStar A.r2 y = bdyRightFun B y)
    {v : ℝ → ℝ → ℝ}
    {Jv : StripEllipticJet2D A.toStrip v}
    (hvPDE : ∀ x ∈ A.domR.interior, ∀ y,
      -ν * Jv.uxx x y - ν * x⁻¹ ^ 2 * Jv.uyy x y + (ar x - ν / x) * Jv.ux x y +
        c * v x y + N_pt x y (v x y) = eval F x y)
    (hvleft : ∀ y, v A.r1 y = bdyLeftFun B y)
    (hvright : ∀ y, v A.r2 y = bdyRightFun B y)
    (hmono : ∀ x ∈ A.domR.interior, ∀ y, ∀ z w : ℝ, z < w →
      c * z + N_pt x y z < c * w + N_pt x y w) :
    ∀ x ∈ A.domR.closed, ∀ y, modeFunction uStar x y = v x y := by
  let Bpt : ℝ → ℝ → ℝ → ℝ := fun x y z => c * z + N_pt x y z
  let Fpt : ℝ → ℝ → ℝ := fun x y => eval F x y
  have hu : AnnulusNonlinearSolution A ν
      (fun r _ _ => ar r) (fun _ _ _ => 0) Bpt Fpt
      (bdyLeftFun B) (bdyRightFun B) (modeFunction uStar) :=
    { jet := J
      residual := by
        intro r hr θ
        have h := huPDE r hr θ
        dsimp only [Bpt, Fpt, annulusPolarResidual]
        linarith
      left := huleft
      right := huright }
  have hv : AnnulusNonlinearSolution A ν
      (fun r _ _ => ar r) (fun _ _ _ => 0) Bpt Fpt
      (bdyLeftFun B) (bdyRightFun B) v :=
    { jet := Jv
      residual := by
        intro r hr θ
        have h := hvPDE r hr θ
        dsimp only [Bpt, Fpt, annulusPolarResidual]
        linarith
      left := hvleft
      right := hvright }
  exact annulus_semilinear_uniqueness A hν hu hv hmono

end

end M6a2D.NonlinearAnnulus
