/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.DriftDirichlet
import SingularPerturbation.Framework.TwoDim.Coordinates
import SingularPerturbation.Framework.TwoDim.StripFourierSeries

/-! # Polar annulus comparison, Cartesian semantics, and Fourier series -/

set_option autoImplicit false

namespace M6a2D.AdvectiveAnnulus

open M6a2D M6a2D.StripSeries M7a1D Set Function Real Filter
open scoped Topology ContDiff Interval

noncomputable section

/-- The physical polar residual is
`-ν*(U_rr+r⁻¹*U_r+r⁻¹^2*U_θθ)+a_r*U_r+a_θ*U_θ+c*U-F`. -/
def annulusProblem (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    (ar aθ c F : ℝ → ℝ → ℝ) : Elliptic2DProblem A.toStrip.interior where
  a11 _ _ := ν
  a22 r _ := ν * r⁻¹ ^ 2
  b1 r θ := ar r θ - ν / r
  b2 := aθ
  reaction r θ z := c r θ * z
  source := F
  ha11_pos _ _ _ := hν
  ha22_pos _r _ hr := mul_pos hν (sq_pos_of_pos (inv_pos.mpr (A.hr1.trans hr.1.1)))

/-- Dirichlet operators on the inner and outer circles, on the real angular cover. -/
def annulusEdge (_A : Annulus2D) (G : ℝ → ℝ) : BoundaryOp2D :=
  BoundaryOp2D.dirichlet (fun θ _ => G θ)

/-- Translation of a classical periodic polar jet. -/
def translate {A : Annulus2D} {v : ℝ → ℝ → ℝ} (J : StripEllipticJet2D A.toStrip v) (q : ℝ) :
    StripEllipticJet2D A.toStrip (fun r θ => v r θ + q) where
  ux := J.ux
  uxx := J.uxx
  uy := J.uy
  uyy := J.uyy
  dx r θ h := (J.dx r θ h).add_const q
  dxx := J.dxx
  dy r θ h := (J.dy r θ h).add_const q
  dyy := J.dyy
  left θ := (J.left θ).add_const q
  right θ := (J.right θ).add_const q
  continuousOn := J.continuousOn.add continuousOn_const
  periodicY r hr θ := congrArg (· + q) (J.periodicY r hr θ)

theorem translate_residual {A : Annulus2D} {ν : ℝ} (hν : 0 < ν)
    (ar aθ c F : ℝ → ℝ → ℝ) {v : ℝ → ℝ → ℝ} (J : StripEllipticJet2D A.toStrip v)
    (q r θ : ℝ) :
    (annulusProblem A hν ar aθ c F).residualOn (translate J q).toInteriorJet2D r θ =
      (annulusProblem A hν ar aθ c F).residualOn J.toInteriorJet2D r θ + c r θ * q := by
  simp only [annulusProblem, Elliptic2DProblem.residualOn, Elliptic2DProblem.ellipticResidual,
    translate]
  ring

/-- General comparison error bound on the true periodic annulus, with variable radial
and angular advection.  No bounded-drift hypothesis is required. -/
theorem annulus_polar_dirichlet_error_bound {A : Annulus2D} {ν c₀ δ : ℝ}
    (hν : 0 < ν) (hc₀ : 0 < c₀) (hδ : 0 ≤ δ)
    (ar aθ c F : ℝ → ℝ → ℝ) (hc : ∀ r ∈ A.domR.interior, ∀ θ, c₀ ≤ c r θ)
    {G H : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {U : StripEllipticJet2D A.toStrip u}
    (hu : StripEllipticSolution (annulusProblem A hν ar aθ c F)
      (annulusEdge A G) (annulusEdge A H) U)
    (J : StripEllipticJet2D A.toStrip v)
    (hres : ∀ r ∈ A.domR.interior, ∀ θ,
      |(annulusProblem A hν ar aθ c F).residualOn J.toInteriorJet2D r θ| ≤ c₀ * δ)
    (h0 : ∀ θ, |v A.r1 θ - G θ| ≤ δ) (h1 : ∀ θ, |v A.r2 θ - H θ| ≤ δ) :
    ∀ r ∈ A.domR.closed, ∀ θ, |u r θ - v r θ| ≤ δ := by
  have hl (θ : ℝ) : u A.r1 θ - G θ = 0 := by
    simpa [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalLeft, Annulus2D.domR, Annulus2D.toStrip] using hu.left θ
  have hr (θ : ℝ) : u A.r2 θ - H θ = 0 := by
    simpa [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalRight, Annulus2D.domR, Annulus2D.toStrip] using hu.right θ
  have lo : StripEllipticOrder (annulusProblem A hν ar aθ c F)
      (annulusEdge A G) (annulusEdge A H) (translate U (-δ)) J := by
    refine ⟨fun r hr θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · rw [translate_residual, hu.residual r hr θ]
      have hr0 := (abs_le.mp (hres r hr θ)).1
      have hcδ := mul_le_mul_of_nonneg_right (hc r hr θ) hδ
      linarith
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, translate, one_mul, zero_mul, sub_zero,
        Annulus2D.toStrip]
      change u A.r1 θ + -δ - G θ ≤ v A.r1 θ - G θ
      linarith [(abs_le.mp (h0 θ)).1, hl θ]
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, translate, one_mul, zero_mul, add_zero,
        Annulus2D.toStrip]
      change u A.r2 θ + -δ - H θ ≤ v A.r2 θ - H θ
      linarith [(abs_le.mp (h1 θ)).1, hr θ]
  have hi : StripEllipticOrder (annulusProblem A hν ar aθ c F)
      (annulusEdge A G) (annulusEdge A H) J (translate U δ) := by
    refine ⟨fun r hr θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · rw [translate_residual, hu.residual r hr θ]
      have hr0 := (abs_le.mp (hres r hr θ)).2
      have hcδ := mul_le_mul_of_nonneg_right (hc r hr θ) hδ
      linarith
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalLeft, translate, one_mul, zero_mul, sub_zero,
        Annulus2D.toStrip]
      change v A.r1 θ - G θ ≤ u A.r1 θ + δ - G θ
      linarith [(abs_le.mp (h0 θ)).2, hl θ]
    · simp only [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus,
        BoundaryOp2D.slice, M7a1D.BoundaryOp1D.evalRight, translate, one_mul, zero_mul, add_zero,
        Annulus2D.toStrip]
      change v A.r2 θ - H θ ≤ u A.r2 θ + δ - H θ
      linarith [(abs_le.mp (h1 θ)).2, hr θ]
  have mono (r : ℝ) (hr : r ∈ A.domR.interior) (θ : ℝ) :
      StrictMono ((annulusProblem A hν ar aθ c F).reaction r θ) := by
    intro z w hzw
    exact mul_lt_mul_of_pos_left hzw (hc₀.trans_le (hc r hr θ))
  have pl : (annulusEdge A G).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  have pr : (annulusEdge A H).IsStrictRobinOrDirichlet := ⟨zero_lt_one, le_rfl⟩
  intro r hr θ
  have hlo := strip_elliptic_comparison _ pl pr lo (fun a ha b h => mono a ha b h) r hr θ
  have hhi := strip_elliptic_comparison _ pl pr hi (fun a ha b h => mono a ha b h) r hr θ
  change u r θ + -δ ≤ v r θ at hlo
  change v r θ ≤ u r θ + δ at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Cartesian data whose drift is radial in the genuine planar annulus. -/
def radialCartesianData {ν : ℝ} (hν : 0 < ν) (ar : ℝ → ℝ) (c : ℝ) (F : Plane → ℝ) :
    CartesianEllipticData2D where
  ν := ν
  hν := hν
  drift p :=
    let ρ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    (ar ρ * p.1 / ρ, ar ρ * p.2 / ρ)
  reaction _ z := c * z
  source := F

private theorem annulus_jet_derivs {Ω : Set Plane} (ho : IsOpen Ω)
    {u : ℝ → ℝ → ℝ} (J : InteriorJet2D Ω u) {x y : ℝ} (hp : (x,y) ∈ Ω) :
    J.ux x y = deriv (fun z => u z y) x ∧
      J.uxx x y = deriv (deriv (fun z => u z y)) x ∧
      J.uy x y = deriv (u x) y ∧ J.uyy x y = deriv (deriv (u x)) y := by
  have hx : ∀ᶠ z in 𝓝 x, (z,y) ∈ Ω := ((continuous_id.prodMk continuous_const).continuousAt)
    (ho.mem_nhds hp)
  have hy : ∀ᶠ z in 𝓝 y, (x,z) ∈ Ω := ((continuous_const.prodMk continuous_id).continuousAt)
    (ho.mem_nhds hp)
  have ex : (fun z => J.ux z y) =ᶠ[𝓝 x] deriv (fun z => u z y) :=
    hx.mono fun z hz => (J.dx z y hz).deriv.symm
  have ey : J.uy x =ᶠ[𝓝 y] deriv (u x) := hy.mono fun z hz => (J.dy x z hz).deriv.symm
  exact ⟨(J.dx x y hp).deriv.symm, (J.dxx x y hp).deriv.symm.trans ex.deriv_eq,
    (J.dy x y hp).deriv.symm, (J.dyy x y hp).deriv.symm.trans ey.deriv_eq⟩

/-- Explicit semantic bridge: a Cartesian `C²` solution pulled back to the annulus has
exactly the Cartesian residual supplied by the public polar-Laplacian theorem. -/
theorem annulus_polar_cartesian_bridge (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    (ar : ℝ → ℝ) (c : ℝ) (F : Plane → ℝ) {u : Plane → ℝ}
    (U : StripEllipticJet2D A.toStrip (polarPullback u)) {r θ : ℝ}
    (hp : (r, θ) ∈ A.toStrip.interior) (hu : ContDiffAt ℝ 2 u (polarMap r θ)) :
    (annulusProblem A hν (fun r _ => ar r) (fun _ _ => 0) (fun _ _ => c)
        (fun r θ => F (polarMap r θ))).residualOn U.toInteriorJet2D r θ =
      (radialCartesianData hν ar c F).residual u (polarMap r θ) := by
  have hr : 0 < r := A.hr1.trans hp.1.1
  have hd := hu.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  obtain ⟨hx, hxx, hy, hyy⟩ := annulus_jet_derivs (isOpen_Ioo.prod isOpen_univ)
    U.toInteriorJet2D hp
  unfold Elliptic2DProblem.residualOn Elliptic2DProblem.ellipticResidual
    CartesianEllipticData2D.residual
  rw [hx, hxx, hy, hyy, polarPullback_laplacian_eq hr.ne' hu]
  simp only [annulusProblem, radialCartesianData]
  rw [show Real.sqrt ((polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2) = r from
    polarMap_radius hr.le]
  rw [show deriv (fun z => polarPullback u z θ) r =
      (planeGrad u (polarMap r θ)).1 * Real.cos θ +
        (planeGrad u (polarMap r θ)).2 * Real.sin θ from
    (polarPullback_hasDerivAt_r hd).deriv]
  rw [show polarPullback u r θ = u (polarMap r θ) from rfl]
  simp only [polarMap, planeDot]
  field_simp [hr.ne']
  ring

/-- The drift expected by the public one-dimensional solver. -/
def radialLibraryDrift (ν : ℝ) (ar : ℝ → ℝ) (r : ℝ) : ℝ := ν / r - ar r

/-- Angular mode `k` contributes `ν*k²/r²` to the radial reaction. -/
def radialModalReaction (ν c : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  c + ν * (k : ℝ) ^ 2 * r⁻¹ ^ 2

theorem radialLibraryDrift_contDiffOn (A : Annulus2D) {ν : ℝ}
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) :
    ContDiffOn ℝ 1 (radialLibraryDrift ν ar) A.domR.closed := by
  have hn : ∀ r ∈ A.domR.closed, r ≠ 0 := fun r hr => (A.hr1.trans_le hr.1).ne'
  exact (contDiffOn_const.div contDiffOn_id hn).sub har

theorem radialModalReaction_continuousOn (A : Annulus2D) (ν c : ℝ) (k : ℕ) :
    ContinuousOn (radialModalReaction ν c k) A.domR.closed := by
  have hn : ∀ r ∈ A.domR.closed, r ≠ 0 := fun r hr => (A.hr1.trans_le hr.1).ne'
  exact continuousOn_const.add
    (continuousOn_const.mul ((continuousOn_id.inv₀ hn).pow 2))

theorem radialModalReaction_nonneg (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν)
    (hc : 0 < c) (k : ℕ) : ∀ r ∈ A.domR.closed, 0 ≤ radialModalReaction ν c k r := by
  intro r hr
  unfold radialModalReaction
  positivity

theorem radialModalReaction_lower (A : Annulus2D) {ν : ℝ} (hν : 0 < ν) (c : ℝ) (k : ℕ) :
    ∀ r ∈ A.domR.closed, c ≤ radialModalReaction ν c k r := by
  intro r hr
  unfold radialModalReaction
  have hr0 : 0 < r := A.hr1.trans_le hr.1
  have hk : 0 ≤ ν * (k : ℝ) ^ 2 * r⁻¹ ^ 2 :=
    mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Unconditional radial modal existence and uniqueness on the closed annulus interval. -/
theorem annulus_modal_exists_unique (A : Annulus2D) {ν c ga gb : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ}
    (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g A.domR.closed) :
    ∃ u, IsDriftLinearDirichlet A.domR ν (radialLibraryDrift ν ar)
        (radialModalReaction ν c k) g ga gb u ∧
      ∀ v, IsDriftLinearDirichlet A.domR ν (radialLibraryDrift ν ar)
        (radialModalReaction ν c k) g ga gb v → EqOn u v A.domR.closed := by
  exact elliptic_1d_drift_linear_exists_unique hν (radialLibraryDrift_contDiffOn A har)
    (radialModalReaction_continuousOn A ν c k) (radialModalReaction_nonneg A hν hc k) hg

/-- Selected radial mode supplied by the public solver. -/
def modalAmp (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ) : ℝ → ℝ :=
  Classical.choose (annulus_modal_exists_unique A hν hc har k hh (ga := l) (gb := r))

/-- Its closed-side `C²` jet. -/
def modalJet (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ) :
    StrongSpaceC2On A.domR (modalAmp A hν hc har h l r hh k) :=
  let hs := annulus_modal_exists_unique A hν hc har k hh (ga := l) (gb := r)
  Classical.choose (Classical.choose_spec hs).1

theorem modalAmp_spec (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ) :
    modalAmp A hν hc har h l r hh k A.r1 = l ∧
      modalAmp A hν hc har h l r hh k A.r2 = r ∧
      ∀ x ∈ A.domR.interior,
        -ν * (modalJet A hν hc har h l r hh k).fxx x -
          radialLibraryDrift ν ar x * (modalJet A hν hc har h l r hh k).fx x +
          radialModalReaction ν c k x * modalAmp A hν hc har h l r hh k x = h x := by
  let hs := annulus_modal_exists_unique A hν hc har k hh (ga := l) (gb := r)
  exact Classical.choose_spec (Classical.choose_spec hs).1

theorem modalAmp_left (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ) :
    modalAmp A hν hc har h l r hh k A.r1 = l := (modalAmp_spec A hν hc har h l r hh k).1

theorem modalAmp_right (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ) :
    modalAmp A hν hc har h l r hh k A.r2 = r := (modalAmp_spec A hν hc har h l r hh k).2.1

theorem modalAmp_equation (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ)
    {x : ℝ} (hx : x ∈ A.domR.interior) :
    -ν * (modalJet A hν hc har h l r hh k).fxx x +
      (ar x - ν / x) * (modalJet A hν hc har h l r hh k).fx x +
      radialModalReaction ν c k x * modalAmp A hν hc har h l r hh k x = h x := by
  have H := (modalAmp_spec A hν hc har h l r hh k).2.2 x hx
  unfold radialLibraryDrift at H
  linarith

/-- Maximum-principle bound with the uniform reaction floor `c`. -/
theorem modalAmp_abs_le (A : Annulus2D) {ν c T : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ)
    (hT : ∀ x ∈ A.domR.closed, |h x| ≤ T) {x : ℝ} (hx : x ∈ A.domR.closed) :
    |modalAmp A hν hc har h l r hh k x| ≤ max |l| |r| + T / c := by
  let w := modalAmp A hν hc har h l r hh k
  let J := modalJet A hν hc har h l r hh k
  let M := max |l| |r| + T / c
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT A.r1 ⟨le_rfl, A.hr12.le⟩)
  have hM0 : 0 ≤ M := add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (div_nonneg hT0 hc.le)
  have hsource (z : ℝ) (hz : z ∈ A.domR.closed) : |h z| ≤ c * M := by
    have hcM : c * M = c * max |l| |r| + T := by
      dsimp [M]
      field_simp [hc.ne']
    rw [hcM]
    exact (hT z hz).trans (le_add_of_nonneg_left
      (mul_nonneg hc.le ((abs_nonneg _).trans (le_max_left _ _))))
  have heq (z : ℝ) (hz : z ∈ A.domR.interior) :
      -ν * J.fxx z - radialLibraryDrift ν ar z * J.fx z +
        radialModalReaction ν c k z * w z = h z :=
    (modalAmp_spec A hν hc har h l r hh k).2.2 z hz
  have hlo : -M ≤ w x := by
    let L := StrongSpaceC2On.constant A.domR (-M)
    have hcmp := elliptic_1d_drift_weak_comparison (D := A.domR)
      (ν := ν) (a := radialLibraryDrift ν ar) (b := radialModalReaction ν c k)
      hν (radialLibraryDrift_contDiffOn A har).continuousOn
      (radialModalReaction_nonneg A hν hc k) L J
      (hends := ⟨by
        change -M ≤ modalAmp A hν hc har h l r hh k A.r1
        rw [modalAmp_left A hν hc har h l r hh k]
        exact (abs_le.mp ((le_max_left |l| |r|).trans
          (le_add_of_nonneg_right (div_nonneg hT0 hc.le)))).1,
        by
          change -M ≤ modalAmp A hν hc har h l r hh k A.r2
          rw [modalAmp_right A hν hc har h l r hh k]
          exact (abs_le.mp ((le_max_right |l| |r|).trans
            (le_add_of_nonneg_right (div_nonneg hT0 hc.le)))).1⟩)
      (hres := fun z hz => by
        change -ν * (0 : ℝ) - radialLibraryDrift ν ar z * (0 : ℝ) +
          radialModalReaction ν c k z * (-M) ≤
          -ν * J.fxx z - radialLibraryDrift ν ar z * J.fx z + radialModalReaction ν c k z * w z
        simp only [mul_zero, sub_self, zero_add]
        rw [heq z hz]
        have hm := mul_le_mul_of_nonneg_left (radialModalReaction_lower A hν c k z
          (Ioo_subset_Icc_self hz)) hM0
        have hs := hsource z (Ioo_subset_Icc_self hz)
        have hgamma : 0 ≤ radialModalReaction ν c k z :=
          radialModalReaction_nonneg A hν hc k z (Ioo_subset_Icc_self hz)
        nlinarith [neg_le_abs (h z)])
    exact hcmp x hx
  have hhi : w x ≤ M := by
    let U := StrongSpaceC2On.constant A.domR M
    have hcmp := elliptic_1d_drift_weak_comparison (D := A.domR)
      (ν := ν) (a := radialLibraryDrift ν ar) (b := radialModalReaction ν c k)
      hν (radialLibraryDrift_contDiffOn A har).continuousOn
      (radialModalReaction_nonneg A hν hc k) J U
      (hends := ⟨by
        change modalAmp A hν hc har h l r hh k A.r1 ≤ M
        rw [modalAmp_left A hν hc har h l r hh k]
        exact (abs_le.mp ((le_max_left |l| |r|).trans
          (le_add_of_nonneg_right (div_nonneg hT0 hc.le)))).2,
        by
          change modalAmp A hν hc har h l r hh k A.r2 ≤ M
          rw [modalAmp_right A hν hc har h l r hh k]
          exact (abs_le.mp ((le_max_right |l| |r|).trans
            (le_add_of_nonneg_right (div_nonneg hT0 hc.le)))).2⟩)
      (hres := fun z hz => by
        change -ν * J.fxx z - radialLibraryDrift ν ar z * J.fx z +
          radialModalReaction ν c k z * w z ≤
          -ν * (0 : ℝ) - radialLibraryDrift ν ar z * (0 : ℝ) + radialModalReaction ν c k z * M
        simp only [mul_zero, sub_self, zero_add]
        rw [heq z hz]
        have hm := mul_le_mul_of_nonneg_left (radialModalReaction_lower A hν c k z
          (Ioo_subset_Icc_self hz)) hM0
        have hs := hsource z (Ioo_subset_Icc_self hz)
        have hgamma : 0 ≤ radialModalReaction ν c k z :=
          radialModalReaction_nonneg A hν hc k z (Ioo_subset_Icc_self hz)
        nlinarith [le_abs_self (h z)])
    exact hcmp x hx
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- First-derivative interpolation on a subinterval of an arbitrary positive-radius domain. -/
theorem strong_first_derivative_bound_annulus {D : Domain1D} {w : ℝ → ℝ}
    (J : StrongSpaceC2On D w) {a b M₀ M₂ : ℝ} (hab : a < b)
    (ha : D.a ≤ a) (hb : b ≤ D.b)
    (h0 : ∀ z ∈ D.closed, |w z| ≤ M₀)
    (h2 : ∀ z ∈ D.closed, |J.fxx z| ≤ M₂) {x : ℝ} (hx : x ∈ Icc a b) :
    |J.fx x| ≤ 2 * M₀ / (b - a) + (b - a) * M₂ := by
  have hsub : Icc a b ⊆ D.closed := fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
  have hi : Ioo a b ⊆ D.interior := fun z hz => ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope w J.fx hab
    (J.continuousOn.mono hsub) (fun t ht => (J.toSpaceJet2On.interior_deriv t (hi ht)).1)
  have hz0 : z ∈ D.closed := hsub (Ioo_subset_Icc_self hz)
  have hpoint : |J.fx z| ≤ 2 * M₀ / (b - a) := by
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab)]
    apply (div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le)
    exact (abs_sub _ _).trans (by
      linarith [h0 b (hsub ⟨hab.le, le_rfl⟩), h0 a (hsub ⟨le_rfl, hab.le⟩)])
  have hdiff : |J.fx x - J.fx z| ≤ M₂ * |x - z| := by
    rcases le_total z x with hzx | hxz
    · have H := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := J.fx) (f' := J.fxx) (a := z) (b := x) (C := M₂)
        (fun t ht => by
          have hd := J.deriv2 t (hsub (Icc_subset_Icc hz.1.le hx.2 ht))
          change HasDerivWithinAt J.fx (J.fxx t) D.closed t at hd
          exact hd.mono (Icc_subset_Icc (ha.trans hz.1.le) (hx.2.trans hb)))
        (fun t ht => (Real.norm_eq_abs _).trans_le
          (h2 t (hsub (Icc_subset_Icc hz.1.le hx.2 (Ico_subset_Icc_self ht)))))
        x ⟨hzx, le_rfl⟩
      rw [Real.norm_eq_abs] at H
      calc
        |J.fx x - J.fx z| ≤ M₂ * (x - z) := H
        _ = M₂ * |x - z| := by rw [abs_of_nonneg (sub_nonneg.mpr hzx)]
    · have H := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := J.fx) (f' := J.fxx) (a := x) (b := z) (C := M₂)
        (fun t ht => by
          have hd := J.deriv2 t (hsub (Icc_subset_Icc hx.1 hz.2.le ht))
          change HasDerivWithinAt J.fx (J.fxx t) D.closed t at hd
          exact hd.mono (Icc_subset_Icc (ha.trans hx.1) (hz.2.le.trans hb)))
        (fun t ht => (Real.norm_eq_abs _).trans_le
          (h2 t (hsub (Icc_subset_Icc hx.1 hz.2.le (Ico_subset_Icc_self ht)))))
        z ⟨hxz, le_rfl⟩
      rw [Real.norm_eq_abs] at H
      calc
        |J.fx x - J.fx z| = |J.fx z - J.fx x| := abs_sub_comm _ _
        _ ≤ M₂ * (z - x) := H
        _ = M₂ * |x - z| := by rw [abs_of_nonpos (sub_nonpos.mpr hxz)]; ring
  have hlen : |x - z| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
  calc
    |J.fx x| ≤ |J.fx z| + |J.fx x - J.fx z| := by
      calc
        |J.fx x| = |J.fx z + (J.fx x - J.fx z)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * M₀ / (b - a) + M₂ * |x - z| := add_le_add hpoint hdiff
    _ ≤ 2 * M₀ / (b - a) + (b - a) * M₂ := by
      have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (h2 x (hsub hx))
      nlinarith

/-- Short-interval interpolation on the whole closed radial interval. -/
theorem strong_first_derivative_bound_short_annulus {D : Domain1D} {w : ℝ → ℝ}
    (J : StrongSpaceC2On D w) {η M₀ M₂ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ D.length)
    (h0 : ∀ z ∈ D.closed, |w z| ≤ M₀)
    (h2 : ∀ z ∈ D.closed, |J.fxx z| ≤ M₂) {x : ℝ} (hx : x ∈ D.closed) :
    |J.fx x| ≤ 2 * M₀ / η + η * M₂ := by
  by_cases h : x ≤ D.b - η
  · have H := strong_first_derivative_bound_annulus J (a := x) (b := x + η) (by linarith)
      hx.1 (by linarith) h0 h2 (x := x) ⟨le_rfl, by linarith⟩
    simpa only [add_sub_cancel_left] using H
  · have hx' : D.b - η ≤ x := by linarith
    have H := strong_first_derivative_bound_annulus J (a := D.b - η) (b := D.b) (by linarith)
      (by dsimp [Domain1D.length] at hη1; linarith) le_rfl h0 h2 (x := x) ⟨hx', hx.2⟩
    have he : D.b - (D.b - η) = η := by ring
    rw [he] at H
    exact H

/-- Uniform absolute envelope of the physical radial drift `a_r-ν/r`. -/
theorem exists_annulus_abs_bound (A : Annulus2D) {f : ℝ → ℝ}
    (hf : ContinuousOn f A.domR.closed) : ∃ Q ≥ 0, ∀ x ∈ A.domR.closed, |f x| ≤ Q := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := fun x => |f x|) ⟨A.r1, le_rfl, A.hr12.le⟩ hf.abs
  exact ⟨|f x|, abs_nonneg _, hmax⟩

/-- The chosen drift envelope depends only on the fixed annulus, diffusion, and drift. -/
def driftEnvelope (A : Annulus2D) (ν : ℝ) {ar : ℝ → ℝ}
    (har : ContinuousOn ar A.domR.closed) : ℝ :=
  Classical.choose (exists_annulus_abs_bound A
    (f := fun r => ar r - ν / r) (by
      have hn : ∀ r ∈ A.domR.closed, r ≠ 0 := fun r hr => (A.hr1.trans_le hr.1).ne'
      exact har.sub (continuousOn_const.div continuousOn_id hn)))

theorem driftEnvelope_nonneg (A : Annulus2D) (ν : ℝ) {ar : ℝ → ℝ}
    (har : ContinuousOn ar A.domR.closed) : 0 ≤ driftEnvelope A ν har :=
  (Classical.choose_spec (exists_annulus_abs_bound A
    (f := fun r => ar r - ν / r) (by
      have hn : ∀ r ∈ A.domR.closed, r ≠ 0 := fun r hr => (A.hr1.trans_le hr.1).ne'
      exact har.sub (continuousOn_const.div continuousOn_id hn)))).1

theorem driftEnvelope_bound (A : Annulus2D) (ν : ℝ) {ar : ℝ → ℝ}
    (har : ContinuousOn ar A.domR.closed) :
    ∀ x ∈ A.domR.closed, |ar x - ν / x| ≤ driftEnvelope A ν har :=
  (Classical.choose_spec (exists_annulus_abs_bound A
    (f := fun r => ar r - ν / r) (by
      have hn : ∀ r ∈ A.domR.closed, r ≠ 0 := fun r hr => (A.hr1.trans_le hr.1).ne'
      exact har.sub (continuousOn_const.div continuousOn_id hn)))).2

/-- Short length chosen so drift absorbs at most half the diffusion. -/
def modalEta (A : Annulus2D) (ν : ℝ) {ar : ℝ → ℝ}
    (har : ContinuousOn ar A.domR.closed) : ℝ :=
  min A.domR.length (ν / (2 * (driftEnvelope A ν har + 1)))

theorem modalEta_pos (A : Annulus2D) {ν : ℝ} (hν : 0 < ν) {ar : ℝ → ℝ}
    (har : ContinuousOn ar A.domR.closed) : 0 < modalEta A ν har := by
  unfold modalEta Domain1D.length
  have hQ := driftEnvelope_nonneg A ν har
  exact lt_min (sub_pos.mpr A.hr12) (div_pos hν (by positivity))

theorem modalEta_le_length (A : Annulus2D) (ν : ℝ) {ar : ℝ → ℝ}
    (har : ContinuousOn ar A.domR.closed) : modalEta A ν har ≤ A.domR.length := min_le_left _ _

theorem modalEta_drift (A : Annulus2D) {ν : ℝ} (hν : 0 < ν) {ar : ℝ → ℝ}
    (har : ContinuousOn ar A.domR.closed) : driftEnvelope A ν har * modalEta A ν har ≤ ν / 2 := by
  let Q := driftEnvelope A ν har
  have hQ : 0 ≤ Q := driftEnvelope_nonneg A ν har
  have hden : 0 < 2 * (Q + 1) := by positivity
  calc
    Q * modalEta A ν har ≤ Q * (ν / (2 * (Q + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hQ
    _ = (Q / (Q + 1)) * (ν / 2) := by field_simp
    _ ≤ 1 * (ν / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_one (by positivity)).mpr (by linarith)
    _ = ν / 2 := one_mul _

/-- The upper reaction envelope grows only quadratically in the angular mode. -/
def radialReactionEnvelope (A : Annulus2D) (ν c : ℝ) (k : ℕ) : ℝ :=
  c + ν * (k : ℝ) ^ 2 * A.r1⁻¹ ^ 2

theorem radialModalReaction_upper (A : Annulus2D) {ν : ℝ} (hν : 0 < ν)
    (c : ℝ) (k : ℕ) : ∀ x ∈ A.domR.closed,
      radialModalReaction ν c k x ≤ radialReactionEnvelope A ν c k := by
  intro x hx
  have hcurv := (annulus_curvature_term_bound A hx).2.2
  have hmul := mul_le_mul_of_nonneg_left hcurv
    (mul_nonneg hν.le (sq_nonneg (k : ℝ)))
  unfold radialModalReaction radialReactionEnvelope
  linarith

/-- The modal equation extends to both radial endpoints by continuity. -/
theorem modalAmp_equation_closed (A : Annulus2D) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ)
    {x : ℝ} (hx : x ∈ A.domR.closed) :
    -ν * (modalJet A hν hc har h l r hh k).fxx x +
      (ar x - ν / x) * (modalJet A hν hc har h l r hh k).fx x +
      radialModalReaction ν c k x * modalAmp A hν hc har h l r hh k x = h x := by
  let J := modalJet A hν hc har h l r hh k
  let w := modalAmp A hν hc har h l r hh k
  let R := fun z => -ν * J.fxx z + (ar z - ν / z) * J.fx z +
    radialModalReaction ν c k z * w z
  have hn : ∀ z ∈ A.domR.closed, z ≠ 0 := fun z hz => (A.hr1.trans_le hz.1).ne'
  have hR : ContinuousOn R A.domR.closed := by
    dsimp only [R]
    have h1 : ContinuousOn (fun z => -ν * J.fxx z) A.domR.closed :=
      continuousOn_const.mul J.continuous_fxx
    have h2 : ContinuousOn (fun z => (ar z - ν / z) * J.fx z) A.domR.closed :=
      ((har.continuousOn.sub (continuousOn_const.div continuousOn_id hn))).mul J.continuousOn_fx
    have h3 : ContinuousOn (fun z => radialModalReaction ν c k z * w z) A.domR.closed :=
      (radialModalReaction_continuousOn A ν c k).mul J.continuousOn
    exact (h1.add h2).add h3
  have heq (z : ℝ) (hz : z ∈ A.domR.interior) : R z = h z :=
    modalAmp_equation A hν hc har h l r hh k hz
  have hcl : closure A.domR.interior = A.domR.closed := closure_Ioo A.hr12.ne
  apply le_antisymm
  · exact le_on_closure (fun z hz => (heq z hz).le) (hcl ▸ hR) (hcl ▸ hh) (hcl ▸ hx)
  · exact le_on_closure (fun z hz => (heq z hz).ge) (hcl ▸ hh) (hcl ▸ hR) (hcl ▸ hx)

/-- Joint value, first-derivative, and second-derivative envelopes for a radial mode.
The second envelope is linear in `radialReactionEnvelope`, hence `O(k²)`. -/
theorem modalAmp_derivative_bounds (A : Annulus2D) {ν c T B : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ}
    (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (h : ℝ → ℝ) (l r : ℝ) (hh : ContinuousOn h A.domR.closed) (k : ℕ)
    (hT : ∀ x ∈ A.domR.closed, |h x| ≤ T) (hB : max |l| |r| ≤ B) :
    let J := modalJet A hν hc har h l r hh k
    let M₀ := B + T / c
    let η := modalEta A ν har.continuousOn
    let Q := driftEnvelope A ν har.continuousOn
    let Γ := radialReactionEnvelope A ν c k
    let K := 2 * Q / η
    let M₁ := 2 * M₀ / η + η * (2 / ν * ((Γ + K) * M₀ + T))
    let M₂ := 2 / ν * ((Γ + K) * M₀ + T)
    (∀ x ∈ A.domR.closed, |J.fx x| ≤ M₁) ∧
      (∀ x ∈ A.domR.closed, |J.fxx x| ≤ M₂) := by
  let w := modalAmp A hν hc har h l r hh k
  let J := modalJet A hν hc har h l r hh k
  let M₀ := B + T / c
  let η := modalEta A ν har.continuousOn
  let Q := driftEnvelope A ν har.continuousOn
  let Γ := radialReactionEnvelope A ν c k
  let K := 2 * Q / η
  let M₂ := 2 / ν * ((Γ + K) * M₀ + T)
  have hη : 0 < η := modalEta_pos A hν har.continuousOn
  have hη1 : η ≤ A.domR.length := modalEta_le_length A ν har.continuousOn
  have hQ0 : 0 ≤ Q := driftEnvelope_nonneg A ν har.continuousOn
  have h0 (x : ℝ) (hx : x ∈ A.domR.closed) : |w x| ≤ M₀ :=
    (modalAmp_abs_le A hν hc har h l r hh k hT hx).trans (add_le_add hB le_rfl)
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (f := fun x => |J.fxx x|) ⟨A.r1, le_rfl, A.hr12.le⟩ J.continuous_fxx.abs
  let Z := |J.fxx z|
  have hZ (x : ℝ) (hx : x ∈ A.domR.closed) : |J.fxx x| ≤ Z := hmax hx
  have hQ : |J.fx z| ≤ 2 * M₀ / η + η * Z :=
    strong_first_derivative_bound_short_annulus J hη hη1 h0 hZ hz
  have heq := modalAmp_equation_closed A hν hc har h l r hh k hz
  have hmain : ν * Z = |(ar z - ν / z) * J.fx z + radialModalReaction ν c k z * w z - h z| := by
    have heq' : ν * J.fxx z =
        (ar z - ν / z) * J.fx z + radialModalReaction ν c k z * w z - h z := by
      dsimp only [J, w]
      linarith [heq]
    calc
      ν * Z = |ν * J.fxx z| := by dsimp [Z]; rw [abs_mul, abs_of_pos hν]
      _ = _ := congrArg abs heq'
  have hraw : ν * Z ≤ Q * |J.fx z| + Γ * |w z| + T := by
    rw [hmain]
    calc
      |(ar z - ν / z) * J.fx z + radialModalReaction ν c k z * w z - h z| ≤
          |(ar z - ν / z) * J.fx z| + |radialModalReaction ν c k z * w z| + |h z| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |ar z - ν / z| * |J.fx z| + radialModalReaction ν c k z * |w z| + |h z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (radialModalReaction_nonneg A hν hc k z hz)]
      _ ≤ Q * |J.fx z| + Γ * |w z| + T := by
        apply add_le_add _ (hT z hz)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (driftEnvelope_bound A ν har.continuousOn z hz) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_right (radialModalReaction_upper A hν c k z hz) (abs_nonneg _)
  have hraw2 : ν * Z ≤ Γ * M₀ + Q * (2 * M₀ / η + η * Z) + T := by
    calc
      _ ≤ Q * |J.fx z| + Γ * |w z| + T := hraw
      _ ≤ Q * (2 * M₀ / η + η * Z) + Γ * M₀ + T := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQ hQ0)
          (mul_le_mul_of_nonneg_left (h0 z hz) (by
            have hcΓ : c ≤ Γ := by
              dsimp [Γ, radialReactionEnvelope]
              have : 0 ≤ ν * (k : ℝ) ^ 2 * A.r1⁻¹ ^ 2 := by positivity
              linarith
            exact hc.le.trans hcΓ))) le_rfl
      _ = _ := by ring
  have hηa := modalEta_drift A hν har.continuousOn
  have hid : Q * (2 * M₀ / η + η * Z) = K * M₀ + Q * η * Z := by
    dsimp [K]
    field_simp [hη.ne']
  rw [hid] at hraw2
  have hηZ := mul_le_mul_of_nonneg_right hηa (abs_nonneg (J.fxx z))
  have hZ2 : Z ≤ M₂ := by
    dsimp [M₂]
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    nlinarith [hraw2, hηZ]
  constructor
  · intro x hx
    exact strong_first_derivative_bound_short_annulus J hη hη1 h0
      (fun t ht => (hZ t ht).trans hZ2) hx
  · intro x hx
    exact (hZ x hx).trans hZ2

/-- Fourier channel data on a fixed annulus.  The `(1+k²)` envelopes are exactly
what the radial and angular second derivatives require. -/
structure Raw (A : Annulus2D) where
  src : ℕ → ℝ → ℝ
  l : ℕ → ℝ
  r : ℕ → ℝ
  T : ℕ → ℝ
  B : ℕ → ℝ
  cont : ∀ k, ContinuousOn (src k) A.domR.closed
  srcB : ∀ k x, x ∈ A.domR.closed → |src k x| ≤ T k
  leftB : ∀ k, |l k| ≤ B k
  rightB : ∀ k, |r k| ≤ B k
  srcSum : Summable fun k : ℕ => (1 + (k : ℝ) ^ 2) * T k
  traceSum : Summable fun k : ℕ => (1 + (k : ℝ) ^ 2) * B k

/-- Zero Fourier channel. -/
def silent (A : Annulus2D) : Raw A where
  src := fun _ _ => 0
  l := fun _ => 0
  r := fun _ => 0
  T := fun _ => 0
  B := fun _ => 0
  cont := fun _ => continuousOn_const
  srcB := fun _ _ _ => by simp
  leftB := fun _ => by simp
  rightB := fun _ => by simp
  srcSum := by simp
  traceSum := by simp

section Bounds

variable {A : Annulus2D} (D : Raw A)

def w {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) : ℝ → ℝ :=
  modalAmp A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k

def M₀ (c : ℝ) (k : ℕ) := D.B k + D.T k / c

def M₂ (A : Annulus2D) (ν c : ℝ) {ar : ℝ → ℝ}
    (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) :=
  2 / ν * ((radialReactionEnvelope A ν c k +
    2 * driftEnvelope A ν har.continuousOn / modalEta A ν har.continuousOn) * M₀ D c k + D.T k)

def M₁ (A : Annulus2D) (ν c : ℝ) {ar : ℝ → ℝ}
    (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) :=
  2 * M₀ D c k / modalEta A ν har.continuousOn + modalEta A ν har.continuousOn * M₂ D A ν c har k

theorem posT (k : ℕ) : 0 ≤ D.T k :=
  (abs_nonneg _).trans (D.srcB k A.r1 ⟨le_rfl, A.hr12.le⟩)
theorem posB (k : ℕ) : 0 ≤ D.B k := (abs_nonneg _).trans (D.leftB k)

variable {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
variable {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
include hν hc har

def wx {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) : ℝ → ℝ :=
  (modalJet A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k).fx

def wxx {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) : ℝ → ℝ :=
  (modalJet A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k).fxx

theorem b0 (k : ℕ) (x : ℝ) (hx : x ∈ A.domR.closed) : |w D hν hc har k x| ≤ M₀ D c k := by
  have H := modalAmp_abs_le A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k (D.srcB k) hx
  exact H.trans (add_le_add (max_le (D.leftB k) (D.rightB k)) le_rfl)

theorem b1 (k : ℕ) (x : ℝ) (hx : x ∈ A.domR.closed) : |wx D hν hc har k x| ≤ M₁ D A ν c har k := by
  have H := modalAmp_derivative_bounds A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k
    (D.srcB k) (max_le (D.leftB k) (D.rightB k))
  simpa only [wx, M₁, M₀, M₂] using H.1 x hx

theorem b2 (k : ℕ) (x : ℝ) (hx : x ∈ A.domR.closed) : |wxx D hν hc har k x| ≤ M₂ D A ν c har k := by
  have H := modalAmp_derivative_bounds A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k
    (D.srcB k) (max_le (D.leftB k) (D.rightB k))
  simpa only [wxx, M₂, M₀] using H.2 x hx

theorem M₂_expand (k : ℕ) :
    M₂ D A ν c har k = 2 / ν *
      (((radialReactionEnvelope A ν c k + 2 * driftEnvelope A ν har.continuousOn /
        modalEta A ν har.continuousOn) * D.B k) +
        (radialReactionEnvelope A ν c k * D.T k / c + D.T k +
          (2 * driftEnvelope A ν har.continuousOn / modalEta A ν har.continuousOn) * D.T k / c)) := by
  unfold M₂ M₀
  field_simp [hc.ne']
  ring

/-- Summability of all four radial envelopes. -/
theorem mass (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (ht : Summable fun k : ℕ => v k * ((1 + (k : ℝ) ^ 2) * D.T k))
    (hb : Summable fun k : ℕ => v k * ((1 + (k : ℝ) ^ 2) * D.B k)) :
    Summable (fun k => v k * M₀ D c k) ∧
      Summable (fun k : ℕ => v k * ((k : ℝ) ^ 2 * M₀ D c k)) ∧
      Summable (fun k => v k * M₁ D A ν c har k) ∧
      Summable (fun k => v k * M₂ D A ν c har k) := by
  let Q := driftEnvelope A ν har.continuousOn
  let η := modalEta A ν har.continuousOn
  let K := 2 * Q / η
  let κ := ν * A.r1⁻¹ ^ 2
  have hK : 0 ≤ K := by
    dsimp [K, Q, η]
    exact div_nonneg (mul_nonneg (by norm_num) (driftEnvelope_nonneg A ν har.continuousOn))
      (modalEta_pos A hν har.continuousOn).le
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hT0 : Summable fun k : ℕ => v k * D.T k := by
    refine Summable.of_norm_bounded ht fun k => ?_
    have hnonneg : 0 ≤ v k * D.T k := mul_nonneg (hv k) (posT D k)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (posT D k) (le_add_of_nonneg_right (sq_nonneg _))) (hv k)
  have hTk : Summable fun k : ℕ => v k * ((k : ℝ) ^ 2 * D.T k) := by
    exact (ht.sub hT0).congr fun k => by ring
  have hB0 : Summable fun k : ℕ => v k * D.B k := by
    refine Summable.of_norm_bounded hb fun k => ?_
    have hnonneg : 0 ≤ v k * D.B k := mul_nonneg (hv k) (posB D k)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (posB D k) (le_add_of_nonneg_right (sq_nonneg _))) (hv k)
  have hBk : Summable fun k : ℕ => v k * ((k : ℝ) ^ 2 * D.B k) := by
    exact (hb.sub hB0).congr fun k => by ring
  have h0 : Summable (fun k => v k * M₀ D c k) := by
    exact (hB0.add (hT0.mul_left (1 / c))).congr fun k => by unfold M₀; ring
  have hk0 : Summable (fun k : ℕ => v k * ((k : ℝ) ^ 2 * M₀ D c k)) := by
    exact (hBk.add (hTk.mul_left (1 / c))).congr fun k => by unfold M₀; ring
  have hΓB : Summable fun k : ℕ => v k * (radialReactionEnvelope A ν c k * D.B k) := by
    have H := (hB0.mul_left c).add (hBk.mul_left κ)
    refine H.congr fun k => ?_
    dsimp [κ, radialReactionEnvelope]
    ring
  have hΓT : Summable fun k : ℕ => v k * (radialReactionEnvelope A ν c k * D.T k) := by
    have H := (hT0.mul_left c).add (hTk.mul_left κ)
    refine H.congr fun k => ?_
    dsimp [κ, radialReactionEnvelope]
    ring
  have hB : Summable fun k : ℕ => v k * ((radialReactionEnvelope A ν c k + K) * D.B k) := by
    exact (hΓB.add (hB0.mul_left K)).congr fun k => by ring
  have hT : Summable fun k : ℕ => v k *
      (radialReactionEnvelope A ν c k * D.T k / c + D.T k + K * D.T k / c) := by
    have H := (hΓT.mul_left (1 / c)).add (hT0.add (hT0.mul_left (K / c)))
    refine H.congr fun k => ?_
    field_simp [hc.ne']
    ring
  have h2 : Summable (fun k => v k * M₂ D A ν c har k) := by
    have H := (hB.add hT).mul_left (2 / ν)
    refine H.congr fun k => ?_
    rw [M₂_expand D hν hc har]
    dsimp [K, Q, η]
    ring
  have h1 : Summable (fun k => v k * M₁ D A ν c har k) := by
    exact ((h0.mul_left (2 / η)).add (h2.mul_left η)).congr fun k => by
      unfold M₁
      dsimp [η]
      ring
  exact ⟨h0, hk0, h1, h2⟩

theorem pureMass : Summable (M₀ D c) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * M₀ D c k) ∧
    Summable (M₁ D A ν c har) ∧ Summable (M₂ D A ν c har) := by
  simpa only [one_mul] using mass D hν hc har (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [one_mul] using D.srcSum) (by simpa only [one_mul] using D.traceSum)

theorem firstMass : Summable (fun k : ℕ => (k : ℝ) * M₀ D c k) := by
  obtain ⟨h, t, _⟩ := pureMass D hν hc har
  refine Summable.of_norm_bounded (h.add t) fun k => ?_
  have p : 0 ≤ M₀ D c k := (abs_nonneg _).trans (b0 D hν hc har k A.r1 ⟨le_rfl, A.hr12.le⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) p), ← one_mul (M₀ D c k)]
  nlinarith [mul_le_mul_of_nonneg_right
    (show (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 by nlinarith [sq_nonneg ((k : ℝ) - 1)]) p]

end Bounds

section Jet

/-- Termwise radial differentiation on any annulus. -/
theorem csDxOn {A : Annulus2D} (δ : ℝ) {a b : ℕ → ℝ → ℝ} {N : ℕ → ℝ}
    (hN : Summable N) (hb : ∀ k x, x ∈ A.domR.closed → |b k x| ≤ N k)
    (hd : ∀ k x, x ∈ A.domR.interior → HasDerivAt (a k) (b k x) x)
    {M : ℕ → ℝ} (hM : Summable M) (ha : ∀ k x, x ∈ A.domR.closed → |a k x| ≤ M k)
    {x : ℝ} (hx : x ∈ A.domR.interior) (θ : ℝ) :
    HasDerivAt (fun z => StripSeries.cs δ a z θ) (StripSeries.cs δ b x θ) x :=
  hasDerivAt_tsum_of_isPreconnected hN isOpen_Ioo isPreconnected_Ioo
    (fun k z hz => (hd k z hz).mul_const _)
    (fun k z hz => (Real.norm_eq_abs _).trans_le
      ((StripSeries.cosBound _ _).trans (hb k z (Ioo_subset_Icc_self hz)))) hx
    (StripSeries.csSum δ (a := a) hM (fun k => ha k x (Ioo_subset_Icc_self hx)) θ) hx

theorem csCOn {A : Annulus2D} (δ : ℝ) {a : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hM : Summable M) (ha : ∀ k x, x ∈ A.domR.closed → |a k x| ≤ M k)
    (ht : ∀ k, ContinuousOn (a k) A.domR.closed) :
    ContinuousOn (fun p : ℝ × ℝ => StripSeries.cs δ a p.1 p.2) A.toStrip.closed := by
  refine continuousOn_tsum (f := fun k (p : ℝ × ℝ) => a k p.1 * cos (k * p.2 - δ))
    (fun k => (((ht k).comp continuousOn_fst (fun _ hp => hp.1)).mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).sub continuous_const)).continuousOn))
    hM (fun k p hp => ?_)
  exact (Real.norm_eq_abs _).trans_le ((StripSeries.cosBound _ _).trans (ha k _ hp.1))

/-- Closed-end derivative promotion on an arbitrary nondegenerate interval. -/
theorem annulus_ends {D : Domain1D} {a b : ℝ → ℝ}
    (ha : ContinuousOn a D.closed) (hb : ContinuousOn b D.closed)
    (hd : ∀ x ∈ D.interior, HasDerivAt a (b x) x) :
    HasDerivWithinAt a (b D.a) D.closed D.a ∧
      HasDerivWithinAt a (b D.b) D.closed D.b := by
  have h : DifferentiableOn ℝ a D.interior :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  constructor
  · refine (hasDerivWithinAt_Ici_of_tendsto_deriv h
      ((ha D.a ⟨le_rfl, D.hab.le⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT D.hab) ?_).mono Icc_subset_Ici_self
    apply ((hb D.a ⟨le_rfl, D.hab.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT D.hab)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsGT D.hab] with x hx using (hd x hx).deriv.symm
  · refine (hasDerivWithinAt_Iic_of_tendsto_deriv h
      ((ha D.b ⟨D.hab.le, le_rfl⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT D.hab) ?_).mono Icc_subset_Iic_self
    apply ((hb D.b ⟨D.hab.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT D.hab)).tendsto.congr'
    filter_upwards [Ioo_mem_nhdsLT D.hab] with x hx using (hd x hx).deriv.symm

variable {A : Annulus2D} (δ : ℝ) (D : Raw A)

def wyy {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ}
    (har : ContDiffOn ℝ 1 ar A.domR.closed) (k : ℕ) (x : ℝ) :=
  -(k : ℝ) ^ 2 * w D hν hc har k x

def u {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) {ar : ℝ → ℝ}
    (har : ContDiffOn ℝ 1 ar A.domR.closed) :=
  StripSeries.cs δ (w D hν hc har)

variable {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
variable {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
include hν hc har

theorem dx {x : ℝ} (hx : x ∈ A.domR.interior) (θ : ℝ) :
    HasDerivAt (fun z => u δ D hν hc har z θ) (StripSeries.cs δ (wx D hν hc har) x θ) x :=
  csDxOn δ (pureMass D hν hc har).2.2.1 (b1 D hν hc har)
    (fun k z hz => ((modalJet A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k).toSpaceJet2On.interior_deriv z hz).1)
    (pureMass D hν hc har).1 (b0 D hν hc har) hx θ

theorem dxx {x : ℝ} (hx : x ∈ A.domR.interior) (θ : ℝ) :
    HasDerivAt (fun z => StripSeries.cs δ (wx D hν hc har) z θ)
      (StripSeries.cs δ (wxx D hν hc har) x θ) x :=
  csDxOn δ (pureMass D hν hc har).2.2.2 (b2 D hν hc har)
    (fun k z hz => ((modalJet A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k).toSpaceJet2On.interior_deriv z hz).2)
    (pureMass D hν hc har).2.2.1 (b1 D hν hc har) hx θ

theorem dy {x : ℝ} (hx : x ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (u δ D hν hc har x) (StripSeries.sy δ (w D hν hc har) x θ) θ :=
  StripSeries.csDy δ (a := w D hν hc har) (pureMass D hν hc har).1
    (firstMass D hν hc har) (fun k => b0 D hν hc har k x hx) θ

theorem yyBound (k : ℕ) (x : ℝ) (hx : x ∈ A.domR.closed) :
    |wyy D hν hc har k x| ≤ (k : ℝ) ^ 2 * M₀ D c k := by
  rw [wyy, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b0 D hν hc har k x hx) (sq_nonneg _)

theorem dy2 {x : ℝ} (hx : x ∈ A.domR.closed) (θ : ℝ) :
    HasDerivAt (StripSeries.sy δ (w D hν hc har) x)
      (StripSeries.cs δ (wyy D hν hc har) x θ) θ := by
  refine hasDerivAt_tsum (g := fun k z => w D hν hc har k x * (-sin (k * z - δ) * k))
    (g' := fun k z => wyy D hν hc har k x * cos (k * z - δ)) (y₀ := 0)
    (pureMass D hν hc har).2.1 (fun k z => ?_)
    (fun k z => (Real.norm_eq_abs _).trans_le
      ((StripSeries.cosBound _ _).trans (yyBound D hν hc har k x hx)))
    (Summable.of_norm_bounded (firstMass D hν hc har) fun k => (Real.norm_eq_abs _).trans_le
      (StripSeries.sinBound δ k 0 (b0 D hν hc har k x hx))) θ
  exact (((((hasDerivAt_id' z).const_mul (k : ℝ)).sub_const δ).sin.neg.mul_const (k : ℝ)).const_mul
    (w D hν hc har k x)).congr_deriv (by unfold wyy; ring)

theorem uC : ContinuousOn (fun p : ℝ × ℝ => u δ D hν hc har p.1 p.2) A.toStrip.closed :=
  csCOn δ (pureMass D hν hc har).1 (b0 D hν hc har) (fun k =>
    (modalJet A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k).continuousOn)

theorem uxC : ContinuousOn (fun p : ℝ × ℝ =>
    StripSeries.cs δ (wx D hν hc har) p.1 p.2) A.toStrip.closed :=
  csCOn δ (pureMass D hν hc har).2.2.1 (b1 D hν hc har) (fun k =>
    (modalJet A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k).continuousOn_fx)

theorem tracesDx (θ : ℝ) :
    HasDerivWithinAt (fun z => u δ D hν hc har z θ)
      (StripSeries.cs δ (wx D hν hc har) A.r1 θ) A.domR.closed A.r1 ∧
    HasDerivWithinAt (fun z => u δ D hν hc har z θ)
      (StripSeries.cs δ (wx D hν hc har) A.r2 θ) A.domR.closed A.r2 :=
  annulus_ends (a := fun z => u δ D hν hc har z θ)
    (b := fun z => StripSeries.cs δ (wx D hν hc har) z θ)
    ((uC δ D hν hc har).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨hx, mem_univ _⟩))
    ((uxC δ D hν hc har).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨hx, mem_univ _⟩))
    (fun _ hx => dx δ D hν hc har hx θ)

def jet : StripEllipticJet2D A.toStrip (u δ D hν hc har) where
  ux := StripSeries.cs δ (wx D hν hc har)
  uxx := StripSeries.cs δ (wxx D hν hc har)
  uy := StripSeries.sy δ (w D hν hc har)
  uyy := StripSeries.cs δ (wyy D hν hc har)
  dx _ θ h := dx δ D hν hc har h.1 θ
  dxx _ θ h := dxx δ D hν hc har h.1 θ
  dy _ θ h := dy δ D hν hc har (Ioo_subset_Icc_self h.1) θ
  dyy _ θ h := dy2 δ D hν hc har (Ioo_subset_Icc_self h.1) θ
  left θ := (tracesDx δ D hν hc har θ).1
  right θ := (tracesDx δ D hν hc har θ).2
  continuousOn := uC δ D hν hc har
  periodicY x _ := StripSeries.csPeriodic δ _ x

end Jet

section Solution

/-- The radial-advection annulus problem in the public `+b1*u_r` sign convention. -/
def problem (A : Annulus2D) {ν : ℝ} (hν : 0 < ν) (ar : ℝ → ℝ) (c : ℝ)
    (F : ℝ → ℝ → ℝ) :=
  annulusProblem A hν (fun r _ => ar r) (fun _ _ => 0) (fun _ _ => c) F

/-- Superposition of cosine and sine channels. -/
def combine {A : Annulus2D} (C N : Raw A) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) (x θ : ℝ) : ℝ :=
  u 0 C hν hc har x θ + u (π / 2) N hν hc har x θ

def pairJet {A : Annulus2D} (C N : Raw A) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed) :
    StripEllipticJet2D A.toStrip (combine C N hν hc har) :=
  let U := jet 0 C hν hc har
  let V := jet (π / 2) N hν hc har
  { ux := fun x θ => U.ux x θ + V.ux x θ
    uxx := fun x θ => U.uxx x θ + V.uxx x θ
    uy := fun x θ => U.uy x θ + V.uy x θ
    uyy := fun x θ => U.uyy x θ + V.uyy x θ
    dx := fun x θ h => (U.dx x θ h).add (V.dx x θ h)
    dxx := fun x θ h => (U.dxx x θ h).add (V.dxx x θ h)
    dy := fun x θ h => (U.dy x θ h).add (V.dy x θ h)
    dyy := fun x θ h => (U.dyy x θ h).add (V.dyy x θ h)
    left := fun θ => (U.left θ).add (V.left θ)
    right := fun θ => (U.right θ).add (V.right θ)
    continuousOn := U.continuousOn.add V.continuousOn
    periodicY := fun x hx θ => congrArg₂ (· + ·) (U.periodicY x hx θ) (V.periodicY x hx θ) }

/-- Pointwise recovery of source and both circular traces by Fourier series. -/
def Recovers {A : Annulus2D} (C N : Raw A) (F : ℝ → ℝ → ℝ) (G H : ℝ → ℝ) : Prop :=
  (∀ x ∈ A.domR.closed, ∀ θ,
    HasSum (fun k : ℕ => C.src k x * cos (k * θ) + N.src k x * sin (k * θ)) (F x θ)) ∧
  (∀ θ, HasSum (fun k : ℕ => C.l k * cos (k * θ) + N.l k * sin (k * θ)) (G θ)) ∧
  (∀ θ, HasSum (fun k : ℕ => C.r k * cos (k * θ) + N.r k * sin (k * θ)) (H θ))

variable {A : Annulus2D} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
variable {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
include hν hc har

theorem modalEquation (δ : ℝ) (D : Raw A) {x : ℝ} (hx : x ∈ A.domR.interior) (θ : ℝ) :
    HasSum (fun k : ℕ => D.src k x * cos (k * θ - δ))
      (-ν * StripSeries.cs δ (wxx D hν hc har) x θ +
        (ar x - ν / x) * StripSeries.cs δ (wx D hν hc har) x θ -
        ν * x⁻¹ ^ 2 * StripSeries.cs δ (wyy D hν hc har) x θ +
        c * u δ D hν hc har x θ) := by
  obtain ⟨h, hy, h1, h2⟩ := pureMass D hν hc har
  have hxx := StripSeries.csSum δ (a := wxx D hν hc har) h2
    (fun k => b2 D hν hc har k x (Ioo_subset_Icc_self hx)) θ
  have hyy := StripSeries.csSum δ (a := wyy D hν hc har) hy
    (fun k => yyBound D hν hc har k x (Ioo_subset_Icc_self hx)) θ
  have h0 := StripSeries.csSum δ (a := w D hν hc har) h
    (fun k => b0 D hν hc har k x (Ioo_subset_Icc_self hx)) θ
  have hx1 := StripSeries.csSum δ (a := wx D hν hc har) h1
    (fun k => b1 D hν hc har k x (Ioo_subset_Icc_self hx)) θ
  have t := (((hxx.hasSum.mul_left (-ν)).add (hx1.hasSum.mul_left (ar x - ν / x))).sub
    (hyy.hasSum.mul_left (ν * x⁻¹ ^ 2))).add (h0.hasSum.mul_left c)
  refine t.congr_fun fun k => ?_
  have ode := modalAmp_equation A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k hx
  change -ν * wxx D hν hc har k x + (ar x - ν / x) * wx D hν hc har k x +
    radialModalReaction ν c k x * w D hν hc har k x = D.src k x at ode
  rw [← ode]
  unfold wyy radialModalReaction
  ring

theorem modalTraces (δ : ℝ) (D : Raw A) (θ : ℝ) :
    HasSum (fun k : ℕ => D.l k * cos (k * θ - δ)) (u δ D hν hc har A.r1 θ) ∧
    HasSum (fun k : ℕ => D.r k * cos (k * θ - δ)) (u δ D hν hc har A.r2 θ) := by
  have t (x : ℝ) (hx : x ∈ A.domR.closed) :=
    (StripSeries.csSum δ (a := w D hν hc har) (pureMass D hν hc har).1
      (fun k => b0 D hν hc har k x hx) θ).hasSum
  have l (k : ℕ) : w D hν hc har k A.r1 = D.l k := by
    exact modalAmp_left A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k
  have r (k : ℕ) : w D hν hc har k A.r2 = D.r k := by
    exact modalAmp_right A hν hc har (D.src k) (D.l k) (D.r k) (D.cont k) k
  constructor
  · convert t A.r1 ⟨le_rfl, A.hr12.le⟩ using 1
    funext k
    rw [l]
    rfl
  · convert t A.r2 ⟨A.hr12.le, le_rfl⟩ using 1
    funext k
    rw [r]
    rfl

variable {C N : Raw A} {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} (data : Recovers C N F G H)
include data

theorem equation {x : ℝ} (hx : x ∈ A.domR.interior) (θ : ℝ) :
    -ν * (pairJet C N hν hc har).uxx x θ - ν * x⁻¹ ^ 2 * (pairJet C N hν hc har).uyy x θ +
      (ar x - ν / x) * (pairJet C N hν hc har).ux x θ +
      c * combine C N hν hc har x θ = F x θ := by
  have t := (modalEquation hν hc har 0 C hx θ).add (modalEquation hν hc har (π / 2) N hx θ)
  simp only [sub_zero, Real.cos_sub_pi_div_two] at t
  rw [← t.unique (data.1 x (Ioo_subset_Icc_self hx) θ)]
  simp only [pairJet, jet, combine]
  ring

theorem traceValues (θ : ℝ) : combine C N hν hc har A.r1 θ = G θ ∧
    combine C N hν hc har A.r2 θ = H θ := by
  obtain ⟨l, r⟩ := modalTraces hν hc har 0 C θ
  obtain ⟨s, t⟩ := modalTraces hν hc har (π / 2) N θ
  simp only [sub_zero, Real.cos_sub_pi_div_two] at l r s t
  exact ⟨(l.add s).unique (data.2.1 θ), (r.add t).unique (data.2.2 θ)⟩

/-- Classical existence on the true annulus. -/
theorem annulus_advective_solve : StripEllipticSolution (problem A hν ar c F)
    (annulusEdge A G) (annulusEdge A H) (pairJet C N hν hc har) := by
  let J := pairJet C N hν hc har
  refine ⟨fun x hx θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · change -ν * J.uxx x θ - ν * x⁻¹ ^ 2 * J.uyy x θ +
      (ar x - ν / x) * J.ux x θ + 0 * J.uy x θ +
      c * combine C N hν hc har x θ - F x θ = 0
    rw [zero_mul, add_zero]
    exact sub_eq_zero.mpr (equation hν hc har data hx θ)
  · simpa [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalMinus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalLeft, Annulus2D.domR, Annulus2D.toStrip] using
      sub_eq_zero.mpr (traceValues hν hc har data θ).1
  · simpa [annulusEdge, BoundaryOp2D.dirichlet, BoundaryOp2D.evalPlus, BoundaryOp2D.slice,
      M7a1D.BoundaryOp1D.evalRight, Annulus2D.domR, Annulus2D.toStrip] using
      sub_eq_zero.mpr (traceValues hν hc har data θ).2

/-- Closed-annulus uniqueness among arbitrary classical competitors, with no Fourier
expansion imposed on the competitor. -/
theorem annulus_advective_unique {v : ℝ → ℝ → ℝ} {J : StripEllipticJet2D A.toStrip v}
    (hv : StripEllipticSolution (problem A hν ar c F) (annulusEdge A G) (annulusEdge A H) J) :
    ∀ x ∈ A.domR.closed, ∀ θ, combine C N hν hc har x θ = v x θ := by
  have hu := annulus_advective_solve hν hc har data
  refine strip_elliptic_uniqueness (problem A hν ar c F) (Bl := annulusEdge A G)
    (Br := annulusEdge A H) ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩
    (U := pairJet C N hν hc har) (V := J) ?_ ?_ (fun _ _ _ _ _ h => mul_lt_mul_of_pos_left h hc)
  · exact ⟨fun x hx θ => ((hu.residual x hx θ).trans (hv.residual x hx θ).symm).le,
      fun θ => ((hu.left θ).trans (hv.left θ).symm).le,
      fun θ => ((hu.right θ).trans (hv.right θ).symm).le⟩
  · exact ⟨fun x hx θ => ((hv.residual x hx θ).trans (hu.residual x hx θ).symm).le,
      fun θ => ((hv.left θ).trans (hu.left θ).symm).le,
      fun θ => ((hv.right θ).trans (hu.right θ).symm).le⟩

end Solution

/-- Polynomially decaying source and circular-trace channels. -/
structure PolyDecay (A : Annulus2D) where
  src : ℕ → ℝ → ℝ
  l : ℕ → ℝ
  r : ℕ → ℝ
  p : ℝ
  M : ℝ
  hp : 3 < p
  hM : 0 ≤ M
  cont : ∀ k, ContinuousOn (src k) A.domR.closed
  srcB : ∀ k x, x ∈ A.domR.closed → |src k x| ≤ M / ((k : ℝ) + 1) ^ p
  leftB : ∀ k, |l k| ≤ M / ((k : ℝ) + 1) ^ p
  rightB : ∀ k, |r k| ≤ M / ((k : ℝ) + 1) ^ p

theorem summable_shifted_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ p) := by
  convert (Real.summable_one_div_nat_add_rpow 1 p).2 hp using 1
  ext k
  rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]

theorem summable_quadratic_decay {M p : ℝ} (hM : 0 ≤ M) (hp : 3 < p) :
    Summable fun k : ℕ => (1 + (k : ℝ) ^ 2) * (M / ((k : ℝ) + 1) ^ p) := by
  have h0 := summable_shifted_rpow (p := p) (by linarith)
  have h2 := summable_shifted_rpow (p := p - 2) (by linarith)
  refine Summable.of_norm_bounded ((h0.mul_left M).add (h2.mul_left (2 * M))) fun k => ?_
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hsplit : ((k : ℝ) + 1) ^ p =
      ((k : ℝ) + 1) ^ (2 : ℕ) * ((k : ℝ) + 1) ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hk]
    congr 1
    ring
  have hnonneg : 0 ≤ M / ((k : ℝ) + 1) ^ p :=
    div_nonneg hM (Real.rpow_nonneg hk.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnonneg)]
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hk2 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ (2 : ℕ) := by nlinarith
  calc
    (1 + (k : ℝ) ^ 2) * (M / ((k : ℝ) + 1) ^ p) =
        M / ((k : ℝ) + 1) ^ p + M * ((k : ℝ) ^ 2 / ((k : ℝ) + 1) ^ p) := by ring
    _ ≤ M / ((k : ℝ) + 1) ^ p + M * (2 / ((k : ℝ) + 1) ^ (p - 2)) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hM
      rw [hsplit]
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hk _)]
      nlinarith [mul_le_mul_of_nonneg_right hk2 (Real.rpow_nonneg hk.le (p - 2)),
        Real.rpow_pos_of_pos hk (p - 2)]
    _ = M * (1 / ((k : ℝ) + 1) ^ p) + 2 * M * (1 / ((k : ℝ) + 1) ^ (p - 2)) := by ring

def PolyDecay.raw {A : Annulus2D} (D : PolyDecay A) : Raw A where
  src := D.src
  l := D.l
  r := D.r
  T := fun k => D.M / ((k : ℝ) + 1) ^ D.p
  B := fun k => D.M / ((k : ℝ) + 1) ^ D.p
  cont := D.cont
  srcB := D.srcB
  leftB := D.leftB
  rightB := D.rightB
  srcSum := summable_quadratic_decay D.hM D.hp
  traceSum := summable_quadratic_decay D.hM D.hp

theorem PolyDecay.annulus_solve {A : Annulus2D} (D N : PolyDecay A)
    {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (data : Recovers D.raw N.raw F G H) :
    StripEllipticSolution (problem A hν ar c F) (annulusEdge A G) (annulusEdge A H)
      (pairJet D.raw N.raw hν hc har) :=
  annulus_advective_solve hν hc har data

theorem PolyDecay.annulus_unique {A : Annulus2D} (D N : PolyDecay A)
    {F : ℝ → ℝ → ℝ} {G H : ℝ → ℝ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {ar : ℝ → ℝ} (har : ContDiffOn ℝ 1 ar A.domR.closed)
    (data : Recovers D.raw N.raw F G H)
    {v : ℝ → ℝ → ℝ} {J : StripEllipticJet2D A.toStrip v}
    (hv : StripEllipticSolution (problem A hν ar c F) (annulusEdge A G) (annulusEdge A H) J) :
    ∀ x ∈ A.domR.closed, ∀ θ, combine D.raw N.raw hν hc har x θ = v x θ :=
  annulus_advective_unique hν hc har data hv

end
end M6a2D.AdvectiveAnnulus
