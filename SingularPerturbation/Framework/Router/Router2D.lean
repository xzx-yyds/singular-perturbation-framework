/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.TwoDim.Core
import SingularPerturbation.Framework.TwoDim.Comparison
import SingularPerturbation.Framework.TwoDim.Coordinates
import SingularPerturbation.Framework.TwoDim.ExistenceContract
import SingularPerturbation.Framework.SpectralControl.Core
import SingularPerturbation.Framework.SpectralControl.SpectralStability
import SingularPerturbation.Framework.SpectralControl.GradientEnergyL1
import SingularPerturbation.Framework.Router.Catalog
import SingularPerturbation.Framework.Router.Router1D

/-! Goal-indexed routing for two-dimensional engines and the common entry point. -/
namespace M7Full

open M7a1D M6a2D M6bSpecCtrl Set
open scoped NNReal Interval Topology
noncomputable section

universe u v

/-- The window, norm, and common estimate are in physical strip coordinates. -/
def stripDecayFamily (S : Strip2D) (z : ℝ → ℝ → ℝ → ℝ → ℝ) (t₀ t₁ ε : ℝ) :
    ℝ → ℝ → Prop := WindowDecay t₀ t₁ (fun (p : S.domX.closed × ℝ) t => z ε p.1 p.2 t)

/-- A request supplies engine hypotheses; its result proposition is an index. -/
inductive Request2D : FrameworkGoal → Prop → Type
  | rectEllipticComparison {R : Rect2D} (P : Elliptic2DProblem R.interior)
      {Bl Br Bb Bt : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
      (hb : Bb.IsStrictRobinOrDirichlet) (ht : Bt.IsStrictRobinOrDirichlet)
      {u v : ℝ → ℝ → ℝ} {U : RectEllipticJet2D R u} {V : RectEllipticJet2D R v}
      (ho : RectEllipticOrder P Bl Br Bb Bt U V)
      (hm : ∀ x ∈ R.domX.interior, ∀ y ∈ R.domY.interior, v x y < u x y →
        P.reaction x y (v x y) < P.reaction x y (u x y)) :
      Request2D .comparison2D (∀ x ∈ R.domX.closed, ∀ y ∈ R.domY.closed, u x y ≤ v x y)
  | stripEllipticComparison {S : Strip2D} (P : Elliptic2DProblem S.interior)
      {Bl Br : BoundaryOp2D} (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
      {u v : ℝ → ℝ → ℝ} {U : StripEllipticJet2D S u} {V : StripEllipticJet2D S v}
      (ho : StripEllipticOrder P Bl Br U V)
      (hm : ∀ x ∈ S.domX.interior, ∀ y, v x y < u x y →
        P.reaction x y (v x y) < P.reaction x y (u x y)) :
      Request2D .comparison2D (∀ x ∈ S.domX.closed, ∀ y, u x y ≤ v x y)
  | stripParabolicPeriodicComparison {S : Strip2D} (P : Parabolic2DProblem S.interior)
      {T : ℝ} (hT : 0 < T) {Bl Br : BoundaryOp2D}
      (hl : Bl.IsStrictRobinOrDirichlet) (hr : Br.IsStrictRobinOrDirichlet)
      {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicPeriodicJet2D S T u} {V : StripParabolicPeriodicJet2D S T v}
      (ho : StripPeriodicOrder P Bl Br U V)
      (hm : ∀ x ∈ S.domX.interior, ∀ y t, v x y t < u x y t →
        P.reaction x y t (v x y t) < P.reaction x y t (u x y t)) :
      Request2D .comparison2D (∀ x ∈ S.domX.closed, ∀ y t, u x y t ≤ v x y t)
  | stripParabolicWindowComparison {S : Strip2D} (P : Parabolic2DProblem S.interior)
      {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
      {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicWindowJet2D S t0 t1 u}
      {V : StripParabolicWindowJet2D S t0 t1 v} (ho : StripWindowOrder P Bl Br U V)
      (hb : StripQuadraticDriftBound S P.b1)
      (hm : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t0 t1 → v x y t < u x y t →
        P.reaction x y t (v x y t) ≤ P.reaction x y t (u x y t))
      (hini : ∀ x ∈ S.domX.closed, ∀ y, u x y t0 ≤ v x y t0) :
      Request2D .comparison2D (∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t0 t1 → u x y t ≤ v x y t)
  | stripParabolicWindowExpContraction {S : Strip2D} (P : Parabolic2DProblem S.interior)
      {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
      {t0 t1 : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {U : StripParabolicWindowJet2D S t0 t1 u}
      {V : StripParabolicWindowJet2D S t0 t1 v} (ho : StripWindowOrder P Bl Br U V)
      (ho' : StripWindowOrder P Bl Br V U) (hb : StripQuadraticDriftBound S P.b1) {γ M₀ : ℝ}
      (hγ : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo t0 t1 → ∀ p q : ℝ, p < q →
        γ * (q - p) ≤ P.reaction x y t q - P.reaction x y t p)
      (hini : ∀ x ∈ S.domX.closed, ∀ y, |u x y t0 - v x y t0| ≤ M₀) :
      Request2D .comparison2D (∀ x ∈ S.domX.closed, ∀ y t, t ∈ Icc t0 t1 → |u x y t - v x y t| ≤ M₀ * Real.exp (-γ * (t - t0)))
  | twoRegionTubularEllipticStrictJump {Γ : ClosedCurve2D}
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
      Request2D .comparison2D (∀ s r, r ∈ Γ.domR.closed → u s r ≤ v s r)
  | twoRegionTubularEllipticNonstrictJump {Γ : ClosedCurve2D}
      (Pm : Elliptic2DProblem Γ.minusInterior) (Pp : Elliptic2DProblem Γ.plusInterior)
      {Bl Br : BoundaryOp2D} (hl : Bl.IsOutwardNonneg) (hr : Br.IsOutwardNonneg)
      {u v : ℝ → ℝ → ℝ} {U : TwoRegionTubularEllipticJet2D Γ u} {V : TwoRegionTubularEllipticJet2D Γ v}
      (ho : TubularEllipticOrder Pm Pp Bl Br U V) {Dmax B γ : ℝ} (hγ : 0 < γ)
      (hm : TubularEllipticCoerciveSide Pm Dmax B γ) (hp : TubularEllipticCoerciveSide Pp Dmax B γ)
      (hDm : ∀ s, 0 < Pm.a22 s 0) (hDp : ∀ s, 0 < Pp.a22 s 0)
      (hj : ∀ s, fluxJump (fun z => Pm.a22 z 0) (fun z => Pp.a22 z 0)
        (fun z => V.urMinus z - U.urMinus z) (fun z => V.urPlus z - U.urPlus z) s ≤ 0) :
      Request2D .comparison2D (∀ s r, r ∈ Γ.domR.closed → u s r ≤ v s r)
  | twoRegionTubularParabolicPeriodic {Γ : ClosedCurve2D}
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
      Request2D .comparison2D (∀ s r, r ∈ Γ.domR.closed → ∀ t, u s r t ≤ v s r t)
  | polarGradSqPullback {u : Plane → ℝ} {r θ : ℝ} (hr : r ≠ 0)
      (hu : DifferentiableAt ℝ u (polarMap r θ)) :
      Request2D .coordinatePullback2D (planeDot (planeGrad u (polarMap r θ)) (planeGrad u (polarMap r θ)) =
          deriv (fun z => polarPullback u z θ) r ^ 2 + r⁻¹ ^ 2 * deriv (polarPullback u r) θ ^ 2)
  | polarLaplacianPullback {u : Plane → ℝ} {r θ : ℝ} (hr : r ≠ 0)
      (hu : ContDiffAt ℝ 2 u (polarMap r θ)) :
      Request2D .coordinatePullback2D (planeLaplacian u (polarMap r θ) = deriv (deriv (fun z => polarPullback u z θ)) r +
          r⁻¹ * deriv (fun z => polarPullback u z θ) r + r⁻¹ ^ 2 * deriv (deriv (polarPullback u r)) θ)
  | tubularLaplacianPullback {Γ : ClosedCurve2D} {u : Plane → ℝ} {s r k' : ℝ}
      (hJ : tubularJacobian Γ s r ≠ 0) (hk : HasDerivAt Γ.κ k' s)
      (hu : ContDiffAt ℝ 2 u (tubularMap Γ s r)) :
      Request2D .coordinatePullback2D (planeLaplacian u (tubularMap Γ s r) =
          deriv (deriv (tubularPullback Γ u s)) r - (Γ.κ s / tubularJacobian Γ s r) *
            deriv (tubularPullback Γ u s) r +
          (tubularJacobian Γ s r)⁻¹ ^ 2 * deriv (deriv (fun z => tubularPullback Γ u z r)) s +
          (r * k' / tubularJacobian Γ s r ^ 3) * deriv (fun z => tubularPullback Γ u z r) s)
  | circleClockwiseTubularPolarBridge (R : ℝ) (hR : 0 < R) {s r : ℝ} {u : Plane → ℝ}
      (hr : R + r ≠ 0) (hu : ContDiffAt ℝ 2 u (tubularMap (circleCurve R hR) s r)) :
      Request2D .coordinatePullback2D (deriv (deriv (tubularPullback (circleCurve R hR) u s)) r +
          (R + r)⁻¹ * deriv (tubularPullback (circleCurve R hR) u s) r +
          (R / (R + r)) ^ 2 * deriv (deriv (fun z => tubularPullback (circleCurve R hR) u z r)) s =
        deriv (deriv (fun z => polarPullback u z (-(s / R)))) (R + r) +
          (R + r)⁻¹ * deriv (fun z => polarPullback u z (-(s / R))) (R + r) +
          (R + r)⁻¹ ^ 2 * deriv (deriv (polarPullback u (R + r))) (-(s / R)))
  | circleCounterclockwiseTubularPolarBridge (R : ℝ) (hR : 0 < R) {s r : ℝ}
      {u : Plane → ℝ} (hr : R - r ≠ 0)
      (hu : ContDiffAt ℝ 2 u (tubularMap (circleCurve R hR).reverse s r)) :
      Request2D .coordinatePullback2D (deriv (deriv (tubularPullback (circleCurve R hR).reverse u s)) r -
          (R - r)⁻¹ * deriv (tubularPullback (circleCurve R hR).reverse u s) r +
          (R / (R - r)) ^ 2 * deriv (deriv (fun z => tubularPullback (circleCurve R hR).reverse u z r)) s =
        deriv (deriv (fun z => polarPullback u z (s / R))) (R - r) +
          (R - r)⁻¹ * deriv (fun z => polarPullback u z (s / R)) (R - r) +
          (R - r)⁻¹ ^ 2 * deriv (deriv (polarPullback u (R - r))) (s / R))
  | annulusPolarResidualBridge (A : Annulus2D) (C : CartesianEllipticData2D) {u : Plane → ℝ}
      (U : StripEllipticJet2D A.toStrip (polarPullback u)) {r θ : ℝ} (hp : (r,θ) ∈ A.toStrip.interior)
      (hu : ContDiffAt ℝ 2 u (polarMap r θ)) :
      Request2D .coordinatePullback2D ((annulusPolarEllipticProblem A C).residualOn U.toInteriorJet2D r θ = C.residual u (polarMap r θ))
  | twoRegionTubularResidualBridge {Γ : ClosedCurve2D} (Cm Cp : CartesianEllipticData2D)
      {u : ℝ → ℝ → ℝ} (U : TwoRegionTubularSpaceJet2D Γ u) {um up : Plane → ℝ}
      (em : EqOn (fun p : Plane => u p.1 p.2) (fun p => tubularPullback Γ um p.1 p.2) Γ.minusInterior)
      (ep : EqOn (fun p : Plane => u p.1 p.2) (fun p => tubularPullback Γ up p.1 p.2) Γ.plusInterior)
      {s k' : ℝ} (hk : HasDerivAt Γ.κ k' s) :
      Request2D .coordinatePullback2D ((∀ r, (s,r) ∈ Γ.minusInterior → ContDiffAt ℝ 2 um (tubularMap Γ s r) →
          (tubularEllipticProblem Γ Cm subset_union_left).residualOn U.minus s r = Cm.residual um (tubularMap Γ s r)) ∧
        (∀ r, (s,r) ∈ Γ.plusInterior → ContDiffAt ℝ 2 up (tubularMap Γ s r) →
          (tubularEllipticProblem Γ Cp subset_union_right).residualOn U.plus s r = Cp.residual up (tubularMap Γ s r)))
  | twoRegionTubularFluxJumpBridge {Γ : ClosedCurve2D} {u : ℝ → ℝ → ℝ}
      (U : TwoRegionTubularSpaceJet2D Γ u) {um up : Plane → ℝ} {s : ℝ}
      (hm : DifferentiableAt ℝ um (tubularMap Γ s 0))
      (hp : DifferentiableAt ℝ up (tubularMap Γ s 0))
      (em : u s =ᶠ[𝓝[Iic 0] 0] tubularPullback Γ um s)
      (ep : u s =ᶠ[𝓝[Ici 0] 0] tubularPullback Γ up s) (Dm Dp : ℝ → ℝ) :
      Request2D .coordinatePullback2D (fluxJump Dm Dp U.urMinus U.urPlus s =
          fluxJump Dm Dp (fun z => planeDot (planeGrad um (tubularMap Γ z 0)) (Γ.N₁ z, Γ.N₂ z))
            (fun z => planeDot (planeGrad up (tubularMap Γ z 0)) (Γ.N₁ z, Γ.N₂ z)) s)
  | a5Spec2DStripEscape {S : Strip2D} {P : Parabolic2DProblem S.interior}
      {us ψ : ℝ → ℝ → ℝ} {μ σ η d γ : ℝ} {ω : ℝ → ℝ} (E : NegativeEigenmodeStrip P us ψ μ)
      (hσ : 0 < σ) (hd : 0 < d) (hdη : d < η) (hgap : ω η < -μ - σ)
      (hω : ∀ a ∈ Icc 0 η, ω a ≤ ω η)
      (hN : ∀ x ∈ S.domX.interior, ∀ y t, ∀ a ∈ Icc d η,
        |P.reaction x y t (us x y) - P.reaction x y t (us x y + a * ψ x y) + E.q x y * (a * ψ x y)| ≤
          ω a * a * ψ x y)
      (hD : StripQuadraticDriftBound S P.b1) {u : ℝ → ℝ → ℝ → ℝ}
      (U : StripParabolicWindowJet2D S 0 (escapeTime σ η d) u)
      (hu : ∀ x ∈ S.domX.interior, ∀ y t, ∀ ht : t ∈ Ioo 0 (escapeTime σ η d),
        P.residualOn (U.space t (Ioo_subset_Icc_self ht)).toInteriorJet2D x y t (U.ut x y t) = 0)
      (hb : ∀ y t, t ∈ Ioc 0 (escapeTime σ η d) → us S.domX.a y ≤ u S.domX.a y t ∧ us S.domX.b y ≤ u S.domX.b y t)
      (hi : ∀ x ∈ S.domX.closed, ∀ y, us x y + d * ψ x y ≤ u x y 0)
      (hsec : ∀ x ∈ S.domX.interior, ∀ y t, t ∈ Ioo 0 (escapeTime σ η d) →
        let l := us x y + growingAmplitude σ d t * ψ x y
        u x y t < l → γ * (l - u x y t) ≤ P.reaction x y t l - P.reaction x y t (u x y t)) :
      Request2D .spectralEscape (StripEscapeEstimate E σ η d u)
  | annulusRadialLayerGradientEnergy (A : Annulus2D) {h : ℝ} (hh : 0 < h) (J : ℝ) :
      Request2D .layerEnergyL1 (let E := (2 * Real.pi * J ^ 2 / h) * (A.r1 / 2 + h / 4 -
          (A.r2 / 2 + h / 4) * Real.exp (-2 * (A.r2 - A.r1) / h))
        (∫ r in A.r1..A.r2, (deriv (fun y => J * Real.exp (-(y - A.r1) / h)) r) ^ 2 * (2 * Real.pi * r)) = E ∧
        ∀ θ, (∫ r in A.r1..A.r2,
          planeDot (planeGrad (planeExpLayer J A.r1 h) (polarMap r θ))
            (planeGrad (planeExpLayer J A.r1 h) (polarMap r θ)) * (2 * Real.pi * r)) = E)
  | annulusRadialNonlinearFluxL1Contraction {A : Annulus2D} {t₀ t₁ ε lam : ℝ} {L : ℝ≥0}
      {u v wt wx : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ}
      (hε : 0 < ε) (hF : LipschitzWith L F)
      (U : ClassicalDifferenceJet A.domR t₀ t₁ (fun r t => u r t - v r t) wt wx)
      (hconv : ContinuousOn (fun z : ℝ × ℝ => F (u z.1 z.2) - F (v z.1 z.2)) (A.domR.closed ×ˢ Icc t₀ t₁))
      (hr : ContinuousOn (fun z : ℝ × ℝ => c z.1 z.2 (u z.1 z.2) - c z.1 z.2 (v z.1 z.2)) (A.domR.closed ×ˢ Icc t₀ t₁))
      (hsec : ∀ x ∈ A.domR.closed, ∀ t ∈ Icc t₀ t₁, ∀ y z : ℝ, z ≤ y → lam * (y - z) ≤ c x t y - c x t z)
      (hP : ∀ t ∈ Ioo t₀ t₁, ∀ r ∈ A.domR.interior,
        HasDerivAt (fun y => y * (ε * wx y t - (F (u y t) - F (v y t))))
          (r * (wt r t + (c r t (u r t) - c r t (v r t)))) r)
      (hb : ∀ t ∈ Ioo t₀ t₁, ∀ r ∈ ({A.r1, A.r2} : Set ℝ),
        u r t = v r t ∨ r * (ε * wx r t - (F (u r t) - F (v r t))) = 0) :
      Request2D .layerEnergyL1 (∀ t ∈ Icc t₀ t₁, (∫ r in A.r1..A.r2, |u r t - v r t| * r) ≤
          Real.exp (-lam * (t - t₀)) * ∫ r in A.r1..A.r2, |u r t₀ - v r t₀| * r)
  | existence2DDispatch {Target} (req : ExistenceRequest2D Target) : Request2D .existence2D Target
  -- A fixed parameter labels one strip problem. No scaling law on its coefficients is assumed.
  | nrs2DStripFixedEpsDecay {S : Strip2D} {P : Parabolic2DProblem S.interior} {Bl Br : BoundaryOp2D}
      {ε t₀ t₁ c₁ c₂ γ : ℝ} {z w : ℝ → ℝ → ℝ → ℝ}
      (hε : 0 < ε) (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ)
      (H : StrictBarrierStripWindow P Bl Br t₀ t₁ z w c₁ c₂ γ) :
      Request2D .stabilityDecay
        (WindowDecay t₀ t₁ (fun (p : S.domX.closed × ℝ) t => z p.1 p.2 t) (c₂ / c₁) γ ∧
          Nonempty (FixedEpsExpStable .continuous ε (WindowDecay t₀ t₁ (fun (p : S.domX.closed × ℝ) t => z p.1 p.2 t))))
  -- Uniformity comes from verifying the whole problem family with the same c₁, c₂ and γ.
  | nrs2DStripUniformEpsDecay {S : Strip2D} {P : ℝ → Parabolic2DProblem S.interior}
      {Bl Br : ℝ → BoundaryOp2D} {ε₀ t₀ t₁ c₁ c₂ γ : ℝ} {z w : ℝ → ℝ → ℝ → ℝ → ℝ}
      (hε₀ : 0 < ε₀) (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ)
      (H : ∀ ε ∈ Ioc 0 ε₀, StrictBarrierStripWindow (P ε) (Bl ε) (Br ε) t₀ t₁ (z ε) (w ε) c₁ c₂ γ) :
      Request2D .stabilityDecay
        ((∀ ε ∈ Ioc 0 ε₀, stripDecayFamily S z t₀ t₁ ε (c₂ / c₁) γ) ∧
          Nonempty (UniformEpsExpStable .continuous ε₀ (stripDecayFamily S z t₀ t₁)))

private def unconditional {g Target} (h : Target) : UnifiedCertificate g Target :=
  unifiedCertified h .unconditional (by intro h; cases h)

private def conditional {g Target} (h : Target) : UnifiedCertificate g Target :=
  unifiedCertified h .conditionalContract (by intro h; cases h)

/-- Existence preserves the original dispatch, including missing reasons and source. -/
def route2D {g : FrameworkGoal} {Target : Prop} (req : Request2D g Target) : UnifiedCertificate g Target :=
  match req with
  | .rectEllipticComparison P hl hr hb ht ho hm =>
      unconditional (rect_elliptic_comparison P hl hr hb ht ho hm)
  | .stripEllipticComparison P hl hr ho hm =>
      unconditional (strip_elliptic_comparison P hl hr ho hm)
  | .stripParabolicPeriodicComparison P hT hl hr ho hm =>
      unconditional (strip_parabolic_periodic_comparison P hT hl hr ho hm)
  | .stripParabolicWindowComparison P hl hr ho hb hm hini =>
      unconditional (strip_parabolic_window_comparison P hl hr ho hb hm hini)
  | .stripParabolicWindowExpContraction P hl hr ho ho' hb hγ hini =>
      unconditional (strip_parabolic_window_exp_contraction P hl hr ho ho' hb hγ hini)
  | .twoRegionTubularEllipticStrictJump Pm Pp hl hr ho hm hp hDm hDp hj =>
      unconditional (two_region_tubular_elliptic_comparison_strict_jump Pm Pp hl hr ho hm hp hDm hDp hj)
  | .twoRegionTubularEllipticNonstrictJump Pm Pp hl hr ho hγ hm hp hDm hDp hj =>
      unconditional (two_region_tubular_elliptic_comparison_nonstrict_jump Pm Pp hl hr ho hγ hm hp hDm hDp hj)
  | .twoRegionTubularParabolicPeriodic Pm Pp hT hl hr ho hγ hm hp hDm hDp hj =>
      unconditional (two_region_tubular_parabolic_periodic_comparison Pm Pp hT hl hr ho hγ hm hp hDm hDp hj)
  | .polarGradSqPullback hr hu =>
      unconditional (polarPullback_grad_sq_eq hr hu)
  | .polarLaplacianPullback hr hu =>
      unconditional (polarPullback_laplacian_eq hr hu)
  | .tubularLaplacianPullback hJ hk hu =>
      unconditional (tubularPullback_laplacian_eq hJ hk hu)
  | .circleClockwiseTubularPolarBridge R hR hr hu =>
      unconditional (circleCurve_tubular_laplacian_eq_polar R hR hr hu)
  | .circleCounterclockwiseTubularPolarBridge R hR hr hu =>
      unconditional (circleCurve_reverse_tubular_laplacian_eq_polar R hR hr hu)
  | .annulusPolarResidualBridge A C U hp hu =>
      unconditional (annulusPolar_residual_eq A C U hp hu)
  | .twoRegionTubularResidualBridge Cm Cp U em ep hk =>
      unconditional (two_region_tubular_residual_eq Cm Cp U em ep hk)
  | .twoRegionTubularFluxJumpBridge U hm hp em ep Dm Dp =>
      unconditional (two_region_tubular_fluxJump_eq U hm hp em ep Dm Dp)
  | .a5Spec2DStripEscape E hσ hd hdη hgap hω hN hD U hu hb hi hsec =>
      conditional (a5_spec_2d_strip_negative_eigenvalue_escape E hσ hd hdη hgap hω hN hD U hu hb hi hsec)
  | .annulusRadialLayerGradientEnergy A hh J =>
      unconditional (annulus_radial_layer_gradient_energy_exact A hh J)
  | .annulusRadialNonlinearFluxL1Contraction hε hF U hconv hr hsec hP hb =>
      unconditional (annulus_radial_flux_l1_contraction hε hF U hconv hr hsec hP hb)
  | .existence2DDispatch req => UnifiedCertificate.ofHonest2D (dispatch_2d_existence req)
  | .nrs2DStripFixedEpsDecay hε ht hc hγ H =>
      conditional ⟨nrs2010_2d_strip_strict_barrier_decay hc H,
        ⟨nrs2010_2d_strip_strict_barrier_fixed_eps_stability hε ht hc hγ H⟩⟩
  | .nrs2DStripUniformEpsDecay hε₀ ht hc hγ H =>
      conditional ⟨fun ε hε => nrs2010_2d_strip_strict_barrier_decay hc (H ε hε),
        ⟨nrs2010_2d_strip_strict_barrier_uniform_eps_stability hε₀ ht hc hγ H⟩⟩

theorem route2D_separableElliptic_spec (S : Strip2D) {ν₁ ν₂ lam : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
    (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) :
    let c := route2D (.existence2DDispatch (.separableElliptic S hν₁ hν₂ hlam d hc))
    c.outcome.isCertified ∧ c.honesty = .separableExplicit := ⟨rfl, rfl⟩

theorem route2D_separableEllipticNonzero_spec (S : Strip2D) {ν₁ ν₂ lam : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (d : SeparableEllipticData2D)
    (hc : ∀ k ∈ d.modes, ∀ e, ContinuousOn (d.forcing k e) S.domX.closed) (hn : d.Nonzero S) :
    let c := route2D (.existence2DDispatch (.separableEllipticNonzero S hν₁ hν₂ hlam d hc hn))
    c.outcome.isCertified ∧ c.honesty = .nonzeroInhomogeneousDrained := ⟨rfl, rfl⟩

theorem route2D_separableParabolic_spec (S : Strip2D) {ν₁ ν₂ lam T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hlam : 0 < lam) (hT : 0 < T) (d : SeparableParabolicData2D)
    (hc : ∀ i ∈ d.modes, Continuous (d.forcing i)) (hp : ∀ i ∈ d.modes, Function.Periodic (d.forcing i) T) :
    let c := route2D (.existence2DDispatch (.separableParabolic S hν₁ hν₂ hlam hT d hc hp))
    c.outcome.isCertified ∧ c.honesty = .separableExplicit := ⟨rfl, rfl⟩

theorem route2D_contractElliptic_spec {S : Strip2D} {P : Elliptic2DProblem S.interior} {Bl Br : BoundaryOp2D}
    (I : StripEllipticIterationInput P Bl Br) :
    let c := route2D (.existence2DDispatch (.contractElliptic I))
    c.outcome.isCertified ∧ c.honesty = .conditionalContract := ⟨rfl, rfl⟩

theorem route2D_contractParabolic_spec {S : Strip2D} {P : Parabolic2DProblem S.interior} {Bl Br : BoundaryOp2D}
    {T : ℝ} (I : StripParabolicIterationInput P Bl Br T) :
    let c := route2D (.existence2DDispatch (.contractParabolic I))
    c.outcome.isCertified ∧ c.honesty = .conditionalContract := ⟨rfl, rfl⟩

theorem route2D_generalCurve_spec (Target : Prop) :
    let c := route2D (.existence2DDispatch (.generalCurve Target))
    c.outcome.isMissing ∧ ¬ c.outcome.isCertified ∧ ¬ c.outcome.isNoSolution ∧
      c.honesty = .engineNotConstructed ∧ c.source = some (.upstream2D .generalCurveNotConstructed) :=
  ⟨rfl, Bool.noConfusion, Bool.noConfusion, rfl, rfl⟩

inductive FrameworkRequest : FrameworkGoal → Prop → Type (max (u + 1) (v + 1))
  | of1D {g : FrameworkGoal} {Target : Prop} (req : Request1D.{u,v} g Target) : FrameworkRequest g Target
  | of2D {g : FrameworkGoal} {Target : Prop} (req : Request2D g Target) : FrameworkRequest g Target

def routeFramework {g : FrameworkGoal} {Target : Prop} : FrameworkRequest.{u,v} g Target → UnifiedCertificate g Target
  | .of1D req => route1D req
  | .of2D req => route2D req

theorem routeFramework_certified_sound {g Target} (req : FrameworkRequest.{u,v} g Target)
    (h : (routeFramework req).outcome.isCertified) : Target := (routeFramework req).certified_proof h

theorem routeFramework_noSolution_sound {g Target} (req : FrameworkRequest.{u,v} g Target)
    (h : (routeFramework req).outcome.isNoSolution) : ¬ Target := (routeFramework req).noSolution_disproof h

theorem routeFramework_notConstructed_isMissing {g Target} (req : FrameworkRequest.{u,v} g Target)
    (h : (routeFramework req).honesty = .engineNotConstructed) : (routeFramework req).outcome.isMissing = true :=
  (routeFramework req).notConstructed_isMissing h

theorem routeFramework_pairwise_exclusive {g Target} (req : FrameworkRequest.{u,v} g Target) :
    let o := (routeFramework req).outcome
    (o.isCertified → ¬ o.isMissing) ∧ (o.isCertified → ¬ o.isInapplicable) ∧
    (o.isCertified → ¬ o.isNoSolution) ∧ (o.isMissing → ¬ o.isInapplicable) ∧
    (o.isMissing → ¬ o.isNoSolution) ∧ (o.isInapplicable → ¬ o.isNoSolution) :=
  (routeFramework req).pairwise_exclusive

theorem routeFramework_generalCurve2D_missing_spec (Target : Prop) :
    let req : FrameworkRequest.{u,v} .existence2D Target := .of2D (.existence2DDispatch (.generalCurve Target))
    let c := routeFramework req
    c.outcome.isMissing ∧ ¬ c.outcome.isCertified ∧ ¬ c.outcome.isNoSolution ∧
      c.honesty = .engineNotConstructed ∧ c.source = some (.upstream2D .generalCurveNotConstructed) :=
  route2D_generalCurve_spec Target

theorem routeFramework_robin1D_missing_spec {P T α β} (hm : TimeModeMatchesPeriodic P T)
    (hb : P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) :
    let req : FrameworkRequest.{u,v} .existence1D (PeriodicDirichletExistence P T α β) :=
      .of1D (.periodicExistenceRobinMissing hm hb)
    let c := routeFramework req
    c.outcome = .missing .robinPeriodicExistenceEngine ∧ c.honesty = .engineNotConstructed := ⟨rfl, rfl⟩

private def stabilityKind1D {g Target} : Request1D.{u,v} g Target → Option StabilityKind
  | .nrs1DStrictBarrierDecay .. | .zeroEquilibriumDichotomy1D .. => some .fixedEps
  | .nrs1DUniformEpsBarrierDecay .. => some .uniformEps
  | _ => none

private def stabilityKind2D {g Target} : Request2D g Target → Option StabilityKind
  | .nrs2DStripFixedEpsDecay .. => some .fixedEps
  | .nrs2DStripUniformEpsDecay .. => some .uniformEps
  | _ => none

/-- Labels parameter quantification for the requests that expose exponential stability. -/
def FrameworkRequest.stabilityKind? {g Target} : FrameworkRequest.{u,v} g Target → Option StabilityKind
  | .of1D req => stabilityKind1D req
  | .of2D req => stabilityKind2D req

/-- Boundary control roles are not inferred from equations or conflated across branches. -/
def FrameworkRequest.controlRole? {g Target} : FrameworkRequest.{u,v} g Target → Option ControlRoleTag
  | .of1D req => req.controlRole?
  | .of2D _ => none

end
end M7Full

-- Public axiom inventory
