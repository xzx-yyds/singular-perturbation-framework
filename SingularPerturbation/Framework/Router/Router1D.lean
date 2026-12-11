/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import Mathlib
import SingularPerturbation.Framework.OneDim.Core
import SingularPerturbation.Framework.OneDim.ParabolicEngine
import SingularPerturbation.Framework.OneDim.ParabolicExistence
import SingularPerturbation.Framework.OneDim.CriticalNeumannEngine
import SingularPerturbation.Framework.SpectralControl.Core
import SingularPerturbation.Framework.SpectralControl.SpectralStability
import SingularPerturbation.Framework.SpectralControl.BoundaryControl
import SingularPerturbation.Framework.SpectralControl.GradientEnergyL1
import SingularPerturbation.Framework.Router.Catalog

/-! Requests carry problem data and the hypotheses of the selected engine, not its conclusion. -/
namespace M7Full

open M7a1D M6bSpecCtrl Set Function MeasureTheory
open scoped NNReal Interval
noncomputable section

universe u v

/-- Uniqueness means equality on the physical domain, not of arbitrary extensions. -/
def CriticalNeumannFreeMeanUnique (D : Domain1D) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v, IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u →
    IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T v →
    ∀ x ∈ D.closed, ∀ t, u x t = v x t

private theorem freeMean_not_unique {D T ε hT hε g u}
    (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u)
    {c : ℝ} (hc : c ≠ 0) : ¬ CriticalNeumannFreeMeanUnique D T ε hT hε g := by
  intro h
  have hShift := criticalNeumann_const_shift_solution hu c
  have eq := h _ _ hShift.1 hu D.a ⟨le_rfl, D.hab.le⟩ 0
  exact hc ((hShift.2 D.a 0).symm.trans (sub_eq_zero.mpr eq))

/-- Evaluate the control relation at the prescribed interface and its target value. -/
def interfaceControlMap (R : GivenInterfaceValueControlRole) (H : ℝ → ℝ → ℝ → ℝ)
    (t g : ℝ) : ℝ := H (R.prescribedInterface t) g (R.targetInterfaceValue (R.prescribedInterface t) t)

/-- Both inversions use the same nominal map at each time. -/
structure GivenInterfacePerturbation (R : GivenInterfaceValueControlRole) (H : ℝ → ℝ → ℝ → ℝ)
    (a b m mε ε M : ℝ) (I : Set ℝ) (rem : ℝ → ℝ → ℝ) : Prop where
  interval : a ≤ b
  epsilon_pos : 0 < ε
  slope_pos : 0 < m
  perturbed_slope_pos : 0 < mε
  continuous : ∀ t ∈ I, ContinuousOn (interfaceControlMap R H t) (Icc a b)
  slope : ∀ t ∈ I, StrongControlSlope a b m (interfaceControlMap R H t)
  bracket : ∀ t ∈ I, interfaceControlMap R H t a ≤ 0 ∧ 0 ≤ interfaceControlMap R H t b
  perturbed_continuous : ∀ t ∈ I, ContinuousOn (fun g => interfaceControlMap R H t g + ε * rem t g) (Icc a b)
  perturbed_slope : ∀ t ∈ I, StrongControlSlope a b mε (fun g => interfaceControlMap R H t g + ε * rem t g)
  perturbed_bracket : ∀ t ∈ I, interfaceControlMap R H t a + ε * rem t a ≤ 0 ∧
    0 ≤ interfaceControlMap R H t b + ε * rem t b
  remainder_bound : ∀ t ∈ I, ∀ g ∈ Icc a b, |rem t g| ≤ M

/-- Nominal and perturbed unique roots, and their quantitative displacement. -/
def GivenInterfaceInversion (R : GivenInterfaceValueControlRole) (H : ℝ → ℝ → ℝ → ℝ)
    (a b m ε M : ℝ) (I : Set ℝ) (rem : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    (∃! g, g ∈ Icc a b ∧ interfaceControlMap R H t g = 0) ∧
    (∃! g, g ∈ Icc a b ∧ interfaceControlMap R H t g + ε * rem t g = 0) ∧
    ∀ g₀ ∈ Icc a b, ∀ gε ∈ Icc a b, interfaceControlMap R H t g₀ = 0 →
      interfaceControlMap R H t gε + ε * rem t gε = 0 → |gε - g₀| ≤ (M / m) * ε

private theorem interfaceInversion {R H a b m mε ε M I rem}
    (h : GivenInterfacePerturbation R H a b m mε ε M I rem) :
    GivenInterfaceInversion R H a b m ε M I rem := by
  intro t ht
  refine ⟨given_interface_value_control_inversion R h.interval h.slope_pos h.continuous h.slope h.bracket t ht, ?_⟩
  exact (perturbed_implicit_control_exists_unique_error h.interval h.epsilon_pos h.slope_pos h.perturbed_slope_pos
    (h.continuous t ht) (h.slope t ht) (h.bracket t ht) (h.perturbed_continuous t ht)
    (h.perturbed_slope t ht) (h.perturbed_bracket t ht) (h.remainder_bound t ht)).2

/-- The window estimate in original coordinates, at a parameter selected from the family. -/
def barrierDecayFamily (P : ℝ → Parabolic1DProblem) (z : ℝ → ℝ → ℝ → ℝ) (t₀ t₁ : ℝ)
    (ε C γ : ℝ) : Prop := (P ε).eps = ε ∧ WindowDecay t₀ t₁ (fun (x : (P ε).dom.closed) t => z ε x t) C γ

private theorem positiveBarrierRatio {P t₀ t₁ z w c₁ c₂ γ} (ht : t₀ ≤ t₁) (hc : 0 < c₁)
    (h : StrictBarrier1DWindow P t₀ t₁ z w c₁ c₂ γ) : 0 < c₂ / c₁ := by
  have hh := h.bounds P.dom.a ⟨le_rfl, P.dom.hab.le⟩ t₀ ⟨le_rfl, ht⟩
  exact div_pos (hc.trans_le (hh.1.trans hh.2)) hc

private theorem fixedBarrierDecay {P t₀ t₁ z w c₁ c₂ γ} (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ)
    (h : StrictBarrier1DWindow P t₀ t₁ z w c₁ c₂ γ) :
    WindowDecay t₀ t₁ (fun (x : P.dom.closed) t => z x t) (c₂ / c₁) γ ∧
      Nonempty (FixedEpsExpStable .continuous P.eps (WindowDecay t₀ t₁ (fun (x : P.dom.closed) t => z x t))) :=
  ⟨nrs2010_1d_strict_barrier_decay hc h,
    ⟨⟨P.heps, c₂ / c₁, γ, positiveBarrierRatio ht hc h, hγ, nrs2010_1d_strict_barrier_decay hc h⟩⟩⟩

private theorem uniformBarrierDecay {P : ℝ → Parabolic1DProblem} {z w : ℝ → ℝ → ℝ → ℝ}
    {t₀ t₁ ε₀ c₁ c₂ γ : ℝ} (ht : t₀ ≤ t₁) (hε₀ : 0 < ε₀) (hc : 0 < c₁) (hγ : 0 < γ)
    (hparam : ∀ ε ∈ Ioc 0 ε₀, (P ε).eps = ε)
    (h : ∀ ε ∈ Ioc 0 ε₀, StrictBarrier1DWindow (P ε) t₀ t₁ (z ε) (w ε) c₁ c₂ γ) :
    (∀ ε ∈ Ioc 0 ε₀, barrierDecayFamily P z t₀ t₁ ε (c₂ / c₁) γ) ∧
      Nonempty (UniformEpsExpStable .continuous ε₀ (barrierDecayFamily P z t₀ t₁)) := by
  have hd : ∀ ε ∈ Ioc 0 ε₀, barrierDecayFamily P z t₀ t₁ ε (c₂ / c₁) γ :=
    fun ε hε => ⟨hparam ε hε, nrs2010_1d_strict_barrier_decay hc (h ε hε)⟩
  exact ⟨hd, ⟨⟨hε₀, c₂ / c₁, γ, positiveBarrierRatio ht hc (h ε₀ ⟨hε₀, le_rfl⟩), hγ, hd⟩⟩⟩

/-- The goal and target indices fix what certification can conclude. -/
inductive Request1D : FrameworkGoal → Prop → Type (max (u + 1) (v + 1))
  | periodicDirichletOnDomain {P T α β} (hm : TimeModeMatchesPeriodic P T)
      (H : PeriodicDirichletExistenceHyp P T α β) : Request1D .existence1D (PeriodicDirichletExistence P T α β)
  | periodicDirichletViaUnit {P T α β} (hm : TimeModeMatchesPeriodic P T)
      (H : PeriodicDirichletExistenceHyp P.toUnitDomain T (pullbackFn P.dom α) (pullbackFn P.dom β)) :
      Request1D .existence1D (PeriodicDirichletExistence P T α β)
  | periodicExistenceRobinMissing {P T α β} (hm : TimeModeMatchesPeriodic P T)
      (hb : P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) : Request1D .existence1D (PeriodicDirichletExistence P T α β)
  | periodicExistenceWitnessMissing {P T α β} (hm : TimeModeMatchesPeriodic P T)
      (hb : P.bcLeft.beta = 0 ∧ P.bcRight.beta = 0) : Request1D .existence1D (PeriodicDirichletExistence P T α β)
  | periodicExistenceTimeModeMismatch {P T α β} (hn : ¬ TimeModeMatchesPeriodic P T) :
      Request1D .existence1D (PeriodicDirichletExistence P T α β)
  | generalNonlinear1DNotConstructed (P : Parabolic1DProblem) (T : ℝ) :
      Request1D .existence1D (∃ u, IsClassicalPeriodicSolution P T u)
  | comparisonPeriodicTimeModeMismatch {P T} (u v : ℝ → ℝ → ℝ) (hn : ¬ TimeModeMatchesPeriodic P T) :
      Request1D .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t, u x t ≤ v x t)
  | comparisonWindowTimeModeMismatch {P t0 t1} (u v : ℝ → ℝ → ℝ) (hn : ¬ TimeModeMatchesWindow P t0 t1) :
      Request1D .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1, u x t ≤ v x t)
  | criticalNeumannNonzeroIntegralNoSolution {D : Domain1D} {T ε : ℝ} {hT : 0 < T} {hε : 0 < ε}
      {g : ℝ → ℝ → ℝ} (hn : (∫ t in 0..T, spatialMean D (fun x => g x t)) ≠ 0) :
      Request1D .criticalNeumann1D (∃ u, IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u)
  | criticalNeumannFreeMeanInapplicable {D : Domain1D} {T ε : ℝ} {hT : 0 < T} {hε : 0 < ε}
      {g u : ℝ → ℝ → ℝ} (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u)
      (c : ℝ) (hc : c ≠ 0) : Request1D .criticalNeumann1D (CriticalNeumannFreeMeanUnique D T ε hT hε g)
  | nrs1DStrictBarrierDecay {P : Parabolic1DProblem} {t₀ t₁ c₁ c₂ γ : ℝ} {z w : ℝ → ℝ → ℝ}
      (ht : t₀ ≤ t₁) (hc : 0 < c₁) (hγ : 0 < γ) (h : StrictBarrier1DWindow P t₀ t₁ z w c₁ c₂ γ) :
      Request1D .stabilityDecay (WindowDecay t₀ t₁ (fun (x : P.dom.closed) t => z x t) (c₂ / c₁) γ ∧
        Nonempty (FixedEpsExpStable .continuous P.eps (WindowDecay t₀ t₁ (fun (x : P.dom.closed) t => z x t))))
  | nrs1DUniformEpsBarrierDecay {P : ℝ → Parabolic1DProblem} {z w : ℝ → ℝ → ℝ → ℝ}
      {t₀ t₁ ε₀ c₁ c₂ γ : ℝ} (ht : t₀ ≤ t₁) (hε₀ : 0 < ε₀) (hc : 0 < c₁) (hγ : 0 < γ)
      (hparam : ∀ ε ∈ Ioc 0 ε₀, (P ε).eps = ε)
      (h : ∀ ε ∈ Ioc 0 ε₀, StrictBarrier1DWindow (P ε) t₀ t₁ (z ε) (w ε) c₁ c₂ γ) :
      Request1D .stabilityDecay ((∀ ε ∈ Ioc 0 ε₀, barrierDecayFamily P z t₀ t₁ ε (c₂ / c₁) γ) ∧
        Nonempty (UniformEpsExpStable .continuous ε₀ (barrierDecayFamily P z t₀ t₁)))
  | givenInterfaceValueControl {R H a b m mε ε M I rem}
      (h : GivenInterfacePerturbation R H a b m mε ε M I rem) :
      Request1D .boundaryControl (GivenInterfaceInversion R H a b m ε M I rem)
  | periodicComparison1D
      {P : Parabolic1DProblem} {T : ℝ} {u v : ℝ → ℝ → ℝ}
      (hm : TimeModeMatchesPeriodic P T) (U : WeakParabolicPeriodicOn P.dom T u) (V : WeakParabolicPeriodicOn P.dom T v)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
      (horder : PeriodicResidualLE (P := P) U V)
      (hreact : ∀ x ∈ P.dom.interior, ∀ t, v x t < u x t →
      P.reaction x t (v x t) < P.reaction x t (u x t)) :
      Request1D .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t, u x t ≤ v x t)
  | windowComparison1D
      {P : Parabolic1DProblem} {t0 t1 γ : ℝ} {u v : ℝ → ℝ → ℝ}
      (hm : TimeModeMatchesWindow P t0 t1) (U : WeakParabolicWindowOn P.dom t0 t1 u) (V : WeakParabolicWindowOn P.dom t0 t1 v)
      (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg)
      (hD : QuadraticBarrierDriftBound P) (ho : WindowResidualLE (P := P) U V)
      (h0 : ∀ x ∈ P.dom.closed, u x t0 ≤ v x t0)
      (hγ : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc t0 t1, v x t < u x t →
      γ * (u x t - v x t) ≤ P.reaction x t (u x t) - P.reaction x t (v x t)) :
      Request1D .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1, u x t ≤ v x t)
  | windowExpContraction1D
      {P : Parabolic1DProblem} {t0 t1 γ M : ℝ}
      {u v : ℝ → ℝ → ℝ} {u0 v0 : ℝ → ℝ}
      (hm : TimeModeMatchesWindow P t0 t1) (U : IsWeakWindowSolution P t0 t1 u u0) (V : IsWeakWindowSolution P t0 t1 v v0)
      (hl : P.bcLeft.IsOutwardNonneg) (hr : P.bcRight.IsOutwardNonneg) (hD : QuadraticBarrierDriftBound P)
      (h0 : ∀ x ∈ P.dom.closed, |u0 x - v0 x| ≤ M)
      (hγ : ReactionSecantOn P (Ioc t0 t1) γ u v) :
      Request1D .comparisonClamping1D (∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1,
          |u x t - v x t| ≤ M * Real.exp (-γ * (t - t0)))
  | periodicContractionUniqueness1D
      {P : Parabolic1DProblem} {T γ : ℝ}
      {u v : ℝ → ℝ → ℝ} (hm : TimeModeMatchesPeriodic P T) (hγ : 0 < γ)
      (hl : P.bcLeft.IsStrictRobinOrDirichlet) (hr : P.bcRight.IsStrictRobinOrDirichlet)
      (hu : IsWeakPeriodicSolution P T u) (hv : IsWeakPeriodicSolution P T v)
      (hsec : ReactionSecantOn P univ γ u v) :
      Request1D .comparisonClamping1D ((∀ {t0 t1 M : ℝ} {w z : ℝ → ℝ → ℝ} {w0 z0 : ℝ → ℝ},
          QuadraticBarrierDriftBound P → IsWeakWindowSolution P t0 t1 w w0 →
          IsWeakWindowSolution P t0 t1 z z0 → (∀ x ∈ P.dom.closed, |w0 x - z0 x| ≤ M) →
          ReactionSecantOn P (Ioc t0 t1) γ w z →
          ∀ x ∈ P.dom.closed, ∀ t ∈ Icc t0 t1, |w x t - z x t| ≤ M * Real.exp (-γ * (t - t0))) ∧
        (∀ x ∈ P.dom.closed, ∀ t, u x t = v x t))
  | criticalNeumannFiniteMode
      {D : Domain1D} {T ε : ℝ} {hT : 0 < T} {hε : 0 < ε} {s : Finset ℕ} {gBar : ℝ → ℝ}
      {coeff : ℕ → ℝ → ℝ} {bound : ℕ → ℝ} {m₀ : ℝ}
      (hk : ∀ k ∈ s, 0 < k) (cg : Continuous gBar) (pg : Periodic gBar T)
      (hg : (∫ τ in 0..T, gBar τ) = 0) (cc : ∀ k ∈ s, Continuous (coeff k))
      (pc : ∀ k ∈ s, Periodic (coeff k) T) (hb : ∀ k ∈ s, ∀ t, |coeff k t| ≤ bound k) :
      Request1D .criticalNeumann1D (CriticalNeumannFiniteCertificate D T ε hT hε s gBar coeff bound m₀)
  | criticalNeumannSameMeanDecay
      {D : Domain1D} {T ε : ℝ} {hT : 0 < T} {hε : 0 < ε} {g : ℝ → ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {t₀ : ℝ}
      (hu : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u)
      (hv : IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T v)
      (h₀ : spatialMean D (fun x => u x t₀) = spatialMean D (fun x => v x t₀)) :
      Request1D .criticalNeumann1D ((∀ t, spatialMean D (fun x => u x t) = spatialMean D (fun x => v x t)) ∧
        ∀ t ≥ t₀, (∫ x in D.a..D.b, (u x t - v x t) ^ 2) ≤
          Real.exp (-(4 * (t - t₀) / (ε * D.length ^ 2))) *
            ∫ x in D.a..D.b, (u x t₀ - v x t₀) ^ 2)
  | a5Spec1DEscape
      {P : Parabolic1DProblem} {us ψ : ℝ → ℝ}
      {μ σ η d γ : ℝ} {ω : ℝ → ℝ} (E : NegativeEigenmode1D P us ψ μ)
      (hσ : 0 < σ) (hd : 0 < d) (hdη : d < η) (hgap : ω η < -μ - σ)
      (hω : ∀ a ∈ Icc 0 η, ω a ≤ ω η)
      (hN : ∀ x ∈ P.dom.interior, ∀ t, ∀ a ∈ Icc d η,
      |P.reaction x t (us x) - P.reaction x t (us x + a * ψ x) + E.q x * (a * ψ x)| ≤
        ω a * a * ψ x)
      (hD : QuadraticBarrierDriftBound P) {u : ℝ → ℝ → ℝ}
      (U : WeakParabolicWindowOn P.dom 0 (escapeTime σ η d) u)
      (hu : ∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
      P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0)
      (hb : ∀ t ∈ Ioc 0 (escapeTime σ η d), us P.dom.a ≤ u P.dom.a t ∧ us P.dom.b ≤ u P.dom.b t)
      (hi : ∀ x ∈ P.dom.closed, us x + d * ψ x ≤ u x 0)
      (hsec : ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc 0 (escapeTime σ η d),
      let l := us x + growingAmplitude σ d t * ψ x
      u x t < l → γ * (l - u x t) ≤ P.reaction x t l - P.reaction x t (u x t)) :
      Request1D .spectralEscape ((∀ t ∈ Icc 0 (escapeTime σ η d), ∀ x ∈ P.dom.closed, us x + growingAmplitude σ d t * ψ x ≤ u x t) ∧
          η ≤ u E.peak (escapeTime σ η d) - us E.peak ∧ σ < -μ)
  | a5Spec1DLyapunovInstability
      {P : Parabolic1DProblem} {us ψ : ℝ → ℝ}
      {μ σ η : ℝ} {ω : ℝ → ℝ} (E : NegativeEigenmode1D P us ψ μ)
      (hσ : 0 < σ) (hgap : ω η < -μ - σ) (hη : 0 < η) (hD : QuadraticBarrierDriftBound P)
      (hω : ∀ a ∈ Icc 0 η, ω a ≤ ω η)
      (hN : ∀ x ∈ P.dom.interior, ∀ t, ∀ a ∈ Icc 0 η,
      |P.reaction x t (us x) - P.reaction x t (us x + a * ψ x) + E.q x * (a * ψ x)| ≤ ω a * a * ψ x)
      (hSol : ∀ d ∈ Ioo 0 η, ∃ (u : ℝ → ℝ → ℝ) (U : WeakParabolicWindowOn P.dom 0 (escapeTime σ η d) u),
      (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
        P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) ∧
      (∀ t ∈ Ioc 0 (escapeTime σ η d), us P.dom.a ≤ u P.dom.a t ∧ us P.dom.b ≤ u P.dom.b t) ∧
      (∀ x ∈ P.dom.closed, u x 0 = us x + d * ψ x) ∧
      ∃ γ : ℝ, ∀ x ∈ P.dom.interior, ∀ t ∈ Ioc 0 (escapeTime σ η d),
        let l := us x + growingAmplitude σ d t * ψ x
        u x t < l → γ * (l - u x t) ≤ P.reaction x t l - P.reaction x t (u x t)) :
      Request1D .spectralEscape (∀ δ > 0, let d := min (δ / 2) (η / 2)
          ∃ (u : ℝ → ℝ → ℝ) (U : WeakParabolicWindowOn P.dom 0 (escapeTime σ η d) u),
            0 < escapeTime σ η d ∧ d < δ ∧
            (∀ x ∈ P.dom.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
              P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) ∧
            (∀ t ∈ Ioc 0 (escapeTime σ η d), us P.dom.a ≤ u P.dom.a t ∧ us P.dom.b ≤ u P.dom.b t) ∧
            (∀ x ∈ P.dom.closed, u x 0 = us x + d * ψ x ∧ |u x 0 - us x| ≤ d) ∧
            η ≤ |u E.peak (escapeTime σ η d) - us E.peak|)
  | a5Spec1DSinUnconditionalEscape
      {b d η : ℝ} (hb : 1 < b) (hd : 0 < d) (hdη : d < η) :
      Request1D .spectralEscape (let t_d := escapeTime (b - 1) η d
        let u : ℝ → ℝ → ℝ := fun x t => growingAmplitude (b - 1) d t * Real.sin x
        1 - b < 0 ∧ 0 < t_d ∧
        IsWeakWindowSolution (sineEscapeProblem b) 0 t_d u (fun x => d * Real.sin x) ∧
        η ≤ u (Real.pi / 2) t_d - (0 : ℝ))
  | orderUnitOperatorNorm
      {X : Type u} {E : Type v} {K : OrderUnitPositiveOperator X}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (A : OrderUnitNormModel K E) {v : E}
      {c₁ ρ : ℝ} (hc : 0 < c₁) (hρ : 0 ≤ ρ) (hw : c₁ • K.e ≤ A.eval v)
      (hsuper : ρ • A.eval v ≤ K.K (A.eval v)) (n : ℕ) :
      Request1D .stabilityDecay (ρ ^ n ≤ ‖A.op ^ n‖)
  | orderUnitSpectralRadius
      {X : Type u} {E : Type v} {K : OrderUnitPositiveOperator X}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : OrderUnitNormModel K E)
      {w : X → ℝ} {c₁ c₂ ρ : ℝ} (hc : 0 < c₁) (hw : c₁ • K.e ≤ w)
      (hw' : w ≤ c₂ • K.e) (hsub : K.K w ≤ ρ • w) :
      Request1D .stabilityDecay (spectralRadius ℝ A.op ≤ ↑(Real.toNNReal ρ))
  | zeroEquilibriumDichotomy1D
      (D : Domain1D) {ε : ℝ} (hε : 0 < ε)
      (q : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (μ : ℝ) (hf0 : ∀ x ∈ D.interior, f x 0 = 0) :
      Request1D .stabilityDecay (let P := zeroDirichletSpectralProblem D ε hε q f
        (∀ x ∈ D.interior, ∀ t : ℝ, P.stdResidual x t 0 0 0 0 = 0) ∧
        (∀ {ψ : ℝ → ℝ} (M : NegativeEigenmode1D P 0 ψ μ), M.q = q →
          ∀ {σ d η Ω γ : ℝ}, 0 < σ → 0 < d → d < η → Ω < -μ - σ →
          (∀ x ∈ D.interior, ∀ a ∈ Icc d η, |f x (a * ψ x)| ≤ Ω * a * ψ x) →
          ∀ {u : ℝ → ℝ → ℝ} (U : WeakParabolicWindowOn D 0 (escapeTime σ η d) u),
          (∀ x ∈ D.interior, ∀ t (ht : t ∈ Ioc 0 (escapeTime σ η d)),
            P.stdResidual x t (u x t) (U.ut x t) ((U.space t ht).fx x) ((U.space t ht).fxx x) = 0) →
          (∀ t ∈ Ioc 0 (escapeTime σ η d), 0 ≤ u D.a t ∧ 0 ≤ u D.b t) →
          (∀ x ∈ D.closed, d * ψ x ≤ u x 0) →
          (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 (escapeTime σ η d),
            let l := growingAmplitude σ d t * ψ x
            u x t < l → γ * (l - u x t) ≤ P.reaction x t l - P.reaction x t (u x t)) →
          (∀ t ∈ Icc 0 (escapeTime σ η d), ∀ x ∈ D.closed, growingAmplitude σ d t * ψ x ≤ u x t) ∧
          η ≤ u M.peak (escapeTime σ η d) ∧ μ < 0) ∧
        (DirichletRayleighLowerBound D ε q μ → ContinuousOn q D.closed →
          ∀ {γ : ℝ}, 0 < γ → (∀ x ∈ D.closed, ∀ z, z * f x z ≤ (μ - γ) * z ^ 2) →
          ∀ {t₀ t₁ : ℝ} {u wt wx : ℝ → ℝ → ℝ}, ClassicalDifferenceJet D t₀ t₁ u wt wx →
          ContinuousOn (fun p : ℝ × ℝ => q p.1 * u p.1 p.2 - f p.1 (u p.1 p.2)) (D.closed ×ˢ Icc t₀ t₁) →
          (∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior, HasDerivAt (fun y => ε * wx y t)
            (wt x t + (q x * u x t - f x (u x t))) x) →
          (∀ t ∈ Ioo t₀ t₁, u D.a t = 0 ∧ u D.b t = 0) →
          ZeroL2WindowDecay D t₀ t₁ u 1 (2 * γ) ∧
          Nonempty (FixedEpsExpStable .continuous ε (ZeroL2WindowDecay D t₀ t₁ u))))
  | freeFrontVelocityControl
      (R : FreeFrontPositionControlRole)
      {a b m L t₀ t₁ : ℝ} {G : ℝ → ℝ → ℝ → ℝ} {V : ℝ → ℝ}
      (hab : a ≤ b) (hm : 0 < m)
      (hc : ∀ t ∈ Icc t₀ t₁, ContinuousOn (G t (R.targetFrontPosition t)) (Icc a b))
      (hs : ∀ t ∈ Icc t₀ t₁, StrongControlSlope a b m (G t (R.targetFrontPosition t)))
      (hb : ∀ t ∈ Icc t₀ t₁, G t (R.targetFrontPosition t) a ≤ V t ∧ V t ≤ G t (R.targetFrontPosition t) b)
      (hL : ∀ t ∈ Icc t₀ t₁, ∀ x, ∀ g ∈ Icc a b,
      |G t x g - G t (R.targetFrontPosition t) g| ≤ L * |x - R.targetFrontPosition t|) :
      Request1D .boundaryControl (∃ k : ℝ → ℝ, ∀ t ∈ Icc t₀ t₁,
          (k t ∈ Icc a b ∧ G t (R.targetFrontPosition t) (k t) = V t) ∧
          (∀ g ∈ Icc a b, G t (R.targetFrontPosition t) g = V t → g = k t) ∧
          ∀ x v g, g ∈ Icc a b → G t x g = v →
            |g - k t| ≤ (|v - V t| + L * |x - R.targetFrontPosition t|) / m)
  | freeFrontODETracking
      (D : Domain1D) (R : FreeFrontPositionControlRole)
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
      Request1D .boundaryControl (let C := Cr + (Lg : ℝ) * Cg
        let εstar := δ / (1 + max 0 (C₀ + C * (t₁ - t₀)) * Real.exp ((LX : ℝ) * (t₁ - t₀)))
        0 < εstar ∧ ∀ t ∈ Icc t₀ t₁,
          |X t - R.targetFrontPosition t| ≤ (C₀ + C * (t - t₀)) * Real.exp ((LX : ℝ) * (t - t₀)) * ε ∧
          (ε ≤ εstar → R.targetFrontPosition t ∈ Icc (D.a + 2 * δ) (D.b - 2 * δ) →
            X t ∈ Icc (D.a + δ) (D.b - δ)))
  | freeFrontPDELevelSet
      (R : FreeFrontPositionControlRole)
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
      Request1D .boundaryControl (∀ t ∈ Icc t₀ t₁,
          (∀ x ∈ P.dom.closed, a x t ≤ u x t ∧ u x t ≤ b x t) ∧
          (∀ x ∈ P.dom.closed, u x t = m → |x - R.targetFrontPosition t| ≤ r) ∧
          (m ∈ Icc (min (u P.dom.a t) (u P.dom.b t)) (max (u P.dom.a t) (u P.dom.b t)) →
            ∃ x ∈ P.dom.closed, u x t = m ∧ |x - R.targetFrontPosition t| ≤ r))
  | scaledLayerGradientEnergy
      {h : ℝ} (hh : 0 < h) (J x₀ a b : ℝ) (φ : ℝ → ℝ) :
      Request1D .layerEnergyL1 ((∫ x in a..b, (J / h * φ ((x - x₀) / h)) ^ 2) =
          J ^ 2 / h * ∫ z in (a - x₀) / h..(b - x₀) / h, φ z ^ 2)
  | compositeLayerGradientEnergy
      {a b x₀ h J M : ℝ} {out φ : ℝ → ℝ}
      (hab : a ≤ b) (hh : 0 < h)
      (ho : ContinuousOn out (Icc a b))
      (hp : ContinuousOn φ (Icc ((a - x₀) / h) ((b - x₀) / h)))
      (hM : ∀ x ∈ Icc a b, |out x| ≤ M) :
      Request1D .layerEnergyL1 (let E := J ^ 2 / h * ∫ z in (a - x₀) / h..(b - x₀) / h, φ z ^ 2
        |(∫ x in a..b, (out x + J / h * φ ((x - x₀) / h)) ^ 2) - E| ≤
          2 * M * Real.sqrt (b - a) * Real.sqrt E + M ^ 2 * (b - a))
  | expLayerGradientEnergy
      (h J a b : ℝ) :
      Request1D .layerEnergyL1 ((∫ x in a..b, (deriv (fun y => J * Real.exp (-(y - a) / h)) x) ^ 2) =
          J ^ 2 / (2 * h) * (1 - Real.exp (-2 * (b - a) / h)))
  | tanhLayerGradientEnergy
      {h : ℝ} (hh : 0 < h) (J x₀ L : ℝ) :
      Request1D .layerEnergyL1 ((∫ x in (x₀ - L)..(x₀ + L), (deriv (fun y => J / 2 * Real.tanh ((y - x₀) / h)) x) ^ 2) =
          J ^ 2 / (2 * h) * (Real.tanh (L / h) - Real.tanh (L / h) ^ 3 / 3))
  | nonlinearFlux1DL1Contraction
      {D : Domain1D} {t₀ t₁ ε lam : ℝ} {L : ℝ≥0}
      {u v wt wx : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ}
      (hε : 0 < ε) (hF : LipschitzWith L F)
      (U : ClassicalDifferenceJet D t₀ t₁ (fun x t => u x t - v x t) wt wx)
      (hconv : ContinuousOn (fun z : ℝ × ℝ => F (u z.1 z.2) - F (v z.1 z.2)) (D.closed ×ˢ Icc t₀ t₁))
      (hr : ContinuousOn (fun z : ℝ × ℝ => c z.1 z.2 (u z.1 z.2) - c z.1 z.2 (v z.1 z.2)) (D.closed ×ˢ Icc t₀ t₁))
      (hsec : ∀ x ∈ D.closed, ∀ t ∈ Icc t₀ t₁, ∀ y z : ℝ, z ≤ y → lam * (y - z) ≤ c x t y - c x t z)
      (hP : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ D.interior,
      HasDerivAt (fun y => ε * wx y t - (F (u y t) - F (v y t)))
        (wt x t + (c x t (u x t) - c x t (v x t))) x)
      (hb : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ ({D.a, D.b} : Set ℝ),
      u x t = v x t ∨ ε * wx x t - (F (u x t) - F (v x t)) = 0) :
      Request1D .layerEnergyL1 (∀ t ∈ Icc t₀ t₁, (∫ x in D.a..D.b, |u x t - v x t|) ≤
          Real.exp (-lam * (t - t₀)) * ∫ x in D.a..D.b, |u x t₀ - v x t₀|)

private def unconditional {g Target} (h : Target) : UnifiedCertificate g Target :=
  unifiedCertified h .unconditional (by intro h; cases h)

private def conditional {g Target} (h : Target) : UnifiedCertificate g Target :=
  unifiedCertified h .conditionalContract (by intro h; cases h)

/-- Definition by dependent cases: a request cannot select a different target. -/
def route1D {g Target} (req : Request1D g Target) : UnifiedCertificate g Target :=
  match req with
  | .periodicDirichletOnDomain _ H => unconditional (parabolic_periodic_dirichlet_exists_unique H)
  | .periodicDirichletViaUnit _ H =>
      unconditional (periodicDirichletExistence_iff_toUnit.mpr (parabolic_periodic_dirichlet_exists_unique H))
  | .periodicExistenceRobinMissing _ _ => unifiedNotConstructed .robinPeriodicExistenceEngine
  | .periodicExistenceWitnessMissing _ _ =>
      unifiedMissing (.witnessNotProvided "periodic Dirichlet barrier and sampling data") .unconditional
  | .periodicExistenceTimeModeMismatch hn => unifiedInapplicable _ hn
  | .generalNonlinear1DNotConstructed _ _ => unifiedNotConstructed .nonlinearNoncoerciveExistenceEngine
  | .comparisonPeriodicTimeModeMismatch _ _ hn => unifiedInapplicable _ hn
  | .comparisonWindowTimeModeMismatch _ _ hn => unifiedInapplicable _ hn
  | .criticalNeumannNonzeroIntegralNoSolution hn =>
      unifiedNoSolution (criticalNeumann_noSolution_of_nonzero_integral hn) .unconditional (by intro h; cases h)
  | .criticalNeumannFreeMeanInapplicable hu _ hc => unifiedInapplicable _ (freeMean_not_unique hu hc)
  | .nrs1DStrictBarrierDecay ht hc hγ h => conditional (fixedBarrierDecay ht hc hγ h)
  | .nrs1DUniformEpsBarrierDecay ht hε₀ hc hγ hparam h =>
      conditional (uniformBarrierDecay ht hε₀ hc hγ hparam h)
  | .givenInterfaceValueControl h => unconditional (interfaceInversion h)
  | .periodicComparison1D hm U V hl hr horder hreact =>
      unconditional (parabolic_periodic_comparison hm.pos U V hl hr horder hreact)
  | .windowComparison1D _ U V hl hr hD ho h0 hγ =>
      unconditional (parabolic_window_comparison U V hl hr hD ho h0 hγ)
  | .windowExpContraction1D _ U V hl hr hD h0 hγ =>
      unconditional (parabolic_window_exp_contraction U V hl hr hD h0 hγ)
  | .periodicContractionUniqueness1D hm hγ hl hr hu hv hsec =>
      unconditional (parabolic_periodic_contraction_and_uniqueness hm.pos hγ hl hr hu hv hsec)
  | .criticalNeumannFiniteMode hk cg pg hg cc pc hb =>
      unconditional (criticalNeumann_finiteMode_exists_unique hk cg pg hg cc pc hb)
  | .criticalNeumannSameMeanDecay hu hv h₀ =>
      unconditional (criticalNeumann_same_mean_l2_decay hu hv h₀)
  | .a5Spec1DEscape E hσ hd hdη hgap hω hN hD U hu hb hi hsec =>
      conditional (a5_spec_1d_negative_eigenvalue_escape E hσ hd hdη hgap hω hN hD U hu hb hi hsec)
  | .a5Spec1DLyapunovInstability E hσ hgap hη hD hω hN hSol =>
      conditional (a5_spec_1d_lyapunov_instability E hσ hgap hη hD hω hN hSol)
  | .a5Spec1DSinUnconditionalEscape hb hd hdη =>
      unconditional (a5_spec_1d_sin_unconditional_escape hb hd hdη)
  | @Request1D.orderUnitOperatorNorm X E K i j A v c₁ ρ hc hρ hw hsuper n =>
      conditional (@order_unit_super_eigen_operator_norm X E K i j A v c₁ ρ hc hρ hw hsuper n)
  | @Request1D.orderUnitSpectralRadius X E K i j k A w c₁ c₂ ρ hc hw hw' hsub =>
      conditional (@order_unit_sub_eigen_spectral_radius X E K i j k A w c₁ c₂ ρ hc hw hw' hsub)
  | .zeroEquilibriumDichotomy1D D hε q f μ hf0 =>
      conditional (zero_solution_principal_eigenvalue_dichotomy D hε q f μ hf0)
  | .freeFrontVelocityControl R hab hm hc hs hb hL =>
      unconditional (free_front_velocity_control_inversion R hab hm hc hs hb hL)
  | .freeFrontODETracking D R hε hδ hX hRef hXd hV hk hR h₀ hg hLX hLg =>
      conditional (free_front_ode_tracking_corridor D R hε hδ hX hRef hXd hV hk hR h₀ hg hLX hLg)
  | .freeFrontPDELevelSet R A U B hl hr hD hAU hUB h₀ h₁ h₂ hsep =>
      conditional (free_front_pde_level_set_corridor R A U B hl hr hD hAU hUB h₀ h₁ h₂ hsep)
  | .scaledLayerGradientEnergy hh J x₀ a b φ =>
      unconditional (scaled_layer_gradient_energy_exact hh J x₀ a b φ)
  | .compositeLayerGradientEnergy hab hh ho hp hM =>
      unconditional (composite_layer_gradient_energy_leading_term hab hh ho hp hM)
  | .expLayerGradientEnergy h J a b =>
      unconditional (exp_boundary_layer_gradient_energy_exact h J a b)
  | .tanhLayerGradientEnergy hh J x₀ L =>
      unconditional (tanh_internal_layer_gradient_energy_exact hh J x₀ L)
  | .nonlinearFlux1DL1Contraction hε hF U hconv hr hsec hP hb =>
      unconditional (parabolic_1d_nonlinear_flux_l1_contraction hε hF U hconv hr hsec hP hb)

/-- Non-control requests have no control role. -/
def Request1D.controlRole? {g Target} : Request1D g Target → Option ControlRoleTag
  | .givenInterfaceValueControl _ => some .givenInterfaceValue
  | .freeFrontVelocityControl _ _ _ _ _ _ _ => some .freeFrontPosition
  | .freeFrontODETracking _ _ _ _ _ _ _ _ _ _ _ _ _ _ => some .freeFrontPosition
  | .freeFrontPDELevelSet _ _ _ _ _ _ _ _ _ _ _ _ _ => some .freeFrontPosition
  | _ => none

theorem route1D_certified_sound {g Target} (req : Request1D g Target)
    (h : (route1D req).outcome.isCertified) : Target := (route1D req).certified_proof h

theorem route1D_noSolution_sound {g Target} (req : Request1D g Target)
    (h : (route1D req).outcome.isNoSolution) : ¬ Target := (route1D req).noSolution_disproof h

theorem route1D_notConstructed_isMissing {g Target} (req : Request1D g Target)
    (h : (route1D req).honesty = .engineNotConstructed) : (route1D req).outcome.isMissing = true :=
  (route1D req).notConstructed_isMissing h

theorem route1D_pairwise_exclusive {g Target} (req : Request1D g Target) :
    let o := (route1D req).outcome
    (o.isCertified → ¬ o.isMissing) ∧ (o.isCertified → ¬ o.isInapplicable) ∧
    (o.isCertified → ¬ o.isNoSolution) ∧ (o.isMissing → ¬ o.isInapplicable) ∧
    (o.isMissing → ¬ o.isNoSolution) ∧ (o.isInapplicable → ¬ o.isNoSolution) :=
  (route1D req).pairwise_exclusive

theorem route1D_robin_missing_spec {P T α β} (hm : TimeModeMatchesPeriodic P T)
    (hb : P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) :
    let req : Request1D.{u,v} .existence1D (PeriodicDirichletExistence P T α β) := .periodicExistenceRobinMissing hm hb
    let c := route1D req
    c.outcome.isMissing ∧ ¬ c.outcome.isCertified ∧ ¬ c.outcome.isNoSolution ∧ c.honesty = .engineNotConstructed :=
  ⟨rfl, Bool.noConfusion, Bool.noConfusion, rfl⟩

theorem route1D_timeMode_mismatch_inapplicable_spec {P T α β} (hn : ¬ TimeModeMatchesPeriodic P T) :
    let req : Request1D.{u,v} .existence1D (PeriodicDirichletExistence P T α β) := .periodicExistenceTimeModeMismatch hn
    (route1D req).outcome = .inapplicable (TimeModeMatchesPeriodic P T) hn ∧
    (route1D req).honesty = .unconditional := ⟨rfl, rfl⟩

theorem route1D_criticalNeumann_noSolution_spec {D : Domain1D} {T ε : ℝ} {hT : 0 < T} {hε : 0 < ε}
    {g : ℝ → ℝ → ℝ} (hn : (∫ t in 0..T, spatialMean D (fun x => g x t)) ≠ 0) :
    let req : Request1D.{u,v} .criticalNeumann1D
      (∃ u, IsClassicalPeriodicSolution (criticalNeumannProblem D T ε hT hε g) T u) :=
        .criticalNeumannNonzeroIntegralNoSolution hn
    (route1D req).outcome = .noSolution (criticalNeumann_noSolution_of_nonzero_integral hn) ∧
    (route1D req).honesty = .unconditional := ⟨rfl, rfl⟩

theorem route1D_control_role_separation {Target} (req : Request1D .boundaryControl Target) :
    (match req with
    | .givenInterfaceValueControl _ => req.controlRole? = some .givenInterfaceValue
    | .freeFrontVelocityControl _ _ _ _ _ _ _
    | .freeFrontODETracking _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | .freeFrontPDELevelSet _ _ _ _ _ _ _ _ _ _ _ _ _ => req.controlRole? = some .freeFrontPosition) ∧
    ControlRoleTag.givenInterfaceValue ≠ .freeFrontPosition := by
  refine ⟨?_, ControlRoleTag.given_ne_free⟩
  cases req <;> rfl

/-- The order matters: a witness cannot override a time mismatch or a Robin boundary. -/
def dispatch1DPeriodicExistence {P T α β}
    (witness : Option (PLift (PeriodicDirichletExistenceHyp P T α β))) :
    UnifiedCertificate .existence1D (PeriodicDirichletExistence P T α β) := by
  classical
  exact route1D (show Request1D.{0,0} .existence1D (PeriodicDirichletExistence P T α β) from
    if hm : TimeModeMatchesPeriodic P T then
      if hb : P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0 then .periodicExistenceRobinMissing hm hb
      else
        match witness with
        | some H => .periodicDirichletOnDomain hm H.down
        | none => .periodicExistenceWitnessMissing hm
            ⟨not_not.mp (fun hl => hb (.inl hl)), not_not.mp (fun hr => hb (.inr hr))⟩
    else .periodicExistenceTimeModeMismatch hm)

theorem dispatch1DPeriodicExistence_mismatch {P T α β}
    (w : Option (PLift (PeriodicDirichletExistenceHyp P T α β))) (hn : ¬ TimeModeMatchesPeriodic P T) :
    (dispatch1DPeriodicExistence w).outcome = .inapplicable (TimeModeMatchesPeriodic P T) hn ∧
    (dispatch1DPeriodicExistence w).honesty = .unconditional := by
  rw [dispatch1DPeriodicExistence, dite_eq_right hn]
  exact ⟨rfl, rfl⟩

theorem dispatch1DPeriodicExistence_robin {P T α β}
    (w : Option (PLift (PeriodicDirichletExistenceHyp P T α β))) (hm : TimeModeMatchesPeriodic P T)
    (hb : P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) :
    (dispatch1DPeriodicExistence w).outcome = .missing .robinPeriodicExistenceEngine ∧
    (dispatch1DPeriodicExistence w).honesty = .engineNotConstructed := by
  rw [dispatch1DPeriodicExistence, dite_eq_left hm, dite_eq_left hb]
  exact ⟨rfl, rfl⟩

theorem dispatch1DPeriodicExistence_some {P T α β} (hm : TimeModeMatchesPeriodic P T)
    (H : PeriodicDirichletExistenceHyp P T α β) :
    (dispatch1DPeriodicExistence (some ⟨H⟩)).outcome = .certified (parabolic_periodic_dirichlet_exists_unique H) ∧
    (dispatch1DPeriodicExistence (some ⟨H⟩)).honesty = .unconditional := by
  have hl := congrArg BoundaryOp1D.beta H.data.left
  have hr := congrArg BoundaryOp1D.beta H.data.right
  have hb : ¬ (P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) := fun h => h.elim (fun h => h hl) (fun h => h hr)
  rw [dispatch1DPeriodicExistence, dite_eq_left hm, dite_eq_right hb]
  exact ⟨rfl, rfl⟩

theorem dispatch1DPeriodicExistence_none {P T α β} (hm : TimeModeMatchesPeriodic P T)
    (hb : P.bcLeft.beta = 0 ∧ P.bcRight.beta = 0) :
    let c := dispatch1DPeriodicExistence (P := P) (T := T) (α := α) (β := β) none
    c.outcome = .missing (.witnessNotProvided "periodic Dirichlet barrier and sampling data") ∧
      c.honesty = .unconditional := by
  have h : ¬ (P.bcLeft.beta ≠ 0 ∨ P.bcRight.beta ≠ 0) := fun k => k.elim (fun k => k hb.1) (fun k => k hb.2)
  dsimp only
  rw [dispatch1DPeriodicExistence, dite_eq_left hm, dite_eq_right h]
  exact ⟨rfl, rfl⟩

end
end M7Full

-- Public axiom inventory
