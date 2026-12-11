/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework.CoupledRoots.MultipleRootsExchange
import SingularPerturbation.Framework.CoupledRoots.ScalarCornerDirichlet
import SingularPerturbation.Framework.Router.M8aExtension

namespace M8bCoupledRoots

open M7a1D M7Full Set Filter
open scoped NNReal

universe u v

/-! Target-indexed dispatch for the M8b engines. Only the inputs of each engine
are requested; its conclusion is the target, not a witness. -/

def PowerLawTarget (w0 h γ : ℝ) (m : ℕ) : Prop :=
    (¬ ∃ C : ℝ, ∀ ξ ≥ 0, powerLayer1 w0 h m ξ ≤ C * Real.exp (-γ * ξ)) ∧
    (¬ ∃ C : ℝ, ∀ ξ ≥ 0, powerLayer2 w0 h m ξ ≤ C * Real.exp (-γ * ξ))

def MultipleRootBVPTarget (D : Domain1D) (m : ℕ) (h q_min q_max A B ε : ℝ) (q : ℝ → ℝ) : Prop :=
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

      (∀ v v' : ℝ → ℝ, ContinuousOn v (Icc a b) → v a = A → v b = B →
        (∀ x ∈ Icc a b, 0 ≤ v x) →
        (∀ x ∈ Ioo a b,
          HasDerivAt v (v' x) x ∧ HasDerivAt v' ((h * (v x) ^ m - ε * q x) / ε ^ 2) x) →
        ∀ x ∈ Icc a b, v x = u x) ∧

      (∀ q0 : ℝ, (∀ x ∈ Icc a b, q x = q0) →
        ∀ δ : ℝ, 0 < δ →
          ∀ x ∈ Icc (a + δ) (b - δ),
            |u x - (q0 / h) ^ (1 / (m : ℝ)) * ε ^ (1 / (m : ℝ))| ≤
              2 * (powerLayer2Kappa h m * δ) ^ (-(2 : ℝ) / ((m - 1 : ℕ) : ℝ)) *
                ε ^ (2 / ((m - 1 : ℕ) : ℝ)) +
              2 * ((q0 / h) ^ (1 / (m : ℝ)) * ε ^ (1 / (m : ℝ))) * Real.exp (-lam * δ))

def CauchyStripTarget (a b u0 : ℝ) (α β : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Icc a b) ∧
      u a = u0 ∧
      (∀ x ∈ Icc a b, α x ≤ u x ∧ u x ≤ β x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt u (F x (u x)) (Icc a b) x) ∧
      (∀ v : ℝ → ℝ, v a = u0 →
        (∀ x ∈ Icc a b, α x ≤ v x ∧ v x ≤ β x) →
        (∀ x ∈ Icc a b, HasDerivWithinAt v (F x (v x)) (Icc a b) x) →
        ∀ x ∈ Icc a b, v x = u x)

def A1CurvatureTarget (q0 μ : ℝ) : Prop :=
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
      regRoot q0 μ x - |x| ≤ (q0 / (2 * δ)) * μ)

def A1RegularizedBVPTarget (h0 q0 Q0 Q1 Q2 : ℝ) (q : ℝ → ℝ) : Prop :=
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

        (∀ v v' : ℝ → ℝ, ContinuousOn v (Icc (-1) 1) → v (-1) = A → v 1 = B →
          (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ v x) →
          (∀ x ∈ Ioo (-1 : ℝ) 1,
            HasDerivAt v (v' x) x ∧ HasDerivAt v' (h0 * ((v x) ^ 2 - x ^ 2 - μ * q x) / μ ^ 2) x) →
          ∀ x ∈ Icc (-1 : ℝ) 1, v x = u x) ∧

        (∀ x ∈ Icc (-1 : ℝ) 1,
          0 < u x - |x| ∧
          |u x - (|x|)| ≤ Real.sqrt ((Q0 + q0 / 2) * μ)) ∧
        (∀ δ > 0, ∀ x ∈ Icc (-1 : ℝ) 1, δ ≤ |x| →
          |u x - (|x|)| ≤ ((Q0 + q0 / 2) / (2 * δ)) * μ)

/-- Each constructor fixes the framework goal and the precise mathematical target. -/
inductive M8bRequest : FrameworkGoal → Prop → Type (max (u + 1) (v + 1))
  | ofM8a {g Target} (req : M8aRobinQL.M8aRequest.{u,v} g Target) : M8bRequest g Target
  | scalarBarrierExtremal {D : Domain1D} {ν c ga gb : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (A : SpaceJet2On D α) (B : SpaceJet2On D β)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hA : ∀ x ∈ D.interior, -ν * A.fxx x + F x (α x) ≤ 0)
    (hB : ∀ x ∈ D.interior, 0 ≤ -ν * B.fxx x + F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x))) :
    M8bRequest .existence1D (∃ u v, IsDirichletSemilinearSolution D ν ga gb F u ∧ IsDirichletSemilinearSolution D ν ga gb F v ∧
      (∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ v x ∧ v x ≤ β x) ∧
      ∀ w, IsDirichletSemilinearSolution D ν ga gb F w →
        (∀ x ∈ D.closed, α x ≤ w x ∧ w x ≤ β x) →
        ∀ x ∈ D.closed, u x ≤ w x ∧ w x ≤ v x)
  | scalarBarrierUnique {D : Domain1D} {ν c ga gb : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (A : SpaceJet2On D α) (B : SpaceJet2On D β)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hA : ∀ x ∈ D.interior, -ν * A.fxx x + F x (α x) ≤ 0)
    (hB : ∀ x ∈ D.interior, 0 ≤ -ν * B.fxx x + F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x)))
    (hreact : ∀ x ∈ D.interior, MonotoneOn (F x) (Icc (α x) (β x))) :
    M8bRequest .existence1D (∃ u, IsDirichletSemilinearSolution D ν ga gb F u ∧ (∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ β x) ∧
      ∀ v, IsDirichletSemilinearSolution D ν ga gb F v →
        (∀ x ∈ D.closed, α x ≤ v x ∧ v x ≤ β x) → EqOn u v D.closed)
  | nnEllipticStrictComparison {P : EllipticCoupled1DProblem}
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
    M8bRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x)
  | nnEllipticComparison {P : EllipticCoupled1DProblem}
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
    M8bRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x)
  | ppEllipticComparison {P : EllipticCoupled1DProblem}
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
    M8bRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₂ x ≤ v₁ x)
  | nnEllipticExtremal {D : Domain1D}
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
    M8bRequest .existence1D (∃ lo hi : Bool → ℝ → ℝ, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) lo ∧
      IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) hi ∧
      (∀ i x, x ∈ D.closed → α i x ≤ lo i x ∧ lo i x ≤ hi i x ∧ hi i x ≤ β i x) ∧
      (∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i x, x ∈ D.closed → lo i x ≤ w i x ∧ w i x ≤ hi i x))
  | nnEllipticUnique {D : Domain1D}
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
    M8bRequest .existence1D (∃ z, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) z ∧
      (∀ i x, x ∈ D.closed → α i x ≤ z i x ∧ z i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i, EqOn (w i) (z i) D.closed)
  | ppEllipticExtremal {D : Domain1D}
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
    M8bRequest .existence1D (∃ lo hi : Bool → ℝ → ℝ, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) lo ∧
      IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) hi ∧
      (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond lo i x ∧ flipDirichletSecond lo i x ≤ flipDirichletSecond hi i x ∧ flipDirichletSecond hi i x ≤ β i x) ∧
      (∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond w i x ∧ flipDirichletSecond w i x ≤ β i x) →
        ∀ i x, x ∈ D.closed → flipDirichletSecond lo i x ≤ flipDirichletSecond w i x ∧ flipDirichletSecond w i x ≤ flipDirichletSecond hi i x))
  | ppEllipticUnique {D : Domain1D}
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
    M8bRequest .existence1D (∃ z, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) z ∧
      (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond z i x ∧ flipDirichletSecond z i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ flipDirichletSecond w i x ∧ flipDirichletSecond w i x ≤ β i x) →
        ∀ i, EqOn (w i) (z i) D.closed)
  | npEllipticQuasisolutions {D : Domain1D}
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
    M8bRequest .existence1D (∃ uLo vLo uHi vHi : ℝ → ℝ, IsNPEllipticQuasisolution D ν ga gb f₁ f₂ uLo vLo uHi vHi ∧
      (∀ x ∈ D.closed, (α false x ≤ uLo x ∧ uLo x ≤ uHi x ∧ uHi x ≤ β false x) ∧
        (α true x ≤ vLo x ∧ vLo x ≤ vHi x ∧ vHi x ≤ β true x)) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ x ∈ D.closed, (uLo x ≤ w false x ∧ w false x ≤ uHi x) ∧
          (vLo x ≤ w true x ∧ w true x ≤ vHi x))
  | npEllipticCoincidence {D : Domain1D}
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
    M8bRequest .existence1D (∃ u v uHi vHi : ℝ → ℝ, IsNPEllipticQuasisolution D ν ga gb f₁ f₂ u v uHi vHi ∧
      EqOn u uHi D.closed ∧ EqOn v vHi D.closed ∧
      IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) (components2 u v) ∧
      (∀ i x, x ∈ D.closed → α i x ≤ components2 u v i x ∧ components2 u v i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i, EqOn (w i) (components2 u v i) D.closed)
  | pnEllipticSwap {D : Domain1D}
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
    M8bRequest .existence1D (∃ z, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) z ∧
      (∀ i x, x ∈ D.closed → α i x ≤ z i x ∧ z i x ≤ β i x) ∧
      ∀ w, IsProductDirichletSolution D ν ga gb (reaction2 f₁ f₂) w →
        (∀ i x, x ∈ D.closed → α i x ≤ w i x ∧ w i x ≤ β i x) →
        ∀ i, EqOn (w i) (z i) D.closed)
  | nnParabolicComparison {P : ParabolicProductRows Bool}
    {t₀ t₁ k : ℝ} {r : Bool → ℝ} {u v : Bool → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P U V)
    (hr : ∀ i, 0 < r i) (hi : ∀ i x, x ∈ P.dom.closed → u i x t₀ ≤ v i x t₀)
    (hg : ParabolicRowGap P k r (Ioc t₀ t₁) u v) :
    M8bRequest .comparisonClamping1D (∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, u i x t ≤ v i x t)
  | nnParabolicPeriodicComparison {P : ParabolicProductRows Bool}
    {T k : ℝ} {r : Bool → ℝ} {u v : Bool → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i)}
    {V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)} (h : ProductPeriodicResidualLE P U V)
    (hT : 0 < T) (hk : k < 0) (hr : ∀ i, 0 < r i) (hg : ParabolicRowGap P k r univ u v) :
    M8bRequest .comparisonClamping1D (∀ i x, x ∈ P.dom.closed → ∀ t, u i x t ≤ v i x t)
  | npParabolicComparison {P : ParabolicProductRows Bool}
    {t₀ t₁ k : ℝ} {r : Fin 4 → ℝ} {u v : Fin 4 → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P.liftNP U V)
    (hr : ∀ i, 0 < r i) (hi : ∀ i x, x ∈ P.dom.closed → u i x t₀ ≤ v i x t₀)
    (hg : ParabolicRowGap P.liftNP k r (Ioc t₀ t₁) u v) :
    M8bRequest .comparisonClamping1D (∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, u i x t ≤ v i x t)
  | npParabolicPeriodicComparison {P : ParabolicProductRows Bool}
    {T k : ℝ} {r : Fin 4 → ℝ} {u v : Fin 4 → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i)}
    {V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)} (h : ProductPeriodicResidualLE P.liftNP U V)
    (hT : 0 < T) (hk : k < 0) (hr : ∀ i, 0 < r i) (hg : ParabolicRowGap P.liftNP k r univ u v) :
    M8bRequest .comparisonClamping1D (∀ i x, x ∈ P.dom.closed → ∀ t, u i x t ≤ v i x t)
  | parabolicContraction {ι : Type u} [inst : Fintype ι] {P : ParabolicProductRows ι}
    {t₀ t₁ k M : ℝ} {r : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (u i)}
    {V : ∀ i, WeakParabolicWindowOn P.dom t₀ t₁ (v i)} (h : ProductWindowResidualLE P U V)
    (h' : ProductWindowResidualLE P V U) (hr : ∀ i, 0 < r i)
    (hi : ∀ i x, x ∈ P.dom.closed → |u i x t₀ - v i x t₀| ≤ r i * M)
    (hg : ParabolicRowGap P k r (Ioc t₀ t₁) u v) (hg' : ParabolicRowGap P k r (Ioc t₀ t₁) v u) :
    M8bRequest .stabilityDecay (∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁,
      |u i x t - v i x t| ≤ r i * (M * Real.exp (k * (t - t₀))))
  | parabolicPeriodicUnique {ι : Type u} [inst : Fintype ι] {P : ParabolicProductRows ι}
    {T k : ℝ} {r : ι → ℝ} {u v : ι → ℝ → ℝ → ℝ}
    {U : ∀ i, WeakParabolicPeriodicOn P.dom T (u i)}
    {V : ∀ i, WeakParabolicPeriodicOn P.dom T (v i)}
    (h : ProductPeriodicResidualLE P U V) (h' : ProductPeriodicResidualLE P V U)
    (hT : 0 < T) (hk : k < 0) (hr : ∀ i, 0 < r i)
    (hg : ParabolicRowGap P k r univ u v) (hg' : ParabolicRowGap P k r univ v u) :
    M8bRequest .stabilityDecay (∀ i x, x ∈ P.dom.closed → ∀ t, u i x t = v i x t)
  | mixedAsymptoticBridge {P : ParabolicProductRows Bool} {t₀ t₁ k : ℝ} {r : Fin 4 → ℝ}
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
    M8bRequest .stabilityDecay (∃ z, IsProductDirichletSolution P.dom P.diffusion ga gb (reaction2 f₁ f₂) z ∧
      (∀ w', IsProductDirichletSolution P.dom P.diffusion ga gb (reaction2 f₁ f₂) w' →
        (∀ i x, x ∈ P.dom.closed → α i x ≤ w' i x ∧ w' i x ≤ β i x) →
        ∀ i, EqOn (w' i) (z i) P.dom.closed) ∧
      (∀ i x, x ∈ P.dom.closed → |z i x - approx i x| ≤ err i x) ∧
      (∀ i x, x ∈ P.dom.closed → ∀ t ∈ Icc t₀ t₁, |w i x t - approx i x| ≤ err i x))
  | powerLawNotExponential {w0 h γ : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hw0 : 0 < w0) (hh : 0 < h) (hγ : 0 < γ) :
    M8bRequest .stabilityDecay (PowerLawTarget w0 h γ m)
  | mismatchExponentPartition {m : ℕ} (hm : 2 ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) :
    M8bRequest .stabilityDecay (let crit : ℝ := 1 / (m : ℝ)
    let innerExp : ℝ := 1 - ((m - 1 : ℕ) : ℝ) * γ / 2
    let outerExp : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
    (γ < crit → 0 < outerExp ∧ outerExp < innerExp ∧ innerExp ≤ 1) ∧
    (γ = crit → innerExp = outerExp) ∧
    (1 / (m : ℝ) < 2 / ((m - 1 : ℕ) : ℝ)))
  | multipleRootBVP
    {m : ℕ} {h q_min q_max A B ε : ℝ} {q : ℝ → ℝ}
    (D : Domain1D)
    (hm : 2 ≤ m) (hh : 0 < h) (hq_min : 0 < q_min)
    (hq_cont : ContinuousOn q D.closed)
    (hq_bounds : ∀ x ∈ D.closed, q x ∈ Icc q_min q_max)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    M8bRequest .existence1D (MultipleRootBVPTarget D m h q_min q_max A B ε q)
  | cauchyStrip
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
    M8bRequest .existence1D (CauchyStripTarget a b u0 α β F)
  | a1CauchySelection (P : A1ExchangeCauchyData) :
    M8bRequest .existence1D (∃ ε_star ∈ Ioc (0 : ℝ) P.ε0, ∀ ε ∈ Ioc (0 : ℝ) ε_star, ∀ ua : ℝ,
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
          u x - (P.m x + |P.d x|) ≤ P.Amax / (2 * P.c_d * δ) * ε))
  | a1CauchyInitialLayer
    (P : A1ExchangeCauchyData) (Δ0 : ℝ) (hΔ0 : 0 < Δ0) (hwidth : Δ0 < P.R0) :
    M8bRequest .existence1D (let Amax' := (P.M_g + P.M_slope + 2) / P.h_min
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
          u x - (P.m x + |P.d x|) ≤ Real.sqrt (Amax' * ε) + Δ0 * Real.exp (-kap * δ / ε)))
  | a1CanonicalCurvature
    {q0 μ : ℝ} (hq0 : 0 < q0) (hμ : 0 < μ) :
    M8bRequest .comparisonClamping1D (A1CurvatureTarget q0 μ)
  | a1TwoThirdsScale
    {q0 : ℝ} (hq0 : 0 < q0) :
    M8bRequest .stabilityDecay ((∀ μ > 0, ∀ κ : ℝ,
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
        ∀ x : ℝ, HasDerivAt u (u' x) x ∧ HasDerivAt u' (((u x) ^ 2 - x ^ 2) / μ ^ 2) x))
  | a1RegularizedBVP
    {h0 q0 Q0 Q1 Q2 : ℝ} {q q' q'' : ℝ → ℝ}
    (hh0 : 0 < h0) (hq0 : 0 < q0)
    (hq1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt q (q' x) (Icc (-1) 1) x)
    (hq2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt q' (q'' x) x)
    (hq_bounds : ∀ x ∈ Icc (-1 : ℝ) 1, q x ∈ Icc q0 Q0)
    (hq'_bound : ∀ x ∈ Ioo (-1 : ℝ) 1, |q' x| ≤ Q1)
    (hq''_bound : ∀ x ∈ Ioo (-1 : ℝ) 1, |q'' x| ≤ Q2) :
    M8bRequest .existence1D (A1RegularizedBVPTarget h0 q0 Q0 Q1 Q2 q)
  | nnEllipticDominanceMismatch {P : EllipticCoupled1DProblem} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
      (m₁ m₂ L₁₂ L₂₁ : ℝ) (hn : ¬ L₁₂ * L₂₁ < m₁ * m₂) :
      M8bRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x)
  | nnEllipticWeightMismatch {P : EllipticCoupled1DProblem} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
      (r₁ r₂ : ℝ) (hn : ¬ (0 < r₁ ∧ 0 < r₂)) :
      M8bRequest .comparisonClamping1D (∀ x ∈ P.dom.closed, u₁ x ≤ u₂ x ∧ v₁ x ≤ v₂ x)
  | parabolicPeriodicBoundaryMismatch (D : Domain1D) (Bl Br : Bool → BoundaryOp1D)
      {u v : Bool → ℝ → ℝ → ℝ}
      (hn : ¬ ∀ i, (Bl i).IsStrictRobinOrDirichlet ∧ (Br i).IsStrictRobinOrDirichlet) :
      M8bRequest .stabilityDecay (∀ i x, x ∈ D.closed → ∀ t, u i x t = v i x t)
  | powerLawMultiplicityMismatch {w0 h γ : ℝ} {m : ℕ} (hn : ¬ 2 ≤ m) :
      M8bRequest .stabilityDecay (PowerLawTarget w0 h γ m)
  | multipleRootBVPMultiplicityMismatch {D m h q_min q_max A B ε q} (hn : ¬ 2 ≤ m) :
      M8bRequest .existence1D (MultipleRootBVPTarget D m h q_min q_max A B ε q)
  | multipleRootBVPEpsilonMismatch {D m h q_min q_max A B ε q} (hn : ¬ 0 < ε) :
      M8bRequest .existence1D (MultipleRootBVPTarget D m h q_min q_max A B ε q)
  | a1CurvatureMuMismatch {q0 μ} (hn : ¬ 0 < μ) :
      M8bRequest .comparisonClamping1D (A1CurvatureTarget q0 μ)
  | a1CauchyEpsilonMismatch (P : A1ExchangeCauchyData) (ε ua : ℝ) (hn : ¬ 0 < ε) :
      M8bRequest .existence1D (CauchyStripTarget P.a P.b ua (P.lowerBarrier ε) (P.upperBarrier ε)
        (fun x z => P.rhs ε x z / ε))
  | a1RegularizedBVPSignMismatch {h0 q0 Q0 Q1 Q2 q} (hn : ¬ (0 < h0 ∧ 0 < q0)) :
      M8bRequest .existence1D (A1RegularizedBVPTarget h0 q0 Q0 Q1 Q2 q)
  | cauchyStripInitialMismatch {a b u0 α β F} (hn : ¬ (α a ≤ u0 ∧ u0 ≤ β a)) :
      M8bRequest .existence1D (CauchyStripTarget a b u0 α β F)
  | multipleRootBVPWitnessMissing {D m h q_min q_max A B ε q} :
      M8bRequest .existence1D (MultipleRootBVPTarget D m h q_min q_max A B ε q)
  | a1RegularizedBVPWitnessMissing {h0 q0 Q0 Q1 Q2 q} :
      M8bRequest .existence1D (A1RegularizedBVPTarget h0 q0 Q0 Q1 Q2 q)
  | cauchyStripWitnessMissing {a b u0 α β F} :
      M8bRequest .existence1D (CauchyStripTarget a b u0 α β F)
  | scalarCornerBarrierExists {D : Domain1D} {ν c ga gb tα tβ : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {α β : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (A : SingleCornerJet D tα α) (B : SingleCornerJet D tβ β)
    (htα : tα ∈ D.interior) (htβ : tβ ∈ D.interior)
    (hαβ : ∀ x ∈ D.closed, α x ≤ β x)
    (hleft : α D.a ≤ ga ∧ ga ≤ β D.a) (hright : α D.b ≤ gb ∧ gb ≤ β D.b)
    (hjumpA : A.fxL tα ≤ A.fxR tα) (hjumpB : B.fxR tβ ≤ B.fxL tβ)
    (hAL : ∀ x ∈ Ioo D.a tα, F x (α x) ≤ ν * A.fxxL x)
    (hAR : ∀ x ∈ Ioo tα D.b, F x (α x) ≤ ν * A.fxxR x)
    (hBL : ∀ x ∈ Ioo D.a tβ, ν * B.fxxL x ≤ F x (β x))
    (hBR : ∀ x ∈ Ioo tβ D.b, ν * B.fxxR x ≤ F x (β x))
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p | p.1 ∈ D.closed ∧ p.2 ∈ Icc (α p.1) (β p.1)})
    (hmono : ∀ x ∈ D.closed, MonotoneOn (fun s => c * s - F x s) (Icc (α x) (β x))) :
    M8bRequest .existence1D (∃ u, IsDirichletSemilinearSolution D ν ga gb F u ∧
      ∀ x ∈ D.closed, α x ≤ u x ∧ u x ≤ β x)

def M8bRequest.ofM7Full {g Target} (req : FrameworkRequest.{u,v} g Target) : M8bRequest g Target :=
  .ofM8a (.ofM7Full req)

private def certify {g Target} (h : Target) : UnifiedCertificate g Target :=
  unifiedCertified h .unconditional (by intro h; cases h)

-- Keep the seven existing generated proof declarations locked by M8b_check:
-- `id` makes Lean retain proof abstraction when the call has only local arguments.
noncomputable def routeM8b {g : FrameworkGoal} {Target : Prop} :
    M8bRequest.{u,v} g Target → UnifiedCertificate g Target
  | .ofM8a req => M8aRobinQL.routeM8a req
  | @M8bRequest.scalarBarrierExtremal D ν c ga gb hν hc α β F A B hαβ hleft hright hA hB hF hmono =>
      certify (@elliptic_1d_monotone_barrier_extremal D ν c ga gb hν hc α β F A B hαβ hleft hright hA hB hF hmono)
  | @M8bRequest.scalarBarrierUnique D ν c ga gb hν hc α β F A B hαβ hleft hright hA hB hF hmono hreact =>
      certify (@elliptic_1d_monotone_barrier_exists_unique D ν c ga gb hν hc α β F A B hαβ hleft hright hA hB hF hmono hreact)
  | @M8bRequest.nnEllipticStrictComparison P u₁ v₁ u₂ v₂ r₁ r₂ U₁ V₁ U₂ V₂ hr₁ hr₂ hl₁ hb₁ hl₂ hb₂ h h₁ h₂ =>
      certify (@nn_coop_elliptic_strict_comparison P u₁ v₁ u₂ v₂ r₁ r₂ U₁ V₁ U₂ V₂ hr₁ hr₂ hl₁ hb₁ hl₂ hb₂ h h₁ h₂)
  | @M8bRequest.nnEllipticComparison P u₁ v₁ u₂ v₂ m₁ m₂ L₁₂ L₂₁ U₁ V₁ U₂ V₂ hm₁ hL₁₂ hL₂₁ hdet hl₁ hb₁ hl₂ hb₂ h h₁ h₂ =>
      certify (id (@nn_coop_elliptic_comparison P u₁ v₁ u₂ v₂ m₁ m₂ L₁₂ L₂₁ U₁ V₁ U₂ V₂ hm₁ hL₁₂ hL₂₁ hdet hl₁ hb₁ hl₂ hb₂ h h₁ h₂))
  | @M8bRequest.ppEllipticComparison P u₁ v₁ u₂ v₂ m₁ m₂ L₁₂ L₂₁ U₁ V₁ U₂ V₂ hm₁ hL₁₂ hL₂₁ hdet hl₁ hb₁ hl₂ hb₂ hI₁ hI₂ ha₁ hb₁' ha₂ hb₂' h₁ h₂ =>
      certify (id (@pp_coop_elliptic_comparison P u₁ v₁ u₂ v₂ m₁ m₂ L₁₂ L₂₁ U₁ V₁ U₂ V₂ hm₁ hL₁₂ hL₂₁ hdet hl₁ hb₁ hl₂ hb₂ hI₁ hI₂ ha₁ hb₁' ha₂ hb₂' h₁ h₂))
  | @M8bRequest.nnEllipticExtremal D ν c ga gb α β f₁ f₂ hν hc A B hab hla hlb hA hB hcont hmono =>
      certify (@nn_coop_elliptic_existence_extremal D ν c ga gb α β f₁ f₂ hν hc A B hab hla hlb hA hB hcont hmono)
  | @M8bRequest.nnEllipticUnique D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A B hab hla hlb hA hB hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd =>
      certify (id (@nn_coop_diagonal_coincidence_unique D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A B hab hla hlb hA hB hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd))
  | @M8bRequest.ppEllipticExtremal D ν c ga gb α β f₁ f₂ hν hc A B hab hla hlb hA hB hcont hmono =>
      certify (@pp_coop_elliptic_existence_extremal D ν c ga gb α β f₁ f₂ hν hc A B hab hla hlb hA hB hcont hmono)
  | @M8bRequest.ppEllipticUnique D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A B hab hla hlb hA hB hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd =>
      certify (id (@pp_coop_diagonal_coincidence_unique D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A B hab hla hlb hA hB hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd))
  | @M8bRequest.npEllipticQuasisolutions D ν c ga gb α β f₁ f₂ hν hc A hab hla hlb hA hcont hmono =>
      certify (@np_mixed_coupled_quasisolution_existence D ν c ga gb α β f₁ f₂ hν hc A hab hla hlb hA hcont hmono)
  | @M8bRequest.npEllipticCoincidence D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A hab hla hlb hA hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd =>
      certify (id (@np_mixed_diagonal_coincidence_true_solution D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A hab hla hlb hA hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd))
  | @M8bRequest.pnEllipticSwap D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A hab hla hlb hA hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd =>
      certify (id (@pn_mixed_swap_equivalence_and_true_solution D ν c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hν hc A hab hla hlb hA hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd))
  | @M8bRequest.nnParabolicComparison P t₀ t₁ k r u v U V h hr hi hg =>
      certify (@nn_coop_parabolic_comparison P t₀ t₁ k r u v U V h hr hi hg)
  | @M8bRequest.nnParabolicPeriodicComparison P T k r u v U V h hT hk hr hg =>
      certify (@nn_coop_parabolic_periodic_comparison P T k r u v U V h hT hk hr hg)
  | @M8bRequest.npParabolicComparison P t₀ t₁ k r u v U V h hr hi hg =>
      certify (@np_mixed_parabolic_quasisolution_comparison P t₀ t₁ k r u v U V h hr hi hg)
  | @M8bRequest.npParabolicPeriodicComparison P T k r u v U V h hT hk hr hg =>
      certify (@np_mixed_parabolic_periodic_quasisolution_comparison P T k r u v U V h hT hk hr hg)
  | @M8bRequest.parabolicContraction ι inst P t₀ t₁ k M r u v U V h h' hr hi hg hg' =>
      certify (@coupled_parabolic_exponential_contraction ι inst P t₀ t₁ k M r u v U V h h' hr hi hg hg')
  | @M8bRequest.parabolicPeriodicUnique ι inst P T k r u v U V h h' hT hk hr hg hg' =>
      certify (@coupled_parabolic_periodic_unique ι inst P T k r u v U V h h' hT hk hr hg hg')
  | @M8bRequest.mixedAsymptoticBridge P t₀ t₁ k r c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hc A hab hla hlb hA hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd w approx err W hP hr hi hg hlo hhi =>
      certify (id (@lt9_two_scale_mixed_asymptotic_bridge P t₀ t₁ k r c ga gb α β f₁ f₂ m₁ m₂ L₁₂ L₂₁ hc A hab hla hlb hA hcont hmono hm₁ hL₁₂ hL₂₁ hdet hd w approx err W hP hr hi hg hlo hhi))
  | @M8bRequest.powerLawNotExponential w0 h γ m hm hw0 hh hγ =>
      certify (@power_law_slower_than_exp w0 h γ m hm hw0 hh hγ)
  | @M8bRequest.mismatchExponentPartition m hm γ hγ =>
      certify (@critical_mismatch_exponent_partition m hm γ hγ)
  | @M8bRequest.multipleRootBVP m h q_min q_max A B ε q D hm hh hq_min hq_cont hq_bounds hA hB hε =>
      certify (@multiple_root_bvp_existence_unique m h q_min q_max A B ε q D hm hh hq_min hq_cont hq_bounds hA hB hε)
  | @M8bRequest.cauchyStrip a b u0 L hab α α' β β' F hαβ hα1 hβ1 hF_cont hLip hα_sub hβ_sup hu0 =>
      certify (@cauchy_strip_comparison_and_existence_unique a b u0 L hab α α' β β' F hαβ hα1 hβ1 hF_cont hLip hα_sub hβ_sup hu0)
  | @M8bRequest.a1CauchySelection P =>
      certify (@a1_cauchy_exchange_selection P)
  | @M8bRequest.a1CauchyInitialLayer P Δ0 hΔ0 hwidth =>
      certify (@a1_cauchy_exchange_with_initial_layer P Δ0 hΔ0 hwidth)
  | @M8bRequest.a1CanonicalCurvature q0 μ hq0 hμ =>
      certify (@a1_bvp_canonical_curvature_and_residual q0 μ hq0 hμ)
  | @M8bRequest.a1TwoThirdsScale q0 hq0 =>
      certify (@a1_bvp_kappa_threshold_and_bare_two_thirds_scale q0 hq0)
  | @M8bRequest.a1RegularizedBVP h0 q0 Q0 Q1 Q2 q q' q'' hh0 hq0 hq1 hq2 hq_bounds hq'_bound hq''_bound =>
      certify (@a1_bvp_regularized_existence_unique h0 q0 Q0 Q1 Q2 q q' q'' hh0 hq0 hq1 hq2 hq_bounds hq'_bound hq''_bound)
  | .nnEllipticDominanceMismatch _ _ _ _ hn => unifiedInapplicable _ hn
  | .nnEllipticWeightMismatch _ _ hn => unifiedInapplicable _ hn
  | .parabolicPeriodicBoundaryMismatch _ _ _ hn => unifiedInapplicable _ hn
  | .powerLawMultiplicityMismatch hn => unifiedInapplicable _ hn
  | .multipleRootBVPMultiplicityMismatch hn => unifiedInapplicable _ hn
  | .multipleRootBVPEpsilonMismatch hn => unifiedInapplicable _ hn
  | .a1CurvatureMuMismatch hn => unifiedInapplicable _ hn
  | .a1CauchyEpsilonMismatch _ _ _ hn => unifiedInapplicable _ hn
  | .a1RegularizedBVPSignMismatch hn => unifiedInapplicable _ hn
  | .cauchyStripInitialMismatch hn => unifiedInapplicable _ hn
  | .multipleRootBVPWitnessMissing => unifiedMissing (.witnessNotProvided "multiple-root BVP data") .unconditional
  | .a1RegularizedBVPWitnessMissing => unifiedMissing (.witnessNotProvided "regularized crossing BVP data") .unconditional
  | .cauchyStripWitnessMissing => unifiedMissing (.witnessNotProvided "Cauchy strip data") .unconditional
  | @M8bRequest.scalarCornerBarrierExists D ν c ga gb tα tβ hν hc α β F A B htα htβ
      hαβ hleft hright hjumpA hjumpB hAL hAR hBL hBR hF hmono =>
    certify (@elliptic_1d_single_corner_barrier_exists D ν c ga gb tα tβ hν hc α β F A B htα htβ
      hαβ hleft hright hjumpA hjumpB hAL hAR hBL hBR hF hmono)

theorem routeM8b_ofM8a_eq {g Target} (req : M8aRobinQL.M8aRequest.{u,v} g Target) :
    routeM8b (.ofM8a req) = M8aRobinQL.routeM8a req := rfl

theorem routeM8b_ofM7Full_eq {g Target} (req : FrameworkRequest.{u,v} g Target) :
    routeM8b (.ofM7Full req) = routeFramework req := rfl
theorem routeM8b_certified_sound {g Target} (req : M8bRequest.{u,v} g Target)
    (h : (routeM8b req).outcome.isCertified) : Target := (routeM8b req).certified_proof h

theorem routeM8b_noSolution_sound {g Target} (req : M8bRequest.{u,v} g Target)
    (h : (routeM8b req).outcome.isNoSolution) : ¬ Target := (routeM8b req).noSolution_disproof h

theorem routeM8b_notConstructed_isMissing {g Target} (req : M8bRequest.{u,v} g Target)
    (h : (routeM8b req).honesty = .engineNotConstructed) : (routeM8b req).outcome.isMissing :=
  (routeM8b req).notConstructed_isMissing h

theorem routeM8b_pairwise_exclusive {g Target} (req : M8bRequest.{u,v} g Target) :
    let o := (routeM8b req).outcome
    (o.isCertified → ¬ o.isMissing) ∧ (o.isCertified → ¬ o.isInapplicable) ∧
    (o.isCertified → ¬ o.isNoSolution) ∧ (o.isMissing → ¬ o.isInapplicable) ∧
    (o.isMissing → ¬ o.isNoSolution) ∧ (o.isInapplicable → ¬ o.isNoSolution) :=
  (routeM8b req).pairwise_exclusive

/-- Non-guard inputs for the multiple-root boundary-value engine. -/
structure MultipleRootBVPWitness (D : Domain1D) (h q_min q_max A B : ℝ) (q : ℝ → ℝ) : Prop where
  hh : 0 < h
  hq_min : 0 < q_min
  hq_cont : ContinuousOn q D.closed
  hq_bounds : ∀ x ∈ D.closed, q x ∈ Icc q_min q_max
  hA : 0 ≤ A
  hB : 0 ≤ B

/-- Source jets and their bounds for the regularized crossing engine. -/
structure A1RegularizedBVPWitness (q0 Q0 Q1 Q2 : ℝ) (q : ℝ → ℝ) where
  q' : ℝ → ℝ
  q'' : ℝ → ℝ
  hq1 : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt q (q' x) (Icc (-1) 1) x
  hq2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt q' (q'' x) x
  hq_bounds : ∀ x ∈ Icc (-1 : ℝ) 1, q x ∈ Icc q0 Q0
  hq'_bound : ∀ x ∈ Ioo (-1 : ℝ) 1, |q' x| ≤ Q1
  hq''_bound : ∀ x ∈ Ioo (-1 : ℝ) 1, |q'' x| ≤ Q2

/-- Non-initial data of the Cauchy strip engine. -/
structure CauchyStripWitness (a b : ℝ) (α β : ℝ → ℝ) (F : ℝ → ℝ → ℝ) where
  hab : a < b
  α' : ℝ → ℝ
  β' : ℝ → ℝ
  L : ℝ≥0
  hαβ : ∀ x ∈ Icc a b, α x ≤ β x
  hα1 : ∀ x ∈ Icc a b, HasDerivWithinAt α (α' x) (Icc a b) x
  hβ1 : ∀ x ∈ Icc a b, HasDerivWithinAt β (β' x) (Icc a b) x
  hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
    {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (α p.1) (β p.1)}
  hLip : ∀ x ∈ Icc a b, ∀ y1 y2,
    α x ≤ y1 → y1 ≤ β x → α x ≤ y2 → y2 ≤ β x → |F x y1 - F x y2| ≤ (L : ℝ) * |y1 - y2|
  hα_sub : ∀ x ∈ Icc a b, α' x ≤ F x (α x)
  hβ_sup : ∀ x ∈ Icc a b, F x (β x) ≤ β' x

noncomputable def dispatchMultipleRootBVP {D m h q_min q_max A B ε q}
    (w : Option (PLift (MultipleRootBVPWitness D h q_min q_max A B q))) :
    UnifiedCertificate .existence1D (MultipleRootBVPTarget D m h q_min q_max A B ε q) := by
  classical
  exact routeM8b (show M8bRequest.{0,0} .existence1D (MultipleRootBVPTarget D m h q_min q_max A B ε q) from
    if hm : 2 ≤ m then
      if hε : 0 < ε then
        match w with
        | some H => .multipleRootBVP D hm H.down.hh H.down.hq_min H.down.hq_cont H.down.hq_bounds
            H.down.hA H.down.hB hε
        | none => .multipleRootBVPWitnessMissing
      else .multipleRootBVPEpsilonMismatch hε
    else .multipleRootBVPMultiplicityMismatch hm)

noncomputable def dispatchA1RegularizedBVP {h0 q0 Q0 Q1 Q2 q}
    (w : Option (A1RegularizedBVPWitness q0 Q0 Q1 Q2 q)) :
    UnifiedCertificate .existence1D (A1RegularizedBVPTarget h0 q0 Q0 Q1 Q2 q) := by
  classical
  exact routeM8b (show M8bRequest.{0,0} .existence1D (A1RegularizedBVPTarget h0 q0 Q0 Q1 Q2 q) from
    if h : 0 < h0 ∧ 0 < q0 then
      match w with
      | some H => .a1RegularizedBVP h.1 h.2 H.hq1 H.hq2 H.hq_bounds H.hq'_bound H.hq''_bound
      | none => .a1RegularizedBVPWitnessMissing
    else .a1RegularizedBVPSignMismatch h)

noncomputable def dispatchCauchyStrip {a b u0 α β F} (w : Option (CauchyStripWitness a b α β F)) :
    UnifiedCertificate .existence1D (CauchyStripTarget a b u0 α β F) := by
  classical
  exact routeM8b (show M8bRequest.{0,0} .existence1D (CauchyStripTarget a b u0 α β F) from
    if h : α a ≤ u0 ∧ u0 ≤ β a then
      match w with
      | some H => .cauchyStrip (L := H.L) H.hab α H.α' β H.β' F H.hαβ H.hα1 H.hβ1 H.hF_cont
          H.hLip H.hα_sub H.hβ_sup h
      | none => .cauchyStripWitnessMissing
    else .cauchyStripInitialMismatch h)

theorem dispatchMultipleRootBVP_some {D m h q_min q_max A B ε q}
    (hm : 2 ≤ m) (hε : 0 < ε) (H : MultipleRootBVPWitness D h q_min q_max A B q) :
    (dispatchMultipleRootBVP (m := m) (ε := ε) (some ⟨H⟩)).outcome.isCertified := by
  rw [dispatchMultipleRootBVP, dite_eq_left hm, dite_eq_left hε]
  rfl

theorem dispatchMultipleRootBVP_none {D m h q_min q_max A B ε q}
    (hm : 2 ≤ m) (hε : 0 < ε) :
    (dispatchMultipleRootBVP (D := D) (m := m) (h := h) (q_min := q_min) (q_max := q_max)
      (A := A) (B := B) (ε := ε) (q := q) none).outcome =
        .missing (.witnessNotProvided "multiple-root BVP data") := by
  rw [dispatchMultipleRootBVP, dite_eq_left hm, dite_eq_left hε]
  rfl

theorem dispatchMultipleRootBVP_mismatch {D m h q_min q_max A B ε q}
    (w : Option (PLift (MultipleRootBVPWitness D h q_min q_max A B q)))
    (hn : ¬ (2 ≤ m ∧ 0 < ε)) :
    (dispatchMultipleRootBVP (m := m) (ε := ε) w).outcome.isInapplicable := by
  by_cases hm : 2 ≤ m
  · rw [dispatchMultipleRootBVP, dite_eq_left hm, dite_eq_right (fun hε => hn ⟨hm, hε⟩)]
    rfl
  · rw [dispatchMultipleRootBVP, dite_eq_right hm]
    rfl

theorem dispatchA1RegularizedBVP_some {h0 q0 Q0 Q1 Q2 q}
    (h : 0 < h0 ∧ 0 < q0) (H : A1RegularizedBVPWitness q0 Q0 Q1 Q2 q) :
    (dispatchA1RegularizedBVP (h0 := h0) (some H)).outcome.isCertified := by
  rw [dispatchA1RegularizedBVP, dite_eq_left h]
  rfl

theorem dispatchA1RegularizedBVP_none {h0 q0 Q0 Q1 Q2 q} (h : 0 < h0 ∧ 0 < q0) :
    (dispatchA1RegularizedBVP (h0 := h0) (q0 := q0) (Q0 := Q0) (Q1 := Q1) (Q2 := Q2)
      (q := q) none).outcome = .missing (.witnessNotProvided "regularized crossing BVP data") := by
  rw [dispatchA1RegularizedBVP, dite_eq_left h]
  rfl

theorem dispatchA1RegularizedBVP_mismatch {h0 q0 Q0 Q1 Q2 q}
    (w : Option (A1RegularizedBVPWitness q0 Q0 Q1 Q2 q)) (hn : ¬ (0 < h0 ∧ 0 < q0)) :
    (dispatchA1RegularizedBVP (h0 := h0) w).outcome = .inapplicable (0 < h0 ∧ 0 < q0) hn := by
  rw [dispatchA1RegularizedBVP, dite_eq_right hn]
  rfl

theorem dispatchCauchyStrip_some {a b u0 α β F} (h : α a ≤ u0 ∧ u0 ≤ β a)
    (H : CauchyStripWitness a b α β F) :
    (dispatchCauchyStrip (u0 := u0) (some H)).outcome.isCertified := by
  rw [dispatchCauchyStrip, dite_eq_left h]
  rfl

theorem dispatchCauchyStrip_none {a b u0 α β F} (h : α a ≤ u0 ∧ u0 ≤ β a) :
    (dispatchCauchyStrip (a := a) (b := b) (u0 := u0) (α := α) (β := β) (F := F) none).outcome =
      .missing (.witnessNotProvided "Cauchy strip data") := by
  rw [dispatchCauchyStrip, dite_eq_left h]
  rfl

theorem dispatchCauchyStrip_mismatch {a b u0 α β F} (w : Option (CauchyStripWitness a b α β F))
    (hn : ¬ (α a ≤ u0 ∧ u0 ≤ β a)) :
    (dispatchCauchyStrip (u0 := u0) w).outcome = .inapplicable (α a ≤ u0 ∧ u0 ≤ β a) hn := by
  rw [dispatchCauchyStrip, dite_eq_right hn]
  rfl

end M8bCoupledRoots

