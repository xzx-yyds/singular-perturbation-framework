/-
Copyright 熊祝萱 (Zhuxuan Xiong). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 熊祝萱 (Zhuxuan Xiong)
-/

import SingularPerturbation.Framework

open Lean Elab Command

set_option autoImplicit false

namespace FrameworkAudit

private def root : Name := `SingularPerturbation.Framework

private def production : Array Name := #[
  `SingularPerturbation.Framework.OneDim.Core,
  `SingularPerturbation.Framework.OneDim.ParabolicEngine,
  `SingularPerturbation.Framework.OneDim.ParabolicExistence,
  `SingularPerturbation.Framework.OneDim.CriticalNeumannEngine,
  `SingularPerturbation.Framework.TwoDim.Core,
  `SingularPerturbation.Framework.TwoDim.Comparison,
  `SingularPerturbation.Framework.TwoDim.Coordinates,
  `SingularPerturbation.Framework.TwoDim.ExistenceContract,
  `SingularPerturbation.Framework.SpectralControl.Core,
  `SingularPerturbation.Framework.SpectralControl.SpectralStability,
  `SingularPerturbation.Framework.SpectralControl.BoundaryControl,
  `SingularPerturbation.Framework.SpectralControl.GradientEnergyL1,
  `SingularPerturbation.Framework.Router.Catalog,
  `SingularPerturbation.Framework.Router.Router1D,
  `SingularPerturbation.Framework.Router.Router2D,
  `SingularPerturbation.Framework.Quasilinear.Core,
  `SingularPerturbation.Framework.Quasilinear.Interface,
  `SingularPerturbation.Framework.Quasilinear.RobinPeriodicExistence,
  `SingularPerturbation.Framework.Router.M8aExtension,
  `SingularPerturbation.Framework.CoupledRoots.Core,
  `SingularPerturbation.Framework.CoupledRoots.ScalarCornerDirichlet,
  `SingularPerturbation.Framework.CoupledRoots.CoupledSystems,
  `SingularPerturbation.Framework.CoupledRoots.MultipleRootsExchange,
  `SingularPerturbation.Framework.Router.M8bExtension,
  `SingularPerturbation.Framework.OneDim.DriftDirichlet,
  `SingularPerturbation.Framework.OneDim.DriftTransmission,
  `SingularPerturbation.Framework.OneDim.TransmissionWeakComparison,
  `SingularPerturbation.Framework.OneDim.DriftCornerDirichlet,
  `SingularPerturbation.Framework.OneDim.BoundaryLayerTools,
  `SingularPerturbation.Framework.OneDim.PartitionWall,
  `SingularPerturbation.Framework.OneDim.PiecewiseComparison,
  `SingularPerturbation.Framework.OneDim.PiecewiseOuterSegments,
  `SingularPerturbation.Framework.OneDim.GeneralTransmission,
  `SingularPerturbation.Framework.OneDim.CompositeJetDifference,
  `SingularPerturbation.Framework.TwoDim.StripFourierSeries,
  `SingularPerturbation.Framework.TwoDim.StripCompositeAsymptotics,
  `SingularPerturbation.Framework.TwoDim.StripPolyAsymptotics,
  `SingularPerturbation.Framework.TwoDim.AdvectiveStripSeries,
  `SingularPerturbation.Framework.TwoDim.AsymmetricStripLayers,
  `SingularPerturbation.Framework.TwoDim.AnnulusFourierSeries,
  `SingularPerturbation.Framework.TwoDim.AnnulusAsymmetricLayers,
  `SingularPerturbation.Framework.TwoDim.NonlinearComparison,
  `SingularPerturbation.Framework.TwoDim.WeightedFourierAlgebra,
  `SingularPerturbation.Framework.TwoDim.NonlinearAsymmetricLayers,
  `SingularPerturbation.Framework.TwoDim.AnnulusNonlinearEngine,
  `SingularPerturbation.Framework.TwoDim.AnnulusNonlinearLayers]

/-- Frozen baseline pairs (public declaration, same-module private type reference). -/
private def baselinePrivateTypeRefs : Array (Name × Name) := #[
  (`M7a1D.dirichletLift.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.OneDim.ParabolicEngine `M7a1D.leftLiftDefect),
  (`M7a1D.dirichletLift.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.OneDim.ParabolicEngine `M7a1D.liftCoordinate),
  (`M7a1D.dirichletLift.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.OneDim.ParabolicEngine `M7a1D.rightLiftDefect),
  (`M7a1D.liftShapeLeft.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.OneDim.ParabolicEngine `M7a1D.liftCoordinate),
  (`M7a1D.liftShapeRight.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.OneDim.ParabolicEngine `M7a1D.liftCoordinate),
  (`M7a1D.parabolic_periodic_dirichlet_exists_unique.match_1_1,
    mkPrivateNameCore `SingularPerturbation.Framework.OneDim.ParabolicExistence `M7a1D.liouvillePull),
  (`M7Full.ParabolicC21PeriodicOn.fromUnit.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.Router.Catalog `M7Full.classicalChangeSpace),
  (`M7Full.ParabolicC21PeriodicOn.fromUnit.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.Router.Catalog `M7Full.inverseDeriv),
  (`M7Full.ParabolicC21PeriodicOn.toUnit.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.Router.Catalog `M7Full.classicalChangeSpace),
  (`M7Full.ParabolicC21PeriodicOn.toUnit.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.Router.Catalog `M7Full.forwardDeriv),
  (`M6a2D.screenedPoisson1D.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.greenA),
  (`M6a2D.screenedPoisson1D.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.greenB),
  (`M6a2D.screenedPoisson1D.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.greenDen),
  (`M6a2D.screenedPoisson1D.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.greenF),
  (`M6a2D.screenedPoisson1D.eq_1,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.greenG),
  (`M6a2D.separableStripParabolicSolve_abs_le,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.parRate),
  (`M6a2D.separable_strip_elliptic_linear_exists_unique,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.constantElliptic),
  (`M6a2D.separable_strip_parabolic_periodic_exists_unique,
    mkPrivateNameCore `SingularPerturbation.Framework.TwoDim.ExistenceContract `M6a2D.constantParabolic)]

private def closure (graph : NameMap (Array Name)) (start : Array Name) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut stack := start
  while let some m := stack.back? do
    stack := stack.pop
    if seen.contains m then continue
    let some children := graph.find? m | throwError "missing import information: {m}"
    seen := seen.insert m
    stack := stack ++ children
  return seen

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def validate : CommandElabM Unit := do
  let env ← getEnv
  let allowedAxioms := #[`propext, `Classical.choice, `Quot.sound]
  let mut graph : NameMap (Array Name) := {}
  for i in [:env.header.modules.size] do
    graph := graph.insert env.header.modules[i]!.module (env.header.moduleData[i]!.imports.map (·.module))
  let upstream ← closure graph #[`Mathlib]
  let some rootImports := graph.find? root | throwError "framework root not loaded"
  let direct := rootImports.filter (· != `Init)
  unless direct.size == production.size && production.all direct.contains do
    throwError "unexpected aggregate imports: {rootImports}"
  let targets := production.push root
  let family ← closure graph #[root]
  for m in family do
    unless targets.contains m || upstream.contains m do
      throwError "outside the pinned Mathlib and framework closure: {m}"
  let mut stats := 0
  let mut unique : NameSet := {}
  let mut publicCount := 0
  let mut duplicates := 0
  let mut observed : NameSet := {}
  let mut seenBaselineRefs : Array (Name × Name) := #[]
  for i in [:env.header.modules.size] do
    let m := env.header.modules[i]!.module
    unless targets.contains m do continue
    let d := env.header.moduleData[i]!
    let localClosed ← closure graph #[m]
    for dep in d.imports do
      unless dep.module == `Init || dep.module == `Mathlib || production.contains dep.module do
        throwError "unexpected direct framework import: {m} imports {dep.module}"
      IO.println s!"E\t{m}\t{dep.module}"
    let mut localPrivateRefs := 0
    let mut localPublic := 0
    for c in d.constants do
      let some idx := env.getModuleIdxFor? c.name | throwError "no module owner: {c.name}"
      let some canonical := env.checked.get.find? c.name | throwError "missing kernel entry: {c.name}"
      let owner := env.header.modules[idx.toNat]!.module
      unless targets.contains owner && c == canonical do
        throwError "serialized kernel declaration differs from canonical: {m}, {c.name}, {owner}"
      if idx.toNat != i then
        duplicates := duplicates + 1
        IO.println s!"D\t{m}\t{c.name}\t{owner}"
      if let .axiomInfo _ := c then throwError "new axiom declaration: {c.name}"
      if c.isUnsafe || c.isPartial then throwError "untrusted declaration: {c.name}"
      let axioms ← collectAxioms c.name
      unless axioms.all allowedAxioms.contains do throwError "unexpected axioms in {c.name}: {axioms}"
      for a in axioms do observed := observed.insert a
      stats := stats + 1
      unique := unique.insert c.name
      let isPublic := !isPrivateName c.name && !c.name.isInternalOrNum
      if isPublic then
        for n in c.type.getUsedConstants do
          let some refOwner := env.getModuleIdxFor? n | throwError "unowned type reference: {c.name} → {n}"
          let dep := env.header.modules[refOwner.toNat]!.module
          unless localClosed.contains dep do
            throwError "outside reference in public type: {c.name} → {n} ({dep})"
          if isPrivateName n then
            let pair := (c.name, n)
            if targets[15:].contains m || dep != m || !baselinePrivateTypeRefs.contains pair ||
                seenBaselineRefs.contains pair then
              throwError "unexpected private reference in public type: {c.name} → {n} ({dep})"
            seenBaselineRefs := seenBaselineRefs.push pair
            localPrivateRefs := localPrivateRefs + 1
            IO.println s!"P\t{m}\t{c.name}\t{n}\t{dep}"
        if idx.toNat == i then
          localPublic := localPublic + 1
          let ranges ← findDeclarationRangesCore? c.name
          let line := ranges.map (·.selectionRange.pos.line) |>.getD 0
          let axs := String.intercalate "," (allowedAxioms.toList.filter axioms.contains |>.map toString)
          IO.println s!"C\t{m}\t{c.name}\t{kind c}\t{line}\t{axs}"
    unless (m == root && d.constants.isEmpty) || (m != root && localPublic > 0) do
      throwError "unexpected module declaration counts: {m}"
    publicCount := publicCount + localPublic
    IO.println s!"M\t{m}\t{d.constants.size}\t{localPublic}\t{localPrivateRefs}"
  unless seenBaselineRefs.size == baselinePrivateTypeRefs.size &&
      baselinePrivateTypeRefs.all seenBaselineRefs.contains do
    throwError "frozen baseline private-reference set differs: {seenBaselineRefs}"
  let uniqueCount := unique.toList.length
  unless stats == uniqueCount + duplicates do throwError "inconsistent declaration counts"
  unless allowedAxioms.all observed.contains do throwError "expected standard axiom union not observed"
  IO.println s!"PASS\t{targets.size} modules\t{stats} serialized entries\t{uniqueCount} unique names\t{duplicates} exact duplicate entries\t{publicCount} indexed public names"
  IO.println "Axioms: propext, Classical.choice, Quot.sound"
  IO.println "Import closure: framework and the transitive closure of pinned Mathlib only."
  IO.println s!"Private type references: {seenBaselineRefs.size} exact inherited same-module baseline pairs; 0 new."
  IO.println s!"Private type references in the strict scope: 0 across {targets[15:].size} modules (including the aggregate)."

set_option maxHeartbeats 0 in
run_cmd validate

end FrameworkAudit
