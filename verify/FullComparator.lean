/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Lean
import SteinGate.Bootstrap.L2Limit
import SteinGate.BrownianMotion.BoundedCoveringNumber
import SteinGate.Caratheodory.LinearSystems
import SteinGate.Caratheodory.MaximalSolution
import SteinGate.Caratheodory.SolutionMapContinuity
import SteinGate.Chaining.SltDudley
import SteinGate.Chaining.SltTDudley
import SteinGate.Coupling.ChazottesCouplingBound
import SteinGate.Coupling.CountableDependence
import SteinGate.Coupling.FoellmerBaseObstruction
import SteinGate.Coupling.FoellmerClipLimit
import SteinGate.Coupling.FoellmerDirectEstimate
import SteinGate.Coupling.FoellmerProductIndependent
import SteinGate.Coupling.FoellmerRestrict
import SteinGate.CvM.AnovaCondExp
import SteinGate.CvM.BivariateIndependenceCvMClipExpectation
import SteinGate.CvM.BivariateIndependenceCvMDropMoments
import SteinGate.CvM.BivariateIndependenceCvMKernel
import SteinGate.CvM.BivariateIndependenceCvMNull
import SteinGate.CvM.BivariateIndependenceCvMRankInvariance
import SteinGate.CvM.BivariateIndependenceCvMSandwichStatistic
import SteinGate.CvM.ChangePointCvM
import SteinGate.CvM.ChebyshevMultiResolution
import SteinGate.CvM.ConditionalIndependenceCvM
import SteinGate.CvM.CopulaGoodnessOfFitCvM
import SteinGate.CvM.CvMAmbientEigenvector
import SteinGate.CvM.CvMBernsteinNondegeneracy
import SteinGate.CvM.CvMChainingAllCornersTail
import SteinGate.CvM.CvMChainingSeriesConvergence
import SteinGate.CvM.CvMChainingSignFlip
import SteinGate.CvM.CvMChainingTelescopedTailInstance
import SteinGate.CvM.CvMChainingWidenedSumLimit
import SteinGate.CvM.CvMContinuumSupMeasurability
import SteinGate.CvM.CvMCornerCdfGridLipschitz
import SteinGate.CvM.CvMCornerRoundConsistencySymm
import SteinGate.CvM.CvMEigenTensorEvenD
import SteinGate.CvM.CvMEvenMixedGalerkin
import SteinGate.CvM.CvMFubiniLift
import SteinGate.CvM.CvMGalerkinD2K3Certificate
import SteinGate.CvM.CvMGalerkinExactMatrix
import SteinGate.CvM.CvMGalerkinNumericalThreshold
import SteinGate.CvM.CvMGalerkinPracticalCertificate
import SteinGate.CvM.CvMIndexCompactification
import SteinGate.CvM.CvMKLJointGaussianFinal
import SteinGate.CvM.CvMKLNormLaw
import SteinGate.CvM.CvMKLSummability
import SteinGate.CvM.CvMMixingJointCLT
import SteinGate.CvM.CvMOssianderMultiLevel
import SteinGate.CvM.CvMPostHocKL
import SteinGate.CvM.CvMPowerDimension
import SteinGate.CvM.CvMQuantileGridNotLipschitz
import SteinGate.CvM.CvMRatCvMIndexExhaustion
import SteinGate.CvM.CvMRationalApproxUnconstrained
import SteinGate.CvM.CvMSectorEigenbasisCompletion
import SteinGate.CvM.CvMSecularCopyMultiplicity
import SteinGate.CvM.CvMTensorGramGeneralD
import SteinGate.CvM.CvMTraceDiagonal
import SteinGate.CvM.CvMUniformResidualTendsto
import SteinGate.CvM.CvMVCDimension
import SteinGate.CvM.D1RegressionTheorem
import SteinGate.CvM.GeneralDCvMNullMeanAndOmnibus
import SteinGate.CvM.GridSandwich2D
import SteinGate.CvM.IsotropyCvM
import SteinGate.CvM.KBlockCgfChaining
import SteinGate.CvM.KSampleCvM
import SteinGate.CvM.LagWeightedCvM
import SteinGate.CvM.MultivariateFieldIndependenceCvM
import SteinGate.CvM.OrbitBlockingCommutation
import SteinGate.CvM.PitPower
import SteinGate.CvM.PointProcessIntensityCvM
import SteinGate.CvM.PoissonPointProcessRestrictFull
import SteinGate.CvM.RemainderNegligibility
import SteinGate.CvM.SpatialCvMFamilyClosedForms
import SteinGate.CvM.StatisticalTestExistenceAndExtensions
import SteinGate.CvM.SpatialIndependenceCvMSandwich
import SteinGate.CvM.SpatialTightnessAssembly
import SteinGate.CvM.SurfaceIPWCvM
import SteinGate.CvM.SurfaceScan
import SteinGate.EmpiricalProcess.MixingGC
import SteinGate.GineNickl.GineNicklBracketCountingBound
import SteinGate.GineNickl.GineNicklFirstTermExplicitConstant
import SteinGate.GineNickl.GineNicklFourthTermNestedCell
import SteinGate.GineNickl.GineNicklMaximalTailCountingBound
import SteinGate.GineNickl.GineNicklRemainingTermsExpectation
import SteinGate.GineNickl.GineNicklSecondTermOuterProbLimit
import SteinGate.GineNickl.GineNicklTermSummation
import SteinGate.GineNickl.GineNicklThirdTermNestedCell
import SteinGate.GineNickl.OssianderMultiLevelInstance
import SteinGate.GineNickl.Symmetrization
import SteinGate.Lattice.LatticeZd
import SteinGate.Lattice.OccupancyThinned
import SteinGate.Lattice.Variance
import SteinGate.LeeYang.LeeYang2DCylinderRoucheFree
import SteinGate.LeeYang.LeeYang2DTorusArcDisplacement
import SteinGate.LeeYang.LeeYang2DTorusArcNonvanishing
import SteinGate.LeeYang.LeeYang2DTorusRoucheFree
import SteinGate.LeeYang.LeeYangArcCyclicThreshold
import SteinGate.LeeYang.LeeYangDominanceClosed
import SteinGate.LeeYang.LeeYangFixedEndBothExamples
import SteinGate.LeeYang.LeeYangFixedEndBothLastCrossing
import SteinGate.LeeYang.LeeYangFixedEndCoverLarge
import SteinGate.LeeYang.LeeYangFixedEndInvariantBoxes
import SteinGate.LeeYang.LeeYangFixedEndInvariantM2Boxes
import SteinGate.LeeYang.LeeYangFixedEndInvariantScaledBoxes
import SteinGate.LeeYang.LeeYangFixedEndLeftThreshold
import SteinGate.LeeYang.LeeYangFixedEndLimitUnconditional
import SteinGate.MassartDudley.EfronSteinBoundedDifference
import SteinGate.MassartDudley.MassartIabIntegrability
import SteinGate.MassartDudley.MassartLemma140
import SteinGate.MassartDudley.MassartTheorem1
import SteinGate.MassartDudley.VolumeOfHittingRegion
import SteinGate.Numerics.D2CDFBracketNumbers
import SteinGate.Numerics.D2CellMassCertificate
import SteinGate.Numerics.ExactConvolutionCRTFixture
import SteinGate.Numerics.FastFoldedConvolutionFixtures
import SteinGate.Numerics.FoldMonotone
import SteinGate.Numerics.Radix2NTTFixtures
import SteinGate.Numerics.RationalCongruence
import SteinGate.Numerics.RationalSqrtBound
import SteinGate.RioMixingCovariance.IidInstanceZ2
import SteinGate.RioMixingCovariance.KaracsonyInfill
import SteinGate.RioMixingCovariance.LatticeExpDecayMixing
import SteinGate.RioMixingCovariance.RioCovariance
import SteinGate.RioMixingCovariance.TrivialContraction
import SteinGate.Spatial.ApproximateGroupRandomization
import SteinGate.Spatial.BlockPermutationCyclicCalibration
import SteinGate.Spatial.BlockPermutationSizeControl
import SteinGate.Spatial.BlockPermutationTieRobust
import SteinGate.Spatial.Chaining.WeakConvergence
import SteinGate.Spatial.IndependenceOfComponents
import SteinGate.Spatial.NearestNeighbourIndependence
import SteinGate.Spatial.RandomizationCouplingTransfer
import SteinGate.Spatial.SteinAsymptoticEquivalence
import SteinGate.Spatial.ThreeDShiftAtomless
import SteinGate.Spatial.ToroidalShiftBootstrapMain
import SteinGate.YangMills.Reflection.SlabEdge
import SteinGate.YangMills.Reflection.WilsonSlab
import SteinGate.YangMills.Reflection.Z2
import SteinGate.YangMills.Reflection.ZN
import SteinGate.YangMills.SUMeasure
import SteinGate.YangMills.Transfer.FiniteGap

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modNames := env.allImportedModuleNames
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbiddenShort : Array String := #[
    "Nat", "Int", "Real", "Rat", "Bool", "Prop", "True", "False",
    "Eq", "Ne", "LE", "LT", "HAdd", "HMul", "HSub", "HDiv",
    "FermatLastTheorem", "RiemannHypothesis", "FourColorTheorem"
  ]
  let mut modCount := 0
  for m in modNames do
    if m.getRoot == `SteinGate then
      modCount := modCount + 1
  let mut totalConsts := 0
  let mut thmCount := 0
  let mut defCount := 0
  let mut axiomDecls : Array (Name × Name) := #[]
  let mut opaqueDecls : Array (Name × Name) := #[]
  let mut unsafeDecls : Array (Name × Name) := #[]
  let mut badAxioms : Array (Name × Name × Array Name) := #[]
  let mut shadows : Array (Name × Name) := #[]
  let mut thmsByMod : NameMap Nat := {}
  let mut defsByMod : NameMap Nat := {}
  for (name, cinfo) in env.constants.toList do
    if name.isInternal || isAuxRecursor env name then
      continue
    let some idx := env.getModuleIdxFor? name | continue
    let some modName := modNames[idx.toNat]? | continue
    if modName.getRoot != `SteinGate then
      continue
    totalConsts := totalConsts + 1
    if cinfo.isUnsafe then
      unsafeDecls := unsafeDecls.push (modName, name)
    match cinfo with
    | .axiomInfo _ => axiomDecls := axiomDecls.push (modName, name)
    | .opaqueInfo _ => opaqueDecls := opaqueDecls.push (modName, name)
    | .thmInfo _ =>
      thmCount := thmCount + 1
      thmsByMod := thmsByMod.insert modName ((thmsByMod.find? modName |>.getD 0) + 1)
    | .defnInfo _ =>
      defCount := defCount + 1
      defsByMod := defsByMod.insert modName ((defsByMod.find? modName |>.getD 0) + 1)
    | _ => pure ()
    let short := match name with | .str _ s => s | _ => ""
    if forbiddenShort.contains short then
      shadows := shadows.push (modName, name)
    let axs ← Lean.collectAxioms name
    let extra := axs.filter (fun ax => !allowed.contains ax)
    if !extra.isEmpty then
      badAxioms := badAxioms.push (modName, name, extra)
  let mut zeroThmMods : Array Name := #[]
  for m in modNames do
    if m.getRoot == `SteinGate then
      if (thmsByMod.find? m |>.getD 0) == 0 then
        zeroThmMods := zeroThmMods.push m
  IO.println s!"SteinGate modules loaded: {modCount}"
  IO.println s!"Non-internal constants audited: {totalConsts} (thms={thmCount}, defs={defCount})"
  IO.println s!"Custom axioms: {axiomDecls.size}, Opaques: {opaqueDecls.size}, Unsafe: {unsafeDecls.size}"
  IO.println s!"Non-standard axiom uses: {badAxioms.size}, Shadowed short names: {shadows.size}"
  IO.println s!"Zero-theorem modules: {zeroThmMods.size}"
  for (m, n) in axiomDecls.extract 0 20 do IO.println s!"  AXIOM: {m} :: {n}"
  for (m, n) in opaqueDecls.extract 0 20 do IO.println s!"  OPAQUE: {m} :: {n}"
  for (m, n) in unsafeDecls.extract 0 20 do IO.println s!"  UNSAFE: {m} :: {n}"
  for (m, n, xs) in badAxioms.extract 0 20 do IO.println s!"  BAD_AXIOM: {m} :: {n} uses {xs}"
  for (m, n) in shadows.extract 0 20 do IO.println s!"  SHADOW: {m} :: {n}"
  for m in zeroThmMods do IO.println s!"  ZERO_THM_MOD: {m}"
  if !axiomDecls.isEmpty || !opaqueDecls.isEmpty || !unsafeDecls.isEmpty || !badAxioms.isEmpty then
    throwError "FullComparator detected forbidden axioms/opaques/unsafe declarations."
