import SteinGate.Caratheodory.AbsolutelyContinuous
import SteinGate.Caratheodory.CaratheodoryConditions
import SteinGate.Caratheodory.GeneralizedPicard
import SteinGate.Caratheodory.LinearSystems
import SteinGate.Caratheodory.MaximalSolution
import SteinGate.Caratheodory.SolutionMapContinuity
import SteinGate.Caratheodory.UniquenessGronwall
import SteinGate.Coupling.CountableDependence
import SteinGate.CvM.BivariateIndependenceCvM
import SteinGate.CvM.BivariateIndependenceCvMBounded
import SteinGate.CvM.BivariateIndependenceCvMEfronStein
import SteinGate.CvM.BivariateIndependenceCvMGridMaximal
import SteinGate.CvM.BivariateIndependenceCvMCovariance
import SteinGate.CvM.BivariateIndependenceCvMTightness
import SteinGate.CvM.BivariateIndependenceCvMTransport
import SteinGate.CvM.BivariateIndependenceCvMKernel
import SteinGate.CvM.BivariateIndependenceCvMDiscrepancy
import SteinGate.CvM.BivariateIndependenceCvMPopulation
import SteinGate.CvM.BivariateIndependenceCvMRemainders
import SteinGate.CvM.BivariateIndependenceCvMClipExpectation
import SteinGate.CvM.BivariateIndependenceCvMTier2
import SteinGate.CvM.AnovaVariance
import SteinGate.CvM.AnovaCondExp
import SteinGate.CvM.AnovaRates
import SteinGate.CvM.BivariateIndependenceCvMNull
import SteinGate.CvM.BivariateIndependenceCvMOrderGrid
import SteinGate.CvM.BivariateIndependenceCvMProcess
import SteinGate.CvM.BivariateIndependenceCvMRankInvariance
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.CvMConsistencyFull
import SteinGate.CvM.CvMCovOperatorCompact
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.CvMEvenIndexSecular
import SteinGate.CvM.CvMKLEnumeration
import SteinGate.CvM.CvMCovOperatorSelfAdjoint
import SteinGate.CvM.CvMCovOperatorPositive
import SteinGate.CvM.CvMLimitHatLpMeasurable
import SteinGate.CvM.CvMKLParseval
import SteinGate.CvM.CvMGalerkinCriticalValue
import SteinGate.CvM.CvMCombinedGrid
import SteinGate.CvM.CvMPowerDimension
import SteinGate.CvM.CvMEvenMixedGalerkin
import SteinGate.CvM.CvMGalerkinD2Certificate
import SteinGate.CvM.CvMKLIndependence
import SteinGate.CvM.CvMKLNormLaw
import SteinGate.CvM.CvMKLSummabilityFull
import SteinGate.CvM.CvMLocalPower
import SteinGate.CvM.CvMOuterTailConvergence
import SteinGate.CvM.CvMOuterWeakConvergence
import SteinGate.CvM.CvMQuadraticLimit
import SteinGate.CvM.CvMRadonPushforwardLinfty
import SteinGate.CvM.CvMSpectralIdentification
import SteinGate.CvM.D1RegressionTheorem
import SteinGate.CvM.D2ZimmermanFullRegressionTheorem
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGaussianLimitAllCorners
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.CvM.GeneralDCvMTest
import SteinGate.CvM.TwoSampleCvM
import SteinGate.CvM.KSampleCvM
import SteinGate.CvM.IsotropyCvM
import SteinGate.CvM.PointProcessIntensityCvM
import SteinGate.CvM.CopulaGoodnessOfFitCvM
import SteinGate.CvM.ChangePointCvM
import SteinGate.CvM.ConditionalIndependenceCvM
import SteinGate.CvM.PitCalibrationCvM
import SteinGate.CvM.PitQuantile
import SteinGate.CvM.SurfaceMeasure
import SteinGate.CvM.SurfaceCvM
import SteinGate.CvM.SurfacePermutation
import SteinGate.CvM.SurfaceScan
import SteinGate.CvM.SurfaceCoverIPW
import SteinGate.CvM.SurfaceIPWCvM
import SteinGate.CvM.PitNullLaw
import SteinGate.CvM.PitNullLimit
import SteinGate.CvM.PitSize
import SteinGate.CvM.PitPower
import SteinGate.EmpiricalProcess.Entropy
import SteinGate.Chaining.BoundedDifferenceConcentration
import SteinGate.CvM.BivariateIndependenceCvMMean
import SteinGate.GineNickl.GineNicklIIDSample
import SteinGate.GineNickl.OttavianiLevy
import SteinGate.Lattice.BerryEsseen
import SteinGate.Lattice.BlockingCLT
import SteinGate.Lattice.BoundedFunctoriality
import SteinGate.Lattice.CovarianceBound
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.Frechet
import SteinGate.Lattice.Integrability
import SteinGate.Lattice.KunschDecay
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.LatticeRate
import SteinGate.Lattice.LatticeZd
import SteinGate.Lattice.LocalisedBlocking
import SteinGate.Lattice.LeeYang
import SteinGate.Lattice.LeeYangCubic
import SteinGate.Lattice.LeeYangIID
import SteinGate.Lattice.LeeYangPairs
import SteinGate.Lattice.LeeYangPairsCubic
import SteinGate.Lattice.LeeYangRecentered
import SteinGate.MassartDudley.MassartTheorem1
import SteinGate.RioMixingCovariance.IidInstanceZ2
import SteinGate.RioMixingCovariance.KaracsonyInfill
import SteinGate.RioMixingCovariance.RioCovariance
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.OccupancyThinned
import SteinGate.Lattice.RadialIntegral
import SteinGate.Lattice.SteinCharacterization
import SteinGate.Lattice.SteinLimit
import SteinGate.Lattice.Variance
import SteinGate.LeeYang.LeeYang1DCycle
import SteinGate.LeeYang.LeeYang2DCylinderRoucheFree
import SteinGate.LeeYang.LeeYang2DTorus
import SteinGate.LeeYang.LeeYang2DTorusArcCondition
import SteinGate.LeeYang.LeeYang2DTorusArcContinuity
import SteinGate.LeeYang.LeeYangRouche
import SteinGate.LeeYang.LeeYang2DTorusRoucheFree
import SteinGate.LeeYang.LeeYangArcCondition
import SteinGate.LeeYang.LeeYangArcConditionGeneralized
import SteinGate.LeeYang.LeeYangArcCyclicThreshold
import SteinGate.LeeYang.LeeYangCircle
import SteinGate.LeeYang.LeeYangIsing
import SteinGate.LeeYang.LeeYangMixedCubic
import SteinGate.Spatial.CrossFactorAvgPolynomial
import SteinGate.Spatial.GeneralNDegreeLemma
import SteinGate.Spatial.GeneralNHAtomlessWiring
import SteinGate.Spatial.GeneralNMvNullity
import SteinGate.Spatial.GeneralNSliceDegreeLemma
import SteinGate.Spatial.GeneralNTwoShiftAtomNull
import SteinGate.Spatial.GeneralNTwoShiftHAtomlessWiring
import SteinGate.Spatial.GenericGroupRankUniformity
import SteinGate.Spatial.IndependenceOfComponents
import SteinGate.Spatial.NearestNeighbourIndependence
import SteinGate.MassartMartingale.MassartOccupancy
import SteinGate.MassartMartingale.MassartIndicatorMartingale
import SteinGate.MassartMartingale.MassartJointBox
import SteinGate.MassartMartingale.MassartAtom
import SteinGate.MassartMartingale.MassartProcess
import SteinGate.MassartMartingale.MassartMartingaleStep
import SteinGate.MassartMartingale.MassartDoob
import SteinGate.MassartMartingale.MassartOptimization
import SteinGate.MassartMartingale.MassartPinsker
import SteinGate.MassartMartingale.MassartQuasiconvex
import SteinGate.MassartMartingale.MassartCounting
import SteinGate.MassartMartingale.MassartMinimax
import SteinGate.MassartMartingale.MassartDKW
import SteinGate.Spatial.MvPolynomialMeasureZero
import SteinGate.Spatial.PairFactorAvgPolynomial
import SteinGate.Spatial.ToroidalShiftBootstrap
import SteinGate.Spatial.ToroidalShiftBootstrapMain
import SteinGate.LeeYang.LeeYangFixedEndCoverAll
import SteinGate.LeeYang.LeeYangDominanceClosed
import SteinGate.LeeYang.LeeYang2DTorusArcParity
import SteinGate.LeeYang.LeeYang2DTorusArcDisplacement
import SteinGate.LeeYang.LeeYang2DTorusArcNonvanishing
import SteinGate.CvM.CvMGalerkinD2K3Certificate
import SteinGate.CvM.CvMTraceDiagonal
import SteinGate.CvM.CvMSecularCompleteness
import SteinGate.CvM.CvMSecularCopyMultiplicity
import SteinGate.CvM.CvMSecularL2Lift
import SteinGate.CvM.CvMBernsteinNondegeneracy
import SteinGate.Coupling.FoellmerResolvent
import SteinGate.Coupling.FoellmerBaseObstruction
import SteinGate.Coupling.FoellmerClippedIteration
import SteinGate.Coupling.FoellmerTsumExchange
import SteinGate.Coupling.FoellmerOscWeighted
import SteinGate.Coupling.FoellmerClipLimit
import SteinGate.Coupling.FoellmerRestrict
import SteinGate.Coupling.FoellmerDirectEstimate
import SteinGate.CvM.BivariateIndependenceCvMGridBridge
import SteinGate.CvM.BivariateIndependenceCvMTail
import SteinGate.CvM.BivariateIndependenceCvMGridCornerTail
import SteinGate.CvM.BivariateIndependenceCvMSandwichStatistic
import SteinGate.CvM.ChebyshevChainingBudget
import SteinGate.CvM.SpatialTightnessAssembly
import SteinGate.CvM.SpatialIndependenceStatistic
import SteinGate.CvM.SpatialLimitLaw
import SteinGate.CvM.SpatialWindowCLT
import SteinGate.CvM.SpatialMeshOscillation
import SteinGate.Spatial.GenericGroupRandomizationTest
import SteinGate.CvM.CopulaIntensityTests
import SteinGate.CvM.KSamplePermutationTest
import SteinGate.CvM.StationarityRandomizationTest
import SteinGate.CvM.SurfacePermutationTest
import SteinGate.CvM.ConditionalIndependencePermutationTest
import SteinGate.CvM.TwoSamplePermutationTest
import SteinGate.CvM.CvMTensorEvenSpectrum
import SteinGate.Coupling.FoellmerTilt
import SteinGate.CvM.SpatialIndependenceCvMSandwich
import SteinGate.LeeYang.LeeYangFixedEndCylinder
import SteinGate.LeeYang.LeeYangFixedEndUniformDominance
import SteinGate.LeeYang.LeeYangFixedEndKInequality
import SteinGate.LeeYang.LeeYangFixedEndExceptionalPoint
import SteinGate.LeeYang.LeeYangFixedEndLocalIndependent
import SteinGate.LeeYang.LeeYangFixedEndInvariantCore
import SteinGate.LeeYang.LeeYangFixedEndInvariantCert
import SteinGate.LeeYang.LeeYangFixedEndInvariantInterval
import SteinGate.LeeYang.LeeYangFixedEndInvariantChecker
import SteinGate.LeeYang.LeeYangFixedEndInvariantBoxes
import SteinGate.LeeYang.LeeYangFixedEndLastCrossing
import SteinGate.LeeYang.LeeYangFixedEndCriterion
import SteinGate.LeeYang.LeeYangFixedEndCriterionThresholds
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFactsExceptional
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFactsAnalytic
import SteinGate.LeeYang.LeeYangFixedEndTwoModeFamilyWitness
import SteinGate.LeeYang.LeeYangFixedEndBothChecker
import SteinGate.LeeYang.LeeYangFixedEndBothExamples
import SteinGate.LeeYang.LeeYangFixedEndBothCoverAll
import SteinGate.LeeYang.LeeYangFixedEndBothFinal
import SteinGate.LeeYang.LeeYangFixedEndBothThreshold
import SteinGate.LeeYang.LeeYangFixedEndBothLastCrossing
import SteinGate.LeeYang.LeeYangFixedEndLeftThreshold
import SteinGate.LeeYang.LeeYangFixedEndLimitUnconditional
import SteinGate.CvM.CvMCellIntegralCovAssembly
import SteinGate.CvM.CvMEvenBlockIdentification
import SteinGate.CvM.CvMSineSpanReduction
import SteinGate.CvM.CvMSineBasisDensity
import SteinGate.CvM.CvMAmbientEigenvector
import SteinGate.CvM.CvMTensorGramGeneralD
import SteinGate.CvM.CvMTestIntegrable
import SteinGate.CvM.GeneralDCvMMixingTraceClass
import SteinGate.Numerics.WeightedChiSquareHistogram
import SteinGate.Numerics.D2Charpoly
import SteinGate.Numerics.D2CharpolyLift
import SteinGate.Numerics.D2EigenvalueBrackets
import SteinGate.Numerics.ExpRationalBound
import SteinGate.Numerics.D2CellMassAnalytic
import SteinGate.Numerics.D2CellMassCertificate12
import SteinGate.Numerics.FoldMonotone
import SteinGate.Numerics.FoldMonotoneReal
import SteinGate.Numerics.D2Convolution
import SteinGate.Numerics.GaussianTailEnclosure
import SteinGate.Numerics.GaussianTailPiecewise
import SteinGate.Numerics.GaussianTailFixedScale
import SteinGate.Numerics.GaussianTailCDF
import SteinGate.Numerics.D2CDFTable0
import SteinGate.Numerics.GaussianTailCDFSound
import SteinGate.Numerics.GaussianTailCell
import SteinGate.Numerics.D2CDFCertificate
import SteinGate.Numerics.D2CDFBracketNumbers
import SteinGate.Numerics.GaussianTailNonstrict
-- Full-repository unreached leaves (bringing AxiomAudit.lean coverage to all 886 modules)
import SteinGate.Bootstrap.L2Limit
import SteinGate.BrownianMotion.BoundedCoveringNumber
import SteinGate.Chaining.SltDudley
import SteinGate.Chaining.SltTDudley
import SteinGate.Coupling.ChazottesCouplingBound
import SteinGate.Coupling.FoellmerProductIndependent
import SteinGate.CvM.BivariateIndependenceCvMDropMoments
import SteinGate.CvM.ChebyshevMultiResolution
import SteinGate.CvM.CvMChainingAllCornersTail
import SteinGate.CvM.CvMChainingSeriesConvergence
import SteinGate.CvM.CvMChainingSignFlip
import SteinGate.CvM.CvMChainingTelescopedTailInstance
import SteinGate.CvM.CvMChainingWidenedSumLimit
import SteinGate.CvM.CvMContinuumSupMeasurability
import SteinGate.CvM.CvMCornerCdfGridLipschitz
import SteinGate.CvM.CvMCornerRoundConsistencySymm
import SteinGate.CvM.CvMEigenTensorEvenD
import SteinGate.CvM.CvMFubiniLift
import SteinGate.CvM.CvMGalerkinExactMatrix
import SteinGate.CvM.CvMGalerkinNumericalThreshold
import SteinGate.CvM.CvMGalerkinPracticalCertificate
import SteinGate.CvM.CvMIndexCompactification
import SteinGate.CvM.CvMKLJointGaussianFinal
import SteinGate.CvM.CvMKLSummability
import SteinGate.CvM.CvMMixingJointCLT
import SteinGate.CvM.CvMOssianderMultiLevel
import SteinGate.CvM.CvMPostHocKL
import SteinGate.CvM.CvMQuantileGridNotLipschitz
import SteinGate.CvM.CvMRatCvMIndexExhaustion
import SteinGate.CvM.CvMRationalApproxUnconstrained
import SteinGate.CvM.CvMSectorEigenbasisCompletion
import SteinGate.CvM.CvMUniformResidualTendsto
import SteinGate.CvM.CvMVCDimension
import SteinGate.CvM.GeneralDCvMProductFormula
import SteinGate.CvM.GeneralDCvMNullMeanAndOmnibus
import SteinGate.CvM.GridSandwich2D
import SteinGate.CvM.KBlockCgfChaining
import SteinGate.CvM.LagWeightedCvM
import SteinGate.CvM.MultivariateFieldIndependenceCvM
import SteinGate.CvM.OrbitBlockingCommutation
import SteinGate.CvM.PoissonPointProcessRestrictFull
import SteinGate.CvM.RemainderNegligibility
import SteinGate.CvM.SpatialCvMFamilyClosedForms
import SteinGate.CvM.StatisticalTestExistenceAndExtensions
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
import SteinGate.LeeYang.LeeYangFixedEndCoverLarge
import SteinGate.LeeYang.LeeYangFixedEndInvariantM2Boxes
import SteinGate.LeeYang.LeeYangFixedEndInvariantScaledBoxes
import SteinGate.MassartDudley.EfronSteinBoundedDifference
import SteinGate.MassartDudley.MassartIabIntegrability
import SteinGate.MassartDudley.MassartLemma140
import SteinGate.MassartDudley.VolumeOfHittingRegion
import SteinGate.Numerics.D2CellMassCertificate
import SteinGate.Numerics.ExactConvolutionCRTFixture
import SteinGate.Numerics.FastFoldedConvolutionFixtures
import SteinGate.Numerics.Radix2NTTFixtures
import SteinGate.Numerics.RationalCongruence
import SteinGate.Numerics.RationalSqrtBound
import SteinGate.RioMixingCovariance.LatticeExpDecayMixing
import SteinGate.RioMixingCovariance.TrivialContraction
import SteinGate.Spatial.ApproximateGroupRandomization
import SteinGate.Spatial.BlockPermutationCyclicCalibration
import SteinGate.Spatial.BlockPermutationSizeControl
import SteinGate.Spatial.BlockPermutationTieRobust
import SteinGate.Spatial.Chaining.WeakConvergence
import SteinGate.Spatial.RandomizationCouplingTransfer
import SteinGate.Spatial.SteinAsymptoticEquivalence
import SteinGate.Spatial.ThreeDShiftAtomless
import SteinGate.YangMills.Reflection.SlabEdge
import SteinGate.YangMills.Reflection.WilsonSlab
import SteinGate.YangMills.Reflection.Z2
import SteinGate.YangMills.Reflection.ZN
import SteinGate.YangMills.SUMeasure
import SteinGate.YangMills.Transfer.FiniteGap

/-! Axiom audit for the SteinGate preprint series.
Run from the repository root: `lake env lean verify/AxiomAudit.lean`.
Every headline declaration must print only `propext`, `Classical.choice`, `Quot.sound`.
The scripts/verify.sh wrapper fails on `sorryAx` or any other axiom. -/
open SteinGate
open MeasureTheory ProbabilityTheory

-- paper 01
#print axioms charFun_sub_gaussian_le_cubic
-- paper 01
#print axioms charFun_sub_gaussian_le_cubic_symm
-- paper 01
#print axioms latticeInversion
-- paper 02
#print axioms leeYang_charFun_magnitude_le
-- paper 02
#print axioms leeYang_sharp_rate_bound
-- paper 02
#print axioms leeYang_lclt_pointwise_drift_le
-- paper 02
#print axioms norm_bernoulliFactor_sub_gaussFactor_le
-- paper 02
#print axioms iidOccupancy_sharp_lclt
-- paper 03
#print axioms eq_gaussianReal_of_stein_identity
-- paper 03
#print axioms dawson_integral_le_min
-- paper 03
#print axioms norm_charFun_sub_gaussian_le_min
-- paper 03
#print axioms tendsto_gaussian_of_steinDefect
-- paper 03
#print axioms tendsto_gaussian_of_steinDefect_uniform
-- paper 03
#print axioms stein_blocking_identity
-- paper 03
#print axioms norm_one_sub_exp_neg_I_mul_sub_le
-- paper 03
#print axioms norm_steinDefect_map_le
-- paper 03
#print axioms tendsto_gaussian_of_blocking_no_moment
-- paper 03
#print axioms tendsto_gaussian_of_blocking
-- paper 04
#print axioms integral_abs_one_sub_le_sqrt
-- paper 04
#print axioms cubic_tail_opt
-- paper 04
#print axioms latticeMass_sub_gaussianDensity_le_blocking
-- paper 04
#print axioms latticeMass_sub_gaussianDensity_le_blocking_sigma
-- paper 04
#print axioms honestRate_tendsto_zero
-- paper 04
#print axioms honest_rate_exponents
-- paper 05
#print axioms card_ball_le
-- paper 05
#print axioms card_sphere_le
-- paper 05
#print axioms tendsto_gaussian_of_lattice_mixing
-- paper 05
#print axioms theta_d_threshold
-- paper 05
#print axioms zd_blocking_expDecay_radius
-- paper 05
#print axioms bounded_finite_range_clt
-- paper 06
#print axioms OccupancyMask
-- paper 06
#print axioms occupancyThinnedSum_eq
-- paper 06
#print axioms blockingCLT_occupancyThinned_transfer
-- paper 07
#print axioms abs_indicatorCov_le_quarter
-- paper 07
#print axioms integrableOn_rpow_mul_log_iff
-- paper 07
#print axioms theorem1_gamma_integrable
-- paper 07
#print axioms alphaMixCoef_le_quarter
-- paper 07
#print axioms abs_cov_le_four_mul_alphaMixCoef
-- paper 07
#print axioms norm_complex_cov_le_of_alphaMixCoef
-- paper 07
#print axioms alpha_of_expDecay
-- paper 07
#print axioms expDecay_covEnvelope_summable
-- paper 07
#print axioms infillCLT_iid
-- paper 08
#print axioms levy_maximal_inequality
-- paper 08
#print axioms levy_maximal_inequality_two_sided
-- paper 08
#print axioms donsker_of_bracketingEntropy
-- paper 08
#print axioms glivenkoCantelli_of_bracketing
-- paper 09
#print axioms sum_all_eq_sum_even_add_sum_odd
-- paper 09
#print axioms card_even_corners
-- paper 09
#print axioms zimmermanAvg_eq_avg_chiuLiu
-- paper 09
#print axioms omegaBarSqD_computing_formula
-- paper 09
#print axioms cvmAtCorner_c0_computing_formula
-- paper 09
#print axioms sum_max_eq_sum_odd_mul
-- paper 09
#print axioms omegaBarSqD_eq_zimmerman_eq3
-- two-sample CvM (candidate)
#print axioms twoSampleCvmAtCorner_nonneg
#print axioms twoSampleCvmAtCorner_comm
#print axioms twoSampleCvmAtCorner_self
#print axioms omegaBarSqDTwoSample_nonneg
#print axioms omegaBarSqDTwoSample_self
#print axioms omegaBarSqDTwoSample_comm
-- k-sample CvM (candidate)
#print axioms kSampleEdfMean_perm
#print axioms kSampleCvmAtCorner_nonneg
#print axioms kSampleCvmAtCorner_const
#print axioms kSampleCvmAtCorner_perm
#print axioms omegaBarSqDKSample_nonneg
#print axioms omegaBarSqDKSample_const
#print axioms omegaBarSqDKSample_perm
-- isotropy/stationarity CvM (candidate)
#print axioms stationarityCvmAtCorner_nonneg
#print axioms omegaBarSqDStationarity_nonneg
#print axioms stationarityCvmAtCorner_empty
#print axioms omegaBarSqDStationarity_empty
#print axioms stationarityCvmAtCorner_singleton_zero
#print axioms omegaBarSqDStationarity_singleton_zero
-- point-process intensity CvM (candidate)
#print axioms intensityCvmAtCorner_nonneg
#print axioms omegaBarSqDIntensity_nonneg
#print axioms pitPointSample_id
#print axioms intensityCvmAtCorner_id
#print axioms omegaBarSqDIntensity_id
-- copula goodness-of-fit CvM (candidate)
#print axioms copulaCvmAtCorner_nonneg
#print axioms copulaCvm_nonneg
#print axioms omegaBarSqDCopula_nonneg
#print axioms copulaCvmAtCorner_cornerCdf
#print axioms copulaCvm_zero
-- change-point CvM (candidate)
#print axioms changePointCvmAtCorner_nonneg
#print axioms omegaBarSqDChangePoint_nonneg
#print axioms changePointCvmAtCorner_swap
#print axioms changePointCvmAtCorner_zero_split
-- conditional-independence CvM (candidate)
#print axioms conditionalBkrStat_nonneg
#print axioms conditionalBkrStat_congr
#print axioms conditionalBkrStat_unit
#print axioms conditionalBkrStat_le_card_mul_one_div_sixteen
#print axioms conditionalBkrStat_const_strata
#print axioms conditionalBkrStat_eq_zero_of_product_ranks
-- PIT calibration CvM (candidate)
#print axioms omegaBarSqD_nonneg
#print axioms pitCvm_nonneg
#print axioms pitSample_id
#print axioms pitCvm_id
#print axioms pitSample_comp
#print axioms pitSample_congr
#print axioms pitCvm_congr
-- general PIT via the quantile theorem (candidate)
#print axioms cdf_quantile
#print axioms quantile_le_iff
#print axioms map_quantile_subtype_uniform
#print axioms map_cdf_eq_uniform_of_continuous
#print axioms map_cdf_comp_eq_uniform
-- PIT null-law transport
#print axioms map_pitSampleCdf_pi
#print axioms map_pitCvmCdf_eq
-- PIT calibrated null limit
#print axioms measurable_pitCvmCdf
#print axioms pitCvm_outerExpectation_eq_uniform
#print axioms pitCvm_normStat_tendsto_limitQuadratic
-- PIT calibrated rejection rule
#print axioms pitCvm_rejection_probability_eq
#print axioms rejectPitCvM_asymptotic_size
-- PIT power under a fixed alternative
#print axioms rejectPitCvM_tendsto_one
#print axioms rejectPitCvM_tendsto_one_infinitePi
#print axioms pitSampleCdf_apply
#print axioms pitCvmCdf_nonneg
#print axioms edf_pitSample_eq_of_strictMono
#print axioms cdf_uniformOnUnitInterval_eq
#print axioms pitSampleCdf_uniform_eq
#print axioms pitCvmCdf_uniform_eq
#print axioms map_cdf_eq_uniform_of_measurableEquiv
#print axioms map_cdf_eq_uniform_of_cdf
#print axioms uniformOnOpenUnitInterval_eq_uniformOnUnitInterval
-- paper 09
#print axioms tendsto_multivariateGaussian_edf_allCorners
-- paper 09 (process-level outer weak convergence, null law and test)
#print axioms cvmOuterWeakConvergence
#print axioms linfty_radon_pushforward_weak_convergence
#print axioms cvmProcessRel_finiteDim_integral_tendsto
#print axioms cvmOscillationModulus_asymptoticEquicontinuity
#print axioms cvm_normStat_tendsto_limitQuadratic
#print axioms cvm_normStat_tendsto_weightedChiSquare
#print axioms cvm_null_rejection_probability_tendsto
#print axioms cvmLimitHatLp_norm_sq_eq_weighted_tsum_ae
#print axioms cvmCovOperator_isCompactOperator
#print axioms eigVal_tsum_le_one
#print axioms hasSum_tensorEigenval_one
-- Massart-Dudley (level-crossing equivalence; final sum still open)
#print axioms oneSidedKS_gt_iff_levelCrossing
#print axioms oneSidedKS_gt_iff_exists_not_hittingEvent
#print axioms levelCrossingTime_le_one_iff_exists_not_hittingEvent
#print axioms massartJ_eq_natFloor
#print axioms levelCrossingTime_le_one_iff_exists_j
#print axioms ae_forall_mem_Icc_of_uniform
#print axioms levelCrossingTime_eq_iff_hittingEvent_of_le
#print axioms measurableSet_hittingEvent
#print axioms oneSidedKS_eq_sum_levelCrossing
-- paper 10
#print axioms IsMaximalSolution
-- paper 10
#print axioms caratheodory_maximal_extension
-- paper 10
#print axioms caratheodory_leaving_compact
-- paper 10
#print axioms peano_caratheodory_existence
-- paper 11
#print axioms toroidalShiftBootstrap_size_control
-- paper 11
#print axioms meanShift
-- paper 11
#print axioms local_alternative_expectation
-- paper 12
#print axioms bkrStat
-- paper 12
#print axioms bkrStat_computing_formula
-- paper 12
#print axioms jointRankCount_eq_min_of_comonotone
-- paper 12
#print axioms rankCountX_add_rankCountY_eq_of_anticomonotone
-- paper 12
#print axioms bkrStat_eq_zero_of_product_ranks
-- paper 12 (uniform bound and rank invariance)
#print axioms bkrStat_nonneg
#print axioms bkrStat_le_one_div_sixteen
#print axioms rankCountX_comp_strictMono
#print axioms rankCountY_comp_strictMono
#print axioms jointRankCount_comp_strictMono
#print axioms bkrStat_comp_strictMono
#print axioms abs_jointEdf_sub_margEdf_mul_le_quarter_any
#print axioms bivariateIndependenceCvM_sandwich_quarter
-- paper 13
#print axioms SharpLcltBound
-- paper 13
#print axioms exists_real_root_of_card_odd
-- paper 13
#print axioms ising_sharp_lclt_of_card_odd
-- paper 13
#print axioms ising_sharp_lclt_cyclic_of_even
-- paper 13
#print axioms isingOccupancyLaw_leeYangFactorization_circle
-- paper 13
#print axioms ising_V_total_le_M_of_Wpos
-- paper 13
#print axioms SharpLcltBoundM
-- paper 13
#print axioms ising_sharp_lclt_of_factorization
-- paper 13
#print axioms ising_sharp_lclt_of_Wpos
-- paper 14
#print axioms toroidalShift
-- paper 14
#print axioms rank_uniform_of_exchangeable_continuous
-- paper 14
#print axioms allStats_rand_no_ties_general_n
-- paper 15
#print axioms cvmEigTensor_eigen_eq
-- paper 15
#print axioms crossMoment_even_closed_form
-- paper 15
#print axioms secularFunctionN_interlacing
-- paper 15 (spectral refinement, manuscript-cited)
#print axioms cvmEig1_eigen_eq
#print axioms tensorEigenval
#print axioms secularFunctionN_interlacing_unique
#print axioms secularFunctionN_top_root
#print axioms secular_equation_interlacing_pos
#print axioms secularFunction_odd_root
#print axioms secular_sum_identity
#print axioms popOmegaBarSqDFull_pos_of_dirac
-- paper 15
#print axioms rejectCvM_consistent_full
-- paper 15
#print axioms rejectCvM_consistent_of_dirac
-- paper 17
#print axioms SteinGate.torus_arc_condition_of_partition_sum_bound
-- paper 17
#print axioms SteinGate.torus_arc_condition_of_partition_sum_bound_param
-- paper 17
#print axioms SteinGate.torus_arc_condition_perturbative
-- paper 17
#print axioms SteinGate.cylinder_arc_condition_of_partition_sum_bound
-- paper 17
#print axioms SteinGate.cylinder_arc_condition_perturbative
-- paper 13
#print axioms isingOccupancyLaw_leeYangFactorization_Wpos
-- paper 13
#print axioms ising_sharp_lclt_of_pos_couplings
-- paper 10
#print axioms linear_system_global_existence_uniqueness
-- paper 10
#print axioms linear_system_variation_of_constants
-- paper 10
#print axioms generalized_picard_theorem
-- paper 10
#print axioms solution_map_continuity
-- paper 10
#print axioms first_variation_equation_differentiability
-- paper 19
#print axioms FixedEndCylinder.Qleft_two
-- paper 19
#print axioms FixedEndCylinder.Qboth_three
-- paper 19
#print axioms FixedEndCylinder.Qboth_four
-- paper 19
#print axioms FixedEndCylinder.Qboth_four_at_I_div
-- paper 19
#print axioms FixedEndCylinder.Qleft_two_eq_zero_iff
-- paper 19
#print axioms FixedEndCylinder.Qboth_three_eq_zero_iff
-- paper 19
#print axioms FixedEndCylinder.zetaLeft_norm_re
-- paper 19
#print axioms FixedEndCylinder.zetaBoth_norm_re
-- paper 19
#print axioms FixedEndCylinder.three_term_ne_zero
-- paper 19
#print axioms FixedEndCylinder.Qleft_ne_zero_of_uniformDominance
-- paper 19
#print axioms FixedEndCylinder.uniformDominance_nine_tenths
-- paper 19
#print axioms FixedEndCylinder.Qleft_ne_zero_nine_tenths
-- paper 19 (conditional reduction)
#print axioms FixedEndCylinder.Qleft_ne_zero_of_leadingDominance
-- paper 19 (exceptional point)
#print axioms FixedEndCylinder.Qleft_ne_zero_exceptional
-- paper 19 (exceptional point)
#print axioms FixedEndCylinder.Qleft_ne_zero_exceptional_y
-- paper 19 (exceptional point)
#print axioms FixedEndCylinder.exists_IsACritical
-- paper 19 (exceptional point)
#print axioms FixedEndCylinder.disc_identity
-- paper 19 (invariant-set soundness)
#print axioms FixedEndCylinder.m1_nonvanishing
#print axioms FixedEndCylinder.m1_nonvanishing_of_norm
#print axioms FixedEndCylinder.m2_nonvanishing
#print axioms FixedEndCylinder.M1Cert_Qleft_ne_zero
#print axioms FixedEndCylinder.M1CertScaled_Qleft_ne_zero
#print axioms FixedEndCylinder.M2Cert_Qleft_ne_zero
-- paper 19 (verified checker prototype)
#print axioms FixedEndCylinder.M1Data.sound
#print axioms FixedEndCylinder.M1Data.check_sound
#print axioms FixedEndCylinder.sampleBoxes_ok
#print axioms FixedEndCylinder.sampleBoxes_Qleft_ne_zero
-- paper 19 (independent local lemma)
#print axioms FixedEndCylinder.LocalIndep.three_term_ne_zero_le
#print axioms FixedEndCylinder.LocalIndep.delta_eq
#print axioms FixedEndCylinder.LocalIndep.LocalCert.of_box
#print axioms FixedEndCylinder.LocalIndep.LocalCert.Qleft_ne_zero
#print axioms FixedEndCylinder.LocalIndep.Qleft_ne_zero_local_punctured
-- paper 19 (local lemma: conditional reduction)
-- paper 19 (local lemma: conditional reduction)
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalIndep.Qleft_ne_zero_local_punctured_of_cert
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalIndep.a0_mem
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalIndep.octic_sq_nonneg
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalAlg.disc_id
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalAlg.decomp
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalAlg.final_ineq
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalAlg.exists_root_near
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.LocalBall.bev_sound
-- paper 19 (local lemma: conditional reduction)
#print axioms FixedEndCylinder.Qleft_ne_zero_of_octic_root
-- paper 19 (Theorem 7.2, left-fixed all-width: full cover, local lemma, exceptional point)
#print axioms FixedEndCylinder.coverAll
-- paper 19 (Theorem 7.2, final assembly)
#print axioms FixedEndCylinder.Qleft_ne_zero_left_ge_astar_all

-- CvM records-only backfill (A1, 2026-11-01): declarations already in the tree
#print axioms cvmCovOperator_inner_symm
#print axioms cvmCovOperator_inner_self_nonneg
#print axioms cvmCovOperator_inner_self_eq_integral_psi_sq
#print axioms cvmCovOperator_countable_nonzero_eigenvalues
#print axioms cvmLimitApproxLp_tendsto_cvmLimitHatLp
#print axioms cvmLimitHatLp_norm_sq_eq_tsum_ae
#print axioms summable_cvmLimitHatKLCoord_sq_ae
#print axioms cvmCriticalValue_mem_galerkinInterval
#print axioms cornerLe_and_cornerCdf_grid
#print axioms popSignal_beta22_two_lt_one
#print axioms popSignal_powCdf_two_lt_one
#print axioms d2_head_tail_le_exp
#print axioms d2_composed_tail_bound
#print axioms d2_headBasisFin_orthonormal

-- paper 19 (last crossing `thm:last`, proved in Lean)
#print axioms FixedEndCylinder.lastCrossing
-- paper 19 (left-fixed threshold bookkeeping: `afl = aFLeft`, `afl < 1`)
#print axioms FixedEndCylinder.sigmaSet_eq_SigmaLeft
#print axioms FixedEndCylinder.afl_eq_aFLeft
#print axioms FixedEndCylinder.afl_lt_one
-- paper 19 (resultant criterion, elementary facts; proved in Lean)
#print axioms FixedEndCylinder.Criterion.facts_left
#print axioms FixedEndCylinder.Criterion.facts_both
#print axioms FixedEndCylinder.Criterion.facts_free
#print axioms FixedEndCylinder.Criterion.exists_imag_zero_iff
#print axioms FixedEndCylinder.Criterion.resultant_eq_zero_of_imag_zero
#print axioms FixedEndCylinder.Criterion.SigmaLeft_eq
#print axioms FixedEndCylinder.Criterion.SigmaBoth_eq
#print axioms FixedEndCylinder.Criterion.SigmaFree_eq
-- paper 19 (small-width thresholds; proved in Lean)
#print axioms FixedEndCylinder.Criterion.coincidence_both_four_free_two
#print axioms FixedEndCylinder.Criterion.left_three_threshold
#print axioms FixedEndCylinder.Criterion.left_four_threshold
-- paper 19 (two-mode finite facts and analytic family; proved in Lean)
#print axioms FixedEndCylinder.TwoModeFacts.F2
#print axioms FixedEndCylinder.TwoModeFacts.F3
#print axioms FixedEndCylinder.TwoModeFacts.Rres_ne_nhds
#print axioms FixedEndCylinder.TwoModeFacts.two_mode_window
#print axioms FixedEndCylinder.TwoModeFacts.exists_log_branch
#print axioms FixedEndCylinder.TwoModeFacts.exists_deriv_cosTheta_ne_zero
#print axioms FixedEndCylinder.TwoModeFamily.exists_threeModeFamily
#print axioms FixedEndCylinder.TwoModeFamily.ThreeModeFamily.decomp
#print axioms FixedEndCylinder.TwoModeFamily.twoModeData_of_family
-- paper 19 (both-fixed checker soundness and sample leaves; proved in Lean)
#print axioms FixedEndCylinder.M1DataB.check_sound
#print axioms FixedEndCylinder.M2DataB.check_sound
#print axioms FixedEndCylinder.M1ScaledDataB.check_sound
#print axioms FixedEndCylinder.sample0_ok
#print axioms FixedEndCylinder.sample1_ok
#print axioms FixedEndCylinder.sample2_ok
#print axioms FixedEndCylinder.sample3_ok
#print axioms FixedEndCylinder.sample4_ok
#print axioms FixedEndCylinder.sample5_ok

-- paper 19 (both-fixed full cover outside the exclusion box; proved in Lean)
#print axioms FixedEndCylinder.Qboth_ne_zero_cover
#print axioms FixedEndCylinder.bothCover
#print axioms FixedEndCylinder.bothRoots_ok
#print axioms FixedEndCylinder.bothRoots_grid
#print axioms FixedEndCylinder.BCover.ne_zero
#print axioms FixedEndCylinder.BTree.sound
#print axioms FixedEndCylinder.BCell.sound

-- paper 19 (unconditional left-fixed limit, proved in Lean)
#print axioms FixedEndCylinder.twoModeWindow
#print axioms FixedEndCylinder.tendsto_afl_unconditional

-- paper 19 (full both-fixed non-vanishing theorem, proved in Lean)
#print axioms FixedEndCylinder.Qboth_ne_zero_all
#print axioms FixedEndCylinder.Qboth_ne_zero_nonneg
#print axioms FixedEndCylinder.LocalB.Qboth_ne_zero_local_punctured
#print axioms FixedEndCylinder.Qboth_ne_zero_exceptional_y
#print axioms FixedEndCylinder.Qboth_neg_y
-- paper 19 (both-fixed passage to the threshold: partial)
#print axioms FixedEndCylinder.aFBoth_le
#print axioms FixedEndCylinder.aFBoth_lt_of_mem
#print axioms FixedEndCylinder.aFBoth_four_lt

-- paper 19 (both-fixed threshold passage, proved in Lean)
#print axioms FixedEndCylinder.aFBoth_lt
#print axioms FixedEndCylinder.both_threshold
#print axioms FixedEndCylinder.sSup_SigmaBoth_mem
#print axioms FixedEndCylinder.Qboth_continuous
#print axioms FixedEndCylinder.Qboth_real_continuous

-- paper 19 (both-fixed right-half-plane theorem, proved in Lean)
#print axioms FixedEndCylinder.bothLastCrossing
#print axioms FixedEndCylinder.Qboth_re_neg

-- paper 16 Lemma 9.4 (ported from docs/unported on 2026-11-01)
#print axioms P2Dominance.below_threshold_structure
#print axioms P2Dominance.lemma94_dominance_full
#print axioms P2Dominance.lemma94_dominance_of_le

-- Lee-Yang root-count parity (refutes the even-n n+1 target)
#print axioms even_posRootCount
#print axioms posRootCount_ne_odd
#print axioms posRootCount_even_ne_succ

-- #7 displacement engine (fourth-order expansion, Taylor/Rouché, local displacement)
#print axioms cubicPowerSum_sub_psTrunc_isBigO
#print axioms cubicPowerSum_isBigO_four
#print axioms isingPolynomial_eval_I_isBigO_four
#print axioms taylor_remainder_bound
#print axioms eventually_taylor_bound
#print axioms circleIntegral_derivative_div_eval_of_ne_zero
#print axioms polynomial_rouche_general
#print axioms linear_roots_filter_ball
#print axioms displacement_of_root_in_disk
#print axioms derivative_eval_I_zero_of_even
#print axioms tendsto_derivative_eval_I
#print axioms eventually_zeta0_bounds
#print axioms eventually_root_in_disk
#print axioms exists_root_left_of_even_near
#print axioms exists_root_left_neg_I_of_even_near
#print axioms exists_root_left_of_even
#print axioms card_filter_eq_sum_card_filter'
#print axioms posRootCount_eventually_eq_of_even_ge_two
#print axioms posRootCount_zero_index
#print axioms posRootCount_eventually_eq_of_even

-- #7 even-n endpoint, first analysis-level piece
#print axioms isingPolynomial_eval_I_eventually_ne_zero

-- concrete d=2, K=3 certificate (B1: m = 4^K convention, N = 16384)
#print axioms d2K3_headBasisFin_orthonormal
#print axioms d2K3_residualTraceRat_cast
#print axioms cvmCovOperator_stepBasis_inner_d2K3

-- general-d diagonal integral (C3 step 3)
#print axioms integral_CvMCov_diag
#print axioms lintegral_norm_sq_eq_diag
#print axioms ofReal_tsum_eigVal_eq_lintegral_norm_sq
#print axioms tsum_eigVal_eq

-- general-d CvM ledger headlines (12.21a, 12.22c2, 12.23, 12.25, item 14)
#print axioms d2_headBasisActiveReal_orthonormal
#print axioms weightedChiSq1_cellMass_bounds_lambdaBracket
#print axioms cvmCovOperator_stepBasis_inner_eq_active_closed_form
#print axioms weightedChiSq_tail_le
#print axioms galerkinResidual_tail_le_of_cert
#print axioms diag_cov_lag_zero_le_two
#print axioms longRunCovKernel_diag_abs_le

-- P15 finite-dimensional secular engine
#print axioms det_sub_smul_eq_prod_secularFactor
#print axioms charpoly_eval_eq_neg_det
#print axioms det_diagonal_add_vecMulVec
#print axioms charpoly_diagonal_sub_vecMulVec
#print axioms hasEigenvalue_iff_secularFactor_zero
#print axioms charpoly_fromBlocks_diagonal
#print axioms roots_fromBlocks_diagonal
#print axioms roots_fromBlocks_copyMultiplicity

-- P15 operator-level (l²) secular lift
#print axioms diagOp_inner
#print axioms norm_diagFun_le
#print axioms pertOp_secularVector_sub
#print axioms secular_root_is_eigenvalue
#print axioms secular_equation_of_eigenvalue

-- #3 antidote sequence: the antitone iInf/tsum exchange and its finiteness condition
#print axioms tsum_sub_of_ne_top
#print axioms tsum_iSup_of_mono
#print axioms iInf_tsum_of_antitone

-- #3 weighted oscillation bounds for the general-f approximation
#print axioms osc_sub_le_of_bound
#print axioms tsum_osc_sub_le_of_local
#print axioms tsum_osc_sub_le_of_bound
#print axioms osc_le_add_osc_sub

-- #3 witness monotonicity and weighted dominated exchange
#print axioms iterClip_mono_finset
#print axioms clipLimit_mono_finset
#print axioms clipLimit_antitone_seq
#print axioms weighted_osc_iInf_tsum

-- #3 restriction/fiber transfer
#print axioms foellmerRestrictConfig
#print axioms osc_restrict_eq
#print axioms osc_restrict_eq_zero
#print axioms tsum_osc_restrict
#print axioms estimate_restrict

-- #3 direct countable comparison estimate
#print axioms isEstimateELocal_dsumVec
#print axioms isEstimateELocal_dsumVec_of_two
#print axioms estimate_dsumVec_of_uniformLocal
#print axioms estimate_dsumVec_of_uniformLocal_of_two
#print axioms isEstimateE_dsumVec_of_tilted

-- hv_pos: falsification and corrected non-degeneracy
#print axioms hv_pos_false
#print axioms hv_pos_of_exists_variance_pos

-- #3 resolvent fixed point and unclipped iteration convergence
#print axioms Dsum_eq_ite_add
#print axioms iterTargetVecE_eq
#print axioms iSup_iterTargetVecE
#print axioms targetVecE_target
#print axioms foilKernelPair
#print axioms foil_not_isEstimateE_one

-- #3 clipped iteration and local-limit closure
#print axioms isEstimateELocal_iInf
#print axioms iterClip_isEstimateE
#print axioms isEstimateELocal_iterClip_iInf

-- paper 19 (left-fixed strict threshold `a_f(L) < a_c*`, proved in Lean)
#print axioms FixedEndCylinder.gridLo_lt_astar
#print axioms FixedEndCylinder.SigmaLeft_subset_lt
#print axioms FixedEndCylinder.mem_SigmaLeft_of_tendsto
#print axioms FixedEndCylinder.sSup_SigmaLeft_mem
#print axioms FixedEndCylinder.aFLeft_lt
#print axioms FixedEndCylinder.left_threshold
#print axioms FixedEndCylinder.BothLastCrossingAux.zero_bound_both
#print axioms FixedEndCylinder.BothLastCrossingAux.P_stable_both
#print axioms FixedEndCylinder.BothLastCrossingAux.notP_stable_both

-- paper 12 / Handbook of Spatial Statistics §18.7.1 (independence of components)
#print axioms identDistrib_pair_perm_of_indep
#print axioms identDistrib_pair_perm_of_iid
#print axioms identDistrib_stat_perm_of_iid

-- paper 12 / Handbook of Spatial Statistics §18.7.1 (nearest-neighbour identity, finite ground space)
#print axioms nearestWithin_iff_not_noPointWithin
#print axioms noPointWithin_biUnion
#print axioms measure_noPointWithin_biUnion_eq_prod
#print axioms measure_nearestWithin_biUnion_eq_one_sub_prod

-- Massart martingale M1 (occupancy generating function, full all-ε route)
#print axioms occupancy_integral
#print axioms occupancy_marginal
#print axioms occupancy_setIntegral_martingale
#print axioms occupancy_condExp_ratio
#print axioms sum_occWeight_eq

-- Massart martingale M2 (indicator filtration and box conditional expectation)
#print axioms integral_box_weight
#print axioms prob_indicatorBox
#print axioms box_condExp_ratio
#print axioms integral_Ioc_pow_indicator
#print axioms integral_Icc_pow_indicator

-- Massart martingale M2B (joint box conditional expectation)
#print axioms prob_box_gen
#print axioms integral_below
#print axioms integral_box_gen
#print axioms box_condExp_ratio_gen

-- Massart martingale M2C (atom conditional expectation for the joint filtration)
#print axioms massartAtom_condExp_ratio
#print axioms massartAtomInterval_above
#print axioms massartAtomInterval_below
#print axioms massartAtomInterval_measurable

-- Massart martingale M2D/M2E (filtration, process, set-integral identity, martingale)
#print axioms massartFiltration
#print axioms massartM
#print axioms massartM_integrable
#print axioms massartM_stronglyMeasurable
#print axioms ae_mem_massartBox
#print axioms massartAtom_eq_preimage
#print axioms integral_massartM_atom_succ
#print axioms integral_massartM_atom_self
#print axioms setIntegral_massartM_succ
#print axioms massartM_martingale

-- Massart M3 (expectation and Doob) and M5 (inner infimum)
#print axioms integral_massartWeight
#print axioms integral_massartM_zero
#print axioms integral_massartM_n
#print axioms massartM_doob
#print axioms massartM_union_bound
#print axioms massartG_ge_kl
#print axioms massartG_at_opt

-- Massart M6a (binary Pinsker)
#print axioms binKL_ge_of_le
#print axioms binKL_pinsker
#print axioms binKL_shift

-- Massart M4 (quasiconvexity in lambda, quasiconcavity in x)
#print axioms massartG_quasiconvex_lam
#print axioms massartG_quasiconcave_x
#print axioms quasiconvexOn_of_antitoneOn_of_monotoneOn
#print axioms quasiconcaveOn_of_monotoneOn_of_antitoneOn

-- Massart M6b (counting events)
#print axioms massartM_eq_pow_card
#print axioms massartM_count_bound

-- Massart M6c (K arithmetic, boundary lemmas, closed-interval quasiconcavity, Sion exchange)
#print axioms floor_mul_le_self
#print axioms floor_mul_add_one_le_self
#print axioms massartK_cast
#print axioms one_sub_massartU_massartK
#print axioms massartK_lt_one
#print axioms one_le_massartU_of_K_lt
#print axioms neg_log_one_sub_gt_two_mul_sq
#print axioms massartG_zero_ge
#print axioms exists_massartG_zero_le
#print axioms quasiconvexOn_neg_of_quasiconcaveOn
#print axioms quasiconcaveOn_neg_of_quasiconvexOn
#print axioms quasiconcaveOn_singleton
#print axioms quasiconvexOn_singleton
#print axioms massartG_zero_antitoneOn
#print axioms quasiconcaveOn_Icc_of_monotoneOn_of_antitoneOn
#print axioms massartG_quasiconcave_x_Icc
#print axioms exists_lam_massartG_lt

-- Massart M6d (eta -> 0, counting bound, level bridge, product-measure DKW)
#print axioms exists_exp_add_le
#print axioms massart_counting_bound_eta
#print axioms massart_counting_bound
#print axioms not_hittingEvent_iff
#print axioms massartK_lt_n
#print axioms counting_event_eq
#print axioms pi_event_eq
#print axioms measurableSet_countingEvent
#print axioms massart_pi_bound

-- Massart theorem 1 (all-epsilon, forward-martingale route)
#print axioms oneSidedKS_le_one
#print axioms massart_theorem1_all_eps
#print axioms massart_theorem1

-- P12 Efron-Stein variance bound (fixed grid corner)
#print axioms variance_efronC_le

-- Countable dependence on a product space (Obligation #3 / #11 reduction)
#print axioms exists_countable_dependence_set
#print axioms exists_countable_dependence_real

-- iid sample for the empirical process (M4)
#print axioms iidSample_iIndepFun
#print axioms iidSample_identDistrib
#print axioms iidSample_law
#print axioms iidSample_isIIDSample
#print axioms integral_empiricalProcess_sq
#print axioms measureReal_empiricalProcess_abs_ge_le

-- Lee-Yang torus positive-root count (#7 / paper 16 P1)
#print axioms posRootCount_eq_zero_iff
#print axioms arcCondition_of_posRootCount_eq_zero
#print axioms isingCoeff_map_weight
#print axioms torusEdges_eq_map
#print axioms isingCoeff_torusEdges_eq_pow
#print axioms continuous_isingCoeff_torusEdges
#print axioms continuous_isingPolynomial_coeff_torusEdges
#print axioms pow_natDegree_le_norm_eval_of_far
#print axioms norm_eval_sub_le_sum_coeff
#print axioms eventually_sum_coeff_diff_lt
#print axioms roots_eventually_close_of_mem_Ioo
#print axioms exists_pos_re_gap
#print axioms roots_close_of_monic_of_unit_circle
#print axioms roots_eventually_close_both
#print axioms charpoly_torusT_sym_eval_I_mul
#print axioms cubicR_eval_eq_zero_iff
#print axioms deriv_prod_sub_div
#print axioms deriv_prod_pow_sub_div
#print axioms circleIntegral_sum_inv_of_mem_ball
#print axioms circleIntegral_sub_inv_eq_zero_of_notMem_closedBall
#print axioms derivative_eval_div_eval_eq_sum
#print axioms sum_count_filter_eq_card
#print axioms circleIntegral_derivative_div_eval
#print axioms eval_add_C_mul_ne_zero
#print axioms continuousOn_roucheIntegrand
#print axioms continuousOn_circleIntegral_rouche
#print axioms monic_add_C_mul
#print axioms int_cast_ne_half
#print axioms nat_cast_ne_nat_cast_add_half
#print axioms nat_valued_continuousOn_const
#print axioms polynomial_rouche
#print axioms natDegree_sub_lt_of_monic_of_natDegree_eq
#print axioms isingPolynomial_sub_natDegree_lt
#print axioms exists_separation
#print axioms card_filter_eq_sum_card_filter
#print axioms roots_eventually_close_of_mem_Ioc
#print axioms posRootCount_eventually_const_aux
#print axioms posRootCount_eventually_const
#print axioms posRootCount_eventually_const_of_le_one
#print axioms posRootCount_const_of_forall_re_ne_zero
#print axioms torusT_symTrace_I_eq_pow_mul_powerSum
#print axioms isingPolynomial_eval_I_eq
#print axioms cubicR_esymm_one
#print axioms cubicR_esymm_two
#print axioms cubicR_esymm_three
#print axioms cubicRootPowerSum_recurrence
#print axioms cubicPowerSum_eq_rootPowerSum
#print axioms isingPolynomial_eval_I_eq_roots
#print axioms cubicRootPowerSum_re_pos
#print axioms cubicRootPowerSum_add_littleD_re_pos
#print axioms cubicRootPowerSum_add_littleD_ne_zero
#print axioms isingPolynomial_eval_I_ne_zero_of_roots_pos
#print axioms three_pos_of_sum_pairwise_prod_pos
#print axioms cubicR_roots_pos_of_roots_real
#print axioms isingPolynomial_eval_I_ne_zero_of_roots_real
#print axioms cubicR_roots_im_zero_of_ge
#print axioms isingPolynomial_eval_I_ne_zero_of_ge_108_125
#print axioms cubicDisc_cubicR
#print axioms cubicOctic_pos_of_ge
#print axioms cubicDisc_pos_of_ge
#print axioms cubic_crit_product
#print axioms cubicCritMinus_lt_plus
#print axioms cubicCrit_value_gap
#print axioms cubicRealFun_crit_gap_pos
#print axioms cubicRReal_splits_of_disc_pos
#print axioms cubicOcticRoot_is_root
#print axioms cubicOctic_pos_of_root_lt
#print axioms acStar_lt_one
#print axioms cubicDisc_pos_of_gt_acStar
#print axioms isingPolynomial_eval_I_ne_zero_of_gt_acStar
#print axioms isingPolynomial_torusEdges_one
#print axioms posRootCount_one
#print axioms isingPolynomial_eval_neg_I
#print axioms posRootCount_eq_zero_of_gt_acStar

-- #7 Lee-Yang torus: the `a₀ = 0` edge case
#print axioms torusT_sym_zero
#print axioms isingPartitionFun_torusEdges_zero
#print axioms isingPolynomial_torusEdges_zero
#print axioms mem_roots_torusEdges_zero_iff
#print axioms roots_torusEdges_zero_card
#print axioms roots_torusEdges_zero_nodup
#print axioms neg_mem_roots_torusEdges_zero
#print axioms eval_torusEdges_zero_I
#print axioms eval_torusEdges_zero_neg_I
#print axioms eq_I_or_neg_I_of_mem_roots_zero
#print axioms filter_re_zero_torusEdges_zero_card_le_two
#print axioms filter_re_zero_torusEdges_zero_card_eq_zero
#print axioms filter_re_zero_torusEdges_zero_card_eq_two
#print axioms card_filter_pos_eq_card_filter_neg_torusEdges_zero
#print axioms posRootCount_zero_of_even
#print axioms posRootCount_zero_of_odd
#print axioms posRootCount_zero
#print axioms roots_eventually_close_of_mem_Ioi
#print axioms posRootCount_eventually_const_of_Ioi
#print axioms posRootCount_eventually_const_zero
#print axioms no_roots_re_zero_torusEdges_zero_of_odd
#print axioms posRootCount_eventually_eq_of_odd
#print axioms roots_torusEdges_zero_I_mem_of_even
#print axioms exists_root_re_zero_torusEdges_zero_of_even
#print axioms not_forall_re_ne_zero_torusEdges_zero_of_even

-- Rio 1993 quantile-covariance bound (closure-report backfill)
#print axioms abs_cov_le_rio_quantile_full
#print axioms abs_cov_le_rio_bounded
#print axioms abs_cov_le_four_mul_alphaMixCoef_rio
#print axioms min_eq_layer_cake
#print axioms factor_integral_eq_quantile
#print axioms tonelli_quantile
#print axioms four_term_min_bound

-- #1 Karacsony infill-increasing CLT (closure-report backfill)
#print axioms tendsto_gaussian_of_lattice_mixing_array
#print axioms infillCLT_mixing
#print axioms infillCLT_expMixing
#print axioms infillCLT_expMixing_infill

-- #12 KL / spectral packaging (closure-report backfill)
#print axioms eigVec_orthonormal
#print axioms eigVec_span_eq
#print axioms eigVal_summable
#print axioms cvmLimitHatKLStdCoord_iIndepFun
#print axioms lintegral_prodWeightedSqENNReal
#print axioms ae_summable_prodWeightedSq
#print axioms cvmLimitHatKLStdCoord_map_fun_eq_infinitePi
#print axioms cvmLimitWeightedSq_ae_eq_toReal
#print axioms cvmLimit_weighted_sum_map_eq
#print axioms cvmLimit_integral_weighted_sum_eq
#print axioms cvm_normStat_tendsto_infinitePi
#print axioms cvmLimitQ_eq_weighted_chiSquare_ae

-- #13 general-d CvM test pipeline (closure-report backfill)
#print axioms rejectCvM_reflection_invariant
#print axioms rejectCvM_measurableSet
#print axioms rejectCvM_asymptotic_size
#print axioms rejectCvM_consistent_of_positive_limit

-- #14 Track B localised blocking (closure-report backfill)
#print axioms steinDefect_localised_le_of_var
#print axioms steinDefect_localised_le
#print axioms tendsto_gaussian_of_lattice_localised
#print axioms tendsto_gaussian_iid_Z2
#print axioms iid_rademacher_boxes_clt

-- #11 outer weak convergence (closure-report backfill)
#print axioms cvmRatPairSup_asymptoticEquicontinuity

-- P12 Efron-Stein per-coordinate integral bound (closure-report backfill)
#print axioms integral_condExpExceptCoord_sub_sq_le

-- Bounded-difference concentration (P12 hD probabilistic core)
#print axioms hasSubgaussianMGF_fiber_sub_mean
#print axioms hasSubgaussianMGF_fiber_sub_mean_ae
#print axioms mgf_sub_integral_le_of_boundedDiff_ae
#print axioms measure_ge_le_of_boundedDiff_ae
#print axioms measureReal_abs_sub_integral_ge_le_ae
#print axioms mgf_sub_integral_le_of_boundedDiff
#print axioms measure_ge_le_of_boundedDiff
#print axioms measureReal_abs_sub_integral_ge_le

-- P12 exact-mean core: double-sum rank identity
#print axioms sum_rankIndicators_eq
#print axioms Measure.pi_map_perm
#print axioms efronMeasure_map_perm
#print axioms efronX_indepFun_efronY
#print axioms measurable_rankX_indicator
#print axioms measurable_rankY_indicator
#print axioms integral_rankIndicators_mul
#print axioms ae_sum_rankX_indicators
#print axioms sum_integral_rankX
#print axioms ae_sum_rankY_indicators
#print axioms sum_integral_rankY
#print axioms integral_rankX_indicator_eq
#print axioms integral_rankX_indicator_const
#print axioms integral_rankY_indicator_eq
#print axioms integral_rankY_indicator_const
#print axioms integral_efronC
#print axioms efronC_boundedDiff_ae

-- grid-to-rank bridge (P12 hD wiring)
#print axioms jointEdf_xGrid_yGrid_eq_rankSum
#print axioms jointEdf_xGrid_yGrid_eq_efronCRank
#print axioms margProd_sub_jointEdf_eq_efronC

-- per-corner concentration tail
#print axioms efronC_abs_sub_integral_ge_le
#print axioms efronC_tail

-- grid-corner wiring (hD)
#print axioms gridCornerDisc_eq_efronC
#print axioms gridCornerDisc_tail
#print axioms exists_forall_gridCornerDisc_lt
#print axioms gridCornerDisc_zero_left
#print axioms gridCornerDisc_zero_right
#print axioms exists_good_grid_hD
#print axioms bivariateIndependenceCvM_sandwich_of_budget

-- P12 sandwich -> statistic
#print axioms bkrStat_le_sq_of_pointwise
#print axioms exists_good_sample_sandwich
#print axioms bkrStat_le_of_budget

-- Spatial CvM Gap B: sandwich transfer and Chebyshev/chaining budget
#print axioms windowJointIndicatorMean_eq_jointEdf
#print axioms windowIndicatorMean_zero_eq_margEdfX
#print axioms windowIndicatorMean_eq_margEdfY
#print axioms windowIndependenceCvM_sandwich_of_grid_hD
#print axioms windowIndependenceCvM_sandwich_quarter
#print axioms windowGrid_hD_of_uniform_bound
#print axioms measureReal_exists_ge_le_sum_div_sq
#print axioms integral_sq_normalizedWindowSumDiff_le
#print axioms dyadic_mul_sqrt_half_pow
#print axioms dyadic_budget_geometric
#print axioms exists_chaining_thresholds
#print axioms measureReal_exists_link_ge_le_of_cbrt_budget
#print axioms not_summable_dyadic_budget_cbrt
#print axioms chaining_budget_diverges
#print axioms chebyshev_chaining_budget_diverges
#print axioms spatialLevelBudget_pos
#print axioms spatialLevelMajorant_pos
#print axioms spatialLevelBudget_le_majorant_cube
#print axioms spatialLevelMajorant_summable
#print axioms exists_thresholds_of_budget
#print axioms abs_le_of_grid_edges
#print axioms normalizedWindowSumDiff_add
#print axioms normalizedWindowSumDiff_anti
#print axioms abs_normalizedWindowSumDiff_le_of_grid

-- P12 grid maximal inequality (union-bound reduction)
#print axioms measureReal_exists_le_sum
#print axioms measureReal_not_forall_lt_le_sum
#print axioms exists_forall_lt_of_sum_lt_one
#print axioms exists_forall_lt_of_card_mul_exp_lt_one

-- #7 Lee-Yang torus model and factorization (closure-report backfill)
#print axioms isingPartitionFun_torusEdges_eq_trace
#print axioms isingPolynomial_natDegree
#print axioms isingPolynomial_monic
#print axioms isingPolynomial_roots_norm
#print axioms torusEdges_roots_norm
#print axioms isingPartitionFun_torusEdges_2xn_eq
#print axioms charpoly_torusT_sym
#print axioms torusT_symTrace_recurrence

-- SB-CVM-SURF: surface-area measure and surface CvM (candidate LiDAR test)
#print axioms areaDensity_pos
#print axioms areaDensity_continuous
#print axioms one_le_areaDensity
#print axioms surfaceArea_ne_top

-- Gap A stage 2/3: charpoly link (standard-axiom headlines only)
#print axioms d2_MR_charpoly_eq
#print axioms d2_eigenvalues_isRoot

-- Gap A stage 2 lift (standard-axiom headlines only)
#print axioms charpoly_fromBlocks_zero12_gen
#print axioms charpoly_reindex_finSum
#print axioms charpoly_zero_fin
#print axioms d2_charpoly_block32

-- Gap A stage 3: bracket analysis (standard-axiom headlines)
#print axioms d2_Pq_ne_zero
#print axioms d2_P_ne_zero
#print axioms d2_P_eval_coe
#print axioms d2_bracket_sign
#print axioms d2_bracket_signR
#print axioms d2_bracket_pos
#print axioms d2_bracket_width
#print axioms d2_bracket_gap
#print axioms d2_bracket_disjoint
#print axioms d2_exists_root_bracket
#print axioms d2_root_mem_bracket
#print axioms d2_bracket_roots_inj
#print axioms d2_P_roots_card
#print axioms d2_bracketHi_mono
#print axioms d2_bracketLo_mono
#print axioms d2_P_roots_eq_bracket
#print axioms d2_P_roots_filter_gt
#print axioms d2_P_roots_filter_ge
#print axioms antitone_apply_le_of_card_filter
#print axioms antitone_apply_ge_of_card_filter_ge
#print axioms d2_eigenvalues₀_roots

-- Gap A stage 4, one-term certificate slice
#print axioms d2_exp_thirty_ge
#print axioms d2_exp_neg_le_inv_pow_ten
#print axioms gaussianReal_abs_tail_le
#print axioms d2_D_pos
#print axioms d2_cert12_wf
#print axioms d2_cert12Lo_wf

-- P15 concrete d=1 block identification
#print axioms cvmIntegralOperator_cornerMean
#print axioms cvmIntegralOperator_modeFun
#print axioms crossOp_eq_cvm_add
#print axioms crossOp_modeFun
#print axioms integral_cvm_modeFun_mul_modeFun
#print axioms integral_crossOp_modeFun_mul_modeFun
#print axioms evenGram_eq_diagonal_add_vecMulVec
#print axioms evenGram_det_sub_smul
#print axioms evenSecular_tsum
#print axioms evenBlock_eigenvector
#print axioms crossOp_one
#print axioms integral_crossOp_one_mul_modeFun
#print axioms evenBlock_hasEigenvector
#print axioms cvmCovOperator_modeLp
#print axioms cvmCovOperator_mem_sineSpan
#print axioms cvmCovOperator_maps_closure_sineSpan
#print axioms oneLp_notMem_closure_sineSpan
#print axioms cornerCdfLp_notMem_closure_sineSpan
#print axioms not_invariant_sineSpan
#print axioms cornerCdfLp_mem_closure_augmentedSpan
#print axioms cvmCovOperator_oneLp
#print axioms crossOperator_mem_augmentedSpan
#print axioms invariant_of_sineSpanDense
#print axioms ambientSecular_eq
#print axioms ambientSecular_odd_ne_zero
#print axioms ambientBlock_eigenvector
#print axioms closure_not_invariant_sineSpan
#print axioms sineSpanDense_iff
#print axioms norm_sum_smul_orthonormal
#print axioms norm_sub_partial_sum_sq
#print axioms orthonormal_modeLp_succ
#print axioms integral_sq_sub_half
#print axioms hasSum_inv_sq_succ
#print axioms tsum_evenDiag
#print axioms tsum_crossMoment_sq
#print axioms tsum_crossMoment_succ_sq
#print axioms norm_sq_cornerCdfLp_sub
#print axioms sineSpanDense
#print axioms invariant_augmentedSpan
#print axioms cornerCdfLp_mem_closure_augmentedSpan_uncond
#print axioms norm_sum_smul_orthonormal_finset
#print axioms summable_smul_of_summable_sq_orthonormal
#print axioms crossOperator_modeLp
#print axioms crossOperator_oneLp
#print axioms crossOperator_inner_symm
#print axioms inner_tsum_smul_modeLp
#print axioms inner_modeLp_ambientVec
#print axioms inner_oneLp_ambientVec
#print axioms inner_cornerCdfLp_ambientVec
#print axioms tsum_smul_modeLp_mem_augmentedSpan
#print axioms ambientVec_mem_augmentedSpan
#print axioms eq_zero_of_mem_augmentedSpan_of_inner_eq_zero
#print axioms summable_crossMoment_sq_div
#print axioms ambientEigenvector
#print axioms integral_cvmEigTensor_mul
#print axioms cvmIntegralOperator_cvmEigTensor_eq_sum
#print axioms tensorGram_eq_sum
#print axioms tensorGram_eq_prod_sub_prod
#print axioms integral_cvmEigTensor_mul_eq_zero
#print axioms cvmIntegralOperator_cvmEigTensor_odd
#print axioms tensorGram_odd
#print axioms tensorGram_odd_of_ne
#print axioms tensorGram_even

-- rational fold monotonicity (12.21c packaging)
#print axioms foldStep_mono
#print axioms foldStep_nonneg
#print axioms foldl_mono
#print axioms foldFhiQ_mono
#print axioms foldStepLo_mono
#print axioms foldStepLo_nonneg
#print axioms foldl_mono_lo
#print axioms foldFloQ_mono
#print axioms foldStepR_mono
#print axioms foldStepR_nonneg
#print axioms foldStepLoR_mono
#print axioms foldStepLoR_nonneg
#print axioms foldl_mono_real
#print axioms foldl_mono_lo_real
#print axioms foldFhi_mono
#print axioms foldFlo_mono
#print axioms d2_mu_prob
#print axioms gaussTailAbs_eq
#print axioms expAltRem_succ_eq_integral
#print axioms expAltRem_sign
#print axioms expAltRem_abs_le
#print axioms integral_exp_neg_sq_half_eq
#print axioms integral_exp_neg_sq_half_bounds
#print axioms gaussTailAbs_eq_sub_J
#print axioms gaussTail_bounds_A
#print axioms tail_IBP
#print axioms tail_upper
#print axioms tail_lower
#print axioms bernoulli_upper
#print axioms bernoulli_lower
#print axioms expNegHiQ_sound
#print axioms expNegLoQ_sound
#print axioms gaussTail_bounds
#print axioms gaussTailAbs_anti
#print axioms gaussCell_bounds
#print axioms one_div_sub_inv_cube_ge
#print axioms fixD_pos
#print axioms Fadd_sound
#print axioms Fneg_sound
#print axioms Fscale_sound
#print axioms taylorRec_eq
#print axioms taylorTerm_succ
#print axioms taylorInterval_sound
#print axioms Fsub_sound
#print axioms FmulNN_sound
#print axioms Finv_sound
#print axioms FpowNN_sound
#print axioms sqrt_bracket_lower
#print axioms sqrt_bracket_upper
#print axioms powBase_sound
#print axioms FpowNN_lo_ge_fixD
#print axioms powHi_sound
#print axioms powHi_lo_ge
#print axioms tailHi_le_tailHiFix
#print axioms tailLoFix_le_gaussTail
#print axioms gaussTailAbs_cell
#print axioms tailLo_le_tailLoFix
#print axioms tailHi_le_tailHiFixQ
#print axioms d2_cdf_ceil_int
#print axioms d2_cdf_floor_int
#print axioms d2_cdf_ceil_max_int
#print axioms d2_cdf_floor_max_int
#print axioms d2_cdfCertHiAt_wf
#print axioms d2_cdfCertLoAt_wf
#print axioms d2_cdfFastHiList_eq_fastFhi
#print axioms d2_cdfFastLoList_eq_fastFlo
#print axioms d2_cdf_lo22_ge
#print axioms d2_cdf_hi22_le
#print axioms d2_cdf_hi32_le
#print axioms d2_cdf_lo32_le
#print axioms powBaseLo_sound
#print axioms powLo_sound
#print axioms powLo_lo_nonneg
#print axioms tailLo_le_tailLoFix_of_ge
#print axioms tailLoFix_le_gaussTail
#print axioms FpowNN_hi_pos
#print axioms powBase_lo_ge
#print axioms powHi_hi_pos
#print axioms Finv_lo_nonneg
#print axioms pointFix_lo_pos
#print axioms pointFix_hi_pos
#print axioms taylorEQ_le_ehi
#print axioms pointSound
#print axioms oneSound
#print axioms tailHi_le_tailHiFix_of_le
#print axioms tailHi_le_tailHiFix_of_ge
#print axioms tailLoFix_le_tailLo_of_le
#print axioms surfaceArea_ne_zero
#print axioms isProbabilityMeasure_normalizedSurfaceMeasure
#print axioms surfaceMeasure_flat
#print axioms normalizedSurfaceMeasure_flat
#print axioms surfaceCvM_nonneg
#print axioms surfaceCvM_flat
#print axioms surfaceCvM_flatSurface

-- P12 asymptotic null law, slice 1: quadrant covariance kernel and fidi CLT
#print axioms integral_empiricalProcess_mul
#print axioms jointIndicator_mul_jointIndicator
#print axioms quadCov_eq_min
#print axioms quadCov_comm
#print axioms quadCov_eq_covariance
#print axioms quadCovMatrix_posSemidef
#print axioms integral_empiricalProcess_jointIndicator_mul
#print axioms jointIndicator_mul_fstIndicator
#print axioms jointIndicator_mul_sndIndicator
#print axioms integral_empiricalProcess_jointIndicator_mul_fstIndicator
#print axioms integral_empiricalProcess_jointIndicator_mul_sndIndicator
#print axioms quadMean_unitSquare
#print axioms quadCov_unitSquare
#print axioms cornerLe_c0_two
#print axioms cornerCdf_c0_two
#print axioms jointIndicator_eq_cornerLe_c0
#print axioms tendsto_multivariateGaussian_jointIndicator

-- P12 asymptotic null law, slice 1b: the independence-discrepancy kernel
#print axioms margCov_eq_min
#print axioms margCov_eq_covariance
#print axioms quadMean_prod
#print axioms covariance_prod_prod
#print axioms discrepancyCov_eq_prod

-- P12 asymptotic null law, transport layer: CvM sample vs product sample
#print axioms measurePreserving_finTwoArrow_cvmP
#print axioms empiricalProcess_jointIndicator_eq_cvmRawProcess
#print axioms map_cvmSampleMeasure_finTwoArrow
#print axioms measure_iidMeasure_eq_cvmSampleMeasure
#print axioms measurable_quadrantRatOscillation
#print axioms quadrantRatOscillation_asymptoticEquicontinuity
#print axioms productQuadrantRatOscillation_asymptoticEquicontinuity
#print axioms iidMeasure_unitSquare_ae_mem_square
#print axioms quadrantOscillation_le_cvmRatPairSup_ae
#print axioms productFullRatSup_asymptoticEquicontinuity
#print axioms productQuadrantOscillation_asymptoticEquicontinuity

-- P12 spectral kernel: product Brownian-bridge eigenpairs
#print axioms productBridge_eigen
#print axioms bridgeKernel_hasSum
#print axioms productBridgeKernel_hasSum

-- P12 discrepancy: raw-process/EDF bridge and exact Hoeffding linearization
#print axioms cvmRawProcess_quadrant_eq
#print axioms p12_discrepancy_linearization
#print axioms p12_discrepancy_sq_decomposition

-- P12 population functional: finite-grid CMT
#print axioms p12PathDiscrepancy_lipschitz
#print axioms p12GridFunctional_uc
#print axioms p12GridFunctional_tendsto
#print axioms abs_cvmRawProcess_le
#print axioms fixedRound_quadrantIndex_left
#print axioms fixedRound_quadrantIndex_right
#print axioms p12PathDiscrepancy_oscillation_le
#print axioms p12_clipped_grid_bound_le_of_measurable
#print axioms measurable_p12PathDiscrepancy_raw
#print axioms p12_clipped_grid_bound

-- P12 population statistic: clip removal, lift, and the exact three-term decomposition
#print axioms abs_clipTo_sq_sub_le_indicator
#print axioms abs_integral_clip_sq_sub_le
#print axioms p12Lift_unfold
#print axioms measurable_p12Lift
#print axioms abs_p12Lift_le
#print axioms abs_p12MargX_le
#print axioms abs_p12MargY_le
#print axioms measurable_p12MargX
#print axioms measurable_p12MargY
#print axioms p12_statPop_pointwise
#print axioms integrable_p12Lift_sq
#print axioms integrable_p12Lift_mul
#print axioms integrable_p12Marg_sq_mul
#print axioms p12StatPop_decomposition
#print axioms abs_cvmRawPath_le_of_good
#print axioms p12MargX_abs_le_of_good
#print axioms p12MargY_abs_le_of_good
#print axioms p12Lift_abs_le_of_good
#print axioms p12_cross_integral_abs_le
#print axioms p12_square_integral_abs_le
#print axioms p12_cross_remainder_abs_le
#print axioms p12_square_remainder_abs_le
#print axioms p12_clipTo_eq_self_of_good
#print axioms p12_clip_excess_zero_of_good
#print axioms p12Lift_sq_integral_le
#print axioms p12ClippedLift_sub_abs_le
#print axioms p12_clip_removal
#print axioms cvmRawProcess_second_moment
#print axioms hasSubgaussianMGF_cvmRawProcess
#print axioms integral_pow_four_le_of_hasSubgaussianMGF
#print axioms cvmRawProcess_fourth_moment_le
#print axioms p12Lift_fourth_moment_le
#print axioms p12_uniform_second_moment_holds
#print axioms measurable_p12Lift_joint
#print axioms p12_abs_clip_sub_le
#print axioms p12_clip_excess_expectation_le_of_subset
#print axioms p12_clip_removal_expectation
#print axioms bkrStat_eq_sum_p12EmpDisc
#print axioms p12StatPop_eq_integral_p12EmpDisc
#print axioms p12_sqrt_n_mul_p12EmpDisc_eq
#print axioms p12_n_mul_p12EmpDisc_sq_eq
#print axioms p12_n_mul_bkrStat_eq
#print axioms abs_p12EmpDisc_le_of_good
#print axioms abs_p12EmpDisc_sq_le_of_good
#print axioms abs_p12EmpDisc_sub_le_of_perturb
#print axioms abs_p12EmpDisc_sq_sub_le_of_perturb_good
#print axioms abs_integral_sub_integral_le_grid
#print axioms p12CellFreq_mean
#print axioms p12CellFreq_variance_le
#print axioms p12_cellFreq_l1_second_moment
#print axioms p12_cellFreq_l1_tail
#print axioms p12_lift_sq_oscillation_le
#print axioms measurable_p12EmpDisc_cvmIndex
#print axioms p12StatPop_mem_Icc
#print axioms p12AbsGap_le
#print axioms p12_littleO_of_vStat_mean
#print axioms measurable_p12StatPop
#print axioms measurable_p12AbsGap
#print axioms p12_map_update_prod
#print axioms p12_integral_update_eq_integral
#print axioms p12_condExpExceptCoord_eq
#print axioms p12_efronStein
#print axioms p12EmpDisc_mul_sq_eq
#print axioms half_double_sum_sub
#print axioms p12EmpDisc_eq_half_pairSum
#print axioms integral_coord_diff_eq_zero
#print axioms p12AbsGap_memLp
#print axioms p12AbsGap_sq_integral_le_trivial
#print axioms p12_vStat_sq_goal_of_condVar
#print axioms p12_vStat_mean_goal_of_sq_goal
#print axioms p12_bkrStat_littleO_of_sq_goal
#print axioms p12J_eq_jointIndicator
#print axioms p12J_meas
#print axioms p12J_mem_Icc
#print axioms ae_mem_unitCube_cvmP
#print axioms integral_p12J
#print axioms integral_p12X
#print axioms integral_p12Y
#print axioms integral_sq_sum_centred
#print axioms jointEdf_sub_eq
#print axioms margEdfX_sub_eq
#print axioms margEdfY_sub_eq
#print axioms integral_jointEdf_sub_sq
#print axioms integral_sq_mean_sub
#print axioms integral_margEdfX_sub_sq
#print axioms integral_margEdfY_sub_sq
#print axioms p12EmpDisc_eq_ABC
#print axioms abs_p12Aj_le_one
#print axioms abs_p12Bj_le_one
#print axioms abs_p12Cj_le_one
#print axioms measurable_p12Aj
#print axioms measurable_p12Bj
#print axioms measurable_p12Cj
#print axioms integral_p12Aj_sq
#print axioms integral_p12Bj_sq
#print axioms integral_p12Cj_sq
#print axioms p12EmpDisc_sq_integral_le
#print axioms p12StatPop_integral_le
#print axioms integrable_eta_of_bounded
#print axioms integrable_eta_sq_of_bounded
#print axioms abs_le_one_add_sq
#print axioms integral_sq_add_shift
#print axioms integral_sq_sum_finset
#print axioms condExpExceptCoord_sq_sum
#print axioms p12SumSq_bounded
#print axioms measurable_p12SumSq
#print axioms integral_sum_pow_four_le
#print axioms p12_vStat_sq_goal_of_projection
#print axioms p12_bkrStat_littleO_of_projection
#print axioms image_p12Drop
#print axioms sum_p12Drop
#print axioms sum_p12Drop_add
#print axioms p12AbsGap_eq_abs
#print axioms measurable_p12GapS
#print axioms p12GapS_bounded
#print axioms p12_g1_bounded
#print axioms p12_sq_sub_sq_eq
#print axioms p12_subsingleton_zero
#print axioms p12_projection_input_of_condVar
#print axioms abs_p12EmpDisc_update_sub_le
#print axioms abs_p12EmpDisc_sq_update_sub_le
#print axioms abs_p12EmpDisc_sq_update_sub_le_good
#print axioms abs_p12Delta_le
#print axioms p12_sq_le_sq_of_abs_le
#print axioms p12_D_delta_sq_le
#print axioms p12_inner_D_delta_sq_le
#print axioms p12_D_delta_sq_integral_le
#print axioms abs_p12EmpDisc_sq_diag_sub_le
#print axioms p12_sum_sub_distrib_univ
#print axioms p12GapS_update_sub_eq
#print axioms measurable_p12LOMean
#print axioms p12_LOMean_abs_le
#print axioms p12_leaveOneOut_variance
#print axioms p12_avg_sq_le
#print axioms p12_leaveOneOut_average_variance
#print axioms p12_sum_drop_scale
#print axioms jointEdf_drop
#print axioms margEdfX_drop
#print axioms margEdfY_drop
#print axioms abs_p12EmpDisc_sub_drop_le
#print axioms p12_kernel_first_projection
#print axioms p12_kernel_first_projection_pos
#print axioms p12EmpDisc_sub_drop_eq
#print axioms p12_integral_drop
#print axioms abs_integral_p12GapS_update_le
#print axioms p12_integral_condExp_mul_eval
#print axioms p12_cov_eq_neg_replacement
#print axioms abs_p12GapS_update_sub_le
#print axioms p12_abs_cov_le
#print axioms tensorEvenMatrix_eq_powerA_sub
#print axioms tensorEvenMatrix_det_sub_smul
#print axioms tensorEvenMatrix_det_eq_zero_iff
#print axioms evenTensor2_mulVec_antisymm
#print axioms evenTensor2_mulVec_vecMulVec
#print axioms normalizedWindowSumDiff_cell_oscillation
#print axioms abs_cdfDiff_le_cellMass
#print axioms spatialCellVariance_le_of_cellMass
#print axioms spatial_chaining_exceedance_le_of_level_budget
#print axioms exists_summable_thresholds_of_budget
#print axioms spatial_tightness_of_budget
#print axioms measurable_windowIndependenceCvMStat
#print axioms windowIndependenceCvMStat_nonneg
#print axioms windowIndependenceCvMStat_le_one
#print axioms windowDiscrepancy_eq_sqrt_scaled_linearized_sub_remainder
#print axioms windowIndependenceCvMStat_eq_integral_linearized
#print axioms measurableSet_windowIndependenceCvMRejects
#print axioms weightedChiSquare_law_of_spectralRepresentation
#print axioms cvmLimitHatLp_norm_sq_law
#print axioms cvmLimitHatLp_norm_sq_law_eq_cvmNullLaw
#print axioms cvmNullLaw_eq_weighted_gaussPi_map
#print axioms spatial_null_law_of_identification
#print axioms spatial_null_law_eq_cvmNullLaw
#print axioms modelEigenvalue_summable
#print axioms modelEigenvalue_tsum
#print axioms model_null_law_of_spectralRepresentation
#print axioms modelNullLaw_integral_id
#print axioms harmonicModel_not_summable
#print axioms harmonicModel_no_spectralRepresentation
#print axioms harmonicModel_lintegral_eq_top
#print axioms criticalValue_gaussPi_tail
#print axioms spatial_rejection_probability_eq
#print axioms spatial_rejection_probability_tendsto
#print axioms groupPermPValue_size_control_unconditional
#print axioms rank_uniform2_lex_generic
#print axioms omegaBarSqDCopulaOriented_independence
#print axioms omegaBarSqDCopulaOriented_nonneg
#print axioms measurable_omegaBarSqDCopulaOriented
#print axioms rejectCopulaIndependenceCvM_iff_oriented
#print axioms rejectCopulaIndependence_asymptotic_size
#print axioms rejectIntensityCvM_iff_pit
#print axioms intensityCvM_rejection_probability_eq
#print axioms rejectIntensityCvM_asymptotic_size
#print axioms rejectIntensityCvM_id_iff
#print axioms rejectIntensityCvM_id_asymptotic_size
#print axioms permOrbitStat_tuple_law_invariant
#print axioms exchangeable_of_iIndepFun_identDistrib
#print axioms measurable_kSamplePermStat
#print axioms kSamplePermTest_size_control
#print axioms kSamplePermTest_size_control_iid
#print axioms measurable_changePointPermStat
#print axioms changePointPermTest_size_control
#print axioms changePointPermTest_size_control_iid
#print axioms shiftSample_mul
#print axioms stationarityPermStatU_inv_tuple_law_invariant
#print axioms stationarityPermTest_size_control
#print axioms measurableSet_stationarityPermTest_rejects
#print axioms stationarityPermTest_rejects_mono
#print axioms map_shiftSample_dataMeasure
#print axioms stationarityPermTest_size_control_of_map_dataMeasure
#print axioms surfacePermStat_one
#print axioms surfacePermStat_nonneg
#print axioms measurable_surfacePermStat
#print axioms surfacePermMap_law_iid
#print axioms surfacePermStatU_inv_tuple_law_invariant
#print axioms measurableSet_surfacePermReject
#print axioms surfacePermTest_size_control
#print axioms surfacePermTest_size_control_reject
#print axioms surfacePermTest_size_control_iid
#print axioms measurable_conditionalBkrStat
#print axioms measurable_conditionalPermStat
#print axioms conditionalPermStatU_inv_perm_law
#print axioms groupPermPValue_conditionalPermStat_inv
#print axioms conditionalIndependencePermTest_size_control
#print axioms measurableSet_conditionalPermRejectionRule
#print axioms measurableSet_conditionalPermPValue_le
#print axioms twoSamplePermStat_comp
#print axioms measurable_twoSamplePermStat
#print axioms pooled_law_invariant_of_iid
#print axioms twoSamplePermStatU_law_invariant
#print axioms twoSamplePermTest_size_control
#print axioms twoSamplePermTest_size_control_of_iid
#print axioms measurableSet_twoSamplePermRejects
#print axioms twoSamplePermRejects_mono
#print axioms sqrt_inv_mul_windowSum_discrepancy_eq
#print axioms windowDiscrepancyVector_eq_linearized_sub_remainder
#print axioms tendstoInMeasure_sqrt_card_mul_remainder
#print axioms tendstoInMeasure_euclideanSpace_of_forall_coordinate
#print axioms tendstoInMeasure_windowRemainderVector
#print axioms covariance_windowLinearizedVector
#print axioms tendsto_multivariateGaussian_windowLinearized
#print axioms windowDiscrepancy_tendsto_multivariateGaussian
#print axioms windowDirectionalCLT_of_scaled_scalar_laws
#print axioms inner_windowLinearizedVector_eq_scaled_sum
#print axioms measurable_fieldSigma_linearizedTerm
#print axioms iSup_iSup_abs_sub_eq_sup'_of_step
#print axioms normalizedWindowSumDiff_eq_empirical_sub_population
#print axioms abs_normalizedWindowSumDiff_le_finiteMax_add
#print axioms abs_stepPart_le_of_occupancy
#print axioms abs_normalizedWindowSumDiff_le_of_occupancy
#print axioms spatialMeshOscillation_of_occupancy
#print axioms spatialMeshOscillation_of_finiteNet_budget
#print axioms exists_spatialMeshOscillation_tendsto
#print axioms dyadicGrid_card_le
#print axioms abs_dyadicProj_sub_le
#print axioms dyadicPairNet_mem
#print axioms dyadicPairNet_card_le_pow
#print axioms dyadicPairNet_cdfModulus
#print axioms spatialMeshOscillation_of_dyadicPairNet
#print axioms kunschTilt_eigenvalue
#print axioms tsum_kunschTilt_ne_top
#print axioms isEstimateE_dsumVec_of_kunschTilt
#print axioms dsumVec_le_exp_decay
#print axioms isEstimateE_self
#print axioms finset_mobius_sum
#print axioms rmarginal_union
#print axioms rmarginal_mean
#print axioms avgCoord_integral_mul
#print axioms sum_hoefficient
#print axioms sum_hoefficient_univ
#print axioms avgCoord_hoefficient_eq_zero
#print axioms hoefficient_orthogonal'
#print axioms variance_eq_sum_hoefficient_sq
#print axioms p12GapS_variance_eq_energy
#print axioms p12GapS_variance_eq_order1_add_higher
#print axioms p12Order1Energy_eq_sum_singletons
#print axioms p12Order1Energy_le_of_input
#print axioms p12GapS_variance_le_of_inputs
#print axioms p12_variance_abs_le
#print axioms rmarginal_eq_condExp
#print axioms setIntegral_rmarginal_eq_compl
#print axioms aeStronglyMeasurable_rmarginal_coordSigma
#print axioms rmarginal_integral_mul
#print axioms rmarginal_eq_self_of_free
#print axioms rmarginal_idem
#print axioms rmarginal_mul_self
#print axioms rmarginal_integral_mul_self
#print axioms eq_of_free
#print axioms hoefficient_singleton_eq
#print axioms p12_singleton_energy_eq_cov
#print axioms p12Order1Input_of_covInput
#print axioms p12Order1Energy_le_of_covInput
#print axioms p12_variance_le_of_fourth
#print axioms p12_projection_input_of_fourth
#print axioms p12EmpDisc_drop_sq_integral_le
#print axioms abs_sub_le_one_of_mem_Icc
#print axioms sq_four_le
#print axioms measurable_jointEdf_fixed
#print axioms measurable_margEdfX_fixed
#print axioms measurable_margEdfY_fixed
#print axioms p12X_meas
#print axioms p12X_mem_Icc
#print axioms p12Y_meas
#print axioms p12Y_mem_Icc

-- P12 asymptotic null law, slice 2: quadrant tightness via the CvM corner process
#print axioms cvmInd_quadrantIndex
#print axioms cornerCdf_quadrantIndex
#print axioms quadrantOscillation_le_cvmOscillationModulus
#print axioms quadrantOscillation_asymptoticEquicontinuity

-- SB-CVM-SURF: cover labels and permutation orbits
#print axioms coverCvM_nonneg
#print axioms coverMean_comp_perm
#print axioms coverEdf_comp_perm
#print axioms coverCvM_comp_perm
#print axioms coverCvMPermOrbit_relabel
#print axioms coverCvM_one
#print axioms coverCvM_flatSurface_one

-- SB-CVM-SURF: local surface scan
#print axioms normalizedSurfaceMeasure_unitCube
#print axioms localCoverCvM_nonneg
#print axioms localCoverCvM_whole
#print axioms localCoverCvM_whole_surface
#print axioms surfaceScan_nonneg
#print axioms coverCvM_le_surfaceScan_of_whole
#print axioms coverCvM_le_surfaceScan_of_whole_surface
#print axioms localCoverShift_pos_of_pos_on_patch
#print axioms localCoverShift_noncentrality_pos

-- SB-CVM-SURF: inverse-probability-weighted surface cover estimator
#print axioms ipwCover_nonneg
#print axioms ipwCover_eq_mean_of_q_one
#print axioms ipwCover_one
#print axioms ipwCover_zero
#print axioms ipwCover_add
#print axioms ipwCover_le_inv_qmin
#print axioms ipwCoverRatio_eq_mean_of_q_one
#print axioms ipwCoverRatio_nonneg
#print axioms ipwCoverRatio_le_one
#print axioms ipwCoverRatio_mem_unit

-- SB-CVM-SURF: inverse-probability-weighted surface CvM
#print axioms ipwSurfaceCvM_nonneg
#print axioms ipwEdf_eq_coverEdf_of_q_one
#print axioms ipwSurfaceCvM_eq_coverCvM_of_q_one
#print axioms ipwSurfaceCvM_one

-- Step 1 refactored Numerics & Step 3A/3B & Step 5 new headlines
#print axioms _root_.d2_cert_0_cong
#print axioms _root_.SteinGate.d2_headCovData_eq_comp
#print axioms _root_.SteinGate.d2_charpoly_M12
#print axioms _root_.SteinGate.d2_headCovData_charpoly
#print axioms _root_.SteinGate.p12_pair_cross_XY
#print axioms _root_.SteinGate.p12_pair_cross_XX
#print axioms _root_.SteinGate.p12_pair_cross_YY
#print axioms _root_.SteinGate.p12_pair_cross_JJ
#print axioms _root_.SteinGate.integral_margEdfX_mul_margEdfY
#print axioms _root_.SteinGate.integral_p12EmpDisc_eq_zero
#print axioms _root_.SteinGate.integral_p12EmpDisc_drop_eq_zero
#print axioms _root_.SteinGate.integral_jointEdf_drop_sub_sq
#print axioms _root_.SteinGate.integral_margEdfX_drop_sub_sq
#print axioms _root_.SteinGate.integral_margEdfY_drop_sub_sq
#print axioms _root_.SteinGate.p12_delta_one_sq_integral_le
#print axioms _root_.SteinGate.spatialGridEdge_exceedance_le_of_budget
#print axioms _root_.SteinGate.continuum_exceedance_le_of_grid_and_osc
#print axioms _root_.SteinGate.YangMills.crossingPlaquette_time_eq
#print axioms _root_.SteinGate.YangMills.pastAction_eq_futureAction_reflect
#print axioms _root_.SteinGate.YangMills.pastAction_eq_Splus_reflect

-- Previously unreached modules (full-repo axiom coverage, including all 19 YangMills modules)
#print axioms _root_.SteinGate.exists_L2_limit_bootSum -- SteinGate.Bootstrap.L2Limit
#print axioms _root_.SteinGate.variance_truncSum_le_mixRemainderVar -- SteinGate.Bootstrap.MixingBootstrap
#print axioms _root_.SteinGate.HasBoundedInternalCoveringNumber.subset -- SteinGate.BrownianMotion.BoundedCoveringNumber
#print axioms _root_.expected_max_abs_subGaussian -- SteinGate.Chaining.AbsMaxSubGaussian
#print axioms _root_.dudley -- SteinGate.Chaining.SltDudley
#print axioms _root_.dyadicRHS_le_four_times_entropyIntegral -- SteinGate.Chaining.SltMetricEntropy
#print axioms _root_.separableSpaceSup_eq_real -- SteinGate.Chaining.SltSeparableSpaceSup
#print axioms _root_.subGaussian_process_centered -- SteinGate.Chaining.SltSubGaussian
#print axioms _root_.truncated_dudley_entropy_bound -- SteinGate.Chaining.SltTDudley
#print axioms _root_.SteinGate.martDiff_variance_identity -- SteinGate.Coupling.ChazottesCoupling
#print axioms _root_.SteinGate.abs_sum_mul_sub_le_tvDist -- SteinGate.Coupling.ChazottesCouplingBound
#print axioms _root_.SteinGate.expDecayMixing_dependent_set -- SteinGate.Coupling.FoellmerBridge
#print axioms _root_.SteinGate.foellmer_product_independent_covariance -- SteinGate.Coupling.FoellmerProductIndependent
#print axioms _root_.SteinGate.p12EmpDisc_sub_drop_sq_integral_le -- SteinGate.CvM.BivariateIndependenceCvMDropMoments
#print axioms _root_.SteinGate.cgf_add_two_blocks_le -- SteinGate.CvM.BlockMgfDecoupling
#print axioms _root_.SteinGate.measureReal_exists_multiResolution_windowSumDiff_ge_le -- SteinGate.CvM.ChebyshevMultiResolution
#print axioms _root_.SteinGate.cvmChainingWiredAbsTail_allCorners -- SteinGate.CvM.CvMChainingAllCornersTail
#print axioms _root_.cvmChainingAnchoredAbsBound -- SteinGate.CvM.CvMChainingAnchoredAbsBound
#print axioms _root_.SteinGate.cvmChainingAnchoredAbsTail -- SteinGate.CvM.CvMChainingAnchoredAbsTail
#print axioms _root_.cvmChainingAnchoredBound -- SteinGate.CvM.CvMChainingAnchoredBound
#print axioms _root_.SteinGate.radCvmProcessRel_pairwise_coarse_bound -- SteinGate.CvM.CvMChainingCoarseLevelBound
#print axioms _root_.SteinGate.cvmChainingFiniteSum_linear_term_tendsto_zero -- SteinGate.CvM.CvMChainingFiniteSumVanishes
#print axioms _root_.SteinGate.chainingDepth_div_sqrt_tendsto_zero -- SteinGate.CvM.CvMChainingKn
#print axioms _root_.SteinGate.cvmChainingLevelStepRobust -- SteinGate.CvM.CvMChainingLevelStep
#print axioms _root_.SteinGate.cvmChainingLevelStepRobustAbs -- SteinGate.CvM.CvMChainingLevelStepAbs
#print axioms _root_.SteinGate.cvmChainingLevelStepRobustAbs' -- SteinGate.CvM.CvMChainingLevelStepAbsCard
#print axioms _root_.SteinGate.hasSubgaussianMGF_radCvmProcessRel_diff -- SteinGate.CvM.CvMChainingLinkVariance
#print axioms _root_.SteinGate.cvmChainingMultiLevel -- SteinGate.CvM.CvMChainingMultiLevel
#print axioms _root_.SteinGate.cvmChainingMultiLevelAbs -- SteinGate.CvM.CvMChainingMultiLevelAbs
#print axioms _root_.SteinGate.cvmChainingMultiLevelAbsCard -- SteinGate.CvM.CvMChainingMultiLevelAbsCard
#print axioms _root_.SteinGate.cvmChainingLevelBound_ownCard_widened -- SteinGate.CvM.CvMChainingPerLevelBound
#print axioms _root_.SteinGate.cvmCombinedGrid_chainingSeries_summable -- SteinGate.CvM.CvMChainingSeriesConvergence
#print axioms _root_.cvmChainingAnchoredNegBound -- SteinGate.CvM.CvMChainingSignFlip
#print axioms _root_.cvmChainingTelescopedAbsBound -- SteinGate.CvM.CvMChainingTelescopeAbsBound
#print axioms _root_.cvmChainingTelescopedBound -- SteinGate.CvM.CvMChainingTelescopeMultiLevel
#print axioms _root_.SteinGate.cvmChainingTelescopedAbsTail -- SteinGate.CvM.CvMChainingTelescopedAbsTail
#print axioms _root_.SteinGate.cvmChainingTelescopedAbsTailUniform -- SteinGate.CvM.CvMChainingTelescopedAbsTailUniform
#print axioms _root_.SteinGate.cvmChainingTelescopedTailInstance -- SteinGate.CvM.CvMChainingTelescopedTailInstance
#print axioms _root_.SteinGate.cvmChainingWidenedSum_eventually_bounded -- SteinGate.CvM.CvMChainingWidenedSumLimit
#print axioms _root_.SteinGate.cvmChainingWiredAbsTail_perCorner -- SteinGate.CvM.CvMChainingWiredTail
#print axioms _root_.SteinGate.radCvmProcessRel_finiteSup_expectation_le -- SteinGate.CvM.CvMConditionalMaxInequality
#print axioms _root_.SteinGate.cvmProcessRel_continuumSup_measurable -- SteinGate.CvM.CvMContinuumSupMeasurability
#print axioms _root_.uniformRound_cornerCdf_close -- SteinGate.CvM.CvMCornerCdfGridLipschitz
#print axioms _root_.cornerRound_eq_of_no_crossing -- SteinGate.CvM.CvMCornerRoundConsistency
#print axioms _root_.uniformRound_eq_of_no_crossing -- SteinGate.CvM.CvMCornerRoundConsistencySymm
#print axioms _root_.SteinGate.T1_cornerCdf1_computation -- SteinGate.CvM.CvMEigenTensorEvenD
#print axioms _root_.SteinGate.prod_measure_le_of_forall_snd_measure_le -- SteinGate.CvM.CvMFubiniLift
#print axioms _root_.SteinGate.cvmGalerkinWeightedCovMatrix_charpoly_eq_covMatrix_mul_weight -- SteinGate.CvM.CvMGalerkinExactMatrix
#print axioms _root_.SteinGate.cvmCriticalValue_mem_interval_of_galerkin_tail_bounds -- SteinGate.CvM.CvMGalerkinNumericalThreshold
#print axioms _root_.SteinGate.cvmCriticalValue_mem_certifiedInterval -- SteinGate.CvM.CvMGalerkinPracticalCertificate
#print axioms _root_.SteinGate.denseRange_toK -- SteinGate.CvM.CvMIndexCompactification
#print axioms _root_.SteinGate.exists_cvmIndexExhaustion_perCorner -- SteinGate.CvM.CvMIndexExhaustionPerCorner
#print axioms _root_.SteinGate.cvmLimitHatKLVector_map_eq_multivariateGaussian -- SteinGate.CvM.CvMKLJointGaussianFinal
#print axioms _root_.SteinGate.tensorEigenval_tsum_nonneg -- SteinGate.CvM.CvMKLSummability
#print axioms _root_.SteinGate.cvmMixingJointCLT -- SteinGate.CvM.CvMMixingJointCLT
#print axioms _root_.SteinGate.cvmMixingVarianceLimit -- SteinGate.CvM.CvMMixingVarianceLimit
#print axioms _root_.SteinGate.cvmOssiander_geometric_bound -- SteinGate.CvM.CvMOssianderMultiLevel
#print axioms _root_.SteinGate.radCvmProcessRel_pair_link_abs_bound -- SteinGate.CvM.CvMPairChainingAbsBound
#print axioms _root_.SteinGate.radCvmProcessRel_pair_link_bound -- SteinGate.CvM.CvMPairChainingBound
#print axioms _root_.SteinGate.cvm_kl_posthoc_fidi_clt -- SteinGate.CvM.CvMPostHocKL
#print axioms _root_.quantile_rounding_gap_summary -- SteinGate.CvM.CvMQuantileGridNotLipschitz
#print axioms _root_.quantileRound_cumF_approx -- SteinGate.CvM.CvMQuantileRoundConsistency
#print axioms _root_.SteinGate.ratCvMIndex_exhaustion_card_le -- SteinGate.CvM.CvMRatCvMIndexExhaustion
#print axioms _root_.SteinGate.cvmProcessRel_le_of_ratPoint_le_unconstrained -- SteinGate.CvM.CvMRationalApproxUnconstrained
#print axioms _root_.SteinGate.liftChar_orthogonal_distinct_sectors -- SteinGate.CvM.CvMSectorEigenbasisCompletion
#print axioms _root_.uniformGridPoint_close -- SteinGate.CvM.CvMUniformGridLipschitz
#print axioms _root_.SteinGate.cvmUniformResidual_tendsto -- SteinGate.CvM.CvMUniformResidualTendsto
#print axioms _root_.SteinGate.cornerFamily_vcDim_le -- SteinGate.CvM.CvMVCDimension
#print axioms _root_.SteinGate.tendsto_gaussian_edf_c0_mixing -- SteinGate.CvM.GeneralDCvMMixingEmbedding
#print axioms _root_.SteinGate.tendsto_multivariateGaussian_edf_allCorners_mixing -- SteinGate.CvM.GeneralDCvMMixingEmbeddingVector
#print axioms _root_.SteinGate.abs_sub_lt_of_grid_2d -- SteinGate.CvM.GridSandwich2D
#print axioms _root_.SteinGate.cgf_sum_blocks_le -- SteinGate.CvM.KBlockCgfChaining
#print axioms _root_.SteinGate.measurable_lagWeightedCvM -- SteinGate.CvM.LagWeightedCvM
#print axioms _root_.SteinGate.orbitAvg_blockSum_d2 -- SteinGate.CvM.OrbitBlockingCommutation
#print axioms _root_.SteinGate.map_sigmaFst_poissonProcessMeasure -- SteinGate.CvM.PoissonPointProcess
#print axioms _root_.SteinGate.measurable_restrictConfig -- SteinGate.CvM.PoissonPointProcessRestrict
#print axioms _root_.SteinGate.map_sigmaFst_restrictConfig_poissonProcessMeasure -- SteinGate.CvM.PoissonPointProcessRestrictCount
#print axioms _root_.SteinGate.map_restrictConfig_poissonProcessMeasure -- SteinGate.CvM.PoissonPointProcessRestrictFull
#print axioms _root_.SteinGate.map_reindex_restrict_pi_pattern -- SteinGate.CvM.PoissonPointProcessRestrictValue
#print axioms _root_.SteinGate.poisson_thinning_indep_general -- SteinGate.CvM.PoissonThinning
#print axioms _root_.SteinGate.cvmOperator_liftChar -- SteinGate.CvM.ReflectionDecomposition
#print axioms _root_.SteinGate.measureReal_abs_remainder_ge_le -- SteinGate.CvM.RemainderNegligibility
#print axioms _root_.SteinGate.hasSum_nu_minus_sq -- SteinGate.CvM.SectorEigenpairs
#print axioms _root_.SteinGate.tendsto_measureReal_exists_abs_ecdf_sub_cdf_ge_mixing -- SteinGate.EmpiricalProcess.MixingGC
#print axioms _root_.SteinGate.nestedCellFin_range_card_le -- SteinGate.GineNickl.GineNicklBracketCountingBound
#print axioms _root_.SteinGate.ossiander_single_scale_maximal_empiricalCDFInstance -- SteinGate.GineNickl.GineNicklEmpiricalCDFConcreteInstance
#print axioms _root_.SteinGate.integral_firstTerm_le_dyadic -- SteinGate.GineNickl.GineNicklFirstTermExpectation
#print axioms _root_.SteinGate.integral_abs_empiricalProcess_le_two_sqrt_mul -- SteinGate.GineNickl.GineNicklFirstTermExplicitConstant
#print axioms _root_.SteinGate.outerProb_firstTerm_le -- SteinGate.GineNickl.GineNicklFirstTermOuterProb
#print axioms _root_.SteinGate.gineNickl_fourthTerm_pointwise_le_of_nestedCell -- SteinGate.GineNickl.GineNicklFourthTermNestedCell
#print axioms _root_.SteinGate.outerProb_fourthTerm_le -- SteinGate.GineNickl.GineNicklFourthTermOuterProb
#print axioms _root_.SteinGate.sum_Ico_le_two_mul_of_le_geometric -- SteinGate.GineNickl.GineNicklGeometricSummation
#print axioms _root_.SteinGate.outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF -- SteinGate.GineNickl.GineNicklMaximalTail
#print axioms _root_.SteinGate.outerProb_finset_sup'_gt_le_of_hasSubgaussianMGF_of_card_le -- SteinGate.GineNickl.GineNicklMaximalTailCountingBound
#print axioms _root_.SteinGate.nestedCell_subset_cell -- SteinGate.GineNickl.GineNicklNestedPartition
#print axioms _root_.SteinGate.abs_sub_le_nestedCellOscillation -- SteinGate.GineNickl.GineNicklOscillationMonotone
#print axioms _root_.SteinGate.integral_fourthTerm_sum_le_geometric -- SteinGate.GineNickl.GineNicklRemainingTermsExpectation
#print axioms _root_.SteinGate.tendsto_outerProb_secondTermEvent -- SteinGate.GineNickl.GineNicklSecondTermOuterProbLimit
#print axioms _root_.SteinGate.outerProb_fourthTerm_union_le_geometric -- SteinGate.GineNickl.GineNicklTermSummation
#print axioms _root_.SteinGate.gineNickl_thirdTerm_pointwise_le_of_nestedCell -- SteinGate.GineNickl.GineNicklThirdTermNestedCell
#print axioms _root_.SteinGate.outerProb_thirdTerm_le -- SteinGate.GineNickl.GineNicklThirdTermOuterProb
#print axioms _root_.SteinGate.integral_finset_sup'_le_of_hasSubgaussianMGF -- SteinGate.GineNickl.JensenLog
#print axioms _root_.SteinGate.ossiander_chaining_tightness -- SteinGate.GineNickl.OssianderMultiLevelInstance
#print axioms _root_.SteinGate.symmetrization_chebyshev_outer -- SteinGate.GineNickl.Symmetrization
#print axioms _root_.SteinGate.FixedEndCylinder.large_part_ne_zero -- SteinGate.LeeYang.LeeYangFixedEndCoverLarge
#print axioms _root_.SteinGate.FixedEndCylinder.m2SampleBoxes_Qleft_ne_zero -- SteinGate.LeeYang.LeeYangFixedEndInvariantM2Boxes
#print axioms _root_.SteinGate.FixedEndCylinder.sampleScaledBoxes_Qleft_ne_zero -- SteinGate.LeeYang.LeeYangFixedEndInvariantScaledBoxes
#print axioms _root_.SteinGate.covariance_prod_law_of_total -- SteinGate.MassartDudley.EfronSteinBoundedDifference
#print axioms _root_.SteinGate.massartIab_claim_iii_unconditional -- SteinGate.MassartDudley.MassartIabIntegrability
#print axioms _root_.SteinGate.massart_lemma_1_40 -- SteinGate.MassartDudley.MassartLemma140
#print axioms _root_.SteinGate.probToIjJj -- SteinGate.MassartDudley.VolumeOfHittingRegion
#print axioms _root_.SteinGate.d2_cert0_wf -- SteinGate.Numerics.D2CellMassCertificate
#print axioms _root_.SteinGate.natLinConv_eval_l1 -- SteinGate.Numerics.ExactConvolutionCRTFixture
#print axioms _root_.SteinGate.crossCheckCert_pHiFast -- SteinGate.Numerics.FastFoldedConvolutionFixtures
#print axioms _root_.SteinGate.radix2_roundtrip_practical -- SteinGate.Numerics.Radix2NTTFixtures
#print axioms _root_.SteinGate.RationalCongruenceCertificate.verify_sound -- SteinGate.Numerics.RationalCongruence
#print axioms _root_.SteinGate.ratSqrtHi_sq_ge -- SteinGate.Numerics.RationalSqrtBound
#print axioms _root_.SteinGate.lattice_le_expDecay_twoSided -- SteinGate.RioMixingCovariance.LatticeExpDecayMixing
#print axioms _root_.SteinGate.expDecayMixing_dependent_lattice -- SteinGate.RioMixingCovariance.LatticeShellCounting
#print axioms _root_.SteinGate.hgeom_trivial_origin -- SteinGate.RioMixingCovariance.TrivialContraction
#print axioms _root_.SteinGate.group_randomization_valid_of_event_defect -- SteinGate.Spatial.ApproximateGroupRandomization
#print axioms _root_.SteinGate.mse_eq_crossMse -- SteinGate.Spatial.BLUP
#print axioms _root_.SteinGate.cyclic_block_calibration_size_control -- SteinGate.Spatial.BlockPermutationCyclicCalibration
#print axioms _root_.SteinGate.blockAction_law_invariant -- SteinGate.Spatial.BlockPermutationInvariance
#print axioms _root_.SteinGate.groupPermPValue_size_control -- SteinGate.Spatial.BlockPermutationRankUniformity
#print axioms _root_.SteinGate.blockPermPValue_size_control -- SteinGate.Spatial.BlockPermutationSizeControl
#print axioms _root_.SteinGate.blockPermPValue_size_control_unconditional -- SteinGate.Spatial.BlockPermutationTieRobust
#print axioms _root_.SteinGate.chainingSum_residual_tendsto -- SteinGate.Spatial.Chaining.ChainingSum
#print axioms _root_.SteinGate.netCard_le -- SteinGate.Spatial.Chaining.Index
#print axioms _root_.SteinGate.tightness_pointwise_triangle -- SteinGate.Spatial.Chaining.Tightness
#print axioms _root_.SteinGate.weakConvergence_fd -- SteinGate.Spatial.Chaining.WeakConvergence
#print axioms _root_.SteinGate.groupAllStats_exch_swap -- SteinGate.Spatial.FiniteGroupMonteCarlo
#print axioms _root_.SteinGate.clockSlice_hybridAction -- SteinGate.Spatial.HybridBlockSpatialAction
#print axioms _root_.SteinGate.hybridBlockSpatial_calibration_of_perm_shift_invariant -- SteinGate.Spatial.HybridBlockSpatialCalibration
#print axioms _root_.SteinGate.hybridAction_law_invariant_of_perm_shift_invariant -- SteinGate.Spatial.HybridBlockSpatialInvariance
#print axioms _root_.SteinGate.EquivalentMeasures.ae_eq_of_ae_eq_right -- SteinGate.Spatial.MeasureEquivalence
#print axioms _root_.SteinGate.hybridBlockSpatial_approximate_calibration -- SteinGate.Spatial.RandomizationCouplingTransfer
#print axioms _root_.SteinGate.stein_ratio_bounded -- SteinGate.Spatial.SteinAsymptoticEquivalence
#print axioms _root_.SteinGate.finiteCube_randomization_valid -- SteinGate.Spatial.ThreeDShiftAtomless
#print axioms _root_.SteinGate.YangMills.UniformClustering.exponentialDecay -- SteinGate.YangMills.Axioms
#print axioms _root_.SteinGate.YangMills.gibbsMeasure_gaugeInvariant -- SteinGate.YangMills.GaugeMeasure
#print axioms _root_.SteinGate.YangMills.wilsonAction_gaugeInvariant -- SteinGate.YangMills.Lattice
#print axioms _root_.SteinGate.YangMills.osForm_conj_symm -- SteinGate.YangMills.OSForm
#print axioms _root_.SteinGate.YangMills.charCombo_finiteReflectionPositive -- SteinGate.YangMills.Reflection.CharCombo
#print axioms _root_.SteinGate.YangMills.charCombo_of_convolution -- SteinGate.YangMills.Reflection.Convolution
#print axioms _root_.SteinGate.YangMills.finiteReflectionPositive_iff_posSemidef -- SteinGate.YangMills.Reflection.Finite
#print axioms _root_.SteinGate.YangMills.slabBase_spatialLinkReflect -- SteinGate.YangMills.Reflection.Slab
#print axioms _root_.SteinGate.YangMills.slabEdgeReflect_reverse_comm -- SteinGate.YangMills.Reflection.SlabEdge
#print axioms _root_.SteinGate.YangMills.osPairing_nonneg -- SteinGate.YangMills.Reflection.Splitting
#print axioms _root_.SteinGate.YangMills.slabAction_concrete_eq_Splus_add_Splus_add_crossing -- SteinGate.YangMills.Reflection.WilsonSlab
#print axioms _root_.SteinGate.YangMills.z2Reflection_ne_id -- SteinGate.YangMills.Reflection.Z2
#print axioms _root_.SteinGate.YangMills.zn_charCombo -- SteinGate.YangMills.Reflection.ZN
#print axioms _root_.SteinGate.YangMills.suWilsonLoop_gaugeInvariant -- SteinGate.YangMills.SU
#print axioms _root_.SteinGate.YangMills.gibbsMeasure_gaugeInvariant_su_haar -- SteinGate.YangMills.SUMeasure
#print axioms _root_.SteinGate.YangMills.toyTransferOperator_isSelfAdjoint -- SteinGate.YangMills.Transfer.FiniteGap
#print axioms _root_.SteinGate.YangMills.toyTransferMatrix_isSymm -- SteinGate.YangMills.Transfer.FiniteToy
#print axioms _root_.SteinGate.YangMills.GappedTransferOperator.abs_correlation_le -- SteinGate.YangMills.Transfer.Gap
#print axioms _root_.SteinGate.YangMills.hasMassGapWith_of_transfer -- SteinGate.YangMills.Transfer.MassGap

-- General-d CSR O(n^2 d) product formula, d=1 regression, and Chiu-Liu symmetric discrepancy
#print axioms _root_.SteinGate.pairFactorAvg_eq_prod
#print axioms _root_.SteinGate.crossFactorAvg_eq_prod
#print axioms _root_.SteinGate.omegaBarSqD_product_formula
#print axioms _root_.SteinGate.omegaBarSqD_d1_eq_cvmAtCorner_c0
#print axioms _root_.SteinGate.cvmAtCorner_d1_c1_eq_c0
#print axioms _root_.SteinGate.omegaBarSqD_d1_eq_classical
#print axioms _root_.SteinGate.omegaBarSqD_eq_sdSq_div
#print axioms _root_.SteinGate.statistic_eq_scaled_sdSq
#print axioms _root_.SteinGate.statistic_eq_scaled_sdSq_ae
#print axioms _root_.SteinGate.sdKernel_integral
#print axioms _root_.SteinGate.sdKernel_double_integral
#print axioms _root_.SteinGate.sdSq_eq_kernel_quadratic_form
#print axioms _root_.SteinGate.statistic_eq_scaled_kernel_quadratic_form

-- General-d CSR exact null mean, EDF moments, omnibus cube positivity, PIT invariance, and copula counterexample
#print axioms _root_.SteinGate.dataMeasure_eq_cvmSampleMeasure
#print axioms _root_.SteinGate.integral_edf_eq_pCorner
#print axioms _root_.SteinGate.integral_edf_sq_eq
#print axioms _root_.SteinGate.integral_cvmAtCorner_eq
#print axioms _root_.SteinGate.exact_null_mean
#print axioms _root_.SteinGate.eq_nu_of_cdf_agree
#print axioms _root_.SteinGate.lowCorner_ae_of_pop_eq_zero
#print axioms _root_.SteinGate.popOmegaBarSqDFull_pos_of_ne_uniform
#print axioms _root_.SteinGate.consistency_ae_of_ne_uniform
#print axioms _root_.SteinGate.rejectCvM_consistent_of_ne_uniform
#print axioms _root_.SteinGate.exists_origin_invariant_cvm_test
#print axioms _root_.SteinGate.map_cdf_eq_uniform
#print axioms _root_.SteinGate.pi_map_cdf_eq_nu
#print axioms _root_.SteinGate.sample_pit_eq_dataMeasure
#print axioms _root_.SteinGate.pit_rejection_prob_eq
#print axioms _root_.SteinGate.pit_cvm_tail_eq
#print axioms _root_.SteinGate.copula_counterexample_integral

-- P12 k-field extension: d-field multivariate independence CvM (empirical rank-count & continuum closed forms)
#print axioms _root_.SteinGate.dFieldJointEdf_eq_jointRankCount
#print axioms _root_.SteinGate.dFieldMargEdf_eq_rankCount
#print axioms _root_.SteinGate.dFieldBkrStat_computing_formula
#print axioms _root_.SteinGate.dFieldBkrStat_nonneg
#print axioms _root_.SteinGate.dFieldBkrStat_le_one
#print axioms _root_.SteinGate.dFieldBkrStat_d2_eq_bkrStat
#print axioms _root_.SteinGate.dFieldBkrStat_comp_strictMono
#print axioms _root_.SteinGate.dFieldJointRankCount_eq_of_comonotone
#print axioms _root_.SteinGate.dFieldBkrStat_eq_zero_of_product_ranks
#print axioms _root_.SteinGate.dField_integral_jointThreshold_eq_prod_of_iIndepFun
#print axioms _root_.SteinGate.dField_integral_jointIndicator_eq_prod_of_iIndepFun
#print axioms _root_.SteinGate.dField_integral_jointRankCount_eq_of_iIndepFun
#print axioms _root_.SteinGate.dField_integral_jointEdf_eq_prod_of_iIndepFun
#print axioms _root_.SteinGate.identDistrib_dField_perm_of_iIndepFun
#print axioms _root_.SteinGate.identDistrib_dFieldStat_perm_of_iIndepFun
#print axioms _root_.SteinGate.identDistrib_dFieldBkrStat_perm_of_iIndepFun
#print axioms _root_.SteinGate.dFieldCubeJointEdf_eq_edf
#print axioms _root_.SteinGate.integral_dFieldCubeJointEdf_sq
#print axioms _root_.SteinGate.integral_dFieldCubeJointEdf_mul_prod_margEdf
#print axioms _root_.SteinGate.integral_dFieldCubeMargEdf_prod_sq
#print axioms _root_.SteinGate.dFieldContIndepCvM_computing_formula

-- Spatial CvM test family closed forms, reductions, reflection invariance, irregular windows & Monte Carlo validity
#print axioms _root_.SteinGate.integral_edf_mul_edf_gen
#print axioms _root_.SteinGate.twoSampleCvmAtCorner_computing_formula
#print axioms _root_.SteinGate.omegaBarSqDTwoSample_computing_formula
#print axioms _root_.SteinGate.omegaBarSqDTwoSample_product_formula
#print axioms _root_.SteinGate.twoSampleCvmAtCorner_reflect
#print axioms _root_.SteinGate.omegaBarSqDTwoSample_reflection_invariant
#print axioms _root_.SteinGate.kSampleCvmAtCorner_eq_sum_twoSample
#print axioms _root_.SteinGate.omegaBarSqDKSample_eq_sum_twoSample
#print axioms _root_.SteinGate.omegaBarSqDKSample_product_formula
#print axioms _root_.SteinGate.omegaBarSqDKSample_reflection_invariant
#print axioms _root_.SteinGate.InCube_toroidalShiftDataset
#print axioms _root_.SteinGate.stationarityCvmAtCorner_eq_sum_twoSample
#print axioms _root_.SteinGate.omegaBarSqDStationarity_eq_sum_twoSample
#print axioms _root_.SteinGate.omegaBarSqDStationarity_product_formula
#print axioms _root_.SteinGate.omegaBarSqDChangePoint_eq_twoSample
#print axioms _root_.SteinGate.omegaBarSqDChangePoint_product_formula
#print axioms _root_.SteinGate.omegaBarSqDChangePoint_reflection_invariant
#print axioms _root_.SteinGate.conditionalBkrStat_computing_formula
#print axioms _root_.SteinGate.monteCarlo_pValue_size_control
#print axioms _root_.SteinGate.monteCarlo_test_valid
#print axioms _root_.SteinGate.bracketing_cover
#print axioms _root_.SteinGate.bracketing_number_le
#print axioms _root_.SteinGate.pW_eq_ratio
#print axioms _root_.SteinGate.pW_unitCube
#print axioms _root_.SteinGate.cvmAtCornerW_unitCube
#print axioms _root_.SteinGate.omegaWD_unitCube
#print axioms _root_.SteinGate.integral_edf_window
#print axioms _root_.SteinGate.integral_edf_sq_window
#print axioms _root_.SteinGate.measurable_omegaWD
#print axioms _root_.SteinGate.integral_cvmAtCornerW
#print axioms _root_.SteinGate.exact_window_null_mean
#print axioms _root_.SteinGate.window_monteCarlo_valid

-- Numerical, Symmetry, Bracketing/Lattice/Mixing Extensions, and Proper Test Existence
#print axioms _root_.SteinGate.exact_null_mean_d1
#print axioms _root_.SteinGate.exact_null_mean_d2
#print axioms _root_.SteinGate.exact_null_mean_d3
#print axioms _root_.SteinGate.sdKernel_double_integral_d1
#print axioms _root_.SteinGate.sdKernel_double_integral_d2
#print axioms _root_.SteinGate.sdKernel_double_integral_d3
#print axioms _root_.SteinGate.exact_sdSq_null_mean
#print axioms _root_.SteinGate.omegaBarSqD_single_point_origin
#print axioms _root_.SteinGate.omegaBarSqD_single_point_origin_pos
#print axioms _root_.SteinGate.InCube_permCoordsSample
#print axioms _root_.SteinGate.InCube_permSample
#print axioms _root_.SteinGate.omegaBarSqD_permCoords_invariant
#print axioms _root_.SteinGate.sdSq_permCoords_invariant
#print axioms _root_.SteinGate.omegaBarSqD_hyperoctahedral_invariant
#print axioms _root_.SteinGate.omegaBarSqD_permSample_invariant
#print axioms _root_.SteinGate.omegaBarSqDTwoSample_permCoords_invariant
#print axioms _root_.SteinGate.omegaBarSqDTwoSample_hyperoctahedral_invariant
#print axioms _root_.SteinGate.omegaBarSqDKSample_permCoords_invariant
#print axioms _root_.SteinGate.dFieldBkrStat_permFields_invariant
#print axioms _root_.SteinGate.dFieldContIndepCvM_permCoords_invariant
#print axioms _root_.SteinGate.dFieldContIndepCvM_permSample_invariant
#print axioms _root_.SteinGate.cvmBracketingEntropyBound_nonneg
#print axioms _root_.SteinGate.bracketing_entropy_le
#print axioms _root_.SteinGate.bracketing_L2_sq_le
#print axioms _root_.SteinGate.InCube_latticeSample
#print axioms _root_.SteinGate.InCube_midpointLatticeSample
#print axioms _root_.SteinGate.latticePoint_toroidalShift
#print axioms _root_.SteinGate.abs_pairFactorAvg_sub_le
#print axioms _root_.SteinGate.abs_crossFactorAvg_sub_le
#print axioms _root_.SteinGate.abs_omegaBarSqD_sub_le_of_linf
#print axioms _root_.SteinGate.abs_omegaBarSqD_midpointLattice_sub_le
#print axioms _root_.SteinGate.abs_cov_cvmInd_le_four_alpha
#print axioms _root_.SteinGate.cvm_mixing_empirical_variance_le
#print axioms _root_.SteinGate.measurable_twoSampleCvmAtCorner
#print axioms _root_.SteinGate.measurable_omegaBarSqDTwoSample
#print axioms _root_.SteinGate.measurable_omegaBarSqDKSample
#print axioms _root_.SteinGate.measurable_toroidalShiftDataset
#print axioms _root_.SteinGate.measurable_omegaBarSqDStationarity
#print axioms _root_.SteinGate.measurable_omegaBarSqDChangePoint
#print axioms _root_.SteinGate.measurable_dFieldContIndepCvM
#print axioms _root_.SteinGate.omegaBarSqDTwoSample_pos_witness
#print axioms _root_.SteinGate.dFieldBkrStat_pos_witness_d2
#print axioms _root_.SteinGate.exists_proper_twoSample_cvm_test
#print axioms _root_.SteinGate.exists_proper_kSample_cvm_test
#print axioms _root_.SteinGate.exists_proper_dField_indep_cvm_test
#print axioms _root_.SteinGate.exists_proper_stationarity_cvm_test
#print axioms _root_.SteinGate.exists_proper_changePoint_cvm_test
#print axioms _root_.SteinGate.exists_proper_window_csr_cvm_test

-- Cross-family connections & Stage V Donsker / Bracketing-Entropy Bridge
#print axioms _root_.SteinGate.lowerCorner_eq_c0
#print axioms _root_.SteinGate.dFieldContIndepCvM_eq_copulaCvm
#print axioms _root_.SteinGate.copulaCvm_indepProduct_eq_cvmAtCorner_c0
#print axioms _root_.SteinGate.omegaBarSqDTwoSample_eq_sdKernel_mmd
#print axioms _root_.SteinGate.omegaBarSqDIntensity_eq_omegaBarSqD
#print axioms _root_.SteinGate.InCube_pitPointSample
#print axioms _root_.SteinGate.omegaBarSqDIntensity_product_formula
#print axioms _root_.SteinGate.copulaCornerTransform_lowerCorner
#print axioms _root_.SteinGate.copulaCornerTransform_involutive
#print axioms _root_.SteinGate.cvmBracketCount_ge_one
#print axioms _root_.SteinGate.cvmBracketingEntropy_integrableOn
#print axioms _root_.SteinGate.cvm_donsker_bracketing_entropy_finite
#print axioms _root_.SteinGate.cvmInd_orthantIndex
#print axioms _root_.SteinGate.cornerCdf_orthantIndex
#print axioms _root_.SteinGate.cornerCdf_marginalOrthantIndex
#print axioms _root_.SteinGate.edf_marginalOrthantIndex_eq_dFieldCubeMargEdf
#print axioms _root_.SteinGate.measurable_orthantInd
#print axioms _root_.SteinGate.orthantInd_mul_eq_inf
#print axioms _root_.SteinGate.variance_inner_orthantEmpVec
