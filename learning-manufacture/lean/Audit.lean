import GoldKey
import Plurality
import SwitchFree
import ArrowPair
import ForestCover
import PeelCover
import CspGadget
import CspGadgetMajXor
import CspGadgetFilters
import SwitchRadius
import SwitchRandom
import OrderDegeneracy
import OrderHamilton
import Deniability
import Perceptron
import HingeSGD
import MinibatchSGD
import Pegasos
import BiasSGD
import ForgerySIS
import OwnerCheck
import ZeroPort
import Headline
import General
import HardHalf
import HardHalfSize
import HardHalfExpansion
import HardHalfScaffold
import Universal
import TreeResLin
import TreeResLinBound
import TreeResLinBarrier
import TreeResLinMain
import TreeResLinScaffold
import NativeCells
import NativeGadget
import NativeGadgetScaffold
import NativeHonest
import NetFront
import NativeInterface
import PCBasic
import PCReduce
import PCExpander
import LemmaG
import LemmaGRandom
import LemmaGScaffold
import MajXor
import PCSubst
import MajXorPC
import MajXorRandom
import MajXorScaffold
import Oracle
import LawReduce
import LawCapped
import LawBands
import LawPreload
import LawGadget
import LawHub
import BraunPort
import BraunSep
import BraunGlue
import BraunResLin
import BraunDensity
import BraunMain
import BraunMajXor
import BraunLinear
import BraunLinearMain
import BraunLinearRandom
import StatementProof
import Statement
import StrongClique
import MonoSwitch
import MonoClique
import MonoNet
import MonoPoly
import NegPoly
import FischPoly
import PangBridge
import ReceiptFree
import PresenceHard
import PresenceAbsence
import PresenceTypical
import RegularRandom
import SliceBand
import ForcingSwitch
import LatinHost
import SliceCircuit
import ArrowInvariant
import LinearInvariant
import WalkInvariant
import GadgetCurriculum
import RankClosure
import RankBounds
import UniversalPair
import DegreeDesign
import PinnedSplit
import LessonSwitch
import ACCircuit
import CircuitTransfer
import CircuitRungs
import SpineProof
import Spine
import HostMap
import KUniform
import PeelCap
import OddRun
import DeMorgan
import OddRunFormula
import PeelScale
import TwoHost
import CoreDeficiency
import CutTransition
import ImageBridge
import AffineSelect
import AffineLocal
import AffineCover
import DegreeTwoLocal
import BergeLocal
import MatchingLocal
import CostLocal
import DihedralTwin
import SliceDegree
import ImageRung
import InversionRung
import WordRung
import WireTriangle
import WordGauge
import PlantedRectangle
import Lindsey
import BitResolution
import TwoWorlds
import ParityWitness
import UniqueBit
import Compilation
import SelfReduction
import FreeFamily
import TableBound
import AndFourier
import DesignedGadgets
import ClauseGadget
import RepairBound
import BallDecoder
import AnchorCube
import PortInversion
import CosetReading
import BeyondQuadratic
import FourLetters
import MaskCubes
import DirectProduct
import PlantedReads
import CrossNormal
import OrbitPivots
import RobustRigidity
import RootSampling
import OneSample
import ChunkThreshold
import DerivedWord
import DegreeFourLocal
import CubicFailure
import FibreComparison
import CubeChains
import ReservedMasks
import ThreeCycleWords
import ProductFibre
import PrivatePeeling
import MajorityTransfer
import TriSumHost
import TriSumCount
import TriSumTail
import TriSumFibre
import TriSumRate
import TriSumReduction
import MajorityWindow
import MajorityShapes
import MajorityWeight
import MajorityBlock
import MajorityMultiply
import MajoritySpan
import MajorityCorrelation
import TriSumCorrelation
import MajorityDepth
import MajorityVote
import TriSumFormula
import TriSumSignal
import TriSumPlan
import TriSumBall
import TriSumRouting
import TriSumExplicit
import DisjointEvents
import EventBounds
import MarkedRows
import MarkedFailure
import FixedSample
import SampleCost
import MarkedHost
import RowDistance
import FreshRow
import BallSize
import BallCollisions
import PinGeometry
import GeometryLimit
import BallRoles
import BuildPlan
import BranchSupport
import RouteWitness
import RowCoins
import HostRouting
import RandomTriSum
import RankedBall
import ConeMoves
import ModularFrame
import CoverWalk
import CoverGirth
import CoverIndex
import ExplicitTriSum
import AccessModel
import AccessProgram
import GrowingTheoremA
import TripleDistance
import TriplePacket
import TripleFibre
import TriplePlan
import TriplePermutation
import TripleProjection
import TripleHybrid
import TripleGirth
import TripleWalk
import TripleSheets
import TripleDigits
import TripleCover
import TripleLengths
import ExplicitTriple
import TripleConfig
import TripleSwap
import TripleCounting
import TriplePeel
import TripleRisk
import TripleTail
import TripleCollision
import TripleExceptions
import TripleWindow
import RandomTriple
import TripleAccess
import TripleProgram
import TripleIndex
import GrowingTheoremB
import CubeBranch
import CubePlan
import CubeConditional
import CubePermutation
import CubeProjection
import CubeCover
import CubeMatching
import CubeLaw
import CubeGlue
import CubeWord
import CubeCore
import CubeLayout
import CubeRead
import CubePorts
import CubeWire
import CubeHost
import CubeSeed
import CubeImage
import CubeEstimate
import CubeParameters
import GrowingTheoremC
import BooleanQuadratic
import FiveRows
import WalshFamily
import PrivateLabels
import MeanGap
import BoundedTests
import AlphabetTests
import MeanLower
import Sublinear
import SmallSupports
import PhaseTransfer
import LocalMean
import PrivateProducts
import ShortParity
import FibreMass
import LabelSupport
import QuadraticSpectrum
import GrowingQuadratics
import SpectralReduction
import PolarCover
import ProductCodegree
import PinnedCount
import ClosedCount
import PinRisk
import RankThreshold
import RankMean

/-! # Axiom audit

Every declaration of this package must depend only on the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. A `sorry` shows up as `sorryAx` and fails the build. -/

open Lean Elab Command

/-- The axioms a proof in this package may use. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The modules whose declarations are audited. -/
def auditedModules : List Name := [`OrderNecessity, `General, `OrderGoldreich, `OrderGoldreichL, `GoldKey, `Plurality, `SwitchFree, `ArrowPair, `ForestCover, `PeelCover, `CspGadget, `CspGadgetMajXor, `CspGadgetFilters, `OrderDegeneracy, `OrderHamilton, `Deniability, `Perceptron, `HingeSGD, `MinibatchSGD, `Pegasos, `BiasSGD, `ForgerySIS, `OwnerCheck, `ZeroPort, `Headline, `HardHalf, `HardHalfSize, `HardHalfExpansion, `HardHalfScaffold, `Universal, `TreeResLin, `TreeResLinBound, `TreeResLinBarrier, `TreeResLinMain, `TreeResLinScaffold, `NativeCells, `NativeGadget, `NativeGadgetScaffold, `PCBasic, `PCReduce, `PCExpander, `LemmaG, `LemmaGRandom, `LemmaGScaffold, `MajXor, `PCSubst, `MajXorPC, `MajXorRandom, `MajXorScaffold, `Oracle, `NativeHonest, `NetFront, `NativeInterface, `BraunPort, `BraunPort.AffineBlockRestriction, `BraunPort.AffineClauseCompression, `BraunPort.AffineClauseRegistry, `BraunPort.AffineClauseResolution, `BraunPort.AffineClauseWeakening, `BraunPort.AffineDAGRegistry, `BraunPort.AffineFamilyRemovalWithUnits, `BraunPort.AffineForm, `BraunPort.AffineLiteralProduct, `BraunPort.AffineRestrictionIdeal, `BraunPort.AffineSystemLinearAlgebra, `BraunPort.BinaryAffineZeroCover, `BraunPort.BinarySemanticAffineCover, `BraunPort.BitPHPClauseTransfer, `BraunPort.BitPHPInitialBridge, `BraunPort.BooleanReduction, `BraunPort.CompactBitDecoder, `BraunPort.CoordinateRestrictionIdeal, `BraunPort.FiniteAffineCoordinates, `BraunPort.FiniteAffinePolynomial, `BraunPort.FiniteAffineSpan, `BraunPort.FreshENSBlock, `BraunPort.GenericAffineSubspaceConsequence, `BraunPort.GenericCNFSubspaceCriterion, `BraunPort.LowRankENS, `BraunPort.MpTelescoping, `BraunPort.OrdinaryRestrictionDimension, `BraunPort.PolynomialCalculus, `BraunPort.PolynomialCalculusReuse, `BraunPort.PolynomialCalculusSubstitution, `BraunSep, `BraunGlue, `BraunResLin, `BraunDensity, `BraunMain, `BraunMajXor, `BraunLinear, `BraunLinearMain, `BraunLinearRandom, `StrongClique, `MonoSwitch, `MonoClique, `MonoNet, `MonoPoly, `NegPoly, `FischPoly, `PangBridge, `ResXor.Core, `ResXor.Basic, `ResXor.PangV2, `ResXor.PencilRank, `ResXor.PencilScope, `ResXor.Approx, `ResXor.LeadingTerms, `ResXor.DownsetLYM, `ResXor.MLBasis, `ResXor.Annihilator, `ResXor.Simulation, `ResXor.StdLink, `ResXor.Main, `LawReduce, `LawCapped, `LawBands, `LawPreload, `LawGadget, `LawHub, `StatementProof, `Statement, `SwitchRadius, `SwitchRandom, `ReceiptFree, `PresenceHard, `PresenceAbsence, `RegularRandom, `SliceBand, `ForcingSwitch, `LatinHost, `SliceCircuit, `ArrowInvariant, `LinearInvariant, `WalkInvariant, `GadgetCurriculum, `RankClosure, `RankBounds, `UniversalPair, `DegreeDesign, `PinnedSplit, `LessonSwitch, `ACCircuit, `CircuitTransfer, `CircuitRungs, `SpineProof, `Spine, `PresenceTypical, `HostMap, `KUniform, `PeelCap, `OddRun, `DeMorgan, `OddRunFormula, `PeelScale, `TwoHost, `CoreDeficiency, `CutTransition, `ImageBridge, `AffineSelect, `AffineLocal, `AffineCover, `DegreeTwoLocal, `BergeLocal, `MatchingLocal, `CostLocal, `DihedralTwin, `SliceDegree, `ImageRung, `InversionRung, `WordRung, `WireTriangle, `WordGauge, `PlantedRectangle, `Lindsey, `BitResolution, `TwoWorlds, `ParityWitness, `UniqueBit, `Compilation, `SelfReduction, `FreeFamily, `TableBound, `AndFourier, `DesignedGadgets, `ClauseGadget, `RepairBound, `BallDecoder, `AnchorCube, `PortInversion, `CosetReading, `BeyondQuadratic, `FourLetters, `MaskCubes, `DirectProduct, `PlantedReads, `CrossNormal, `OrbitPivots, `RobustRigidity, `RootSampling, `OneSample, `ChunkThreshold, `DerivedWord, `DegreeFourLocal, `BooleanQuadratic, `FiveRows, `WalshFamily, `PrivateLabels, `MeanGap, `BoundedTests, `AlphabetTests, `MeanLower, `Sublinear, `SmallSupports, `PhaseTransfer, `LocalMean, `PrivateProducts, `ShortParity, `FibreMass, `LabelSupport, `QuadraticSpectrum, `GrowingQuadratics, `SpectralReduction, `PolarCover, `ProductCodegree, `PinnedCount, `ClosedCount, `PinRisk, `RankThreshold, `RankMean, `CubicFailure, `FibreComparison, `CubeChains, `ReservedMasks, `ThreeCycleWords, `ProductFibre, `PrivatePeeling, `MajorityTransfer, `TriSumHost, `TriSumCount, `TriSumTail, `TriSumFibre, `TriSumRate, `TriSumReduction, `MajorityWindow, `MajorityShapes, `MajorityWeight, `MajorityBlock, `MajorityMultiply, `MajoritySpan, `MajorityCorrelation, `TriSumCorrelation, `MajorityDepth, `MajorityVote, `TriSumFormula, `TriSumSignal, `TriSumPlan, `TriSumBall, `TriSumRouting, `TriSumExplicit, `DisjointEvents, `EventBounds, `MarkedRows, `MarkedFailure, `FixedSample, `SampleCost, `MarkedHost, `RowDistance, `FreshRow, `BallSize, `BallCollisions, `PinGeometry, `GeometryLimit, `BallRoles, `BuildPlan, `BranchSupport, `RouteWitness, `RowCoins, `HostRouting, `RandomTriSum, `RankedBall, `ConeMoves, `ModularFrame, `CoverWalk, `CoverGirth, `CoverIndex, `ExplicitTriSum, `AccessModel, `AccessProgram, `GrowingTheoremA, `TripleDistance, `TriplePacket, `TripleFibre, `TriplePlan, `TriplePermutation, `TripleProjection, `TripleHybrid, `TripleGirth, `TripleWalk, `TripleSheets, `TripleDigits, `TripleCover, `TripleLengths, `ExplicitTriple, `TripleConfig, `TripleSwap, `TripleCounting, `TriplePeel, `TripleRisk, `TripleTail, `TripleCollision, `TripleExceptions, `TripleWindow, `RandomTriple, `TripleAccess, `TripleProgram, `TripleIndex, `GrowingTheoremB, `CubeBranch, `CubePlan, `CubeConditional, `CubePermutation, `CubeProjection, `CubeCover, `CubeMatching, `CubeLaw, `CubeGlue, `CubeWord, `CubeCore, `CubeLayout, `CubeRead, `CubePorts, `CubeWire, `CubeHost, `CubeSeed, `CubeImage, `CubeEstimate, `CubeParameters, `GrowingTheoremC]

/-- Fails unless every declaration of the audited modules uses only allowed axioms. -/
elab "#audit_project" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? c then
      if auditedModules.contains (env.header.moduleNames[idx.toNat]!) then
        let axs ← liftCoreM (collectAxioms c)
        count := count + 1
        for a in axs do
          unless allowedAxioms.contains a do bad := bad.push (c, a)
  if bad.isEmpty then
    logInfo m!"Audit: {count} declarations checked; only propext, Classical.choice, Quot.sound."
  else
    throwError m!"Audit failed: non-standard axioms {bad.toList}"

#audit_project
