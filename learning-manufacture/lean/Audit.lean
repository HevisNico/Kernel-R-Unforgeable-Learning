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
import GrowingTheoremC
import CubeParameters
import CubeEstimate
import CubeImage
import CubeSeed
import CubeHost
import CubeWire
import CubePorts
import CubeRead
import CubeLayout
import CubeCore
import CubeWord
import CubeGlue
import CubeLaw
import CubeMatching
import CubeCover
import CubeProjection
import CubePermutation
import CubeConditional
import CubePlan
import CubeBranch
import GrowingTheoremB
import TripleIndex
import TripleProgram
import TripleAccess
import RandomTriple
import TripleWindow
import TripleExceptions
import TripleCollision
import TripleTail
import TripleRisk
import TriplePeel
import TripleCounting
import TripleSwap
import TripleConfig
import ExplicitTriple
import TripleLengths
import TripleCover
import TripleDigits
import TripleSheets
import TripleWalk
import TripleGirth
import TripleHybrid
import TripleProjection
import TriplePermutation
import TriplePlan
import TripleFibre
import TriplePacket
import TripleDistance
import GrowingTheoremA
import AccessProgram
import AccessModel
import ExplicitTriSum
import CoverIndex
import CoverGirth
import CoverWalk
import ModularFrame
import ConeMoves
import RankedBall
import RandomTriSum
import HostRouting
import RowCoins
import RouteWitness
import BranchSupport
import BuildPlan
import BallRoles
import GeometryLimit
import PinGeometry
import BallCollisions
import BallSize
import FreshRow
import RowDistance
import MarkedHost
import SampleCost
import FixedSample
import MarkedFailure
import MarkedRows
import EventBounds
import DisjointEvents
import TriSumExplicit
import TriSumRouting
import TriSumBall
import TriSumPlan
import TriSumSignal
import TriSumFormula
import MajorityVote
import MajorityDepth
import TriSumCorrelation
import MajorityCorrelation
import MajoritySpan
import MajorityMultiply
import MajorityBlock
import MajorityWeight
import MajorityShapes
import MajorityWindow
import TriSumReduction
import TriSumRate
import TriSumFibre
import TriSumTail
import TriSumCount
import TriSumHost
import MajorityTransfer
import PrivatePeeling
import ProductFibre
import ThreeCycleWords
import ReservedMasks
import CubeChains
import FibreComparison
import CubicFailure

/-! # Axiom audit

Every declaration of this package must depend only on the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. A `sorry` shows up as `sorryAx` and fails the build. -/

open Lean Elab Command

/-- The axioms a proof in this package may use. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The modules whose declarations are audited. -/
def auditedModules : List Name := [`OrderNecessity, `General, `OrderGoldreich, `OrderGoldreichL, `GoldKey, `Plurality, `SwitchFree, `ArrowPair, `ForestCover, `PeelCover, `CspGadget, `CspGadgetMajXor, `CspGadgetFilters, `OrderDegeneracy, `OrderHamilton, `Deniability, `Perceptron, `HingeSGD, `MinibatchSGD, `Pegasos, `BiasSGD, `ForgerySIS, `OwnerCheck, `ZeroPort, `Headline, `HardHalf, `HardHalfSize, `HardHalfExpansion, `HardHalfScaffold, `Universal, `TreeResLin, `TreeResLinBound, `TreeResLinBarrier, `TreeResLinMain, `TreeResLinScaffold, `NativeCells, `NativeGadget, `NativeGadgetScaffold, `PCBasic, `PCReduce, `PCExpander, `LemmaG, `LemmaGRandom, `LemmaGScaffold, `MajXor, `PCSubst, `MajXorPC, `MajXorRandom, `MajXorScaffold, `Oracle, `NativeHonest, `NetFront, `NativeInterface, `BraunPort, `BraunPort.AffineBlockRestriction, `BraunPort.AffineClauseCompression, `BraunPort.AffineClauseRegistry, `BraunPort.AffineClauseResolution, `BraunPort.AffineClauseWeakening, `BraunPort.AffineDAGRegistry, `BraunPort.AffineFamilyRemovalWithUnits, `BraunPort.AffineForm, `BraunPort.AffineLiteralProduct, `BraunPort.AffineRestrictionIdeal, `BraunPort.AffineSystemLinearAlgebra, `BraunPort.BinaryAffineZeroCover, `BraunPort.BinarySemanticAffineCover, `BraunPort.BitPHPClauseTransfer, `BraunPort.BitPHPInitialBridge, `BraunPort.BooleanReduction, `BraunPort.CompactBitDecoder, `BraunPort.CoordinateRestrictionIdeal, `BraunPort.FiniteAffineCoordinates, `BraunPort.FiniteAffinePolynomial, `BraunPort.FiniteAffineSpan, `BraunPort.FreshENSBlock, `BraunPort.GenericAffineSubspaceConsequence, `BraunPort.GenericCNFSubspaceCriterion, `BraunPort.LowRankENS, `BraunPort.MpTelescoping, `BraunPort.OrdinaryRestrictionDimension, `BraunPort.PolynomialCalculus, `BraunPort.PolynomialCalculusReuse, `BraunPort.PolynomialCalculusSubstitution, `BraunSep, `BraunGlue, `BraunResLin, `BraunDensity, `BraunMain, `BraunMajXor, `BraunLinear, `BraunLinearMain, `BraunLinearRandom, `StrongClique, `MonoSwitch, `MonoClique, `MonoNet, `MonoPoly, `NegPoly, `FischPoly, `PangBridge, `ResXor.Core, `ResXor.Basic, `ResXor.PangV2, `ResXor.PencilRank, `ResXor.PencilScope, `ResXor.Approx, `ResXor.LeadingTerms, `ResXor.DownsetLYM, `ResXor.MLBasis, `ResXor.Annihilator, `ResXor.Simulation, `ResXor.StdLink, `ResXor.Main, `LawReduce, `LawCapped, `LawBands, `LawPreload, `LawGadget, `LawHub, `StatementProof, `Statement, `SwitchRadius, `SwitchRandom, `ReceiptFree, `PresenceHard, `PresenceAbsence, `RegularRandom, `SliceBand, `ForcingSwitch, `LatinHost, `SliceCircuit, `ArrowInvariant, `LinearInvariant, `WalkInvariant, `GadgetCurriculum, `RankClosure, `RankBounds, `UniversalPair, `DegreeDesign, `PinnedSplit, `LessonSwitch, `ACCircuit, `CircuitTransfer, `CircuitRungs, `SpineProof, `Spine, `PresenceTypical, `HostMap, `KUniform, `PeelCap, `OddRun, `DeMorgan, `OddRunFormula, `PeelScale, `TwoHost, `CoreDeficiency, `CutTransition, `ImageBridge, `AffineSelect, `AffineLocal, `AffineCover, `DegreeTwoLocal, `BergeLocal, `MatchingLocal, `CostLocal, `DihedralTwin, `SliceDegree, `ImageRung, `InversionRung, `WordRung, `WireTriangle, `WordGauge, `PlantedRectangle, `Lindsey, `BitResolution, `TwoWorlds, `ParityWitness, `UniqueBit, `Compilation, `SelfReduction, `FreeFamily, `TableBound, `AndFourier, `DesignedGadgets, `ClauseGadget, `RepairBound, `BallDecoder, `AnchorCube, `PortInversion, `CosetReading, `BeyondQuadratic, `FourLetters, `MaskCubes, `DirectProduct, `PlantedReads, `CrossNormal, `OrbitPivots, `RobustRigidity, `RootSampling, `OneSample, `ChunkThreshold, `DerivedWord, `CubicFailure, `FibreComparison, `CubeChains, `ReservedMasks, `ThreeCycleWords, `ProductFibre, `PrivatePeeling, `MajorityTransfer, `TriSumHost, `TriSumCount, `TriSumTail, `TriSumFibre, `TriSumRate, `TriSumReduction, `MajorityWindow, `MajorityShapes, `MajorityWeight, `MajorityBlock, `MajorityMultiply, `MajoritySpan, `MajorityCorrelation, `TriSumCorrelation, `MajorityDepth, `MajorityVote, `TriSumFormula, `TriSumSignal, `TriSumPlan, `TriSumBall, `TriSumRouting, `TriSumExplicit, `DisjointEvents, `EventBounds, `MarkedRows, `MarkedFailure, `FixedSample, `SampleCost, `MarkedHost, `RowDistance, `FreshRow, `BallSize, `BallCollisions, `PinGeometry, `GeometryLimit, `BallRoles, `BuildPlan, `BranchSupport, `RouteWitness, `RowCoins, `HostRouting, `RandomTriSum, `RankedBall, `ConeMoves, `ModularFrame, `CoverWalk, `CoverGirth, `CoverIndex, `ExplicitTriSum, `AccessModel, `AccessProgram, `GrowingTheoremA, `TripleDistance, `TriplePacket, `TripleFibre, `TriplePlan, `TriplePermutation, `TripleProjection, `TripleHybrid, `TripleGirth, `TripleWalk, `TripleSheets, `TripleDigits, `TripleCover, `TripleLengths, `ExplicitTriple, `TripleConfig, `TripleSwap, `TripleCounting, `TriplePeel, `TripleRisk, `TripleTail, `TripleCollision, `TripleExceptions, `TripleWindow, `RandomTriple, `TripleAccess, `TripleProgram, `TripleIndex, `GrowingTheoremB, `CubeBranch, `CubePlan, `CubeConditional, `CubePermutation, `CubeProjection, `CubeCover, `CubeMatching, `CubeLaw, `CubeGlue, `CubeWord, `CubeCore, `CubeLayout, `CubeRead, `CubePorts, `CubeWire, `CubeHost, `CubeSeed, `CubeImage, `CubeEstimate, `CubeParameters, `GrowingTheoremC, `DegreeFourLocal]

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
