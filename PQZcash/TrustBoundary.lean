module

public import CompElliptic.Fields.Pasta
public import PQZcash.Coding.Johnson
public import PQZcash.Coding.Pretenders
public import PQZcash.Coding.ReedSolomon
public import PQZcash.Fields.Binary128
public import PQZcash.Fields.Binary128.Generator
public import PQZcash.Fields.Binary128.Product
public import PQZcash.Fields.Fp64
public import PQZcash.Fields.PowMod
public import PQZcash.Hash.Blake3
public import PQZcash.Hash.Blake3.Bytes
public import PQZcash.Hinoki.Beep.Basis
public import PQZcash.Hinoki.Beep.Claim
public import PQZcash.Hinoki.Beep.Complete
public import PQZcash.Hinoki.Beep.Limits
public import PQZcash.Hinoki.Beep.Mask
public import PQZcash.Hinoki.Beep.Opening
public import PQZcash.Hinoki.Beep.Scales
public import PQZcash.Hinoki.BitSumcheck
public import PQZcash.Hinoki.Bitz
public import PQZcash.Hinoki.Bitz.Candidates
public import PQZcash.Hinoki.Bitz.Claim
public import PQZcash.Hinoki.Bitz.Congruence
public import PQZcash.Hinoki.Bitz.Primality
public import PQZcash.Hinoki.Bitz.PrimeCount
public import PQZcash.Hinoki.Capture.Beep
public import PQZcash.Hinoki.Capture.Blake3
public import PQZcash.Hinoki.Capture.Fingerprint
public import PQZcash.Hinoki.Capture.Key
public import PQZcash.Hinoki.Capture.Proof
public import PQZcash.Hinoki.Capture.Replay
public import PQZcash.Hinoki.Capture.RingSwitch
public import PQZcash.Hinoki.Capture.Verifier
public import PQZcash.Hinoki.Capture.WriteKey
public import PQZcash.Hinoki.Capture.WriteKeyWitness
public import PQZcash.Hinoki.Complete.BeepStream
public import PQZcash.Hinoki.Complete.BitSumcheck
public import PQZcash.Hinoki.Complete.BitzExchange
public import PQZcash.Hinoki.Complete.BitzIntegers
public import PQZcash.Hinoki.Complete.BitzLength
public import PQZcash.Hinoki.Complete.BitzStage
public import PQZcash.Hinoki.Complete.BitzTree
public import PQZcash.Hinoki.Complete.HonestProof
public import PQZcash.Hinoki.Complete.KeySetup
public import PQZcash.Hinoki.Complete.LastStages
public import PQZcash.Hinoki.Complete.Mirror
public import PQZcash.Hinoki.Complete.Opening
public import PQZcash.Hinoki.Complete.OpeningConditions
public import PQZcash.Hinoki.Complete.OpeningExchange
public import PQZcash.Hinoki.Complete.OpeningLength
public import PQZcash.Hinoki.Complete.OpeningMask
public import PQZcash.Hinoki.Complete.OpeningMerkle
public import PQZcash.Hinoki.Complete.OpeningStage
public import PQZcash.Hinoki.Complete.OpeningStream
public import PQZcash.Hinoki.Complete.Pallas
public import PQZcash.Hinoki.Complete.PallasBatch
public import PQZcash.Hinoki.Complete.PallasGate
public import PQZcash.Hinoki.Complete.PallasLength
public import PQZcash.Hinoki.Complete.PallasProver
public import PQZcash.Hinoki.Complete.PallasStage
public import PQZcash.Hinoki.Complete.RingSwitchBinary
public import PQZcash.Hinoki.Complete.RingSwitchPacking
public import PQZcash.Hinoki.Complete.RingSwitchRounds
public import PQZcash.Hinoki.Complete.RingSwitchStage
public import PQZcash.Hinoki.Complete.RingSwitchStream
public import PQZcash.Hinoki.Complete.Siblings
public import PQZcash.Hinoki.Complete.SmallKey
public import PQZcash.Hinoki.Complete.Start
public import PQZcash.Hinoki.Complete.Stream
public import PQZcash.Hinoki.Complete.StreamLength
public import PQZcash.Hinoki.Complete.Verifier
public import PQZcash.Hinoki.Encoding
public import PQZcash.Hinoki.Encoding.Bitz
public import PQZcash.Hinoki.Encoding.Opening
public import PQZcash.Hinoki.Encoding.Pallas
public import PQZcash.Hinoki.Encoding.Proof
public import PQZcash.Hinoki.Encoding.Reads
public import PQZcash.Hinoki.Encoding.RingSwitch
public import PQZcash.Hinoki.Common.Key
public import PQZcash.Hinoki.Common.Concrete
public import PQZcash.Hinoki.Common.KeySwitch
public import PQZcash.Hinoki.Common.Decode.Game
public import PQZcash.Hinoki.Common.Deep
public import PQZcash.Hinoki.Common.OpeningFrame
public import PQZcash.Hinoki.Common.HandoffOrder
public import PQZcash.Hinoki.Common.Transport
public import PQZcash.Hinoki.Key
public import PQZcash.Hinoki.Merkle
public import PQZcash.Hinoki.Pallas
public import PQZcash.Hinoki.Proof
public import PQZcash.Hinoki.Relation.Bytes
public import PQZcash.Hinoki.Relation.WriteBinary
public import PQZcash.Hinoki.Relation.WriteBinaryRead
public import PQZcash.Hinoki.Relation.WriteBytes
public import PQZcash.Hinoki.Relation.WriteGroups
public import PQZcash.Hinoki.Relation.WriteReader
public import PQZcash.Hinoki.Relation.WriteShift
public import PQZcash.Hinoki.RingSwitch
public import PQZcash.Hinoki.RingSwitch.Circuit
public import PQZcash.Hinoki.RingSwitch.Claim
public import PQZcash.Hinoki.RingSwitch.Trace
public import PQZcash.Hinoki.RingSwitch.WriteCircuit
public import PQZcash.Hinoki.Soundness.Beep
public import PQZcash.Hinoki.Soundness.Beep.Analysis
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Computed
public import PQZcash.Hinoki.Soundness.Beep.Analysis.DeepTest
public import PQZcash.Hinoki.Soundness.Beep.Analysis.PointsTest
public import PQZcash.Hinoki.Soundness.Beep.Analysis.SetsTest
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Tests
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Deep
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Encoder
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Evader
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Exchange
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Fold
public import PQZcash.Hinoki.Soundness.Beep.Analysis.States
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Switch
public import PQZcash.Hinoki.Soundness.Beep.Batch
public import PQZcash.Hinoki.Soundness.Beep.Binding
public import PQZcash.Hinoki.Soundness.Beep.Committed
public import PQZcash.Hinoki.Soundness.Beep.Count
public import PQZcash.Hinoki.Soundness.Beep.Rounds
public import PQZcash.Hinoki.Soundness.Beep.Search
public import PQZcash.Hinoki.Soundness.Beep.Tests
public import PQZcash.Hinoki.Soundness.BinaryGates
public import PQZcash.Hinoki.Soundness.BinaryGates.Bindings
public import PQZcash.Hinoki.Soundness.BinaryGates.Circuit
public import PQZcash.Hinoki.Soundness.BinaryGates.Equality
public import PQZcash.Hinoki.Soundness.BinaryGates.Gates
public import PQZcash.Hinoki.Soundness.BinaryGates.Pass
public import PQZcash.Hinoki.Soundness.BinaryGates.Sumcheck
public import PQZcash.Hinoki.Soundness.BinaryGates.Tests
public import PQZcash.Hinoki.Soundness.BinaryGates.Written
public import PQZcash.Hinoki.Soundness.BitSumcheck
public import PQZcash.Hinoki.Soundness.Bound
public import PQZcash.Hinoki.Soundness.Bound.KeyNumbers
public import PQZcash.Hinoki.Soundness.Bound.Limits
public import PQZcash.Hinoki.Soundness.Bound.Opening
public import PQZcash.Hinoki.Soundness.Bound.OwnQueries
public import PQZcash.Hinoki.Soundness.Bound.Queries
public import PQZcash.Hinoki.Soundness.Bound.Quotient
public import PQZcash.Hinoki.Soundness.Bound.ReadKey
public import PQZcash.Hinoki.Soundness.Bound.Recovery
public import PQZcash.Hinoki.Soundness.Bound.Reduction
public import PQZcash.Hinoki.Soundness.Bound.BreakFound
public import PQZcash.Hinoki.Soundness.Bound.Verifier
public import PQZcash.Hinoki.Soundness.Bridge
public import PQZcash.Hinoki.Soundness.Bridge.Columns
public import PQZcash.Hinoki.Soundness.Bridge.Equation
public import PQZcash.Hinoki.Soundness.Bridge.Extension
public import PQZcash.Hinoki.Soundness.Bridge.Layout
public import PQZcash.Hinoki.Soundness.Bridge.Masks
public import PQZcash.Hinoki.Soundness.Bridge.Pallas
public import PQZcash.Hinoki.Soundness.Bridge.Primes
public import PQZcash.Hinoki.Soundness.Bridge.Terminal
public import PQZcash.Hinoki.Soundness.Bridge.Weights
public import PQZcash.Hinoki.Soundness.Composition
public import PQZcash.Hinoki.Soundness.Composition.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Challenges
public import PQZcash.Hinoki.Soundness.Composition.CircuitWork
public import PQZcash.Hinoki.Soundness.Composition.Consumes
public import PQZcash.Hinoki.Soundness.Composition.Counted
public import PQZcash.Hinoki.Soundness.Composition.Find.Asked
public import PQZcash.Hinoki.Soundness.Composition.Find.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Find.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Find.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Find.CircuitWork
public import PQZcash.Hinoki.Soundness.Composition.Find.Datum
public import PQZcash.Hinoki.Soundness.Composition.Find.Events
public import PQZcash.Hinoki.Soundness.Composition.Find.Join
public import PQZcash.Hinoki.Soundness.Composition.Find.JoinList
public import PQZcash.Hinoki.Soundness.Composition.Find.Opening
public import PQZcash.Hinoki.Soundness.Composition.Find.Pairs
public import PQZcash.Hinoki.Soundness.Composition.Find.Break
public import PQZcash.Hinoki.Soundness.Composition.Find.Limits
public import PQZcash.Hinoki.Soundness.Composition.Find.Pallas
public import PQZcash.Hinoki.Soundness.Composition.Find.Primes
public import PQZcash.Hinoki.Soundness.Composition.Find.RingSwitch
public import PQZcash.Hinoki.Soundness.Composition.Find.Search
public import PQZcash.Hinoki.Soundness.Composition.Find.StageData
public import PQZcash.Hinoki.Soundness.Composition.Find.StageEvents
public import PQZcash.Hinoki.Soundness.Composition.Find.States
public import PQZcash.Hinoki.Soundness.Composition.Find.Weights
public import PQZcash.Hinoki.Soundness.Composition.Find.Work
public import PQZcash.Hinoki.Soundness.Composition.Find.WorkTest
public import PQZcash.Hinoki.Soundness.Composition.Limits.Agree
public import PQZcash.Hinoki.Soundness.Composition.Limits.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Limits.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Limits.Challenge
public import PQZcash.Hinoki.Soundness.Composition.Limits.Opening
public import PQZcash.Hinoki.Soundness.Composition.Limits.Positions
public import PQZcash.Hinoki.Soundness.Composition.Limits.Prime
public import PQZcash.Hinoki.Soundness.Composition.Limits.Soundness
public import PQZcash.Hinoki.Soundness.Composition.Limits.Verifier
public import PQZcash.Hinoki.Soundness.Composition.Place
public import PQZcash.Hinoki.Soundness.Composition.Positions
public import PQZcash.Hinoki.Soundness.Composition.Preamble
public import PQZcash.Hinoki.Soundness.Composition.Recorded
public import PQZcash.Hinoki.Soundness.Composition.Replay
public import PQZcash.Hinoki.Soundness.Composition.Touched
public import PQZcash.Hinoki.Soundness.Composition.Unusable
public import PQZcash.Hinoki.Soundness.Composition.Verifier
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitAbsorbs
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitMixTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitRecorded
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitRoundTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitStates
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Context
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Data
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Density
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Exchange
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Inputs
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.InputsAt
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Primes
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.PrimesTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.PrimesTie
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Reads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Run
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Sets
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Stage
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Steps
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Ties
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Trace
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.TreeParse
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.WayTests
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Ways
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BreakData
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Commitment
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Extract
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Game
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Instance
public import PQZcash.Hinoki.Soundness.Composition.Verifier.LeavesReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.MixRoundReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Binding
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.BindingTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.ClassTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Class
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Final
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.FoldPoints
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Level
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Merkle
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Parse
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Points
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Policy
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Positions
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Recorded
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Rounds
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.SecondRoot
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Stage
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Untied
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Walk
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Basic
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Bitz
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Opening
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Pallas
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.RingSwitch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasAtReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatchTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatched
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasEnds
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasEndsTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasGate
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasGateTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasNamed
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasOwn
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasPoint
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasPrefixReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasReads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasRecorded
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasSacrificeTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasSacrificed
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasSplit
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStage
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStartReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStates
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasTies
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PointTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Queries
public import PQZcash.Hinoki.Soundness.Composition.Verifier.ReadKey
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Reading
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Reduction
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Binary
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.BindingFamilies
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.BindingLeads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.BindingReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Claim
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Contexts
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Decode
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.DecodeSwitch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Expansion
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Fixed
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Message
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Plays
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.ReplayFamilies
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.ReplayLeads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Start
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Steps
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Switch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Tests
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Weights
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.WeightsTest
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Stages
public import PQZcash.Hinoki.Soundness.Composition.Verifier.States
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Steps
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Witness
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Written
public import PQZcash.Hinoki.Soundness.Composition.Work
public import PQZcash.Hinoki.Soundness.Composition.WorkTest
public import PQZcash.Hinoki.Soundness.Johnson
public import PQZcash.Hinoki.Soundness.Join.Bitz
public import PQZcash.Hinoki.Soundness.Join.Bitz.Ends
public import PQZcash.Hinoki.Soundness.Join.Bitz.Leaves
public import PQZcash.Hinoki.Soundness.Join.Bitz.Pallas
public import PQZcash.Hinoki.Soundness.Join.Bitz.Runs
public import PQZcash.Hinoki.Soundness.Join.Opening
public import PQZcash.Hinoki.Soundness.Join.Opening.Data
public import PQZcash.Hinoki.Soundness.Join.Opening.Log
public import PQZcash.Hinoki.Soundness.Join.Opening.Queries
public import PQZcash.Hinoki.Soundness.Join.Opening.Run
public import PQZcash.Hinoki.Soundness.Join.Opening.Stable
public import PQZcash.Hinoki.Soundness.Join.Opening.Verify
public import PQZcash.Hinoki.Soundness.Join.RingSwitch
public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Binary
public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Bits
public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Bitz
public import PQZcash.Hinoki.Soundness.KeyConditions
public import PQZcash.Hinoki.Soundness.KeyConditions.Checks
public import PQZcash.Hinoki.Soundness.KeyConditions.Circuit
public import PQZcash.Hinoki.Soundness.KeyConditions.Parse
public import PQZcash.Hinoki.Soundness.KeyConditions.Read
public import PQZcash.Hinoki.Soundness.Lookup
public import PQZcash.Hinoki.Soundness.Lookup.Checks
public import PQZcash.Hinoki.Soundness.Lookup.Equations
public import PQZcash.Hinoki.Soundness.Lookup.Evaluate
public import PQZcash.Hinoki.Soundness.Lookup.Projection
public import PQZcash.Hinoki.Soundness.Lookup.Reads
public import PQZcash.Hinoki.Soundness.Pallas
public import PQZcash.Hinoki.Soundness.Pallas.Batch
public import PQZcash.Hinoki.Soundness.Pallas.Coefficients
public import PQZcash.Hinoki.Soundness.Pallas.Equations
public import PQZcash.Hinoki.Soundness.Pallas.Gate
public import PQZcash.Hinoki.Soundness.Pallas.Products
public import PQZcash.Hinoki.Soundness.Pallas.Project
public import PQZcash.Hinoki.Soundness.Pallas.Reduce
public import PQZcash.Hinoki.Soundness.Pallas.Selections
public import PQZcash.Hinoki.Soundness.Pallas.Stage
public import PQZcash.Hinoki.Soundness.ProductTree
public import PQZcash.Hinoki.Soundness.ProductTree.Extension
public import PQZcash.Hinoki.Soundness.ProductTree.Layers
public import PQZcash.Hinoki.Soundness.ProductTree.Leaves
public import PQZcash.Hinoki.Soundness.ProductTree.Linear
public import PQZcash.Hinoki.Soundness.ProductTree.Pads
public import PQZcash.Hinoki.Soundness.ProductTree.Replay
public import PQZcash.Hinoki.Soundness.ProductTree.Root
public import PQZcash.Hinoki.Soundness.ProductTree.Round
public import PQZcash.Hinoki.Soundness.ProductTree.Weights
public import PQZcash.Hinoki.Soundness.RingSwitch
public import PQZcash.Hinoki.Soundness.RingSwitch.Batch
public import PQZcash.Hinoki.Soundness.RingSwitch.Bits
public import PQZcash.Hinoki.Soundness.RingSwitch.Dual
public import PQZcash.Hinoki.Soundness.RingSwitch.Dual.Elimination
public import PQZcash.Hinoki.Soundness.RingSwitch.Dual.Powers
public import PQZcash.Hinoki.Soundness.RingSwitch.Dual.Rows
public import PQZcash.Hinoki.Soundness.RingSwitch.Packing
public import PQZcash.Hinoki.Soundness.RingSwitch.Sumcheck
public import PQZcash.Hinoki.Soundness.RingSwitch.Table
public import PQZcash.Hinoki.Soundness.RingSwitch.Tests
public import PQZcash.Hinoki.Step
public import PQZcash.Hinoki.Verifier
public import PQZcash.Hinoki.Transcript
public import PQZcash.Hinoki.Transcript.Decode
public import PQZcash.Meta.AxiomCheck
public import PQZcash.Oracle.Breaks
public import PQZcash.Oracle.Charge
public import PQZcash.Oracle.Compare
public import PQZcash.Oracle.Guess
public import PQZcash.Oracle.Intercept
public import PQZcash.Oracle.Logged
public import PQZcash.Oracle.Potential
public import PQZcash.Oracle.Preamble
public import PQZcash.Oracle.Preimage
public import PQZcash.Oracle.Scan
public import PQZcash.Oracle.Soundness
public import PQZcash.Polynomial.AgreeTest
public import PQZcash.Polynomial.Agreement
public import PQZcash.Polynomial.MultilinearFold
public import PQZcash.Polynomial.RoundTest
public import PQZcash.Polynomial.SchwartzZippel
public import PQZcash.Polynomial.Sumcheck
public import PQZcash.Ledger.Model
public import PQZcash.Ledger.Effects
public import PQZcash.Ledger.Balance
public import PQZcash.Ledger.BalanceSubset
public import PQZcash.Ledger.IronwoodJoinSplit
public import PQZcash.Ledger.IronwoodBalance
public import PQZcash.Ledger.IronwoodPool
public import PQZcash.Ledger.Merkle
public import PQZcash.Security.KeyBinding.Basic
-- The module that owns the one `native_decide` certificate named below: `+native` checks where
-- its auxiliary axiom was emitted, which needs that module's private declaration ranges.
import all CompElliptic.Fields.Pasta

/-!
# Trust boundary, build-checked

The library-wide census that makes the trust claims build-time checks rather than prose: a change
that widens a declaration's trusted base — a `sorry` reached through some dependency, an unexpected
axiom, or `native_decide` where none was permitted — fails this file rather than passing silently.

Two commands from `PQZcash.Meta.AxiomCheck`, per the breaks-as-computed-data discipline:

* **Computed break reductions** get `assert_computable`: the declaration is a plain `def` — not a
  theorem, marked neither `unsafe`/`partial` nor `noncomputable` — with axioms bounded by
  `propext` / `Quot.sound`. `+choice` additionally permits `Classical.choice`; with the
  plain-`def` check this asserts choice enters only through erased `Prop` certificate fields, so
  the break data cannot have been conjured from mere propositional existence.
* **Theorems** get `assert_axioms`, an upper bound at the standard tier
  (`propext` / `Classical.choice` / `Quot.sound`). Both commands reject `sorryAx`.

Axioms bound what the *kernel* was asked to believe; they say nothing about what compiled code runs,
and a `+native` entry is a `native_decide` proof that runs it. Both commands therefore also bound
the compiled surface: outside the ambient roots (`PQZcash.Meta.ambientPackageRoots`, the Lean
toolchain and the pinned mathlib stack), nothing may substitute a compiled body
(`@[implemented_by]`, `@[extern]`) and no `partial` declaration may appear in what a
`native_decide` certificate evaluated. There is no disclosure list for the first — a substitution
in a declaration this repository owns is rejected outright — and `@[csimp]` is not an alternative:
the library does not use it, because the equality proof it requires does not address the expansion
of the trusted base. Should one appear, it needs an `assert_axioms` entry of its own, which
`scripts/check_csimp_census.sh` enforces: the compiler applies the replacement in all downstream
compiled code, but the axioms of the lemma's proof are not propagated into downstream
`native_decide` axiom tracking (lean4#7463).

That bound reaches as far as the census entries do, which is not the same as every module built. The
compiled-body sweep is stated over an entry's whole import closure rather than its dependency cone,
so one entry covers far more than it depends on — but it still runs *from* entries, and a module that
neither holds one nor is imported by one is outside every closure the sweep is stated over.

Both commands are built on `Lean.collectAxioms`, which walks a declaration's transitive
*dependencies*. Coverage therefore flows downwards only: a declaration that nothing censused
depends on is checked by nothing, however prominent it is. Deliverable endpoints are exactly the
top-level leaves, so they must be pinned *directly* — never left to inherit coverage from some
dependent, which would vanish the moment that dependent is refactored.
`scripts/check_endpoint_census.sh` enforces this in CI, and `PQZcash/CensusCheck.lean` enforces it a
second time from the elaborated environment. A public endpoint must carry one of the semantic
markers `_error_bound`, `_finite_security`, `_prob_le` (or its other spellings `_measure_le` and
`_probability_bound`), or `_capstone`. A marker counts in any position, so qualifying a claim —
`_prob_le_of_<premise>`, `_prob_le_at_<instance>`, `_measure_le_for` — never retires its pin.

Entries are grouped under a heading for the layer they belong to as that layer lands.

Entries with no flag rest on Lean's three standard axioms alone. An entry with
`+native(pallasBase)` also trusts one compiled check, about the order of the root of unity
that the Pallas base field's square roots use. It enters through the definition of the
simplified SWU map's parameters. It also enters through one of CompElliptic's lemmas about
that map, `sqrtRatio_true_iff`: the map's test for a square accepts every square. The proof
that the map's other candidate is off the curve uses that lemma.
-/

/-! ## Fields (`PQZcash/Fields/`) -/

assert_axioms PQZcash.Fields.Fp64.modulus_prime
assert_axioms PQZcash.Fields.Fp64.two_not_isSquare
assert_axioms PQZcash.Fields.Fp64.extensionParams_poly_irreducible
assert_axioms PQZcash.Fields.Fp64.card_Fq2
assert_axioms PQZcash.Fields.Fp64.ofCoordinates_mul

-- CompPoly's codecs of field elements decode only encodings: of the integers modulo a number, and
-- of an extension field over a field whose codec does.
assert_axioms PQZcash.Fields.Bytes.canonical_zmod
assert_axioms PQZcash.Fields.Bytes.canonical_ext
assert_axioms PQZcash.Fields.Bytes.eq_encode_append_of_decode?

assert_axioms PQZcash.Fields.F128.reduction
assert_axioms PQZcash.Fields.F128.card
-- CompPoly's field laws for `F128`, which rest on its certificate that the polynomial is
-- irreducible. Pinned here so that a change of the CompPoly revision cannot weaken them.
assert_axioms BF128Ghash.instFieldConcreteBF128Ghash
assert_axioms BF128Ghash.toQuot_injective
assert_axioms BF128Ghash.toQuot_add
assert_axioms BF128Ghash.toQuot_mul
-- A product of `F128` by nibbles (`PQZcash/Fields/Binary128/Product.lean`), which is faster under
-- Lean's interpreter than CompPoly's and is the product of the field. Its three steps: the
-- product by nibbles is the carry-less product of the integers, which is CompPoly's product of
-- the bit vectors, and the two folds are CompPoly's reduction.
assert_axioms PQZcash.Fields.F128.clmulNibbles_eq
assert_axioms PQZcash.Fields.F128.toNat_clMul
assert_axioms PQZcash.Fields.F128.toNat_reduce_clMul
assert_axioms PQZcash.Fields.F128.mulFast_eq
assert_axioms PQZcash.Fields.F128.mulFast_eq_mul
assert_computable PQZcash.Fields.fieldOfNat
-- A power modulo a number by squaring, which the kernel can evaluate, is the power
-- (`PQZcash/Fields/PowMod.lean`).
assert_axioms PQZcash.Fields.powMod64_eq
assert_axioms PQZcash.Fields.natCast_pow_eq_one_iff
-- `X` generates the multiplicative group of `F128`: its order is `2 ^ 128 - 1`
-- (`PQZcash/Fields/Binary128/Generator.lean`). The kernel evaluates nine powers of it, by a power
-- that is proved to be the field's, and the largest prime factor of the order has a certificate.
assert_axioms PQZcash.Fields.prime_67280421310721
assert_axioms PQZcash.Fields.F128.powFast_eq
assert_axioms PQZcash.Fields.F128.iterate_square
assert_axioms PQZcash.Fields.F128.generator_pow_card_sub_one
assert_axioms PQZcash.Fields.F128.orderOf_generator
assert_axioms PQZcash.Fields.F128.generator_pow_eq_pow_iff

-- The Pallas base field is CompElliptic's `PallasBaseField`, the integers modulo this prime.
assert_axioms CompElliptic.Fields.Pasta.PALLAS_BASE_is_prime

/-! ## Multilinear extensions (`PQZcash/Polynomial/`) -/

assert_axioms PQZcash.Polynomial.degreeOf_extension_le
assert_axioms PQZcash.Polynomial.eval_extension
assert_axioms PQZcash.Polynomial.eval_vertex
assert_axioms PQZcash.Polynomial.multilinear_vanishing_prob_le
assert_axioms PQZcash.Polynomial.extension_agreement_prob_le

-- What the soundness lemmas of the reductions share: two different polynomials of degree at
-- most `d` agree at no more than `d` points, and a uniform element is in a set of `n` elements
-- with probability at most `n / |α|`.
assert_axioms PQZcash.Polynomial.card_agree_le
assert_axioms PQZcash.Polynomial.card_agree_le_of_sum_ne
assert_axioms PQZcash.Oracle.uniform_le_of_ncard_le

/-! ## Random oracles (`PQZcash/Oracle/`) -/

assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.mono
assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.bind
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.exists_tables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.collision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_collision
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_hit
assert_axioms PQZcash.Oracle.MultiOracleComp.projCollision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_projCollision
assert_computable PQZcash.Oracle.ProjCollision.mono
assert_computable PQZcash.Oracle.Collision.mono
assert_axioms PQZcash.Oracle.MultiOracleComp.sum_update_add_one

/-! ## Hinoki's transcripts and Merkle trees (`PQZcash/Hinoki/`) -/

assert_axioms PQZcash.Hinoki.blake3Input_injective
assert_axioms PQZcash.Hinoki.getElem_bindingWeightBytes
assert_axioms PQZcash.Hinoki.Transcript.absorbAll_eq_foldl
assert_axioms PQZcash.Hinoki.Transcript.Valid.absorb
assert_axioms PQZcash.Hinoki.Transcript.Valid.sample
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.sampleQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_ne_sampleQuery
assert_axioms PQZcash.Hinoki.Transcript.workQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.circuitWorkQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.of_checkWork
assert_axioms PQZcash.Hinoki.Transcript.of_checkCircuitWork
assert_axioms PQZcash.Hinoki.Transcript.leadingZeros_prob
assert_axioms PQZcash.Hinoki.Transcript.work_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkWork_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkCircuitWork_prob_le
assert_computable PQZcash.Hinoki.Transcript.collisionOfContexts +choice
assert_axioms PQZcash.Hinoki.Transcript.ncard_half_fibre
assert_axioms PQZcash.Hinoki.Transcript.runTables_chainGame
assert_axioms PQZcash.Hinoki.Transcript.chain_prob_le
assert_computable PQZcash.Hinoki.Merkle.collisionOfClimbs +choice
assert_computable PQZcash.Hinoki.Merkle.collisionOfOpenings +choice
assert_axioms PQZcash.Hinoki.Merkle.binding_prob_le

/-! ## The layout of a proof (`PQZcash/Hinoki/Proof.lean`) -/

-- At a shape, the bytes that decode to a proof are its encoding, and only they. The bytes of a
-- coefficient of the bit sumcheck are those of the specification: two coordinates of 8 bytes,
-- each below the modulus. The lengths of an opening stream that a shape takes are its fixed
-- bytes with a number of hashes within its bounds.
assert_axioms PQZcash.Hinoki.OpeningLengths.takes_iff
assert_axioms PQZcash.Hinoki.decode?_encode_fq2
assert_axioms PQZcash.Hinoki.eq_append_of_decode?_fq2
assert_axioms PQZcash.Hinoki.Proof.decode?_encode
assert_axioms PQZcash.Hinoki.Proof.eq_encode_of_decode?
assert_axioms PQZcash.Hinoki.Proof.decode?_eq_some_iff
assert_axioms PQZcash.Hinoki.Proof.encode_inj
assert_axioms PQZcash.Hinoki.encode_ofCoordinates
assert_axioms PQZcash.Hinoki.lt_modulus_of_decode?_fq2

-- The decoder, which the fixtures run on each captured proof.
assert_computable PQZcash.Hinoki.Proof.decode? +choice

/-! ## The compiled circuit (`PQZcash/Hinoki/Relation.lean`) -/

-- What the verifier takes from a key's compiled circuit: its check of the public inputs, which
-- is its first stage. The two bounds of a public input are the ones of the specification.
assert_computable PQZcash.Hinoki.Relation.acceptsInstance +choice
assert_axioms PQZcash.Hinoki.le_two_pow_arity
assert_axioms PQZcash.Hinoki.Relation.InstanceValue.accepts_unsigned
assert_axioms PQZcash.Hinoki.Relation.InstanceValue.accepts_signed

-- The reader and the writer of a compiled circuit, which the key check runs on a key file. The
-- reader is checked against the writer: what it returns encodes to the bytes that it read. The
-- circuit digest is BLAKE3's hash of those bytes.
assert_computable PQZcash.Hinoki.Relation.parse +choice
assert_computable PQZcash.Hinoki.Relation.encode
assert_computable PQZcash.Hinoki.Relation.digest
assert_computable PQZcash.Hinoki.Relation.inRange
assert_axioms PQZcash.Hinoki.Relation.encode_of_parse
assert_axioms PQZcash.Hinoki.Relation.digest_eq

/-! ## The key (`PQZcash/Hinoki/Key.lean`) -/

-- What a key fixes: the layouts that key generation derives from its compiled circuit, its grid
-- and its frame (`PQZcash/Hinoki/Layout.lean`, `PQZcash/Hinoki/Beep/Policy.lean`), and with them
-- the shape of a proof. Decoding for a key is decoding at that shape. The layout of the BitZ
-- reduction is on the key's grid.
assert_computable PQZcash.Hinoki.Key.dataWords?
assert_computable PQZcash.Hinoki.Key.policy?
assert_computable PQZcash.Hinoki.Key.proofShape?
assert_computable PQZcash.Hinoki.Key.decodeProof? +choice
assert_axioms PQZcash.Hinoki.Key.decodeProof?_eq_some_iff
assert_axioms PQZcash.Hinoki.Key.logBits_of_bitz?

-- The verifier for a key, to its first proof of work: the check of the public inputs, the start,
-- and before them the decoding. An accepted run is an accepted decoding, check and start, and
-- its transcript determines the statement, the commitment and, for keys whose circuit digest is
-- their compiled circuit's, the digest of the compiled circuit.
assert_computable PQZcash.Hinoki.Key.bindsCircuit
assert_computable PQZcash.Hinoki.Key.start +choice
assert_computable PQZcash.Hinoki.Key.startOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.of_start
assert_axioms PQZcash.Hinoki.Key.runTables_startOfBytes
assert_axioms PQZcash.Hinoki.Key.of_startOfBytes
assert_axioms PQZcash.Hinoki.Key.statement_eq_of_start_eq
assert_axioms PQZcash.Hinoki.Key.digest_eq_of_start_eq

/-! ## The steps of a stage (`PQZcash/Hinoki/Step.lean`) -/

-- A sequence of steps is taken apart, so that what a stage leaves can be stated of the stage
-- itself. One step extends another if it accepts whatever the other accepts.
assert_axioms PQZcash.Hinoki.Step.result_bind
assert_axioms PQZcash.Hinoki.Step.of_result_bind
assert_computable PQZcash.Hinoki.Step.asked
assert_axioms PQZcash.Hinoki.Step.asked_bind
assert_axioms PQZcash.Hinoki.Step.mem_asked_bind_left
assert_axioms PQZcash.Hinoki.Step.mem_asked_bind_right
assert_axioms PQZcash.Hinoki.Step.Extends.bind

/-! ## The masked Pallas reduction (`PQZcash/Hinoki/Pallas.lean`) -/

-- The third stage of the verifier, for a key: the equations batched, the masked gate sumcheck,
-- and the claim about the pads. The key check runs it on the Recovery key.
assert_computable PQZcash.Hinoki.Relation.batch +choice
assert_computable PQZcash.Hinoki.Key.pallasReduction +choice
assert_computable PQZcash.Hinoki.Key.pallasOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.runTables_pallasOfBytes

-- What its masking means, at the pads: the value of a form, the product that a triple gives, the
-- error that a sacrifice leaves and the one challenge that a wrong triple passes for, and the
-- batch of the forms that have to be zero.
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_public
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_masked
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_scale
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_addScaled
assert_axioms PQZcash.Hinoki.Pallas.eval_productForm
assert_axioms PQZcash.Hinoki.Pallas.triple_error_of_sacrifice
assert_axioms PQZcash.Hinoki.Pallas.challenge_of_wrong_triple
assert_axioms PQZcash.Hinoki.Pallas.eval_productForm_of_sacrifice
assert_axioms PQZcash.Hinoki.Pallas.eval_batchFrom

-- The claim that the exchange ends with: it has the value of the form that it collects, and an
-- accepted end leaves the value of the form that the reduction ended with, if the forms that
-- the exchange collected are zero. The last two are about the step that the stage runs.
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_claim?
assert_axioms PQZcash.Hinoki.Pallas.eval_claim_of_batch
assert_axioms PQZcash.Hinoki.Pallas.claim?_of_finish
assert_axioms PQZcash.Hinoki.Pallas.eval_of_finish

/-! ## The fp64 bit sumcheck (`PQZcash/Hinoki/BitSumcheck.lean`) -/

-- The fourth stage of the verifier, for a key: the columns and the mixes, the rounds, and the
-- claim. The key check runs it on the Recovery key, after the masked Pallas reduction.
assert_computable PQZcash.Hinoki.Key.bitSumcheckWithin +choice
assert_computable PQZcash.Hinoki.Key.bitSumcheck +choice
assert_computable PQZcash.Hinoki.Key.bitSumcheckOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.runTables_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Key.runTables_bitSumcheckOfBytes

-- What a round does to the claim, and what the weights of a terminal are: the value that the
-- rounds end with is linear in what the prover announced. The last is about the stage itself.
assert_axioms PQZcash.Hinoki.BitSumcheck.evalRound_eq
assert_axioms PQZcash.Hinoki.BitSumcheck.evalRound_zero_add_one
assert_axioms PQZcash.Hinoki.BitSumcheck.claimAfter_eq
assert_axioms PQZcash.Hinoki.BitSumcheck.dot_bridgeWeights
assert_axioms PQZcash.Hinoki.BitSumcheck.claimAfter_add_bridge
assert_axioms PQZcash.Hinoki.BitSumcheck.lengths_of_exchange
assert_axioms PQZcash.Hinoki.Key.terminal_of_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Key.terminal_of_bitSumcheck

-- The weight of a terminal is computed in coordinates, and it is the field's own sum.
assert_axioms PQZcash.Hinoki.BitSumcheck.weight_terminal

-- The bound on the samples of a challenge, which the Rust does not have. It only refuses: a
-- larger bound changes nothing that is accepted. And few strings of 16 bytes are not an element
-- of the extension.
assert_axioms PQZcash.Hinoki.BitSumcheck.exchange_mono
assert_axioms PQZcash.Hinoki.Key.bitSumcheckWithin_mono
assert_axioms PQZcash.Hinoki.Key.bitSumcheckWithin_of_bitSumcheck
assert_axioms PQZcash.Hinoki.BitSumcheck.card_not_element_lt

/-! ## The BitZ reduction (`PQZcash/Hinoki/Bitz.lean`, `PQZcash/Hinoki/Bitz/`) -/

-- The fifth stage of the verifier, for a key: what goes through the reduction's transcript, and
-- the claim that is computed from it. The key check runs it on the Recovery key, after the bit
-- sumcheck.
assert_computable PQZcash.Hinoki.Bitz.runExchange +choice
assert_computable PQZcash.Hinoki.Bitz.nonceWidth
assert_computable PQZcash.Hinoki.Bitz.claimOf +choice
assert_computable PQZcash.Hinoki.Key.bitzReductionUsing +choice
assert_computable PQZcash.Hinoki.Key.bitzReductionWithin +choice
assert_computable PQZcash.Hinoki.Key.bitzReduction +choice
assert_computable PQZcash.Hinoki.Key.bitzOfBytesUsing +choice
assert_computable PQZcash.Hinoki.Key.bitzOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.runTables_bitzReductionWithin
assert_axioms PQZcash.Hinoki.Key.runTables_bitzOfBytes

-- A program that runs the stage on proofs that read the same reduction may take a claim that
-- was computed before: it is the verifier's claim.
assert_computable PQZcash.Hinoki.Bitz.claimOfWith +choice
assert_axioms PQZcash.Hinoki.Bitz.claimOfWith_eq

-- The 16 bytes of an element of the field with `2 ^ 128` elements, which the stages after this
-- one absorb and an honest prover writes. They spell the element, and 16 bytes are the bytes of
-- the element that they spell.
assert_computable PQZcash.Hinoki.Bitz.fieldBytes
assert_axioms PQZcash.Hinoki.Bitz.length_fieldBytes
assert_axioms PQZcash.Hinoki.Bitz.fieldOfBytes_fieldBytes
assert_axioms PQZcash.Hinoki.Bitz.fieldBytes_fieldOfBytes

-- The bound on the candidates of a prime, which the Rust does not have, only refuses: a larger
-- bound changes nothing that is accepted, in the exchange and in the stage.
assert_axioms PQZcash.Hinoki.Bitz.exchange_mono
assert_axioms PQZcash.Hinoki.Bitz.runExchange_mono
assert_axioms PQZcash.Hinoki.Key.bitzReductionWithin_mono

-- What an accepted read gives is as long as was asked for: sampled field elements, a block of
-- challenges, and rounds.
assert_axioms PQZcash.Hinoki.Bitz.length_of_fields
assert_axioms PQZcash.Hinoki.Bitz.length_of_challenge
assert_axioms PQZcash.Hinoki.Bitz.length_of_rounds

-- What an accepted stage read: masked folds and quotients in their ranges, three primes, no two
-- of them the same, each of which passes the test of primality and is of 64 bits with its top
-- bit set, and congruences none of which has more leaves than the product tree holds. The count
-- that the exchange refuses by is the number of leaves of the congruences that the claim is
-- computed from.
assert_axioms PQZcash.Hinoki.Bitz.of_exchange
assert_axioms PQZcash.Hinoki.Bitz.of_runExchange
assert_axioms PQZcash.Hinoki.Bitz.size_congruences
assert_axioms PQZcash.Hinoki.Key.of_bitzReductionWithin
-- A congruence with no more leaves than that is laid out whole, in trees that have a row for
-- each leaf.
assert_axioms PQZcash.Hinoki.Bitz.mem_layOut
assert_axioms PQZcash.Hinoki.Bitz.size_le_of_mem_layOut

-- The test of primality takes every prime below `2 ^ 64`
-- (`PQZcash/Hinoki/Bitz/Primality.lean`), and an integer from `2 ^ 63` on that it takes is odd
-- and a strong probable prime to each of the seven bases. That such an integer is prime is the
-- hypothesis `Bitz.BasesSuffice`, a published record that is not proved here. With it, the
-- three primes of an accepted exchange are primes.
assert_axioms PQZcash.Hinoki.Bitz.isPrime_of_prime
assert_axioms PQZcash.Hinoki.Bitz.shiftRight_trailingZeros_mod_two
assert_axioms PQZcash.Hinoki.Bitz.strongProbablePrime_of_isPrime
assert_axioms PQZcash.Hinoki.Bitz.prime_of_isPrime
assert_axioms PQZcash.Hinoki.Bitz.prime_of_exchange

-- The S1 proof counts all passing divisors of the BitZ residual. It uses
-- the actual seven tests and needs no proof that a passing modulus is prime.
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.Passes.same
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.Passes.square
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.factors_checked
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.groups_checked
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.Passes.squareFreeBelow
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.small_product
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.Passes.card_le
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.count_branches
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.branches_checked
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.count_one_signature
assert_axioms PQZcash.Hinoki.Bitz.Fingerprint.count

-- The rounds that the exchange reads are what the layout of the masks counts, for every layout.
-- So the test that the Rust makes of the two counts never refuses, and is not made here.
assert_axioms PQZcash.Hinoki.Bitz.layerRounds_gkr

-- The claim is computed with `F128.mulFast`, which is the product of the field. So the claim is
-- the one that the field's own product gives.
assert_axioms PQZcash.Hinoki.Bitz.claimOf_eq

-- A round of the product tree: the claim after it is the value of the round's polynomial at
-- the challenge. The inverse that the round takes is computed as a power, and it is the inverse
-- of the field.
assert_axioms PQZcash.Hinoki.Bitz.inverse_eq_inv
assert_axioms PQZcash.Hinoki.Bitz.eval_roundClaim_of_ne_zero
assert_axioms PQZcash.Hinoki.Bitz.eval_roundClaim_zero

-- The end of a layer: the forms that have to be zero say that the claim is the product of the
-- two children, if the sacrificed triple is a product, and the claim after is the children
-- joined at the challenge.
assert_axioms PQZcash.Hinoki.Bitz.eval_product_layerChecks
assert_axioms PQZcash.Hinoki.Bitz.eval_third_layerChecks
assert_axioms PQZcash.Hinoki.Bitz.eval_claim_of_layerChecks
assert_axioms PQZcash.Hinoki.Bitz.eval_claim_endLayer

-- What the leaves mean (`PQZcash/Hinoki/Bitz/Congruence.lean`). The images are powers of the
-- generator. The leaves of a mask turn the image of what the prover sent into the image of what
-- the mask hides. The leaves of a congruence multiply to 1 exactly if its integer equation
-- holds, and the lane of a fold multiplies to the image of the masked fold exactly if the
-- witness's fold is what the mask hides.
assert_axioms PQZcash.Hinoki.Bitz.getD_powerTables
assert_axioms PQZcash.Hinoki.Bitz.Powers.word_eq
assert_axioms PQZcash.Hinoki.Bitz.Powers.power_eq
assert_axioms PQZcash.Hinoki.Bitz.Powers.negative_mul
assert_axioms PQZcash.Hinoki.Bitz.prod_maskLeaves
assert_axioms PQZcash.Hinoki.Bitz.prod_foldLeaves
assert_axioms PQZcash.Hinoki.Bitz.fold_mul_prod_eq_iff
assert_axioms PQZcash.Hinoki.Bitz.prod_congruence_eq_one_iff
assert_axioms PQZcash.Hinoki.Key.fold_of_bitzReductionWithin
assert_axioms PQZcash.Hinoki.Key.congruence_of_bitzReductionWithin
-- For the three fingerprints of an accepted stage, every hypothesis of the statement of a
-- congruence is discharged.
assert_axioms PQZcash.Hinoki.Bitz.coefficient_lt_of_mem_fingerprintTerms
assert_axioms PQZcash.Hinoki.Key.fingerprint_of_bitzReductionWithin

/-! ## The ring switch (`PQZcash/Hinoki/RingSwitch.lean`, `PQZcash/Hinoki/RingSwitch/`) -/

-- The sixth stage of the verifier, for a key: what goes through the ring switch's transcript,
-- the two passes over the binary circuit, and the claims that are computed. The key check runs
-- it on the Recovery key, after the BitZ reduction.
assert_computable PQZcash.Hinoki.RingSwitch.Circuit.read?
assert_computable PQZcash.Hinoki.RingSwitch.Circuit.answer
assert_computable PQZcash.Hinoki.RingSwitch.dualBasis
assert_computable PQZcash.Hinoki.RingSwitch.run +choice
assert_computable PQZcash.Hinoki.Key.ringSwitchSetup?
assert_computable PQZcash.Hinoki.Key.ringSwitchUsing +choice
assert_computable PQZcash.Hinoki.Key.ringSwitch +choice
assert_computable PQZcash.Hinoki.Key.ringSwitchOfBytesUsing +choice
assert_computable PQZcash.Hinoki.Key.ringSwitchOfBytes +choice
assert_axioms PQZcash.Hinoki.RingSwitch.runTables_run
assert_axioms PQZcash.Hinoki.Key.runTables_ringSwitchUsing
assert_axioms PQZcash.Hinoki.Key.runTables_ringSwitchOfBytes

-- The stage and the passes over the circuit are computed with `F128.mulFast`, which is the
-- product of the field. So what they give is what the field's own product gives.
assert_axioms PQZcash.Hinoki.RingSwitch.Circuit.answer_eq
assert_axioms PQZcash.Hinoki.RingSwitch.run_mulFast

-- Where a pass reads a form byte by byte, it reads no more wires than the bytes hold, so a
-- form costs no more work than the bytes are long. The bound leaves out no wire of a form that
-- ends within the bytes.
assert_axioms PQZcash.Hinoki.RingSwitch.Circuit.min_wiresLeft

-- A program that runs the stage on proofs that ask the same of the binary circuit may take a
-- value that was taken before: it is the circuit's answer, and the stage is the verifier's.
-- What the stage asked, it keeps with the answers.
assert_computable PQZcash.Hinoki.RingSwitch.Circuit.answerWith
assert_axioms PQZcash.Hinoki.RingSwitch.answerOr_eq
assert_axioms PQZcash.Hinoki.RingSwitch.Circuit.answerWith_eq
assert_axioms PQZcash.Hinoki.Key.ringSwitchUsing_answerWith
assert_axioms PQZcash.Hinoki.RingSwitch.asked_of_refused

-- What an accepted exchange read: blocks and rounds of the lengths that they have to have, a
-- sacrifice challenge that is not zero, a weight for each bound bit, and 128 values of trace
-- zero.
assert_axioms PQZcash.Hinoki.RingSwitch.of_binaryExchange
assert_axioms PQZcash.Hinoki.RingSwitch.of_bindingExchange
assert_axioms PQZcash.Hinoki.RingSwitch.of_traceExchange
-- The masks that the sumcheck over the products reads are those that the layout counts. So
-- the test that the Rust makes of the two counts never refuses, and is not made here.
assert_axioms PQZcash.Hinoki.RingSwitch.masks_of_binaryExchange

-- What an accepted stage leaves: a batched claim with a weight for each mask before the
-- opening's sumcheck, a round for each bit of an address, and a packed claim with a weight for
-- each word of the witness and its masks, which is the number that the key's layouts give.
assert_axioms PQZcash.Hinoki.RingSwitch.size_weights_pack
assert_axioms PQZcash.Hinoki.RingSwitch.of_run
assert_axioms PQZcash.Hinoki.Key.endWord_le_of_bitz?
assert_axioms PQZcash.Hinoki.Key.of_ringSwitchUsing
assert_axioms PQZcash.Hinoki.Key.dataWords?_of_ringSwitchUsing

-- A round of either sumcheck: the claim after it is the value of the round's polynomial at the
-- challenge. The claim after the rounds of the opening's sumcheck is linear in what the prover
-- sent, with the weights that the packed claim gives the masks.
assert_axioms PQZcash.Hinoki.RingSwitch.claimAfter_round
assert_axioms PQZcash.Hinoki.RingSwitch.eval_binaryRound
assert_axioms PQZcash.Hinoki.RingSwitch.claimAfter_eq

-- The trace of the 128-bit field (`PQZcash/Hinoki/RingSwitch/Trace.lean`). It is additive,
-- and the trace of a square is the trace. The verifier tests a trace by a mask, which holds
-- the traces of the basis: the kernel takes 128 squares and one trace for that. So the
-- verifier's test is that the trace is zero.
assert_axioms PQZcash.Hinoki.RingSwitch.trace_add
assert_axioms PQZcash.Hinoki.RingSwitch.trace_mul_self
assert_axioms PQZcash.Hinoki.RingSwitch.traceWitnesses_spec
assert_axioms PQZcash.Hinoki.RingSwitch.trace_rho
assert_axioms PQZcash.Hinoki.RingSwitch.trace_basis
assert_axioms PQZcash.Hinoki.RingSwitch.traceZero_iff

/-! ## The BEEP opening (`PQZcash/Hinoki/Beep/`) -/

-- The seventh and last stage of the verifier, for a key: what goes through the opening's two
-- transcripts, and whether the verifier accepts.
assert_computable PQZcash.Hinoki.Beep.runExchange +choice
assert_computable PQZcash.Hinoki.Key.beepOpeningWithin +choice
assert_computable PQZcash.Hinoki.Key.beepOpening +choice
assert_computable PQZcash.Hinoki.Key.beepAccepts +choice
assert_axioms PQZcash.Hinoki.Beep.runTables_runExchange
assert_axioms PQZcash.Hinoki.Key.runTables_beepOpeningWithin
assert_axioms PQZcash.Hinoki.Key.runTables_beepAccepts

-- The verifier, on the bytes of a proof: the seven stages as one function of a key, the
-- public inputs and the bytes. The opening is of the packed claim that the ring switch
-- computed, on the bytes that the ring switch left, and the verifier accepts exactly if it
-- gets to the opening and the opening accepts. The key check runs it on the Recovery key.
assert_computable PQZcash.Hinoki.Key.beepOfBytesUsing +choice
assert_computable PQZcash.Hinoki.Key.beepOfBytes +choice
assert_computable PQZcash.Hinoki.Beep.accepted +choice
assert_computable PQZcash.Hinoki.Key.verify +choice
assert_axioms PQZcash.Hinoki.Key.runTables_beepOfBytes
assert_axioms PQZcash.Hinoki.Key.runTables_verify

-- The S1 verifier, message extractor and soundness proofs for zakura-core/common.
-- The Recovery probability bound below uses the older suite.
assert_computable PQZcash.Hinoki.Common.verify +choice
assert_computable PQZcash.Hinoki.Common.keyDigest
assert_computable PQZcash.Hinoki.Common.circuitDigest? +choice
assert_axioms PQZcash.Hinoki.Common.Fixed.home_bounds
assert_axioms PQZcash.Hinoki.Common.Fixed.home_injective
assert_axioms PQZcash.Hinoki.Common.Fixed.group_home
assert_axioms PQZcash.Hinoki.Common.of_decodeProof
assert_axioms PQZcash.Hinoki.Common.decodeProof_encode
assert_axioms PQZcash.Hinoki.Common.Accepted.seedless
assert_axioms PQZcash.Hinoki.Common.dkt26_interleaved
assert_axioms PQZcash.Hinoki.Common.payment_two_deep
assert_axioms PQZcash.Hinoki.Common.payment_five_deep
assert_axioms PQZcash.Hinoki.Common.ranges_of_schedule
assert_axioms PQZcash.Hinoki.Common.Schedule.deepBound_of_check
assert_axioms PQZcash.Hinoki.Common.payment_two_deep_bound
assert_axioms PQZcash.Hinoki.Common.payment_five_deep_bound
assert_axioms PQZcash.Hinoki.Common.support_of_ranges
assert_axioms PQZcash.Hinoki.Common.ExceptionalSupport.foldPoints
assert_axioms PQZcash.Hinoki.Common.ExceptionalSupport.points
assert_axioms PQZcash.Hinoki.Common.support_default
assert_axioms PQZcash.Hinoki.Composition.ncard_gate_preimage
assert_axioms PQZcash.Hinoki.Common.Wire.read_digest
assert_axioms PQZcash.Hinoki.Common.Wire.read_sample
assert_axioms PQZcash.Hinoki.Common.Wire.input_inj
assert_axioms PQZcash.Hinoki.Common.Wire.personalizations
assert_axioms PQZcash.Hinoki.Common.Wire.frame_binding
assert_axioms PQZcash.Hinoki.Common.Wire.binding_input_inj
assert_axioms PQZcash.Hinoki.Common.Wire.frame_opening
assert_axioms PQZcash.Hinoki.Common.Wire.frame_reduction
assert_axioms PQZcash.Hinoki.Common.Wire.frame_ring
assert_axioms PQZcash.Hinoki.Common.Wire.opening_fixes_claim
assert_axioms PQZcash.Hinoki.Common.Wire.opening_input_inj
assert_axioms PQZcash.Hinoki.Common.Wire.stream_eq_of_frame
assert_axioms PQZcash.Hinoki.Common.Wire.of_reductionDigest
assert_axioms PQZcash.Hinoki.Common.Wire.handoff_prob_le
assert_axioms PQZcash.Hinoki.Common.Wire.handoff_risk_prob_le
assert_axioms PQZcash.Hinoki.Common.Wire.ring_input_inj
assert_axioms PQZcash.Hinoki.Common.Wire.reindex_prob_eq
assert_axioms PQZcash.Hinoki.Common.Wire.byte_soundness_prob_le
assert_axioms PQZcash.Hinoki.Common.Wire.labelled_soundness_prob_le
assert_axioms PQZcash.Hinoki.Common.pending_digest
assert_axioms PQZcash.Hinoki.Common.pending_sample
assert_axioms PQZcash.Hinoki.Common.dot_extend
assert_axioms PQZcash.Hinoki.Common.finalWords_le
assert_axioms PQZcash.Hinoki.Common.of_verify
assert_axioms PQZcash.Hinoki.Common.of_firstQueries
assert_axioms PQZcash.Hinoki.Common.of_exchange
assert_axioms PQZcash.Hinoki.Common.of_opening
assert_axioms PQZcash.Hinoki.Common.Accepted.openingChecks
assert_axioms PQZcash.Hinoki.Common.stages_of_run
assert_axioms PQZcash.Hinoki.Common.target_count
assert_axioms PQZcash.Hinoki.Common.bitSumcheckClaim_or_hit
assert_axioms PQZcash.Hinoki.Common.retry_cost
assert_axioms PQZcash.Hinoki.Common.samples_le
assert_axioms PQZcash.Hinoki.Common.fingerprintWay_le
assert_axioms PQZcash.Hinoki.Common.bitzWays
assert_axioms PQZcash.Hinoki.Common.relation_of_run
assert_axioms PQZcash.Hinoki.Common.relation_of_verify
assert_computable PQZcash.Hinoki.Common.Decode.select +choice
assert_computable PQZcash.Hinoki.Common.Decode.measured +choice
assert_computable PQZcash.Hinoki.Common.Decode.straightLine +choice
assert_axioms PQZcash.Hinoki.Common.Decode.RR.substitute
assert_axioms PQZcash.Hinoki.Common.Decode.RR.weight_child
assert_axioms PQZcash.Hinoki.Common.Decode.RR.sum_mass
assert_axioms PQZcash.Hinoki.Common.Decode.RR.Fits.child_le
assert_axioms PQZcash.Hinoki.Common.Decode.Split.refineOne_le
assert_axioms PQZcash.Hinoki.Common.Decode.Split.stages_bound
assert_axioms PQZcash.Hinoki.Common.Decode.Split.candidates_bound
assert_axioms PQZcash.Hinoki.Common.Decode.Split.field_eq
assert_axioms PQZcash.Hinoki.Common.Decode.Split.field_bound
assert_axioms PQZcash.Hinoki.Common.Decode.RR.level_eq
assert_axioms PQZcash.Hinoki.Common.Decode.RR.walk_eq
assert_axioms PQZcash.Hinoki.Common.Decode.RR.leaves_le
assert_axioms PQZcash.Hinoki.Common.Decode.RR.work_le
assert_axioms PQZcash.Hinoki.Common.Decode.RR.search_bound
assert_axioms PQZcash.Hinoki.Common.Decode.Dense.witness_bound
assert_axioms PQZcash.Hinoki.Common.Decode.Dense.solve_eq
assert_axioms PQZcash.Hinoki.Common.Decode.Dense.solve_bound
assert_axioms PQZcash.Hinoki.Common.Decode.visits_le
assert_axioms PQZcash.Hinoki.Common.Decode.timedLane_eq
assert_axioms PQZcash.Hinoki.Common.Decode.packedBackend_bound
assert_axioms PQZcash.Hinoki.Common.Decode.straightLine_eq
assert_axioms PQZcash.Hinoki.Common.Decode.straightLine_bound
assert_axioms PQZcash.Hinoki.Common.Decode.straightLine_extract_prob_le
assert_axioms PQZcash.Hinoki.Common.Decode.trace_bit
assert_axioms PQZcash.Hinoki.Common.Decode.recover
assert_axioms PQZcash.Hinoki.Common.Decode.cert
assert_axioms PQZcash.Hinoki.Common.Decode.lane_complete
assert_axioms PQZcash.Hinoki.Common.Decode.length_decode
assert_axioms PQZcash.Hinoki.Common.Decode.length_prefixes
assert_axioms PQZcash.Hinoki.Common.Decode.complete
assert_axioms PQZcash.Hinoki.Common.Decode.mem_eligible
assert_axioms PQZcash.Hinoki.Common.Decode.select_eq
assert_axioms PQZcash.Hinoki.Common.Decode.rows_eq
assert_axioms PQZcash.Hinoki.Common.Decode.cols_eq
assert_axioms PQZcash.Hinoki.Common.Decode.list_le
assert_axioms PQZcash.Hinoki.Common.Decode.join_count
assert_axioms PQZcash.Hinoki.Common.Decode.meter_eq
assert_axioms PQZcash.Hinoki.Common.Decode.meter_bound
assert_axioms PQZcash.Hinoki.Common.Decode.measured_eq
assert_axioms PQZcash.Hinoki.Common.Decode.measured_bound
assert_axioms PQZcash.Hinoki.Common.Decode.log_length_le
assert_axioms PQZcash.Hinoki.Common.Decode.volume_le
assert_axioms PQZcash.Hinoki.Common.Decode.inputSize_le
assert_axioms PQZcash.Hinoki.Common.Decode.measured_bound_of_budget
assert_axioms PQZcash.Hinoki.Common.Decode.measured_extract_prob_le
assert_computable PQZcash.Hinoki.Common.extract +choice
assert_axioms PQZcash.Hinoki.Common.firstWord_or_broken
assert_axioms PQZcash.Hinoki.Common.opening_bounds
assert_axioms PQZcash.Hinoki.Common.packed_or_event
assert_axioms PQZcash.Hinoki.Common.queries_of_opening
assert_axioms PQZcash.Hinoki.Common.extract_or_event
assert_axioms PQZcash.Hinoki.Common.extract_of_verify
assert_axioms PQZcash.Hinoki.Common.bindingWay_le
assert_axioms PQZcash.Hinoki.Common.firstWord_stable
assert_axioms PQZcash.Hinoki.Common.binding_or_tree
assert_axioms PQZcash.Hinoki.Common.treeEvent_le
assert_axioms PQZcash.Hinoki.Common.reduction_prob_le
assert_axioms PQZcash.Hinoki.Common.bindingAndTreeError_eq
assert_axioms PQZcash.Hinoki.Common.compact_error_bound
assert_axioms PQZcash.Hinoki.Common.default_error_bound
assert_axioms PQZcash.Hinoki.Common.Accepted.expands
assert_axioms PQZcash.Hinoki.Common.Accepted.header_fixes_claim
assert_axioms PQZcash.Hinoki.Common.challengesAt_of_cut
assert_axioms PQZcash.Hinoki.Common.previous_eq
assert_axioms PQZcash.Hinoki.Common.roundWay_le
assert_axioms PQZcash.Hinoki.Common.rounds_prob_le
assert_axioms PQZcash.Hinoki.Common.History.Ran.nonceCount
assert_axioms PQZcash.Hinoki.Common.Trace.nonceCount
assert_axioms PQZcash.Hinoki.Common.Touch.unique
assert_axioms PQZcash.Hinoki.Composition.workTestHit_charged
assert_axioms PQZcash.Hinoki.Composition.Opening.blockHit_charged_of_card
assert_axioms PQZcash.Hinoki.Common.routedWay_charged
assert_axioms PQZcash.Hinoki.Common.Schedule.slot_points
assert_axioms PQZcash.Hinoki.Common.Schedule.slot_queries
assert_axioms PQZcash.Hinoki.Common.Schedule.openingRate_le_sum
assert_axioms PQZcash.Hinoki.Common.routed_charged
assert_axioms PQZcash.Hinoki.Common.routed_prob_le
assert_axioms PQZcash.Hinoki.Common.body_charged
assert_axioms PQZcash.Hinoki.Common.reduction_budget_prob_le
assert_axioms PQZcash.Hinoki.Common.ordered_outcome
assert_axioms PQZcash.Hinoki.Common.fixed_at_cut
assert_axioms PQZcash.Hinoki.Common.History.ran_of_exchange
assert_axioms PQZcash.Hinoki.Common.History.length_of_header
assert_axioms PQZcash.Hinoki.Common.History.reads_parse
assert_axioms PQZcash.Hinoki.Common.History.worked_of_ran
assert_axioms PQZcash.Hinoki.Common.History.tail_of_ran
assert_axioms PQZcash.Hinoki.Common.History.sampled_pin
assert_axioms PQZcash.Hinoki.Common.History.queried_of_ran
assert_axioms PQZcash.Hinoki.Common.Accepted.header_size
assert_axioms PQZcash.Hinoki.Common.Accepted.second_offset
assert_axioms PQZcash.Hinoki.Common.secondWord_stable
assert_axioms PQZcash.Hinoki.Common.Trace.fixed
assert_axioms PQZcash.Hinoki.Common.Accepted.exchange_hit
assert_axioms PQZcash.Hinoki.Common.ordered_reduction_prob_le
assert_axioms PQZcash.Hinoki.Common.ordered_events_le
assert_axioms PQZcash.Hinoki.Common.ordered_counted
assert_axioms PQZcash.Hinoki.Common.soundness_reduction_prob_le
assert_axioms PQZcash.Hinoki.Common.extract_ordered
assert_axioms PQZcash.Hinoki.Common.extract_reduction_prob_le
assert_axioms PQZcash.Hinoki.Common.Accepted.stable
assert_axioms PQZcash.Hinoki.Common.Accepted.checked
assert_axioms PQZcash.Hinoki.Common.stage_cases
assert_axioms PQZcash.Hinoki.Common.fingerprintWay_stage
assert_axioms PQZcash.Hinoki.Common.bitzWays_charged
assert_axioms PQZcash.Hinoki.Composition.pallasGrind_work
assert_axioms PQZcash.Hinoki.Common.bound_pallas_work
assert_axioms PQZcash.Hinoki.Common.workedPallas_stage
assert_axioms PQZcash.Hinoki.Common.worked_breaks
assert_axioms PQZcash.Hinoki.Common.pallasList_stage
assert_axioms PQZcash.Hinoki.Common.pallasList_terms
assert_axioms PQZcash.Hinoki.Common.circuitWays_stage
assert_axioms PQZcash.Hinoki.Common.shared_prob_le
assert_axioms PQZcash.Hinoki.Common.stage_prob_le
assert_axioms PQZcash.Hinoki.Common.extract_prob_le
assert_axioms PQZcash.Hinoki.Common.soundness_prob_le
assert_computable PQZcash.Hinoki.Common.keyBits?
assert_computable PQZcash.Hinoki.Common.checkKey
assert_axioms PQZcash.Hinoki.Common.checkKey_of_keyBits
assert_axioms PQZcash.Hinoki.Common.checkKey_of_le
assert_axioms PQZcash.Hinoki.Common.openingRate_le
assert_axioms PQZcash.Hinoki.Common.payment_two_opening_bound
assert_axioms PQZcash.Hinoki.Common.payment_five_opening_bound
assert_axioms PQZcash.Hinoki.Common.verifierUnits_le
assert_axioms PQZcash.Hinoki.Common.verifier_error_bound
assert_axioms PQZcash.Hinoki.Common.extract_budget_prob_le
assert_axioms PQZcash.Hinoki.Common.soundness_budget_prob_le
assert_axioms PQZcash.Hinoki.Common.checkBudget_of_rates
assert_axioms PQZcash.Hinoki.Common.payment_budget_checks
assert_axioms PQZcash.Hinoki.Common.payment_soundness_prob_le
assert_axioms PQZcash.Hinoki.Common.switch_budget_checks
assert_axioms PQZcash.Hinoki.Common.switch_soundness_prob_le
assert_axioms PQZcash.Hinoki.Common.switch_bundle_prob_le
assert_axioms PQZcash.Hinoki.Common.switch_single_join_split_prob_le
assert_axioms PQZcash.Hinoki.Common.product_gate_error_bound
assert_axioms PQZcash.Hinoki.Common.binary_circuit_error_bound
assert_axioms PQZcash.Hinoki.Common.indexed_lookup_error_bound
assert_axioms PQZcash.Hinoki.Common.binary_circuit_query_bounds

-- What an accepted verifier opened: a packed claim of the proof's commitment, with a weight
-- for each data word of the key's policy, which the opening extended and read to the end of
-- the bytes that the ring switch left.
assert_axioms PQZcash.Hinoki.Beep.Policy.dataWords_of_new?
assert_axioms PQZcash.Hinoki.Beep.Policy.dataWords_of_ofFrame?
assert_axioms PQZcash.Hinoki.Key.dataWords?_of_policy?
assert_axioms PQZcash.Hinoki.Key.packed_of_ringSwitchUsing
assert_axioms PQZcash.Hinoki.Key.of_ringSwitchOfBytes

-- The two bounds, which the Rust does not have, only refuse: larger ones change nothing that
-- is accepted, in the mask's weights, in the exchange and in the stage.
assert_axioms PQZcash.Hinoki.Beep.Mask.extend_mono
assert_axioms PQZcash.Hinoki.Beep.exchange_mono
assert_axioms PQZcash.Hinoki.Beep.runExchange_mono
assert_axioms PQZcash.Hinoki.Key.beepOpeningWithin_mono

-- What an accepted stage read: the folds of its two levels with a first challenge that is not
-- zero, as many rows as each level has queries with their Merkle checks accepted, and a final
-- message that opens the claim. The rows of the second level fold to the final message's
-- values, since each has a lane that is reconstructed.
assert_axioms PQZcash.Hinoki.Beep.of_exchange
assert_axioms PQZcash.Hinoki.Beep.cut_flatten
assert_axioms PQZcash.Hinoki.Beep.mem_insertPosition
assert_axioms PQZcash.Hinoki.Beep.insertPosition_of_mem
assert_axioms PQZcash.Hinoki.Beep.length_insertPosition_of_notMem
assert_axioms PQZcash.Hinoki.Beep.pairwise_insertPosition
assert_axioms PQZcash.Hinoki.Beep.lt_of_mem_insertPosition
assert_axioms PQZcash.Hinoki.Beep.length_le_of_pairwise
assert_axioms PQZcash.Hinoki.Beep.length_lt_of_pairwise
assert_axioms PQZcash.Hinoki.Beep.of_runExchange
assert_axioms PQZcash.Hinoki.Key.of_beepOpeningWithin
assert_axioms PQZcash.Hinoki.Beep.Read.dot_row
assert_axioms PQZcash.Hinoki.Beep.dot_reconstruct

-- Two tests of the Rust that do not refuse. The opening reads exactly the siblings that a
-- Merkle check takes, so the Rust's test of their number decides nothing. And a row of the
-- final level always has a lane to leave out: the weights of a Boolean cube sum to 1.
assert_axioms PQZcash.Hinoki.Beep.climb_siblingCount
assert_axioms PQZcash.Hinoki.Beep.sum_eqTable
assert_axioms PQZcash.Hinoki.Beep.omittedLane_eqTable_isSome

-- The compact mask (`PQZcash/Hinoki/Beep/Mask.lean`): the weights of a claim, extended to the
-- committed message, with BLAKE3's stream for the verifier's mixer. They are one for each
-- word, and they open the data words that the mask hides, for every message and every stream.
assert_computable PQZcash.Hinoki.Beep.Mask.extend
assert_computable PQZcash.Hinoki.Beep.blake3Mixer
assert_axioms PQZcash.Hinoki.Beep.Mask.size_extend
assert_axioms PQZcash.Hinoki.Beep.Mask.dot_extend
-- A policy that key generation builds, and so the policy of a key, has room for the pads of its
-- mask: the Rust takes for granted that it has no more data words than words.
assert_axioms PQZcash.Hinoki.Beep.Policy.dataWords_add_le_of_new?
assert_axioms PQZcash.Hinoki.Beep.Policy.dataWords_add_le_of_ofFrame?

-- The final test is computed with `F128.mulFast`, which is the product of the field. So it is
-- the test that the field's own product gives.
assert_computable PQZcash.Hinoki.Beep.Folded.opensOf
assert_axioms PQZcash.Hinoki.Beep.Folded.opensOf_eq

-- What the steps keep (`PQZcash/Hinoki/Beep/Claim.lean`), with an honest prover's messages: a
-- batch, a fold, and the batch between the levels each leave the sum of the message that they
-- leave with the weights that they leave.
assert_axioms PQZcash.Hinoki.Beep.dot_batchWeights
assert_axioms PQZcash.Hinoki.Beep.dot_bindLow
assert_axioms PQZcash.Hinoki.Beep.dot_bindLow_left
assert_axioms PQZcash.Hinoki.Beep.Fold.claim_eq_dot
assert_axioms PQZcash.Hinoki.Beep.joinClaim_eq_dot

-- The weights of a point of the code (`PQZcash/Hinoki/Beep/Basis.lean`): the scaled weights
-- are the weights times the scale, and there are as many as a lane has words.
assert_axioms PQZcash.Hinoki.Beep.NovelBasis.scaledWeights_eq_map
assert_axioms PQZcash.Hinoki.Beep.NovelBasis.length_weights

/-! ## The verifier (`PQZcash/Hinoki/Verifier.lean`) -/

-- The start of the verifier, and what an accepted start leaves in the circuit transcript: the
-- header, the sample of the proof of work, and the nonce.
assert_computable PQZcash.Hinoki.Verifier.start +choice
assert_axioms PQZcash.Hinoki.Verifier.history_of_start
assert_axioms PQZcash.Hinoki.Verifier.length_cellBytes

-- Binding. The header determines the statement and the commitment, and the transcript of an
-- accepted start determines the header and the nonce. That transcript is valid, so the query of
-- a challenge that is sampled from it determines it.
assert_axioms PQZcash.Hinoki.Verifier.header_inj
assert_axioms PQZcash.Hinoki.Verifier.statement_eq_of_start_eq
assert_axioms PQZcash.Hinoki.Verifier.valid_of_start

/-! ## BLAKE3 (`PQZcash/Hash/Blake3.lean`) -/

-- BLAKE3 itself, computed: what the checks of the captures against BLAKE3 evaluate.
assert_computable PQZcash.Hash.Blake3.Mode.root
-- A counter below `2 ^ 64` is its two words: two blocks of the output with indices below that
-- have different counters.
assert_axioms PQZcash.Hash.Blake3.counter_inj

-- BLAKE3 of a byte array, chunk by chunk and in tasks, which the key check hashes a compiled
-- circuit with (`PQZcash/Hash/Blake3/Bytes.lean`). It is the root that `Mode.root` gives.
assert_computable PQZcash.Hash.Blake3.Mode.rootOfBytes
assert_axioms PQZcash.Hash.Blake3.Mode.rootOfBytes_eq

-- The root of BLAKE3's tree is `finish` on the stack of the chunks before the last, which is the
-- form that the statements of the tree's shape are about. The prefixes of a stream share that
-- stack, and hashing a prefix from what is shared gives the same root.
assert_axioms PQZcash.Hash.Blake3.rootFrom_eq
assert_axioms PQZcash.Hash.Blake3.Prefixes.root_eq

/-! ## Captures of the Rust verifier (`PQZcash/Hinoki/Capture/`) -/

-- The checks that the fixtures under `PQZcash/Hinoki/Fixtures/` run by `native_decide`. Each
-- fixture's own `TrustBoundary.lean` accounts for that compiler trust. These entries bound what
-- the compiled code is: definitions of this library, with none of them replaced.
assert_computable PQZcash.Hinoki.Capture.replays +choice
assert_computable PQZcash.Hinoki.Capture.replaysBlake3 +choice
assert_computable PQZcash.Hinoki.Capture.hashesAreBlake3
assert_computable PQZcash.Hinoki.Capture.proofDecodes +choice
assert_computable PQZcash.Hinoki.Capture.bindsStatement
assert_computable PQZcash.Hinoki.Capture.openedWeights
assert_computable PQZcash.Hinoki.Capture.stagesAgree
assert_computable PQZcash.Hinoki.Capture.tablesAgree
assert_computable PQZcash.Hinoki.Capture.batchAgrees

-- What those checks read from a proof at fixed offsets are the parts of the decoded proof.
assert_axioms PQZcash.Hinoki.Capture.readers_of_decodedProof?

-- The start of the verifier, compared with a run. No fixture runs the comparison: it follows
-- from the replay of the run, from the binding of its circuit transcript and from the decoding
-- of its proof. The header that the start absorbs is the one that `bindsCircuit` compares with
-- the stream of the run.
assert_computable PQZcash.Hinoki.Capture.instanceAgrees +choice
assert_computable PQZcash.Hinoki.Capture.startAgrees +choice
assert_computable PQZcash.Hinoki.Capture.startReady +choice
assert_axioms PQZcash.Hinoki.Capture.header_eq_circuitHeader
assert_axioms PQZcash.Hinoki.Capture.startAgreesWith_of_replaysWith

-- What a replay establishes at one of its events (`PQZcash/Hinoki/Capture/Replay/Lemmas.lean`).
-- The loop of the replay is a recursion on the events. Every event only adds to the model's
-- transcript, so at each event the bytes of that transcript are the first bytes of the stream.
assert_axioms PQZcash.Hinoki.Capture.TranscriptCapture.replay_eq
assert_axioms PQZcash.Hinoki.Capture.Cursor.history_of_step
assert_axioms PQZcash.Hinoki.Capture.TranscriptCapture.step_of_replays
assert_axioms PQZcash.Hinoki.Capture.Cursor.of_step_circuitWork

-- A key file, read into a key, and the comparisons of a key with a capture that the key check
-- runs (`PQZcash/Hinoki/Capture/Key.lean`).
assert_computable PQZcash.Hinoki.Capture.KeyFile.key +choice
assert_computable PQZcash.Hinoki.Capture.wordsAgree
assert_computable PQZcash.Hinoki.Capture.openingsAgree
assert_computable PQZcash.Hinoki.Capture.openingLengthAgrees +choice

-- The verifier for a key, to its first proof of work, compared with a run. The key check runs
-- the comparison for the Recovery key, and it follows from what a fixture has for any key with
-- the fixture's header, declaration and shape.
assert_computable PQZcash.Hinoki.Capture.keyStartAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.keyStartAgreesWith_of_agrees

-- The masked Pallas reduction for a key, compared with a run: its transcript and its claim, and
-- the weights that it leaves the slots, against the claim of the run's bit sumcheck. The
-- coordinates that the latter is computed in add and multiply as the fp64 extension does.
assert_computable PQZcash.Hinoki.Capture.pallasRun +choice
assert_computable PQZcash.Hinoki.Capture.pallasMatches +choice
assert_computable PQZcash.Hinoki.Capture.pallasAgreesWith +choice
assert_computable PQZcash.Hinoki.Capture.slotWeightsAgree +choice
assert_computable PQZcash.Hinoki.BitWeights.weightColumns +choice
assert_computable PQZcash.Hinoki.BitWeights.weightAt +choice
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_ofField
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_mul
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_add
assert_axioms PQZcash.Hinoki.BitWeights.toField_weightAt
-- More of the coordinates, which the proofs about the weights take: the difference, the multiple
-- by an element of the prime field and the one are the field's, the table of a point of `k`
-- coordinates has `2 ^ k` entries, each from the table of the point with a coordinate less, and
-- the vertex of the cube at an address is the point whose coordinates are the address's bits.
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_sub
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_scale
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_one
assert_axioms PQZcash.Hinoki.BitWeights.eqTable_append
assert_axioms PQZcash.Hinoki.BitWeights.size_eqTable
assert_axioms PQZcash.Hinoki.BitWeights.getD_eqTable_append
assert_computable PQZcash.Hinoki.BitWeights.vertex +choice

-- The fp64 bit sumcheck for a key, compared with a run: its transcript, and the five parts of
-- its claim. The run through the fourth stage has the run through the third.
assert_computable PQZcash.Hinoki.Capture.bitSumcheckRun +choice
assert_computable PQZcash.Hinoki.Capture.bitSumcheckMatches +choice
assert_computable PQZcash.Hinoki.Capture.bitSumcheckAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.pallasRun_eq_map_bitSumcheckRun

-- The BitZ reduction for a key, compared with a run: its two transcripts and its claim. The run
-- through the fifth stage has the run through the fourth.
assert_computable PQZcash.Hinoki.Capture.bitzRunUsing +choice
assert_computable PQZcash.Hinoki.Capture.bitzRun +choice
assert_computable PQZcash.Hinoki.Capture.knownOf +choice
assert_computable PQZcash.Hinoki.Capture.sumClaimMatches
assert_computable PQZcash.Hinoki.Capture.bitzMatches +choice
assert_computable PQZcash.Hinoki.Capture.bitzAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.bitSumcheckRun_eq_map_bitzRun
-- The key check takes the claim of an earlier run that read the same reduction. That run is
-- still the verifier's, and the claim that is kept is the verifier's claim.
assert_axioms PQZcash.Hinoki.Capture.bitzRunUsing_claimOfWith
assert_axioms PQZcash.Hinoki.Capture.knownOf_bitzRun

-- The binary circuit and the ring switch for a key, compared with a run
-- (`PQZcash/Hinoki/Capture/RingSwitch.lean`): the stage's transcript, its two claims with
-- their values at the capture's point, the weights of the bound bits, and the packed claim
-- with each of its weights. The run through the sixth stage has the run through the fifth.
assert_computable PQZcash.Hinoki.Key.openingPrefix?
assert_computable PQZcash.Hinoki.Capture.ringSwitchRunUsing +choice
assert_computable PQZcash.Hinoki.Capture.ringSwitchRun +choice
assert_computable PQZcash.Hinoki.Capture.askedOf
assert_computable PQZcash.Hinoki.Capture.evaluated
assert_computable PQZcash.Hinoki.Capture.claimMatches
assert_computable PQZcash.Hinoki.Capture.bindingsMatch
assert_computable PQZcash.Hinoki.Capture.packedMatches
assert_computable PQZcash.Hinoki.Capture.ringSwitchMatches +choice
assert_computable PQZcash.Hinoki.Capture.ringSwitchAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.bitzRun_eq_map_ringSwitchRun
-- The key check takes the answers of the binary circuit from an earlier run, and from the
-- values of an earlier run's claims. The run is still the verifier's, and what is kept is
-- what the circuit answers.
assert_axioms PQZcash.Hinoki.Capture.ringSwitchRunUsing_answerWith
assert_axioms PQZcash.Hinoki.Capture.askedOf_ringSwitchRun
assert_axioms PQZcash.Hinoki.Capture.asked_evaluated

-- What the fixtures read a refused value with.
assert_computable PQZcash.Hinoki.Capture.firstPallasElement?
assert_computable PQZcash.Hinoki.Capture.firstColumn?
assert_computable PQZcash.Hinoki.Capture.traceOf?
assert_computable PQZcash.Hinoki.Capture.reductionStream?
assert_computable PQZcash.Hinoki.Capture.TranscriptCapture.absorbedLast?
assert_computable PQZcash.Hinoki.Capture.TranscriptCapture.run?

-- The fingerprint of a table is the evaluation of its multilinear extension
-- (`PQZcash/Hinoki/Capture/Fingerprint.lean`), so the Schwartz–Zippel bound above is a bound on
-- fingerprints: over any finite field of characteristic two, and with the size of Hinoki's field
-- written out.
assert_axioms PQZcash.Polynomial.multilinear_eq_eval
assert_axioms PQZcash.Polynomial.multilinear_agreement_prob_le
assert_axioms PQZcash.Hinoki.Capture.fingerprint_agreement_prob_le

-- The evaluation of a sum claim's weights over the grid is taken term by term
-- (`PQZcash/Polynomial/MultilinearFold.lean`): a term's is the product of its two tables'
-- evaluations, and the evaluation is additive over terms.
assert_axioms PQZcash.Polynomial.multilinear_grid
assert_axioms PQZcash.Polynomial.multilinear_zipWith_add

-- The oracles answered by BLAKE3 (`PQZcash/Hinoki/Blake3.lean`), which the checks against BLAKE3
-- compute. The functions that hash under another context string are for the fixtures' tests of
-- those checks.
assert_computable PQZcash.Hinoki.blake3Tables
assert_computable PQZcash.Hinoki.Capture.tablesWithContext
assert_computable PQZcash.Hinoki.Capture.tablesWithNodeString

-- The replay against BLAKE3 hashes every prefix of a stream. The fixtures evaluate it with the
-- work of each stream shared between its prefixes (`Hash.Blake3.Prefixes.root_eq` above), and
-- these say that the sharing changes nothing: the answers of the oracles, and the replay.
assert_axioms PQZcash.Hinoki.Capture.sharingTables_eq
assert_axioms PQZcash.Hinoki.Capture.replaysBlake3_eq

-- The BEEP opening for a key, compared with a run (`PQZcash/Hinoki/Capture/Beep.lean`): the two
-- transcripts, the claim of each level, each Merkle check, and where a refused run stopped. The
-- opening is the last stage of the verifier's run on the capture's public inputs and proof, so
-- nothing of its claim is read from the run. That run has the run through the sixth stage,
-- and it accepts exactly if the verifier accepts the capture's proof.
assert_computable PQZcash.Hinoki.Capture.beepRunUsing +choice
assert_computable PQZcash.Hinoki.Capture.beepRun +choice
assert_computable PQZcash.Hinoki.Capture.openingOf +choice
assert_computable PQZcash.Hinoki.Capture.beepMatches
assert_computable PQZcash.Hinoki.Capture.beepAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.ringSwitchRun_eq_map_beepRun
assert_axioms PQZcash.Hinoki.Capture.accepted_beepRun
-- The key check takes the claim of the BitZ reduction and the answers of the binary circuit
-- from an earlier run. The run is still the verifier's.
assert_axioms PQZcash.Hinoki.Capture.beepRunUsing_answerWith

/-! ## The soundness of the sumchecks (`Polynomial/Sumcheck.lean`, `Hinoki/Soundness/`) -/

-- The sumcheck, round by round. If the claim after a round is true, the claim before it is true
-- or the challenge is where the prover's polynomial agrees with the honest one without being
-- it: a set of at most `d` elements, fixed before the challenge. All the rounds follow, for any
-- family of honest polynomials, and a polynomial in `n` variables gives such a family.
assert_axioms PQZcash.Polynomial.mem_agreeSet
assert_axioms PQZcash.Polynomial.card_agreeSet_le
assert_axioms PQZcash.Polynomial.Sumcheck.round
assert_axioms PQZcash.Polynomial.Sumcheck.round_of_sum
assert_axioms PQZcash.Polynomial.claimAfter_take_left
assert_axioms PQZcash.Polynomial.Sumcheck.card_roundSet_le
assert_axioms PQZcash.Polynomial.Sumcheck.roundSet_take
assert_axioms PQZcash.Polynomial.Sumcheck.claim_eq_or_mem
assert_axioms PQZcash.Polynomial.Sumcheck.claim_eq_or_mem_of_sum
assert_axioms PQZcash.Polynomial.eval_quadraticRound
assert_axioms PQZcash.Polynomial.quadraticRound_zero_add_one
assert_axioms PQZcash.Polynomial.natDegree_quadraticRound_le
assert_axioms PQZcash.Polynomial.eval_fixFirst
assert_axioms PQZcash.Polynomial.degreeOf_fixFirst_le
assert_axioms PQZcash.Polynomial.sum_vertex_succ
assert_axioms PQZcash.Polynomial.eval_roundPolynomial
assert_axioms PQZcash.Polynomial.eval_roundPolynomial_zero_add_one
assert_axioms PQZcash.Polynomial.natDegree_roundPolynomial_le
assert_axioms PQZcash.Polynomial.partialSum_eq_eval
assert_axioms PQZcash.Polynomial.Sumcheck.isSum_ofMvPolynomial
assert_axioms PQZcash.Polynomial.sum_eq_or_mem_of_claimAfter
-- The verifier's sumchecks are of products of multilinear extensions of tables, and a
-- polynomial of degree at most 1 in each variable is the extension of its values on the cube.
assert_axioms PQZcash.Polynomial.degreeOf_extension_mul_le
assert_axioms PQZcash.Polynomial.sum_extension_mul
assert_axioms PQZcash.Polynomial.exists_vertex_eq
assert_axioms PQZcash.Polynomial.eq_extension_of_degreeOf_le
assert_axioms PQZcash.Polynomial.dot_eq_or_mem_of_claimAfter

-- The fp64 bit sumcheck (`PQZcash/Hinoki/Soundness/BitSumcheck.lean`). The verifier's rounds
-- are a sumcheck's, and the pads move its last claim by what the terminal's weights give them.
-- The weight of the terminal is the extension of the bits' weights: the loops that compute it
-- give polynomials of degree at most 1 in each coordinate of the point. So for a fixed
-- committed message, if the terminal holds of it, the claim that the rounds took holds of it or
-- the challenge of some round is in a set of at most 2 elements.
assert_axioms PQZcash.Hinoki.BitSumcheck.take_clearRounds
assert_axioms PQZcash.Hinoki.BitSumcheck.claimAfter_clearRounds
assert_axioms PQZcash.Hinoki.BitSumcheck.card_roundSetOf_le
assert_axioms PQZcash.Hinoki.BitSumcheck.dot_eq_or_mem
assert_axioms PQZcash.Hinoki.BitSumcheck.bitWeight_eq_dot
assert_axioms PQZcash.Hinoki.BitSumcheck.inWindow_eqTable
assert_axioms PQZcash.Hinoki.BitSumcheck.tableIn_weightColumns
assert_axioms PQZcash.Hinoki.BitSumcheck.exists_eval_weightAt
assert_axioms PQZcash.Hinoki.BitSumcheck.weightAt_eq_extension
assert_axioms PQZcash.Hinoki.BitSumcheck.card_roundSet_le
assert_axioms PQZcash.Hinoki.BitSumcheck.roundSet_take
assert_axioms PQZcash.Hinoki.BitSumcheck.batched_or_mem
assert_axioms PQZcash.Hinoki.BitSumcheck.length_rounds_of_exchange
assert_axioms PQZcash.Hinoki.Key.exchange_of_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Key.batched_or_mem_of_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Key.batched_or_mem_of_bitSumcheck

-- The gate sumcheck of the masked Pallas reduction (`PQZcash/Hinoki/Soundness/Pallas.lean`).
-- The claim after a round of `gateRounds`, at the pads, is the value at the challenge of the
-- polynomial that the round sent. The values of that polynomial at 0 and at 1 add up to the claim
-- before the round, and its degree is at most the number of the round's coefficients. A sacrifice
-- leaves its triple right, for pads that its forms hold of, or its challenge is the one value in
-- its set. The batch of the forms leaves the forms zero at the pads and the last form with the
-- value that the claim has, or its challenge is a root of a polynomial of the forms' values.
assert_axioms PQZcash.Hinoki.Pallas.result_forIn
assert_axioms PQZcash.Hinoki.Pallas.result_forIn_pure
assert_axioms PQZcash.Hinoki.Pallas.result_lift
assert_axioms PQZcash.Hinoki.Pallas.of_constrain
assert_axioms PQZcash.Hinoki.Pallas.reads_of_read
assert_axioms PQZcash.Hinoki.Pallas.reads_of_challenge
assert_axioms PQZcash.Hinoki.Pallas.reads_of_grind
assert_axioms PQZcash.Hinoki.Pallas.reads_of_message
assert_axioms PQZcash.Hinoki.Pallas.sentPolynomial_zero_add_one
assert_axioms PQZcash.Hinoki.Pallas.natDegree_sentPolynomial_le
assert_axioms PQZcash.Hinoki.Pallas.eval_roundClaim
assert_axioms PQZcash.Hinoki.Pallas.of_maskedProduct
assert_axioms PQZcash.Hinoki.Pallas.of_sacrifice
assert_axioms PQZcash.Hinoki.Pallas.card_sacrificeSet
assert_axioms PQZcash.Hinoki.Pallas.tripleAt_or_mem_sacrificeSet
assert_axioms PQZcash.Hinoki.Pallas.tripleAt_or_mem_of_sacrifice
assert_axioms PQZcash.Hinoki.Pallas.of_mul
assert_axioms PQZcash.Hinoki.Pallas.Multiplied.holds
assert_axioms PQZcash.Hinoki.Pallas.Multiplied.of_reads
assert_axioms PQZcash.Hinoki.Pallas.Multiplied.trans
assert_axioms PQZcash.Hinoki.Pallas.Multiplied.of_mul
assert_axioms PQZcash.Hinoki.Pallas.two_le_gateDegree
assert_axioms PQZcash.Hinoki.Pallas.of_terminalProducts
assert_axioms PQZcash.Hinoki.Pallas.size_checks_of_gateRounds
assert_axioms PQZcash.Hinoki.Pallas.natDegree_ofCoefficients_le
assert_axioms PQZcash.Hinoki.Pallas.eq_zero_of_ofCoefficients_eq_zero
assert_axioms PQZcash.Hinoki.Pallas.eval_batchFrom_eq
assert_axioms PQZcash.Hinoki.Pallas.card_batchSet_le
assert_axioms PQZcash.Hinoki.Pallas.eq_and_zero_or_mem_batchSet
assert_axioms PQZcash.Hinoki.Pallas.of_batchChecks
assert_axioms PQZcash.Hinoki.Pallas.of_finish

-- The batch of the equations (`PQZcash/Hinoki/Soundness/Pallas/Batch.lean`). The weights of the
-- equations are those of a sampled point. A coordinate of the point folds the table of the
-- equations' values, so if the batch is zero, the values are zero or a coordinate is the one
-- challenge at which a table that is not zero folds to zero.
assert_axioms PQZcash.Hinoki.Pallas.size_eqTable
assert_axioms PQZcash.Hinoki.Pallas.getD_eqTable_append
assert_axioms PQZcash.Hinoki.Pallas.tableAt_nil
assert_axioms PQZcash.Hinoki.Pallas.tableAt_append
assert_axioms PQZcash.Hinoki.Pallas.card_foldSet_le_one
assert_axioms PQZcash.Hinoki.Pallas.zeroBelow_or_mem_foldSet
assert_axioms PQZcash.Hinoki.Pallas.zeroBelow_or_mem_of_batch
assert_axioms PQZcash.Hinoki.Pallas.runTables_forIn
assert_axioms PQZcash.Hinoki.Pallas.equations_of_batch

-- The masked Pallas reduction from its challenges' lemmas
-- (`PQZcash/Hinoki/Soundness/Pallas/Reduce.lean`). An accepted reduction of a key is `reduce` from
-- the exchange that the stage starts in. When `reduce` does not refuse, it reads the masked sum of
-- the slots, runs the gate sumcheck on what the batch of the equations leaves, samples the
-- challenge of the projection, and ends the exchange with the projected claim. These statements do
-- not say what the projection computes: `Project.lean`, below, does.
assert_axioms PQZcash.Hinoki.Pallas.of_reduce
assert_axioms PQZcash.Hinoki.Pallas.reduce_of_pallasReduction

/-! ## The soundness of the split lookup (`Hinoki/Soundness/Lookup.lean`) -/

-- The algebra of the lowering of a lookup into a table of points. A query has a slot for the
-- product of every subset of each group of its index's bits. If the subsets are linked by bits,
-- which the equations of the bit products say, what the query adds to the equation of a
-- coordinate is the table's coordinate at the index, times the value of the low group's empty
-- subset. So the two equations of a query hold only for the table's point at the index, or, for
-- the tagged table, for a disabled query with the index and both coordinates zero. That a
-- compiled circuit links its subsets this way is a hypothesis (`Lowered`).
assert_axioms PQZcash.Hinoki.Pallas.Lookup.group_of_bitProduct
assert_axioms PQZcash.Hinoki.Pallas.Lookup.products_of_links
assert_axioms PQZcash.Hinoki.Pallas.Lookup.indicators_of_products
assert_axioms PQZcash.Hinoki.Pallas.Lookup.cast_number
assert_axioms PQZcash.Hinoki.Pallas.Lookup.subsetIndicator_of_bits
assert_axioms PQZcash.Hinoki.Pallas.Lookup.indicators_of_links
assert_axioms PQZcash.Hinoki.Pallas.Lookup.selected_of_lowered
assert_axioms PQZcash.Hinoki.Pallas.Lookup.plain_of_equations
assert_axioms PQZcash.Hinoki.Pallas.Lookup.tagged_of_equations

-- What the stage's projection of a selection computes (`Hinoki/Soundness/Lookup/Projection.lean`).
-- For any values of the slots, `Pallas.projectSelection` adds to the weighted sum of the slots
-- its three weights times the values, at the point of the gate sumcheck, of the selection's
-- three tables. The sum over the cube of the product of the three tables is the sum, over the
-- equations, of the batch's weight times what the selection adds to the equation, if the first
-- equation of each query is even (`EvenEquations`, a hypothesis here, which a compiled circuit
-- that `Relation.parse` returns has). The other hypotheses are what `Relation.parse` checks
-- and what the rounds of the gate sumcheck give.
assert_axioms PQZcash.Hinoki.Pallas.Lookup.projectSelection_eq
assert_axioms PQZcash.Hinoki.Pallas.Lookup.projectSelection_same
assert_axioms PQZcash.Hinoki.Pallas.Lookup.getD_eqTable_append_append
assert_axioms PQZcash.Hinoki.Pallas.Lookup.sum_eqTable
assert_axioms PQZcash.Hinoki.Pallas.Lookup.equations_pair
assert_axioms PQZcash.Hinoki.Pallas.Lookup.sum_monomialCoefficients
assert_axioms PQZcash.Hinoki.Pallas.Lookup.wordsValue_projectSelection
assert_axioms PQZcash.Hinoki.Pallas.Lookup.sum_tables
assert_axioms PQZcash.Hinoki.Pallas.Lookup.sum_tables_of_batch
assert_axioms PQZcash.Hinoki.Pallas.Lookup.sum_added
assert_axioms PQZcash.Hinoki.Pallas.Lookup.sum_tables_eq_sum_added
assert_axioms PQZcash.Hinoki.Pallas.Lookup.rounds_of_mem
assert_axioms PQZcash.Hinoki.Pallas.Lookup.inRange_of_parse
assert_axioms PQZcash.Hinoki.Pallas.Lookup.of_inRange

-- The two equations of a query in the relation (`Hinoki/Soundness/Lookup/Equations.lean`).
-- Where each query has its own pair of equations, an even one and the next, what the selection
-- adds to the pair is what that query selects, so the two equations hold only for the table's
-- point at the index. That the queries have such pairs is two hypotheses (`EvenEquations`,
-- `OwnEquations`). `Relation.parse` refuses a query on an odd equation, and does not check
-- that each query has its own.
assert_axioms PQZcash.Hinoki.Pallas.Lookup.added_of_own
assert_axioms PQZcash.Hinoki.Pallas.Lookup.plain_of_added
assert_axioms PQZcash.Hinoki.Pallas.Lookup.tagged_of_added

/-! ## The soundness of the masked Pallas reduction (`Hinoki/Soundness/Pallas/`) -/

-- The check of the products in one batch (`PQZcash/Hinoki/Soundness/Pallas/Products.lean`). A
-- key with four products or more checks all their triples at once. For pads that the forms hold
-- of after the check, the triples of all the products are right, or a coordinate of the mix is
-- the one challenge at which a table of errors that is not zero folds to zero, or the challenge
-- of a round of the batch's sumcheck is in its set, or the challenge of the last product's
-- sacrifice is the one value in its set.
assert_axioms PQZcash.Hinoki.Pallas.sum_range_two_mul_pairs
assert_axioms PQZcash.Hinoki.Pallas.eval_foldPolynomial
assert_axioms PQZcash.Hinoki.Pallas.natDegree_foldPolynomial_le
assert_axioms PQZcash.Hinoki.Pallas.isSum_productSumcheck
assert_axioms PQZcash.Hinoki.Pallas.claim_productSumcheck_nil
assert_axioms PQZcash.Hinoki.Pallas.claim_productSumcheck_all
assert_axioms PQZcash.Hinoki.Pallas.sum_triplePad
assert_axioms PQZcash.Hinoki.Pallas.eval_batchClaim
assert_axioms PQZcash.Hinoki.Pallas.eval_batchLeft
assert_axioms PQZcash.Hinoki.Pallas.eval_batchRight
assert_axioms PQZcash.Hinoki.Pallas.reads_of_maskAt

-- What the relation says of the slots (`PQZcash/Hinoki/Soundness/Pallas/Equations.lean`). The
-- equations of a relation hold of the slots' values and the public inputs when the value of
-- every equation is zero, as the Rust's own check of a witness has it. The constant of the
-- batch of the equations, plus the sum of the slots' values with its weights, is the sum over
-- the equations of their constants and linear forms with the equations' weights, less the
-- output slots of the bit products and the public cells.
assert_axioms PQZcash.Hinoki.Pallas.wordsValue_modify
assert_axioms PQZcash.Hinoki.Pallas.wordsValue_foldl_modify
assert_axioms PQZcash.Hinoki.Pallas.runTables_forIn_yield
assert_axioms PQZcash.Hinoki.Pallas.constant_add_wordsValue_of_batch
assert_axioms PQZcash.Hinoki.Pallas.sum_getD_mul_filter
assert_axioms PQZcash.Hinoki.Pallas.sum_zip_eq_sum_getD
assert_axioms PQZcash.Hinoki.Pallas.sum_zip_equations

-- The gate polynomial (`PQZcash/Hinoki/Soundness/Pallas/Gate.lean`). The gate sumcheck is
-- honest for the sum over the groups of the products of the tables of a group's forms. The
-- gate groups take the products of the relation in order, so the sum of the gate's tables over
-- the cube is the products' part of the batch of the equations. With the constant and the
-- weights of the batch it is the sum of the equations' values with the equations' weights. That
-- every product has a form is a named hypothesis. What is taken of the tables of a point selection
-- is named too (`SelectionTables.Fit`), and proved for the split lookup's tables below.
assert_axioms PQZcash.Hinoki.Pallas.isSum_tablesSumcheck
assert_axioms PQZcash.Hinoki.Pallas.claim_tablesSumcheck_nil
assert_axioms PQZcash.Hinoki.Pallas.claim_tablesSumcheck_all
assert_axioms PQZcash.Hinoki.Pallas.sum_runValue
assert_axioms PQZcash.Hinoki.Pallas.sum_prod_groupTables
assert_axioms PQZcash.Hinoki.Pallas.covers_gateGroups
assert_axioms PQZcash.Hinoki.Pallas.of_mem_gateGroups
assert_axioms PQZcash.Hinoki.Pallas.sum_bitSum_gateGroups
assert_axioms PQZcash.Hinoki.Pallas.degree_le_gateDegree
assert_axioms PQZcash.Hinoki.Pallas.three_le_gateDegree
assert_axioms PQZcash.Hinoki.Pallas.rows_le_two_pow_gateRounds
assert_axioms PQZcash.Hinoki.Pallas.map_length_gateTables
assert_axioms PQZcash.Hinoki.Pallas.length_le_gateDegree
assert_axioms PQZcash.Hinoki.Pallas.sum_groupTablesFrom
assert_axioms PQZcash.Hinoki.Pallas.sum_gateTables
assert_axioms PQZcash.Hinoki.Pallas.gate_claim_eq_batch

-- The tables of a point selection (`PQZcash/Hinoki/Soundness/Pallas/Selections.lean`). What a
-- point selection adds to an equation is the reading of the split lookup, and its three tables
-- are the split lookup's. Their products add up to what the selection adds to the batched
-- equations, and `projectSelection` adds the weights of their values at the point. This takes
-- of the relation that its indices are in range, which `Relation.parse` checks, and that the
-- first equation of each query is even, which is a hypothesis.
assert_axioms PQZcash.Hinoki.Pallas.tableAt_zero
assert_axioms PQZcash.Hinoki.Pallas.fit_selectionTables
assert_axioms PQZcash.Hinoki.Pallas.fit_of_batch

-- The projection (`PQZcash/Hinoki/Soundness/Pallas/Project.lean`). `project` is two folds, over
-- the gate groups and over the point selections. For values of the slots that are zero past the
-- weights, its claim is the claim that it took plus the values that the gate sumcheck ended
-- with, each with its power of the challenge, and the sum of the slots' values with its weights
-- is that with the weights that it took plus the values of the gate's tables at the point, each
-- with the same power. So if the projected claim has the value of the sum with the projected
-- weights, the claim that it took has the value of the sum with the weights that it took and
-- each value that was sent is the value of its table, or the challenge is in a set of at most
-- as many elements as the terminal products have factors.
assert_axioms PQZcash.Hinoki.Pallas.project_eq
assert_axioms PQZcash.Hinoki.Pallas.eval_ofCoefficients_append
assert_axioms PQZcash.Hinoki.Pallas.eval_ofCoefficients_map_range
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_injective
assert_axioms PQZcash.Hinoki.Pallas.of_weigh
assert_axioms PQZcash.Hinoki.Pallas.wordsValue_foldl
assert_axioms PQZcash.Hinoki.Pallas.of_foldl_forms
assert_axioms PQZcash.Hinoki.Pallas.of_addProduct
assert_axioms PQZcash.Hinoki.Pallas.of_addRun
assert_axioms PQZcash.Hinoki.Pallas.of_foldl_addRun
assert_axioms PQZcash.Hinoki.Pallas.tableAt_groupTable
assert_axioms PQZcash.Hinoki.Pallas.sum_deltas_eq
assert_axioms PQZcash.Hinoki.Pallas.of_addGateGroup
assert_axioms PQZcash.Hinoki.Pallas.of_foldl_addGateGroup
assert_axioms PQZcash.Hinoki.Pallas.of_foldl_addSelection
assert_axioms PQZcash.Hinoki.Pallas.length_tableValues
assert_axioms PQZcash.Hinoki.Pallas.of_project
assert_axioms PQZcash.Hinoki.Pallas.card_projectionSet_le
assert_axioms PQZcash.Hinoki.Pallas.eq_or_mem_projectionSet
assert_axioms PQZcash.Hinoki.Pallas.card_projectionSet_le_gateDegrees
assert_axioms PQZcash.Hinoki.Pallas.eq_or_mem_of_project

-- What joins the steps of the stage (`PQZcash/Hinoki/Soundness/Pallas/Stage.lean`). When each value
-- that the gate sumcheck ended with is the value of its table at the point, the terminal products
-- add up to the claim of the gate's tables after all the challenges. The forms that `finish`
-- batches are counted, and their number bounds the set of the batch's challenge. That every product
-- has a form is a hypothesis. The stage as one lemma is not there: it is
-- `Composition.equationsHold_or_pallasWrong`. No challenge is sampled there, and no probability is
-- said.
assert_axioms PQZcash.Hinoki.Pallas.sentValues_size
assert_axioms PQZcash.Hinoki.Pallas.map_gateDegrees
assert_axioms PQZcash.Hinoki.Pallas.sum_prod_eq_claim
assert_axioms PQZcash.Hinoki.Pallas.card_batchSet_le_of_size

/-! ## The soundness of the binary circuit's sumcheck (`PQZcash/Hinoki/Soundness/BinaryGates/`) -/

-- The part of the sixth stage before the batch with the arithmetic claim, for a fixed committed
-- message: if the claim of the binary circuit holds of the message, then the gates hold of the
-- committed bits and the bound bits agree with what they are bound to, or a challenge is in a set
-- that is fixed before it is sampled. The binary circuit that the stage takes from a key is well
-- formed.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.gates_of_binaryClaim
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.wellFormed_of_ringSwitchSetup?
-- The set of the point that batches the gates has no more than `n |F| ^ (n - 1)` of the
-- `|F| ^ n` points.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.card_gateSet_mul_le
-- The weights that the claim gives the witness bits are those that the gates and the bindings
-- give them, so the claim is one equation in the committed bits and masks.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.valueAt_binaryClaim
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.valueAt_eq_sum_weightAt
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.eq_of_claimHolds
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.flat_projectionOf
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.sum_errorAt
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.bindingsHold_iff

-- The steps of the sumcheck over the products of the binary circuit, which the sixth stage runs
-- first. Each has a set of challenges that is fixed before the challenge is sampled, and a
-- bound on its size: two for a round, one for the sacrifice, two for the challenge that joins
-- the children, and one point in `|F|` for a block of weights.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.card_roundSet_le
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.claim_of_binaryRounds
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.card_sacrificeSet_le
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.claim_of_layerChecks
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.card_joinSet_le
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.card_hyperplane_mul_le
-- What the sumcheck leaves, with the words of its masks, as a value.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.eval_binarySumcheck

-- The weights that batch the gates are the entries of an equality table, which the verifier
-- holds in two halves. A sum with them is a table folded at the point, and it is zero for a
-- table that is not zero at no more than `n |F| ^ (n - 1)` of the points.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.getD_eqTable
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.weight_of
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.weight_gate_projectionOf
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.weight_product_projectionOf
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.sum_eqAt_mul
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.card_eqAt_vanish_le

-- A pass of the verifier over the gates of the binary circuit, which takes its sums block by
-- block, is the sum over the gates that it is for. It is linear in the values of the bits.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.pass_eq_flat
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.pass_linear
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.pass_eq_sum

-- What the soundness of the stage needs of a circuit, `Circuit.read?` checks.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.wellFormed_of_read?

-- The two loops over the bound bits of the circuit give the sums that they are for: the
-- constant of the bindings, and the value of the bound bits' weights at a point.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.dot_eq_sum
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.length_boundList
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.boundConstant_eq
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.dot_boundSums

/-! ## The soundness of the BitZ bridge (`PQZcash/Hinoki/Soundness/Bridge/`) -/

-- What the layout of a key has, of what the bridge needs: a grid of at most `2 ^ 25` rows, and
-- between 1 and 63 bits for a column.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.keyLayout_of_bitz?

-- The integer that a mask hides is what was sent plus what the pad adds, and the terms that the
-- verifier gives the bits of a pad sum to that.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.unmasked_eq
assert_axioms PQZcash.Hinoki.Bitz.Bridge.cast_setSum_maskTerms

-- The equation of the Pallas bridge (`PQZcash/Hinoki/Soundness/Bridge/Pallas.lean`): the loops
-- of `Bitz.pallasBridge` leave residues of the Pallas modulus, and in the field the equation
-- says that the hidden columns recompose the Pallas claim.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.pallasBridge_eq_foldl
assert_axioms PQZcash.Hinoki.Bitz.Bridge.coefficient_lt_of_mem_pallasBridge
assert_axioms PQZcash.Hinoki.Bitz.Bridge.target_pallasBridge_lt
assert_axioms PQZcash.Hinoki.Bitz.Bridge.cast_pallasBridge
assert_axioms PQZcash.Hinoki.Bitz.Bridge.recomposes_of_bridge

-- The three primes (`PQZcash/Hinoki/Soundness/Bridge/Primes.lean`). The residual of the bridge
-- is computed from the committed message and what was read before the primes. A fingerprint
-- that holds says that its prime divides it, it is below `2 ^ 280` in absolute value, and so
-- at most four primes of 64 bits with the top bit set divide it.
assert_computable PQZcash.Hinoki.Bitz.Bridge.residual
assert_axioms PQZcash.Hinoki.Bitz.Bridge.abs_residual_lt
assert_axioms PQZcash.Hinoki.Bitz.Bridge.dvd_residual_of_fingerprint
assert_axioms PQZcash.Hinoki.Bitz.Bridge.finite_primeSet
assert_axioms PQZcash.Hinoki.Bitz.Bridge.ncard_primeSet_le
-- The same of an accepted stage. That a prime of the stage is in the set rests on the seven bases
-- of the test of primality being enough, which is a hypothesis (`Bitz.BasesSuffice`). That it
-- divides the residual, and the size of the set, do not.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.columns_lt_of_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Bitz.Bridge.dvd_residual_of_fingerprints
assert_axioms PQZcash.Hinoki.Bitz.Bridge.ncard_primeSet_residual_le
assert_axioms PQZcash.Hinoki.Bitz.Bridge.residual_eq_zero_or_mem_primeSet
assert_axioms PQZcash.Hinoki.Bitz.Bridge.recomposes_or_mem_primeSet

-- The digits and the 25 columns (`PQZcash/Hinoki/Soundness/Bridge/Columns.lean`). The true
-- columns of the committed message recombine to the weighted sum of the slots' values and are
-- below `2 ^ columnBits`, so below the order of the fp64 field.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.sum_limb
assert_axioms PQZcash.Hinoki.Bitz.Bridge.getD_digits
assert_axioms PQZcash.Hinoki.Bitz.Bridge.sum_products
assert_axioms PQZcash.Hinoki.Bitz.Bridge.sum_columnSum
assert_axioms PQZcash.Hinoki.Bitz.Bridge.columnSum_lt
assert_axioms PQZcash.Hinoki.Bitz.Bridge.natCast_injOn
-- The 25 mixes. The set of a mix has at most one element and is fixed by the columns and the
-- mixes before it: the mix of the last column that is wrong.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.ncard_mixSet_le
assert_axioms PQZcash.Hinoki.Bitz.Bridge.errors_eq_zero_or_mem_mixSet
assert_axioms PQZcash.Hinoki.Bitz.Bridge.columns_eq_or_mem_mixSet
assert_axioms PQZcash.Hinoki.Bitz.Bridge.pallasHolds_of_columns
assert_axioms PQZcash.Hinoki.Bitz.Bridge.pallasHolds_or_mem_mixSet

-- The equation of the bit sumcheck's terminal
-- (`PQZcash/Hinoki/Soundness/Bridge/Equation.lean`): what the three loops of
-- `Bitz.fp64Equation` compute, in the extension of the fp64 field, and that every coefficient
-- is a residue.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.append_eq_foldl
assert_axioms PQZcash.Hinoki.Bitz.Bridge.termsValue_append
assert_axioms PQZcash.Hinoki.Bitz.Bridge.small_append
assert_axioms PQZcash.Hinoki.Bitz.Bridge.fp64Equation_eq_foldl
assert_axioms PQZcash.Hinoki.Bitz.Bridge.toField_target_fp64Equation
assert_axioms PQZcash.Hinoki.Bitz.Bridge.termsValue_fp64Equation
assert_axioms PQZcash.Hinoki.Bitz.Bridge.small_fp64Equation

-- The integer folds and the two fp64 congruences
-- (`PQZcash/Hinoki/Soundness/Bridge/Terminal.lean`). That the products of the leaves are what the
-- verifier takes them to be is a hypothesis (`LeafProducts`): the product tree is not in that file,
-- and `Bitz.Join.leafProducts_or_hit` gives the hypothesis from it. Under it, the integers that the
-- masks of the folds hide are the folds of the committed bits, and the terminal of the bit sumcheck
-- holds of the committed message.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.prod_witnessLeaves
assert_axioms PQZcash.Hinoki.Bitz.Bridge.foldSum_eq_unmasked
assert_axioms PQZcash.Hinoki.Bitz.Bridge.cast_setSum_of_congruence
assert_axioms PQZcash.Hinoki.Bitz.Bridge.termsValue_eq_target
assert_axioms PQZcash.Hinoki.Bitz.Bridge.terminal_eq_of_congruences
assert_axioms PQZcash.Hinoki.Bitz.Bridge.sum_folds_of
assert_axioms PQZcash.Hinoki.Bitz.Bridge.foldSum_eq_unmasked_of_leafProducts
assert_axioms PQZcash.Hinoki.Bitz.Bridge.terminalHolds_of_leafProducts

-- The bridge, put together (`PQZcash/Hinoki/Soundness/Bridge.lean`): from the products of the
-- leaves, the terminal holds of the committed message, and the hidden columns recompose the Pallas
-- claim unless each of the three primes is in its set. It rests on `LeafProducts` and on
-- `Bitz.BasesSuffice`.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.bridge_sound

-- The weights of the bit sumcheck (`PQZcash/Hinoki/Soundness/Bridge/Weights.lean`): what the
-- four loops of `BitWeights.weightColumns` compute at any point. The coefficient of a mix is
-- the column of the bridge with the weights that the point's two tables give the bits in the
-- place of the bits, so the coefficients at the bits of the message add up to the true columns.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.weightColumns_eq_foldl
assert_axioms PQZcash.Hinoki.Bitz.Bridge.suffixTable_spec
assert_axioms PQZcash.Hinoki.Bitz.Bridge.weightLoop_spec
assert_axioms PQZcash.Hinoki.Bitz.Bridge.digitLoop_spec
assert_axioms PQZcash.Hinoki.Bitz.Bridge.limbLoop_spec
assert_axioms PQZcash.Hinoki.Bitz.Bridge.slotLoop_spec
assert_axioms PQZcash.Hinoki.Bitz.Bridge.toField_weightColumns
assert_axioms PQZcash.Hinoki.Bitz.Bridge.columnAt_indicator
assert_axioms PQZcash.Hinoki.Bitz.Bridge.columnAt_sum
assert_axioms PQZcash.Hinoki.Bitz.Bridge.sum_columnAt_single
assert_axioms PQZcash.Hinoki.Bitz.Bridge.columnSum_congr
-- The tables of a vertex of the cube give the bit at the vertex's address the weight 1 and
-- every other bit 0. So the sum over the bits of the grid, each with the weight that the
-- verifier computes at its vertex, is the mixed claim of the bridge, if the slots are among
-- the bits that the sumcheck counts (`SlotsCounted`, a hypothesis).
assert_axioms PQZcash.Hinoki.Bitz.Bridge.toField_getD_eqTable_bits
assert_axioms PQZcash.Hinoki.Bitz.Bridge.tableWeight_of_bits
assert_axioms PQZcash.Hinoki.Bitz.Bridge.integerAt_testBit
assert_axioms PQZcash.Hinoki.Bitz.Bridge.tableWeight_vertex
assert_axioms PQZcash.Hinoki.Bitz.Bridge.mixedHolds_of_vertices

-- The data in the terminal (`PQZcash/Hinoki/Soundness/Bridge/Extension.lean`). An entry of a
-- point's table is the weight of a vertex of the cube at the point, and the weight of a bit of
-- the grid is that of its row times that of its column. So the value of the data in the
-- terminal is the value at the terminal's point of the multilinear extension of the bits of
-- the data, for a point with a coordinate for each of the grid's `logBits`.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.toField_getD_eqTable
assert_axioms PQZcash.Hinoki.Bitz.Bridge.eqWeight_add
assert_axioms PQZcash.Hinoki.Bitz.Bridge.toField_getD_eqTable_take
assert_axioms PQZcash.Hinoki.Bitz.Bridge.toField_getD_eqTable_drop
assert_axioms PQZcash.Hinoki.Bitz.Bridge.sum_grid
assert_axioms PQZcash.Hinoki.Bitz.Bridge.dataAt_eq_sum
assert_axioms PQZcash.Hinoki.Bitz.Bridge.dataAt_eq_eval
assert_axioms PQZcash.Hinoki.Bitz.Bridge.TerminalHolds.eval_extension
-- The sum over the bits of the grid of the same bits of the data, each with the weight that the
-- verifier computes at its vertex, gives the mixed claim of the bridge.
assert_axioms PQZcash.Hinoki.Bitz.Bridge.mixedHolds_of_data

/-! ## The soundness of the GKR product tree (`PQZcash/Hinoki/Soundness/ProductTree.lean`) -/

-- Tables and their extensions at a point, and the polynomial of a round: its value at a
-- challenge is the weighted sum of the two tables with a coordinate bound, and its degree is at
-- most 2. A node of a product tree is the product of the leaves below it.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.extension_cons
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.weighted_eq_extension
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.eval_roundSum
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.natDegree_roundSum_le
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.subtree_eq_prod

-- The steps of the product tree of the BitZ reduction. Each has a set of challenges that is
-- fixed before the challenge is sampled, and a bound on its size: two for a round, one for the
-- challenge that joins the two children, and one for each challenge of the last block. The
-- sacrifice is that of the binary circuit's sumcheck, above.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.eval_roundClaim
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.ncard_roundBad_le
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.round_sound
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.ncard_joinBad_le
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.children_of_join
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.ncard_batchBad_le
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.batch_sound

-- The layers, one after the other: if the claim after them is the extension of a table of
-- leaves, and the forms that they say are zero are zero, then the claim before them is the
-- extension of the table of the nodes of the product tree over the leaves, or a challenge of a
-- layer is in its set, which has at most two elements.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.rounds_sound
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.layer_sound
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.layers_sound

-- `Bitz.tree` replays the product tree with loops. The loops are folds, and for messages with
-- the shape of an accepted exchange they take the layers as the lemmas above do. So if what
-- the tree leaves has the value of the extension of a table of leaves at the tree's point,
-- then the root is the extension, at the root point, of the products of the leaves of each
-- lane, or a challenge of a layer or of the last block is in its set.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.tree_eq
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.layersState_spec
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.tree_value
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.tree_sound

-- The roots of the lanes are batched at the root point: `Bitz.root` is the extension, at that
-- point, of the values that the verifier takes the roots to be. An extension that is zero at a
-- point is of a table that is zero, or a coordinate of the point is in its set, which has at
-- most one element. So if what `Bitz.tree` leaves, started from `Bitz.root`, is the extension
-- of a table of leaves, the product of the leaves of each lane is the value that the verifier
-- takes it to be, or a challenge is in its set.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.ncard_pointBad_le
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.point_sound
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.extension_reverse
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.root_eq
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.forest_sound

-- The leaves of a committed message are in lanes: those of the witness and of a fold's mask in
-- the lane of the fold, and those of a congruence in the lane of the congruence. So the product
-- of a lane's leaves is the product of the leaves that `PQZcash/Hinoki/Bitz/Claim.lean`
-- computes. If what `Bitz.tree` leaves is the extension of those leaves, the products are what
-- the verifier takes them to be, or a challenge is in its set.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.prod_leafTable_fold
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.prod_leafTable_congruence
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.Shape.shaped
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.products_of_tree

-- `Bitz.claim` turns what the tree leaves into a claim about the bits of the committed message,
-- with loops over the leaves of the trees and over the pads. The loops are folds. The claim
-- gives a bit of the witness the weight of its leaves, and a bit of the pads the weight of the
-- leaves that are linear in it. So it holds of the committed message exactly if what the tree
-- leaves is the extension of the message's leaves at the tree's point.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.claim_eq
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.padsValue_foldl_treeStep
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.termsWeight_padTerms
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.holds_claim_iff
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.extension_lanes
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.trees_toList
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.extension_leafTable
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.holds_iff_leaves

-- The soundness of the product tree: if the claim that `Bitz.claim` leaves holds of the
-- committed message, the products of the leaves are what the verifier takes them to be, or a
-- challenge is in its set.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.products_sound

-- The messages of an accepted exchange have the shape that the soundness of the product tree
-- takes: a root point of a coordinate for each coordinate of a lane, layers with the numbers of
-- rounds that the grid gives, and a challenge of the last block for each form of a layer. And
-- an accepted exchange gives two parts of the fit: the number of the masked folds, and a lane
-- for each congruence.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.Shape.of_exchange
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.shape_of_bitzReductionWithin
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.Fits.of_read

-- The witness's leaves in the lane of a fold, as leaves of a tree, have the values that the
-- lanes of the first block hold. This is what lets the products be stated for the leaves of
-- each fold by its index.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.prod_witnessFactors

-- The soundness of the product tree for a BitZ reduction that accepts with the layout of a
-- key. The layout of a key fits its grid, the claim of the stage is the claim of `Bitz.claim`
-- with the product of the field, and every leaf that is linear in a bit is linear in a bit of
-- the pads: the loops of `Bitz.pallasBridge`, `Bitz.fp64Equation` and `CoordinateTerms.append`
-- are followed as folds, for the bits of their terms. What is left is a hypothesis, `Sized`:
-- that the claims of the two stages before have no more weights than the layout has pads for,
-- which holds of claims as those stages make them: `Bitz.Join.sized_of_runs` proves it of the
-- claims that the two stages leave.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.pads_of_padLeaves
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.append_eq
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.terms_fp64Equation
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.termsIn_fp64Equation
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.terms_pallasBridge
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.bits_pallasBridge
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.padLeaves_of_lengths
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.layout_of_bitz?
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.claim_of_bitzReductionWithin
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.Sized.of_claims
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.Fits.of_bitzReductionWithin
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.products_of_bitzReductionWithin

-- The same from the claim of the reduction as a sum over every bit of the witness grid, each
-- bit a field element with the weight that the claim's terms give it. This is the form in
-- which the sixth stage leaves the claim. It is for a message whose bits after the pads are
-- clear.
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.holds_of_sum
assert_axioms PQZcash.Hinoki.Bitz.ProductTree.products_of_gridSum

/-! ## The soundness of the ring switch (`PQZcash/Hinoki/Soundness/RingSwitch/`) -/

-- The second part of the sixth stage, for a fixed committed message and a dual basis that is dual
-- (`IsDual`, a hypothesis). If the packed claim holds of the message, then the claim that went into
-- the opening's sumcheck holds of the bits and the masks of the message, or a challenge of that
-- sumcheck or of the trace packing is in its set, for a setup that fits. What the stage takes from
-- a key fits.
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.claim_of_packed
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.fits_of_ringSwitchSetup?

-- The batch of the claim of the BitZ reduction with the claim of the binary circuit, for a
-- fixed committed message: if the batched claim holds of the message, then both claims hold, or
-- the scalar of the batch is in a set of one element at most, which the two claims and the
-- message fix. The weights and the gap of the batched claim are those of the first claim plus
-- the scalar times those of the second.
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.claims_of_batch
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.card_batchSet_le
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.claimGap_batch
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.valueAt_batch

-- The opening's sumcheck, for a fixed committed message: if what the rounds end with holds of
-- the message, then the claim that went into them holds, or the challenge of a round is in its
-- set, which has two elements at most (`Gates.card_roundSet_le`). The value of a claim's weights
-- where the rounds end is that of the table of the bits' weights, for every claim of the stage.
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.claim_of_terminal
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.claim_of_claimAfter
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.wsum_sumcheckWeights
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.isTable_of_binary_none
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.isTable_batch
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.isTable_binaryClaim
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.valueAt_eqTable
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.claimHolds_ofArithmetic_iff

-- The trace packing, for a fixed committed message and a basis that is dual under the trace
-- (`IsDual`, a hypothesis, which `RingSwitch.Dual.isDual_dualBasis` proves of the verifier's
-- basis). If the packed claim holds of the message, then what the opening's sumcheck ended with
-- holds of its bits and masks, or one of the 128 batch weights or the last scalar is in its set.
-- Each set has one element at most. The packed claim holds exactly if its gap is zero.
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.terminal_of_packed
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.card_weightSet_le
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.card_scalarSet_le
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.packedHolds_iff_gap
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.trace_laneGap
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.beepDot_eq_wsum

-- The bits of a word: a word is the sum of the basis elements at its set bits, the trace of a
-- word times an element of a dual basis is a bit of the word, and the verifier's map of 128
-- coefficients takes a word to the sum of the coefficients at its set bits.
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.eq_sum_bits
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.trace_dual_mul
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.at_new

-- Sums with the weights of an array: the verifier's sum of products is one.
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.dot_eq_wsum

/-! ## The Johnson analysis (`PQZcash/Coding/`, `PQZcash/Hinoki/Soundness/Johnson.lean`) -/

-- The Johnson bound in the form with agreements (`PQZcash/Coding/Johnson.lean`), for a code that
-- is any set of words: if any two words agree at no more than `a` of the `n` positions, at most
-- `n * (t - a) / (t * t - n * a)` words agree with one word at `t` positions or more, where
-- `t * t > n * a`. `ListDecodable` is the property that the bound gives, by agreements and for the
-- messages of an injective encoder.
assert_axioms PQZcash.Coding.agreement_add_hammingDist
assert_axioms PQZcash.Coding.agreement_le_card
assert_axioms PQZcash.Coding.agreement_eq_card_iff
assert_axioms PQZcash.Coding.agreement_le_agreement_comp
assert_axioms PQZcash.Coding.Overlap.of_map
assert_axioms PQZcash.Coding.encard_le_of_forall_finset
assert_axioms PQZcash.Coding.listDecodable_iff
assert_axioms PQZcash.Coding.ListDecodable.mono
assert_axioms PQZcash.Coding.ListDecodable.encard_messages_le
assert_axioms PQZcash.Coding.card_mul_sq_le_of_inter
assert_axioms PQZcash.Coding.Overlap.card_mul_le
assert_axioms PQZcash.Coding.Overlap.listDecodable

-- Reed–Solomon codes (`PQZcash/Coding/ReedSolomon.lean`): two different words of the code of
-- dimension `k` at distinct points agree at no more than `k - 1` positions, and interleaving keeps
-- that, so the Johnson bound applies to the interleaved code with the overlap of the code itself.
-- An evaluation code of independent polynomials of degree less than `k` encodes injectively into
-- that code, and one of `k` such polynomials is all of it.
assert_axioms PQZcash.Coding.agreement_evaluation_lt
assert_axioms PQZcash.Coding.overlap_reedSolomon
assert_axioms PQZcash.Coding.evaluation_injOn
assert_axioms PQZcash.Coding.Overlap.interleaved
assert_axioms PQZcash.Coding.encode_apply
assert_axioms PQZcash.Coding.degree_combination_lt
assert_axioms PQZcash.Coding.encode_mem_reedSolomon
assert_axioms PQZcash.Coding.combination_injective
assert_axioms PQZcash.Coding.encode_injective
assert_axioms PQZcash.Coding.range_encode_eq
assert_axioms PQZcash.Coding.linearIndependent_of_degree_eq

-- The thresholds of the BEEP levels (`PQZcash/Hinoki/Soundness/Johnson.lean`). The agreement
-- count of `johnson` meets the hypothesis of the Johnson bound, and its list bound is the
-- bound's quotient. The default threshold leaves an agreement count that meets it too, with a
-- quotient of at most the default list bound. So the code of a level, which is the interleaved
-- Reed–Solomon code at the points of its positions, is list decodable at the threshold that
-- `security` takes, with that threshold's list bound, and the two levels of every key's policy
-- are.
assert_axioms PQZcash.Hinoki.Beep.Johnson.le_ceilSqrt_mul_self
assert_axioms PQZcash.Hinoki.Beep.Johnson.ceilSqrt_le
assert_axioms PQZcash.Hinoki.Beep.Johnson.le_divCeil_mul
assert_axioms PQZcash.Hinoki.Beep.Johnson.divCeil_le
assert_axioms PQZcash.Hinoki.Beep.Johnson.dimension_eq
assert_axioms PQZcash.Hinoki.Beep.Johnson.positions_pos
assert_axioms PQZcash.Hinoki.Beep.Johnson.johnson_eq
assert_axioms PQZcash.Hinoki.Beep.Johnson.positions_mul_overlap_lt
assert_axioms PQZcash.Hinoki.Beep.Johnson.agreementAt_le_positions
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_agreementAt
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_johnson
assert_axioms PQZcash.Hinoki.Beep.Johnson.defaultJohnson_eq
assert_axioms PQZcash.Hinoki.Beep.Johnson.default_bound
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_default
assert_axioms PQZcash.Hinoki.Beep.Johnson.outside_add_list_le_two_pow_foldWork
assert_axioms PQZcash.Hinoki.Beep.Johnson.list_le_two_pow_batchWork
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_threshold
assert_axioms PQZcash.Hinoki.Beep.Johnson.eq_of_fieldOfNat_eq
assert_axioms PQZcash.Hinoki.Beep.Johnson.fieldOfNat_injective
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_level
assert_axioms PQZcash.Hinoki.Beep.Johnson.inRange_of_new?
assert_axioms PQZcash.Hinoki.Beep.Johnson.inRange_of_ofFrame?
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_first
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_second

-- The encoder of a level, after the Rust's `evaluate_rows`. The weights of a point are the
-- values there of polynomials of degree less than the dimension, for any normalizers and
-- inverses, so the codewords are words of the level's code and are list decodable as it is. In
-- a basis of 128 coordinates at most no normalizer is zero, so the polynomials are a basis, the
-- encoder is injective, and the list bound counts messages.
assert_axioms PQZcash.Hinoki.Beep.Johnson.spread_eval
assert_axioms PQZcash.Hinoki.Beep.Johnson.length_spreadPolynomials
assert_axioms PQZcash.Hinoki.Beep.Johnson.getD_append_map_mul
assert_axioms PQZcash.Hinoki.Beep.Johnson.natDegree_getD_spreadPolynomials_le
assert_axioms PQZcash.Hinoki.Beep.Johnson.degree_getD_spreadPolynomials
assert_axioms PQZcash.Hinoki.Beep.Johnson.weights_eq_map_eval
assert_axioms PQZcash.Hinoki.Beep.Johnson.degree_basisPolynomial_lt
assert_axioms PQZcash.Hinoki.Beep.Johnson.through_add
assert_axioms PQZcash.Hinoki.Beep.Johnson.normalizers_succ
assert_axioms PQZcash.Hinoki.Beep.Johnson.lt_two_pow_succ_iff
assert_axioms PQZcash.Hinoki.Beep.Johnson.through_normalizers_eq_zero_iff
assert_axioms PQZcash.Hinoki.Beep.Johnson.normalizer_ne_zero
assert_axioms PQZcash.Hinoki.Beep.Johnson.inverse_ne_zero
assert_axioms PQZcash.Hinoki.Beep.Johnson.degree_basisPolynomial
assert_axioms PQZcash.Hinoki.Beep.Johnson.linearIndependent_basisPolynomial
assert_axioms PQZcash.Hinoki.Beep.Johnson.dot_eq_sum_range
assert_axioms PQZcash.Hinoki.Beep.Johnson.getD_row
assert_axioms PQZcash.Hinoki.Beep.Johnson.laneValue_eq_encode
assert_axioms PQZcash.Hinoki.Beep.Johnson.laneValue_mem_laneCode
assert_axioms PQZcash.Hinoki.Beep.Johnson.overlap_codewords
assert_axioms PQZcash.Hinoki.Beep.Johnson.listDecodable_codewords
assert_axioms PQZcash.Hinoki.Beep.Johnson.range_encode_basisPolynomial
assert_axioms PQZcash.Hinoki.Beep.Johnson.codeword_injOn
assert_axioms PQZcash.Hinoki.Beep.Johnson.encard_messages_le
assert_axioms PQZcash.Hinoki.Beep.Johnson.basis_of_new?
assert_axioms PQZcash.Hinoki.Beep.Johnson.basis_of_ofFrame?
assert_axioms PQZcash.Hinoki.Beep.Johnson.encard_messages_first_le

/-! ## The soundness of the BEEP opening (`PQZcash/Hinoki/Soundness/Beep/`) -/

-- The rows that a Merkle root commits to, read from a log of queries with their answers
-- (`PQZcash/Hinoki/Soundness/Beep/Committed.lean`). An accepted Merkle check opens the committed
-- rows, or it computes a collision or a hit: a query that is not in the log, whose answer is the
-- root or a half of a query to the node oracle in the log. No probability is said there.
assert_computable PQZcash.Hinoki.Beep.Hit.mono
assert_computable PQZcash.Hinoki.Beep.preimage
assert_axioms PQZcash.Hinoki.Beep.mem_of_preimage
assert_axioms PQZcash.Hinoki.Beep.preimage_isSome
assert_computable PQZcash.Hinoki.Beep.breakOfPreimage +choice
assert_axioms PQZcash.Hinoki.Beep.halves_bytes
assert_axioms PQZcash.Hinoki.Beep.rowOfBytes_bytes
assert_computable PQZcash.Hinoki.Beep.committedRow +choice
assert_computable PQZcash.Hinoki.Beep.fixedDigests
assert_axioms PQZcash.Hinoki.Beep.digestAt_mem_fixedDigests
assert_axioms PQZcash.Hinoki.Beep.append_subset_append
assert_axioms PQZcash.Hinoki.Beep.digestAt_succ
assert_axioms PQZcash.Hinoki.Beep.committedRow_eq
assert_axioms PQZcash.Hinoki.Beep.position_lt_of_verify
assert_computable PQZcash.Hinoki.Beep.breakOfClimb +choice
assert_computable PQZcash.Hinoki.Beep.breakOfOpening +choice

-- The challenges of the opening, in the order of `Beep.exchange`, each with the round of the BEEP
-- paper that it is and its error from the numbers of the policy
-- (`PQZcash/Hinoki/Soundness/Beep/Rounds.lean`). The errors are rational numbers that evaluate:
-- the kernel checks them at the two policies of the Rust's tests. That the opening has these errors
-- is `Beep.RoundByRound`, which `Beep.Analysis.roundByRound_of_policy?` proves for the policy of a
-- key.
assert_computable PQZcash.Hinoki.Beep.rounds
assert_computable PQZcash.Hinoki.Beep.Round.space
assert_computable PQZcash.Hinoki.Beep.Round.setSize
assert_computable PQZcash.Hinoki.Beep.Round.error +choice
assert_computable PQZcash.Hinoki.Beep.Round.work
assert_computable PQZcash.Hinoki.Beep.totalError +choice

-- The opening, with the round-by-round soundness of the BEEP paper as the named hypothesis
-- `RoundByRound` (`PQZcash/Hinoki/Soundness/Beep.lean`). An accepted Merkle check opens rows of
-- the word that the root commits to, or there is a break. Outside the set of the binding points,
-- one message at most of the word's list has the binding evaluations. In an accepted exchange the
-- last claim holds of the final message. The hypothesis is proved for the policy of a key
-- (`Beep.Analysis.roundByRound_of_policy?`).
assert_computable PQZcash.Hinoki.Beep.committedWord +choice
assert_axioms PQZcash.Hinoki.Beep.length_committedWord
assert_axioms PQZcash.Hinoki.Beep.opensWord_committedWord
assert_axioms PQZcash.Hinoki.Beep.opensWord_or_break
assert_axioms PQZcash.Hinoki.Beep.subsingleton_candidates
assert_axioms PQZcash.Hinoki.Beep.committed_eq_some
assert_axioms PQZcash.Hinoki.Beep.holdsOf_final

-- The round of the binding points (`PQZcash/Hinoki/Soundness/Beep/Binding.lean`). From the zero
-- evader's error, which is a field of the hypothesis, and the list bound of the first level, the
-- set of the binding points of a word has no more pairs of points than the round's error allows.
assert_axioms PQZcash.Hinoki.Beep.dot_zipWith_sub
assert_axioms PQZcash.Hinoki.Beep.exists_ne_zero_of_ne
assert_axioms PQZcash.Hinoki.Beep.encard_sameSums_le
assert_axioms PQZcash.Hinoki.Beep.encard_bindingSet_le
assert_axioms PQZcash.Hinoki.Beep.RoundByRound.encard_bindingSet_le

-- A batch of claims about the messages of a list (`PQZcash/Hinoki/Soundness/Beep/Batch.lean`).
-- Outside a set of challenges, a message of the list that satisfies the batched claim satisfies
-- each claim, and for a list of at most `L` messages the set has `L / 2 ^ 128` of the challenges
-- at most. The first batch of the opening is that, with the list of the committed word.
assert_axioms PQZcash.Hinoki.Beep.encard_length_eq
assert_axioms PQZcash.Hinoki.Beep.encard_dot_eq_zero_le
assert_axioms PQZcash.Hinoki.Beep.holds_of_batch
assert_axioms PQZcash.Hinoki.Beep.encard_batched_le
assert_axioms PQZcash.Hinoki.Beep.encard_batchSet_le
assert_axioms PQZcash.Hinoki.Beep.length_powersFrom
assert_axioms PQZcash.Hinoki.Beep.length_interleavedWeights
assert_axioms PQZcash.Hinoki.Beep.candidate_of_firstBatch
assert_axioms PQZcash.Hinoki.Beep.candidate_of_firstClaim

/-! ## Composition: from the lemmas of the reductions to one probability -/

-- A run against fixed functions leaves the log of a random run (`PQZcash/Oracle/Breaks.lean`),
-- so a reduction can say in which order the answers were given. With it, the chance of an event
-- is at most the sum of the chances of finitely many ways for the log to go wrong.
assert_computable PQZcash.Oracle.MultiOracleComp.logFrom
assert_axioms PQZcash.Oracle.MultiOracleComp.logFrom_spec
assert_axioms PQZcash.Oracle.MultiOracleComp.logFrom_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.exists_tables_log_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_support
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_breaks
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_prob_le_of_const
assert_axioms PQZcash.Oracle.OracleSpec.Log.hits_of_mem_split
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_logFrom_of_mem_queries

-- A verifier that takes its challenges from oracles (`PQZcash/Oracle/Soundness.lean`): the game of
-- an adversary and the verifier. Against fixed functions it gives the adversary's output and the
-- verifier's decision on it, it makes the adversary's queries and then the verifier's, and it has
-- the sum of their budgets.
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_soundnessGame
assert_axioms PQZcash.Oracle.MultiOracleComp.queries_soundnessGame
assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.soundnessGame

-- From a set of challenges to a set of answers (`PQZcash/Oracle/Preimage.lean`): the answers
-- that give a challenge in a set of `n` are at most `n` times the answers that give one.
assert_axioms PQZcash.Oracle.ncard_preimage_le
assert_axioms PQZcash.Oracle.uniform_preimage_le
assert_axioms PQZcash.Oracle.uniform_preimage_le_div
assert_axioms PQZcash.Oracle.ncard_fibre_comp_le

-- The challenges of Hinoki's verifier (`PQZcash/Hinoki/Soundness/Composition/Challenges.lean`).
-- Each kind is a function of the answer to the query of a sample, and a uniform answer gives a
-- challenge in a set of `n` with chance at most `n / 2 ^ 128` for the field with `2 ^ 128`
-- elements and for the extension of the fp64 field, `n * (2 ^ 512 / p + 1) / 2 ^ 512` for the
-- Pallas base field, and `n / 2 ^ 256` for a context or a seed.
assert_axioms PQZcash.Hinoki.Composition.sample_fst
assert_axioms PQZcash.Hinoki.Composition.ncard_firstBytes_fibre_le
assert_axioms PQZcash.Hinoki.Composition.fieldOfBytes_injective
assert_axioms PQZcash.Hinoki.Composition.uniform_fieldOfBlock_le
assert_axioms PQZcash.Hinoki.Composition.result_fields
assert_axioms PQZcash.Hinoki.Composition.uniform_fq2OfBlock_le
assert_axioms PQZcash.Hinoki.Composition.ncard_pallasOfBlock_fibre_le
assert_axioms PQZcash.Hinoki.Composition.uniform_pallasOfBlock_le
assert_axioms PQZcash.Hinoki.Composition.result_challenge
assert_axioms PQZcash.Hinoki.Composition.sample_half
assert_axioms PQZcash.Hinoki.Composition.uniform_half_le

-- The composition (`PQZcash/Hinoki/Soundness/Composition.lean`). The formula for the error is
-- a rational number that evaluates, from the budget, the terms of the classes of challenges and
-- the number of events of two answers that agree. The game, the ways for a run to go wrong and
-- the chance of a class of single challenges are there. No lemma of a reduction is proved there,
-- and no bound on the chance that the verifier accepts a false statement:
-- `PQZcash/Hinoki/Soundness/Composition/Verifier.lean` has both for Hinoki's verifier.
assert_computable PQZcash.Hinoki.Composition.Term.error +choice
assert_computable PQZcash.Hinoki.Composition.epsilon +choice
assert_axioms PQZcash.Hinoki.Composition.bound_mono
assert_axioms PQZcash.Hinoki.Composition.bound_div_natCast
assert_axioms PQZcash.Hinoki.Composition.bound_error
assert_axioms PQZcash.Hinoki.Composition.toOuterMeasure_exists_mem_le
assert_axioms PQZcash.Hinoki.Composition.Way.ofTargets_le
assert_axioms PQZcash.Hinoki.Composition.uniform_onTranscript_le

-- Events of several answers together (`PQZcash/Oracle/Potential.lean`): the potential method,
-- and the bound for a family of tests that take several queries each, such as a block of
-- challenges or a proof of work with the challenge behind it. The chance of a test is not
-- changed by a fresh answer on average, is 0 or 1 once the log has its answers, and is the chance
-- from the empty log while the log has none of them. No test of the verifier is built there.
assert_axioms PQZcash.Oracle.MultiOracleComp.potential_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_query
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_congr
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_cons
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_of_agrees
assert_axioms PQZcash.Oracle.MultiOracleComp.reaches_of_mem_queries
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_of_untouched
assert_axioms PQZcash.Oracle.MultiOracleComp.tests_prob_le

-- A block of challenges (`PQZcash/Hinoki/Soundness/Composition/Blocks.lean`): the verifier
-- samples a block with one query for each element, and a reduction bounds the density of a set
-- of whole blocks. The test of a block passes with probability at most the density, in whatever
-- order the queries of the block are asked, and a run that asks them ends with a block in its set
-- in its log. The proof of work in front of a block is not used. The last four are the general
-- lemmas that this needed, in `PQZcash/Oracle/Potential.lean`.
assert_computable PQZcash.Hinoki.Composition.afterSample
assert_computable PQZcash.Hinoki.Composition.blockTest
assert_computable PQZcash.Hinoki.Composition.blockQueries
assert_axioms PQZcash.Hinoki.Composition.runTables_blockTest
assert_axioms PQZcash.Hinoki.Composition.queries_blockTest
assert_axioms PQZcash.Hinoki.Composition.inBlock_of_reaches
assert_axioms PQZcash.Hinoki.Composition.eq_of_inBlock
assert_axioms PQZcash.Hinoki.Composition.ncard_accepted_succ
assert_axioms PQZcash.Hinoki.Composition.chance_blockTest_le
assert_axioms PQZcash.Hinoki.Composition.chance_blockTest_le_of_density
assert_axioms PQZcash.Hinoki.Composition.mem_blockStarts
assert_axioms PQZcash.Hinoki.Composition.blockHit_logFrom
assert_axioms PQZcash.Oracle.sum_uniform_comp_le
assert_axioms PQZcash.Oracle.MultiOracleComp.not_reaches_pure
assert_axioms PQZcash.Oracle.MultiOracleComp.reaches_query_iff
assert_axioms PQZcash.Oracle.MultiOracleComp.mem_startedBy_append

-- A block behind a proof of work (`PQZcash/Hinoki/Soundness/Composition/Work.lean`): the
-- verifier asks the digest of the transcript, hashes its first 32 bytes with a nonce, and
-- samples the block only if the hash has enough leading zeros. A computation ends with a passed
-- work and the block behind it in its set with probability at most `2 ^ -bits` times the density
-- of the set for each of its queries, unless two digests agree in their first 32 bytes. A run
-- that asks the queries of the work and of the block gives the event, unless a work was asked
-- before its digest came out. That the verifier's stages ask them is not proved there. Two of
-- the general lemmas are in `PQZcash/Oracle/Potential.lean` and the last in
-- `PQZcash/Oracle/Breaks.lean`.
assert_computable PQZcash.Hinoki.Composition.afterWork
assert_computable PQZcash.Hinoki.Composition.workTest
assert_axioms PQZcash.Hinoki.Composition.afterWork_inj
assert_axioms PQZcash.Hinoki.Composition.workQuery_inj
assert_axioms PQZcash.Hinoki.Composition.not_inBlock_workQuery
assert_axioms PQZcash.Hinoki.Composition.not_inBlock_digestQuery
assert_axioms PQZcash.Hinoki.Composition.chance_workTail_le
assert_axioms PQZcash.Hinoki.Composition.chance_workTest_le
assert_axioms PQZcash.Hinoki.Composition.runTables_workTest
assert_axioms PQZcash.Hinoki.Composition.mem_queries_workTest
assert_axioms PQZcash.Hinoki.Composition.eq_of_touchesWork
assert_axioms PQZcash.Hinoki.Composition.mem_workStarts
assert_axioms PQZcash.Hinoki.Composition.workHit_prob_le
assert_axioms PQZcash.Hinoki.Composition.halfCollision_prob_le
assert_axioms PQZcash.Hinoki.Composition.prefixOf_workQuery
assert_axioms PQZcash.Hinoki.Composition.workGuess_prob_le
assert_axioms PQZcash.Hinoki.Composition.exists_first_split
assert_axioms PQZcash.Hinoki.Composition.work_notMem_keys
assert_axioms PQZcash.Hinoki.Composition.workHit_logFrom
assert_axioms PQZcash.Hinoki.Composition.Way.ofWorkBlocks_le
assert_axioms PQZcash.Hinoki.Composition.choose_div_le_pairError
assert_axioms PQZcash.Oracle.OracleSpec.Log.hits_append_cons
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_query_of_some
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_query_of_none

/-! ## The fifth and fourth stages, joined (`PQZcash/Hinoki/Soundness/Join/Bitz/`) -/

-- The products of the leaves that the product tree proves are those that the bridge takes
-- (`Leaves.lean`), so the bridge's hypothesis is the first case of the product tree's
-- dichotomy.
assert_axioms PQZcash.Hinoki.Bitz.Join.leafProducts_of_products
assert_axioms PQZcash.Hinoki.Bitz.Join.leafProducts_or_hit

-- What the runs before the BitZ reduction give (`Runs.lean`): the challenges of an accepted
-- exchange of the bit sumcheck are 25 mixes and a point with a coordinate for each of the
-- grid's `logBits`, a proof announces 25 columns, and the claims that the masked Pallas
-- reduction and the bit sumcheck leave have the sizes that the product tree's lemma takes.
assert_axioms PQZcash.Hinoki.Bitz.Join.length_columns
assert_axioms PQZcash.Hinoki.Bitz.Join.facts_of_exchange
assert_axioms PQZcash.Hinoki.Bitz.Join.length_point_of_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Bitz.Join.claim?_of_pallasReduction
assert_axioms PQZcash.Hinoki.Bitz.Join.sized_of_runs

-- The two ends of the bit sumcheck (`Ends.lean`). What the bridge proves of the terminal is
-- what the bit sumcheck's lemma takes: the two write the same table of bits, the same pads of
-- the rounds and the same hidden columns. The claim that the rounds start from is the mixed
-- claim of the bridge, for slots that are among the bits that the sumcheck counts.
assert_axioms PQZcash.Hinoki.Bitz.Join.clearColumns_eq
assert_axioms PQZcash.Hinoki.Bitz.Join.columnValues_eq
assert_axioms PQZcash.Hinoki.Bitz.Join.differences_eq
assert_axioms PQZcash.Hinoki.Bitz.Join.dot_map_range
assert_axioms PQZcash.Hinoki.Bitz.Join.dot_roundPads
assert_axioms PQZcash.Hinoki.Bitz.Join.holds_of_terminalHolds
assert_axioms PQZcash.Hinoki.Bitz.Join.sum_of_batched
assert_axioms PQZcash.Hinoki.Bitz.Join.mixedHolds_of_batched

-- The claim that the masked Pallas reduction left, for the slots and the pads that the bits of
-- the committed message give, is the claim that the bridge proves (`Pallas.lean`).
assert_axioms PQZcash.Hinoki.Bitz.Join.slotValues_of_le
assert_axioms PQZcash.Hinoki.Bitz.Join.sum_range_eq_of_zero
assert_axioms PQZcash.Hinoki.Bitz.Join.holds_iff_pallasHolds

-- The two steps (`PQZcash/Hinoki/Soundness/Join/Bitz.lean`), for the three runs as the
-- verifier chains them. If the claim that the BitZ reduction leaves holds of the committed
-- message, then the terminal of the bit sumcheck holds of it and the hidden columns recompose
-- the Pallas claim, or a challenge of the product tree or the three primes are in their sets.
-- If those two hold, the claim that the masked Pallas reduction left holds, or the challenge
-- of a round or one of the 25 mixes is in its set. The sets have at most 2, 4, 2 and 1
-- elements. `Bitz.BasesSuffice` and `Bridge.SlotsCounted` are hypotheses.
assert_axioms PQZcash.Hinoki.Bitz.Join.bitSumcheckClaim_or_mem
assert_axioms PQZcash.Hinoki.Bitz.Join.pallasClaim_or_mem

/-! ## The join of the ring switch to the stages before it (`Hinoki/Soundness/Join/RingSwitch/`) -/

-- The sixth stage, from the packed claim back. If the stage accepts for a key, it ran its steps,
-- each from a state of the exchange that is named. And for every committed message of which the
-- packed claim holds, the claim of the BitZ reduction holds of the bits and the masks of the
-- message, as the sum over the witness grid that the product tree takes, and the gates and the
-- bindings of the key's binary circuit hold of the bits, or a challenge of the stage is in its
-- set: of the sumcheck over the products, of the batch, of the opening's sumcheck, or of the
-- trace packing. The chance of a challenge in its set is not bounded here, and that a run of the
-- whole verifier gives the run of the stage is not proved here.
assert_axioms PQZcash.Hinoki.RingSwitch.Join.bitz_of_packed
assert_axioms PQZcash.Hinoki.RingSwitch.Join.claims_of_ran
assert_axioms PQZcash.Hinoki.RingSwitch.Join.ran_of_run
assert_axioms PQZcash.Hinoki.RingSwitch.Join.Ran.binaryRan
assert_axioms PQZcash.Hinoki.RingSwitch.Join.isTable_of_reduces
assert_axioms PQZcash.Hinoki.RingSwitch.Join.gridSum_of_bitzHolds

-- The first part of the sixth stage, with the binary circuit behind it, for fixed committed
-- bits and masks. An accepted part ran its steps, each from a state of the exchange that is
-- named: the sumcheck over the products, the weights of the bound bits and the scalar of the
-- batch. If the batched claim holds, then the claim of the BitZ reduction holds and the gates
-- and the bindings of the binary circuit hold of the bits, or the scalar of the batch is in its
-- set, or a challenge of the sumcheck over the products is in one of its six sets.
assert_computable PQZcash.Hinoki.RingSwitch.Join.bindingStep
assert_computable PQZcash.Hinoki.RingSwitch.Join.BinarySteps.claim
assert_axioms PQZcash.Hinoki.RingSwitch.Join.claims_of_reduces
assert_axioms PQZcash.Hinoki.RingSwitch.Join.reduces_of_reduce
assert_axioms PQZcash.Hinoki.RingSwitch.Join.of_bindingStep

-- The claim of the BitZ reduction, of a committed message: the sum over every bit of the witness
-- grid that `ProductTree.products_of_gridSum` takes as its third hypothesis (`BitzHolds`). It is
-- the claim that the ring switch takes, for what the sixth stage takes from a key.
assert_axioms PQZcash.Hinoki.RingSwitch.Join.bitzHolds_iff_claimHolds

-- The bits of the witness in a committed message, read as Booleans. The bit that the ring
-- switch reads as an element of the field is 1 or 0 with the Boolean, and both are zero past
-- the words of the witness: the first two hypotheses of `ProductTree.products_of_gridSum`. What
-- the sixth stage takes from a key has the grid and the witness words of the key's layout.
assert_computable PQZcash.Hinoki.RingSwitch.Join.bitOf
assert_axioms PQZcash.Hinoki.RingSwitch.Join.bitsOf_eq_ite
assert_axioms PQZcash.Hinoki.RingSwitch.Join.bitsOf_eq_zero
assert_axioms PQZcash.Hinoki.RingSwitch.Join.setup_of_bitz?

/-! ## The opening, joined to an accepted verifier (`PQZcash/Hinoki/Soundness/Join/Opening/`) -/

-- From an accepted run of the opening for a key to the hypothesis of its soundness
-- (`PQZcash/Hinoki/Soundness/Join/Opening/Run.lean`). The stage ran `Beep.exchange` with the
-- weights that it extended and the two binding points. Its rows are rows of the words that two
-- logs give its two roots, or the Merkle extraction is broken at a level.
assert_axioms PQZcash.Hinoki.Beep.Join.exchange_of_beepOpeningWithin
assert_axioms PQZcash.Hinoki.Beep.Join.length_points_samplePoints
assert_axioms PQZcash.Hinoki.Beep.Join.length_points_bindingPoints
assert_axioms PQZcash.Hinoki.Beep.Join.length_reconstruct
assert_axioms PQZcash.Hinoki.Beep.Join.second_width
assert_axioms PQZcash.Hinoki.Beep.Join.opensFirst_or_broken
assert_axioms PQZcash.Hinoki.Beep.Join.opensSecond_or_broken
assert_axioms PQZcash.Hinoki.Beep.Join.opened_or_broken

-- The data words that a committed message hides
-- (`PQZcash/Hinoki/Soundness/Join/Opening/Data.lean`). The ring switch's claim holds of them
-- exactly if the opening's claim holds of the committed message.
assert_axioms PQZcash.Hinoki.Beep.Join.extendedOf_eq
assert_axioms PQZcash.Hinoki.Beep.Join.length_toList_of_extend
assert_axioms PQZcash.Hinoki.Beep.Join.length_dataAt
assert_axioms PQZcash.Hinoki.Beep.Join.length_dataOf
assert_axioms PQZcash.Hinoki.Beep.Join.wordOf_dataAt
assert_axioms PQZcash.Hinoki.Beep.Join.wordOf_dataAt_of_le
assert_axioms PQZcash.Hinoki.Beep.Join.packedHolds_iff_holdsOfAt
assert_axioms PQZcash.Hinoki.Beep.Join.packedHolds_iff_holdsOf

-- The opening, for an accepted stage (`PQZcash/Hinoki/Soundness/Join/Opening.lean`). The packed
-- claim of the stage holds of the message that the claim's root commits to, or the run went wrong
-- in a named way: the binding points or a challenge of the exchange is in its set, or the Merkle
-- extraction is broken at a level. `Beep.RoundByRound` of the key's policy is a hypothesis there,
-- and `Beep.Analysis.roundByRound_of_policy?` proves it.
assert_axioms PQZcash.Hinoki.Beep.Join.exchange_claimOf
assert_axioms PQZcash.Hinoki.Beep.Join.opened_claimOf
assert_axioms PQZcash.Hinoki.Beep.Join.setsOf_bounded
assert_axioms PQZcash.Hinoki.Beep.Join.holds_or_hit
assert_axioms PQZcash.Hinoki.Beep.Join.packedHolds_or_wrong
assert_axioms PQZcash.Hinoki.Beep.Join.ofFrame?_of_policy?
assert_axioms PQZcash.Hinoki.Beep.Join.encard_bindingSet_le_of_policy?

-- The word that a root commits to, by a log and by a longer one
-- (`PQZcash/Hinoki/Soundness/Join/Opening/Stable.lean`). The longer log gives the same word,
-- or two queries collide, or a later query has an answer among the digests that the log and
-- the root fix.
assert_axioms PQZcash.Hinoki.Beep.Join.entriesOf_append
assert_axioms PQZcash.Hinoki.Beep.Join.preimage_append
assert_axioms PQZcash.Hinoki.Beep.Join.preimage_append_or_break
assert_axioms PQZcash.Hinoki.Beep.Join.digestAt_append_or_break
assert_axioms PQZcash.Hinoki.Beep.Join.Unstable.mono
assert_axioms PQZcash.Hinoki.Beep.Join.committedRow_append_or_unstable
assert_axioms PQZcash.Hinoki.Beep.Join.committedWord_append_or_unstable

-- The message of the opening, by the log of a run
-- (`PQZcash/Hinoki/Soundness/Join/Opening/Log.lean`). The message is a function of the whole log
-- and of the proof's root, seed and binding evaluations. A longer log gives the same message, at
-- the same binding points, or the extraction is unstable.
assert_computable PQZcash.Hinoki.Beep.Join.answersFrom
assert_computable PQZcash.Hinoki.Beep.Join.pointsOf
assert_axioms PQZcash.Hinoki.Beep.Join.answersFrom_eq
assert_axioms PQZcash.Hinoki.Beep.Join.runTables_answersFrom
assert_axioms PQZcash.Hinoki.Beep.Join.bindingPoints_seededClaim
assert_axioms PQZcash.Hinoki.Beep.Join.pointsOf_eq
assert_axioms PQZcash.Hinoki.Beep.Join.mem_queries_beepOpening
assert_axioms PQZcash.Hinoki.Beep.Join.messageOf_append_or_unstable

-- The queries that an accepted opening asks
-- (`PQZcash/Hinoki/Soundness/Join/Opening/Queries.lean`). They hold the queries of its two Merkle
-- checks. Which query samples each challenge of the exchange is not proved there, nor that its sets
-- are fixed before those queries: the opening's ties prove both for the game that asks for the
-- binding points first (`Composition.Opening.openingStageTies`).
assert_axioms PQZcash.Hinoki.Beep.Join.asked_lift
assert_axioms PQZcash.Hinoki.Beep.Join.mem_asked_queries
assert_axioms PQZcash.Hinoki.Beep.Join.mem_asked_exchange_first
assert_axioms PQZcash.Hinoki.Beep.Join.mem_asked_exchange_second
assert_axioms PQZcash.Hinoki.Beep.Join.mem_queries_beepOpening_of_asked
assert_axioms PQZcash.Hinoki.Beep.Join.mem_queries_of_firstCheck
assert_axioms PQZcash.Hinoki.Beep.Join.mem_queries_of_secondCheck

-- The message of a proof's bytes, by a log (`PQZcash/Hinoki/Soundness/Join/Opening/Verify.lean`).
-- The message is a function of the key, the log and the proof's bytes, and it is the message of the
-- proof that the bytes decode to.
assert_axioms PQZcash.Hinoki.Beep.Join.messageOfBytes_eq

/-! ## The conditions on a key, as checks (`PQZcash/Hinoki/Soundness/KeyConditions/`) -/

-- Three properties of a key that the lemmas of the third and of the fourth stage take as
-- hypotheses, each as a function that reads the key once
-- (`PQZcash/Hinoki/Soundness/KeyConditions/Checks.lean`): every product has a form, the first
-- equation of each query of a point selection is even, and the slots are among the bits that
-- the bit sumcheck counts. A program runs them on a key. The second is defined with the reader
-- of a compiled circuit, which refuses a circuit that fails it
-- (`PQZcash/Hinoki/Relation/Bytes.lean`).
assert_computable PQZcash.Hinoki.Relation.productsHaveForms
assert_computable PQZcash.Hinoki.Relation.evenEquations
assert_computable PQZcash.Hinoki.BitzLayout.countedBits
assert_computable PQZcash.Hinoki.Relation.slotsCounted
assert_computable PQZcash.Hinoki.Key.slotsCounted
assert_computable PQZcash.Hinoki.Key.soundnessConditions

-- Each check holds exactly when its hypothesis does, in the form in which the lemma of its
-- stage takes it (`PQZcash/Hinoki/Soundness/KeyConditions.lean`). A compiled circuit that
-- `Relation.parse` returns meets the first two conditions, by the entries below and those of
-- the last section of this file. That a key meets the third is computed for a key, and is not
-- a theorem.
assert_axioms PQZcash.Hinoki.Relation.productsHaveForms_iff
assert_axioms PQZcash.Hinoki.Relation.evenEquations_iff
assert_axioms PQZcash.Hinoki.BitzLayout.lt_countedBits_iff
assert_axioms PQZcash.Hinoki.Relation.slotsCounted_iff
assert_axioms PQZcash.Hinoki.Key.slotsCounted_iff
assert_axioms PQZcash.Hinoki.Key.soundnessConditions_iff
assert_axioms PQZcash.Hinoki.Key.of_soundnessConditions

-- What `Relation.parse` gives of the conditions
-- (`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`). Every product of a compiled circuit
-- that it returns has a form, with factored gates or without: the reader refuses a product
-- with fewer than two forms. The last section of this file has what else it gives.
assert_axioms PQZcash.Hinoki.Relation.read_of_parse
assert_axioms PQZcash.Hinoki.Pallas.productsHaveForms_of_parse

/-! ## The verifier's dual basis is dual (`PQZcash/Hinoki/Soundness/RingSwitch/Dual/`) -/

-- The basis that the verifier computes for the trace packing is dual to `1, X, …, X ^ 127`
-- under the trace, with no hypothesis. So the lemma of the trace packing that takes `IsDual` of a
-- basis holds of it. The kernel computes, and no compiled code: the products by `X`, the bits of
-- the traces of the powers of `X`, and the 128 steps of the elimination on the matrix of the
-- traces.
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.isDual_dualBasis

-- The elimination: at every step a row of what was the matrix is the sum of the rows of the
-- matrix that the same row of the other half chooses, and what was the matrix ends as the
-- identity. The kernel runs the steps on a list of rows, with `matrixStep`, which is proved to
-- be the matrix's half of the verifier's step.
assert_computable PQZcash.Hinoki.RingSwitch.Dual.matrixStep
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.Combines.step
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.Combines.foldl
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.combines_start
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.matrix_step
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.matrix_foldl
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.matrix_spec
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.matrix_end
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.pivot_eq
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.swapRows_eq
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.clear_eq

-- The matrix of the traces and the sums of its rows: the verifier's matrix is fixed by the
-- traces of the powers of `X`, the sum of the rows that an integer chooses is additive, and its
-- bits are the traces of the products with the element of the integer.
assert_computable PQZcash.Hinoki.RingSwitch.Dual.combine
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.gram_eq
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.combine_xor
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.combine_two_pow
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.trace_basis_mul_fieldOfNat

-- The traces of the powers of `X` below 255, as the bits of one integer: the basis elements
-- are the powers of `X`, `X ^ 128` reduces to four lower powers, and the trace is additive.
assert_computable PQZcash.Hinoki.RingSwitch.Dual.tracePowers
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.shift_spec
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.reduce_spec
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.tracePowers_spec
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.fieldOfNat_two_pow
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.pow_128
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.trace_pow
assert_axioms PQZcash.Hinoki.RingSwitch.Dual.trace_basis_mul

/-! ## The rounds of the BEEP opening (`PQZcash/Hinoki/Soundness/Beep/Analysis/`) -/

-- The zero evaders (`PQZcash/Hinoki/Soundness/Beep/Analysis/Evader.lean`). The weights that the
-- verifier computes for a sampled point are the values there of polynomials whose degrees are
-- their indices, so a message that is not zero has the evaluation zero at `2 ^ log - 1` points
-- at most. `evader_of_basis` is the field `evader` of `Beep.RoundByRound`.
assert_axioms PQZcash.Hinoki.Beep.Analysis.encard_roots_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.zeroEvader_of_polynomials
assert_axioms PQZcash.Hinoki.Beep.Analysis.zeroEvader_weights
assert_axioms PQZcash.Hinoki.Beep.Analysis.getD_flatMap_scaled
assert_axioms PQZcash.Hinoki.Beep.Analysis.getD_powersFrom
assert_computable PQZcash.Hinoki.Beep.Analysis.pins
assert_axioms PQZcash.Hinoki.Beep.Analysis.zeroEvader_interleavedWeights
assert_axioms PQZcash.Hinoki.Beep.Analysis.evader_of_basis
assert_axioms PQZcash.Hinoki.Beep.Analysis.encard_samples_le

-- The code of a level through its folds (`PQZcash/Hinoki/Soundness/Beep/Analysis/Encoder.lean`).
-- The encoder of a message in rows of any number of lanes gives words of the level's code,
-- the list of a word has the level's list bound for every number of lanes, two messages whose
-- codewords agree at the threshold are the same, and the codeword of a folded message is the
-- fold of the codeword.
assert_axioms PQZcash.Hinoki.Beep.Analysis.le_agreement_iff
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.rank_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.overlap_lt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.rank_lt_agreement
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lane_apply
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lane_interpolate
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lane_mem
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lane_zero
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.lane_injective
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lane_eq_dot
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.encFn_mem
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.enc_injOn
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_list_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.eq_of_agree
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.getD_bindLow
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.enc_bindLow
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.map_getD_range
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.enc_one_eq_dot
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.getD_codeword
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Near.le_agreement

-- A fold, round by round (`PQZcash/Hinoki/Soundness/Beep/Analysis/Fold.lean`). If the state
-- after a fold is alive, the state before it is, or the fold's points, its challenge or its
-- batch is in a set that is fixed before it. The sets of the challenge and of the batch are
-- bounded here. The set of the points is not: its bound is the count of the paper's
-- Theorem 3.4.
assert_axioms PQZcash.Hinoki.Beep.Analysis.encard_biUnion_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.claim_eq_batch
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.mid_of_alive
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.encard_sumcheck_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_sumcheckSet_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.lift
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.alive_of_mid
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_challengeSet_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.fold_step

-- The switch between the levels (`PQZcash/Hinoki/Soundness/Beep/Analysis/Switch.lean`): the
-- points that bind the next message, the queries, and the batch between the levels, each with
-- its set and the set's bound.
assert_axioms PQZcash.Hinoki.Beep.Analysis.encard_collisions_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.subsingleton_of_notMem_pinSet
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_pinSet_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.card_agreeing_lt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.card_farSet_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.queries_step
assert_axioms PQZcash.Hinoki.Beep.Analysis.foldLanes_eq_fold
assert_axioms PQZcash.Hinoki.Beep.Analysis.dot_eqTable
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.dot_append_right
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.join_step

-- Few challenges have a pretender (`PQZcash/Coding/Pretenders.lean`): the count of the BEEP
-- paper's Theorem 3.4, for a linear encoder with a list bound and a zero evader. It takes no
-- correlated agreement of the code.
assert_axioms PQZcash.Coding.encard_pretenders_line_le
assert_axioms PQZcash.Coding.encard_line_le_or_close
assert_axioms PQZcash.Coding.exists_line_of_ne
assert_axioms PQZcash.Coding.map_defect_eq_zero
assert_axioms PQZcash.Coding.defect_mem
assert_axioms PQZcash.Coding.card_mul_le_of_pretenders
assert_axioms PQZcash.Coding.card_mul_le_of_support
assert_axioms PQZcash.Coding.card_mul_le_of_lines
assert_axioms PQZcash.Coding.card_le_of_close_lists

-- The points of a fold (`PQZcash/Hinoki/Soundness/Beep/Analysis/Deep.lean`). The count of
-- `PQZcash/Coding/Pretenders.lean`, for the level's encoder on sequences and the sums with the
-- rows of the sampled points, bounds the set of a fold's points by the paper's first error of
-- a fold. No correlated agreement of the code is assumed.
assert_axioms PQZcash.Hinoki.Beep.Analysis.length_ofFn
assert_axioms PQZcash.Hinoki.Beep.Analysis.wordOf_mem
assert_axioms PQZcash.Hinoki.Beep.Analysis.wordOf_ofFn
assert_axioms PQZcash.Hinoki.Beep.Analysis.samples_wordOf
assert_axioms PQZcash.Hinoki.Beep.Analysis.encard_samples_eq_zero_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lane_add
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lane_smul
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.line_lanes
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.correlated_of_halves
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.pretender_wordOf
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_pretenders_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.length_bindLow_div
assert_axioms PQZcash.Hinoki.Beep.Analysis.getD_bindLow_of_lt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.deepSet_subset
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_pointsSet_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_closeMessages_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_pointsSet_le_pointBound
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.pointBound_le

-- The folds of a level, one after another
-- (`PQZcash/Hinoki/Soundness/Beep/Analysis/States.lean`): the state in front of each fold, the
-- sets of its three challenges as functions of that state, their bounds, and the lemma of the
-- level: a state that is alive after the folds was alive before them, or a challenge of a fold
-- is in its set.
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.deepWeights_eq
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.length_deepRow
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.zeroEvader_deepRow
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.lanesAt_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.logAt_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.two_mul_widthAt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.rank_mul_widthAt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.two_mul_logAt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.stateAt_congr
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.stateAt_concat
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.foldsWeights_concat
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.weights_stateAt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.claim_stateAt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.word_stateAt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.length_weights_stateAt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_foldPoints_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_foldChallenge_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_foldBatch_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.alive_step
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.alive_of_stateAt

-- How many challenges an accepted exchange sampled
-- (`PQZcash/Hinoki/Soundness/Beep/Analysis/Exchange.lean`).
assert_axioms PQZcash.Hinoki.Beep.Analysis.length_of_points
assert_axioms PQZcash.Hinoki.Beep.Analysis.shape_of_fold
assert_axioms PQZcash.Hinoki.Beep.Analysis.shape_of_folds
assert_axioms PQZcash.Hinoki.Beep.Analysis.getD_foldSamples
assert_axioms PQZcash.Hinoki.Beep.Analysis.shape_of_exchange

-- The round-by-round soundness of the opening (`PQZcash/Hinoki/Soundness/Beep/Analysis.lean`).
-- The sets of the challenges of the verifier's exchange are functions of what is fixed when
-- each challenge is sampled, and have the sizes of `Round.setSize`. An accepted exchange has
-- the packed claim hold of a candidate, or a challenge in its set. So `Beep.RoundByRound`
-- holds of every policy of a key, with no hypothesis. Nothing here is a
-- probability.
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.valid
assert_axioms PQZcash.Hinoki.Beep.Analysis.ranges_of_ofFrame?
assert_axioms PQZcash.Hinoki.Beep.Analysis.interleavedOf_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.Valid.encard_partSet_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.getElem?_foldsBefore_of_lt
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.getD_foldsBefore
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.length_foldsBefore
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.mem_partSet
assert_axioms PQZcash.Hinoki.Beep.Analysis.partSize_eq
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.second_words
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.first_words
assert_axioms PQZcash.Hinoki.Beep.Analysis.secondLog_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.encard_listOf_le
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.sets_bounded
assert_axioms PQZcash.Hinoki.Beep.Analysis.length_addPositions
assert_axioms PQZcash.Hinoki.Beep.Analysis.length_joinWeights
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.length_firstStart
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.length_firstEnd
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.length_secondStart
assert_axioms PQZcash.Hinoki.Beep.Analysis.weights_secondEnd
assert_axioms PQZcash.Hinoki.Beep.Analysis.claim_secondEnd
assert_axioms PQZcash.Hinoki.Beep.Analysis.word_firstEnd
assert_axioms PQZcash.Hinoki.Beep.Analysis.word_secondEnd
assert_axioms PQZcash.Hinoki.Beep.Analysis.elements_fold
assert_axioms PQZcash.Hinoki.Beep.Analysis.fold_mem_rounds
assert_axioms PQZcash.Hinoki.Beep.Analysis.hit_of_mem
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.hit_of_fold
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.start_alive_or_hit
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.holds_or_hit
assert_axioms PQZcash.Hinoki.Beep.Analysis.Ranges.roundByRound
assert_axioms PQZcash.Hinoki.Beep.Analysis.roundByRound_of_ofFrame?
assert_axioms PQZcash.Hinoki.Beep.Analysis.roundByRound_of_policy?

/-! ## Composition: the verifier -/

-- The terms of the verifier's error
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean`): the classes of challenges of
-- every stage, in the order of the transcript, each with its count from the key and its term,
-- and the number of pair events. These are definitions, which evaluate. That a class has the
-- chance of its term is not proved there. The counts of a key have the products of the key's
-- layout, and their number of forms is the third stage's `Pallas.formCount`.
assert_computable PQZcash.Hinoki.Composition.Class.terms
assert_axioms PQZcash.Hinoki.Composition.Class.terms_append
assert_axioms PQZcash.Hinoki.Composition.Class.sum_error_terms
assert_computable PQZcash.Hinoki.Composition.Term.block
assert_computable PQZcash.Hinoki.Composition.Term.primes
assert_computable PQZcash.Hinoki.Composition.Counts.ofKey?
assert_computable PQZcash.Hinoki.Composition.Counts.pallas
assert_computable PQZcash.Hinoki.Composition.Counts.bitSumcheck
assert_computable PQZcash.Hinoki.Composition.Counts.bitz
assert_computable PQZcash.Hinoki.Composition.Counts.bitzError +choice
assert_computable PQZcash.Hinoki.Composition.BinaryCounts.classes
assert_computable PQZcash.Hinoki.Composition.Counts.ringSwitch
assert_computable PQZcash.Hinoki.Composition.Counts.opening
assert_computable PQZcash.Hinoki.Composition.Counts.classes
assert_computable PQZcash.Hinoki.Composition.Counts.terms
assert_computable PQZcash.Hinoki.Composition.terms
assert_computable PQZcash.Hinoki.Composition.pairs
assert_axioms PQZcash.Hinoki.Composition.Counts.batched_of_ofKey?
assert_axioms PQZcash.Hinoki.Composition.Counts.forms_eq_formCount

-- The stages of an accepted verifier
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Stages.lean`): an accepted `Key.verify` is
-- taken apart into the accepted run of each stage, on what the stage before it left, in the
-- form that the stages' lemmas take, and these are the stages of `Key.Accepted`.
assert_axioms PQZcash.Hinoki.Composition.stages_of_verify

-- A challenge and the state that it is sampled from
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/States.lean`): a class of single challenges
-- whose sets are given for the transcript state that a challenge is sampled from and the log
-- before its query. A query samples from one valid state at most, so the class has the chance
-- of one set for each query, and a challenge of a run that is in the set of its state makes the
-- log of the run bad in the class. Which state a challenge of the verifier is sampled from is
-- said class by class. A class whose sets are empty outside one context charges a query of
-- that stage its term and any other query nothing (`Way.ofStates_stage`).
assert_axioms PQZcash.Hinoki.Composition.uniform_stateTargets_le
assert_axioms PQZcash.Hinoki.Composition.Way.ofStates_le
assert_axioms PQZcash.Hinoki.Composition.Way.ofStates_bad
assert_axioms PQZcash.Hinoki.Composition.Way.ofPallasStates_le
assert_axioms PQZcash.Hinoki.Composition.Way.ofStates_stage
assert_axioms PQZcash.Hinoki.Composition.Way.ofFq2States_stage
assert_axioms PQZcash.Hinoki.Composition.ncard_setOf_exists_le

-- The queries of an accepted verifier
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Queries.lean`): they are the queries of its
-- stages in order, each stage on what the stage before it left, so a query of a stage is a
-- query of the game.
assert_axioms PQZcash.Hinoki.Composition.Stages.Run.queries_verify

-- The tie of the point that batches the equations
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Point.lean`), the first class of the third
-- stage. The state that a coordinate is sampled from holds the public inputs and the
-- coordinates before, so a coordinate has one set, of at most one element, and the class has
-- the term of one Pallas challenge. A batch of values that is zero has every equation's value zero,
-- or a coordinate of the sampled point is in its set. In an accepted run of the game, a coordinate
-- that is in its set, for the values that a function gives from the log before the coordinate's
-- query, makes the log bad in the class of the coordinate. That the values are those at a committed
-- message is not said there.
assert_computable PQZcash.Hinoki.Composition.afterChallenges
assert_computable PQZcash.Hinoki.Composition.challengeBlocks
assert_computable PQZcash.Hinoki.Composition.challengeQueries
assert_computable PQZcash.Hinoki.Composition.pointState
assert_computable PQZcash.Hinoki.Composition.inputsMessages +choice
assert_computable PQZcash.Hinoki.Composition.startState +choice
assert_axioms PQZcash.Hinoki.Composition.context_afterChallenges
assert_axioms PQZcash.Hinoki.Composition.getElem?_challengeBlocks
assert_axioms PQZcash.Hinoki.Composition.mem_challengeQueries
assert_axioms PQZcash.Hinoki.Composition.sampleLoop
assert_axioms PQZcash.Hinoki.Composition.batch_of_challengeBlocks
assert_axioms PQZcash.Hinoki.Composition.transcript_batch
assert_axioms PQZcash.Hinoki.Composition.start_eq_startState
assert_axioms PQZcash.Hinoki.Composition.pointData_eq
assert_axioms PQZcash.Hinoki.Composition.ncard_pointSets_le
assert_axioms PQZcash.Hinoki.Composition.pointWay_le
assert_axioms PQZcash.Hinoki.Composition.pointWay_bad
assert_axioms PQZcash.Hinoki.Composition.mem_queries_game
assert_axioms PQZcash.Hinoki.Composition.mem_queries_verify_of_point
assert_axioms PQZcash.Hinoki.Composition.zero_or_mem_of_sampled_batch

-- A computation that asks more before each of its queries (`PQZcash/Oracle/Intercept.lean`).
-- Against fixed functions it has the result of the computation without, its queries each come
-- after what is asked before them, and its budget is the computation's with what is asked.
-- The log of a run is the log of its queries, and in it what is asked before a query has its
-- entries before the query's. Against random oracles the result has the distribution that it
-- has without: an answer that is drawn early is the answer that would be drawn late.
assert_computable PQZcash.Oracle.MultiOracleComp.intercept
assert_computable PQZcash.Oracle.MultiOracleComp.record
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_intercept
assert_axioms PQZcash.Oracle.MultiOracleComp.queries_intercept
assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.intercept
assert_axioms PQZcash.Oracle.MultiOracleComp.logFrom_eq_record
assert_axioms PQZcash.Oracle.MultiOracleComp.mem_keys_record
assert_axioms PQZcash.Oracle.MultiOracleComp.record_split
assert_axioms PQZcash.Oracle.MultiOracleComp.pre_subset_of_flatMap
assert_axioms PQZcash.Oracle.MultiOracleComp.pre_mem_keys_of_intercept
assert_axioms PQZcash.Oracle.MultiOracleComp.mem_of_mem_record
assert_axioms PQZcash.Oracle.MultiOracleComp.mem_queries_of_mem_logFrom_intercept
assert_axioms PQZcash.Oracle.MultiOracleComp.runRandom_bind
assert_axioms PQZcash.Oracle.MultiOracleComp.outcome_congr
assert_axioms PQZcash.Oracle.MultiOracleComp.outcome_presample
assert_axioms PQZcash.Oracle.MultiOracleComp.outcome_after
assert_axioms PQZcash.Oracle.MultiOracleComp.outcome_intercept
assert_axioms PQZcash.Oracle.MultiOracleComp.intercept_prob_eq

-- The commitment that a transcript holds
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Commitment.lean`): the root, the seed and the
-- binding evaluations are read from a state of a transcript by its context, and a state whose
-- history starts with the header of the circuit transcript, of the reduction's, of the ring
-- switch's or of the opening's holds those of the proof or the claim that the header is of.
-- The commitment of a query (`commitmentOfQuery?`) is that of the valid state that the query
-- samples from or asks the digest of, and the state is read from the bytes of the query
-- (`Transcript.sampledState?`, `Transcript.digestState?`).
assert_computable PQZcash.Hinoki.Composition.digest?
assert_computable PQZcash.Hinoki.Composition.commitmentOf
assert_computable PQZcash.Hinoki.Composition.circuitCommitment?
assert_computable PQZcash.Hinoki.Composition.commitment?
assert_computable PQZcash.Hinoki.Composition.commitmentOfQuery?
assert_axioms PQZcash.Hinoki.Composition.digest?_toList
assert_axioms PQZcash.Hinoki.Composition.commitmentOf_absorbed
assert_axioms PQZcash.Hinoki.Composition.commitment?_witnessBinding
assert_axioms PQZcash.Hinoki.Composition.commitment?_circuit
assert_axioms PQZcash.Hinoki.Composition.commitment?_bitz
assert_axioms PQZcash.Hinoki.Composition.commitment?_opening
assert_axioms PQZcash.Hinoki.Composition.commitment?_append
assert_axioms PQZcash.Hinoki.Composition.commitmentOfQuery?_sampleQuery
assert_axioms PQZcash.Hinoki.Composition.commitmentOfQuery?_digestQuery

-- The game that asks for the binding points first
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Game.lean`). Before a sample from a state
-- that holds a commitment, the two queries of the binding points of its root and seed are
-- asked. The game with those queries has the result of the game, at most three times its
-- queries to the transcript oracle, and in its log the binding points come before the sample.
-- `ReductionsAsking` is what the composition takes from the lemmas of the reductions, with the
-- log and the chances of a game that asks more, and its bound is for the game itself: the
-- chance of the classes, which is a parameter, and `pairError` of the budget for each event of
-- two answers.
-- `bindingPre` and `pointsFirst` are computed: the commitment of a query is read from its
-- bytes (`commitmentOfQuery?`). `pointsFirst` takes `+choice` only through the game's verifier
-- (`Key.verifyWithin`).
assert_computable PQZcash.Hinoki.Composition.bindingPre
assert_computable PQZcash.Hinoki.Composition.pointsFirst +choice
assert_axioms PQZcash.Hinoki.Composition.queryBound_sample
assert_axioms PQZcash.Hinoki.Composition.queryBound_samplePoints
assert_axioms PQZcash.Hinoki.Composition.context_of_mem_queries_samplePoints
assert_axioms PQZcash.Hinoki.Composition.bindingPre_sampleQuery
assert_axioms PQZcash.Hinoki.Composition.queryBound_bindingPre
assert_axioms PQZcash.Hinoki.Composition.witnessBinding_of_mem_queries_bindingPre
assert_axioms PQZcash.Hinoki.Composition.mem_queries_pointsFirst
assert_axioms PQZcash.Hinoki.Composition.queryBound_pointsFirst
assert_axioms PQZcash.Hinoki.Composition.sum_pointsFirst_budget
assert_axioms PQZcash.Hinoki.Composition.bindingPoints_before
assert_axioms PQZcash.Hinoki.Composition.bindingPre_digestQuery
assert_axioms PQZcash.Hinoki.Composition.bindingPoints_before_digest
assert_axioms PQZcash.Hinoki.Composition.bindingPoints_before_entry
assert_axioms PQZcash.Hinoki.Composition.ReductionsAsking.soundness_prob_le

-- The committed message, read before a challenge
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Reading.lean`): the message that the log
-- before a query gives the commitment of the state that the query samples from. The states of the
-- circuit transcript, and of the transcripts of the BitZ reduction and of the ring switch, hold the
-- proof's commitment. In the game that asks for the binding points first, the reading before a
-- sample from such a state is the message of the whole log, or the Merkle extraction is unstable
-- from the log before the sample. The chance of an unstable extraction is not bounded there.
-- `messageAt` is computed, and is pinned below with the extractor's messages, which it calls.
assert_axioms PQZcash.Hinoki.Composition.messageAt_eq
assert_axioms PQZcash.Hinoki.Composition.holdsProof_circuit
assert_axioms PQZcash.Hinoki.Composition.holdsProof_bitz
assert_axioms PQZcash.Hinoki.Composition.messageAt_eq_or_unstable
assert_axioms PQZcash.Hinoki.Composition.messageAt_eq_or_unstable_of_points
assert_axioms PQZcash.Hinoki.Composition.messageAt_eq_or_unstable_entry

-- An answer that an earlier query fixed (`PQZcash/Oracle/Guess.lean`): the chance of a bad
-- answer when the set of bad answers grows with the whole log, and not with the queries of
-- one oracle. With at most one bad value for each earlier query, among `m`, it is
-- `C(Q, 2) / m` for `Q` queries in all.
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_prob_le_of_length
assert_axioms PQZcash.Oracle.MultiOracleComp.guess_prob_le

-- The events of two queries (`PQZcash/Hinoki/Soundness/Composition/Verifier/Pairs.lean`): the
-- eight events that the verifier's bound counts, as properties of a log, each with chance at
-- most `C(budget, 2) / 2 ^ 256` for a computation of at most `budget` queries. A Merkle hash
-- that is a digest which an earlier query fixed is bounded for any reading of one digest from
-- a query. An unstable Merkle extraction for the root that a sample's state holds is one of
-- five of the events. The opening's second root needs one more event, which is not listed.
-- `rootOf` is computed: it is the root of the commitment of a query (`commitmentOfQuery?`).
assert_computable PQZcash.Hinoki.Composition.rootOf
assert_computable PQZcash.Hinoki.Composition.guessTargets
assert_computable PQZcash.Hinoki.Composition.leftOf
assert_computable PQZcash.Hinoki.Composition.rightOf
assert_computable PQZcash.Hinoki.Composition.seedOf
assert_axioms PQZcash.Hinoki.Composition.card_digest
assert_axioms PQZcash.Hinoki.Composition.uniform_mem_list_le
assert_axioms PQZcash.Hinoki.Composition.digestGuess_prob_le
assert_axioms PQZcash.Hinoki.Composition.rootOf_sampleQuery
assert_axioms PQZcash.Hinoki.Composition.seedGuess_prob_le
assert_axioms PQZcash.Hinoki.Composition.length_pairEvents
assert_axioms PQZcash.Hinoki.Composition.digestCollision_prob_le
assert_axioms PQZcash.Hinoki.Composition.pairEvents_le
assert_axioms PQZcash.Hinoki.Composition.hasCollision_of_collision
assert_axioms PQZcash.Hinoki.Composition.events_of_unstable
assert_axioms PQZcash.Hinoki.Composition.rootOf_digestQuery
assert_axioms PQZcash.Hinoki.Composition.events_of_unstable_of_root
assert_axioms PQZcash.Hinoki.Composition.events_of_unstable_entry

-- What a transcript records (`PQZcash/Hinoki/Soundness/Composition/Recorded.lean`): the
-- property of a step that its result, and the state that it leaves but for the unread bytes,
-- is fixed by the history that it leaves. Two accepted runs from states that agree are
-- compared when one history is a prefix of the other, so the property passes through `>>=`
-- and through loops. A step that adds a fixed number of entries and returns a function of
-- them has it, and so has a step that reads the state and then runs one that has it. No step
-- of an exchange is shown to have it there.
assert_axioms PQZcash.Hinoki.Composition.Comparable.of_prefix
assert_axioms PQZcash.Hinoki.Composition.Comparable.append_eq
assert_axioms PQZcash.Hinoki.Composition.Frame.Grows.bind
assert_axioms PQZcash.Hinoki.Composition.Frame.Grows.forIn
assert_axioms PQZcash.Hinoki.Composition.Frame.Same.pure
assert_axioms PQZcash.Hinoki.Composition.Frame.Same.mono
assert_axioms PQZcash.Hinoki.Composition.Frame.Same.bind
assert_axioms PQZcash.Hinoki.Composition.Frame.Same.forIn
assert_axioms PQZcash.Hinoki.Composition.Frame.Same.of_prefixes
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.pure
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.of_never
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.refuse
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.bind
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.forIn
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.of_appended
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.of_state
assert_axioms PQZcash.Hinoki.Composition.Frame.Recorded.get_bind
assert_axioms PQZcash.Hinoki.Composition.Frame.KeepsValid.bind
assert_axioms PQZcash.Hinoki.Composition.Frame.KeepsValid.forIn
assert_axioms PQZcash.Hinoki.Composition.Frame.KeepsValid.of_appended
assert_axioms PQZcash.Hinoki.Composition.Frame.KeepsValid.of_state
assert_axioms PQZcash.Hinoki.Composition.Frame.KeepsValid.get_bind
assert_axioms PQZcash.Hinoki.Composition.valid_of_prefix

-- What the transcript of the bit sumcheck records
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/BitRecorded.lean`): the fourth stage's
-- exchange through `Recorded.lean`. A challenge, with the samples that were no element, and a
-- list of challenges are recorded. Two accepted runs of the exchange from one transcript, on
-- two decoded proofs and against any oracles, whose histories are comparable, sampled the same
-- challenges and read the same proof. The ties of the stage's classes are not there.
assert_computable PQZcash.Hinoki.Composition.sampled16
assert_axioms PQZcash.Hinoki.Composition.encode_inj
assert_axioms PQZcash.Hinoki.Composition.of_sampleOr
assert_axioms PQZcash.Hinoki.Composition.recorded_sampleOr
assert_axioms PQZcash.Hinoki.Composition.recorded_challenge
assert_axioms PQZcash.Hinoki.Composition.recorded_challenges
assert_axioms PQZcash.Hinoki.Composition.grows_absorbAll
assert_axioms PQZcash.Hinoki.Composition.same_absorbAll
assert_axioms PQZcash.Hinoki.Composition.of_checkWork
assert_axioms PQZcash.Hinoki.Composition.grows_checkWork
assert_axioms PQZcash.Hinoki.Composition.same_checkWork
assert_axioms PQZcash.Hinoki.Composition.grows_rounds
assert_axioms PQZcash.Hinoki.Composition.same_rounds
assert_axioms PQZcash.Hinoki.Composition.grows_exchange
assert_axioms PQZcash.Hinoki.Composition.same_ite_refuse
assert_axioms PQZcash.Hinoki.Composition.same_exchange

-- The steps of the chain, for the stages of an accepted verifier
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Steps.lean`): the lemmas of the third to the
-- sixth stage, each for the stages of an accepted run and one message. The claim that a stage
-- leaves holds of the message only if the claim that it took holds, or a challenge of the
-- stage is in its set, which `PallasWrong`, `BitSumcheckWrong`, `BitzWrong` and
-- `RingSwitchWrong` name. The hypotheses of the stages' lemmas stay named.
assert_axioms PQZcash.Hinoki.Composition.equationsHold_or_pallasWrong
assert_axioms PQZcash.Hinoki.Composition.pallasClaim_or_wrong
assert_axioms PQZcash.Hinoki.Composition.bitSumcheckClaim_or_wrong
assert_axioms PQZcash.Hinoki.Composition.bitzHolds_or_wrong

-- The composition for Hinoki's verifier (`PQZcash/Hinoki/Soundness/Composition/Verifier.lean`):
-- one bound for `Key.verify`, under named hypotheses. The chance that an adversary gets a
-- statement accepted that holds of no message is at most the verifier's error for the key
-- (`verifierError`): the classes of the fourth, the fifth and the sixth stage count the queries of
-- the game, a query for one of the three stages, and the classes of the third stage and of the
-- opening, the eight events of two queries and those that the ties add count the budget, which has
-- two more queries for each of the game's queries to the transcript oracle. Hypotheses of the
-- theorem: the ties of the challenges to the log, one structure for each of the five stages
-- (`StageTies`) and the charges of the ways of those three stages (`StageTies.OfStage`, and
-- `StageTies.ChargedBy` for the fifth, whose ways together charge a query less than the sum
-- of their terms), which
-- the sections below build and `verify_soundness_tied_prob_le` puts in, and that the seven bases of
-- the test of primality are enough, which is not proved. The conditions on the key are a check that
-- is computed for a key. That the dual basis is dual and the round-by-round soundness of the
-- opening are proved below this file.
-- `logOf`, the log of the game that asks for the binding points first, and `messageOfRun`, the
-- extractor's message of that log and the adversary's bytes, are computed. Their `+choice` is
-- that of the game (`pointsFirst`) and of the extractor (`Beep.Join.messageOfBytes`).
assert_computable PQZcash.Hinoki.Composition.KeyParts.counts
assert_computable PQZcash.Hinoki.Composition.sixthClasses
assert_computable PQZcash.Hinoki.Composition.logOf +choice
assert_computable PQZcash.Hinoki.Composition.messageOfRun +choice
assert_axioms PQZcash.Hinoki.Composition.KeyParts.ofKey?_eq
assert_axioms PQZcash.Hinoki.Composition.Breaks.mono
assert_axioms PQZcash.Hinoki.Composition.Tied.length_extra_ofStages
assert_axioms PQZcash.Hinoki.Composition.soundness_of_tied_prob_le
assert_axioms PQZcash.Hinoki.Composition.reading_or_pair
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_prob_le

-- What the circuit transcript records of the masked Pallas exchange
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasRecorded.lean`): the third stage's
-- steps that read the stream and sample, through `Recorded.lean`. A read, a challenge, a
-- challenge behind a proof of work and the adding of a form are recorded, and so is every
-- step that is built from them, up to the whole exchange, `Pallas.reduce`, for any batch.
-- The stage for a key, with the batch's point and the verifier's start, is not there.
assert_computable PQZcash.Hinoki.Composition.challengeOfBytes +choice
assert_axioms PQZcash.Hinoki.Composition.of_pallasRead
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasRead
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasMaskAt
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasMessage
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasChallenge
assert_axioms PQZcash.Hinoki.Composition.of_pallasGrind
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasGrind
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasConstrain
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasMaskedProduct
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasSacrifice
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasMul
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasGateRounds
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasCheckBatchedProducts
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasBatchChecks
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasFinish
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasReduce
assert_axioms PQZcash.Hinoki.Composition.valid_pallasRead
assert_axioms PQZcash.Hinoki.Composition.valid_pallasChallenge
assert_axioms PQZcash.Hinoki.Composition.valid_pallasGrind
assert_axioms PQZcash.Hinoki.Composition.valid_pallasConstrain
assert_axioms PQZcash.Hinoki.Composition.valid_pallasMessage
assert_axioms PQZcash.Hinoki.Composition.valid_pallasMul
assert_axioms PQZcash.Hinoki.Composition.valid_pallasReduce
assert_computable PQZcash.Hinoki.Composition.finishPrefix +choice
assert_axioms PQZcash.Hinoki.Composition.recorded_pallasFinishPrefix

-- What the circuit transcript records of the third stage
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasStage.lean`): two accepted masked
-- Pallas reductions of one key, each from an accepted start, against any oracles, whose
-- histories are prefixes of one list, are of the same public inputs and left the same claim,
-- the same batch and the same transcript. The public inputs are read from the header, the
-- batch is a function of the answers to the samples of its point, and the exchange is
-- recorded. The states inside the stage are not treated there.
assert_axioms PQZcash.Hinoki.Composition.cells_of_header
assert_axioms PQZcash.Hinoki.Composition.length_header
assert_axioms PQZcash.Hinoki.Composition.publicInputs_eq_of_prefixes
assert_axioms PQZcash.Hinoki.Composition.start_eq_of_prefixes
assert_axioms PQZcash.Hinoki.Composition.runTables_forIn_congr
assert_axioms PQZcash.Hinoki.Composition.batch_eq_of_blocks
assert_axioms PQZcash.Hinoki.Composition.blocks_eq_of_prefixes
assert_axioms PQZcash.Hinoki.Composition.pallasReduction_recorded
assert_axioms PQZcash.Hinoki.Composition.valid_of_pallasReduction
assert_axioms PQZcash.Hinoki.Composition.grows_of_pallasReduction

-- The states that the challenges of the bit sumcheck are sampled from
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/BitStates.lean`): an accepted exchange of
-- the fourth stage, cut at each of its challenges. For mix `j` and for the challenge of round
-- `i`: the run before it as a run of its own, the state of its sample, and the state's history
-- as a start of the history that the exchange leaves. A mix has the challenge as the element
-- that the answer gives, and the query among the exchange's. A round has its proof of work: the
-- state before it, its two queries among the exchange's, and the test of its challenge from
-- the state after it. The exchange keeps the transcript valid, and two runs of the part before
-- a challenge with comparable histories sampled and read the same.
assert_axioms PQZcash.Hinoki.Composition.valid_exchange
assert_axioms PQZcash.Hinoki.Composition.of_exchange
assert_axioms PQZcash.Hinoki.Composition.challenge_state
assert_axioms PQZcash.Hinoki.Composition.exchange_eq_of_accepted
assert_axioms PQZcash.Hinoki.Composition.challenge_at
assert_axioms PQZcash.Hinoki.Composition.round_at
assert_axioms PQZcash.Hinoki.Composition.mix_state
assert_axioms PQZcash.Hinoki.Composition.round_state
assert_axioms PQZcash.Hinoki.Composition.same_mixPrefix
assert_axioms PQZcash.Hinoki.Composition.same_roundPrefix

-- The ties of the fourth stage (`PQZcash/Hinoki/Soundness/Composition/Verifier/BitSumcheck.lean`):
-- the 25 mixes and the challenges of the rounds of the fp64 bit sumcheck, tied to the log of
-- the game that asks for the binding points first. A state has one datum of a mix and of a
-- round, since the transcript records the third stage and the exchange, so each set is one
-- set, of at most 1 and 2 elements. A challenge in its set makes the log bad in its class, or
-- one of the eight events of two queries happened. The class of a round is behind the round's
-- proof of work, and its term has the 10 bits of the work. This fills the stage's part of the
-- verifier's theorem, whose other four stages stay hypotheses.
assert_axioms PQZcash.Hinoki.Composition.queries_bitSumcheck
assert_axioms PQZcash.Hinoki.Composition.state_of_bitSumcheck
assert_axioms PQZcash.Hinoki.Composition.MixAt.unique
assert_axioms PQZcash.Hinoki.Composition.ncard_mixSets_le
assert_axioms PQZcash.Hinoki.Composition.RoundAt.unique
assert_axioms PQZcash.Hinoki.Composition.ncard_roundSets_le
assert_axioms PQZcash.Hinoki.Composition.mix_breaks
assert_axioms PQZcash.Hinoki.Composition.round_breaks
assert_computable PQZcash.Hinoki.Composition.bitSumcheckTies +choice
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_tied_bits_prob_le

-- The third stage's ties, from those of its exchange
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasPoint.lean`): the point that batches
-- the equations is the point that the transcript samples, and its tie is joined to the stage.
-- A coordinate in its set, for the committed message of the run, makes the log bad in its
-- class, or one of the eight events of two queries happened.
assert_axioms PQZcash.Hinoki.Composition.point_breaks

-- The states of the third stage's exchange
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasStates.lean`): what the classes of the
-- exchange's challenges share. A query of the exchange of an accepted run is one of the
-- game's. A state has one datum of a part of the exchange that the transcript records: the
-- batch of the equations, what the part returned, and its forms. So the set of a state is one
-- set, and a challenge in the set of its datum, for the committed message of the run, makes
-- the log bad in the class, or one of the eight events of two queries happened.
assert_axioms PQZcash.Hinoki.Composition.mem_queries_pallasReduction_of_asked
assert_axioms PQZcash.Hinoki.Composition.mem_queries_game_of_reduce
assert_axioms PQZcash.Hinoki.Composition.grows_startOf
assert_axioms PQZcash.Hinoki.Composition.pallasStart_recorded
assert_axioms PQZcash.Hinoki.Composition.PallasAt.unique
assert_axioms PQZcash.Hinoki.Composition.ncard_pallasSets_le
assert_axioms PQZcash.Hinoki.Composition.pallasWay_le
assert_axioms PQZcash.Hinoki.Composition.state_of_pallas
assert_axioms PQZcash.Hinoki.Composition.pallas_breaks
assert_axioms PQZcash.Hinoki.Composition.pallasState_breaks

-- The classes of the third stage's exchange, one kind at a time
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasSplit.lean`): the stage's hypothesis
-- about the exchange's seven classes, split into the rounds of the gate sumcheck, the
-- products' own sacrifices, the projection, the check of the products in one batch, and the
-- batch of the forms. The ties of the exchange are built from the ties of the five kinds, and
-- those of the check of the products in one batch from the ties of its three classes.
assert_computable PQZcash.Hinoki.Composition.gateClasses
assert_computable PQZcash.Hinoki.Composition.ownClasses
assert_computable PQZcash.Hinoki.Composition.projectionClasses
assert_computable PQZcash.Hinoki.Composition.batchClasses
assert_computable PQZcash.Hinoki.Composition.formsClasses
assert_axioms PQZcash.Hinoki.Composition.pallasRestClasses_eq
assert_computable PQZcash.Hinoki.Composition.batchMixClasses
assert_computable PQZcash.Hinoki.Composition.batchRoundClasses
assert_computable PQZcash.Hinoki.Composition.batchSacrificeClasses
assert_axioms PQZcash.Hinoki.Composition.batchClasses_eq

-- The ties of the projection and of the batch of the forms
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasEnds.lean`): the two challenges of the
-- third stage's exchange that are sampled once each, behind a proof of work. The part of the
-- exchange before each is recorded, so a state has one datum, and the sets of the stage's
-- lemma have at most as many elements as the terminal products have factors, and as there
-- are forms. A challenge in its set, for the committed message of the run, makes the log bad
-- in its class, or one of the eight events of two queries happened.
assert_computable PQZcash.Hinoki.Composition.projectionPrefix +choice
assert_computable PQZcash.Hinoki.Composition.formsPrefix +choice
assert_axioms PQZcash.Hinoki.Composition.recorded_projectionPrefix
assert_axioms PQZcash.Hinoki.Composition.recorded_formsPrefix
assert_axioms PQZcash.Hinoki.Composition.PallasRan.result_projectionPrefix
assert_axioms PQZcash.Hinoki.Composition.PallasRan.result_formsPrefix
assert_axioms PQZcash.Hinoki.Composition.PallasRan.mem_asked_projection
assert_axioms PQZcash.Hinoki.Composition.mem_asked_finish
assert_axioms PQZcash.Hinoki.Composition.PallasRan.mem_asked_forms
assert_axioms PQZcash.Hinoki.Composition.PallasRan.prefix_afterProjection
assert_axioms PQZcash.Hinoki.Composition.ncard_projectionSets_le
assert_axioms PQZcash.Hinoki.Composition.ncard_formsSets_le
assert_axioms PQZcash.Hinoki.Composition.projection_breaks
assert_axioms PQZcash.Hinoki.Composition.forms_breaks

-- The third stage's exchange, with its challenges as what it sampled
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasNamed.lean`). A challenge, without and
-- with a proof of work, is the element that the answer to a sample at a state gives, and the
-- sample's query is one of the step's. The gate sumcheck is its rounds and then its terminal
-- products, and the rounds are sound with the round that went wrong as what the exchange ran:
-- the claim before it, the challenges before it and its masked coefficients are what the part
-- of the exchange before the round's challenge returned.
assert_axioms PQZcash.Hinoki.Composition.result_forIn_cut
assert_axioms PQZcash.Hinoki.Composition.asked_get_bind
assert_axioms PQZcash.Hinoki.Composition.pallasChallenge_state
assert_axioms PQZcash.Hinoki.Composition.pallasGrind_state
assert_computable PQZcash.Hinoki.Composition.gateMessages +choice
assert_computable PQZcash.Hinoki.Composition.gateRound +choice
assert_computable PQZcash.Hinoki.Composition.gateRoundsBefore +choice
assert_computable PQZcash.Hinoki.Composition.gateProducts +choice
assert_computable PQZcash.Hinoki.Composition.gateRoundPrefix +choice
assert_axioms PQZcash.Hinoki.Composition.gateRounds_eq
assert_axioms PQZcash.Hinoki.Composition.recorded_gateMessages
assert_axioms PQZcash.Hinoki.Composition.recorded_gateRound
assert_axioms PQZcash.Hinoki.Composition.recorded_gateRoundsBefore
assert_axioms PQZcash.Hinoki.Composition.recorded_gateRoundPrefix
assert_axioms PQZcash.Hinoki.Composition.recorded_gateProducts
assert_axioms PQZcash.Hinoki.Composition.of_gateMessages
assert_axioms PQZcash.Hinoki.Composition.of_gateRound
assert_axioms PQZcash.Hinoki.Composition.of_gateRoundsBefore
assert_axioms PQZcash.Hinoki.Composition.GateRoundRan.mono
assert_axioms PQZcash.Hinoki.Composition.gateRoundsBefore_sound
assert_axioms PQZcash.Hinoki.Composition.of_gateProducts
assert_axioms PQZcash.Hinoki.Composition.card_gateRoundSetAt_le

-- The ties of the rounds of the gate sumcheck
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasGate.lean`): the part of the exchange
-- before the challenge of a round is recorded, so a state has one datum, and the set of the
-- stage's lemma has at most as many elements as the degree of the gate sumcheck. The challenge
-- of a round in its set, for the committed message of the run, makes the log bad in the
-- round's class, or one of the eight events of two queries happened.
assert_computable PQZcash.Hinoki.Composition.gatePrefix +choice
assert_axioms PQZcash.Hinoki.Composition.recorded_gatePrefix
assert_axioms PQZcash.Hinoki.Composition.PallasRan.result_gatePrefix
assert_axioms PQZcash.Hinoki.Composition.PallasRan.mem_asked_gate
assert_axioms PQZcash.Hinoki.Composition.PallasRan.prefix_afterGate
assert_axioms PQZcash.Hinoki.Composition.ncard_gateSets_le
assert_axioms PQZcash.Hinoki.Composition.gate_breaks

-- The products' own sacrifices, as what the exchange sampled
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasSacrificed.lean`). Without a batch, a
-- multiplication samples the challenge of its product's sacrifice from a state of the
-- exchange, and the sample's query is one of the step's. So for pads that the forms after the
-- gate sumcheck hold of, the triple of each product is right, or the gate sumcheck sampled a
-- challenge that is in the set of the product's sacrifice.
assert_axioms PQZcash.Hinoki.Composition.SampledBetween.mono
assert_axioms PQZcash.Hinoki.Composition.Sacrificed.of_same
assert_axioms PQZcash.Hinoki.Composition.Sacrificed.refl
assert_axioms PQZcash.Hinoki.Composition.Sacrificed.of_reads
assert_axioms PQZcash.Hinoki.Composition.Sacrificed.mono
assert_axioms PQZcash.Hinoki.Composition.Sacrificed.trans
assert_axioms PQZcash.Hinoki.Composition.sampled_of_mul
assert_axioms PQZcash.Hinoki.Composition.Sacrificed.of_mul
assert_axioms PQZcash.Hinoki.Composition.sacrificed_of_gateProducts
assert_axioms PQZcash.Hinoki.Composition.sacrificed_of_gateRounds

-- The ties of the products' own sacrifices
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasOwn.lean`): the set of a sacrifice is
-- fixed by the pads and the product, and has one element. The challenge of a product's
-- sacrifice in its set, for the committed message of the run, makes the log bad in the
-- product's class, or one of the eight events of two queries happened.
assert_axioms PQZcash.Hinoki.Composition.ncard_ownSets
assert_axioms PQZcash.Hinoki.Composition.own_breaks

-- The check of the products in one batch, as what the exchange sampled
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasBatched.lean`). The check is its mix,
-- the rounds of its sumcheck and its last product. Each coordinate of the mix is the challenge
-- that the exchange sampled after the coordinates before it, the rounds are sound with the
-- round that went wrong as one that the exchange ran, and the challenge of the last product's
-- sacrifice is one that the exchange sampled. So the check is sound with its challenges as
-- what the exchange sampled, each after the part of the check before it.
-- `gate_claim_or_round_of_reduce` is the stage's lemma for `Pallas.reduce` with the challenges
-- of the gate sumcheck's rounds, of the products' own sacrifices and of the check of the
-- products in one batch as what the exchange ran, in place of witnesses.
assert_axioms PQZcash.Hinoki.Composition.SampledAfter.mono
assert_computable PQZcash.Hinoki.Composition.batchMix +choice
assert_computable PQZcash.Hinoki.Composition.batchRound +choice
assert_computable PQZcash.Hinoki.Composition.batchRoundsBefore +choice
assert_computable PQZcash.Hinoki.Composition.batchLast +choice
assert_computable PQZcash.Hinoki.Composition.batchRoundPrefix +choice
assert_axioms PQZcash.Hinoki.Composition.checkBatchedProducts_eq
assert_axioms PQZcash.Hinoki.Composition.recorded_batchMix
assert_axioms PQZcash.Hinoki.Composition.recorded_batchRound
assert_axioms PQZcash.Hinoki.Composition.recorded_batchRoundsBefore
assert_axioms PQZcash.Hinoki.Composition.recorded_batchRoundPrefix
assert_axioms PQZcash.Hinoki.Composition.recorded_batchLast
assert_axioms PQZcash.Hinoki.Composition.of_batchMix
assert_axioms PQZcash.Hinoki.Composition.of_batchRound
assert_axioms PQZcash.Hinoki.Composition.of_batchRoundsBefore
assert_axioms PQZcash.Hinoki.Composition.batchRoundsBefore_sound
assert_axioms PQZcash.Hinoki.Composition.of_batchLast
assert_axioms PQZcash.Hinoki.Composition.card_batchRoundSetAt_le
assert_axioms PQZcash.Hinoki.Composition.checks_of_checkBatchedProducts
assert_axioms PQZcash.Hinoki.Composition.triplesAt_or_sampled_of_checkBatchedProducts
assert_axioms PQZcash.Hinoki.Composition.finishPrefix_sound_of_finish
assert_axioms PQZcash.Hinoki.Composition.gate_claim_or_round_of_reduce

-- The ties of the check of the products in one batch
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasBatch.lean`): the exchange before a
-- challenge of the check is recorded, so a state has one datum. The set of a coordinate of
-- the mix has at most one element, the set of a round at most 2, and the set of the last
-- product's sacrifice, which the pads fix, has one. A challenge of the check in its set, for
-- the committed message of the run, makes the log bad in its class, or one of the eight
-- events of two queries happened.
assert_computable PQZcash.Hinoki.Composition.batchPrefix +choice
assert_computable PQZcash.Hinoki.Composition.batchRoundPart +choice
assert_axioms PQZcash.Hinoki.Composition.recorded_batchPrefix
assert_axioms PQZcash.Hinoki.Composition.recorded_batchRoundPart
assert_axioms PQZcash.Hinoki.Composition.PallasRan.result_batchPrefix
assert_axioms PQZcash.Hinoki.Composition.PallasRan.layout_afterProjection
assert_axioms PQZcash.Hinoki.Composition.PallasRan.grows_afterProjection
assert_axioms PQZcash.Hinoki.Composition.PallasRan.prefix_before
assert_axioms PQZcash.Hinoki.Composition.PallasRan.mem_asked_batch
assert_axioms PQZcash.Hinoki.Composition.ncard_batchMixSets_le
assert_axioms PQZcash.Hinoki.Composition.ncard_batchRoundSets_le
assert_axioms PQZcash.Hinoki.Composition.ncard_batchSacrificeSets
assert_axioms PQZcash.Hinoki.Composition.batchRounds_of_batched
assert_axioms PQZcash.Hinoki.Composition.batchMix_breaks
assert_axioms PQZcash.Hinoki.Composition.batchRound_breaks
assert_axioms PQZcash.Hinoki.Composition.batchSacrifice_breaks

-- The ties of the third stage
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasTies.lean`): the ties of the stage's
-- eight classes, put together. No hypothesis about a class is left, and no event of two
-- queries is added. The verifier's theorem is restated with the ties of the third and of the
-- fourth stage: the ties of the fifth, the sixth and the seventh stage stay hypotheses.
assert_computable PQZcash.Hinoki.Composition.pallasStageTies +choice
assert_axioms PQZcash.Hinoki.Composition.length_extra_pallasStageTies
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_tied_pallas_prob_le

/-! ## Composition: the ties of the fifth stage (`Soundness/Composition/Verifier/Bitz/`) -/

-- A block whose coordinates have sets of their own (`Density.lean`): if every set has at most
-- `n` elements, the blocks of `k` coordinates with a coordinate in its set have density at most
-- `k * n / 2 ^ 128`.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.hits_of_getD
assert_axioms PQZcash.Hinoki.Composition.BitzTie.exists_mem_of_hits
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_hits_mul_le

-- The steps of the BitZ reduction with their queries (`Steps.lean`). A message that is read is
-- absorbed and asks nothing. A block of challenges was sampled behind its proof of work from
-- the transcript of the exchange: the run asked for the digest, for the hash of the work, which
-- passes, and for the samples, and the block is the one that the answers give.
assert_computable PQZcash.Hinoki.Composition.BitzTie.sampledBytes
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Runs.of_bind
assert_axioms PQZcash.Hinoki.Composition.BitzTie.of_read
assert_axioms PQZcash.Hinoki.Composition.BitzTie.of_field
assert_axioms PQZcash.Hinoki.Composition.BitzTie.of_integer
assert_axioms PQZcash.Hinoki.Composition.BitzTie.blockOf_eq_map
assert_axioms PQZcash.Hinoki.Composition.BitzTie.history_afterBlock
assert_axioms PQZcash.Hinoki.Composition.BitzTie.asked_fields
assert_axioms PQZcash.Hinoki.Composition.BitzTie.of_challenge

-- What the product tree's exchange leaves in the transcript (`Trace.lean`): each round and each
-- layer went through its items, a message or a block behind its proof of work, and is what the
-- bytes spell. The entries of rounds and of layers determine them.
assert_computable PQZcash.Hinoki.Composition.BitzTie.Item.entries
assert_computable PQZcash.Hinoki.Composition.BitzTie.after
assert_computable PQZcash.Hinoki.Composition.BitzTie.RawRound.round
assert_computable PQZcash.Hinoki.Composition.BitzTie.RawLayer.layer
assert_axioms PQZcash.Hinoki.Composition.BitzTie.itemsRan_append
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ItemsRan.sampled_of_append
assert_axioms PQZcash.Hinoki.Composition.BitzTie.valid_after
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Ran.trans
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_field
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_challenge
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_scalar
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_round
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_rounds
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_layer
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_layers
assert_axioms PQZcash.Hinoki.Composition.BitzTie.flatMap_entries_layers
assert_axioms PQZcash.Hinoki.Composition.BitzTie.rounds_eq_of_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.layer_eq_of_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.layers_eq_of_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_flatMap_layers_eq
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_flatMap_layers

-- What an accepted exchange went through (`Exchange.lean`): before the product tree, steps
-- whose absorbed messages spell the folds, the quotient of the bridge, the primes and the five
-- quotients, and then the items of the product tree, each block sampled behind its proof of
-- work.
assert_computable PQZcash.Hinoki.Composition.BitzTie.absorbedOf
assert_axioms PQZcash.Hinoki.Composition.BitzTie.grew_integers
assert_axioms PQZcash.Hinoki.Composition.BitzTie.grew_prime
assert_axioms PQZcash.Hinoki.Composition.BitzTie.grew_primes
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ran_exchange

-- The set of each challenge of the product tree, by what comes before it (`Sets.lean`): a
-- challenge of `forestSets` in its set is a coordinate of the root point, a round, a sacrifice
-- challenge, a join, or a coordinate of the last block, in a set that is written by the layers
-- and the rounds before it. Each set has at most two elements.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_roundSetAt_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.round_of_hit
assert_axioms PQZcash.Hinoki.Composition.BitzTie.start_foldl_layerStep
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_joinSetAt_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.layer_of_hit
assert_axioms PQZcash.Hinoki.Composition.BitzTie.position_of_hit

-- What a state of the stage's transcript holds (`Data.lean`): the messages before the product
-- tree are read from the history at its start, and two data of the same shape with the same
-- history are the same, so a state fixes what was read and sampled before it and a set that
-- is written by the data is one set. The place of a state in the product tree is the number
-- of entries of its history from the nonce of the root point on, the message after the
-- `layout.folds + 9` messages that follow the header. Data that start the tree there give a
-- state at the place that their shape fixes, so a set that is written by such data of one
-- shape is empty for a state at another place.
assert_computable PQZcash.Hinoki.Composition.BitzTie.firstOf
assert_computable PQZcash.Hinoki.Composition.BitzTie.TreeData.history
assert_computable PQZcash.Hinoki.Composition.BitzTie.afterAbsorbed
assert_computable PQZcash.Hinoki.Composition.BitzTie.treePlace
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_header
assert_axioms PQZcash.Hinoki.Composition.BitzTie.firstOf_append
assert_axioms PQZcash.Hinoki.Composition.BitzTie.TreeData.eq_of_history
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_dataSet_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.afterAbsorbed_append
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treePlace_of_shaped
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treePlace_of_mem_dataSet
assert_axioms PQZcash.Hinoki.Composition.BitzTie.leavesOf_first
assert_axioms PQZcash.Hinoki.Composition.BitzTie.rootTable_first
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treeStart_first
assert_axioms PQZcash.Hinoki.Composition.BitzTie.batchGap_first
assert_axioms PQZcash.Hinoki.Composition.BitzTie.batchValues_first

-- The classes of the product tree's challenges (`Ways.lean`): the root point, each round,
-- sacrifice challenge and join of a layer, and the last block, each a block behind its proof
-- of work with the term `Term.block` that `Verifier/Terms.lean` has for it. Each charges a
-- query of the fifth stage its term, and any other query nothing, for a grid that key
-- generation takes: a state outside the context of the fp64 reduction has no block in a class.
-- The sets of a round, of a join and of the last block are empty unless the state is at the
-- place of that challenge. So those classes charge only the queries at their places
-- (`placedWays_charged`), no two of them have the same place (`placedWays_inj`), and the
-- classes of the product tree together charge a query of the stage the terms of the root
-- point and of the sacrifice challenge of each layer, and the larger of the term of a round
-- or a join and the term of the last block (`treeWays_charged`).
assert_axioms PQZcash.Hinoki.Composition.BitzTie.blockWay_place
assert_axioms PQZcash.Hinoki.Composition.BitzTie.blockWay_stage
assert_axioms PQZcash.Hinoki.Composition.BitzTie.blockWay_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_rootTargets_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_roundTargets_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_tauTargets_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_joinTargets_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_batchTargets_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treeWays_stage
assert_computable PQZcash.Hinoki.Composition.BitzTie.treeBase
assert_computable PQZcash.Hinoki.Composition.BitzTie.slotPlace
assert_computable PQZcash.Hinoki.Composition.BitzTie.batchPlace
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treeBase_succ
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treeBase_le_succ
assert_axioms PQZcash.Hinoki.Composition.BitzTie.mem_placedWays
assert_axioms PQZcash.Hinoki.Composition.BitzTie.placedWays_charged
assert_axioms PQZcash.Hinoki.Composition.BitzTie.placedWays_inj
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treeWays_charged

-- The ties of the product tree's challenges (`Ties.lean`), for any computation whose run has
-- the queries of the exchange: a challenge of the product tree in its set makes the log bad in
-- its class, or a work in the log was asked before its digest, or two digests agree in their
-- first 32 bytes. That the reading gives the committed message wherever a block is first
-- touched is a hypothesis (`Traced.reading`).
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.bad_of_split
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.root_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.split_layers
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.shape_of_split
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.roundWay_mem
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.endWays_mem
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.round_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.tau_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.join_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.batch_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Traced.tree_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.traced_of_exchange

-- The fifth stage of a key, as the ties take it (`Run.lean`): an accepted reduction of a key
-- ran the exchange from the transcript that absorbed the header, which is valid, and a
-- challenge of the product tree in its set makes the log of any computation that has the
-- reduction's queries bad in a class of the product tree.
assert_computable PQZcash.Hinoki.Composition.BitzTie.startOf +choice
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_history_startOf
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_le_of_mem_header
assert_axioms PQZcash.Hinoki.Composition.BitzTie.valid_startOf
assert_axioms PQZcash.Hinoki.Composition.BitzTie.runs_of_bitzReduction
assert_axioms PQZcash.Hinoki.Composition.BitzTie.tree_bad_of_bitzReduction

-- The queries of the fifth stage (`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz.lean`): the
-- queries of the BitZ reduction of an accepted verifier are queries of the verifier.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.mem_queries_verify_of_bitz

-- The three primes, together (`Primes.lean`). A candidate is 8 sampled bytes with two bits
-- set, so a uniform answer gives a candidate in a set of `n` with probability at most
-- `n / 2 ^ 62`. The test of the primes samples three primes as the verifier does and stops at
-- one that is not accepted. Against fresh answers it passes with probability at most the
-- product, over the primes, of the number of candidates times the accepted integers that are
-- left, over `2 ^ 62`. With at most four accepted integers and the verifier's bound on the
-- candidates that is the error of `Term.primes`, and the class of the primes has that chance
-- for each query.
assert_computable PQZcash.Hinoki.Composition.BitzTie.candidateOfBlock
assert_computable PQZcash.Hinoki.Composition.BitzTie.primesTest
assert_axioms PQZcash.Hinoki.Composition.BitzTie.eq_of_candidate_eq
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_candidate_fibre_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.uniform_candidate_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.later_of_reaches_primeTest
assert_axioms PQZcash.Hinoki.Composition.BitzTie.later_of_reaches_primesTest
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Later.ne_first
assert_axioms PQZcash.Hinoki.Composition.BitzTie.chance_primeTest_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.chance_primeTest_cost
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primesHit_charged_of_chance
assert_axioms PQZcash.Hinoki.Composition.BitzTie.samples_bad_of_bitzReduction
assert_axioms PQZcash.Hinoki.Composition.BitzTie.chance_primesTest_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.eq_of_later
assert_axioms PQZcash.Hinoki.Composition.BitzTie.mem_primesStarts
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primesHit_charged
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primesBound_eq
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primesWay_stage

-- The tie of the three primes (`PrimesTie.lean`). A run of the verifier's `Bitz.primes` is a
-- run of the test of the primes, so three primes of a run that are all accepted, for the log
-- before the first query after the state that they start from, make the log bad in the class
-- of the primes. The class accepts the primes of the residual of the bridge, for the reading
-- and the quotient that the state holds, if at most four integers of 64 bits are among them,
-- and none for a state outside the context of the fp64 reduction.
-- An accepted exchange ran the primes from a valid state that ends with that quotient.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.prime_test
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primes_test
assert_axioms PQZcash.Hinoki.Composition.BitzTie.first_query_of_primes
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primes_bad
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primeAccept_eq_true
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_primeAccept_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.context_of_primeAccept
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primesClass_stage
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_fin_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primes_of_exchange

-- The classes of the fifth stage for a run, and the tie of the primes
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz.lean`): for an accepted BitZ reduction of a
-- key, if each of the three primes is in the set of the residual of the bridge, the log is bad in
-- the class of the primes. Each class of `bitzWays` charges a query of the fifth stage its
-- term, and any other query nothing, and together they charge it `Counts.bitzError`
-- (`bitzWays_charged`): the terms of the primes, of the root point and of the sacrifice
-- challenges, and the larger of the term of a round or a join and the term of the last
-- block. The reading of the log before the primes are first touched (`ReadsPrimesAt`) is a
-- hypothesis.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primes_bad_of_bitzReduction
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzWays_stage
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzWays_charged
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzWays_le

-- The ties of the fifth stage, for the verifier's theorem (`Stage.lean`): the terms of the
-- classes of the stage are the terms of `Counts.bitz`, and `bitzTies` fills
-- `StageTies key A P.counts.bitz (bitzWrongOf key A P)` with every class tied, under the
-- hypothesis `BitzReads`: the reading gives the committed message of the run and the inputs of
-- the reduction wherever a block of the stage or its primes are first touched, or an event of
-- two queries holds of the log. The reading of a run (`runReading`) is computed. Its `+choice`
-- is that of the committed message of the run (`messageOfRun`) and of the stages that it is
-- read from (`readingOf`, and the type `Stages`).
assert_axioms PQZcash.Hinoki.Composition.BitzTie.scalars_terms
assert_axioms PQZcash.Hinoki.Composition.BitzTie.map_term_bitzWays
assert_axioms PQZcash.Hinoki.Composition.BitzTie.grid_counts
assert_computable PQZcash.Hinoki.Composition.BitzTie.runReading +choice
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzTies

-- The small lemmas that the files of the fifth stage's ties use: what a step, an item, a
-- sample or a list of entries is, taken apart.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.absorbedOf_append
assert_axioms PQZcash.Hinoki.Composition.BitzTie.absorbedOf_map
assert_axioms PQZcash.Hinoki.Composition.BitzTie.after_append
assert_axioms PQZcash.Hinoki.Composition.BitzTie.afterCandidate_step
assert_axioms PQZcash.Hinoki.Composition.BitzTie.after_nil
assert_axioms PQZcash.Hinoki.Composition.BitzTie.afterPrime_step
assert_axioms PQZcash.Hinoki.Composition.BitzTie.candidateOfBlock_lt
assert_axioms PQZcash.Hinoki.Composition.BitzTie.context_afterBlock
assert_axioms PQZcash.Hinoki.Composition.BitzTie.flatMap_entries_layer
assert_axioms PQZcash.Hinoki.Composition.BitzTie.flatMap_entries_rounds
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Grew.refl
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Grew.trans
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Later.of_step
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_flatMap_rounds
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_of_mem_sampledBytes
assert_axioms PQZcash.Hinoki.Composition.BitzTie.length_sampledBytes
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_candidateFin_fibre_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ofListLE_encodeU64
assert_axioms PQZcash.Hinoki.Composition.BitzTie.RawLayer.length_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Runs.mono
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Runs.not_refuse
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Runs.of_get
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Runs.of_pure
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Runs.of_set
assert_axioms PQZcash.Hinoki.Composition.BitzTie.runTables_sample8
assert_axioms PQZcash.Hinoki.Composition.BitzTie.transcript_eq
assert_axioms PQZcash.Hinoki.Composition.BitzTie.valid_of_steps

/-! ## The sixth stage's ties (`Hinoki/Soundness/Composition/Verifier/RingSwitch/`) -/

-- Classes of blocks of challenges, by the run that leads to them. A family of blocks gives each
-- run the state that its block is sampled from and its set, for a reading of what the transcript
-- does not hold. Its class charges a query of the sixth stage its term, and any other query
-- nothing, if the state fixes the set (`Blocks.Fixed`, a hypothesis there, which
-- `PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Fixed.lean` proves for the nine
-- families of the sixth stage), the sets are thin, and the states are in the context of the
-- ring switch, as those of a lead are: a run that leads to a block leaves the transcript in
-- that context. A block of a run in its
-- set makes the log bad in the class, or a work in it was asked before its digest, or two digests
-- agree in their first 32 bytes: that takes no hypothesis about the family.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.density
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.workWay_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.plainWay_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.stage_ofWork
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.stage_ofPlain
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_one
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bad_of_challenge
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bad_of_fields

-- The steps of the sixth stage, with their queries and their transcripts. An accepted stage for
-- a key ran its steps, and the queries of those that sample a challenge, and of the weights of
-- the bound bits, are queries of the stage. Every step of the stage only extends the transcript
-- and keeps it valid. The first part is a run of what leads to its end, the rounds of a
-- sumcheck are taken apart at any round, and the trace packing at its block of 128 and at its
-- last scalar.
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.firstLead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.asks_of_ringSwitch
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.asks_of_run
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.reduces_of_runs
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.queries_run
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.firstLead_of_reduces
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.keeps_firstLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.scalar_of_rounds
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.keeps_roundLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.of_traceExchange
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.keeps_challenge
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.keeps_binaryExchange
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.keeps_traceValues

-- The classes of the ring switch, the second part of the sixth stage: a round of the opening's
-- sumcheck, the 128 weights of the trace packing, and its last scalar. Each is a family of
-- blocks behind a proof of work, with sets of two elements, of density `128 / 2 ^ 128`, and of
-- one element, and charges a query of the sixth stage its term, and any other query nothing, if
-- the state fixes the set (`Blocks.Fixed`, a hypothesis). A challenge of the second part that is
-- in its set is tied to the log of a run: the log is bad in one of the three classes, or one of
-- the two pair events holds. The reading of what the transcript does not hold is a parameter
-- (`Reads`, a hypothesis).
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.batchedOf
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.roundWay_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.deltaWay_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.etaWay_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_roundBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_deltaBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_etaBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_chain
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.exists_of_roundHit
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.batched_of_reduces
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bad_of_switchHit

-- The ties of the sixth stage, in the form that the composition's theorem for `Key.verify`
-- takes (`StageTies`). They are built from the ties of the binary circuit's classes and those
-- of the ring switch's three classes. The first are built around the tie of the weights of the
-- bound bits (`weightsTies`). Both take that a reading is right where a block is first
-- touched, or an event happened (`BinaryHypotheses`, `SwitchHypotheses`). `sixthTies` gives
-- them the reading `sixthReading`, and takes no hypothesis about the adversary. An accepted
-- stage has one list of steps, so the steps that the join names ask queries of the stage.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.sixthTies
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.ringSwitchTies +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.binaryTies
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.switchTies
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.asks_of_ran
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.steps_eq_of_ran
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.reduces_unique

-- The classes of the binary circuit, in the first part of the sixth stage: the point that
-- batches the gates, a round over the products, the sacrifice, the join, the block of four,
-- and the scalar of the batch. Each is a family of blocks with thin sets. A challenge of the
-- sumcheck over the products in its set makes the log of a run bad in one of the first five,
-- or it is the weights of the bound bits that are in their hyperplane, which
-- `RingSwitchTie.weightsTies` ties, or one of the two pair events holds. The scalar of the batch in
-- its set makes the log bad in its class.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bad_of_gatesHit
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bad_of_batchHit
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.parts_of_binaryExchange
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_gatesBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_productBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_tauBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_joinBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_fourBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_betaBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.dense_points

/-! ## The ties of the opening (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/`) -/

-- The roots that the opening's own transcripts hold
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Merkle.lean`), beside the root of a
-- query that holds the commitment, which the composition reads. A root is read from the bytes
-- of a transcript query at a fixed place, so from the query of a digest as from that of a
-- sample: the proof's root at the head of the transcript of the witness binding, and the
-- opening's second root. A Merkle hash that is such a root has the chance of a pair event, and
-- an unstable extraction at a cut where a root is held, by any reading, is that event, a
-- collision, or a hash that is a half of an earlier node. The place of the second root is not
-- proved there, but in `SecondRoot.lean` below.
assert_axioms PQZcash.Hinoki.Composition.Opening.digestOf_append
assert_axioms PQZcash.Hinoki.Composition.Opening.encode_absorbed_root
assert_axioms PQZcash.Hinoki.Composition.Opening.digestOf_drop_encode
assert_axioms PQZcash.Hinoki.Composition.Opening.ownRootOf_binding
assert_axioms PQZcash.Hinoki.Composition.Opening.ownRootOf_opening
assert_axioms PQZcash.Hinoki.Composition.Opening.ownRoot_prob_le
assert_axioms PQZcash.Hinoki.Composition.Opening.events_of_unstable_at

-- Classes of blocks by the number of blocks in a set
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Blocks.lean`): the term is the
-- number over `(2 ^ 128) ^ count`, with the work for sets whose number is a multiple of
-- `(2 ^ 128) ^ (count - 1)`.
assert_axioms PQZcash.Hinoki.Composition.Opening.blockHit_prob_le_of_card
assert_axioms PQZcash.Hinoki.Composition.Opening.Way.ofBlockSets_le
assert_axioms PQZcash.Hinoki.Composition.Opening.error_bytes16_eq
assert_axioms PQZcash.Hinoki.Composition.Opening.Way.ofWorkSets_le

-- The class of a round of the opening
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Class.lean`). The set of a round is
-- a function of the log before a query, by a reading that is a parameter, and of what the
-- state of the opening's transcript fixes, by a function `parse` that is a parameter too. A
-- state fixes one thing at most, the set has `Round.setSize` blocks at most by
-- `Beep.RoundByRound`, and the class has the round's term. Which state a round's block is
-- sampled from is not proved there.
assert_axioms PQZcash.Hinoki.Composition.Opening.fieldBytes_injective
assert_axioms PQZcash.Hinoki.Composition.Opening.Gives.eq
assert_axioms PQZcash.Hinoki.Composition.Opening.ncard_roundSet_le
assert_axioms PQZcash.Hinoki.Composition.Opening.roundAccept_iff
assert_axioms PQZcash.Hinoki.Composition.Opening.ncard_roundAccept_le
assert_axioms PQZcash.Hinoki.Composition.Opening.workWay_le
assert_axioms PQZcash.Hinoki.Composition.Opening.blockWay_le
assert_axioms PQZcash.Hinoki.Composition.Opening.Worked.mono
assert_axioms PQZcash.Hinoki.Composition.Opening.Sampled.mono
assert_axioms PQZcash.Hinoki.Composition.Opening.workWay_bad
assert_axioms PQZcash.Hinoki.Composition.Opening.blockWay_bad

-- The steps of the opening's exchange, one by one
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Walk.lean`): what a proof of work, a
-- block of samples and the reading of messages do to the transcript and which queries they
-- ask, and that every step grows the transcript by entries shorter than `2 ^ 64` bytes.
assert_axioms PQZcash.Hinoki.Composition.Opening.Stepped.of_result
assert_axioms PQZcash.Hinoki.Composition.Opening.Stepped.bind
assert_axioms PQZcash.Hinoki.Composition.Opening.result_set
assert_axioms PQZcash.Hinoki.Composition.Opening.result_modify
assert_axioms PQZcash.Hinoki.Composition.Opening.Grown.of_eq
assert_axioms PQZcash.Hinoki.Composition.Opening.Grown.trans
assert_axioms PQZcash.Hinoki.Composition.Opening.Grown.valid
assert_axioms PQZcash.Hinoki.Composition.Opening.Grown.context
assert_axioms PQZcash.Hinoki.Composition.Opening.Grown.history
assert_axioms PQZcash.Hinoki.Composition.Opening.afterBlock_eq
assert_axioms PQZcash.Hinoki.Composition.Opening.result_points
assert_axioms PQZcash.Hinoki.Composition.Opening.asked_points
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_points
assert_axioms PQZcash.Hinoki.Composition.Opening.sampled_of_stepped
assert_axioms PQZcash.Hinoki.Composition.Opening.walk_work
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_work
assert_axioms PQZcash.Hinoki.Composition.Opening.worked_of_stepped
assert_axioms PQZcash.Hinoki.Composition.Opening.walk_pieces
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_pieces
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_fields
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_hashes
assert_axioms PQZcash.Hinoki.Composition.Opening.startsBlock_of_hashes
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_fold
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_folds

-- The state that a round's block is sampled from
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Rounds.lean`): an accepted exchange
-- runs from station to station, and for the first batch, the challenge and the batch of a
-- fold and the batch between the levels the run asked for the proof of work and the block
-- from the round's station, and the block is the round's challenge. `Reads`, that the transcript at
-- a station fixes what came before the round, is a hypothesis of the ties, which
-- `Opening.reads_parse` proves for every round.
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_positions
assert_axioms PQZcash.Hinoki.Composition.Opening.grown_queries
assert_axioms PQZcash.Hinoki.Composition.Opening.length_blockOf
assert_axioms PQZcash.Hinoki.Composition.Opening.ran_of_exchange
assert_axioms PQZcash.Hinoki.Composition.Opening.Ran.grown
assert_axioms PQZcash.Hinoki.Composition.Opening.toList_digestOf
assert_axioms PQZcash.Hinoki.Composition.Opening.Ran.history_rooted
assert_axioms PQZcash.Hinoki.Composition.Opening.Ran.grown_rooted
assert_axioms PQZcash.Hinoki.Composition.Opening.worked_of_fold
assert_axioms PQZcash.Hinoki.Composition.Opening.worked_of_folds
assert_axioms PQZcash.Hinoki.Composition.Opening.index_lt_of_mem_rounds
assert_axioms PQZcash.Hinoki.Composition.Opening.worked_of_ran
assert_axioms PQZcash.Hinoki.Composition.Opening.sampled_pin

-- The ties of the opening's rounds
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Ties.lean`): a round behind a proof
-- of work, or the points that bind the second level, in its set makes the log of any
-- computation that asks the exchange's queries bad in the round's class, or gives a pair
-- event of a proof of work. The ties take `Reads` for the round, `SecondRootAt` for the place
-- of the second root, and the set of the round at the log before each query that touches the
-- opening's transcript.
assert_axioms PQZcash.Hinoki.Composition.Opening.length_le_of_mem_header
assert_axioms PQZcash.Hinoki.Composition.Opening.valid_header
assert_axioms PQZcash.Hinoki.Composition.Opening.touches_of_inBlock
assert_axioms PQZcash.Hinoki.Composition.Opening.touches_of_touchesWork
assert_axioms PQZcash.Hinoki.Composition.Opening.tiedWay_of_behindWork
assert_axioms PQZcash.Hinoki.Composition.Opening.tiedWay_pin
assert_axioms PQZcash.Hinoki.Composition.Opening.term_tiedWay
assert_axioms PQZcash.Hinoki.Composition.Opening.length_pos_of_behindWork
assert_axioms PQZcash.Hinoki.Composition.Opening.history_header
assert_axioms PQZcash.Hinoki.Composition.Opening.station_of_header
assert_axioms PQZcash.Hinoki.Composition.Opening.holdsSecond_of_touchesWork
assert_axioms PQZcash.Hinoki.Composition.Opening.holdsSecond_of_inBlock
assert_axioms PQZcash.Hinoki.Composition.Opening.tied_bad
assert_axioms PQZcash.Hinoki.Composition.Opening.pin_bad

-- The tie of the binding points
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Binding.lean`): they are a block of
-- two elements from the transcript of the witness binding, whose state fixes the root, and
-- their class has the term of the round `binding`, for a key's policy with
-- `Beep.RoundByRound`, whose zero evader bounds the set.
assert_axioms PQZcash.Hinoki.Composition.Opening.valid_bindingState
assert_axioms PQZcash.Hinoki.Composition.Opening.startsBlock_bindingState
assert_axioms PQZcash.Hinoki.Composition.Opening.root_eq_of_bindingState
assert_axioms PQZcash.Hinoki.Composition.Opening.queries_samplePoints
assert_axioms PQZcash.Hinoki.Composition.Opening.points_samplePoints
assert_axioms PQZcash.Hinoki.Composition.Opening.bindingAccept_iff
assert_axioms PQZcash.Hinoki.Composition.Opening.ncard_bindingAccept_le
assert_axioms PQZcash.Hinoki.Composition.Opening.bindingWay_le
assert_axioms PQZcash.Hinoki.Composition.Opening.binding_bad

-- The opening, for the log of a run
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening.lean`). When the opening accepts,
-- the packed claim holds of the message that the log of a computation gives the proof, or
-- the log is bad in the class of the binding points, of a round that has a tie or of the
-- points of a fold, or it has an event of two queries. Four hypotheses are named there:
-- `Beep.RoundByRound`, `Reads` for every round, `SecondRootAt` for the place of the second root,
-- and `PointsFirst` for the log. Each is proved in a file of its own
-- (`Beep.Analysis.roundByRound_of_policy?`, `Opening.reads_parse`, `Opening.secondRootAt`,
-- `Opening.pointsFirst_logOf`). One way of going wrong stays as it is there: the positions of a
-- level's queries in their set, which `Opening.untiedTies` ties to the log.
assert_axioms PQZcash.Hinoki.Composition.Opening.tiedWay_le
assert_axioms PQZcash.Hinoki.Composition.Opening.word_eq_or_unstable
assert_axioms PQZcash.Hinoki.Composition.Opening.pairBad_leaf
assert_axioms PQZcash.Hinoki.Composition.Opening.pairBad_node
assert_axioms PQZcash.Hinoki.Composition.Opening.pairBad_left
assert_axioms PQZcash.Hinoki.Composition.Opening.pairBad_right
assert_axioms PQZcash.Hinoki.Composition.Opening.pairBad_of_unstable
assert_axioms PQZcash.Hinoki.Composition.Opening.pairBad_of_unstable_own
assert_axioms PQZcash.Hinoki.Composition.Opening.pairBad_of_broken
assert_axioms PQZcash.Hinoki.Composition.Opening.commitment_of_hasHeader
assert_axioms PQZcash.Hinoki.Composition.Opening.holds_of_touches
assert_axioms PQZcash.Hinoki.Composition.Opening.holds_of_inBlock_binding
assert_axioms PQZcash.Hinoki.Composition.Opening.root_before
assert_axioms PQZcash.Hinoki.Composition.Opening.opening_or_bad

-- The ties of the opening, as the verifier's theorem takes them
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Stage.lean`): the `StageTies` of the
-- opening, with a class and its term for each round and one event for the opening's roots.
-- It is built from hypotheses that are named and not proved there: `Beep.RoundByRound`,
-- `Reads`, `SecondRootAt`, `PointsFirst` for the game that asks for the binding points first,
-- two conditions on the policy's numbers, and `UntiedTies` for the positions of a level's
-- queries. All are proved in other files: `UntiedTies` in those of the last section of this
-- file, and the others in those of the section on what the opening's ties took.
assert_axioms PQZcash.Hinoki.Composition.Opening.terms_opening
assert_axioms PQZcash.Hinoki.Composition.Opening.queries_mem_rounds
assert_axioms PQZcash.Hinoki.Composition.Opening.wayOf_of_hasTie
assert_axioms PQZcash.Hinoki.Composition.Opening.openingTies

/-! ## Composition: the reading of the fifth stage (`Soundness/Composition/Verifier/Bitz/`) -/

-- A context that is used before it is sampled (`Context.lean`): an answer of the transcript
-- oracle starts with 32 bytes that an earlier query holds as its first message. Its chance is
-- at most that of two answers that agree.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.contextIn_encode
assert_axioms PQZcash.Hinoki.Composition.BitzTie.contextIn_sampleQuery
assert_axioms PQZcash.Hinoki.Composition.BitzTie.contextIn_digestQuery
assert_axioms PQZcash.Hinoki.Composition.BitzTie.halfGuess_prob_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.contextGuess_prob_le
assert_axioms PQZcash.Hinoki.Composition.BitzTie.contextGuess_le

-- The inputs of the fifth stage, read from the log (`Inputs.lean`): the circuit transcript
-- fixes the claim, the terminal and the announced columns that the third and the fourth stage
-- left, and the reading takes them for the circuit state that the log has the sample of the
-- reduction's context from. It is right unless two answers of the log agree in 32 bytes.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.Leaves.unique
assert_computable PQZcash.Hinoki.Composition.BitzTie.inputsOfCircuit +choice
assert_axioms PQZcash.Hinoki.Composition.BitzTie.inputsOfCircuit_eq
assert_axioms PQZcash.Hinoki.Composition.BitzTie.circuit_of_run
assert_axioms PQZcash.Hinoki.Composition.BitzTie.circuitAt_eq
assert_computable PQZcash.Hinoki.Composition.BitzTie.inputsAt +choice
assert_axioms PQZcash.Hinoki.Composition.BitzTie.inputsAt_eq

-- The reading of the fifth stage is right (`Reads.lean`). Cut the log of the game that asks
-- for the binding points first anywhere after a sample from a valid state that holds the
-- proof's commitment: the message of the log before the cut is the message of the whole log,
-- or one of the eight events holds. For the stages of an accepted run, the sample of the
-- reduction's context is before any cut whose query, or a query before it, holds that context,
-- or the context was used before it was sampled. So `BitzReads` holds of `bitzReading`, and
-- `bitzStageTies` fills the fifth stage's `StageTies` for a key whose domain is shorter than
-- `2 ^ 64` bytes, with no hypothesis about the reading.
assert_axioms PQZcash.Hinoki.Composition.BitzTie.message_of_sample_before
assert_axioms PQZcash.Hinoki.Composition.StageModel.Stable.sample
assert_axioms PQZcash.Hinoki.Composition.Stages.Run.checked
assert_axioms PQZcash.Hinoki.Composition.BitzTie.context_of_bitzReduction
assert_axioms PQZcash.Hinoki.Composition.BitzTie.state_of_prefix
assert_axioms PQZcash.Hinoki.Composition.BitzTie.header_cons
assert_axioms PQZcash.Hinoki.Composition.BitzTie.not_circuit
assert_axioms PQZcash.Hinoki.Composition.BitzTie.reading_at_cut
assert_axioms PQZcash.Hinoki.Composition.BitzTie.history_cons_of_prefix
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzReads
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzStageTies

/-! ## What the sixth stage's ties took (`Hinoki/Soundness/Composition/Verifier/RingSwitch/`) -/

-- The state that a block is sampled from fixes its set, for each of the nine families of the
-- sixth stage, with no hypothesis. Every step of the stage adds a number of entries to the
-- history that is the same for every run, and the entries spell what the step returns. So two
-- runs of a lead that leave one transcript added the same entries, and returned the same. The
-- weights of the bound bits are not spelled, and nothing that a set takes of a lead needs them.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_gatesBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_productBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_tauBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_joinBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_fourBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_betaBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_roundBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_deltaBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_etaBlocks
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_ofWork
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fixed_ofPlain
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.data_eq_of_spelled
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spelled.bind
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spelled.bind_adds
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spelled_challenge
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spelled_binaryExchange
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spelled_firstLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.adds_bindingStep

-- The transcript that the sixth stage starts with is valid, for the stages of an accepted run:
-- the key's decoder returns a proof whose BitZ reduction stream fits in four bytes. And the
-- proof of work of the point that batches the gates has 64 bits at most: a circuit that
-- `Circuit.read?` returns has fewer than `2 ^ 64` gates, a word of its own bytes.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.valid_start_of_run
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.valid_start
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.work_of_ringSwitchSetup?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.gates_lt_of_read?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.wordAt_lt

-- The reading of the committed message, where a block of the sixth stage is first touched, in
-- the game that asks for the binding points first: it is the message of the run, or one of the
-- eight events of two queries happened. A block is first touched by one of its samples, or by
-- the query of its proof of work for a digest that the log has, and the game asks for the
-- binding points before that digest. An unstable extraction is one of the events at any cut
-- that a query which holds the root is before.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.reads_message
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.message_or_pair_of_touchesWork
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.message_or_pair_of_inBlock
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.events_of_unstable_of_held
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.holdsProof_of_start

-- The reading of the claim of the BitZ reduction, for the log before a query and a state of
-- the sixth stage's transcript: the fifth stage's exchange, run again from the start that the
-- state holds against the oracles. It is the claim of the run where a block of the sixth stage
-- is first touched, or one of the eight events of two queries happened, or a context was used
-- before it was sampled. It takes no hypothesis about the order of the queries.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.reads_claim
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.reductionStart_eq
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.history_of_start
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.reductionStart

-- The reading of the sixth stage, from its three parts: the message, the claim of the BitZ
-- reduction and the weights of the bound bits. It is right where a block is first touched
-- from a state after the weights of an accepted stage, or an event happened.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.reads_sixthReading
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.kept_batched
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.kept_weighed

/-! ## What the opening's ties took as hypotheses (`…/Composition/Verifier/Opening/`) -/

-- The numbers of a key's policy that the opening's ties ask for
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Policy.lean`): every round's proof
-- of work has 64 bits at most, and there is a point that binds the second level. The kernel
-- computes the work at every combination of the parameters that key generation takes.
assert_computable PQZcash.Hinoki.Composition.Opening.worksOf
assert_axioms PQZcash.Hinoki.Composition.Opening.works_first_le
assert_axioms PQZcash.Hinoki.Composition.Opening.works_second_le
assert_axioms PQZcash.Hinoki.Composition.Opening.ranges_of_new?
assert_axioms PQZcash.Hinoki.Composition.Opening.new?_of_policy?
assert_axioms PQZcash.Hinoki.Composition.Opening.work_le_of_policy?
assert_axioms PQZcash.Hinoki.Composition.Opening.pin_pos_of_policy?

-- The frame of the opening's exchange
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Recorded.lean`): a proof of work and
-- the reading of messages leave the levels, the checks and the refusal as they were, and a
-- block of samples adds as many entries as it has samples.
assert_axioms PQZcash.Hinoki.Composition.Opening.agree_of_kept
assert_axioms PQZcash.Hinoki.Composition.Opening.kept_work
assert_axioms PQZcash.Hinoki.Composition.Opening.afterBlock_entries
assert_axioms PQZcash.Hinoki.Composition.Opening.kept_pieces

-- The binding points come first, in the game that asks for them
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Points.lean`): `PointsFirst` of the
-- log of `pointsFirst key A`, for every claim, at a cut at a sample and at a cut at the work
-- for a digest that the log has.
assert_axioms PQZcash.Hinoki.Composition.Opening.pointsFirst_logOf

-- The positions of a level's queries
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Level.lean`): the sampling stops when
-- it has enough positions, and the queries run the proof of work and then the positions.
assert_axioms PQZcash.Hinoki.Composition.Opening.positions_of_le
assert_axioms PQZcash.Hinoki.Composition.Opening.result_positions_zero
assert_axioms PQZcash.Hinoki.Composition.Opening.result_positions_succ
assert_axioms PQZcash.Hinoki.Composition.Opening.queries_eq

-- The points of a fold, as the tail of the block of the batch before them
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/FoldPoints.lean`). Nothing is
-- absorbed between a batch and the points of the fold after it, so the class is one of the
-- whole block, counted from the state after the batch's proof of work, with no work in its
-- term: each batch has `Round.setSize` points at most, and the quotient is the round's error.
-- The points of a fold in their set make the log of any computation that asks the exchange's
-- queries bad in the class.
assert_axioms PQZcash.Hinoki.Composition.Opening.afterBlock_eq_sampledWith
assert_axioms PQZcash.Hinoki.Composition.Opening.blockOf_add
assert_axioms PQZcash.Hinoki.Composition.Opening.blockQueries_add
assert_axioms PQZcash.Hinoki.Composition.Opening.ncard_tailAccept_le
assert_axioms PQZcash.Hinoki.Composition.Opening.tailWay_le
assert_axioms PQZcash.Hinoki.Composition.Opening.fold_ends
assert_axioms PQZcash.Hinoki.Composition.Opening.points_of_folds
assert_axioms PQZcash.Hinoki.Composition.Opening.behindWork_batchBefore
assert_axioms PQZcash.Hinoki.Composition.Opening.tail_of_ran
assert_axioms PQZcash.Hinoki.Composition.Opening.pointsWay_le
assert_axioms PQZcash.Hinoki.Composition.Opening.foldPoints_bad

-- The place of the opening's second root
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/SecondRoot.lean`): each step of the
-- exchange adds a number of bytes to the transcript that the policy fixes, so the transcript
-- holds `secondRootOffset - 9` bytes when it comes to the root of the second level. That is
-- `SecondRootAt`, for every policy. The count is of the Lean verifier's `Transcript.encode`.
assert_computable PQZcash.Hinoki.Composition.Opening.secondRootOffset
assert_axioms PQZcash.Hinoki.Composition.Opening.length_encode_append
assert_axioms PQZcash.Hinoki.Composition.Opening.length_encode_singleton
assert_axioms PQZcash.Hinoki.Composition.Opening.size_work
assert_axioms PQZcash.Hinoki.Composition.Opening.length_encode_afterBlock
assert_axioms PQZcash.Hinoki.Composition.Opening.size_points
assert_axioms PQZcash.Hinoki.Composition.Opening.size_pieces
assert_axioms PQZcash.Hinoki.Composition.Opening.size_fields
assert_axioms PQZcash.Hinoki.Composition.Opening.size_fold
assert_axioms PQZcash.Hinoki.Composition.Opening.size_folds
assert_axioms PQZcash.Hinoki.Composition.Opening.length_encode_header
assert_axioms PQZcash.Hinoki.Composition.Opening.secondRootAt

-- The ties of the opening, with what is proved taken out of their hypotheses
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Final.lean`): the `StageTies` of the
-- opening for a key's parts and an adversary, from `UntiedTies` alone. That is a class and a
-- tie for the positions of the queries of the two levels, which are sampled until enough are
-- distinct. The last section of this file has it, and the structure with no hypothesis.
assert_axioms PQZcash.Hinoki.Composition.Opening.openingTiesOf

/-! ## Composition: the verifier, with the ties of the five stages -/

-- The verifier's theorem with the ties that are built in the place of its hypotheses about
-- them (`PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`): every stage whole, so no
-- hypothesis is about a challenge. The test of primality, the conditions on the key and the
-- bound on the queries are its hypotheses. The fifth stage, the sixth and the opening add one
-- event of two queries each to the eight of `pairs`.
assert_axioms PQZcash.Hinoki.Composition.length_extra_bitzStageTies
assert_axioms PQZcash.Hinoki.Composition.length_extra_sixthTies
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_tied_prob_le

/-! ## A concrete bound -/

-- The sum of the terms as a quotient of natural numbers
-- (`PQZcash/Hinoki/Soundness/Bound/Quotient.lean`): the errors of the terms of a list of
-- classes, added one fraction at a time with none reduced, so that comparing the sum with
-- `a / 2 ^ k` is an inequality of natural numbers. It also has the bound of a Pallas
-- challenge's term and of a pair event for a bound on the queries. Nothing there is about a
-- key.
assert_axioms PQZcash.Hinoki.Composition.Class.mem_terms
assert_computable PQZcash.Hinoki.Composition.Term.denominator
assert_axioms PQZcash.Hinoki.Composition.Term.denominator_ne_zero
assert_axioms PQZcash.Hinoki.Composition.Term.error_le
assert_axioms PQZcash.Hinoki.Composition.Term.error_eq
assert_axioms PQZcash.Hinoki.Composition.Term.error_pallas_le
assert_computable PQZcash.Hinoki.Composition.Class.quotient
assert_axioms PQZcash.Hinoki.Composition.Class.quotient_ne_zero
assert_axioms PQZcash.Hinoki.Composition.Class.sum_error_eq_quotient
assert_computable PQZcash.Hinoki.Composition.Class.sumError +choice
assert_axioms PQZcash.Hinoki.Composition.Class.sumError_append
assert_axioms PQZcash.Hinoki.Composition.Class.sumError_eq_quotient
assert_axioms PQZcash.Hinoki.Composition.Class.quotient_pos
assert_axioms PQZcash.Hinoki.Composition.Class.sumError_le
assert_axioms PQZcash.Hinoki.Composition.Class.sumError_lt
assert_axioms PQZcash.Hinoki.Composition.Class.lt_sumError
assert_axioms PQZcash.Hinoki.Composition.Class.sumError_eq
assert_axioms PQZcash.Hinoki.Composition.div_two_pow_add_le
assert_axioms PQZcash.Hinoki.Composition.le_div_two_pow_add
assert_computable PQZcash.Hinoki.Composition.Counts.binaryClasses
assert_axioms PQZcash.Hinoki.Composition.Counts.sum_error_terms
assert_axioms PQZcash.Hinoki.Composition.pairError_le

-- The counts of the Recovery key, and the sum of the errors of their terms
-- (`PQZcash/Hinoki/Soundness/Bound/Recovery.lean`): 51 classes of 474 challenges and blocks,
-- whose errors sum to between `217 / 2 ^ 128` and `218 / 2 ^ 128`, so to `1 / 2 ^ 120` at most
-- and to more than `1 / 2 ^ 121`, with the sum of each stage and the largest term. The kernel
-- checks the numbers. The counts are explicit numbers, and the test key has none.
-- `Recovery.hasCounts` (`PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean`, which has no proof)
-- is a program that compares a key with the same numbers, as plain values, and a key that
-- passes has the counts. That a key passes is a run of the program, and not a theorem: the
-- key check (`PQZcash/Hinoki/Fixtures/KeyCheck.lean`) runs it on the Recovery key.
assert_axioms PQZcash.Hinoki.Composition.Counts.ofKey?_eq_some
assert_computable PQZcash.Hinoki.Composition.Recovery.policy
assert_axioms PQZcash.Hinoki.Composition.Recovery.ofFrame?_eq
assert_computable PQZcash.Hinoki.Composition.Recovery.counts
assert_axioms PQZcash.Hinoki.Composition.Recovery.ofKey?_eq
assert_computable PQZcash.Hinoki.Composition.Recovery.hasCounts
assert_axioms PQZcash.Hinoki.Composition.Recovery.ofKey?_eq_of_hasCounts
assert_axioms PQZcash.Hinoki.Composition.Recovery.terms_eq_of_arity
assert_axioms PQZcash.Hinoki.Composition.Recovery.numbers
assert_axioms PQZcash.Hinoki.Composition.Recovery.length_classes
assert_axioms PQZcash.Hinoki.Composition.Recovery.stages
assert_axioms PQZcash.Hinoki.Composition.Recovery.proper_classes
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_error_between
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_error_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.lt_sum_error
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_pallas
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_bitSumcheck
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_bitz
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_binary
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_ringSwitch
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_opening
assert_axioms PQZcash.Hinoki.Composition.Recovery.error_le_of_mem
assert_axioms PQZcash.Hinoki.Composition.Recovery.largest_mem

-- The opening at the Recovery key's policy
-- (`PQZcash/Hinoki/Soundness/Bound/Opening.lean`): which rounds have the list bounds of the
-- Johnson analysis in their sets, 4,780 and 430, and the term of each round. For every policy
-- the work of a batch and of a fold's challenge covers its set, so the term is `1 / 2 ^ 128` at
-- most. At the Recovery key the largest term of a round is `62237 / 2 ^ 144`, and with no proof
-- of work the errors of the rounds would sum to between `1 / 2 ^ 109` and `1 / 2 ^ 108`. That the
-- sets of the rounds are no larger is `Beep.RoundByRound`, which is proved for every policy of a
-- key (`Beep.Analysis.roundByRound_of_policy?`).
assert_computable PQZcash.Hinoki.Composition.roundTerm
assert_axioms PQZcash.Hinoki.Composition.tier_security_eq
assert_axioms PQZcash.Hinoki.Composition.error_le_of_le_two_pow
assert_axioms PQZcash.Hinoki.Composition.error_challenge_le
assert_axioms PQZcash.Hinoki.Composition.error_batch_le
assert_axioms PQZcash.Hinoki.Composition.error_foldBatch_le
assert_axioms PQZcash.Hinoki.Composition.error_join_le
assert_computable PQZcash.Hinoki.Composition.openingUnworked
assert_axioms PQZcash.Hinoki.Composition.totalError_eq
assert_axioms PQZcash.Hinoki.Composition.Recovery.thresholds
assert_axioms PQZcash.Hinoki.Composition.Recovery.listDecodable_first
assert_axioms PQZcash.Hinoki.Composition.Recovery.listDecodable_second
assert_axioms PQZcash.Hinoki.Composition.Recovery.rounds_eq
assert_axioms PQZcash.Hinoki.Composition.Recovery.round_errors
assert_axioms PQZcash.Hinoki.Composition.Recovery.error_batches
assert_axioms PQZcash.Hinoki.Composition.Recovery.error_challenges
assert_axioms PQZcash.Hinoki.Composition.Recovery.round_error_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.totalError_between

-- The bound (`PQZcash/Hinoki/Soundness/Bound.lean`): the composition's formula at the Recovery
-- key's counts. The formula charges each unit of the budget with the sum of the terms, so
-- `1 / 2 ^ 120` is the error for one unit: for every budget up to `2 ^ 120` the formula is at
-- most `budget / 2 ^ 120`, with any number of pair events up to `2 ^ 10`. With a budget of at
-- most `2 ^ q`, for `q` up to 120, it is at most `1 / 2 ^ (120 - q)`: `1 / 2 ^ 56` with a
-- budget of `2 ^ 64`, and `1 / 2 ^ 40` with `2 ^ 80`. The budget is not the number of queries:
-- the verifier's counts a query to the transcript oracle three times. With at most `2 ^ q`
-- queries, for `q` up to 121, and a budget of at most three times the queries, the verifier's
-- error (`Counts.error`, in which a query counts for one of the fourth, the fifth and the sixth
-- stage, and in the fifth for one round, one join or the last block of the product tree) is
-- at most `1 / 2 ^ (121 - q)`. The same holds of every key whose counts are these.
-- These are values of the formula.
assert_axioms PQZcash.Hinoki.Composition.bound_one_div_two_pow
assert_axioms PQZcash.Hinoki.Composition.Recovery.query_error_bound_of_pairs
assert_axioms PQZcash.Hinoki.Composition.Recovery.level_error_bound_of_pairs
assert_axioms PQZcash.Hinoki.Composition.Recovery.queries_error_bound_of_pairs
assert_axioms PQZcash.Hinoki.Composition.Recovery.lt_epsilon
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_error_between_largest
assert_axioms PQZcash.Hinoki.Composition.Recovery.terms_eq

-- The verifier's error at the Recovery key's numbers
-- (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`): the verifier's theorem with the ties of
-- the five stages, and the level of the formula. For a key that passes the comparison with the
-- numbers and a budget of at most `2 ^ bits`, for `bits` up to 120, the verifier accepts a
-- statement that holds of no message with probability at most `1 / 2 ^ (120 - bits)`. The
-- budget is the number of queries with each query to the transcript counted three times. The
-- level for a query is 121: with at most `2 ^ bits` queries in all, for `bits` up to 121,
-- the probability is at most `1 / 2 ^ (121 - bits)`
-- (`verify_soundness_prob_le_of_queries`). The hypotheses are those of
-- `verify_soundness_tied_prob_le` and the comparison: none is about a challenge.
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_prob_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_prob_le_of_queries

/-! ## The completeness of the opening's claim (`PQZcash/Hinoki/Beep/Complete.lean`) -/

-- An honest prover's messages of the claim's exchange, for a message and any challenges: the
-- coefficients and the evaluations of each fold, the evaluations that bind the second level's
-- message, the queried rows of the first commitment, and the final message. They are computed.
-- They pass the final test (`Folded.opens`) if the packed claim holds of the message and the
-- claim's binding values are the message's evaluations at the binding points, for a policy
-- whose folds leave a message, a message and weights of the committed message's length, and an
-- exchange with the policy's numbers of folds. This is the final test alone: nothing of the
-- transcript, the proofs of work, the Merkle checks or the stream, and no stage but the
-- seventh.
assert_computable PQZcash.Hinoki.Beep.Folded.honest
assert_axioms PQZcash.Hinoki.Beep.foldl_claim_honestFolds
assert_axioms PQZcash.Hinoki.Beep.dot_codeRow_eqTable
assert_axioms PQZcash.Hinoki.Beep.Folded.opens_honest
assert_axioms PQZcash.Hinoki.Beep.Folded.opensOf_honest
-- The queried rows of an honest prover are rows of the codeword of its message, in the code
-- that the soundness analysis is about. They are computed with the verifier's basis, which has
-- the weights of a basis of the rows' own number of coordinates, as the Rust's commitment
-- makes.
assert_axioms PQZcash.Hinoki.Beep.Folded.opensWord_honest
assert_axioms PQZcash.Hinoki.Beep.NovelBasis.weights_new_of_le
assert_axioms PQZcash.Hinoki.Beep.codeRow_new_of_le

-- The conditions can be met. The policy of a key has folds that leave a message, and the
-- weights that the opening extends have the length, so for a key the theorem takes a message
-- of which the packed claim holds and an exchange with the policy's numbers of folds. Any two
-- field elements are the binding values of a header. The messages of the small case of
-- `PQZcash/Hinoki/Beep/Claim.lean` are an honest prover's, so its final test passes for every
-- message of the case.
assert_axioms PQZcash.Hinoki.Beep.Policy.lanesLog_add_le_of_ofFrame?
assert_axioms PQZcash.Hinoki.Key.lanesLog_add_le_of_policy?
assert_axioms PQZcash.Hinoki.Key.opensOf_honest
assert_axioms PQZcash.Hinoki.Beep.bindingClaims_bindingBytes
assert_axioms PQZcash.Hinoki.Beep.caseHonest_folded
assert_axioms PQZcash.Hinoki.Beep.Case.opens_caseHonest

/-! ## The positions of a level's queries (`…/Composition/Positions.lean`, `…/Opening/`) -/

-- A test behind a proof of work (`PQZcash/Hinoki/Soundness/Composition/WorkTest.lean`): the
-- product of `Work.lean`, for any test whose queries are samples from the state after the
-- nonce, in place of the test of a block. A computation ends with a passed work and a test
-- that passes behind it with probability at most `2 ^ -bits` times the chance of the test
-- against fresh answers for each of its queries, unless two digests agree in their first 32
-- bytes. A run that asks the work and the queries of the test gives the event, unless a work
-- was asked before its digest came out. The chance of a test is a hypothesis there.
assert_computable PQZcash.Hinoki.Composition.workThen
assert_axioms PQZcash.Hinoki.Composition.chance_workThenTail_le
assert_axioms PQZcash.Hinoki.Composition.chance_workThen_le
assert_axioms PQZcash.Hinoki.Composition.runTables_workThen
assert_axioms PQZcash.Hinoki.Composition.mem_queries_workThen
assert_axioms PQZcash.Hinoki.Composition.workTestHit_prob_le
assert_axioms PQZcash.Hinoki.Composition.workTestHit_logFrom

-- The positions of a level's queries (`PQZcash/Hinoki/Soundness/Composition/Positions.lean`):
-- the verifier samples positions until enough are distinct, a number of samples that the
-- answers decide, and the test is that sampling. Against fresh answers it finds `count`
-- distinct positions that are all in a set of `a` positions at most with probability at most
-- `a.descFactorial count / modulus.descFactorial count`, for a modulus that divides `2 ^ 128`
-- and whatever the bound on the samples. `Way.ofWorkPositions` is the class behind a proof of
-- work, with that term and the work. That a run of the verifier is the test is not proved
-- there.
assert_computable PQZcash.Hinoki.Composition.positionOf
assert_axioms PQZcash.Hinoki.Composition.positionOf_eq
assert_axioms PQZcash.Hinoki.Composition.positionOf_lt
assert_axioms PQZcash.Hinoki.Composition.uniform_positionOf_le
assert_computable PQZcash.Hinoki.Composition.positionsTest
assert_axioms PQZcash.Hinoki.Composition.positionsTest_of_le
assert_axioms PQZcash.Hinoki.Composition.positionsTest_zero_of_lt
assert_axioms PQZcash.Hinoki.Composition.positionsTest_succ_of_lt
assert_axioms PQZcash.Hinoki.Composition.inBlock_of_reaches_positionsTest
assert_axioms PQZcash.Hinoki.Composition.runTables_positionsTest_of_lt
assert_axioms PQZcash.Hinoki.Composition.chance_positionsTest_fresh
assert_axioms PQZcash.Hinoki.Composition.descFactorial_succ_eq
assert_axioms PQZcash.Hinoki.Composition.positionsWeight_of_subset
assert_axioms PQZcash.Hinoki.Composition.positionsWeight_of_not
assert_axioms PQZcash.Hinoki.Composition.sampleWeight_of_mem
assert_axioms PQZcash.Hinoki.Composition.sampleWeight_of_notMem
assert_axioms PQZcash.Hinoki.Composition.sum_sampleWeight_le
assert_axioms PQZcash.Hinoki.Composition.chance_mul_le_sampleWeight
assert_axioms PQZcash.Hinoki.Composition.chance_positionsTest_mul_le
assert_axioms PQZcash.Hinoki.Composition.chance_positionsTest_le
assert_axioms PQZcash.Hinoki.Composition.Way.ofWorkPositions_le

-- The class and the tie of the positions of a level's queries
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Positions.lean`): the class has the
-- term of the round `queries` in `Counts.opening`, with the work of the queries, and its
-- chance is at most the number of queries times that term. An accepted exchange ran the test
-- from each level's station, so positions that are in their set at every cut make the log bad
-- in the class, or give a work that was asked before its digest, or two digests that agree in
-- their first 32 bytes. For this `Ran` has the run of the second level's queries, in
-- `Rounds.lean` (`Stepped.of_ite`, in `Walk.lean`), and the number of positions of each level
-- of a key's policy divides `2 ^ 128` (`positions_dvd_of_policy?`, in `Policy.lean`). The tie
-- takes `Reads`, `SecondRootAt` and the set at each cut as hypotheses.
assert_axioms PQZcash.Hinoki.Composition.Opening.Stepped.of_ite
assert_axioms PQZcash.Hinoki.Composition.Opening.positions_dvd_of_policy?
assert_axioms PQZcash.Hinoki.Composition.Opening.card_positionsSet_le
assert_axioms PQZcash.Hinoki.Composition.Opening.queriesAccept_iff
assert_axioms PQZcash.Hinoki.Composition.Opening.queriesWay_le
assert_axioms PQZcash.Hinoki.Composition.Opening.asked_positions_succ
assert_axioms PQZcash.Hinoki.Composition.Opening.positionsTest_of_positions
assert_axioms PQZcash.Hinoki.Composition.Opening.Positioned.mono
assert_axioms PQZcash.Hinoki.Composition.Opening.map_position_openedRows
assert_axioms PQZcash.Hinoki.Composition.Opening.positioned_of_queries
assert_axioms PQZcash.Hinoki.Composition.Opening.queried_of_ran
assert_axioms PQZcash.Hinoki.Composition.Opening.queriesWay_bad
assert_axioms PQZcash.Hinoki.Composition.Opening.queries_bad

-- The tie of the positions for the game, and the opening's ties with no hypothesis
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Untied.lean` and `Final.lean`):
-- `untiedTies` is the `UntiedTies` of a key's parts and an adversary, with the round's term
-- and its proof of work, and `openingStageTies` is the `StageTies` of the opening from it.
-- That one adds one event of two queries to the eight of `pairEvents`, the one that
-- `openingTies` adds: the class of the positions adds none. The verifier's theorems of
-- `Tied.lean` and `Bound/Verifier.lean` take `openingStageTies`.
assert_axioms PQZcash.Hinoki.Composition.Opening.untied_bad
assert_computable PQZcash.Hinoki.Composition.Opening.untiedTies +choice
assert_axioms PQZcash.Hinoki.Composition.Opening.openingStageTies
assert_axioms PQZcash.Hinoki.Composition.Opening.length_extra_openingStageTies

/-! ## Readings that ask the oracles (`Oracle/Preamble.lean`, `…/Composition/Preamble.lean`) -/

-- A test that asks first. A computation that is followed by a test has the chance of the test,
-- if the test has it at every log that the computation's queries extend. A computation cut at
-- the first query outside a set reaches only queries of the set, and is the computation itself
-- against oracles for which it stays in the set.
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_bind_le
assert_axioms PQZcash.Oracle.MultiOracleComp.reaches_bind
assert_axioms PQZcash.Oracle.MultiOracleComp.of_reaches_only
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_only
assert_axioms PQZcash.Oracle.MultiOracleComp.queries_only

-- Classes of blocks whose test asks the oracles before it samples the block, with and without
-- a proof of work. The class charges a query of a block whose state has a set that is not
-- empty its term, if the queries asked first are none of the block and the sets are thin for
-- every answer: so a query of the one stage whose states have sets, and no other. A block in
-- the set for what the queries return makes the log of a run that asked them bad in the class,
-- or a work was asked before its digest.
assert_axioms PQZcash.Hinoki.Composition.askedHit_charged
assert_axioms PQZcash.Hinoki.Composition.askedWorkHit_charged
assert_axioms PQZcash.Hinoki.Composition.Way.ofAskedBlocks_stage
assert_axioms PQZcash.Hinoki.Composition.Way.ofAskedWorkBlocks_stage
assert_axioms PQZcash.Hinoki.Composition.askedHit_logFrom
assert_axioms PQZcash.Hinoki.Composition.askedWorkHit_logFrom
assert_axioms PQZcash.Hinoki.Composition.chance_askedTest_le
assert_axioms PQZcash.Hinoki.Composition.chance_workGate_le
assert_axioms PQZcash.Hinoki.Composition.runTables_askedTest
assert_axioms PQZcash.Hinoki.Composition.queries_askedTest
assert_axioms PQZcash.Hinoki.Composition.runTables_workGate
assert_axioms PQZcash.Hinoki.Composition.mem_queries_workGate

-- The readings of the sixth stage are such computations (`…/Verifier/RingSwitch/`). The
-- exchange of the BitZ reduction asks only queries in the context of its transcript or in that
-- of the proofs of work, so the reading that runs it asks for no sample of a block of the ring
-- switch's transcript. Against the oracles of an accepted run it returns the run's claim, at a
-- log that has the circuit transcript's sample of the context, and that sample is before every
-- query that holds the context unless the context was used before it was sampled.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.stays_exchange
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.apart_claimAsk
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.answers_claimAsk
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.sample_before_cut
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.apart_sixthReading
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.contextGuess_le_pair
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.history_cons_of_start
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.not_inBlock_of_apartFrom
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Apart.pure
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Answers.pure
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Answers.bind
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.StaysAt.bind
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.StaysAt.lift_bind
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.stays_challenge
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.stays_fields
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.stays_prime

/-! ## The weights of the bound bits (`…/Verifier/RingSwitch/Expansion.lean`, `Weights.lean`) -/

-- A test with one decisive answer (`PQZcash/Oracle/Preamble.lean`). A test has a chance at a
-- log if it has it at every log that adds the answers to a list of queries. If the test asks
-- only queries of a list, and passes for at most a share of the answers to one of them that
-- the log does not have, whatever the other answers, its chance is at most that share.
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_le_of_last
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_le_of_asked
assert_axioms PQZcash.Oracle.MultiOracleComp.chance_le_of_fresh
assert_axioms PQZcash.Oracle.MultiOracleComp.patched_agrees
assert_axioms PQZcash.Oracle.MultiOracleComp.patched_cons
assert_axioms PQZcash.Oracle.MultiOracleComp.patched_singleton_self
assert_axioms PQZcash.Oracle.MultiOracleComp.patched_singleton_ne

-- The keyed expansion of a seed (`…/Verifier/RingSwitch/Expansion.lean`). Each weight is 16
-- bytes of an answer of the keyed oracle, and the answers that agree outside one such chunk
-- and put the weights on a hyperplane are one in `2 ^ 128`. So the weights of a seed that the
-- log has no query for are on a hyperplane with chance at most `1 / 2 ^ 128`.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.chance_weightsFrom_le
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.ncard_le_of_chunk
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightAt_patched
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.toList_weightsFrom
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.getD_weightsFrom
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.queries_weightsFrom
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.weightAt

-- The class of the weights of the bound bits (`…/Verifier/RingSwitch/Weights.lean`): a seed
-- that a valid state sampled, with no weight of it asked for before, whose weights are in a
-- set on a hyperplane. Its charge is `1 / 2 ^ 128` for the sample of a state whose set is not
-- empty, which is a state of the ring switch's transcript (`stage_weightsAccept`), and nothing
-- for another query. A run that sampled a seed
-- and asked for its weights has it, if the weights are in the set for the log before the
-- sample, or a weight of the seed was asked for before the seed was sampled, which is one of
-- the eight events of two queries.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsHit_charged
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsWay_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.stage_weightsAccept
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsHit_logFrom
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.runTables_weightsTest
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.queries_weightsTest
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.mem_seedStarts

-- The tie of the weights of the bound bits, for the sixth stage. The set of a state is the
-- hyperplane of the message that the log before gives it, with the target of the messages of
-- the sumcheck over the products, which the history of the state spells. Weights of an
-- accepted run on the hyperplane of the committed message make the log of the game bad in the
-- class, or one of the eight events happened. `weightsTies` is the `StageTies` of the class,
-- with no hypothesis and no added event.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsTies
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bad_of_weightsHit
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plane_weightsAccept
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsAccept_iff
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.message_or_pair_of_seed
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.of_bindingExchange
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.mem_asked_bindingStep
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spelled_seedLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.keeps_seedLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_seedLead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.seedLead

-- The reading of the weights of the bound bits: the weights that the keyed oracle gives the
-- seed at its place in the history of a state. It asks nothing of the transcript oracle, and
-- at every state after the weights of an accepted stage it returns the weights of the stage,
-- with queries of the stage.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.answers_weightsAsk
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.apart_weightsAsk
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.seedAt_eq
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.of_reaches_weightsFrom
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.seedAt
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.weightsAsk

/-! ## What reading a key from its bytes gives (`PQZcash/Hinoki/Soundness/KeyConditions/`) -/

-- Shapes that the reader of a compiled circuit refuses, because no compiled circuit of halo2
-- has them (`PQZcash/Hinoki/Relation/Bytes.lean`). Two of them are a product with fewer than
-- two forms, and a query of a point selection whose first equation is odd. So a compiled
-- circuit that `Relation.parse` returns has two forms at least in every product, and an even
-- first equation in every query (`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`).
assert_computable PQZcash.Hinoki.Relation.productsHaveTwoForms
assert_axioms PQZcash.Hinoki.Relation.of_read
assert_axioms PQZcash.Hinoki.Relation.two_le_length_forms_of_parse
assert_axioms PQZcash.Hinoki.Pallas.Lookup.evenEquations_of_parse

-- The degree of the gate sumcheck. `Relation.halo2GateDegree` is halo2's formula, line for
-- line: the greatest degree of a group, and 2 without a group. `Relation.gateDegree`, which
-- the verifier reads its rounds with, starts its maximum from 2. The two are equal where every
-- product has two forms at least, so for every compiled circuit that `Relation.parse` returns.
-- The groups themselves are compared with halo2's at the Recovery circuit, and not proved.
assert_computable PQZcash.Hinoki.Relation.halo2GateDegree
assert_axioms PQZcash.Hinoki.Relation.foldl_max_two
assert_axioms PQZcash.Hinoki.Relation.two_le_degree_of_mem_gateGroups
assert_axioms PQZcash.Hinoki.Relation.gateDegree_eq_halo2GateDegree
assert_axioms PQZcash.Hinoki.Relation.gateDegree_eq_of_parse

-- What reading a key from the bytes of a key file gives
-- (`PQZcash/Hinoki/Soundness/KeyConditions/Read.lean`): a domain shorter than `2 ^ 64` bytes,
-- whose length is read from 8 bytes, a compiled circuit that `Relation.parse` returned, so
-- with its indices in range, and the check of the conditions equal to the check of the slots.
-- That the bit sumcheck counts every bit of every slot is not given: no reader checks it.
assert_axioms PQZcash.Hinoki.Capture.foldr_digits_lt
assert_axioms PQZcash.Hinoki.Capture.readU64_lt
assert_axioms PQZcash.Hinoki.Capture.length_toList_loop
assert_axioms PQZcash.Hinoki.Capture.length_toList
assert_axioms PQZcash.Hinoki.Capture.KeyInput.size_domain_lt
assert_axioms PQZcash.Hinoki.Capture.KeyInput.of_key?
assert_axioms PQZcash.Hinoki.Capture.KeyFile.of_key
assert_axioms PQZcash.Hinoki.Capture.KeyFile.parse_of_key
assert_axioms PQZcash.Hinoki.Capture.KeyFile.length_domain_of_key
assert_axioms PQZcash.Hinoki.Capture.KeyFile.inRange_of_key
assert_axioms PQZcash.Hinoki.Capture.KeyFile.soundnessConditions_eq_of_key
assert_axioms PQZcash.Hinoki.Capture.KeyFile.gateDegree_of_key

-- The verifier's two theorems for a key that is read
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/ReadKey.lean` and
-- `PQZcash/Hinoki/Soundness/Bound/ReadKey.lean`): those of `Tied.lean` and of
-- `Bound/Verifier.lean` without the hypotheses on the domain and on the range of the indices,
-- and with the check of the slots in the place of the check of the three conditions. What they
-- take of the key is that it is read, that it derives its layouts, the check of the slots,
-- and, for the second, the comparison with the Recovery key's numbers.
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_read_prob_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_read_prob_le_of_check

-- The counts of the binary circuit, which `Relation.encode` does not write. The reader counts
-- them a second time, in the bytes of the section read alone, and refuses a compiled circuit
-- whose section is not what that gives (`PQZcash/Hinoki/Relation/Bytes.lean`). So the bytes of
-- a compiled circuit that is read, and of a key that is read, fix them.
assert_computable PQZcash.Hinoki.Relation.BinarySection.ofBytes
assert_computable PQZcash.Hinoki.Relation.binaryCounted
assert_axioms PQZcash.Hinoki.Relation.binary_of_parse
assert_axioms PQZcash.Hinoki.Capture.KeyFile.binary_of_key

-- The bytes fix a compiled circuit that `Relation.parse` returns. `Relation.encode` is not
-- injective on all compiled circuits: it writes a number modulo `2 ^ 64`.
assert_axioms PQZcash.Hinoki.Relation.eq_of_encode_eq_of_parse

-- A slot wider than 255 bits, which halo2 cannot build and the reader refuses. So no slot of a
-- compiled circuit that is read is wider. `KeyFile.checked_of_key` gives every check of the
-- reader for the compiled circuit of a key that is read.
assert_computable PQZcash.Hinoki.Relation.slotsWithinField
assert_axioms PQZcash.Hinoki.Relation.width_le_of_parse
assert_axioms PQZcash.Hinoki.Capture.KeyFile.checked_of_key

-- A derived wire of the binary circuit that names itself or a later derived wire, which halo2
-- cannot build and the reader refuses. So the derived wires of a compiled circuit that is read
-- name derived wires before them.
assert_computable PQZcash.Hinoki.Relation.Reader.derivedInOrder
assert_computable PQZcash.Hinoki.Relation.BinarySection.derivedInOrder

-- A binding of the binary circuit that is wider than 255 bits, which halo2 cannot build and
-- `Circuit.read?` refuses (`PQZcash/Hinoki/Soundness/KeyConditions/Circuit.lean`). So the
-- circuit that the sixth stage takes from a key, which is one that `read?` returned, has none.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.width_le_of_readPlacement
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.width_le_of_read?
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.read?_of_ringSwitchSetup?
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.width_le_of_ringSwitchSetup?

-- A first witness bit and a number of bits of the binary circuit that add up to `2 ^ 64` or
-- more, for which halo2's verifier refuses every proof and which `Circuit.read?` refuses.
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.start_add_bits_lt_of_read?
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.start_add_bits_lt_of_ringSwitchSetup?

/-! ## The limits on the samples (`…/Composition/Touched.lean`, `Unusable.lean`, `Limits/`) -/

-- Tests that the first query to touch them starts (`…/Composition/Touched.lean`). A family of
-- tests, one for each start, where a query belongs to the test of one start at most. The test
-- of a start is started by the first query of the log that belongs to it, whichever that is, so
-- its chance is the chance against fresh answers, and a computation ends with a test that
-- passes with that chance for each of its queries.
assert_axioms PQZcash.Hinoki.Composition.passed_prob_le
assert_axioms PQZcash.Hinoki.Composition.passed_logFrom
assert_axioms PQZcash.Hinoki.Composition.PassedAmong.mono
assert_axioms PQZcash.Hinoki.Composition.mem_touchStarts

-- Samples in a row that will not do (`…/Composition/Unusable.lean`). The verifier samples
-- again where the bytes will not do, and the model refuses after `n` such samples in a row. A
-- state that is not one that such a sample leaves starts a run, and a query is a sample of the
-- run of one valid start at most. Against fresh answers `n` samples in a row will not do with
-- probability at most `p ^ n`, so a computation ends with such a run in its log with that
-- chance for each of its queries.
assert_axioms PQZcash.Hinoki.Composition.unusableRun_prob_le
assert_axioms PQZcash.Hinoki.Composition.chance_unusableTest_le
assert_axioms PQZcash.Hinoki.Composition.eq_of_inRun
assert_axioms PQZcash.Hinoki.Composition.inRun_of_reaches
assert_axioms PQZcash.Hinoki.Composition.runTables_unusableTest_succ
assert_axioms PQZcash.Hinoki.Composition.queries_unusableTest_succ
assert_axioms PQZcash.Hinoki.Composition.AfterUnusable.start_eq
assert_axioms PQZcash.Hinoki.Composition.AfterUnusable.valid
assert_axioms PQZcash.Hinoki.Composition.AfterUnusable.length_history
assert_axioms PQZcash.Hinoki.Composition.startsRun_of_getLast?
assert_axioms PQZcash.Hinoki.Composition.startsRun_withSampled
assert_axioms PQZcash.Hinoki.Composition.sample_snd_eq_withSampled
assert_axioms PQZcash.Hinoki.Composition.sample_eq_withSampled
assert_axioms PQZcash.Hinoki.Composition.valid_withSampled
assert_axioms PQZcash.Hinoki.Composition.withSampled_inj
assert_computable PQZcash.Hinoki.Composition.withSampled
assert_computable PQZcash.Hinoki.Composition.unusableTest

-- The limit on the samples of a challenge of the bit sumcheck (`…/Limits/Challenge.lean`). 16
-- bytes are no element of the extension of the fp64 field with probability at most
-- `1 / 2 ^ 57`, so a computation ends with `n` such samples in a row in its log with
-- probability at most `(1 / 2 ^ 57) ^ n` for each of its queries: `1 / 2 ^ 171` for the
-- verifier's three samples.
assert_axioms PQZcash.Hinoki.Composition.Limits.challengeLimit_prob_le
assert_axioms PQZcash.Hinoki.Composition.Limits.uniform_notElement_le
assert_axioms PQZcash.Hinoki.Composition.Limits.ncard_notElement_le
assert_axioms PQZcash.Hinoki.Composition.Limits.bound_pow

-- The limit on the candidates of a prime of the BitZ reduction (`…/Limits/Prime.lean`, with
-- `PQZcash/Hinoki/Bitz/Candidates.lean`). A candidate will not do if the test of primality
-- does not take it, or if it is one of the last two integers that the transcript absorbed,
-- which hold the primes before it. The test takes one candidate in 49 at least
-- (`Bitz.takesManyCandidates`), since that many are prime (`Bitz.card_primes_ge`). So a
-- candidate will not do with probability at most `primeMiss`, and a computation ends with `n`
-- such candidates in a row in its log with probability at most `primeMiss ^ n` for each of its
-- queries: less than `1 / 2 ^ 131` for the verifier's 4,500 candidates.
assert_axioms PQZcash.Hinoki.Bitz.takesManyCandidates
assert_axioms PQZcash.Hinoki.Composition.Limits.primeLimit_prob_le
assert_axioms PQZcash.Hinoki.Composition.Limits.primeError_le
assert_axioms PQZcash.Hinoki.Composition.Limits.uniform_notNewPrime_le
assert_axioms PQZcash.Hinoki.Composition.Limits.card_notNew_le
assert_axioms PQZcash.Hinoki.Composition.Limits.card_candidates
assert_axioms PQZcash.Hinoki.Composition.Limits.candidateOf_form
assert_axioms PQZcash.Hinoki.Composition.Limits.length_lastAbsorbed_le
assert_axioms PQZcash.Hinoki.Composition.Limits.lastAbsorbed_withSampled
assert_axioms PQZcash.Hinoki.Composition.Limits.lastAbsorbed_absorb
assert_computable PQZcash.Hinoki.Composition.Limits.absorbedValue
assert_computable PQZcash.Hinoki.Composition.Limits.lastAbsorbed
assert_computable PQZcash.Hinoki.Composition.Limits.notNewPrime

-- The limit on the samples of the positions of a level's queries (`…/Limits/Positions.lean`).
-- The test is the verifier's sampling, and it passes if `n` samples leave fewer than `count`
-- distinct positions. Then `n - (count - 1)` of the samples at least each gave one of at most
-- `count - 1` positions that were found before, so against fresh answers the chance is at
-- most `2 ^ n * ((count - 1) / modulus) ^ (n - (count - 1))`, and a computation ends with such
-- samples in its log with that chance for each of its queries.
assert_axioms PQZcash.Hinoki.Composition.Limits.positionsLimit_prob_le
assert_axioms PQZcash.Hinoki.Composition.Limits.positionsError_le
assert_axioms PQZcash.Hinoki.Composition.Limits.chance_shortTest_le
assert_axioms PQZcash.Hinoki.Composition.Limits.chance_shortTest_le_shortBound
assert_axioms PQZcash.Hinoki.Composition.Limits.shortBound_step
assert_axioms PQZcash.Hinoki.Composition.Limits.chance_shortTest_fresh
assert_axioms PQZcash.Hinoki.Composition.Limits.inBlock_of_reaches_shortTest
assert_axioms PQZcash.Hinoki.Composition.Limits.shortTest_of_le
assert_axioms PQZcash.Hinoki.Composition.Limits.shortTest_zero_of_lt
assert_axioms PQZcash.Hinoki.Composition.Limits.shortTest_succ_of_lt
assert_computable PQZcash.Hinoki.Composition.Limits.shortTest

-- The bound on the reads of a scale of the compact mask (`PQZcash/Hinoki/Beep/Scales.lean`).
-- A larger bound changes nothing, unless the smaller one was met: the weights extend to the
-- same, or they are refused alike. That BLAKE3's stream meets the bound for no seed is not
-- proved, and the stream is not one of the oracles, so no chance is stated for it.
assert_axioms PQZcash.Hinoki.Beep.Mask.extend_eq_of_visit_ne_bound
assert_axioms PQZcash.Hinoki.Beep.Mask.visit_eq_of_ne_bound
assert_axioms PQZcash.Hinoki.Beep.Mask.lanesMixes_eq_of_ne_bound
assert_axioms PQZcash.Hinoki.Beep.Mask.laneMixes_eq_of_ne_bound
assert_axioms PQZcash.Hinoki.Beep.Mask.scale_eq_of_ne_none

-- The verifier with its limits as a parameter (`PQZcash/Hinoki/Beep/Limits.lean`).
-- `Key.verifyWithin limits` runs the seven stages as `Key.verify` does, where each stage that
-- samples takes its limit from `limits`, and `Key.verify` is the verifier within the model's
-- limits, by unfolding. `SamplingLimits.reading scales` is the model's limits with another limit
-- on the reads of a scale; the verifier within them accepts exactly if its opening accepts, and
-- then opened the packed claim that the ring switch left (`Key.Accepted`).
assert_axioms PQZcash.Hinoki.Key.verify_eq_verifyWithin
assert_computable PQZcash.Hinoki.SamplingLimits.verifier
assert_computable PQZcash.Hinoki.SamplingLimits.reading
assert_axioms PQZcash.Hinoki.SamplingLimits.reading_bounds
assert_axioms PQZcash.Hinoki.SamplingLimits.reading_scales
assert_axioms PQZcash.Hinoki.Key.verifyWithin_reading_iff
assert_axioms PQZcash.Hinoki.Key.of_verifyWithin
assert_computable PQZcash.Hinoki.Key.bitSumcheckOfBytesWithin +choice
assert_computable PQZcash.Hinoki.Key.bitzOfBytesWithin +choice
assert_computable PQZcash.Hinoki.Key.ringSwitchOfBytesWithin +choice
assert_computable PQZcash.Hinoki.Key.beepOfBytesWithin +choice
assert_computable PQZcash.Hinoki.Key.verifyWithin +choice

-- Two runs that agree unless a limit is met (`…/Limits/Agree.lean`). Against fixed oracles,
-- the second of two computations gives what the first gives, unless a property holds of the
-- queries that the first asks. The relation passes through a sequence, for computations and
-- for the steps of a stage. Nothing here is about a chance.
assert_axioms PQZcash.Hinoki.Composition.Limits.AgreeUnless.refl
assert_axioms PQZcash.Hinoki.Composition.Limits.AgreeUnless.of_hit_imp
assert_axioms PQZcash.Hinoki.Composition.Limits.AgreeUnless.bind
assert_axioms PQZcash.Hinoki.Composition.Limits.StepsAgree.refl
assert_axioms PQZcash.Hinoki.Composition.Limits.StepsAgree.of_imp
assert_axioms PQZcash.Hinoki.Composition.Limits.StepsAgree.of_hit_imp
assert_axioms PQZcash.Hinoki.Composition.Limits.StepsAgree.bind
assert_axioms PQZcash.Hinoki.Composition.Limits.StepsAgree.ite
assert_axioms PQZcash.Hinoki.Composition.Limits.StepsAgree.run

-- The fourth, the fifth and the seventh stage within larger limits (`…/Limits/BitSumcheck.lean`,
-- `Bitz.lean`, `Opening.lean`). Each stage within more samples leaves what it leaves within
-- fewer, against fixed oracles, unless its queries have the samples of the limit's test: a run
-- of samples that will not do, from a valid state that starts a run, or samples that leave a
-- level too few positions. The opening is compared at the same limit on the reads of a scale,
-- which both read the mask with.
assert_axioms PQZcash.Hinoki.Composition.Limits.result_set_transcript
assert_axioms PQZcash.Hinoki.Composition.Limits.result_sampleOr_of_none
assert_axioms PQZcash.Hinoki.Composition.Limits.result_sampleOr_of_some
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_sampleOr_of_none
assert_axioms PQZcash.Hinoki.Composition.Limits.challenge_eq_or_test
assert_axioms PQZcash.Hinoki.Composition.Limits.starts_of_challenge
assert_axioms PQZcash.Hinoki.Composition.Limits.challenge_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.keptByMore_unusableAmong
assert_axioms PQZcash.Hinoki.Composition.Limits.challenges_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.starts_of_absorbAll
assert_axioms PQZcash.Hinoki.Composition.Limits.starts_of_checkWork
assert_axioms PQZcash.Hinoki.Composition.Limits.rounds_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.exchange_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.bitSumcheckWithin_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_get_exchange
assert_axioms PQZcash.Hinoki.Composition.Limits.result_sample8
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_sample8
assert_axioms PQZcash.Hinoki.Composition.Limits.result_set_exchange
assert_axioms PQZcash.Hinoki.Composition.Limits.result_prime_succ_of_new
assert_axioms PQZcash.Hinoki.Composition.Limits.result_prime_succ_of_old
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_prime_succ_of_old
assert_axioms PQZcash.Hinoki.Composition.Limits.prime_eq_or_test
assert_axioms PQZcash.Hinoki.Composition.Limits.starts_of_prime
assert_axioms PQZcash.Hinoki.Composition.Limits.prime_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.keptByMore_primes
assert_axioms PQZcash.Hinoki.Composition.Limits.primes_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.valid_of_integers
assert_axioms PQZcash.Hinoki.Composition.Limits.starts_of_bridge
assert_axioms PQZcash.Hinoki.Composition.Limits.bitzExchange_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.bitzReductionUsing_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.result_positions_of_le
assert_axioms PQZcash.Hinoki.Composition.Limits.result_sample16
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_sample16
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_get_opening
assert_axioms PQZcash.Hinoki.Composition.Limits.result_positions_succ_of_lt
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_positions_succ_of_lt
assert_axioms PQZcash.Hinoki.Composition.Limits.positions_eq_or_test
assert_axioms PQZcash.Hinoki.Composition.Limits.positions_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.keptByMore_short
assert_axioms PQZcash.Hinoki.Composition.Limits.queries_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.keptByMore_shortAmong
assert_axioms PQZcash.Hinoki.Composition.Limits.openingExchange_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.runExchange_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.beepOpeningWithin_agrees

-- A run that meets no limit is decided alike within any larger limits
-- (`…/Limits/Verifier.lean`). `MeetsLimit key O asked` says that among the queries `asked`
-- there are the samples of the test of one of the three limits on a sample from an oracle.
-- For a key with a short domain, against any oracles, the verifier within limits that are at
-- least the model's on those three decides and asks as the model at the same limit on the
-- reads of a scale does, unless a limit is met among the model's queries.
assert_axioms PQZcash.Hinoki.Composition.Limits.verifyWithin_eq_verify_of_not_meetsLimit
assert_axioms PQZcash.Hinoki.Composition.Limits.keptByMore_meetsLimit
assert_axioms PQZcash.Hinoki.Composition.Limits.valid_of_pallasOfBytes
assert_axioms PQZcash.Hinoki.Composition.Limits.bitSumcheckOfBytesWithin_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.bitzOfBytesWithin_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.ringSwitchOfBytesWithin_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.beepOfBytesWithin_agrees
assert_axioms PQZcash.Hinoki.Composition.Limits.verifyWithin_agrees

-- Soundness with the chance that a run meets a limit (`…/Limits/Soundness.lean`). `LimitMet key
-- log` says that the log has the samples of a limit that is met, and a run of the verifier that
-- meets a limit leaves such a log. A computation ends with it with probability at most
-- `limitError key` for each query. In the game of
-- `verify_soundness_tied_prob_le`, the verifier accepts a false statement or a limit is met with
-- probability at most that theorem's bound plus the budget times `limitError key`. The same
-- bounds the chance that the verifier within any larger limits accepts a false statement, in
-- the game in which that verifier decides, for the game at the same limit on the reads of a
-- scale; the model's chain holds for every such limit. The two games are compared against
-- the same functions (`PQZcash/Oracle/Compare.lean`): an event of one computation's result
-- has at most the chance of an event of another's result and log that it implies against any
-- fixed functions.
assert_axioms PQZcash.Hinoki.Composition.Limits.verify_soundness_or_limit_prob_le
assert_axioms PQZcash.Hinoki.Composition.Limits.verifyWithin_soundness_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_tables
assert_axioms PQZcash.Hinoki.Composition.Limits.limitMet_prob_le
assert_axioms PQZcash.Hinoki.Composition.Limits.limitMet_of_meetsLimit
assert_axioms PQZcash.Hinoki.Composition.Limits.verifyWithin_iff_accepts_of_not_limitMet

-- The same at the Recovery key's numbers (`PQZcash/Hinoki/Soundness/Bound/Limits.lean`). For a
-- key that passes the check, the term of the limits is at most `1 / 2 ^ 130` for each unit of
-- the budget, and the formula at most `220 / 2 ^ 128`, so the level stays: with a budget of
-- `2 ^ bits`, the event with a limit met and the verifier within larger limits accepting a
-- false statement each have probability at most
-- `1 / 2 ^ (120 - bits)`.
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_or_limit_prob_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_prob_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.epsilon_le_of_pairs
assert_axioms PQZcash.Hinoki.Composition.Recovery.policy?_of_hasCounts
assert_axioms PQZcash.Hinoki.Composition.Recovery.levels_eq
assert_axioms PQZcash.Hinoki.Composition.Recovery.one_div_two_pow_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.challengeError_eq
assert_axioms PQZcash.Hinoki.Composition.Recovery.levelsError_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.limitError_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.level_error_bound_with_limits

-- The rule of the public inputs (`PQZcash/Hinoki/Soundness/Composition/Verifier/Instance.lean`).
-- The relation of the verifier's theorem does not say that the key takes the public inputs. An
-- accepted run is on public inputs that the key takes, against any functions, so the theorem
-- holds with the same bound for the statement with both parts. The comparison of two events of
-- one computation, run by run, is in `PQZcash/Oracle/Compare.lean`.
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_runs
assert_axioms PQZcash.Hinoki.Composition.acceptsInstance_of_verify
assert_axioms PQZcash.Hinoki.Composition.acceptsInstance_of_game
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_instance_prob_le

-- The three together, with the rule of the public inputs
-- (`PQZcash/Hinoki/Soundness/Bound/Queries.lean`): for a key that is read from its bytes and
-- passes the check, with at most `2 ^ bits` queries in all, the event with a limit met and the
-- verifier within larger limits accepting a false statement each have probability at most
-- `1 / 2 ^ (121 - bits)`. A query costs at most
-- `116 / 2 ^ 128`, and a unit of the budget `1 / 2 ^ 130` for the limits, of at most three
-- units for a query.
assert_axioms PQZcash.Hinoki.Composition.Recovery.queries_error_bound_with_limits
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_or_limit_read_prob_le_of_queries
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_read_prob_le_of_queries

-- That the hypotheses of the verifier's theorem hold of a key, and that its event is not empty
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Witness.lean`). `smallKey` has every part of a
-- compiled circuit, derives its three layouts, and passes the checks that the theorem takes of
-- a key, each by evaluation in the kernel. `falseKey` passes them too, and its one equation is
-- `1 = 0`, so for it the theorem bounds the chance that the verifier accepts at all. Every game
-- has a bound on its queries. Neither key has the Recovery key's numbers.
assert_axioms PQZcash.Oracle.MultiOracleComp.exists_queryBound
assert_axioms PQZcash.Hinoki.Composition.exists_queryBound_game
assert_computable PQZcash.Hinoki.Composition.Witness.smallRelation +choice
assert_computable PQZcash.Hinoki.Composition.Witness.smallKey +choice
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_bitz
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_setup
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_policy
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_conditions
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_inRange
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_domain
assert_computable PQZcash.Hinoki.Composition.Witness.smallParts +choice
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_soundness_prob_le
assert_computable PQZcash.Hinoki.Composition.Witness.falseRelation +choice
assert_computable PQZcash.Hinoki.Composition.Witness.falseKey +choice
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_bitz
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_setup
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_policy
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_conditions
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_inRange
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_domain
assert_computable PQZcash.Hinoki.Composition.Witness.falseParts +choice
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_relation
assert_axioms PQZcash.Hinoki.Composition.Witness.falseKey_accepts_prob_le

/-! ## The primes between `2 ^ 63` and `2 ^ 64` (`PQZcash/Hinoki/Bitz/PrimeCount.lean`) -/

-- A lower bound on the number of primes from `2 ^ 63` up to `2 ^ 64`, which are the candidates
-- of a prime of the BitZ reduction that will do: at least `2 ^ 62 / 49`, one in 49 of the odd
-- integers there. It is the count in Erdős's proof of Bertrand's postulate. The central
-- binomial coefficient of `n` is at most a product for the primes up to `2 * n / 3` times
-- `2 * n` to the number of primes above `n`, and it is more than `4 ^ n / n`. At `n = 2 ^ 63`
-- all of these are powers of two, and their exponents give the count.
assert_axioms PQZcash.Hinoki.Bitz.card_primes_ge
assert_axioms PQZcash.Hinoki.Bitz.two_mul_two_pow_lt
assert_axioms PQZcash.Hinoki.Bitz.centralBinom_le_mul_pow
assert_axioms PQZcash.Hinoki.Bitz.prod_small_primes_le

/-! ## What the lookups' equations mean -/

-- halo2's evaluation of a point selection (`SplitSelection::evaluate`), transcribed loop for loop
-- (`PQZcash/Hinoki/Soundness/Lookup/Evaluate.lean`), adds to each equation in the array what the
-- model's reading of the selection (`Lookup.added`) adds to it. The transcription is computed.
assert_computable PQZcash.Hinoki.Pallas.Lookup.evaluate +choice
assert_axioms PQZcash.Hinoki.Pallas.Lookup.getD_evaluate

-- The check that no two queries of a point selection share an equation
-- (`Relation.ownEquations`, `PQZcash/Hinoki/Soundness/KeyConditions/Checks.lean`) is true exactly
-- when every selection has `Lookup.OwnEquations`. It is not part of `Key.soundnessConditions`.
-- The check is computed, for the key check to run.
assert_computable PQZcash.Hinoki.Relation.ownEquations
assert_axioms PQZcash.Hinoki.Pallas.Lookup.ownEquations_iff

-- What the top theorems' conclusion means for a query of a point selection
-- (`PQZcash/Hinoki/Soundness/Lookup/Reads.lean`): where the message satisfies the relation and
-- the key passes the checks of its range and of the queries' equations, minus the rest of the
-- query's two equations is the table's point at the index, times the unit slot or the query's
-- flag. That the bits of the index meet `Lowered` is a hypothesis: it is about the slots' values.
assert_axioms PQZcash.Hinoki.Pallas.Lookup.reads_of_equationsHold
assert_axioms PQZcash.Hinoki.Pallas.Lookup.reads_table

/-! ## Writing a key, and reading it back -/

-- That the readers of a key file take what halo2's `export_key` writes
-- (`PQZcash/Hinoki/Capture/WriteKey.lean`): a transcription of the writer, and the round trips
-- of the key file, of a length, and of the key digest's input. The whole file reads back to
-- the key for a key that halo2 can export and whose compiled circuit has what `Relation.parse`
-- checks (`PQZcash/Hinoki/Relation/WriteBytes.lean`) and numbers that fit in their bytes.
-- The writers are computed.
assert_computable PQZcash.Hinoki.Capture.KeyFile.write
assert_computable PQZcash.Hinoki.Capture.keyInputBytes
assert_computable PQZcash.Hinoki.Capture.exportKey
assert_axioms PQZcash.Hinoki.Capture.readU64_putU64
assert_axioms PQZcash.Hinoki.Capture.KeyFile.parse_write
assert_axioms PQZcash.Hinoki.Capture.KeyInput.parse_keyInputBytes
assert_axioms PQZcash.Hinoki.Capture.KeyInput.key?_ofKey
assert_axioms PQZcash.Hinoki.Capture.key_of_exportKey
assert_axioms PQZcash.Hinoki.Relation.parse_encode
-- The lemmas that the reader's round trip of a compiled circuit is made of
-- (`PQZcash/Hinoki/Relation/WriteReader.lean`): reading composes, and reads back a number, an
-- element of the field, a tag, a loop and a linear form from where the writer wrote them.
assert_axioms PQZcash.Hinoki.Relation.Reader.readsAt_bind
assert_axioms PQZcash.Hinoki.Relation.Reader.readsAt_number
assert_axioms PQZcash.Hinoki.Relation.Reader.readsAt_field
assert_axioms PQZcash.Hinoki.Relation.Reader.readsAt_tag
assert_axioms PQZcash.Hinoki.Relation.Reader.reads_tag_absent
assert_axioms PQZcash.Hinoki.Relation.Reader.readsAt_many
assert_axioms PQZcash.Hinoki.Relation.Reader.readsAt_form
-- The reader's round trip of a compiled circuit, part by part
-- (`PQZcash/Hinoki/Relation/WriteBytes.lean`): the bytes of a circuit as the bytes of its
-- parts, and every part reads back, with no tag read where it is not written. The binary
-- circuit is held as its bytes, and reads back from where they are.
assert_axioms PQZcash.Hinoki.Relation.encode_eq
assert_axioms PQZcash.Hinoki.Relation.readsAt_front
assert_axioms PQZcash.Hinoki.Relation.reads_relation
assert_axioms PQZcash.Hinoki.Relation.factoredTag_absent
assert_axioms PQZcash.Hinoki.Relation.readsAt_product
assert_axioms PQZcash.Hinoki.Relation.reads_afterEquations
assert_axioms PQZcash.Hinoki.Relation.readsAt_shape
assert_axioms PQZcash.Hinoki.Relation.readsAt_rowLimit
assert_axioms PQZcash.Hinoki.Relation.reads_afterPublic
assert_axioms PQZcash.Hinoki.Relation.readsAt_selection
assert_axioms PQZcash.Hinoki.Relation.readsEnd_afterBinary
assert_axioms PQZcash.Hinoki.Relation.reads_afterRule
assert_axioms PQZcash.Hinoki.Relation.reads_binarySection

-- The steps of the reader of a binary circuit, on bytes among other bytes
-- (`PQZcash/Hinoki/Relation/WriteShift.lean`): each reads there what it reads of the bytes alone,
-- and so does the whole reader (`binaryFrames`), if no tag of a placement follows the bytes.
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_bind
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_number
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_skip
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_tag_bind
assert_axioms PQZcash.Hinoki.Relation.Reader.wireNeeds_shift
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_affine
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_forIn
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_derived
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_gateStep
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_additionStep
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_placementStep
assert_axioms PQZcash.Hinoki.Relation.Reader.shifts_binaryCircuit
assert_axioms PQZcash.Hinoki.Relation.Reader.binaryFrames

-- A key that the round trip of a key file is about (`PQZcash/Hinoki/Capture/WriteKeyWitness.lean`):
-- the small key of the verifier's witness meets `Exportable`, `Compiled` and `Fits`, and the
-- two theorems hold at it.
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_exportable
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_compiled
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_fits
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_parse_encode
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_exportKey

/-! ## The completeness of the ring switch (`PQZcash/Hinoki/Complete/RingSwitch*.lean`) -/

-- An honest prover's rounds of a sumcheck over the products of two tables, for any challenges.
-- They are computed. If the claim before the rounds is the sum of the products, the claim after
-- them is the product of the tables folded at the challenges, by both of the verifier's rules
-- for the claim.
assert_computable PQZcash.Hinoki.Complete.RingSwitch.honestRounds +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.total_fold
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.map_challenge_honestRounds
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_honestRounds
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.claimAfter_honestRounds
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.eval_binaryRounds_honestRounds
-- The second part of the stage (`switch`), for what it reads and samples: an honest prover's
-- rounds of the opening's sumcheck and its trace packing. If the claim that goes into the
-- sumcheck holds of the bits and the masks of the message (`Gates.ClaimHolds`) and the second
-- blind is the square of the first, the 128 values have the trace zero and the packed claim
-- holds of the message (`Packing.PackedHolds`), for every challenge: the mirror of
-- `Packing.claim_of_packed`. Nothing of the transcript, the proofs of work or the bytes.
assert_computable PQZcash.Hinoki.Complete.RingSwitch.switchRounds +choice
assert_computable PQZcash.Hinoki.Complete.RingSwitch.honestValue +choice
assert_computable PQZcash.Hinoki.Complete.RingSwitch.honestBlinded +choice
assert_computable PQZcash.Hinoki.Complete.RingSwitch.honestTrace +choice
assert_computable PQZcash.Hinoki.Complete.RingSwitch.switchTrace +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.terminalHolds_switchRounds
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.laneGap_eq
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.getD_values_honestTrace
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.trace_honestValue
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.packedGap_honestTrace
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.packed_of_terminal
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.packed_of_claim
-- The first part of the stage (`reduce`), for what it reads and samples: an honest prover's
-- messages of the sumcheck over the products of the binary circuit. If the gates and the
-- bindings hold of the committed bits (`Gates.GatesHold`, `Gates.BindingsHold`) and the two
-- triples of the masks after the rounds are triples of a product, the messages are read as an
-- accepted exchange reads them and the claim of the binary circuit holds, for every challenge
-- but a sacrifice challenge of zero, which the verifier refuses: the mirror of
-- `Gates.gates_of_binaryClaim`. The batch of two claims that hold holds: the mirror of
-- `Packing.claims_of_batch`. Nothing of the transcript, the proofs of work or the bytes.
assert_computable PQZcash.Hinoki.Complete.RingSwitch.honestLayer +choice
assert_computable PQZcash.Hinoki.Complete.RingSwitch.honestBinary +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.linearAt_eq_total
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.checkValues_honestBinary
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.claimHolds_of_eq
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.claimHolds_honestBinary
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.claimHolds_batch

-- The stage, joined: if the claim of the BitZ reduction holds of the message and the gates and
-- the bindings of the key's binary circuit hold of its bits (`RingSwitch.Join.BinaryHolds`), then
-- for an honest prover's messages and every challenge but a sacrifice challenge of zero, the
-- batched claim has its masks and the packed claim holds (`Packing.PackedHolds`): the mirror of
-- `RingSwitch.Join.claims_of_ran`, for what the stage reads and samples.
assert_computable PQZcash.Hinoki.Complete.RingSwitch.stageBinary +choice
assert_computable PQZcash.Hinoki.Complete.RingSwitch.honestBatched +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.size_maskWeights_binarySumcheck
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.packed_of_holds

/-! ## The completeness of the opening's Merkle check (`PQZcash/Hinoki/Complete/Opening*.lean`) -/

-- An honest prover's Merkle tree of salted rows, the rows that it opens at the queried
-- positions, and the digests that the climb needs, height by height. They are computed. Against
-- any functions of the hashes, for queried positions that increase, are in the table and are not
-- none, the check of the opening against the tree's root accepts. Nothing of where the
-- positions come from, of the rows that the test reads, the transcript or the bytes.
assert_computable PQZcash.Hinoki.Complete.Opening.tree
assert_computable PQZcash.Hinoki.Complete.Opening.sibling
assert_computable PQZcash.Hinoki.Complete.Opening.levelSiblings
assert_computable PQZcash.Hinoki.Complete.Opening.parentsOf
assert_computable PQZcash.Hinoki.Complete.Opening.allSiblings
assert_computable PQZcash.Hinoki.Complete.Opening.rowLeaf +choice
assert_computable PQZcash.Hinoki.Complete.Opening.openRows
assert_computable PQZcash.Hinoki.Complete.Opening.honestOpening +choice
assert_axioms PQZcash.Hinoki.Complete.Opening.node_parent
assert_axioms PQZcash.Hinoki.Complete.Opening.pairUp_honest
assert_axioms PQZcash.Hinoki.Complete.Opening.mem_parentsOf
assert_axioms PQZcash.Hinoki.Complete.Opening.parentsOf_ne_nil
assert_axioms PQZcash.Hinoki.Complete.Opening.pairwise_parentsOf
assert_axioms PQZcash.Hinoki.Complete.Opening.climb_honest
assert_axioms PQZcash.Hinoki.Complete.Opening.verify_honest
assert_axioms PQZcash.Hinoki.Complete.Opening.verify_honestOpening
-- The first level of the opening: with the claim's root the root of the honest commitment to
-- the rows of the code of the message, and the honest opening at the sampled positions, the
-- Merkle check of the first level and the final test both pass on an honest prover's messages,
-- under what `Beep.Folded.opens_honest` takes.
assert_computable PQZcash.Hinoki.Complete.Opening.firstRow
assert_computable PQZcash.Hinoki.Complete.Opening.firstRoot +choice
assert_axioms PQZcash.Hinoki.Complete.Opening.opening_honest
assert_axioms PQZcash.Hinoki.Complete.Opening.firstLevel_honest
-- The second level of the opening: the fold weights have a lane to leave out, the rows that the
-- verifier rebuilds from the final message (as `Beep.finalRows` does) from an honest prover's
-- rows without that lane are the honest rows, and with the exchange's second root the root of
-- the honest commitment, their Merkle check accepts.
assert_axioms PQZcash.Hinoki.Complete.Opening.lane_eq_of_dot_eq
assert_axioms PQZcash.Hinoki.Complete.Opening.reconstruct_eraseIdx
assert_computable PQZcash.Hinoki.Complete.Opening.secondRow
assert_computable PQZcash.Hinoki.Complete.Opening.secondRoot +choice
assert_axioms PQZcash.Hinoki.Complete.Opening.rebuild_secondRows
assert_axioms PQZcash.Hinoki.Complete.Opening.secondLevel_honest
-- The compact mask: an honest prover commits to the data words hidden under its pads, for the
-- verifier's mixes. The verifier takes the mask off and finds the data again, so the ring
-- switch's claim of the data (`Packing.PackedHolds`) gives the opening's claim of the committed
-- message (`Beep.HoldsOf`), whatever the pads, if the claim's weights extend.
assert_axioms PQZcash.Hinoki.Complete.Opening.allBelow_swapIfInBounds
assert_axioms PQZcash.Hinoki.Complete.Opening.pad_lt_of_laneMixes
assert_axioms PQZcash.Hinoki.Complete.Opening.pad_lt_of_lanesMixes
assert_axioms PQZcash.Hinoki.Complete.Opening.of_visit
assert_computable PQZcash.Hinoki.Complete.Opening.maskedOf
assert_axioms PQZcash.Hinoki.Complete.Opening.length_maskedOf
assert_axioms PQZcash.Hinoki.Complete.Opening.unmask_maskedOf
assert_computable PQZcash.Hinoki.Complete.Opening.honestMessage
assert_axioms PQZcash.Hinoki.Complete.Opening.dataOf_honestMessage
assert_axioms PQZcash.Hinoki.Complete.Opening.holdsOf_honestMessage
-- The opening, joined: if the ring switch's claim holds of the data words (`Packing.PackedHolds`)
-- and the claim's weights extend, then for an honest prover's messages, any functions of the
-- hashes and any challenges, the four checks of the opening pass: the Merkle check of each level,
-- the final test, and the rebuilding of the rows of the second level.
assert_axioms PQZcash.Hinoki.Complete.Opening.checks_of_packedHolds

/-! ## Completeness of the stages before the ring switch (`PQZcash/Hinoki/Complete/`) -/

-- The start accepts an honest statement, an honest proof's bytes, and a nonce that passes the
-- proof of work; that such a nonce exists for the oracles is the one hypothesis
-- (`Complete/Start.lean`).
assert_axioms PQZcash.Hinoki.Complete.start_complete
assert_axioms PQZcash.Hinoki.Complete.Key.start_complete
assert_axioms PQZcash.Hinoki.Complete.Key.startOfBytes_complete

-- The steps of the masked Pallas reduction that read the proof accept what an honest prover
-- sends, and the forms that they add are zero at its pads (`Complete/Pallas.lean`). A proof of
-- work's nonce that passes and a sacrifice challenge that is not zero are hypotheses.
assert_computable PQZcash.Hinoki.Complete.maskedValue +choice
assert_computable PQZcash.Hinoki.Complete.sacrificeValues +choice
assert_axioms PQZcash.Hinoki.Complete.read_complete
assert_axioms PQZcash.Hinoki.Complete.eval_masked_maskedValue
assert_axioms PQZcash.Hinoki.Complete.maskAt_complete
assert_axioms PQZcash.Hinoki.Complete.challenge_complete
assert_axioms PQZcash.Hinoki.Complete.grind_complete
assert_axioms PQZcash.Hinoki.Complete.result_constrainAll
assert_axioms PQZcash.Hinoki.Complete.eval_operandCheck
assert_axioms PQZcash.Hinoki.Complete.maskedProduct_complete
assert_axioms PQZcash.Hinoki.Complete.eval_sacrificeChecks
assert_axioms PQZcash.Hinoki.Complete.sacrifice_complete
assert_axioms PQZcash.Hinoki.Complete.message_complete
assert_computable PQZcash.Hinoki.Complete.afterProduct +choice
assert_axioms PQZcash.Hinoki.Complete.result_then_pure
assert_axioms PQZcash.Hinoki.Complete.mul_complete

-- The honest prover of the masked Pallas reduction is a step over the same exchange that writes
-- where the verifier reads; the verifier follows it (`Mirror`), and its steps either accept with
-- honest forms or stop at a proof of work with no nonce or a zero sacrifice challenge
-- (`Complete/PallasProver.lean`). The gate sumcheck accepts the honest prover's messages and
-- leaves the values at the point and honest forms (`Complete/PallasGate.lean`).
assert_axioms PQZcash.Hinoki.Complete.Mirror.pure
assert_axioms PQZcash.Hinoki.Complete.Mirror.refuse
assert_axioms PQZcash.Hinoki.Complete.Mirror.bind
assert_axioms PQZcash.Hinoki.Complete.Mirror.ite
assert_axioms PQZcash.Hinoki.Complete.Mirror.forIn
assert_axioms PQZcash.Hinoki.Complete.Mirror.forIn_range
assert_axioms PQZcash.Hinoki.Complete.Mirror.constrain
assert_axioms PQZcash.Hinoki.Complete.Mirror.challenge
assert_axioms PQZcash.Hinoki.Complete.Outcome.of_ok
assert_axioms PQZcash.Hinoki.Complete.Outcome.mono
assert_axioms PQZcash.Hinoki.Complete.Outcome.bind
assert_axioms PQZcash.Hinoki.Complete.Outcome.forIn
assert_axioms PQZcash.Hinoki.Complete.Outcome.forIn_range
assert_computable PQZcash.Hinoki.Complete.honestRead +choice
assert_axioms PQZcash.Hinoki.Complete.result_honestRead
assert_axioms PQZcash.Hinoki.Complete.Mirror.read
assert_computable PQZcash.Hinoki.Complete.honestMaskAt +choice
assert_axioms PQZcash.Hinoki.Complete.Mirror.maskAt
assert_computable PQZcash.Hinoki.Complete.honestMessage +choice
assert_axioms PQZcash.Hinoki.Complete.result_honestMessage
assert_axioms PQZcash.Hinoki.Complete.result_honestMessage_of_eq
assert_axioms PQZcash.Hinoki.Complete.Mirror.message
assert_computable PQZcash.Hinoki.Complete.workedTranscript
assert_axioms PQZcash.Hinoki.Complete.result_honestGrind
assert_axioms PQZcash.Hinoki.Complete.result_honestGrind_of_noNonce
assert_axioms PQZcash.Hinoki.Complete.Mirror.grind
assert_computable PQZcash.Hinoki.Complete.honestMaskedProduct +choice
assert_axioms PQZcash.Hinoki.Complete.Mirror.maskedProduct
assert_computable PQZcash.Hinoki.Complete.honestSacrifice +choice
assert_axioms PQZcash.Hinoki.Complete.Mirror.sacrifice
assert_computable PQZcash.Hinoki.Complete.honestMul +choice
assert_axioms PQZcash.Hinoki.Complete.Mirror.mul
assert_axioms PQZcash.Hinoki.Complete.padsBelow_public
assert_axioms PQZcash.Hinoki.Complete.padsBelow_masked
assert_axioms PQZcash.Hinoki.Complete.PadsBelow.scale
assert_axioms PQZcash.Hinoki.Complete.PadsBelow.addScaled
assert_axioms PQZcash.Hinoki.Complete.Good.append
assert_axioms PQZcash.Hinoki.Complete.Good.push
assert_axioms PQZcash.Hinoki.Complete.Good.of_eq
assert_axioms PQZcash.Hinoki.Complete.Outcome.message
assert_axioms PQZcash.Hinoki.Complete.Outcome.grind
assert_axioms PQZcash.Hinoki.Complete.result_honestMaskedProduct
assert_axioms PQZcash.Hinoki.Complete.result_honestSacrifice
assert_axioms PQZcash.Hinoki.Complete.result_honestSacrifice_of_zero
assert_axioms PQZcash.Hinoki.Complete.Outcome.mul
assert_axioms PQZcash.Hinoki.Complete.Outcome.forIn_rangeFrom
assert_axioms PQZcash.Hinoki.Complete.Outcome.mirror
assert_axioms PQZcash.Hinoki.Complete.eval_higherTerms_coeff
assert_axioms PQZcash.Hinoki.Complete.eval_sentPolynomial_honest
assert_axioms PQZcash.Hinoki.Complete.padsBelow_roundClaim
assert_axioms PQZcash.Hinoki.Complete.Mirror.gateRounds
assert_axioms PQZcash.Hinoki.Complete.Outcome.gateSumcheckRounds
assert_computable PQZcash.Hinoki.Complete.groupProducts +choice
assert_axioms PQZcash.Hinoki.Complete.groupProducts_append_singleton
assert_axioms PQZcash.Hinoki.Complete.Outcome.gateProducts
assert_axioms PQZcash.Hinoki.Complete.Outcome.gateRounds
assert_axioms PQZcash.Hinoki.Complete.gateRounds_complete

-- The check of the products in one batch accepts the honest prover's rounds and leaves honest
-- forms (`Complete/PallasBatch.lean`).
assert_axioms PQZcash.Hinoki.Complete.Mirror.get_bind
assert_axioms PQZcash.Hinoki.Complete.exists_of_mem_zipWith
assert_axioms PQZcash.Hinoki.Complete.Outcome.get_bind
assert_axioms PQZcash.Hinoki.Complete.result_honestMaskAt
assert_axioms PQZcash.Hinoki.Complete.Outcome.maskAt
assert_axioms PQZcash.Hinoki.Complete.Outcome.challenge
assert_axioms PQZcash.Hinoki.Complete.Outcome.maskedProduct
assert_axioms PQZcash.Hinoki.Complete.Outcome.sacrifice
assert_axioms PQZcash.Hinoki.Complete.isSum_batchSumcheck
assert_axioms PQZcash.Hinoki.Complete.Mirror.checkBatchedProducts
assert_axioms PQZcash.Hinoki.Complete.eval_quadratic_honest
assert_axioms PQZcash.Hinoki.Complete.Outcome.checkBatchedProducts

-- The third stage accepts the honest prover's stream and leaves a claim that holds of the
-- message, for slots that satisfy the equations and right triples, unless the prover is stopped
-- at a proof of work with no nonce or a zero sacrifice challenge (`Complete/PallasStage.lean`).
assert_axioms PQZcash.Hinoki.Complete.Mirror.batchChecks
assert_axioms PQZcash.Hinoki.Complete.Mirror.finish
assert_axioms PQZcash.Hinoki.Complete.PadsBelow.batchFrom
assert_axioms PQZcash.Hinoki.Complete.exists_claim?_of_padsBelow
assert_axioms PQZcash.Hinoki.Complete.Outcome.batchChecks
assert_axioms PQZcash.Hinoki.Complete.Outcome.finish
assert_axioms PQZcash.Hinoki.Complete.padsBelow_getD
assert_axioms PQZcash.Hinoki.Complete.padsBelow_weigh
assert_axioms PQZcash.Hinoki.Complete.padsBelow_project
assert_axioms PQZcash.Hinoki.Complete.Mirror.reduce
assert_axioms PQZcash.Hinoki.Complete.one_le_of_mem_gateDegrees
assert_axioms PQZcash.Hinoki.Complete.sum_map_sub_one_add_length
assert_axioms PQZcash.Hinoki.Complete.messages_pallasLayout
assert_axioms PQZcash.Hinoki.Complete.products_pallasLayout
assert_axioms PQZcash.Hinoki.Complete.messages_le_words
assert_axioms PQZcash.Hinoki.Complete.productStart_add_le_words
assert_axioms PQZcash.Hinoki.Complete.prod_range_getD
assert_axioms PQZcash.Hinoki.Complete.groupProducts_flatten
assert_axioms PQZcash.Hinoki.Complete.groupProducts_tableValues
assert_axioms PQZcash.Hinoki.Complete.sentValues_eq_tableValues
assert_axioms PQZcash.Hinoki.Complete.Outcome.reduce
assert_axioms PQZcash.Hinoki.Complete.equationValue_of_le
assert_axioms PQZcash.Hinoki.Complete.pallasReduction_of_reduce
assert_axioms PQZcash.Hinoki.Complete.pallasReduction_complete
assert_computable PQZcash.Hinoki.Complete.honestPallasStart

-- The bit sumcheck accepts the honest columns and rounds and leaves a claim that holds of the
-- message, from the claim of the masked Pallas reduction, unless the prover is stopped at a proof
-- of work with no nonce or a challenge at its limit of samples (`Complete/BitSumcheck.lean`).
assert_axioms PQZcash.Hinoki.Complete.testBit_ofBits
assert_axioms PQZcash.Hinoki.Complete.ofBits_testBit
assert_axioms PQZcash.Hinoki.Complete.ofBits_congr
assert_axioms PQZcash.Hinoki.Complete.unmasked_unmasked
assert_axioms PQZcash.Hinoki.Complete.sum_vertices_eq_columnSum
assert_computable PQZcash.Hinoki.Complete.honestColumn +choice
assert_computable PQZcash.Hinoki.Complete.honestColumns +choice
assert_axioms PQZcash.Hinoki.Complete.honestColumn_lt
assert_axioms PQZcash.Hinoki.Complete.toNat_honestColumns
assert_axioms PQZcash.Hinoki.Complete.hiddenColumn_honest
assert_axioms PQZcash.Hinoki.Complete.recomposes_honest
assert_axioms PQZcash.Hinoki.Complete.batched_honest
assert_axioms PQZcash.Hinoki.Complete.result_honestBitWork
assert_axioms PQZcash.Hinoki.Complete.result_honestBitWork_of_not
assert_axioms PQZcash.Hinoki.Complete.result_checkWork
assert_axioms PQZcash.Hinoki.Complete.result_absorbAll
assert_axioms PQZcash.Hinoki.Complete.honestBitRounds_complete
assert_axioms PQZcash.Hinoki.Complete.challenges_outcome
assert_axioms PQZcash.Hinoki.Complete.honestBitExchange_complete
assert_axioms PQZcash.Hinoki.Complete.terminal_holds_honest
assert_computable PQZcash.Hinoki.Complete.honestBits +choice
assert_axioms PQZcash.Hinoki.Complete.bitSumcheck_complete

-- The honest folds and quotients of the BitZ reduction make the products of the leaves what
-- the verifier takes them to be, and fit the product tree; the bounds come from the key's layout
-- (`Complete/BitzIntegers.lean`).
assert_axioms PQZcash.Hinoki.Complete.prod_congruence_honest
assert_axioms PQZcash.Hinoki.Complete.setSum_pallasBridge_honest
assert_axioms PQZcash.Hinoki.Complete.cast_setSum_fingerprint
assert_axioms PQZcash.Hinoki.Complete.size_fingerprintTerms
assert_computable PQZcash.Hinoki.Complete.honestFold +choice
assert_computable PQZcash.Hinoki.Complete.honestFolds +choice
assert_axioms PQZcash.Hinoki.Complete.getD_honestFolds
assert_axioms PQZcash.Hinoki.Complete.foldSum_lt_foldBits
assert_axioms PQZcash.Hinoki.Complete.unmasked_honestFold
assert_axioms PQZcash.Hinoki.Complete.termsValue_honest
assert_axioms PQZcash.Hinoki.Complete.coordinates_of_ofCoordinates_eq
assert_computable PQZcash.Hinoki.Complete.honestBridgeQuotient
assert_computable PQZcash.Hinoki.Complete.fingerprintQuotient
assert_computable PQZcash.Hinoki.Complete.honestQuotients +choice
assert_axioms PQZcash.Hinoki.Complete.div_lt_of_terms
assert_axioms PQZcash.Hinoki.Complete.getD_honestQuotients_of_lt
assert_axioms PQZcash.Hinoki.Complete.products_honest
assert_axioms PQZcash.Hinoki.Complete.terminalHolds_of_holds
assert_axioms PQZcash.Hinoki.Complete.size_append_le
assert_axioms PQZcash.Hinoki.Complete.size_fp64Equation_le
assert_axioms PQZcash.Hinoki.Complete.size_pallasBridge_le
assert_computable PQZcash.Hinoki.Complete.maxLeaves
assert_axioms PQZcash.Hinoki.Complete.maxLeaves_of_bitz?
assert_axioms PQZcash.Hinoki.Complete.sizes_honest
assert_axioms PQZcash.Hinoki.Complete.fits_honest
assert_axioms PQZcash.Hinoki.Complete.products_of_key

-- The honest layers of the BitZ product tree make the reduction's claim hold of the message,
-- for any challenges and right triples in the masks (`Complete/BitzTree.lean`).
assert_axioms PQZcash.Hinoki.Complete.quadratic_eq
assert_axioms PQZcash.Hinoki.Complete.roundPolynomial_honest
assert_axioms PQZcash.Hinoki.Complete.eval_roundClaim_honest
assert_axioms PQZcash.Hinoki.Complete.honestRounds_challenges
assert_axioms PQZcash.Hinoki.Complete.rounds_complete
assert_axioms PQZcash.Hinoki.Complete.layer_complete
assert_axioms PQZcash.Hinoki.Complete.layerPoint_honestLayer
assert_axioms PQZcash.Hinoki.Complete.shaped_honestLayers
assert_axioms PQZcash.Hinoki.Complete.layers_complete
assert_axioms PQZcash.Hinoki.Complete.tree_complete
assert_axioms PQZcash.Hinoki.Complete.extension_congr
assert_axioms PQZcash.Hinoki.Complete.prod_leafTable_other
assert_axioms PQZcash.Hinoki.Complete.root_honest
assert_axioms PQZcash.Hinoki.Complete.length_honestLayers
assert_axioms PQZcash.Hinoki.Complete.claim_complete

-- The honest prover of a stage writes where the verifier reads; `Mirror` and `Outcome` are generic
-- over the stage's state (`Complete/Mirror.lean`).
assert_axioms PQZcash.Hinoki.Complete.stream_bytes
assert_axioms PQZcash.Hinoki.Complete.stream_withBytes
assert_axioms PQZcash.Hinoki.Complete.stream_stuck

-- The honest prover of the BitZ reduction's exchange writes where the verifier reads, and the
-- verifier's exchange follows it (`Complete/BitzExchange.lean`).
assert_computable PQZcash.Hinoki.Complete.BitzExchange.nonceWidth
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.stream_bytes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.stream_withBytes
assert_computable PQZcash.Hinoki.Complete.BitzExchange.honestBytes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.result_honestBytes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.read
assert_computable PQZcash.Hinoki.Complete.BitzExchange.rebytes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Blind.pure
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Blind.refuse
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Blind.bind
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Blind.ite
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.ofBlind
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.result_fields_succ
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.blind_fields
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.result_prime_succ
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.blind_prime
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.blind_primes
assert_computable PQZcash.Hinoki.Complete.BitzExchange.honestInteger
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.integer
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.result_honestInteger
assert_computable PQZcash.Hinoki.Complete.BitzExchange.honestIntegers
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.integers
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.integers
assert_computable PQZcash.Hinoki.Complete.BitzExchange.honestField
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.field
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.result_honestField
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Blind.bytes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.challenge
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.stream_stuck
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.fields_ok
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.challenge
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.scalar
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.scalar
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.round
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.round
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.rounds
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.rounds
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.layer
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.layer
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Mirror.layers
assert_computable PQZcash.Hinoki.Complete.BitzExchange.layerChallenges
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.layers
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.primeLimit_of_primes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.layerRounds_eq
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.MirrorLast.bind
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.MirrorLast.ite
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.MirrorLast.refuse
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.MirrorLast.done
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.MirrorLast.exchange
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.pow_le_divCeil
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.honestFold_lt
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.honestBridgeQuotient_lt
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.unmasked_lt
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.honestQuotients_lt
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.Outcome.exchange

-- The BitZ reduction is complete: it takes what the bit sumcheck leaves holding of the committed
-- message and leaves a claim that holds of it as the ring switch takes it
-- (`Complete/BitzStage.lean`).
assert_axioms PQZcash.Hinoki.Complete.bitzHolds_of_holds
assert_computable PQZcash.Hinoki.Complete.honestStart +choice
assert_axioms PQZcash.Hinoki.Complete.bitzReduction_complete

-- What an accepted step of an honest prover leaves, and how many bytes it writes
-- (`Complete/Mirror.lean`).
assert_axioms PQZcash.Hinoki.Complete.Ensures.pure
assert_axioms PQZcash.Hinoki.Complete.Ensures.refuse
assert_axioms PQZcash.Hinoki.Complete.Ensures.of_ok
assert_axioms PQZcash.Hinoki.Complete.Ensures.mono
assert_axioms PQZcash.Hinoki.Complete.Ensures.apply
assert_axioms PQZcash.Hinoki.Complete.Ensures.bind
assert_axioms PQZcash.Hinoki.Complete.Ensures.get_bind
assert_axioms PQZcash.Hinoki.Complete.Ensures.ite
assert_axioms PQZcash.Hinoki.Complete.Ensures.of_outcome
assert_axioms PQZcash.Hinoki.Complete.Ensures.forIn
assert_axioms PQZcash.Hinoki.Complete.Ensures.forIn_range
assert_axioms PQZcash.Hinoki.Complete.Writes.pure
assert_axioms PQZcash.Hinoki.Complete.Writes.refuse
assert_axioms PQZcash.Hinoki.Complete.Writes.bind
assert_axioms PQZcash.Hinoki.Complete.Writes.ite
assert_axioms PQZcash.Hinoki.Complete.Writes.of_eq
assert_axioms PQZcash.Hinoki.Complete.Writes.get_bind
assert_axioms PQZcash.Hinoki.Complete.Writes.forIn
assert_axioms PQZcash.Hinoki.Complete.Writes.forIn_range
assert_axioms PQZcash.Hinoki.Complete.Writes.length

-- The honest prover of the BitZ reduction writes the key's reduction stream
-- (`Complete/BitzLength.lean`).
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.fields_keeps
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.prime_keeps
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_primes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_bytes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_integer
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_integers
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_field
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_challenge
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_scalar
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_round
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_rounds
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_layer
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_layers
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.writes_exchange
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.honestStart_bytes
assert_axioms PQZcash.Hinoki.Complete.BitzExchange.length_honestExchange

-- The honest prover of the masked Pallas reduction writes the key's Pallas stream
-- (`Complete/PallasLength.lean`).
assert_axioms PQZcash.Hinoki.Complete.PWrites.pure
assert_axioms PQZcash.Hinoki.Complete.PWrites.refuse
assert_axioms PQZcash.Hinoki.Complete.PWrites.bind
assert_axioms PQZcash.Hinoki.Complete.PWrites.of_eq
assert_axioms PQZcash.Hinoki.Complete.PWrites.mono
assert_axioms PQZcash.Hinoki.Complete.PWrites.ite
assert_axioms PQZcash.Hinoki.Complete.PWrites.forIn
assert_axioms PQZcash.Hinoki.Complete.PWrites.forIn_range
assert_axioms PQZcash.Hinoki.Complete.PWrites.get_bind
assert_axioms PQZcash.Hinoki.Complete.PWrites.forIn_zero
assert_computable PQZcash.Hinoki.Complete.mulBytes
assert_axioms PQZcash.Hinoki.Complete.pwrites_read
assert_axioms PQZcash.Hinoki.Complete.pwrites_maskAt
assert_axioms PQZcash.Hinoki.Complete.pwrites_message
assert_axioms PQZcash.Hinoki.Complete.pwrites_challenge
assert_axioms PQZcash.Hinoki.Complete.pwrites_grind
assert_axioms PQZcash.Hinoki.Complete.pwrites_constrain
assert_axioms PQZcash.Hinoki.Complete.pwrites_maskedProduct
assert_axioms PQZcash.Hinoki.Complete.pwrites_sacrifice
assert_axioms PQZcash.Hinoki.Complete.pwrites_mul
assert_axioms PQZcash.Hinoki.Complete.sum_range'_const
assert_axioms PQZcash.Hinoki.Complete.pwrites_gateRounds
assert_axioms PQZcash.Hinoki.Complete.pwrites_checkBatchedProducts
assert_axioms PQZcash.Hinoki.Complete.pwrites_batchChecks
assert_computable PQZcash.Hinoki.Complete.finishBytes
assert_axioms PQZcash.Hinoki.Complete.ensures_finish
assert_axioms PQZcash.Hinoki.Complete.length_honestReduce
assert_axioms PQZcash.Hinoki.Complete.length_honestPallasReduction

-- The honest proof has the key's shape, and its streams fit their lengths where the key's shape
-- does (`Complete/HonestProof.lean`, `Complete/SmallKey.lean`).
assert_axioms PQZcash.Hinoki.Complete.Key.proofShape_of_parts
assert_axioms PQZcash.Hinoki.Complete.honestProof_hasShape
assert_computable PQZcash.Hinoki.Complete.shapeFits
assert_axioms PQZcash.Hinoki.Complete.encodable_of_shape
assert_axioms PQZcash.Hinoki.Complete.smallKey_shapeFits

/-! ## An honest prover on the stream (`PQZcash/Hinoki/Complete/*Stream.lean`) -/

-- A prover is a function of the transcript: the bytes that it writes, the transcript after them,
-- the value that the verifier gets, and the condition that the honest prover cannot guarantee
-- there (that its nonce passes). The readers of a stage's stream read back what an honest prover
-- writes, for every oracle: a message, a field element, sampled field elements, and a block of
-- challenges behind a nonce that passes at the transcript that the run reaches.
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.pure
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.bind
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_pure
assert_axioms PQZcash.Hinoki.Complete.Stream.honestAt_bind
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_bind
assert_axioms PQZcash.Hinoki.Complete.Stream.HonestAt.congr
assert_axioms PQZcash.Hinoki.Complete.Stream.result_monadLift
assert_axioms PQZcash.Hinoki.Complete.Stream.result_set
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.lift
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_lift
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.absorb
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_absorb
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.write
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_read
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.field
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_field
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.sample
assert_axioms PQZcash.Hinoki.Complete.Stream.bytes_sample
assert_axioms PQZcash.Hinoki.Complete.Stream.ok_sample
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_fields
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.challenge
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_challenge
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.scalar
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_scalar
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.unless
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_unless
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_ite_false
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.context
assert_axioms PQZcash.Hinoki.Complete.Stream.honest_context
assert_computable PQZcash.Hinoki.Complete.Stream.Prover.fieldList
assert_axioms PQZcash.Hinoki.Complete.Stream.length_sample
assert_axioms PQZcash.Hinoki.Complete.Stream.length_challenge
-- The first part of the ring switch on the stream: an honest prover's rounds, layer, sumcheck over
-- the products, weights of the bound bits and scalar of the batch, each message for the
-- challenges that the transcript gave before it. The verifier accepts them if each nonce passes
-- and the sacrifice challenge is not zero at the transcripts that the run reaches, and what it
-- leaves is the claim of `honestBatched` for challenges that fit the circuit.
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.round
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_round
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.rounds +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_rounds
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_rounds
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.value_rounds
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.layer +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_layer
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.binary +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_binary
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.value_binary
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.binding
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_binding
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.batchScalar
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_batchScalar
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.reduce +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_reduce
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.fit_binary
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.value_reduce
assert_axioms PQZcash.Hinoki.Complete.Stream.value_fieldList
-- The second part of the ring switch on the stream, and the stage: an honest prover's rounds of
-- the opening's sumcheck, trace packing and context, and the run of the stage on the proof's
-- opening stream. If the claims that the stage takes hold of the message and the stream starts
-- with what the honest prover writes, `RingSwitch.run` accepts and the packed claim holds, under
-- the conditions of the run: each nonce passes at the transcript that the run reaches, and the
-- sacrifice challenge sampled there is not zero.
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_traceValues
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.trace +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_trace
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.value_trace
assert_computable PQZcash.Hinoki.Complete.RingSwitch.switchOutput
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.switch +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.honest_switch
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.terminal_switchOutput
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.value_switch
assert_computable PQZcash.Hinoki.Complete.RingSwitch.Prover.ringSwitch +choice
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.run_accepts
-- The same for the stage that the verifier runs for a key (`Key.ringSwitch`, with `F128.mulFast`),
-- with the claim and context of the BitZ reduction: the setup of a key fits and its circuit is
-- well formed.
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.Key.ringSwitch_accepts

-- The readers of the opening's stream read back what an honest prover writes, for every oracle,
-- with the opening's records in the state: messages of a fixed width, field elements, digests, a
-- proof of work on an 8-byte nonce that passes at the transcript that the run reaches, and
-- sampled points.
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.pure
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.bind
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.modify
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.lift
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.pieces
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.fields
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.hashes
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.work
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.points
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_pure
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honestAt_bind
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_bind
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_modify
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_lift
assert_axioms PQZcash.Hinoki.Complete.BeepStream.length_flatten
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_pieces
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_fields
assert_axioms PQZcash.Hinoki.Complete.BeepStream.digestOf_toList
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_hashes
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_work
assert_axioms PQZcash.Hinoki.Complete.BeepStream.bytes_points
assert_axioms PQZcash.Hinoki.Complete.BeepStream.ok_points
assert_axioms PQZcash.Hinoki.Complete.BeepStream.length_points
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_points
-- The positions of a level: an honest prover sends nothing for them; the verifier's samples give
-- positions that increase and are rows of the table, and under the condition of the run (found
-- within the limit on samples) as many as the level asks for. The queries of a level accept an
-- honest prover's rows, digests and salts, and its Merkle check accepts at those positions.
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.positions
assert_axioms PQZcash.Hinoki.Complete.BeepStream.bytes_positions
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_positions
assert_axioms PQZcash.Hinoki.Complete.BeepStream.value_positions
assert_axioms PQZcash.Hinoki.Complete.Opening.length_levelSiblings
assert_axioms PQZcash.Hinoki.Complete.Opening.parentsOf_eq
assert_axioms PQZcash.Hinoki.Complete.Opening.length_allSiblings
assert_axioms PQZcash.Hinoki.Complete.Opening.openedRows_map
assert_computable PQZcash.Hinoki.Complete.Opening.Prover.queries +choice
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_queries
-- The folds of an opening level on the stream: an honest prover's evaluations and coefficients
-- for the points that the transcript sampled, its nonces, and nothing for the challenges. The
-- verifier accepts them under the conditions of the run (each nonce passes, and the very first
-- fold challenge is not zero), and what it reads is `honestFolds` of what it read.
assert_computable PQZcash.Hinoki.Complete.BeepStream.Prover.unless
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honest_unless
assert_computable PQZcash.Hinoki.Complete.Opening.deepRows
assert_axioms PQZcash.Hinoki.Complete.Opening.length_evaluationsOf
assert_computable PQZcash.Hinoki.Complete.Opening.Prover.fold
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_fold
assert_computable PQZcash.Hinoki.Complete.Opening.Prover.folds
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_folds
assert_axioms PQZcash.Hinoki.Complete.Opening.length_folds
assert_axioms PQZcash.Hinoki.Complete.Opening.value_folds
-- The rows of the two levels on the stream: the reader of the first level's rows reads an honest
-- prover's rows of the code at the sampled positions, and the reader of the final level's rows
-- reads its lanes without the omitted one and rebuilds the rows. The positions are as many as the
-- level asks for, under the condition of the run.
assert_axioms PQZcash.Hinoki.Complete.BeepStream.length_positions
assert_axioms PQZcash.Hinoki.Complete.BeepStream.length_flatten'
assert_computable PQZcash.Hinoki.Complete.Opening.Prover.firstRows
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_firstRows
assert_computable PQZcash.Hinoki.Complete.Opening.Prover.finalRows
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_finalRows
-- A law for a fixed rest of the opening's stream, for its last test that nothing is left; and the
-- honest prover's messages of an exchange are `Folded.honest` of them when each is the honest one
-- for what was read before it.
assert_axioms PQZcash.Hinoki.Complete.BeepStream.HonestAt.rest
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honestRest_bind
assert_axioms PQZcash.Hinoki.Complete.BeepStream.honestRest_leftover
assert_computable PQZcash.Hinoki.Complete.Opening.rowsAfter
assert_axioms PQZcash.Hinoki.Complete.Opening.secondRow_eq
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_folded
-- The opening's exchange on the stream: an honest prover's messages (those of `Folded.honest` for
-- what the exchange samples), the second root of the honest commitment, the honest openings at the
-- sampled positions, and the nonces. The exchange accepts them and leaves nothing of the stream,
-- under the conditions of the run, if the packed claim holds of the message, its binding values are
-- the message's evaluations, and its root is the honest commitment.
assert_computable PQZcash.Hinoki.Complete.Opening.Prover.secondPart +choice
assert_computable PQZcash.Hinoki.Complete.Opening.Prover.exchange +choice
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_fields_map
assert_axioms PQZcash.Hinoki.Complete.Opening.value_queries
assert_computable PQZcash.Hinoki.Complete.Opening.secondStep +choice
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_secondPart
assert_axioms PQZcash.Hinoki.Complete.Opening.length_codeRow
assert_axioms PQZcash.Hinoki.Complete.Opening.honest_exchange
-- The opening on its stream: `Beep.runExchange` accepts an honest prover's stream after the
-- header, for the binding points that the witness binding samples, if the claim's weights extend;
-- and the verifier's opening for a key accepts it, for the message that hides the data words under
-- the prover's pads, if the ring switch's claim holds of the data words.
assert_computable PQZcash.Hinoki.Complete.Opening.startOf
assert_axioms PQZcash.Hinoki.Complete.Opening.runExchange_accepts
assert_axioms PQZcash.Hinoki.Complete.Opening.Key.beepOpening_accepts
-- The conditions of the opening's completeness for a key: the levels of its policy (a computed
-- check, passed by the two small keys and by a key that passes the comparison with the Recovery
-- key's numbers), and the claim's weights extend if the proof's bytes find every scale.
assert_computable PQZcash.Hinoki.Beep.Policy.levelsCheck
assert_axioms PQZcash.Hinoki.Beep.Policy.levelsCheck_iff
assert_axioms PQZcash.Hinoki.Complete.Opening.smallKey_levelsCheck
assert_axioms PQZcash.Hinoki.Complete.Opening.falseKey_levelsCheck
assert_axioms PQZcash.Hinoki.Complete.Opening.levelsCheck_of_hasCounts
assert_axioms PQZcash.Hinoki.Complete.Opening.extend_of_findsScalesOf
-- The last two stages as `Key.verify` runs them: the ring switch leaves the packed claim of the
-- honest prover's run (`packedOf`), and the opening's honest prover writes after the ring switch's
-- for that claim. If the claims that the ring switch takes hold of the message, both stages accept
-- the honest stream, under the conditions of the two runs.
assert_computable PQZcash.Hinoki.Complete.RingSwitch.packedOf +choice
assert_computable PQZcash.Hinoki.Complete.ringSwitchSent +choice
assert_computable PQZcash.Hinoki.Complete.honestPacked +choice
assert_axioms PQZcash.Hinoki.Complete.honestPacked_fields
assert_computable PQZcash.Hinoki.Complete.openingSent +choice
assert_axioms PQZcash.Hinoki.Complete.Key.lastStages_accept
-- The verifier, from its fifth stage on: it accepts if its stages do; and for bytes on which its
-- run through the bit sumcheck accepts, if the fifth stage accepts with a claim that holds of the
-- committed message (`BitzStageAccepts`, a named hypothesis until the fifth stage's completeness)
-- and the opening stream is the honest prover's, `Key.verify` accepts.
assert_axioms PQZcash.Hinoki.Complete.Key.verify_of_stages
assert_axioms PQZcash.Hinoki.Complete.Key.verify_accepts_of_bitSumcheck
-- From the verifier's start on: the third and the fourth stage by `complete-front`'s theorems, the
-- fifth as the named hypothesis, the last two by `Key.lastStages_accept`, with the conditions of the
-- last two in one structure (`OpeningHonest`).
assert_axioms PQZcash.Hinoki.Complete.Key.verify_accepts_of_start
-- The whole verifier on the bytes of the honest proof, for a message of which the key's relation
-- holds (`Composition.relationOf`): the first two stages by `complete-front`'s start, for a proof
-- with the key's shape whose nonce passes.
assert_computable PQZcash.Hinoki.Complete.startTranscript +choice
assert_axioms PQZcash.Hinoki.Complete.Key.verify_accepts
-- The honest prover's proof as one value: the header, and the four streams in the verifier's order,
-- each from what the stages before it leave. A stage reads only its own stream and the fields
-- before it, so the stages before a stream return the same on the whole proof.
assert_computable PQZcash.Hinoki.Complete.bindingStub
assert_computable PQZcash.Hinoki.Complete.honestRoot +choice
assert_computable PQZcash.Hinoki.Complete.honestBindingValues +choice
assert_computable PQZcash.Hinoki.Complete.headerProof +choice
assert_computable PQZcash.Hinoki.Complete.startProof +choice
assert_computable PQZcash.Hinoki.Complete.reductionOf +choice
assert_axioms PQZcash.Hinoki.Complete.startTranscript_honestProof
assert_axioms PQZcash.Hinoki.Complete.pallasReduction_congr
assert_axioms PQZcash.Hinoki.Complete.bitSumcheck_congr
assert_axioms PQZcash.Hinoki.Complete.bitzReduction_congr
assert_axioms PQZcash.Hinoki.Complete.bitzSent_congr
assert_axioms PQZcash.Hinoki.Complete.honestColumns_lt
assert_axioms PQZcash.Hinoki.Complete.ringSwitchSent_congr
assert_axioms PQZcash.Hinoki.Complete.honestPacked_congr
assert_axioms PQZcash.Hinoki.Complete.circuitTranscript_congr
assert_axioms PQZcash.Hinoki.Complete.bindingPoints_congr
assert_axioms PQZcash.Hinoki.Complete.evaluationsAt_bindingPoints
assert_axioms PQZcash.Hinoki.Complete.honestProof_header
assert_axioms PQZcash.Hinoki.Complete.honestProof_streams
assert_axioms PQZcash.Hinoki.Complete.honestProof_eq
assert_axioms PQZcash.Hinoki.Complete.reductionProof_header
assert_axioms PQZcash.Hinoki.Complete.startTranscript_congr
-- The verifier accepts the bytes of the honest proof, under the conditions of the honest prover's
-- run and the fifth stage's hypothesis, for a message of which the key's relation holds.
assert_axioms PQZcash.Hinoki.Complete.Key.verify_accepts_honest
-- The checks of a key that the theorem takes: the fit of a setup's binary circuit, and at the small
-- key of the soundness side all four checks, by evaluation in the kernel.
assert_computable PQZcash.Hinoki.RingSwitch.Setup.circuitCheck
assert_axioms PQZcash.Hinoki.RingSwitch.Setup.circuitCheck_iff
assert_axioms PQZcash.Hinoki.Complete.smallKey_circuitCheck
assert_axioms PQZcash.Hinoki.Complete.smallKey_meets
-- What a key's setup holds: a circuit that `read?` returns has the section's gates and products,
-- so the masks of its sumcheck are a layer of its rounds and its gates are the key's.
assert_axioms PQZcash.Hinoki.RingSwitch.Circuit.counts_of_read?
assert_axioms PQZcash.Hinoki.Key.masks_of_ringSwitchSetup?
-- The claim that the fifth stage leaves has a weight for each mask of its transcript, from the
-- size of the product tree's mask weights, so `BitzStageAccepts` does not ask for it.
assert_axioms PQZcash.Hinoki.Bitz.size_maskWeights_claimOf
assert_axioms PQZcash.Hinoki.Key.masks_of_bitzReduction
-- How many bytes the honest prover of the ring switch writes: the start of the opening stream that
-- the key fixes (`BinaryMasks.proofLengths … |>.openingPrefix`).
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.bytes_bind
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_field
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_challenge_bytes
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_scalar
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_round
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_rounds_bytes
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_layer
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_binary
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_binding
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_reduce
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_fieldList
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_trace
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_switch
assert_axioms PQZcash.Hinoki.Complete.RingSwitch.length_ringSwitch
assert_axioms PQZcash.Hinoki.Complete.length_ringSwitchSent
-- How many siblings a Merkle multiproof carries: for increasing queried leaves below `2 ^ H`, the
-- siblings that the verifier's walk reads are within the key's bounds (`Beep.siblingBounds`).
assert_axioms PQZcash.Hinoki.Complete.Opening.unpaired_add_length
assert_axioms PQZcash.Hinoki.Complete.Opening.unpaired_le_length
assert_axioms PQZcash.Hinoki.Complete.Opening.siblingCount_add_length
assert_axioms PQZcash.Hinoki.Complete.Opening.iterate_parentPositions
assert_axioms PQZcash.Hinoki.Complete.Opening.length_iterate_bounds
assert_axioms PQZcash.Hinoki.Complete.Opening.length_iterate_top
assert_axioms PQZcash.Hinoki.Complete.Opening.siblingCount_mem_bounds
-- How many bytes the honest prover of the opening writes: BEEP's fixed bytes and a salt and the
-- siblings of each level's multiproof, so that the opening stream is one that the key takes.
assert_axioms PQZcash.Hinoki.Complete.Opening.bytes_bind
assert_axioms PQZcash.Hinoki.Complete.Opening.length_fields
assert_axioms PQZcash.Hinoki.Complete.Opening.length_hashes
assert_axioms PQZcash.Hinoki.Complete.Opening.length_work
assert_axioms PQZcash.Hinoki.Complete.Opening.length_fold
assert_axioms PQZcash.Hinoki.Complete.Opening.length_folds_bytes
assert_axioms PQZcash.Hinoki.Complete.Opening.length_queries
assert_axioms PQZcash.Hinoki.Complete.Opening.length_firstRows
assert_axioms PQZcash.Hinoki.Complete.Opening.length_finalRows
assert_axioms PQZcash.Hinoki.Complete.Opening.length_secondPart
assert_axioms PQZcash.Hinoki.Complete.Opening.length_exchange
assert_axioms PQZcash.Hinoki.Complete.Opening.sum_foldBytes
assert_axioms PQZcash.Hinoki.Complete.Opening.takes_exchange

/-! ## That a proof has one encoding (`PQZcash/Hinoki/Encoding.lean`, `Encoding/`) -/

-- The Pallas stream: every byte that the third stage's exchange consumes is absorbed by the
-- circuit transcript as it was read, a read consumes the canonical bytes of the element that it
-- returns, and the stage uses the stream up. So the stream of an accepted proof is the
-- concatenation of what the transcript absorbed in the stage, and fixed by it.
assert_axioms PQZcash.Hinoki.Encoding.bytes_of_pallasRead
assert_axioms PQZcash.Hinoki.Encoding.keeps_pallasReduce
assert_axioms PQZcash.Hinoki.Encoding.pallas_of_pallasReduction
assert_axioms PQZcash.Hinoki.Encoding.pallas_eq_of_pallasReduction

-- The reduction stream: the fifth stage absorbs a 2-byte nonce in 8 bytes and absorbs primes
-- that it sampled, so its stream is not what it absorbed; it is fixed by it. Two accepted runs
-- from states that agree, with comparable histories at the end, consumed the same bytes
-- (`Reads`), and the stage uses its stream up.
assert_axioms PQZcash.Hinoki.Encoding.Reads.bytes_eq
assert_axioms PQZcash.Hinoki.Encoding.reads_bitzRead
assert_axioms PQZcash.Hinoki.Encoding.reads_bitzNonce
assert_axioms PQZcash.Hinoki.Encoding.reads_sampleField
assert_axioms PQZcash.Hinoki.Encoding.reads_absorb
assert_axioms PQZcash.Hinoki.Encoding.bytes_of_bitzField
assert_axioms PQZcash.Hinoki.Encoding.reads_bitzExchange
assert_axioms PQZcash.Hinoki.Encoding.reduction_eq_of_runExchange

-- The ring switch's part of the opening stream: it reads with the readers of the fifth stage,
-- absorbs values that it computed, and expands a sampled seed with the keyed hash, which is the
-- same against the same oracles. Two accepted runs that leave the same transcript consumed the
-- same start of their opening streams.
assert_axioms PQZcash.Hinoki.Encoding.reads_sampleContext
assert_axioms PQZcash.Hinoki.Encoding.reads_binaryExchange
assert_axioms PQZcash.Hinoki.Encoding.reads_bindingExchange
assert_axioms PQZcash.Hinoki.Encoding.reads_batchExchange
assert_axioms PQZcash.Hinoki.Encoding.reads_traceExchange
assert_axioms PQZcash.Hinoki.Encoding.reads_ringSwitchReduce
assert_axioms PQZcash.Hinoki.Encoding.reads_ringSwitch
assert_axioms PQZcash.Hinoki.Encoding.opening_of_ringSwitchRun

-- The opening's part of the opening stream: it absorbs what it reads as it reads it, but for the
-- rows of the final level, which it absorbs with the left-out lane put back; those consumed the
-- absorbed lanes but that one. Two accepted runs that use their streams up and leave the same
-- transcript were on the same stream.
assert_axioms PQZcash.Hinoki.Encoding.reads_beepFinalRows
assert_axioms PQZcash.Hinoki.Encoding.reads_beepExchange
assert_axioms PQZcash.Hinoki.Encoding.rest_eq_of_runExchange

-- The whole proof: two byte strings that the verifier accepts for the same key and public inputs,
-- against the same oracles, from which it decoded the same frame and whose four stages that read
-- a stream absorbed the same, are the same bytes.
assert_axioms PQZcash.Hinoki.Encoding.of_verify
assert_axioms PQZcash.Hinoki.Encoding.eq_of_verify

/-! ## The verifier's own queries (`Soundness/Composition/Verifier/OwnQueries/`) -/

-- The start is two queries and the masked Pallas reduction is within a count of the key's
-- numbers, for every input (`OwnQueries/Pallas.lean`).
assert_computable PQZcash.Hinoki.OwnQueries.Pallas.reduceQueries
assert_computable PQZcash.Hinoki.OwnQueries.pallasReductionQueries
assert_axioms PQZcash.Hinoki.OwnQueries.queryBound_pallasReduction
assert_axioms PQZcash.Hinoki.OwnQueries.queryBound_startOfBytes
assert_axioms PQZcash.Hinoki.OwnQueries.queryBound_pallasOfBytes

-- The bit sumcheck, the BitZ reduction and the ring switch are within counts of the key's
-- numbers and of the limits on their samples, for every input
-- (`OwnQueries/BitSumcheck.lean`, `OwnQueries/Bitz.lean`, `OwnQueries/RingSwitch.lean`).
assert_computable PQZcash.Hinoki.OwnQueries.bitSumcheckQueries
assert_axioms PQZcash.Hinoki.OwnQueries.queryBound_bitSumcheckWithin
assert_computable PQZcash.Hinoki.OwnQueries.Bitz.exchangeQueries
assert_computable PQZcash.Hinoki.OwnQueries.bitzQueries
assert_axioms PQZcash.Hinoki.OwnQueries.queryBound_bitzReductionUsing
assert_computable PQZcash.Hinoki.OwnQueries.RingSwitch.reduceQueries
assert_computable PQZcash.Hinoki.OwnQueries.RingSwitch.runQueries
assert_computable PQZcash.Hinoki.OwnQueries.ringSwitchQueries
assert_axioms PQZcash.Hinoki.OwnQueries.queryBound_ringSwitchUsing

-- The BEEP opening is within a count of the key's policy and of the limit on the samples of a
-- level's positions, with the Merkle checks of its two levels, for every input
-- (`OwnQueries/Opening.lean`).
assert_axioms PQZcash.Hinoki.OwnQueries.Merkle.queryBound_verify
assert_computable PQZcash.Hinoki.OwnQueries.Beep.levelQueries
assert_computable PQZcash.Hinoki.OwnQueries.Beep.foldsQueries
assert_computable PQZcash.Hinoki.OwnQueries.Beep.exchangeQueries
assert_computable PQZcash.Hinoki.OwnQueries.openingQueries
assert_axioms PQZcash.Hinoki.OwnQueries.queryBound_beepOpeningWithin

-- The verifier's own count, the sum of those of its stages, bounds its queries for every input,
-- and an adversary's budget with it bounds the game's (`Verifier/OwnQueries.lean`).
assert_computable PQZcash.Hinoki.Key.ownQueriesWithin
assert_computable PQZcash.Hinoki.Key.ownQueries
assert_axioms PQZcash.Hinoki.Key.queryBound_verifyWithin
assert_axioms PQZcash.Hinoki.Key.queryBound_verify
assert_axioms PQZcash.Hinoki.Key.ownQueriesWithin_reading
assert_axioms PQZcash.Hinoki.Composition.queryBound_game

-- At a key with the Recovery key's numbers and bound bits the verifier's own count is 37,238 in
-- all (`Bound/OwnQueries.lean`): the one equation that ties the number in the top theorems,
-- which hold for an adversary with `(∑ i, qA i) + 37238 ≤ 2 ^ bits`, to the count of the model.
-- `hasBoundBits` (`Bound/KeyNumbers.lean`) is a program to run on the key, as `hasCounts` is,
-- and the key check reports it.
assert_computable PQZcash.Hinoki.Composition.Recovery.hasBoundBits
assert_axioms PQZcash.Hinoki.Composition.Recovery.bitz?_of_ringSwitchSetup?
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_ownQueries_eq

-- The binary circuit as halo2 holds it, and its writer
-- (`PQZcash/Hinoki/Relation/WriteBinary.lean`), and the round trip of the loader's reader on
-- what it writes
-- (`PQZcash/Hinoki/Relation/WriteBinaryRead.lean`): a section that halo2 wrote is counted in its
-- own bytes, so `binaryCounted` is a theorem for it.
assert_computable PQZcash.Hinoki.Relation.Binary.Circuit.write
assert_computable PQZcash.Hinoki.Relation.Binary.Circuit.section
assert_axioms PQZcash.Hinoki.Relation.Binary.readsAt_affine
assert_axioms PQZcash.Hinoki.Relation.Binary.readsAt_forIn_fold
assert_axioms PQZcash.Hinoki.Relation.Binary.readsAt_gate
assert_axioms PQZcash.Hinoki.Relation.Binary.endAt_afterDerived
assert_axioms PQZcash.Hinoki.Relation.Binary.reads_write
assert_axioms PQZcash.Hinoki.Relation.Binary.ofBytes_write
assert_axioms PQZcash.Hinoki.Relation.WrittenCompiled.compiled
assert_axioms PQZcash.Hinoki.Relation.parse_encode_of_written
assert_axioms PQZcash.Hinoki.Capture.key_of_exportKey_of_written
-- The small key's binary circuit, and one with a word addition, a binding and a placement, as
-- halo2 holds them (`PQZcash/Hinoki/Capture/WriteKeyWitness.lean`): their sections are the
-- writer's bytes, and the small key meets `Relation.WrittenCompiled`.
assert_computable PQZcash.Hinoki.Composition.Witness.smallBinary
assert_computable PQZcash.Hinoki.Composition.Witness.placedBinary
assert_axioms PQZcash.Hinoki.Composition.Witness.smallBinary_section
assert_axioms PQZcash.Hinoki.Composition.Witness.smallBinary_fits
assert_axioms PQZcash.Hinoki.Composition.Witness.placedBinary_section
assert_axioms PQZcash.Hinoki.Composition.Witness.placedBinary_fits
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_written
-- The groups of the gate sumcheck as halo2 makes them (`Layout::new`), and that
-- `Relation.gateGroups` is that (`PQZcash/Hinoki/Relation/WriteGroups.lean`).
assert_computable PQZcash.Hinoki.Relation.halo2GateGroups
assert_axioms List.splitBy_map
assert_axioms PQZcash.Hinoki.Relation.gateGroups_eq_halo2
-- The sixth stage's reading of a binary circuit that halo2 wrote
-- (`PQZcash/Hinoki/RingSwitch/WriteCircuit.lean`): `read?` finds the parts that were written.
assert_computable PQZcash.Hinoki.Relation.Binary.Equality.toStage
assert_computable PQZcash.Hinoki.RingSwitch.stagePlacement
assert_axioms PQZcash.Hinoki.RingSwitch.toUInt64LE!_toNat
assert_axioms PQZcash.Hinoki.RingSwitch.wordAt_eq
assert_axioms PQZcash.Hinoki.RingSwitch.skipGates_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.readPlacement_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.read?_section

/-! ## A proof of work of the circuit transcript in front of a challenge -/

-- The proof of work of the circuit transcript (`Transcript.checkCircuitWork`), in front of a
-- test (`PQZcash/Hinoki/Soundness/Composition/CircuitWork.lean`). The work hashes a sampled
-- seed with a nonce, and the challenge is sampled from the state after the seed and the nonce.
-- The event that a computation ends with a passed work and a test behind it that passes, and
-- no two answers that agree in their first 32 bytes, has a charge for each query
-- (`circuitWorkHit_charged`): `2 ^ -10` times the chance of the test, for a query that touches
-- the work of a state whose test can pass. The test of a challenge of the extension of the
-- fp64 field takes at most `attempts` samples, and has chance `attempts * n / 2 ^ 128` for
-- sets of `n` elements: a union over the samples. A run that asks the seed, the work and the samples has
-- the event in its log, or a seed came out with the 32 bytes that an earlier work query has,
-- which is the second of the eight events of two queries (`WorkGuess`, which has both proofs
-- of work). A class whose sets are empty outside the circuit proof's transcript charges a
-- query of that stage its term and any other query nothing (`Way.ofCircuitWorkFq2_stage`).
assert_axioms PQZcash.Hinoki.Composition.prefixOf_circuitWorkQuery
assert_axioms PQZcash.Hinoki.Composition.valid_afterCircuitWork
assert_axioms PQZcash.Hinoki.Composition.startsBlock_afterCircuitWork
assert_axioms PQZcash.Hinoki.Composition.afterCircuitWork_inj
assert_axioms PQZcash.Hinoki.Composition.valid_samples
assert_axioms PQZcash.Hinoki.Composition.eq_of_samplesAfter
assert_axioms PQZcash.Hinoki.Composition.not_samplesAfter_circuitWorkQuery
assert_axioms PQZcash.Hinoki.Composition.not_samplesAfter_seedQuery
assert_axioms PQZcash.Hinoki.Composition.chance_circuitWorkTail_le
assert_axioms PQZcash.Hinoki.Composition.chance_circuitWorkThen_le
assert_axioms PQZcash.Hinoki.Composition.runTables_circuitWorkThen
assert_axioms PQZcash.Hinoki.Composition.mem_queries_circuitWorkThen
assert_axioms PQZcash.Hinoki.Composition.eq_of_touchesCircuitWork
assert_axioms PQZcash.Hinoki.Composition.mem_circuitWorkStarts
assert_axioms PQZcash.Hinoki.Composition.circuitWorkHit_charged
assert_axioms PQZcash.Hinoki.Composition.circuitWork_notMem_keys
assert_axioms PQZcash.Hinoki.Composition.circuitWorkHit_logFrom
assert_axioms PQZcash.Hinoki.Composition.samplesAfter_of_reaches_fq2Test
assert_axioms PQZcash.Hinoki.Composition.chance_fq2Test_le
assert_axioms PQZcash.Hinoki.Composition.Way.ofCircuitWorkFq2_stage
assert_axioms PQZcash.Hinoki.Composition.Way.ofCircuitWorkFq2_bad

-- The fourth stage's rounds behind their proofs of work
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/BitStates.lean` and `BitSumcheck.lean`): an
-- accepted proof of work of a round asked the sample of its seed and the hash that passes, and
-- left the state after the nonce. The reading of the committed message, from the log before
-- the first query that touches the test of a round, is that of the run, or one of the eight
-- events of two queries happened. So the term of a round has its work
-- (`Counts.bitSumcheck`), and the terms of the Recovery key sum to less than `218 / 2 ^ 128`.
assert_axioms PQZcash.Hinoki.Composition.asked_lift_transcript
assert_axioms PQZcash.Hinoki.Composition.checkWork_state
assert_axioms PQZcash.Hinoki.Composition.context_of_pallas
assert_axioms PQZcash.Hinoki.Composition.holdsProof_of_bitSumcheck
assert_axioms PQZcash.Hinoki.Composition.message_or_pair_of_touchesCircuitWork

-- The queries that a class counts (`PQZcash/Oracle/Charge.lean`,
-- `PQZcash/Hinoki/Soundness/Composition/Counted.lean`). `ChargeBound P A n` says that a
-- computation asks at most `n` queries with a property on every path. The potential method
-- holds with that count, when a query without the property does not raise the potential. A
-- computation that asks more before each query has the count of its own queries, if what it
-- asks first is without the property. For the verifier the property is `Counted`: not a query
-- to the transcript oracle in the context of the witness binding, where the binding points are
-- sampled.
-- An event of a log has a charge for each query (`Charged`) when a potential of logs is 0 at
-- the empty log, at least 1 at a log with the event, and a fresh answer raises it by the
-- charge of its query at most. The charges of a list of events add up, a family of tests has
-- the charge of the tests that a query starts, and the chance of the event is at most the
-- number of queries with a property times the largest charge, if the other queries are
-- charged nothing. `stageOf log x` is the stage that a query to the transcript oracle can
-- start a test of, as the context of the stage's transcript: its own context, or for the hash
-- of a proof of work the context of the digest that the log has for its first 32 bytes. A
-- class of one stage (`Way.OfStage`) charges a query of the stage its term and any other
-- query nothing. The product for a proof of work has the form with a charge
-- (`workHit_charged`), and the form with a budget follows from it.
-- A stage samples its challenges from one transcript, one after the other, so the states that
-- they are sampled from are at different places of it
-- (`PQZcash/Hinoki/Soundness/Composition/Place.lean`). `placeOf place log x` is the place of
-- the block that a query touches: a query touches the block of one proof of work, whatever
-- the sizes of the blocks, unless two digests in the log agree in their first 32 bytes.
-- Events that charge the queries of one stage at different places charge a query of the stage
-- the largest of their charges together, and not the sum (`charged_of_places`). A class of
-- blocks whose sets are empty outside one stage and one place charges the queries of the
-- stage at that place (`Way.ofWorkBlocks_place`).
assert_axioms PQZcash.Oracle.MultiOracleComp.ChargeBound.mono
assert_axioms PQZcash.Oracle.MultiOracleComp.ChargeBound.bind
assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.chargeBound
assert_axioms PQZcash.Oracle.MultiOracleComp.ChargeBound.intercept
assert_axioms PQZcash.Oracle.MultiOracleComp.potential_charge_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.Charged.mono
assert_axioms PQZcash.Oracle.MultiOracleComp.Charged.or
assert_axioms PQZcash.Oracle.MultiOracleComp.Charged.exists_mem
assert_axioms PQZcash.Oracle.MultiOracleComp.Charged.prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.Charged.queries_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.tests_charged
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_charged
assert_axioms PQZcash.Hinoki.Composition.not_counted_sampleQuery
assert_axioms PQZcash.Hinoki.Composition.stageOf_sampleQuery
assert_axioms PQZcash.Hinoki.Composition.stageOf_circuitWorkQuery
assert_axioms PQZcash.Hinoki.Composition.stageOf_of_not_counted
assert_axioms PQZcash.Hinoki.Composition.stageCharge_le
assert_axioms PQZcash.Hinoki.Composition.stageCharge_of_stageOf
assert_axioms PQZcash.Hinoki.Composition.stageCharge_of_ne
assert_axioms PQZcash.Hinoki.Composition.stageCharge_add
assert_axioms PQZcash.Hinoki.Composition.stageCharge_add_add_le
assert_axioms PQZcash.Hinoki.Composition.sum_map_stageCharge
assert_axioms PQZcash.Hinoki.Composition.Way.OfStage.le
assert_axioms PQZcash.Hinoki.Composition.Way.charged_of_ofStage
assert_axioms PQZcash.Hinoki.Composition.stageOf_workQuery
assert_axioms PQZcash.Hinoki.Composition.stageOf_of_touchesWork
assert_axioms PQZcash.Hinoki.Composition.workHit_charged
assert_axioms PQZcash.Hinoki.Composition.bound_bytes16_error
assert_axioms PQZcash.Hinoki.Composition.placeOf_of_touchesWork
assert_axioms PQZcash.Hinoki.Composition.placeCharge_of
assert_axioms PQZcash.Hinoki.Composition.placeCharge_le_stageCharge
assert_axioms PQZcash.Hinoki.Composition.sum_map_placeCharge_le
assert_axioms PQZcash.Hinoki.Composition.charged_of_places
assert_axioms PQZcash.Hinoki.Composition.Way.ofWorkBlocks_place

-- The fourth and the sixth stage charge the queries of their own transcripts. A mix or a round
-- of the fourth stage has a datum only for a state of the circuit proof's transcript, and its
-- proofs of work hash in a context of that transcript alone; the families of blocks of the
-- sixth stage and the weights of the bound bits have sets only for states of the ring switch's
-- transcript. So each of their classes charges a query of its stage its term, and any other
-- query nothing, and the chance of a class by the number of queries follows.
assert_axioms PQZcash.Hinoki.Composition.MixAt.context
assert_axioms PQZcash.Hinoki.Composition.RoundAt.context
assert_axioms PQZcash.Hinoki.Composition.mixWay_stage
assert_axioms PQZcash.Hinoki.Composition.roundWay_stage
assert_axioms PQZcash.Hinoki.Composition.bitSumcheckTies_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.switchWays_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.switchTies_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsWays_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.binaryWays_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.binaryTies_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.ringSwitchTies_stage
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.sixthTies_stage

-- A query of the game counts for one stage. The game that asks for the binding points first
-- has at most as many counted queries as the game has queries (`chargeBound_pointsFirst`), and
-- the classes of the fourth, the fifth and the sixth stage charge only the queries of their own
-- stage (`bitSumcheckTies_stage`, `bitzStageTies_charged`, `sixthTies_stage`): they have no set
-- for a state outside the context of the stage's transcript. The charges of two events add up
-- (`Charged.or`), and the charges of three different stages add up to the largest of the three
-- at most, for any query (`stageCharge_add_add_le`). The fourth and the sixth stage charge a
-- query of the stage the sum of their terms. The fifth charges `Counts.bitzError`, which is at
-- most the sum of its terms (`Counts.bitzError_le`): its rounds, joins and last block are
-- sampled at different places of the transcript, so a query is charged the largest of their
-- terms. So the chance that the log is bad in a class of one of the three stages is at most
-- the number of the game's queries times the largest of the three charges
-- (`Counts.stageError`). The verifier's error (`verifierError`, `Counts.error`) has that count
-- for the three stages and the budget, with two more queries for each query to the transcript
-- oracle, for the terms of the third stage and of the opening and the events of two queries.
-- It is at most the formula at the budget and all the terms. At the Recovery key's numbers
-- the fifth stage charges a query `2441 / 2 ^ 136` at most, which is less than
-- `10 / 2 ^ 128`, the largest of the three charges is the fourth stage's sum,
-- `6433 / 2 ^ 136`, the terms that count the budget sum to between `13 / 2 ^ 128` and
-- `14 / 2 ^ 128`, a query costs at most `116 / 2 ^ 128` for up to `2 ^ 121` queries, and more
-- than `1 / 2 ^ 122` when every query is to the transcript oracle: the level for a query is
-- 121.
assert_axioms PQZcash.Hinoki.Composition.chargeBound_samplePoints
assert_axioms PQZcash.Hinoki.Composition.chargeBound_bindingPre
assert_axioms PQZcash.Hinoki.Composition.chargeBound_pointsFirst
assert_computable PQZcash.Hinoki.Composition.Counts.thrice
assert_computable PQZcash.Hinoki.Composition.Counts.stageError +choice
assert_computable PQZcash.Hinoki.Composition.Counts.error +choice
assert_computable PQZcash.Hinoki.Composition.verifierError +choice
assert_axioms PQZcash.Hinoki.Composition.Counts.error_zero_add
assert_axioms PQZcash.Hinoki.Composition.Counts.bitzError_le
assert_axioms PQZcash.Hinoki.Composition.Counts.error_le_epsilon
assert_axioms PQZcash.Hinoki.Composition.verifierError_eq
assert_axioms PQZcash.Hinoki.Composition.verifierError_zero_add
assert_axioms PQZcash.Hinoki.Composition.verifierError_le_epsilon
assert_axioms PQZcash.Hinoki.Composition.bound_max
assert_axioms PQZcash.Hinoki.Composition.sum_bound_ways
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzTies_charged
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzStageTies_charged
assert_axioms PQZcash.Hinoki.Composition.Recovery.sum_thrice
assert_axioms PQZcash.Hinoki.Composition.Recovery.bitzError_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.stageError_eq
assert_axioms PQZcash.Hinoki.Composition.Recovery.error_le_of_pairs
assert_axioms PQZcash.Hinoki.Composition.Recovery.lt_error
-- The gates and the bindings that the sixth stage reads of a binary circuit that halo2 wrote are
-- the structure's (`PQZcash/Hinoki/Soundness/BinaryGates/Written.lean`), and so the binary half
-- of the soundness theorem's relation is a statement about the structure
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/Written.lean`).
assert_computable PQZcash.Hinoki.Relation.Binary.Wire.value
assert_computable PQZcash.Hinoki.Relation.Binary.Affine.value
assert_computable PQZcash.Hinoki.Relation.Binary.deriveValues
assert_computable PQZcash.Hinoki.Relation.Binary.Gate.error
assert_computable PQZcash.Hinoki.Relation.Binary.Circuit.slotValues
assert_computable PQZcash.Hinoki.Relation.Binary.Circuit.slotAddress
assert_computable PQZcash.Hinoki.Composition.Witness.placedBinaryStage
assert_axioms PQZcash.Hinoki.RingSwitch.wires_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.wiresTagged_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.wiresPlain_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.form_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.derive_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.reads_bytes
assert_axioms PQZcash.Hinoki.RingSwitch.readGates_error
assert_axioms PQZcash.Hinoki.RingSwitch.gatesHold_iff
assert_axioms PQZcash.Hinoki.RingSwitch.bindingsHold_iff
assert_axioms PQZcash.Hinoki.Composition.binaryHolds_iff_written
assert_axioms PQZcash.Hinoki.Composition.Witness.smallBinary_stage
assert_axioms PQZcash.Hinoki.Composition.Witness.placedBinaryStage_fits
assert_axioms PQZcash.Hinoki.Composition.Witness.placedBinaryStage_stage
assert_axioms PQZcash.Hinoki.Composition.Witness.placedBinaryStage_holds_iff
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_binaryHolds_iff

/-! ## Soundness with the message given by an extractor -/

-- An event of a computation and its own log is bounded by an event of another, run by run
-- (`PQZcash/Oracle/Logged.lean`).
assert_computable PQZcash.Oracle.MultiOracleComp.logged
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_logged
assert_axioms PQZcash.Oracle.MultiOracleComp.outcome_logged
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_tables_log

-- The extractor (`Beep.Join.messageOfBytes`) is computed in every step: the word, the binding
-- points and the data words are read from the log by functions, and the committed message is
-- the first candidate that a search through every message of the length meets
-- (`PQZcash/Hinoki/Soundness/Beep/Search.lean`). The search counts through the `2 ^ 128` words
-- for each element, and goes through no `Fintype F128`; it is a function, not a decoder that one
-- could run at a policy's sizes. What it returns is a candidate, and if there is one it returns
-- one. `Beep.committedRow`, `Beep.committedWord` and `Beep.Join.pointsOf` are pinned as computed
-- above, with their files. `Beep.committed` takes no choice: `Coding.agreement` counts a
-- `Finset`, whose proofs do, so it counts along a list (`Beep.countAgreement`). The three
-- messages take `+choice` only through `Beep.committedWord`: CompPoly's decoding of a field
-- element from bytes (`ByteCodec F128`) has it in its proofs, which the row of a leaf reads.
assert_computable PQZcash.Hinoki.Beep.findBelow
assert_axioms PQZcash.Hinoki.Beep.findBelow_spec
assert_axioms PQZcash.Hinoki.Beep.isSome_findBelow
assert_axioms PQZcash.Hinoki.Beep.fieldOfNat_toNat
assert_computable PQZcash.Hinoki.Beep.findF128
assert_axioms PQZcash.Hinoki.Beep.findF128_spec
assert_axioms PQZcash.Hinoki.Beep.isSome_findF128
assert_computable PQZcash.Hinoki.Beep.findMessage
assert_axioms PQZcash.Hinoki.Beep.findMessage_spec
assert_axioms PQZcash.Hinoki.Beep.isSome_findMessage
assert_computable PQZcash.Hinoki.Beep.countAgreement
assert_axioms PQZcash.Hinoki.Beep.countAgreement_eq
assert_computable PQZcash.Hinoki.Beep.isCandidate
assert_axioms PQZcash.Hinoki.Beep.isCandidate_iff
assert_computable PQZcash.Hinoki.Beep.committed
assert_axioms PQZcash.Hinoki.Beep.mem_candidates_of_committed
assert_axioms PQZcash.Hinoki.Beep.isSome_committed
assert_computable PQZcash.Hinoki.Beep.Join.dataAt
assert_computable PQZcash.Hinoki.Beep.Join.dataOf
assert_computable PQZcash.Hinoki.Beep.Join.messageOf +choice
assert_computable PQZcash.Hinoki.Beep.Join.messageOfLog +choice
assert_computable PQZcash.Hinoki.Beep.Join.messageOfBytes +choice

-- The message and the bits that are read before a challenge, from the log before it and the
-- state that the challenge is sampled from, are computed too (`Verifier/Reading.lean`,
-- `Verifier/BitSumcheck.lean`): they call the extractor's message, and have its flag.
assert_computable PQZcash.Hinoki.Composition.messageAt +choice
assert_computable PQZcash.Hinoki.Composition.bitsAt +choice

-- The extractor reads the same message from the log of the game and from the log of the game
-- that asks for the binding points first, for an accepted run (`Verifier/Extract.lean`).
assert_axioms PQZcash.Hinoki.Composition.entriesOf_cons_of_ne
assert_axioms PQZcash.Hinoki.Composition.entriesOf_cons_self
assert_axioms PQZcash.Hinoki.Composition.isSome_dlookup_iff
assert_axioms PQZcash.Hinoki.Composition.entriesOf_record_filter
assert_axioms PQZcash.Hinoki.Composition.entriesOf_record_eq
assert_axioms PQZcash.Hinoki.Composition.entriesOf_logOf_pointsFirst
assert_axioms PQZcash.Hinoki.Composition.digestAt_congr
assert_axioms PQZcash.Hinoki.Composition.committedWord_congr
assert_axioms PQZcash.Hinoki.Composition.messageOfBytes_pointsFirst

-- The top theorems with the extractor's message: each old statement follows from its new form
-- by monotonicity of the event.
assert_axioms PQZcash.Hinoki.Composition.ReductionsAsking.breaks_of_accepts_committed
assert_axioms PQZcash.Hinoki.Composition.ReductionsAsking.committed_prob_le
assert_axioms PQZcash.Hinoki.Composition.soundness_of_tied_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_tied_bits_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_tied_pallas_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_tied_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_instance_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.verify_soundness_read_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.Limits.verify_soundness_or_limit_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_extract_prob_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_extract_prob_le_of_queries
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_read_extract_prob_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_or_limit_extract_prob_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_or_limit_read_extract_prob_le_of_queries
assert_axioms PQZcash.Hinoki.Composition.Witness.smallKey_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.verify_soundness_or_limit_read_extract_prob_le_of_adversary

-- With no limit met, the verifier within larger limits asks the queries of the model's, in the
-- same order (the agreement relations carry the queries), so the two games have one log, and
-- the theorems within larger limits have their forms with the extractor's message.
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_sampleOr_of_some
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_prime_succ_of_new
assert_axioms PQZcash.Hinoki.Composition.Limits.asked_positions_of_le
assert_axioms PQZcash.Hinoki.Composition.Limits.logFrom_verifyWithin_of_not_limitMet
assert_axioms PQZcash.Hinoki.Composition.Limits.verifyWithin_soundness_extract_prob_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_extract_prob_le_of_check
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_read_extract_prob_le_of_queries

/-! ## The top theorem: a reduction, and the chance of a break -/

-- Against any functions, with no chance and no bound on the queries: if the verifier within
-- larger limits accepts, the statement holds of the extractor's message, or the log of the
-- model's game that asks for the binding points first holds a break, an answer in the set that a
-- class fixes from the log before it, an event of two answers, or a limit met
-- (`Composition/Verifier/Reduction.lean`, `Bound/Reduction.lean`). The chance of a break is its
-- own theorem, and the top theorem follows from the two by comparing the games against the same
-- functions: for an adversary with `(∑ i, qA i) + 37238 ≤ 2 ^ bits`, the verifier within larger
-- limits accepts a statement that does not hold of the extractor's message with probability at
-- most `1 / 2 ^ (121 - bits)`. A limit met in the log of the game is met in the log that asks
-- more.
assert_axioms PQZcash.Hinoki.Composition.Tied.relation_or_breaks
assert_axioms PQZcash.Hinoki.Composition.Passed.of_keys
assert_axioms PQZcash.Hinoki.Composition.limitMet_of_keys
assert_axioms PQZcash.Hinoki.Composition.limitMet_logOf
assert_axioms PQZcash.Hinoki.Composition.Tied.breaks_or_limit_prob_le
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_read_reduction_capstone
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_read_breaks_prob_le_of_adversary
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_read_extract_prob_le_of_adversary
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_read_prob_le_of_adversary

-- Finders (`Composition/Verifier/BreakData.lean`, `Oracle/Scan.lean`): a finder gives a property
-- of a log its witnesses and a computed scan; the scans of a bad answer by a `Bool` test, of a
-- list of such classes, and of two answers that agree are computed, and find one exactly when
-- the property holds. Three of the eight events of `pairEvents` are two answers that agree, and
-- have their finders.
assert_axioms PQZcash.Oracle.OracleSpec.Log.HitAt.hits
assert_computable PQZcash.Oracle.OracleSpec.Log.findHit
assert_axioms PQZcash.Oracle.OracleSpec.Log.isSome_findHit_iff
assert_axioms PQZcash.Oracle.OracleSpec.Log.hits_iff_nonempty_hitAt
assert_computable PQZcash.Oracle.OracleSpec.Log.findClassHit
assert_axioms PQZcash.Oracle.OracleSpec.Log.isSome_findClassHit_iff
assert_computable PQZcash.Oracle.OracleSpec.Log.entriesOf
assert_axioms PQZcash.Oracle.OracleSpec.Log.mem_entriesOf
assert_axioms PQZcash.Oracle.OracleSpec.Log.CollisionAt.hasProjCollision
assert_computable PQZcash.Oracle.OracleSpec.Log.findProjCollision
assert_axioms PQZcash.Oracle.OracleSpec.Log.isSome_findProjCollision_iff
assert_axioms PQZcash.Oracle.OracleSpec.Log.hasCollision_iff_hasProjCollision
assert_computable PQZcash.Oracle.OracleSpec.Log.findCollision
assert_axioms PQZcash.Oracle.OracleSpec.Log.isSome_findCollision_iff
assert_axioms PQZcash.Hinoki.Composition.Finder.isSome_find_iff
assert_computable PQZcash.Hinoki.Composition.Finder.ofHits
assert_computable PQZcash.Hinoki.Composition.Finder.ofProjCollision
assert_computable PQZcash.Hinoki.Composition.Finder.ofCollision
assert_computable PQZcash.Hinoki.Composition.transcriptHalfFinder
assert_computable PQZcash.Hinoki.Composition.saltedLeafFinder
assert_computable PQZcash.Hinoki.Composition.nodeFinder

/-! ## The opening's sets made explicit, with tests that are computed -/

-- The sets of the opening's challenges are the explicit sets of the analysis
-- (`Beep.Join.setsOf` is `Beep.Analysis.sets`), so they can be tested; the lemmas that bound them
-- take that the key's policy is within the ranges.
assert_axioms PQZcash.Hinoki.Beep.Analysis.ranges_of_policy?

-- Tests that are computed for the sets of the opening whose list is that of the first level's
-- word (`Soundness/Beep/Tests.lean`): membership in the list, in the binding set (a search for
-- two messages of the list with the same evaluations) and in the set of a batch (a search for a
-- message that the batch lets through). Each is a search through every message: a program, not
-- a decoder that one could run. The class of the binding points has its test computed, equal to
-- `bindingAccept` at every argument (`Opening/BindingTest.lean`).
assert_computable PQZcash.Hinoki.Beep.inListOf
assert_axioms PQZcash.Hinoki.Beep.inListOf_iff
assert_computable PQZcash.Hinoki.Beep.bindingSetTest
assert_axioms PQZcash.Hinoki.Beep.bindingSetTest_iff
assert_computable PQZcash.Hinoki.Beep.batchSetTest
assert_axioms PQZcash.Hinoki.Beep.batchSetTest_iff
assert_computable PQZcash.Hinoki.Beep.listBatchSetTest
assert_axioms PQZcash.Hinoki.Beep.listBatchSetTest_iff
assert_computable PQZcash.Hinoki.Composition.Opening.bindingRootSeed?
assert_axioms PQZcash.Hinoki.Composition.Opening.bindingRootSeed?_bindingState
assert_computable PQZcash.Hinoki.Composition.Opening.bindingAcceptTest
assert_axioms PQZcash.Hinoki.Composition.Opening.bindingAcceptTest_eq
-- The tests of the classes of the fifth stage. The product tree's sets are tested by
-- the data of the state, read back from its history (`treeData?`), and each class of blocks has
-- the computed twin of its argument (`blockAccept`), for any reading that is computed. The
-- `+choice` comes from the proof fields of CompPoly's `Semigroup` and `Ring` instances of
-- `ConcreteBF128Ghash` (`F128`), which the generic functions of the product tree reach
-- (`extension`, `subtree`, `weighted`, `^`); nothing computed calls `Classical.choice`.
assert_computable PQZcash.Hinoki.Composition.BitzTie.takeSampled
assert_computable PQZcash.Hinoki.Composition.BitzTie.parseRound
assert_computable PQZcash.Hinoki.Composition.BitzTie.parseRounds
assert_computable PQZcash.Hinoki.Composition.BitzTie.parseLayer
assert_computable PQZcash.Hinoki.Composition.BitzTie.parseLayers
assert_computable PQZcash.Hinoki.Composition.BitzTie.treeLength
assert_computable PQZcash.Hinoki.Composition.BitzTie.treeCandidate
assert_computable PQZcash.Hinoki.Composition.BitzTie.TreeData.shapedTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.treeData?
assert_computable PQZcash.Hinoki.Composition.BitzTie.dataSetTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.TreeData.placedTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.hitsTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.blockAccept
assert_computable PQZcash.Hinoki.Composition.BitzTie.pointBadTest +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.joinBadTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.batchBadTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.sacrificeSetTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.roundValue +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.roundSetAtTest +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.joinSetAtTest +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.rootTargetsTest +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.roundTargetsTest +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.tauTargetsTest
assert_computable PQZcash.Hinoki.Composition.BitzTie.joinTargetsTest +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.batchTargetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.BitzTie.takeSampled_map
assert_axioms PQZcash.Hinoki.Composition.BitzTie.parseRound_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.parseRounds_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.parseLayer_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.parseLayers_entries
assert_axioms PQZcash.Hinoki.Composition.BitzTie.TreeData.shapedTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treeCandidate_history
assert_axioms PQZcash.Hinoki.Composition.BitzTie.treeData?_eq_some_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.dataSetTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.TreeData.placedTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.hitsTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.blockAccept_eq
assert_axioms PQZcash.Hinoki.Composition.BitzTie.pointBadTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.joinBadTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.batchBadTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.sacrificeSetTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.generator_ne_zero
assert_axioms PQZcash.Hinoki.Composition.BitzTie.generator_ne_one
assert_axioms PQZcash.Hinoki.Composition.BitzTie.eval_roundPolynomial
assert_axioms PQZcash.Hinoki.Composition.BitzTie.eq_of_three_points
assert_axioms PQZcash.Hinoki.Composition.BitzTie.roundSetAtTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.joinSetAtTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.rootTargetsTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.roundTargetsTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.tauTargetsTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.joinTargetsTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.batchTargetsTest_iff
-- The computed twin of the argument of the class of the primes (`primeAccept`). The
-- `+choice` comes from Mathlib's `Nat.minFac`, under `Nat.Prime`'s decision and
-- `Nat.primeFactorsList`: its well-founded recursion is justified with a proof that uses it.
assert_computable PQZcash.Hinoki.Composition.BitzTie.primeSetTest +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.primeList +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.primeCount +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.primeAcceptTest +choice
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primeSetTest_iff
assert_axioms PQZcash.Hinoki.Composition.BitzTie.mem_primeList
assert_axioms PQZcash.Hinoki.Composition.BitzTie.ncard_primeSet_fin
assert_axioms PQZcash.Hinoki.Composition.BitzTie.primeAcceptTest_eq

/-! ## Computed tests of the sets of the third and the fourth stage -/

-- The test of `agreeSet`, through the values of the two polynomials
-- (`PQZcash/Polynomial/AgreeTest.lean`).
assert_computable PQZcash.Polynomial.agreeTest
assert_axioms PQZcash.Polynomial.eq_iff_eval_points
assert_axioms PQZcash.Polynomial.agreeTest_iff

-- The tests of the sets of the third stage's sacrifices
-- (`Composition/Verifier/PallasSacrificeTest.lean`). `+choice`: every operation of the Pallas
-- base field reaches the proof fields of its `Field` instance, which use `Classical.choice`
-- (`a - b` alone does); nothing that is computed uses it.
assert_computable PQZcash.Hinoki.Composition.sacrificeQuotient +choice
assert_axioms PQZcash.Hinoki.Composition.mem_sacrificeSet_iff
assert_computable PQZcash.Hinoki.Composition.ownSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.ownSetsTest_iff
assert_computable PQZcash.Hinoki.Composition.batchSacrificeSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.batchSacrificeSetsTest_iff

-- The test of the sets of a coordinate of the point that batches the equations, through the
-- data that the state's history gives back (`Composition/Verifier/PointTest.lean`); `equationsAt`
-- is computed. `+choice` as for the sacrifices: the Pallas field's instance; for
-- `headerOnly`, the type `Fp64.Fq2` of a bit sumcheck's rounds (`[] : List BitRound` alone has it).
assert_computable PQZcash.Hinoki.Composition.equationsAt +choice
assert_computable PQZcash.Hinoki.Composition.cellOf? +choice
assert_axioms PQZcash.Hinoki.Composition.cellOf?_cellBytes
assert_axioms PQZcash.Hinoki.Composition.mapM_cellOf?_cellBytes
assert_computable PQZcash.Hinoki.Composition.inputsParses +choice
assert_axioms PQZcash.Hinoki.Composition.mem_inputsParses
assert_computable PQZcash.Hinoki.Composition.sampledBlock?
assert_axioms PQZcash.Hinoki.Composition.sampledBlock?_firstBytes
assert_axioms PQZcash.Hinoki.Composition.mapM_sampledBlock?
assert_computable PQZcash.Hinoki.Composition.absorbed?
assert_axioms PQZcash.Hinoki.Composition.mapM_absorbed?
assert_computable PQZcash.Hinoki.Composition.vec32?
assert_axioms PQZcash.Hinoki.Composition.vec32?_toList
assert_computable PQZcash.Hinoki.Composition.headerOnly +choice
assert_computable PQZcash.Hinoki.Composition.pointCandidates +choice
assert_axioms PQZcash.Hinoki.Composition.of_mem_pointCandidates
assert_axioms PQZcash.Hinoki.Composition.length_le_inputsMessages
assert_axioms PQZcash.Hinoki.Composition.getD_six
assert_axioms PQZcash.Hinoki.Composition.exists_pointCandidates
assert_computable PQZcash.Hinoki.Composition.zeroBelowTest +choice
assert_axioms PQZcash.Hinoki.Composition.zeroBelowTest_iff
assert_computable PQZcash.Hinoki.Composition.foldTest +choice
assert_axioms PQZcash.Hinoki.Composition.foldTest_iff
assert_computable PQZcash.Hinoki.Composition.pointSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.pointSetsTest_iff

/-! ## The tests of the sixth stage's classes -/

-- Tests that are computed of the sets of the binary gates and of the ring switch
-- (`PQZcash/Hinoki/Soundness/BinaryGates/Tests.lean`,
-- `PQZcash/Hinoki/Soundness/RingSwitch/Tests.lean`), each with the lemma that it decides its set.
-- `+choice` where a test takes a power or a sum in the field: `Monoid.npow` and `Finset.sum` of
-- `F128` are projections of its field instance, whose proof fields depend on `Classical.choice`;
-- nothing that is computed does (a product alone, as in `sacrificeSetTest`, needs no flag).
assert_computable PQZcash.Hinoki.RingSwitch.Gates.sacrificeSetTest
assert_computable PQZcash.Hinoki.RingSwitch.Gates.joinSetTest +choice
assert_computable PQZcash.Hinoki.RingSwitch.Gates.hyperplaneTest +choice
assert_computable PQZcash.Hinoki.RingSwitch.Gates.roundSetTest +choice
assert_computable PQZcash.Hinoki.RingSwitch.Gates.gateSetTest +choice
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.sacrificeSetTest_iff
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.joinSetTest_iff
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.hyperplaneTest_iff
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.roundSetTest_iff
assert_axioms PQZcash.Hinoki.RingSwitch.Gates.gateSetTest_iff
assert_computable PQZcash.Hinoki.RingSwitch.Packing.batchSetTest +choice
assert_computable PQZcash.Hinoki.RingSwitch.Packing.scalarSetTest +choice
assert_computable PQZcash.Hinoki.RingSwitch.Packing.weightSetTest +choice
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.batchSetTest_iff
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.scalarSetTest_iff
assert_axioms PQZcash.Hinoki.RingSwitch.Packing.weightSetTest_iff
-- The tests of the blocks of the sixth stage
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Tests.lean`): the test of the set
-- of each family on the data of its lead, and the computed twins of `Blocks.accept` from a replay.
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.acceptOf
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.acceptOf_eq_ofWork
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Blocks.acceptOf_eq_ofPlain
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundSetAfterTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.roundSetAfterTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.gatesMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.gatesMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.productMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.productMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.tauMemTest
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.tauMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.joinMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.joinMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fourMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fourMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.betaMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.betaMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.roundMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.deltaMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.deltaMemTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.etaMemTest +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.etaMemTest_iff
-- The computed twin of `weightsAccept` from a replay of the seed's lead
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/WeightsTest.lean`), and the target
-- of its hyperplane, whose `noncomputable` mark is dropped.
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.weightsTarget +choice
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.weightsAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsAcceptOf_eq
-- The data of each lead of the sixth stage read back from the last entries of a state
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Decode.lean`, `DecodeSwitch.lean`):
-- the spells that are computed, the functions of the state, and the lemmas that a run of the
-- lead has the data that they read.
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.Spell.bind
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.Spell.skip
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.of_eq
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.pure
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.bind
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.bind_adds
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.refuse_or
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.or_refuse
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.lastEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.beforeWork
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.beforeWork_afterWork
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.decode
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.decode_reach
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Spells.decode_lead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fieldSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_field
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.challengeSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_challenge
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.scalarSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_scalar
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fieldsSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_fields
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_absorb
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_round
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundsSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_rounds
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.layerSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_layer
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.binarySpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_binaryExchange
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundLeadSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_roundLead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.productEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.tauEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.joinEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fourEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.productSpell
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.tauSpell
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.joinSpell
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fourSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_gatesLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_productLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_tauLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_joinLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_fourLead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.traceValuesSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_traceValues
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.firstSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_firstLead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.deltaEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.etaEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.openingRoundSpell
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.deltaSpell
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.etaSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_openingRoundLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_deltaLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_etaLead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.betaEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.seedEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.betaSpell
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.seedSpell
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_betaLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.spells_seedLead
-- Runs of the six leads that replay, played back from the entries they added
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Plays.lean`): the bytes each step
-- read,
-- as a function of the entries, and the lemmas that each step plays.
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.Consume.bind
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.Consume.none
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Plays.of_eq
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Plays.congr
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Plays.pure
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Plays.refuse_or
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Plays.or_refuse
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.Plays.bind
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.readConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_read
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fieldConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_field
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_absorb
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.nonceConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_bitzNonce
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.block_canon
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_fields
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.challengeConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_challenge
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.scalarConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_scalar
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_round
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundsConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_rounds
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.layerConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_layer
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.binaryConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_binaryExchange
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundLeadConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_roundLead
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.productConsume
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.tauConsume
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.joinConsume
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fourConsume
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.seedConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_gatesLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_productLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_tauLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_joinLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_fourLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_seedLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.runTables_checkWork_congr
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.runTables_sample_congr
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.block_congr
-- Which states a lead leads to, decided by a replay against canon from the exchange rebuilt
-- from the state (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/ReplayLeads.lean`).
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.startOf
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.leaves
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.lastEntries_of_append
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.take_of_append
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.exists_of_leaves
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.leaves_of_result
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_startOf
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.leaves_bytes
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.plainTest
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plainTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.plainReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plainReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.nonceOf
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.nonceOf_afterWork
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.nonceBytes
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_challenge
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.of_bitzNonce_work
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_bitzNonce
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.nonce_eq_of_afterBlock
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.workLeaves
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.workTest
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.workTest_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.workReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.workReach?_iff
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.LeadReplay.ofPlays
-- The computed twins of the families whose lead replays, with no hypothesis
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/ReplayFamilies.lean`).
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.tauReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.tauReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.tauAcceptOf
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.tauAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.gatesReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.gatesReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.gatesAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.gatesAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.productReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.productReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.productAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.productAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.joinReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.joinReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.joinAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.joinAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fourReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fourReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.fourAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.fourAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.seedLead?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.seedLead?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.weightsAcceptReplay +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsAcceptReplay_eq
-- The replay through the weights of the bound bits, with answers that solve the target
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/BindingReplay.lean`,
-- `BindingLeads.lean`).
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.weightBlock
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.weightTables
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightTables_transcript
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bindingWeight_weightTables
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.weightsFrom_weightTables
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.boundWeights
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_bindingExchange
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bindingStep_weightTables
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.firstConstant
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.solveWeights
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.constant_eq_zero_of_ne_one
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.boundConstant_of_none
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.boundConstant_solve
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.boundConstant_boundWeights
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.bindingLeadEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.bindingLeadConsume
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.entryBytes
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.bindingTables
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.bindingParam
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.of_bindingLead
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.getD_append_cons
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bindingLead_parts
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.bindingLeadReplay
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_bind_assoc
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_pure_bind
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.result_bind_congr
-- The computed twins of the families through the weights of the bound bits
-- (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/BindingFamilies.lean`).
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.boundConstant_empty
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.binaryTarget
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.binaryTarget_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.claimOf
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.binaryOf
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.betaReplay
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.betaReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.betaReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.betaAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.betaAcceptOf_eq
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.LeadReplay.ofConst
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.switchEntries
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.switchConsume
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.switchTables
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.switchParam
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.switchReplay
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundRest
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundRestConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.roundReplay
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.roundReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.roundAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.roundAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.traceValuesConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plays_traceValues
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.deltaRest
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.deltaRestConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.deltaReplay
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.deltaReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.deltaReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.deltaAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.deltaAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.etaRest
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.etaRestConsume
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.etaReplay
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.etaReach?
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.etaReach?_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.etaAcceptOf +choice
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.etaAcceptOf_eq
-- The sixth stage's two finders
-- (`PQZcash/Hinoki/Soundness/Composition/Find/RingSwitch.lean`):
-- each class named by data (`SixthClass`, `sixthNames`), found by the search of a test on its
-- computed twin with the specification only in the property; joined over the names
-- (`sixthWaysFinder`), and the one event (`sixthExtraFinder`). `+choice` as for the fifth stage's
-- finders.
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.workWay_bad_iff
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.plainWay_bad_iff
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.askedWorkSearch +choice
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.messageAsk +choice
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.SixthClass.finder +choice
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.binaryNames
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.sixthNames
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.sixthTies_ways
assert_axioms PQZcash.Hinoki.Composition.RingSwitchTie.sixthTies_extra
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.sixthWaysFinder +choice
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.sixthExtraFinder +choice
-- The generic finders (`Hinoki/Transcript/Decode.lean`, `Composition/Find/`). The state of a
-- query is read from its bytes by functions that are computed: the inverse of
-- `Transcript.encode`, and from it the valid state whose digest a query asks for, the valid
-- state that it samples from, and the parts of the query of a proof of work. The commitment
-- of a query is read from these two states (`commitmentOfQuery?`). With the reader a
-- class of single challenges has its finder from a `Bool` test of its sets, which has to decide
-- the set of a state only if the state is valid. The finders take `+choice` only through the
-- proofs in their fields (`stateTest_iff`) and through the types of the fields that the tests
-- are about (`Fq2`, and the reading `pallasOfBlock`); the test that they scan with
-- (`stateTest`) and the readers do not take it.
assert_computable PQZcash.Hinoki.Transcript.Entry.read?
assert_axioms PQZcash.Hinoki.Transcript.Entry.read?_bytes_append
assert_axioms PQZcash.Hinoki.Transcript.Entry.of_read?
assert_computable PQZcash.Hinoki.Transcript.decodeFuel
assert_computable PQZcash.Hinoki.Transcript.decode?
assert_axioms PQZcash.Hinoki.Transcript.decodeFuel_succ_of_read?
assert_axioms PQZcash.Hinoki.Transcript.decodeFuel_encode
assert_axioms PQZcash.Hinoki.Transcript.of_decodeFuel
assert_axioms PQZcash.Hinoki.Transcript.length_le_length_encode
assert_axioms PQZcash.Hinoki.Transcript.decode?_eq_some_iff
assert_computable PQZcash.Hinoki.Transcript.digestState?
assert_axioms PQZcash.Hinoki.Transcript.digestState?_eq_some_iff
assert_computable PQZcash.Hinoki.Transcript.sampleState?
assert_axioms PQZcash.Hinoki.Transcript.sampleState?_eq_some_iff
assert_computable PQZcash.Hinoki.Transcript.sampledState?
assert_axioms PQZcash.Hinoki.Transcript.sampledState?_eq_some_iff
assert_computable PQZcash.Hinoki.Transcript.workParts?
assert_axioms PQZcash.Hinoki.Transcript.toList_ofFn_getD
assert_axioms PQZcash.Hinoki.Transcript.encodeU64_ofNat_ofListLE
assert_axioms PQZcash.Hinoki.Transcript.workParts?_eq_some_iff
assert_axioms PQZcash.Hinoki.Transcript.workParts?_workQuery
assert_computable PQZcash.Hinoki.Transcript.circuitWorkParts?
assert_axioms PQZcash.Hinoki.Transcript.circuitWorkParts?_eq_some_iff
assert_computable PQZcash.Hinoki.Composition.stateTest
assert_axioms PQZcash.Hinoki.Composition.stateTest_iff
assert_computable PQZcash.Hinoki.Composition.Finder.ofStates +choice
assert_computable PQZcash.Hinoki.Composition.Finder.ofPallasStates +choice
assert_computable PQZcash.Hinoki.Composition.fq2StateTest +choice
assert_axioms PQZcash.Hinoki.Composition.fq2StateTest_iff
assert_computable PQZcash.Hinoki.Composition.Finder.ofFq2States +choice

/-! ## The opening's sets that read a level's list, tested -/

-- The codeword of a level, computed by the weights of the basis at a position's point, equal to
-- `Setting.enc`, and the test of a near message, which counts the positions that agree
-- (`Soundness/Beep/Analysis/Computed.lean`).
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.laneOf
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.laneOf_eq
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.encOf
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.encOf_eq
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.nearTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.nearTest_iff

-- Tests that are computed for the sets of the analysis that read a level's list
-- (`Soundness/Beep/Analysis/Tests.lean`): a batch over the list (a fold's batch, the end of the
-- set between the levels), the pin's set, a fold's sumcheck set, and the set of a level's queries
-- for candidates given by a test, which meets the candidate that `Setting.farSet` meets (its
-- choice is the first far candidate of a search). Each is a search through every message.
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.length_of_mem_list
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.listBatchTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.listBatchTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.pinSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.pinSetTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.sumcheckSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.sumcheckSetTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.agreeingTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.agreeingTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.farSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.farSetTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.pinnedTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.pinnedTest_iff

/-! ## The replay of a run from its history -/

-- The oracles of a history, and the steps that replay against them
-- (`Composition/Replay.lean`).
assert_computable PQZcash.Hinoki.Composition.zeroBlock
assert_computable PQZcash.Hinoki.Composition.padBlock
assert_computable PQZcash.Hinoki.Composition.sampledAt
assert_computable PQZcash.Hinoki.Composition.canonAnswer
assert_computable PQZcash.Hinoki.Composition.canon
assert_axioms PQZcash.Hinoki.Composition.eq_nil_of_encode_eq_nil
assert_axioms PQZcash.Hinoki.Composition.take_eq_of_encode
assert_axioms PQZcash.Hinoki.Composition.sampledAt_unique
assert_axioms PQZcash.Hinoki.Composition.canonAnswer_sampleQuery
assert_axioms PQZcash.Hinoki.Composition.runTables_sample_canon
assert_axioms PQZcash.Hinoki.Composition.leadingZeros_zeroBlock
assert_axioms PQZcash.Hinoki.Composition.runTables_checkWork_canon
assert_axioms PQZcash.Hinoki.Composition.runTables_checkCircuitWork_canon
assert_axioms PQZcash.Hinoki.Composition.Frame.Replays.of_free
assert_axioms PQZcash.Hinoki.Composition.Frame.Replays.pure
assert_axioms PQZcash.Hinoki.Composition.Frame.Replays.refuse

-- A sample replays only from a transcript that is not of a proof of work: `ReplaysFrom`
-- asks it of the state that the run starts from (`Composition/Replay.lean`).
assert_axioms PQZcash.Hinoki.Composition.Frame.Replays.replaysFrom
assert_axioms PQZcash.Hinoki.Composition.Frame.ReplaysFrom.bind
assert_axioms PQZcash.Hinoki.Composition.Frame.ReplaysFrom.forIn
assert_axioms PQZcash.Hinoki.Composition.Frame.ReplaysFrom.of_state
assert_axioms PQZcash.Hinoki.Composition.Frame.ReplaysFrom.get_bind

-- The masked Pallas exchange replays from its history and reads a start of its stream
-- (`Composition/Verifier/PallasReplay.lean`, `PallasPrefixReplay.lean`).
assert_computable PQZcash.Hinoki.Composition.pallasStream
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.of_state
assert_axioms PQZcash.Hinoki.Composition.result_pallasRead
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_read
assert_axioms PQZcash.Hinoki.Composition.result_pallasChallenge
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_challenge
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_constrain
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_maskAt
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_maskedProduct
assert_axioms PQZcash.Hinoki.Composition.of_pallasGrind_run
assert_axioms PQZcash.Hinoki.Composition.result_pallasGrind_of
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_grind
assert_axioms PQZcash.Hinoki.Composition.PallasReplays.of_state
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_message
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_sacrifice
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_mul
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_gateRounds
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_checkBatchedProducts
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_batchChecks
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_finish
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_reduce
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_finishPrefix
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_gateMessages
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_gateRound
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_gateRoundsBefore
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_gateRoundPrefix
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_gatePrefix
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_projectionPrefix
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_formsPrefix
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_batchMix
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_batchRound
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_batchRoundsBefore
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_batchRoundPrefix
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_batchRoundPart
assert_axioms PQZcash.Hinoki.Composition.pallasReplays_batchPrefix

-- The start of the verifier and the batch of the equations replay from their history
-- (`Composition/Verifier/PallasStartReplay.lean`).
assert_axioms PQZcash.Hinoki.Composition.padBlock_toList
assert_axioms PQZcash.Hinoki.Composition.runTables_congr
assert_axioms PQZcash.Hinoki.Composition.NoQuery.pure
assert_axioms PQZcash.Hinoki.Composition.NoQuery.bind
assert_axioms PQZcash.Hinoki.Composition.NoQuery.forIn
assert_axioms PQZcash.Hinoki.Composition.queries_bind_of_noQuery
assert_axioms PQZcash.Hinoki.Composition.NoQuery.forIn_array
assert_axioms PQZcash.Hinoki.Composition.canon_challengeQueries
assert_axioms PQZcash.Hinoki.Composition.queries_batch
assert_axioms PQZcash.Hinoki.Composition.runTables_batch_canon
assert_axioms PQZcash.Hinoki.Composition.runTables_start_canon

-- What the masked Pallas exchange reads is what its transcript absorbs
-- (`Composition/Verifier/PallasReads.lean`).
assert_computable PQZcash.Hinoki.Composition.absorbedBytes
assert_axioms PQZcash.Hinoki.Composition.absorbedBytes_append
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_read
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_challenge
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_constrain
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_grind
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_maskAt
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_maskedProduct
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_message
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_sacrifice
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_mul
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_gateRounds
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_checkBatchedProducts
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_batchChecks
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_finish
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_finishPrefix
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_reduce
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_gatePrefix
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_projectionPrefix
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_formsPrefix
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_batchPrefix
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_batchMix
assert_axioms PQZcash.Hinoki.Composition.readsAbsorbed_batchRoundPart

-- The datum of a state of the masked Pallas exchange, by the replay
-- (`Composition/Verifier/PallasAtReplay.lean`).
assert_computable PQZcash.Hinoki.Composition.proofWithPallas +choice
assert_computable PQZcash.Hinoki.Composition.streamAfter
assert_computable PQZcash.Hinoki.Composition.pallasRun? +choice
assert_computable PQZcash.Hinoki.Composition.pallasStarts +choice
assert_computable PQZcash.Hinoki.Composition.pallasAt? +choice
assert_axioms PQZcash.Hinoki.Composition.start_withPallas
assert_axioms PQZcash.Hinoki.Composition.pallasRun?_sound
assert_axioms PQZcash.Hinoki.Composition.pallasAt?_sound
assert_axioms PQZcash.Hinoki.Composition.start_eq_of_startState
assert_axioms PQZcash.Hinoki.Composition.pallasAt?_complete
assert_axioms PQZcash.Hinoki.Composition.pallasAt?_eq_some_iff

-- The fp64 bit sumcheck replays from its history
-- (`Composition/Verifier/BitReplay.lean`).
assert_axioms PQZcash.Hinoki.Composition.result_sampleOr
assert_axioms PQZcash.Hinoki.Composition.bitReplays_sampleOr
assert_axioms PQZcash.Hinoki.Composition.bitReplays_challenge
assert_axioms PQZcash.Hinoki.Composition.bitReplays_challenges
assert_axioms PQZcash.Hinoki.Composition.bitReplays_absorbAll
assert_axioms PQZcash.Hinoki.Composition.result_checkWork_of
assert_axioms PQZcash.Hinoki.Composition.bitReplays_checkWork
assert_axioms PQZcash.Hinoki.Composition.bitReplays_rounds
assert_axioms PQZcash.Hinoki.Composition.bitReplays_mixPrefix
assert_axioms PQZcash.Hinoki.Composition.bitReplays_roundPrefix
assert_axioms PQZcash.Hinoki.Composition.bitReplays_exchange

-- What the bit sumcheck absorbs, and its part of a proof read back from the history
-- (`Composition/Verifier/BitAbsorbs.lean`). `+choice`: the type `Fp64.Fq2`.
assert_computable PQZcash.Hinoki.Composition.roundMessages +choice
assert_computable PQZcash.Hinoki.Composition.u64Of?
assert_computable PQZcash.Hinoki.Composition.fq2Of? +choice
assert_computable PQZcash.Hinoki.Composition.roundsOf +choice
assert_computable PQZcash.Hinoki.Composition.columnsOf?
assert_computable PQZcash.Hinoki.Composition.bitsOf? +choice
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_sampleOr
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_challenge
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_challenges
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_absorbAll
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_checkWork
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_rounds
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_mixPrefix
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_roundPrefix
assert_axioms PQZcash.Hinoki.Composition.absorbsMsgs_exchange
assert_axioms PQZcash.Hinoki.Composition.u64Of?_encode
assert_axioms PQZcash.Hinoki.Composition.fq2Of?_encode
assert_axioms PQZcash.Hinoki.Composition.roundsOf_messages
assert_axioms PQZcash.Hinoki.Composition.mapM_u64Of?
assert_axioms PQZcash.Hinoki.Composition.bitsOf?_messages
assert_axioms PQZcash.Hinoki.Composition.bitsOf?_roundMessages

-- What the third and the fourth stage left at a circuit transcript, by the replay
-- (`Composition/Verifier/LeavesReplay.lean`).
assert_computable PQZcash.Hinoki.Composition.proofWithBits +choice
assert_computable PQZcash.Hinoki.Composition.pallasOutputs +choice
assert_computable PQZcash.Hinoki.Composition.leaves? +choice
assert_axioms PQZcash.Hinoki.Composition.runTables_pallasReduction_of_reduce
assert_axioms PQZcash.Hinoki.Composition.leaves?_sound
assert_axioms PQZcash.Hinoki.Composition.exists_pallasStart
assert_axioms PQZcash.Hinoki.Composition.leaves?_complete
assert_axioms PQZcash.Hinoki.Composition.leaves?_eq_some_iff

-- The data of the bit sumcheck's mixes (and rounds), by the replay
-- (`Composition/Verifier/MixRoundReplay.lean`).
assert_computable PQZcash.Hinoki.Composition.allSampled
assert_computable PQZcash.Hinoki.Composition.sampledBytes
assert_computable PQZcash.Hinoki.Composition.mixAt? +choice
assert_axioms PQZcash.Hinoki.Composition.exists_mem_pallasOutputs
assert_axioms PQZcash.Hinoki.Composition.eq_of_allSampled
assert_axioms PQZcash.Hinoki.Composition.allSampled_map
assert_axioms PQZcash.Hinoki.Composition.filterMap_absorbed?_sampled
assert_axioms PQZcash.Hinoki.Composition.mixAt?_sound
assert_axioms PQZcash.Hinoki.Composition.mixAt?_complete
assert_axioms PQZcash.Hinoki.Composition.mixAt?_eq_some_iff

-- The data of the bit sumcheck's rounds, by the replay (`Composition/Verifier/MixRoundReplay.lean`).
assert_axioms PQZcash.Hinoki.Composition.roundPrefix_take
assert_computable PQZcash.Hinoki.Composition.roundAt? +choice
assert_axioms PQZcash.Hinoki.Composition.roundAt?_sound
assert_axioms PQZcash.Hinoki.Composition.roundAt?_complete
assert_axioms PQZcash.Hinoki.Composition.roundAt?_eq_some_iff
assert_axioms PQZcash.Hinoki.Composition.AbsorbsMsgs.pure
assert_axioms PQZcash.Hinoki.Composition.AbsorbsMsgs.refuse
assert_axioms PQZcash.Hinoki.Composition.AbsorbsMsgs.bind
assert_axioms PQZcash.Hinoki.Composition.AbsorbsMsgs.of_eq
assert_axioms PQZcash.Hinoki.Composition.BitReplays.pure
assert_axioms PQZcash.Hinoki.Composition.BitReplays.refuse
assert_axioms PQZcash.Hinoki.Composition.BitReplays.bind
assert_axioms PQZcash.Hinoki.Composition.ReadsAbsorbed.pure
assert_axioms PQZcash.Hinoki.Composition.ReadsAbsorbed.refuse
assert_axioms PQZcash.Hinoki.Composition.ReadsAbsorbed.bind
assert_axioms PQZcash.Hinoki.Composition.ReadsAbsorbed.forIn
assert_axioms PQZcash.Hinoki.Composition.ReadsAbsorbed.of_state
assert_axioms PQZcash.Hinoki.Composition.ReadsAbsorbed.get_bind
assert_axioms PQZcash.Hinoki.Composition.PallasReplays.pure
assert_axioms PQZcash.Hinoki.Composition.PallasReplays.refuse
assert_axioms PQZcash.Hinoki.Composition.PallasReplays.bind
assert_axioms PQZcash.Hinoki.Composition.PallasReplays.forIn
assert_axioms PQZcash.Hinoki.Composition.PallasReplays.get_bind

-- A step that reads only a start of its stream is accepted alike on any stream with that start
-- (`Composition/Consumes.lean`): what a replay needs of the bytes that were not read.
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.of_blind
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.pure
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.of_never
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.refuse
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.bind
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.forIn
assert_axioms PQZcash.Hinoki.Composition.StreamOf.Consumes.get_bind
-- The circuit state of the fifth stage's reading, found by a scan of the log
-- with the reader of a sample query (`Transcript.sampledState?`).
assert_computable PQZcash.Hinoki.Composition.BitzTie.circuitOfEntry
assert_axioms PQZcash.Hinoki.Composition.BitzTie.circuitOfEntry_eq_some_iff
assert_computable PQZcash.Hinoki.Composition.BitzTie.circuitAt
-- The search behind a test (`Composition/Find/Search.lean`, `Blocks.lean`, `Work.lean`,
-- `Sets.lean`). A class behind a proof of work or a test names a transcript, functions that
-- give the answers of the log, and an entry of the log. The functions are the answers of the
-- log (`answersOf`), the entry one of its splits (`splitsOf`), and the transcript one that is
-- read from its queries, so the property is a search that is computed (`Finder.ofSplits`), with
-- the scan for two digests that agree in their first 32 bytes (`Finder.withoutHalfCollision`).
-- The pins with `+choice` take it only through proofs, which are erased: the lemma that a
-- decision is given with (`decidable_of_iff` with `inBlock_iff`, `touchesWork_iff`,
-- `exists_split_iff_mem`) and the lemmas in the fields of a finder (`exists_split_iff`). What
-- they run (`stepsOf?`, `splitsOf`, `answersOf`, `Finder.ofSearch`, the lists of candidates)
-- is pinned without it.
assert_axioms PQZcash.Hinoki.Transcript.encode_append
assert_axioms PQZcash.Hinoki.Transcript.stepsAfter?_eq_some_iff
assert_axioms PQZcash.Hinoki.Composition.answersOf_of_mem
assert_axioms PQZcash.Hinoki.Composition.agrees_answersOf
assert_axioms PQZcash.Hinoki.Composition.run_eq_of_agree
assert_axioms PQZcash.Hinoki.Composition.run_answersOf
assert_axioms PQZcash.Hinoki.Composition.mem_splitsOf
assert_axioms PQZcash.Hinoki.Composition.exists_split_iff_mem
assert_axioms PQZcash.Hinoki.Composition.exists_split_iff
assert_axioms PQZcash.Hinoki.Composition.mem_transcriptInputs
assert_axioms PQZcash.Hinoki.Composition.mem_transcriptAnswers
assert_axioms PQZcash.Hinoki.Composition.mem_digestStates
assert_axioms PQZcash.Hinoki.Composition.mem_sampledStates
assert_axioms PQZcash.Hinoki.Composition.mem_prefixesOf
assert_axioms PQZcash.Hinoki.Composition.mem_prefixStates
assert_axioms PQZcash.Hinoki.Composition.mem_workNonces
assert_axioms PQZcash.Hinoki.Composition.mem_circuitNonces
assert_axioms PQZcash.Hinoki.Composition.stepsOf?_eq_some_iff
assert_axioms PQZcash.Hinoki.Composition.toList_firstBytes_padBlock
assert_axioms PQZcash.Hinoki.Composition.afterSamples_eq
assert_axioms PQZcash.Hinoki.Composition.inBlock_iff
assert_axioms PQZcash.Hinoki.Composition.block_answersOf
assert_axioms PQZcash.Hinoki.Composition.touchesWork_iff
assert_computable PQZcash.Hinoki.Transcript.stepsAfter?
assert_computable PQZcash.Hinoki.Composition.zeroAnswer
assert_computable PQZcash.Hinoki.Composition.answersOf
assert_computable PQZcash.Hinoki.Composition.Agrees.decidable
assert_computable PQZcash.Hinoki.Composition.splitsOf
assert_computable PQZcash.Hinoki.Composition.Finder.ofSearch
assert_computable PQZcash.Hinoki.Composition.Finder.ofSplits +choice
assert_computable PQZcash.Hinoki.Composition.Finder.ofIff
assert_computable PQZcash.Hinoki.Composition.decidableExistsSome
assert_computable PQZcash.Hinoki.Composition.Finder.andNot
assert_computable PQZcash.Hinoki.Composition.decidableHalfCollision
assert_computable PQZcash.Hinoki.Composition.Finder.withoutHalfCollision
assert_computable PQZcash.Hinoki.Composition.transcriptInputs
assert_computable PQZcash.Hinoki.Composition.answerIf
assert_computable PQZcash.Hinoki.Composition.transcriptAnswers
assert_computable PQZcash.Hinoki.Composition.digestStates
assert_computable PQZcash.Hinoki.Composition.sampledStates
assert_computable PQZcash.Hinoki.Composition.prefixesOf
assert_computable PQZcash.Hinoki.Composition.prefixStates
assert_computable PQZcash.Hinoki.Composition.workNonces
assert_computable PQZcash.Hinoki.Composition.circuitNonces
assert_computable PQZcash.Hinoki.Composition.stepsOf?
assert_computable PQZcash.Hinoki.Composition.isBlockStep
assert_computable PQZcash.Hinoki.Composition.InBlock.decidable +choice
assert_computable PQZcash.Hinoki.Composition.StartsBlock.decidable
assert_computable PQZcash.Hinoki.Composition.BlockHitAt.decidable +choice
assert_computable PQZcash.Hinoki.Composition.blockFinder +choice
assert_computable PQZcash.Hinoki.Composition.TouchesWork.decidable +choice
assert_computable PQZcash.Hinoki.Composition.TouchedWork.decidable +choice
assert_computable PQZcash.Hinoki.Composition.WorkHitAt.decidable +choice
assert_computable PQZcash.Hinoki.Composition.workFinder +choice

-- The other classes behind a test (`Composition/Find/Asked.lean`, `WorkTest.lean`,
-- `CircuitWork.lean`): a block whose set a computation gives, with and without a proof of
-- work, a test behind a proof of work (the positions of a level's queries), and a test behind
-- a proof of work of the circuit transcript (a challenge of the extension). The same search;
-- the computations run the same against the answers of the log (`run_answersOf`). `+choice`
-- as above: only through the lemmas that the decisions and the finders are given with.
assert_axioms PQZcash.Hinoki.Composition.samplesAfterWork_iff
assert_axioms PQZcash.Hinoki.Composition.touchesCircuitWork_iff
assert_axioms PQZcash.Hinoki.Composition.circuitWorkHit_of_eq
assert_axioms PQZcash.Hinoki.Composition.fq2Test_congr
assert_axioms PQZcash.Hinoki.Composition.circuitWorkFq2_iff
assert_computable PQZcash.Hinoki.Composition.isSampleStep
assert_computable PQZcash.Hinoki.Composition.circuitSteps
assert_computable PQZcash.Hinoki.Composition.AskedHitAt.decidable +choice
assert_computable PQZcash.Hinoki.Composition.askedFinder +choice
assert_computable PQZcash.Hinoki.Composition.AskedWorkHitAt.decidable +choice
assert_computable PQZcash.Hinoki.Composition.askedWorkFinder +choice
assert_computable PQZcash.Hinoki.Composition.WorkTestHitAt.decidable +choice
assert_computable PQZcash.Hinoki.Composition.workTestFinder +choice
assert_computable PQZcash.Hinoki.Composition.TouchesCircuitWork.decidable +choice
assert_computable PQZcash.Hinoki.Composition.TouchedCircuitWork.decidable +choice
assert_computable PQZcash.Hinoki.Composition.CircuitWorkHitAt.decidable +choice
assert_computable PQZcash.Hinoki.Composition.circuitWorkFinder +choice
assert_computable PQZcash.Hinoki.Composition.Finder.ofCircuitWorkFq2 +choice

-- The three primes and the weights of a seed (`Composition/Find/Primes.lean`,
-- `Weights.lean`): the same search for the fifth stage's class of the primes and the sixth
-- stage's class of the weights. `+choice` as above.
assert_axioms PQZcash.Hinoki.Composition.answerAt?_eq_some_iff
assert_axioms PQZcash.Hinoki.Composition.later_iff
assert_axioms PQZcash.Hinoki.Composition.seedAsked_iff
assert_computable PQZcash.Hinoki.Composition.answerAt?
assert_computable PQZcash.Hinoki.Composition.seedIs
assert_computable PQZcash.Hinoki.Composition.isSeedQuery
assert_computable PQZcash.Hinoki.Composition.Later.decidable +choice
assert_computable PQZcash.Hinoki.Composition.StartsPrimes.decidable
assert_computable PQZcash.Hinoki.Composition.PrimesHitAt.decidable +choice
assert_computable PQZcash.Hinoki.Composition.primesFinder +choice
assert_computable PQZcash.Hinoki.Composition.SeedAsked.decidable
assert_computable PQZcash.Hinoki.Composition.WeightsHitAt.decidable
assert_computable PQZcash.Hinoki.Composition.weightsFinder +choice

-- The events that are not two equal answers, and the limits (`Composition/Find/Events.lean`,
-- `StageEvents.lean`, `Limits.lean`). An answer that fits a query before it (a digest that a
-- proof of work was asked for, a Merkle hash that an earlier query held, a seed or a context
-- that was used before) is found by a search through the entries of the log; the root that a
-- query holds is computed by `rootOf`. Whether a limit is met is decided by running the three
-- tests against the answers of the log from the states that it samples from
-- (`Limits.LimitMet.decidable`, `limitMetTest`). `+choice` only through what is erased: the
-- lemma that the finder of a guessed work is given with (`workGuess_iff`), the lemma that the
-- decision of a passed test is given with (`passed_iff`), and, for the limit of a challenge,
-- the type `Fq2` that the existing `Limits.notElement` reads.
assert_axioms PQZcash.Hinoki.Composition.workParts?_workQuery_mod
assert_axioms PQZcash.Hinoki.Composition.exists_seedQuery_iff
assert_axioms PQZcash.Hinoki.Composition.transcriptAnswer?_eq_some_iff
assert_axioms PQZcash.Hinoki.Composition.workAsked_iff
assert_axioms PQZcash.Hinoki.Composition.workGuess_iff
assert_axioms PQZcash.Hinoki.Composition.inDigests_iff
assert_axioms PQZcash.Hinoki.Composition.digestTargetsTest_iff
assert_axioms PQZcash.Hinoki.Composition.digestGuess_iff
assert_axioms PQZcash.Hinoki.Composition.seedGuess_iff
assert_axioms PQZcash.Hinoki.Composition.contextGuess_iff
assert_axioms PQZcash.Hinoki.Composition.passed_iff
assert_axioms PQZcash.Hinoki.Composition.startsRun_iff
assert_axioms PQZcash.Hinoki.Composition.unusableTest_first
assert_axioms PQZcash.Hinoki.Composition.shortTest_first
assert_axioms PQZcash.Hinoki.Composition.limitMetTest_iff
assert_computable PQZcash.Hinoki.Composition.transcriptAnswer?
assert_computable PQZcash.Hinoki.Composition.WorkAsked.decidable
assert_computable PQZcash.Hinoki.Composition.workGuessFinder +choice
assert_computable PQZcash.Hinoki.Composition.inDigests
assert_computable PQZcash.Hinoki.Composition.digestTargetsTest
assert_computable PQZcash.Hinoki.Composition.digestGuessFinder
assert_computable PQZcash.Hinoki.Composition.rootGuessFinder
assert_computable PQZcash.Hinoki.Composition.leftGuessFinder
assert_computable PQZcash.Hinoki.Composition.rightGuessFinder
assert_computable PQZcash.Hinoki.Composition.seedGuessFinder
assert_computable PQZcash.Hinoki.Composition.contextGuessFinder
assert_computable PQZcash.Hinoki.Composition.ownRootGuessFinder
assert_computable PQZcash.Hinoki.Composition.isBadSample
assert_computable PQZcash.Hinoki.Composition.StartsRun.decidable
assert_computable PQZcash.Hinoki.Composition.UnusableRun.decidable +choice
assert_computable PQZcash.Hinoki.Composition.Limits.ChallengeLimit.decidable +choice
assert_computable PQZcash.Hinoki.Composition.Limits.PrimeLimit.decidable +choice
assert_computable PQZcash.Hinoki.Composition.Limits.PositionsLimit.decidable +choice
assert_computable PQZcash.Hinoki.Composition.Limits.LimitMet.decidable +choice
assert_computable PQZcash.Hinoki.Composition.limitMetTest +choice

/-! ## The opening's sets of points and of challenges with a pretender, tested -/

-- A pretender and the challenges with one, decided by searches through every message and every
-- set of positions (`Soundness/Beep/Analysis/DeepTest.lean`).
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.correlatedTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.correlatedTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.pretenderTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.pretenderTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.deepSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.deepSetTest_iff

-- A count over the field through the numbers below `2 ^ 128`, equal to the `encard` of the set
-- that its test decides (`Soundness/Beep/Count.lean`).
assert_computable PQZcash.Hinoki.Beep.countBelow
assert_axioms PQZcash.Hinoki.Beep.countBelow_eq
assert_computable PQZcash.Hinoki.Beep.countF128
assert_axioms PQZcash.Hinoki.Beep.toNat_fieldOfNat
assert_axioms PQZcash.Hinoki.Beep.countF128_eq_encard

-- The sets of a fold's points and of its challenge, by the count over the field of the
-- challenges with a pretender, and the set of the batch between the levels
-- (`Soundness/Beep/Analysis/PointsTest.lean`). The evaluations of a fold's points matter only
-- through their fold, so those of twice as many entries as the points are enough.
assert_axioms PQZcash.Hinoki.Beep.Analysis.bindLow_take
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.deepSet_take
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.exists_pointsSet_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.pointsSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.pointsSetTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.challengeSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.challengeSetTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.joinSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.joinSetTest_iff


-- What the opening read before a round, read back from the history at the
-- round's station (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Parse.lean`). Each step
-- that a history records is read by a reader (`Parses`), and `reads_parse` is `Reads` of
-- `parse` for every policy and round: the ties of the opening take it, so no run is named by
-- existence.
assert_computable PQZcash.Hinoki.Composition.Opening.Reader
assert_computable PQZcash.Hinoki.Composition.Opening.Reader.pure
assert_computable PQZcash.Hinoki.Composition.Opening.Reader.bind
assert_computable PQZcash.Hinoki.Composition.Opening.Reader.map
assert_computable PQZcash.Hinoki.Composition.Opening.readAbsorbed
assert_computable PQZcash.Hinoki.Composition.Opening.readSampled
assert_computable PQZcash.Hinoki.Composition.Opening.readAbsorbedN
assert_computable PQZcash.Hinoki.Composition.Opening.readSampledN
assert_computable PQZcash.Hinoki.Composition.Opening.readWork
assert_computable PQZcash.Hinoki.Composition.Opening.readPieces
assert_computable PQZcash.Hinoki.Composition.Opening.readFields
assert_computable PQZcash.Hinoki.Composition.Opening.readHashes
assert_computable PQZcash.Hinoki.Composition.Opening.readPoints
assert_computable PQZcash.Hinoki.Composition.Opening.readFold
assert_computable PQZcash.Hinoki.Composition.Opening.readFolds
assert_computable PQZcash.Hinoki.Composition.Opening.readPositions
assert_computable PQZcash.Hinoki.Composition.Opening.readPositionsAll
assert_computable PQZcash.Hinoki.Composition.Opening.readQueries
assert_computable PQZcash.Hinoki.Composition.Opening.readCutRows
assert_computable PQZcash.Hinoki.Composition.Opening.readFoldPart
assert_computable PQZcash.Hinoki.Composition.Opening.firstSamples
assert_computable PQZcash.Hinoki.Composition.Opening.secondSamples
assert_computable PQZcash.Hinoki.Composition.Opening.readStart
assert_computable PQZcash.Hinoki.Composition.Opening.readToRooted
assert_computable PQZcash.Hinoki.Composition.Opening.readToClaimed
assert_computable PQZcash.Hinoki.Composition.Opening.readToQueried
assert_computable PQZcash.Hinoki.Composition.Opening.readToJoined
assert_computable PQZcash.Hinoki.Composition.Opening.readToFinal
assert_computable PQZcash.Hinoki.Composition.Opening.blankMessages
assert_computable PQZcash.Hinoki.Composition.Opening.readMessages
assert_computable PQZcash.Hinoki.Composition.Opening.headerLength
assert_computable PQZcash.Hinoki.Composition.Opening.parse
assert_axioms PQZcash.Hinoki.Composition.Opening.readAbsorbedN_map
assert_axioms PQZcash.Hinoki.Composition.Opening.readSampledN_map
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_pure
assert_axioms PQZcash.Hinoki.Composition.Opening.Parses.bind
assert_axioms PQZcash.Hinoki.Composition.Opening.Parses.map
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_of_keeps
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_work
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_pieces
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_fields
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_hashes
assert_axioms PQZcash.Hinoki.Composition.Opening.afterBlock_sampled
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_points
assert_axioms PQZcash.Hinoki.Composition.Opening.Parses.ite_refuse
assert_axioms PQZcash.Hinoki.Composition.Opening.Parses.modify_bind
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_fold
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_folds
assert_axioms PQZcash.Hinoki.Composition.Opening.history_sample
assert_axioms PQZcash.Hinoki.Composition.Opening.readPositions_of_positions
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_positions
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_queries
assert_axioms PQZcash.Hinoki.Composition.Opening.parses_cutRows
assert_axioms PQZcash.Hinoki.Composition.Opening.fold_of_foldsAt
assert_axioms PQZcash.Hinoki.Composition.Opening.of_fold
assert_axioms PQZcash.Hinoki.Composition.Opening.readFoldPart_of_station
assert_axioms PQZcash.Hinoki.Composition.Opening.readFolds_of_foldsAt
assert_axioms PQZcash.Hinoki.Composition.Opening.ran_reads
assert_axioms PQZcash.Hinoki.Composition.Opening.length_header_history
assert_axioms PQZcash.Hinoki.Composition.Opening.parse_eq_of
assert_axioms PQZcash.Hinoki.Composition.Opening.reads_parse

-- The sets of the analysis and of `setsOf` decided, what a state of the opening's transcript
-- fixes read back from its history, and the computed twins of the classes of the opening's rounds,
-- tails and queries, each equal to its `decide` under `Classical` at every argument, for a parse
-- that is a parameter (`Soundness/Beep/Analysis/SetsTest.lean`, `Opening/ClassTest.lean`). The
-- start states of the levels are computed.
assert_computable PQZcash.Hinoki.Beep.Analysis.firstEnd
assert_computable PQZcash.Hinoki.Beep.Analysis.secondEnd
assert_computable PQZcash.Hinoki.Beep.Analysis.startOf
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.Reached.decidable
assert_computable PQZcash.Hinoki.Beep.Analysis.Setting.partSetTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.Setting.partSetTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.elementsTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.elementsTest_iff
assert_computable PQZcash.Hinoki.Beep.Analysis.positionsTest
assert_axioms PQZcash.Hinoki.Beep.Analysis.positionsTest_iff
assert_computable PQZcash.Hinoki.Composition.Opening.setsElementsTest
assert_axioms PQZcash.Hinoki.Composition.Opening.setsElementsTest_iff
assert_computable PQZcash.Hinoki.Composition.Opening.setsPositionsTest
assert_axioms PQZcash.Hinoki.Composition.Opening.setsPositionsTest_iff
assert_computable PQZcash.Hinoki.Composition.Opening.absorbedAt
assert_axioms PQZcash.Hinoki.Composition.Opening.absorbedAt_append
assert_computable PQZcash.Hinoki.Composition.Opening.fixedOfParts
assert_computable PQZcash.Hinoki.Composition.Opening.fixedOf?
assert_axioms PQZcash.Hinoki.Composition.Opening.fixedOf?_eq_some_iff
assert_computable PQZcash.Hinoki.Composition.Opening.roundSetTest
assert_axioms PQZcash.Hinoki.Composition.Opening.roundSetTest_iff
assert_computable PQZcash.Hinoki.Composition.Opening.roundAcceptOf
assert_axioms PQZcash.Hinoki.Composition.Opening.roundAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.Opening.tailAcceptOf
assert_axioms PQZcash.Hinoki.Composition.Opening.tailAcceptOf_eq
assert_computable PQZcash.Hinoki.Composition.Opening.positionsSetTest
assert_axioms PQZcash.Hinoki.Composition.Opening.positionsSetTest_iff
assert_computable PQZcash.Hinoki.Composition.Opening.queriesAcceptOf
assert_axioms PQZcash.Hinoki.Composition.Opening.queriesAcceptOf_eq

/-! ## The assembly: the break of a log, found (`Soundness/Composition/Find/Join.lean`, …) -/

-- Finders joined by combinators over the properties alone, with the place of what they find
-- counted: one part, no part, `∨`, a property that the same logs have; and the lists of classes
-- and of events as `∨`, for the combinators.
assert_computable PQZcash.Hinoki.Composition.Placed.one
assert_computable PQZcash.Hinoki.Composition.Placed.empty
assert_computable PQZcash.Hinoki.Composition.Placed.or
assert_computable PQZcash.Hinoki.Composition.Placed.ofIff
assert_axioms PQZcash.Hinoki.Composition.Placed.isSome_find_iff
assert_axioms PQZcash.Hinoki.Composition.exists_mem_append_bad
assert_axioms PQZcash.Hinoki.Composition.exists_mem_cons_event
assert_axioms PQZcash.Hinoki.Composition.exists_mem_append_event
assert_axioms PQZcash.Hinoki.Composition.not_exists_mem_nil_event
-- The finders of the fifth stage's classes
-- (`PQZcash/Hinoki/Soundness/Composition/Find/Bitz.lean`), for a reading that is a parameter: the
-- search on the computed twin of each class's argument, moved to the class by `Finder.ofIff`, so
-- the specifications stand only in the property. The classes by name (`BitzClass`), listed in
-- the order of the stage's ways, and the stage's one event (`bitzStageTies_extra`,
-- `contextGuessFinder`). The `+choice` is that of the searches (`workFinder`, `primesFinder`)
-- and of the twins (Mathlib's `Nat.minFac`, CompPoly's ring of `F128`).
assert_computable PQZcash.Hinoki.Composition.BitzTie.primesClassFinder +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.blockWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.bitzClasses
assert_axioms PQZcash.Hinoki.Composition.BitzTie.map_way_bitzClasses
assert_computable PQZcash.Hinoki.Composition.BitzTie.BitzClass.finder +choice
assert_axioms PQZcash.Hinoki.Composition.BitzTie.bitzStageTies_extra

-- Finders joined over a computed list of names
-- (`PQZcash/Hinoki/Soundness/Composition/Find/JoinList.lean`): `Placed.ofNames` folds the
-- finders of the names in the order of the list, with a part for each name and the place of a
-- witness at a name whose property the log has; `exists_mem_map_bad` moves it to the classes of
-- the names, as a proof.
assert_computable PQZcash.Hinoki.Composition.Placed.ofNames
assert_axioms PQZcash.Hinoki.Composition.exists_mem_map_bad

-- The fifth stage's two finders (`Find/Bitz.lean`): its classes, joined over the names
-- of `bitzClasses` (`bitzWaysPlaced`, for a reading that is a parameter), and its one event
-- (`bitzStageExtraFinder`); `bitzStageWaysFinder` is the first at `bitzReading`. The `+choice`
-- of the event's finder is that of the proof that moves it to the
-- list of events (in the `Finder`'s proof fields); nothing computed calls `Classical.choice`.
assert_computable PQZcash.Hinoki.Composition.BitzTie.bitzWaysPlaced +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.bitzStageExtraFinder +choice

/-! ## The tests of the sets of the third and the fourth stage, given the datum -/

-- The test of a set that is given through the datum at a state
-- (`Composition/Find/Datum.lean`).
assert_computable PQZcash.Hinoki.Composition.datumTest
assert_axioms PQZcash.Hinoki.Composition.datumTest_iff

-- The polynomials of the third stage's sumchecks by their lists of coefficients, and the test
-- of `agreeSet` by them, with no bound on a degree (`Soundness/Pallas/Coefficients.lean`).
-- `+choice` on every function: each operation of the Pallas base field (`a + b`, `a * b`, `0`)
-- reaches the proof fields of its `Field` instance, which use `Classical.choice`; nothing that
-- is computed uses it.
assert_computable PQZcash.Hinoki.Pallas.evalCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.eval_ofCoefficients
assert_computable PQZcash.Hinoki.Pallas.zeroCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_eq_zero_iff
assert_computable PQZcash.Hinoki.Pallas.sameCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_eq_iff
assert_computable PQZcash.Hinoki.Pallas.addCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_add
assert_computable PQZcash.Hinoki.Pallas.scaleCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_scale
assert_computable PQZcash.Hinoki.Pallas.mulCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_mul
assert_computable PQZcash.Hinoki.Pallas.sumCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_sum
assert_computable PQZcash.Hinoki.Pallas.prodCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_prod
assert_computable PQZcash.Hinoki.Pallas.agreeCoefficientsTest +choice
assert_axioms PQZcash.Hinoki.Pallas.agreeCoefficientsTest_iff
assert_axioms PQZcash.Hinoki.Pallas.higherTerms_eq
assert_computable PQZcash.Hinoki.Pallas.sentCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_sent
assert_computable PQZcash.Hinoki.Pallas.quadraticCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_quadratic
assert_axioms PQZcash.Hinoki.Pallas.sum_range_eq_sum_map
assert_computable PQZcash.Hinoki.Pallas.foldCoefficients +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_fold
assert_computable PQZcash.Hinoki.Pallas.tablesRound +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_tablesRound
assert_computable PQZcash.Hinoki.Pallas.productRound +choice
assert_axioms PQZcash.Hinoki.Pallas.ofCoefficients_productRound

-- The test of the sets of a challenge of the third stage's exchange from the datum at a state,
-- and the test of the set of a round of the gate sumcheck for a datum
-- (`Composition/Verifier/PallasGateTest.lean`). `+choice` on the gate's test as above: the
-- Pallas field's instance.
assert_computable PQZcash.Hinoki.Composition.pallasSetsTest
assert_axioms PQZcash.Hinoki.Composition.pallasSetsTest_iff
assert_computable PQZcash.Hinoki.Composition.gateSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.gateSetsTest_iff

-- The tests of the sets of the challenge of the projection and of the batch of the forms, for
-- a datum (`Composition/Verifier/PallasEndsTest.lean`). `+choice`: the Pallas field's instance.
assert_computable PQZcash.Hinoki.Composition.projectionSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.projectionSetsTest_iff
assert_computable PQZcash.Hinoki.Composition.formsSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.formsSetsTest_iff

-- The tests of the sets of a coordinate of the mix and of a round of the sumcheck of the batch
-- of the products, for a datum (`Composition/Verifier/PallasBatchTest.lean`). `+choice`: the
-- Pallas field's instance.
assert_computable PQZcash.Hinoki.Composition.batchMixSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.batchMixSetsTest_iff
assert_computable PQZcash.Hinoki.Composition.batchRoundSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.batchRoundSetsTest_iff

-- The test of the set of a mix of the fourth stage: of the bridge's set, of the set of a datum,
-- and of the sets of the class from the datum at a state
-- (`Composition/Verifier/BitMixTest.lean`). `+choice`: the type `Fp64.Fq2` and the instance of
-- its field have `Classical.choice` in proofs (`a == b` of two of its elements alone does);
-- nothing that is computed uses it.
assert_computable PQZcash.Hinoki.Composition.mixSetTest +choice
assert_axioms PQZcash.Hinoki.Composition.mixSetTest_iff
assert_computable PQZcash.Hinoki.Composition.mixDataTest +choice
assert_axioms PQZcash.Hinoki.Composition.mixDataTest_iff
assert_computable PQZcash.Hinoki.Composition.mixSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.mixSetsTest_iff

-- The test of the set of a round of the sumcheck of a polynomial in several variables, for
-- rounds that send two coefficients, through values (`PQZcash/Polynomial/RoundTest.lean`). The
-- true claim is a sum over the cube that is left, taken as the sum of a list.
assert_computable PQZcash.Polynomial.cubeSum
assert_axioms PQZcash.Polynomial.partialSum_eq_cubeSum
assert_axioms PQZcash.Polynomial.roundPolynomial_of_le
assert_computable PQZcash.Polynomial.quadraticAt
assert_computable PQZcash.Polynomial.quadraticClaimAfter
assert_axioms PQZcash.Polynomial.claimAfter_quadraticRound
assert_computable PQZcash.Polynomial.quadraticRoundTest
assert_axioms PQZcash.Polynomial.quadraticRoundTest_iff

-- The test of the set of a round of the fourth stage: for any two tables, for the stage, for a
-- datum, and of the sets of the class from the datum at a state
-- (`Composition/Verifier/BitRoundTest.lean`). `+choice` as for the mixes: the type `Fp64.Fq2`
-- and its field's instance. The honest values are sums over the whole cube that is left.
assert_computable PQZcash.Hinoki.Composition.roundPoints +choice
assert_axioms PQZcash.Hinoki.Composition.nodup_roundPoints
assert_computable PQZcash.Hinoki.Composition.productClaimAt +choice
assert_computable PQZcash.Hinoki.Composition.roundSetOfTest +choice
assert_axioms PQZcash.Hinoki.Composition.roundSetOfTest_iff
assert_computable PQZcash.Hinoki.Composition.roundSetTest +choice
assert_axioms PQZcash.Hinoki.Composition.roundSetTest_iff
assert_computable PQZcash.Hinoki.Composition.roundDataTest +choice
assert_axioms PQZcash.Hinoki.Composition.roundDataTest_iff
assert_computable PQZcash.Hinoki.Composition.roundSetsTest +choice
assert_axioms PQZcash.Hinoki.Composition.roundSetsTest_iff

-- The finders of the seven classes of the third and the fourth stage that have a datum, from a
-- function that gives the datum at every valid state (`Composition/Find/StageData.lean`).
-- `+choice` as for the finders that they are built with (`Finder.ofPallasStates`,
-- `Finder.ofFq2States`, `Finder.ofCircuitWorkFq2`: the lemmas in a finder's fields and the types
-- of the two fields) and for the tests (the instances of the two fields).
assert_computable PQZcash.Hinoki.Composition.Finder.ofPallasData +choice
assert_computable PQZcash.Hinoki.Composition.gateFinder +choice
assert_computable PQZcash.Hinoki.Composition.projectionFinder +choice
assert_computable PQZcash.Hinoki.Composition.formsFinder +choice
assert_computable PQZcash.Hinoki.Composition.batchMixFinder +choice
assert_computable PQZcash.Hinoki.Composition.batchRoundFinder +choice
assert_computable PQZcash.Hinoki.Composition.mixFinder +choice
assert_computable PQZcash.Hinoki.Composition.roundFinder +choice

-- The opening's part (`Soundness/Composition/Find/Opening.lean`): a finder for the class of each
-- round, from the finders of the hits and the computed twins of the classes' tests, and the
-- stage's two finders, its classes in the order of the rounds and its event. The `+choice` is
-- in what is erased: the types name the classes, which are specifications, and the hit finders
-- (`blockFinder`, `workFinder`, `workTestFinder`) take it through proofs; the reading of the
-- log (`Reading.ofLog`) through `Beep.committedWord`, whose rows are decoded by CompPoly's
-- `ByteCodec F128`, whose proof fields use it.
assert_computable PQZcash.Hinoki.Composition.Opening.BehindWork.decidable
assert_computable PQZcash.Hinoki.Composition.Opening.bindingFinder +choice
assert_computable PQZcash.Hinoki.Composition.Opening.tiedFinder +choice
assert_computable PQZcash.Hinoki.Composition.Opening.pointsFinder +choice
assert_computable PQZcash.Hinoki.Composition.Opening.queriesFinder +choice
assert_computable PQZcash.Hinoki.Composition.Opening.roundFinder +choice
assert_computable PQZcash.Hinoki.Composition.Opening.waysFinder +choice
assert_computable PQZcash.Hinoki.Composition.Opening.extraFinder +choice

-- The eight events of two answers (`Soundness/Composition/Find/Pairs.lean`): each event's finder
-- by name, matched to its place in `pairEvents`, and the eight joined in the list's order. The
-- `+choice` is that of the finder of a guessed work (`workGuessFinder`), which is pinned with
-- it, and of the lemma that the empty list has no event (`not_exists_mem_nil_event`).
assert_computable PQZcash.Hinoki.Composition.pairsFinder +choice

-- The break of a log (`Soundness/Composition/Find/Break.lean`): the finders of the classes of
-- the five stages and of the events joined in the order of `classesOf` and `pairsOf`; its scan
-- returns the witness of the class or event, with its place. And the reduction with the break
-- returned (`Soundness/Bound/BreakFound.lean`), which takes the break of the log of the game
-- (`logOf`, which is computed and pinned with `Composition/Verifier.lean` above).
assert_computable PQZcash.Hinoki.Composition.breakFinder +choice
assert_computable PQZcash.Hinoki.Composition.breakOf +choice
assert_axioms PQZcash.Hinoki.Composition.isSome_breakOf_iff
assert_axioms PQZcash.Hinoki.Composition.Recovery.verifyWithin_soundness_read_break_capstone

-- The fifth stage's reading is computed. The inputs of the reduction are those that the
-- replay of the third and the fourth stage reads back from the circuit transcript (`leaves?`,
-- `Bitz/InputsAt.lean`), so `inputsOfCircuit`, `inputsAt`, `bitzReading`, the sixth stage's
-- `claimAsk` and `sixthReading`, and the fifth stage's finders at its reading are computed. The
-- `+choice` is that of `leaves?`, which is pinned with it above, and of the twins and searches
-- for the finders; nothing computed calls `Classical.choice`.
assert_computable PQZcash.Hinoki.Composition.BitzTie.bitzReading +choice
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.claimAsk +choice
assert_computable PQZcash.Hinoki.Composition.RingSwitchTie.sixthReading +choice
assert_computable PQZcash.Hinoki.Composition.BitzTie.bitzStageWaysFinder +choice

/-! ## The finders of the third and the fourth stage's classes, joined -/

-- The finders of the third stage's classes
-- (`PQZcash/Hinoki/Soundness/Composition/Find/Pallas.lean`): a finder for the class of each way
-- of `pallasStageTies`. The five whose set is read from the datum of a state are those of
-- `Find/StageData.lean` with the datum found by the replay (`pallasAt?`, whose lemma takes the
-- replay of each prefix and no validity); the three with no datum are the finder of the test of
-- their sets. The classes by name (`PallasClass`), listed in the order of the stage's ties with
-- lengths that the key gives (`pallasClasses`, `map_way_pallasClasses`); the stage adds no event
-- (`pallasStageTies_extra`). The stage's two finders, joined over the names
-- (`pallasStageWaysFinder`, with its parts and the place of a witness) and of no event
-- (`pallasStageExtraFinder`). The `+choice` of the finders of the classes is that of the
-- arithmetic of the Pallas base field in the tests and in the replay (the instances' proof
-- fields); that of `pallasStageExtraFinder`, which scans nothing, is that of the ties in the
-- property that it is for and of the proof that they have no event.
assert_computable PQZcash.Hinoki.Composition.pointWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.gateWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.ownWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.projectionWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.batchMixWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.batchRoundWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.batchSacrificeWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.formsWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.pallasClasses
assert_axioms PQZcash.Hinoki.Composition.map_way_pallasClasses
assert_axioms PQZcash.Hinoki.Composition.pallasStageTies_ways
assert_axioms PQZcash.Hinoki.Composition.pallasStageTies_extra
assert_computable PQZcash.Hinoki.Composition.PallasClass.finder +choice
assert_computable PQZcash.Hinoki.Composition.pallasStageWaysFinder +choice
assert_computable PQZcash.Hinoki.Composition.pallasStageExtraFinder +choice

-- The finders of the fourth stage's classes
-- (`PQZcash/Hinoki/Soundness/Composition/Find/BitSumcheck.lean`): the finders of a mix of the
-- columns and of a round of the bit sumcheck are those of `Find/StageData.lean` with the datum
-- found by the replay (`mixAt?`, `roundAt?`, whose lemmas take no hypothesis). The classes by
-- name (`BitSumcheckClass`), listed in the order of the stage's ties (`bitSumcheckClasses`,
-- `map_way_bitSumcheckClasses`); the stage adds no event (`bitSumcheckTies_extra`). The stage's
-- two finders, joined over the names (`bitSumcheckWaysFinder`, with its parts and the place of a
-- witness) and of no event (`bitSumcheckExtraFinder`). The `+choice` of the finders of the
-- classes is that of the arithmetic of the extension of the fp64 field in the tests and of the
-- Pallas base field in the replay (the instances' proof fields); that of
-- `bitSumcheckExtraFinder`, which scans nothing, is that of the ties in the property that it is
-- for and of the proof that they have no event.
assert_computable PQZcash.Hinoki.Composition.mixWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.roundWayFinder +choice
assert_computable PQZcash.Hinoki.Composition.bitSumcheckClasses
assert_axioms PQZcash.Hinoki.Composition.map_way_bitSumcheckClasses
assert_axioms PQZcash.Hinoki.Composition.bitSumcheckTies_ways
assert_axioms PQZcash.Hinoki.Composition.bitSumcheckTies_extra
assert_computable PQZcash.Hinoki.Composition.BitSumcheckClass.finder +choice
assert_computable PQZcash.Hinoki.Composition.bitSumcheckWaysFinder +choice
assert_computable PQZcash.Hinoki.Composition.bitSumcheckExtraFinder +choice

/-! ## The ledger (`Ledger/Model.lean`) -/

assert_axioms PQZcash.Ledger.Model.heightsMonotone_of_heightsStep

/-! ## Effects (`Ledger/Effects.lean`) -/

assert_computable PQZcash.Ledger.Effects.positionedOutputs
assert_computable PQZcash.Ledger.Effects.blocksBefore
assert_computable PQZcash.Ledger.Effects.nonZeroSpends
assert_axioms PQZcash.Ledger.Effects.nodup_positioned
assert_axioms PQZcash.Ledger.Effects.mem_positioned_iff
assert_axioms PQZcash.Ledger.Effects.takeWhile_prefix_takeWhile
assert_axioms PQZcash.Ledger.Effects.blocksBefore_prefix_take

/-! ## Multi-pool balance integrity (`Ledger/Balance.lean`) -/

assert_computable PQZcash.Ledger.Balance.shieldedBalance
assert_computable PQZcash.Ledger.Balance.transparentBalance
assert_computable PQZcash.Ledger.Balance.issuanceTotal
assert_computable PQZcash.Ledger.Balance.removedTotal
assert_axioms PQZcash.Ledger.Balance.sum_creditsFrom_none
assert_computable PQZcash.Ledger.Balance.chainValuePoolBalance
assert_computable PQZcash.Ledger.Balance.blockEnd
assert_axioms PQZcash.Ledger.Balance.take_blockEnd
assert_axioms PQZcash.Ledger.Balance.sum_subsidy_take
assert_axioms PQZcash.Ledger.Balance.blocksBefore_eq_filter
assert_axioms PQZcash.Ledger.Balance.sum_feeDelta_blocksBefore
assert_axioms PQZcash.Ledger.Balance.sum_chainValuePoolBalances_eq_issuance
assert_axioms PQZcash.Ledger.Balance.chainValuePoolBalance_eq_shieldedBalance
assert_axioms PQZcash.Ledger.Balance.shieldedBalance_nonneg
assert_axioms PQZcash.Ledger.Balance.balanceIntegrityBefore_of_balanceSubset

/-! ## Balance-subset, from pinned spends (`Ledger/BalanceSubset.lean`) -/

assert_computable PQZcash.Ledger.BalanceSubset.collect
assert_computable PQZcash.Ledger.BalanceSubset.findRepeat
assert_computable PQZcash.Ledger.BalanceSubset.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_le_of_injective
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_positioned_le
assert_axioms PQZcash.Ledger.BalanceSubset.injective_of_findRepeat_eq_none

/-! ## A path in a rehashed tree (`Ledger/Merkle.lean`) -/

assert_computable PQZcash.Vocabulary.RehashedTree.pathRoot
assert_computable PQZcash.Vocabulary.RehashedTree.treeRoot
assert_computable PQZcash.Ledger.Merkle.leafOrCollision +choice
assert_axioms PQZcash.Ledger.Merkle.nodePos_add
assert_axioms PQZcash.Ledger.Merkle.testBit_add
assert_axioms PQZcash.Ledger.Merkle.leafOrCollision

/-! ## Pinning a spend of the IronwoodJoinSplit (`Ledger/IronwoodJoinSplit.lean`) -/

assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.NoteTuple.note +choice
assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.Creation.note +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.spentTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.createdTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.spentNote_cmx
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.derivedKeys +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.commitIvk_rivk
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak

/-! ## Key binding, ported from the Ironwood formalization (`Security/KeyBinding/Basic.lean`)

The entries are the Ironwood formalization's own, for the declarations ported. -/

assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofOpeningBreak +choice
assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofBreak +choice
assert_axioms PQZcash.Security.KeyBinding.Extractor.card_ivk_ge
assert_axioms PQZcash.Security.KeyBinding.commit_scalar_pm
assert_axioms PQZcash.Security.KeyBinding.rivk_eq_finalOracle
assert_axioms PQZcash.Security.KeyBinding.sameIvk_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.openingBreak_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.break_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.residual_of_finalQuery_eq
assert_axioms PQZcash.Security.KeyBinding.nk_pinned
assert_axioms PQZcash.Security.KeyBinding.ak_pinned
assert_axioms PQZcash.Security.KeyBinding.qk_or_sk_pinned
assert_axioms PQZcash.Security.KeyBinding.collision_mem_shifted_pm

/-! ## Balance-subset for the Ironwood pool (`Ledger/IronwoodPool.lean`) -/

assert_computable PQZcash.Ledger.IronwoodPool.pinSpend +choice
assert_computable PQZcash.Ledger.IronwoodPool.pinAt +choice
assert_computable PQZcash.Ledger.IronwoodPool.repeatBreak +choice
assert_computable PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodPool.createdBefore_eq_append
assert_axioms PQZcash.Ledger.IronwoodPool.exists_anchor
assert_axioms PQZcash.Ledger.IronwoodPool.nf_ne
assert_axioms PQZcash.Ledger.IronwoodPool.action_positioned_ne
assert_axioms PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak

/-! ## The Ironwood pool in the model's ledger (`Ledger/IronwoodBalance.lean`) -/

assert_computable PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak +choice
assert_computable PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle +choice
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.nonZeroSpends
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.positionedOutputs
assert_axioms PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle_conserves
