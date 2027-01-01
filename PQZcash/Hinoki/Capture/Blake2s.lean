module

public import PQZcash.Hash.Blake2s

@[expose] public section

/-!
# Checking Hinoki `key/v2` digests with BLAKE2s

Serialization and BLAKE2s digest check for `zcash/halo2-hinoki/key/v2`
(`crates/hinoki/src/proof/mod.rs` and `crates/hinoki/src/pcs/beep/mod.rs`) in
`zakura-core/common` at revision `901b33cfaafd88405c464aeccec7e9ae6dfbf3a1`.
-/

namespace PQZcash.Hinoki.Capture.Blake2s

/-! ## Upstream protocol constants (`crates/hinoki/src/pcs/beep/mod.rs`, `proof/mod.rs`) -/

/-- Security target in bits (`TARGET`). -/
def target : ℕ := 128

/-- Field width in bits (`FIELD_BITS`). -/
def fieldBits : ℕ := 128

/-- Default Johnson slack log (`JOHNSON_SLACK_LOG`). -/
def johnsonSlackLog : UInt32 := 8

/-- Witness binding sample count (`BINDING_SAMPLES`). -/
def bindingSamples : ℕ := 2

/-- Sumcheck proof-of-work threshold (`WORK_BITS`). -/
def workBits : UInt32 := 10

/-- Parameters of a `zcash/halo2-hinoki/key/v2` digest in `zakura-core/common`. -/
structure KeyDigestV2 where
  /-- Application transcript domain bytes. -/
  domain : List UInt8
  /-- 32-byte compiled relation digest. -/
  circuitDigest : Vector UInt8 32
  /-- Base-two logarithm of the row count. -/
  logRows : UInt8
  /-- Base-two logarithm of the total witness grid bit count. -/
  logBits : UInt8
  /-- Six-byte BEEP opening frame. -/
  beepFrame : Vector UInt8 6
  /-- Number of occupied data words (`Policy::data_words`). -/
  dataWords : ℕ
  /-- Per-level explicit Johnson slack logs. -/
  slackLogs : List UInt8
  /-- Expected 32-byte BLAKE2s digest. -/
  expected : Vector UInt8 32

/-- Encode a `UInt32` as 4 little-endian bytes. -/
def encodeU32LE (n : UInt32) : List UInt8 :=
  [ n.toUInt8
  , (n >>> 8).toUInt8
  , (n >>> 16).toUInt8
  , (n >>> 24).toUInt8 ]

/-- Serialize the bytes hashed under `zcash/halo2-hinoki/key/v2` in
`crates/hinoki/src/proof/mod.rs` and `crates/hinoki/src/pcs/beep/mod.rs`. -/
def KeyDigestV2.input (k : KeyDigestV2) : List UInt8 :=
  Hash.Blake2s.encodeU64LE k.domain.length
    ++ k.domain
    ++ k.circuitDigest.toList
    ++ [k.logRows, k.logBits]
    ++ k.beepFrame.toList
    ++ Hash.Blake2s.encodeU64LE k.dataWords
    ++ Hash.Blake2s.encodeU64LE target
    ++ Hash.Blake2s.encodeU64LE fieldBits
    ++ encodeU32LE johnsonSlackLog
    ++ Hash.Blake2s.encodeU64LE bindingSamples
    ++ k.slackLogs
    ++ encodeU32LE workBits

/-- UTF-8 bytes of `"zcash/halo2-hinoki/key/v2"`. Stored as bytes so `module`-mode kernel
reduction evaluates `KeyDigestV2.compute` directly (without reducing `String.toUTF8`). -/
def keyV2DomainBytes : List UInt8 :=
  [0x7a, 0x63, 0x61, 0x73, 0x68, 0x2f, 0x68, 0x61, 0x6c, 0x6f, 0x32, 0x2d,
   0x68, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x6b, 0x65, 0x79, 0x2f, 0x76, 0x32]

/-- Compute the `zcash/halo2-hinoki/key/v2` digest using BLAKE2s. -/
def KeyDigestV2.compute (k : KeyDigestV2) : Vector UInt8 32 :=
  Hash.Blake2s.suiteDomainBytes keyV2DomainBytes k.input

/-- Check that `k.compute` equals `k.expected`. -/
def KeyDigestV2.matches (k : KeyDigestV2) : Bool :=
  k.compute.toList == k.expected.toList

/-! ## Cross-check against `zakura-core/common` `product_gate` -/

/-- The pinned `product_gate` key from `crates/hinoki/src/proof/tests/known_answers.rs`
at `zakura-core/common` `901b33cfaafd88405c464aeccec7e9ae6dfbf3a1`. -/
def productGateKeyV2 : KeyDigestV2 :=
  { domain := [0x6b, 0x6e, 0x6f, 0x77, 0x6e, 0x20, 0x61, 0x6e, 0x73, 0x77, 0x65, 0x72,
      0x73]
    circuitDigest := #v[0x0e, 0xfa, 0xca, 0xa4, 0x6b, 0xa5, 0x41, 0x3f, 0x38, 0x21, 0x6b, 0x24,
      0x7e, 0x62, 0x09, 0x1b, 0xf0, 0x47, 0x02, 0x83, 0x74, 0x41, 0x44, 0x5c,
      0xa3, 0xa3, 0xb0, 0x11, 0x20, 0x69, 0x3c, 0xec]
    logRows := 16
    logBits := 20
    beepFrame := #v[0xed, 0x12, 0x04, 0x76, 0x03, 0x38]
    dataWords := 857
    slackLogs := [14, 10]
    expected := #v[0x87, 0xf6, 0xaa, 0x28, 0x11, 0x41, 0x13, 0xe9, 0x83, 0xb3, 0x01, 0x9c,
      0xf8, 0xb0, 0x3c, 0x4f, 0x28, 0xe0, 0x94, 0x25, 0x41, 0x43, 0xbb, 0x44,
      0x28, 0x40, 0x11, 0x26, 0x8d, 0xf6, 0x27, 0x99] }

/-- `KeyDigestV2.compute` agrees byte-for-byte with `zakura-core/common`'s pinned
`product_gate` key digest (`crates/hinoki/src/proof/tests/known_answers.rs`). -/
theorem productGateKeyV2_matches : productGateKeyV2.matches = true := by
  decide +kernel

end PQZcash.Hinoki.Capture.Blake2s
