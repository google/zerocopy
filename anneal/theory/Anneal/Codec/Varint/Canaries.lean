-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.CanonicalDiode
public import Anneal.Codec.Varint

public section

/-!
# Kernel-Checked Canaries for `Anneal.Codec.Varint`

Positive concrete round-trip witnesses and negative refutation theorems
(`0` `sorryAx`, `0` `._unsafe_rec`, `0` `_sparseCasesOn`, axioms
`⊆ [propext]`) exercising:

1. **Unsigned 32-bit & 64-bit LEB128 (`Varint32`, `Varint64`):**
   Exact encodings, prefix round-trips with trailing suffixes, and whole-input
   round-trips at `0`, `1`, `127`, `128`, `16383`, `16384`, `2^31 - 1`,
   `2^32 - 1`, and `2^64 - 1`.
2. **Non-Negative 32-bit Varint (`Varint32NonNegative`):**
   Boundary round-trips at `0`, `127`, `128`, and `2^31 - 1`, plus rejection
   of `2^31` (5th byte `0x08`).
3. **ZigZag 32-bit & 64-bit Signed Varints (`VarintS32`, `VarintS64`):**
   Bijection and wire round-trips at `0`, `-1`, `1`, `-2`, `2^31 - 1`,
   `-2^31`, `2^63 - 1`, and `-2^63`.
4. **Negative Refutation Canaries:**
   Overlong encodings (`[0x80, 0x00]`, `[0x81, 0x00]`, `[0x80, 0x80, 0x00]`),
   truncated streams (`[]`, `[0x80]`, 4-byte and 9-byte continuations),
   5th-byte (`b₄ = 0x10`) and 10th-byte (`b₉ = 0x02`) overflow encodings, and
   over-length continuation streams.
5. **Framed Sequence Composition (`CanonicalDiode.listCodec`):**
   Lawful multi-varint stream round-trip via `listCodec Varint32`.
-/

namespace Anneal.Codec.Varint.Canaries

open Anneal.InitLemmas
open Anneal.CanonicalDiode
open Anneal.Codec.Varint

abbrev b8 (n : Nat) : UInt8 := UInt8.ofNat n

abbrev u32 (n : Nat) : UInt32 := UInt32.ofNat n

abbrev u64 (n : Nat) : UInt64 := UInt64.ofNat n

/-! ## 1. Unsigned 32-bit & 64-bit Concrete Round-Trips -/

/-- Exact canonical wire encodings for `Varint32` boundary values: `0`, `1`,
`127`, `128`, `16383`, `16384`, `2^31 - 1`, and `2^32 - 1`. -/
theorem canary_varint32_encodings :
    encodeVarint32 (u32 0) = [b8 0x00] ∧
    encodeVarint32 (u32 1) = [b8 0x01] ∧
    encodeVarint32 (u32 127) = [b8 0x7F] ∧
    encodeVarint32 (u32 128) = [b8 0x80, b8 0x01] ∧
    encodeVarint32 (u32 16383) = [b8 0xFF, b8 0x7F] ∧
    encodeVarint32 (u32 16384) = [b8 0x80, b8 0x80, b8 0x01] ∧
    encodeVarint32 (u32 2147483647) =
      [b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF, b8 0x07] ∧
    encodeVarint32 (u32 4294967295) =
      [b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF, b8 0x0F] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete prefix and whole-input round-trips for `Varint32` boundary
values with an unconsumed trailing suffix `[0xAA, 0xBB]`. -/
theorem canary_varint32_roundtrips :
    decodeVarint32 (encodeVarint32 (u32 0) ++ [b8 0xAA, b8 0xBB]) =
      some (u32 0, [b8 0xAA, b8 0xBB]) ∧
    decodeVarint32 (encodeVarint32 (u32 1) ++ [b8 0xAA]) =
      some (u32 1, [b8 0xAA]) ∧
    decodeVarint32 (encodeVarint32 (u32 127) ++ [b8 0xAA]) =
      some (u32 127, [b8 0xAA]) ∧
    decodeVarint32 (encodeVarint32 (u32 128) ++ [b8 0xAA]) =
      some (u32 128, [b8 0xAA]) ∧
    decodeVarint32 (encodeVarint32 (u32 16383) ++ [b8 0xAA]) =
      some (u32 16383, [b8 0xAA]) ∧
    decodeVarint32 (encodeVarint32 (u32 16384) ++ [b8 0xAA]) =
      some (u32 16384, [b8 0xAA]) ∧
    decodeVarint32 (encodeVarint32 (u32 2147483647) ++ [b8 0xAA]) =
      some (u32 2147483647, [b8 0xAA]) ∧
    Varint32.whole.dec (encodeVarint32 (u32 4294967295)) =
      some (u32 4294967295) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact wire encoding and round-trip for `Varint64` including `0`, `16384`,
`2^32 - 1`, and `2^64 - 1` (10 bytes, final byte `0x01`). -/
theorem canary_varint64_roundtrips :
    encodeVarint64 (u64 0) = [b8 0x00] ∧
    encodeVarint64 (u64 16384) = [b8 0x80, b8 0x80, b8 0x01] ∧
    encodeVarint64 (u64 18446744073709551615) =
      [b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF,
       b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF, b8 0x01] ∧
    decodeVarint64
      (encodeVarint64 (u64 18446744073709551615) ++ [b8 0x42]) =
      some (u64 18446744073709551615, [b8 0x42]) ∧
    Varint64.whole.dec (encodeVarint64 (u64 4294967295)) =
      some (u64 4294967295) ∧
    Varint64.whole.dec (encodeVarint64 (u64 18446744073709551615)) =
      some (u64 18446744073709551615) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Non-Negative Signed 32-bit Varint Witnesses -/

@[expose] def nn0 : NonNegInt32 := ⟨0, by decide⟩
@[expose] def nn127 : NonNegInt32 := ⟨127, by decide⟩
@[expose] def nn128 : NonNegInt32 := ⟨128, by decide⟩
@[expose] def nnMax : NonNegInt32 := ⟨2147483647, by decide⟩

/-- Boundary round-trips for `Varint32NonNegative` (`0`, `127`, `128`,
`2^31 - 1`). -/
theorem canary_varint32NonNegative_roundtrips :
    Varint32NonNegative.dec (Varint32NonNegative.enc nn0 ++ [b8 0x77]) =
      some (nn0, [b8 0x77]) ∧
    Varint32NonNegative.dec (Varint32NonNegative.enc nn127 ++ []) =
      some (nn127, []) ∧
    Varint32NonNegative.dec (Varint32NonNegative.enc nn128 ++ []) =
      some (nn128, []) ∧
    Varint32NonNegative.whole.dec (Varint32NonNegative.enc nnMax) =
      some nnMax :=
  ⟨varint32NonNegative_prefixDecEnc nn0 [b8 0x77],
   varint32NonNegative_prefixDecEnc nn127 [],
   varint32NonNegative_prefixDecEnc nn128 [],
   varint32NonNegative_whole_lawful.1 nnMax⟩

/-! ## 3. ZigZag 32-bit & 64-bit Signed Varint Witnesses -/

@[expose] def s32Zero : SInt32 :=
  ⟨Int.ofNat 0, ⟨int_negSucc_le_ofNat _ 0, (int_ofNat_lt_iff _ _).mpr (by decide)⟩⟩

@[expose] def s32Neg1 : SInt32 :=
  ⟨Int.negSucc 0, ⟨(int_negSucc_le_negSucc_iff _ _).mpr (by decide),
    int_negSucc_lt_ofNat _ _⟩⟩

@[expose] def s32Pos1 : SInt32 :=
  ⟨Int.ofNat 1, ⟨int_negSucc_le_ofNat _ 1, (int_ofNat_lt_iff _ _).mpr (by decide)⟩⟩

@[expose] def s32Neg2 : SInt32 :=
  ⟨Int.negSucc 1, ⟨(int_negSucc_le_negSucc_iff _ _).mpr (by decide),
    int_negSucc_lt_ofNat _ _⟩⟩

@[expose] def s32Max : SInt32 :=
  ⟨Int.ofNat 2147483647, ⟨int_negSucc_le_ofNat _ _,
    (int_ofNat_lt_iff _ _).mpr (by decide)⟩⟩

@[expose] def s32Min : SInt32 :=
  ⟨Int.negSucc 2147483647, ⟨(int_negSucc_le_negSucc_iff _ _).mpr (by decide),
    int_negSucc_lt_ofNat _ _⟩⟩

@[expose] def s64Neg1 : SInt64 :=
  ⟨Int.negSucc 0, ⟨(int_negSucc_le_negSucc_iff _ _).mpr (by decide),
    int_negSucc_lt_ofNat _ _⟩⟩

@[expose] def s64Max : SInt64 :=
  ⟨Int.ofNat 9223372036854775807, ⟨int_negSucc_le_ofNat _ _,
    (int_ofNat_lt_iff _ _).mpr (by decide)⟩⟩

@[expose] def s64Min : SInt64 :=
  ⟨Int.negSucc 9223372036854775807,
    ⟨(int_negSucc_le_negSucc_iff _ _).mpr (by decide),
     int_negSucc_lt_ofNat _ _⟩⟩

/-- Concrete ZigZag mappings and signed LEB128 round-trips for `VarintS32`
and `VarintS64` across zero, small signed integers, and min/max extrema. -/
theorem canary_zigzag_signed_roundtrips :
    zigzagEncode32 s32Zero = u32 0 ∧
    zigzagEncode32 s32Neg1 = u32 1 ∧
    zigzagEncode32 s32Pos1 = u32 2 ∧
    zigzagEncode32 s32Neg2 = u32 3 ∧
    zigzagEncode32 s32Max = u32 4294967294 ∧
    zigzagEncode32 s32Min = u32 4294967295 ∧
    VarintS32.enc s32Neg1 = [b8 0x01] ∧
    VarintS32.enc s32Pos1 = [b8 0x02] ∧
    VarintS32.enc s32Min = [b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF, b8 0x0F] ∧
    VarintS32.whole.dec (VarintS32.enc s32Min) = some s32Min ∧
    VarintS32.whole.dec (VarintS32.enc s32Max) = some s32Max ∧
    zigzagEncode64 s64Neg1 = u64 1 ∧
    zigzagEncode64 s64Max = u64 18446744073709551614 ∧
    zigzagEncode64 s64Min = u64 18446744073709551615 ∧
    VarintS64.whole.dec (VarintS64.enc s64Min) = some s64Min ∧
    VarintS64.whole.dec (VarintS64.enc s64Max) = some s64Max :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   varintS32_whole_lawful.1 s32Min,
   varintS32_whole_lawful.1 s32Max,
   rfl, rfl, rfl,
   varintS64_whole_lawful.1 s64Min,
   varintS64_whole_lawful.1 s64Max⟩

/-! ## 4. Negative / Refutation Canaries (Overlong, Truncated, Overflow) -/

/-- Overlong encodings with trailing zero continuation bytes are strictly
rejected by every canonical varint decoder. -/
theorem canary_reject_overlong :
    decodeVarint32 [b8 0x80, b8 0x00] = none ∧
    decodeVarint32 [b8 0x81, b8 0x00] = none ∧
    decodeVarint32 [b8 0x80, b8 0x80, b8 0x00] = none ∧
    decodeVarint32 [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x00] = none ∧
    decodeVarint64 [b8 0x80, b8 0x00] = none ∧
    decodeVarint64
      [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80,
       b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x00] = none ∧
    decodeVarint32NonNegative [b8 0x80, b8 0x00] = none ∧
    VarintS32.dec [b8 0x80, b8 0x00] = none ∧
    VarintS64.dec [b8 0x80, b8 0x00] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Truncated streams (empty input or unterminated continuation bytes) are
strictly rejected. -/
theorem canary_reject_truncated :
    decodeVarint32 [] = none ∧
    decodeVarint32 [b8 0x80] = none ∧
    decodeVarint32 [b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF] = none ∧
    decodeVarint64 [] = none ∧
    decodeVarint64 [b8 0x80] = none ∧
    decodeVarint64
      [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80,
       b8 0x80, b8 0x80, b8 0x80, b8 0x80] = none ∧
    decodeVarint32NonNegative [b8 0x80] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 5th-byte high-bit overflow (`b₄ ≥ 0x10` for `Varint32`, `b₄ ≥ 0x08` for
`Varint32NonNegative`), 10th-byte overflow (`b₉ ≥ 0x02` for `Varint64`), and
excess continuation bytes are strictly rejected. -/
theorem canary_reject_overflow :
    decodeVarint32 [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x10] = none ∧
    decodeVarint32 [b8 0xFF, b8 0xFF, b8 0xFF, b8 0xFF, b8 0x7F] = none ∧
    decodeVarint32 [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x01] =
      none ∧
    decodeVarint32NonNegative
      [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x08] = none ∧
    decodeVarint64
      [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80,
       b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x02] = none ∧
    decodeVarint64
      [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80,
       b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x01] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Step-Bound & Framed Sequence Canaries -/

/-- Worst-case byte-inspection counts remain bounded by `5` (`Varint32`) and
`10` (`Varint64`) even on hostile over-length continuation streams. -/
theorem canary_varint_step_bounds :
    decodeVarint32Steps [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80] =
      5 ∧
    decodeVarint64Steps
      [b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80,
       b8 0x80, b8 0x80, b8 0x80, b8 0x80, b8 0x80] = 10 :=
  ⟨rfl, rfl⟩

/-- `CanonicalDiode.listCodec Varint32` inherits full lawfulness and cleanly
round-trips a multi-element framed varint stream. -/
theorem canary_varint32_listCodec :
    Lawful (listCodec Varint32) ∧
    (listCodec Varint32).dec
      ((listCodec Varint32).enc [u32 0, u32 127, u32 128, u32 16384]) =
      some [u32 0, u32 127, u32 128, u32 16384] :=
  ⟨listCodec_lawful varint32_prefixDecEnc varint32_prefixEncDec
     varint32_nonEmptyEnc,
   rfl⟩

end Anneal.Codec.Varint.Canaries

end
