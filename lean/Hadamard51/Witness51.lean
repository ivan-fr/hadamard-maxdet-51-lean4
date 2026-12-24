module

public import Hadamard51.EhlichDet

@[expose] public section

/-!
# End-to-End Pure-Kernel Verification of an Order-51 Ehlich Block-Gram Matrix

This file verifies purely inside the Lean 4.37.0 kernel (`0 sorry`, `0 axiom`, `0 native_decide`):
1. Soundness of 64-bit SWAR popcount (`pop64_eq_bitCount`) and 51-bit dot-product / 4-way
   Hadamard product identities (`bitDot_eq_sub_two_pop64`, `bitQuad_eq_sub_two_pop64`).
2. Exact 4-block Ehlich Gram identity `M_51 * M_51ᵀ = G_Ehlich` (`M_51_gram`).
3. Main existential determinant theorem `exists_hadamard_maxdet_record_n51`:
     `|M_51.det| = 2^98 * 3^29 = 2^50 * 19317733870423975124426293248 > 2^50 * 17776121037665193653653203125`
   (surpassing the published October 2026 Caltech benchmark; see README for prior EinsteinArena /
   Leaps in Bounds witnesses by `kgrey`, Nov 15 & Nov 22, 2026).
4. Non-self-duality (`M_51ᵀ * M_51 ≠ M_51 * M_51ᵀ`) and full Hadamard inequivalence
   (`¬ HadamardEquiv M_51 M_51ᵀ`) via signed-permutation invariance of the `|G_ij| = 3`
   degree (`deg3_invariant`) and the 4-way row profile on the unique 6-block (`profile4_invariant`).
5. Exact generation of `M_51` from its 179-bit `ℤ₃ × ℤ₅` block-circulant representation
   (`M_51_eq_generated`).
-/

open Matrix Finset

namespace Hadamard51

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-! ### 1. Verified 64-Bit SWAR Popcount -/

/-- 64-bit bit-parallel SWAR popcount (pure kernel-reducible `UInt64` operations). -/
def pop64 (x : UInt64) : Nat :=
  let m1  : UInt64 := 0x5555555555555555
  let m2  : UInt64 := 0x3333333333333333
  let m4  : UInt64 := 0x0f0f0f0f0f0f0f0f
  let m8  : UInt64 := 0x00ff00ff00ff00ff
  let m16 : UInt64 := 0x0000ffff0000ffff
  let m32 : UInt64 := 0x00000000ffffffff
  let x1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x3 := (x2 &&& m4) + ((x2 >>> 4) &&& m4)
  let x4 := (x3 &&& m8) + ((x3 >>> 8) &&& m8)
  let x5 := (x4 &&& m16) + ((x4 >>> 16) &&& m16)
  ((x5 &&& m32) + ((x5 >>> 32) &&& m32)).toNat

private def pack (w N : Nat) (f : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range N, f k * 2 ^ (k * w)

private def laneMask (w N : Nat) : Nat :=
  pack (2 * w) N (fun _ => 2 ^ w - 1)

private lemma pack_lt (w N : Nat) (f : Nat → Nat) (hf : ∀ k < N, f k < 2 ^ w) :
    pack w N f < 2 ^ (N * w) := by
  induction N with
  | zero => simp [pack]
  | succ N ih =>
    have h1 : pack w N f < 2 ^ (N * w) := ih (fun k hk => hf k (by omega))
    have h2 : f N + 1 ≤ 2 ^ w := hf N (by omega)
    have h3 : (f N + 1) * 2 ^ (N * w) ≤ 2 ^ w * 2 ^ (N * w) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ w * 2 ^ (N * w) = 2 ^ ((N + 1) * w) := by
      rw [← Nat.pow_add]; congr 1; ring
    have h5 : 2 ^ (N * w) + f N * 2 ^ (N * w) = (f N + 1) * 2 ^ (N * w) := by ring
    unfold pack at h1 ⊢
    rw [Finset.sum_range_succ]
    omega

private lemma pack_testBit (w N : Nat) (hw : 0 < w) (f : Nat → Nat) (hf : ∀ k < N, f k < 2 ^ w)
    (i : Nat) :
    (pack w N f).testBit i = if i / w < N then (f (i / w)).testBit (i % w) else false := by
  induction N with
  | zero => simp [pack]
  | succ N ih =>
    have hlt : pack w N f < 2 ^ (N * w) := pack_lt w N f (fun k hk => hf k (by omega))
    have hsum : pack w (N + 1) f = pack w N f + (f N <<< (N * w)) := by
      unfold pack; rw [Finset.sum_range_succ, Nat.shiftLeft_eq]
    have hor : pack w N f + (f N <<< (N * w)) = pack w N f ||| (f N <<< (N * w)) := by
      rw [Nat.add_comm, Nat.or_comm]
      exact Nat.shiftLeft_add_eq_or_of_lt hlt (f N)
    rw [hsum, hor, Nat.testBit_or, Nat.testBit_shiftLeft, ih (fun k hk => hf k (by omega))]
    have hdiv := Nat.div_add_mod i w
    have hmod : i % w < w := Nat.mod_lt i hw
    by_cases hltN : i / w < N
    · have hi1 : i / w < N + 1 := by omega
      have hge : ¬(N * w ≤ i) := by
        have : w * (i / w + 1) ≤ w * N := Nat.mul_le_mul_left w (by omega)
        nlinarith
      simp [hltN, hi1, hge]
    · by_cases heq : i / w = N
      · have hdiv' : w * N + i % w = i := by rwa [heq] at hdiv
        have hge : N * w ≤ i := by rw [Nat.mul_comm]; omega
        have hsub : i - N * w = i % w := by rw [Nat.mul_comm]; omega
        simp [hge, hsub, heq]
      · have hi1 : ¬(i / w < N + 1) := by omega
        have hgt : N + 1 ≤ i / w := by omega
        have hmul : w * (N + 1) ≤ w * (i / w) := Nat.mul_le_mul_left w hgt
        have hmul2 : w * (N + 1) = N * w + w := by ring
        have hge : N * w ≤ i := by omega
        have hge2 : w ≤ i - N * w := by omega
        have hzero : (f N).testBit (i - N * w) = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (hf N (by omega)) (Nat.pow_le_pow_right (by omega) hge2))
        simp [hltN, hi1, hge, hzero]

private lemma laneMask_testBit (w N : Nat) (hw : 0 < w) (i : Nat) :
    (laneMask w N).testBit i = (decide (i / (2 * w) < N) && decide (i % (2 * w) < w)) := by
  unfold laneMask
  have hlt : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
    have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [pack_testBit (2 * w) N (by omega) (fun _ => 2 ^ w - 1) (fun _ _ => hlt)]
  by_cases hq : i / (2 * w) < N
  · simp [hq, Nat.testBit_two_pow_sub_one]
  · simp [hq]

private lemma pack_and_laneMask (w N : Nat) (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ k < 2 * N, f k < 2 ^ w) :
    pack w (2 * N) f &&& laneMask w N = pack (2 * w) N (fun k => f (2 * k)) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hf2 : ∀ k < N, f (2 * k) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_and, pack_testBit w (2 * N) hw f hf, laneMask_testBit w N hw,
    pack_testBit (2 * w) N (by omega) _ hf2]
  set q := i / (2 * w)
  set r := i % (2 * w)
  have hdiv : (2 * w) * q + r = i := Nat.div_add_mod i (2 * w)
  have hrmod : r < 2 * w := Nat.mod_lt i (by omega)
  by_cases hr : r < w
  · have hqi : i / w = 2 * q := by
      have : i = r + w * (2 * q) := by linarith
      rw [this, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hr]; omega
    have hri : i % w = r := by
      have : i = r + w * (2 * q) := by linarith
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    by_cases hq : q < N
    · have h2q : 2 * q < 2 * N := by omega
      simp [hq, hr, hqi, hri, h2q]
    · have h2q : ¬(2 * q < 2 * N) := by omega
      simp [hq, hr, hqi, h2q]
  · by_cases hq : q < N
    · have hzero : (f (2 * q)).testBit r = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf (2 * q) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hq, hr, hzero]
    · simp [hq, hr]

private lemma pack_shr_and_laneMask (w N : Nat) (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ k < 2 * N, f k < 2 ^ w) :
    (pack w (2 * N) f >>> w) &&& laneMask w N = pack (2 * w) N (fun k => f (2 * k + 1)) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hf2 : ∀ k < N, f (2 * k + 1) < 2 ^ (2 * w) := fun k hk =>
    lt_of_lt_of_le (hf (2 * k + 1) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.testBit_and, Nat.testBit_shiftRight, pack_testBit w (2 * N) hw f hf,
    laneMask_testBit w N hw, pack_testBit (2 * w) N (by omega) _ hf2]
  set q := i / (2 * w)
  set r := i % (2 * w)
  have hdiv : (2 * w) * q + r = i := Nat.div_add_mod i (2 * w)
  have hrmod : r < 2 * w := Nat.mod_lt i (by omega)
  by_cases hr : r < w
  · have hqi : (w + i) / w = 2 * q + 1 := by
      have : w + i = r + w * (2 * q + 1) := by linarith
      rw [this, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hr]; omega
    have hri : (w + i) % w = r := by
      have : w + i = r + w * (2 * q + 1) := by linarith
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    by_cases hq : q < N
    · have h2q : 2 * q + 1 < 2 * N := by omega
      simp [hq, hr, hqi, hri, h2q]
    · have h2q : ¬(2 * q + 1 < 2 * N) := by omega
      simp [hq, hr, hqi, h2q]
  · by_cases hq : q < N
    · have hzero : (f (2 * q + 1)).testBit r = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf (2 * q + 1) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hq, hr, hzero]
    · simp [hq, hr]

private lemma swar_step (w N : Nat) (hw : 0 < w) (h64 : 2 * N * w = 64)
    (a m : UInt64) (f : Nat → Nat)
    (ha : a.toNat = pack w (2 * N) f)
    (hm : m.toNat = laneMask w N)
    (hf : ∀ k < 2 * N, f k < 2 ^ w)
    (hsum : ∀ k < N, f (2 * k) + f (2 * k + 1) < 2 ^ (2 * w)) :
    ((a &&& m) + ((a >>> w.toUInt64) &&& m)).toNat =
      pack (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) := by
  have hNpos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this; omega
  have hw64 : w < 64 := by nlinarith
  have hw_nat : w.toUInt64.toNat = w := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hL : (a &&& m).toNat = pack (2 * w) N (fun k => f (2 * k)) := by
    change a.toNat &&& m.toNat = _
    rw [ha, hm, pack_and_laneMask w N hw f hf]
  have hshr : (a >>> w.toUInt64).toNat = a.toNat >>> w := by
    change a.toNat >>> (w.toUInt64.toNat % 64) = _
    rw [hw_nat, Nat.mod_eq_of_lt hw64]
  have hR : ((a >>> w.toUInt64) &&& m).toNat = pack (2 * w) N (fun k => f (2 * k + 1)) := by
    change (a >>> w.toUInt64).toNat &&& m.toNat = _
    rw [hshr, ha, hm, pack_shr_and_laneMask w N hw f hf]
  have hadd : pack (2 * w) N (fun k => f (2 * k)) + pack (2 * w) N (fun k => f (2 * k + 1)) =
      pack (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) := by
    unfold pack
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hlt : pack (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) < 2 ^ 64 := by
    have h1 := pack_lt (2 * w) N (fun k => f (2 * k) + f (2 * k + 1)) hsum
    have h2 : N * (2 * w) = 64 := by linarith
    rwa [h2] at h1
  rw [UInt64.toNat_add, hL, hR, hadd, Nat.mod_eq_of_lt hlt]

private lemma pack_bits_eq (x : UInt64) :
    x.toNat = pack 1 64 (fun k => if x.toNat.testBit k then 1 else 0) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hf : ∀ k < 64, (if x.toNat.testBit k then 1 else 0) < 2 ^ 1 := by
    intro k _; split_ifs <;> omega
  rw [pack_testBit 1 64 (by omega) _ hf]
  by_cases hi : i < 64
  · simp only [Nat.div_one, Nat.mod_one, hi, ↓reduceIte]
    cases h : x.toNat.testBit i <;> simp
  · simp only [Nat.div_one, hi, ↓reduceIte]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Soundness of 64-bit SWAR popcount: `pop64 x` equals the exact number of set bits in `x`. -/
theorem pop64_eq_bitCount (x : UInt64) :
    pop64 x = ∑ i ∈ Finset.range 64, if x.toNat.testBit i then 1 else 0 := by
  let f0 : Nat → Nat := fun k => if x.toNat.testBit k then 1 else 0
  let f1 : Nat → Nat := fun k => f0 (2 * k) + f0 (2 * k + 1)
  let f2 : Nat → Nat := fun k => f1 (2 * k) + f1 (2 * k + 1)
  let f3 : Nat → Nat := fun k => f2 (2 * k) + f2 (2 * k + 1)
  let f4 : Nat → Nat := fun k => f3 (2 * k) + f3 (2 * k + 1)
  let f5 : Nat → Nat := fun k => f4 (2 * k) + f4 (2 * k + 1)
  let f6 : Nat → Nat := fun k => f5 (2 * k) + f5 (2 * k + 1)
  have hf0 : ∀ k, f0 k ≤ 1 := fun k => by dsimp [f0]; split_ifs <;> omega
  have hf1 : ∀ k, f1 k ≤ 2 := fun k => by have := hf0 (2 * k); have := hf0 (2 * k + 1); dsimp [f1]; omega
  have hf2 : ∀ k, f2 k ≤ 4 := fun k => by have := hf1 (2 * k); have := hf1 (2 * k + 1); dsimp [f2]; omega
  have hf3 : ∀ k, f3 k ≤ 8 := fun k => by have := hf2 (2 * k); have := hf2 (2 * k + 1); dsimp [f3]; omega
  have hf4 : ∀ k, f4 k ≤ 16 := fun k => by have := hf3 (2 * k); have := hf3 (2 * k + 1); dsimp [f4]; omega
  have hf5 : ∀ k, f5 k ≤ 32 := fun k => by have := hf4 (2 * k); have := hf4 (2 * k + 1); dsimp [f5]; omega
  have hf6 : ∀ k, f6 k ≤ 64 := fun k => by have := hf5 (2 * k); have := hf5 (2 * k + 1); dsimp [f6]; omega
  have hm1 : (0x5555555555555555 : UInt64).toNat = laneMask 1 32 := by decide
  have hm2 : (0x3333333333333333 : UInt64).toNat = laneMask 2 16 := by decide
  have hm4 : (0x0f0f0f0f0f0f0f0f : UInt64).toNat = laneMask 4 8 := by decide
  have hm8 : (0x00ff00ff00ff00ff : UInt64).toNat = laneMask 8 4 := by decide
  have hm16 : (0x0000ffff0000ffff : UInt64).toNat = laneMask 16 2 := by decide
  have hm32 : (0x00000000ffffffff : UInt64).toNat = laneMask 32 1 := by decide
  have h1 := swar_step 1 32 (by omega) (by omega) x 0x5555555555555555 f0
    (pack_bits_eq x) hm1 (fun k _ => by have := hf0 k; omega) (fun k _ => by have := hf1 k; dsimp [f1] at this; omega)
  have h2 := swar_step 2 16 (by omega) (by omega) _ 0x3333333333333333 f1
    h1 hm2 (fun k _ => by have := hf1 k; omega) (fun k _ => by have := hf2 k; dsimp [f2] at this; omega)
  have h3 := swar_step 4 8 (by omega) (by omega) _ 0x0f0f0f0f0f0f0f0f f2
    h2 hm4 (fun k _ => by have := hf2 k; omega) (fun k _ => by have := hf3 k; dsimp [f3] at this; omega)
  have h4 := swar_step 8 4 (by omega) (by omega) _ 0x00ff00ff00ff00ff f3
    h3 hm8 (fun k _ => by have := hf3 k; omega) (fun k _ => by have := hf4 k; dsimp [f4] at this; omega)
  have h5 := swar_step 16 2 (by omega) (by omega) _ 0x0000ffff0000ffff f4
    h4 hm16 (fun k _ => by have := hf4 k; omega) (fun k _ => by have := hf5 k; dsimp [f5] at this; omega)
  have h6 := swar_step 32 1 (by omega) (by omega) _ 0x00000000ffffffff f5
    h5 hm32 (fun k _ => by have := hf5 k; omega) (fun k _ => by have := hf6 k; dsimp [f6] at this; omega)
  have hgoal : pop64 x = pack 64 1 f6 := h6
  rw [hgoal]
  unfold pack
  simp only [Finset.sum_range_one, zero_mul, pow_zero, mul_one]
  have pair_sum : ∀ (N : Nat) (g : Nat → Nat),
      ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)) = ∑ k ∈ Finset.range (2 * N), g k := by
    intro N g
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_assoc]
  have s5 : f6 0 = ∑ k ∈ Finset.range 2, f5 k := by
    simpa [f6] using pair_sum 1 f5
  have s4 : ∑ k ∈ Finset.range 2, f5 k = ∑ k ∈ Finset.range 4, f4 k := pair_sum 2 f4
  have s3 : ∑ k ∈ Finset.range 4, f4 k = ∑ k ∈ Finset.range 8, f3 k := pair_sum 4 f3
  have s2 : ∑ k ∈ Finset.range 8, f3 k = ∑ k ∈ Finset.range 16, f2 k := pair_sum 8 f2
  have s1 : ∑ k ∈ Finset.range 16, f2 k = ∑ k ∈ Finset.range 32, f1 k := pair_sum 16 f1
  have s0 : ∑ k ∈ Finset.range 32, f1 k = ∑ k ∈ Finset.range 64, f0 k := pair_sum 32 f0
  exact s5.trans (s4.trans (s3.trans (s2.trans (s1.trans s0))))

/-! ### 2. Bit-Packed 51-Entry Sign Rows & Exact Inner / 4-Way Product Lemmas -/

/-- Sign entry decoded from bit `j` of a `UInt64` word (`true ↦ +1`, `false ↦ -1`). -/
def bitEntry (w : UInt64) (j : Fin 51) : ℤ :=
  if w.toNat.testBit j.val then 1 else -1

/-- Build a `51 × 51` integer sign matrix from an array of 51 `UInt64` bitmasks. -/
def matFromRows (rows : Array UInt64) : Matrix (Fin 51) (Fin 51) ℤ :=
  Matrix.of fun i j => bitEntry (rows.getD i.val 0) j

lemma matFromRows_pm1 (rows : Array UInt64) (i j : Fin 51) :
    matFromRows rows i j = 1 ∨ matFromRows rows i j = -1 := by
  simp only [matFromRows, Matrix.of_apply, bitEntry]
  split_ifs <;> simp

private lemma xor_lt_two_pow_51 {a b : UInt64} (ha : a.toNat < 2 ^ 51) (hb : b.toNat < 2 ^ 51) :
    (a ^^^ b).toNat < 2 ^ 51 := by
  change a.toNat ^^^ b.toNat < 2 ^ 51
  exact Nat.xor_lt_two_pow ha hb

private lemma pop64_eq_sum_fin51 {w : UInt64} (hw : w.toNat < 2 ^ 51) :
    (pop64 w : ℤ) = ∑ j : Fin 51, if w.toNat.testBit j.val then (1 : ℤ) else 0 := by
  rw [pop64_eq_bitCount w]
  have hsplit : (∑ i ∈ Finset.range 64, if w.toNat.testBit i then 1 else 0) =
      ∑ i ∈ Finset.range 51, if w.toNat.testBit i then 1 else 0 := by
    rw [show (64 : Nat) = 51 + 13 by rfl, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range 13, (if w.toNat.testBit (51 + x) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hbit : w.toNat.testBit (51 + x) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hbit]
    omega
  rw [hsplit, ← Fin.sum_univ_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Exact inner product of two 51-bit sign rows via `pop64 (a ^^^ b)`. -/
lemma bitDot_eq_sub_two_pop64 {a b : UInt64} (ha : a.toNat < 2 ^ 51) (hb : b.toNat < 2 ^ 51) :
    (∑ j : Fin 51, bitEntry a j * bitEntry b j) = 51 - 2 * (pop64 (a ^^^ b) : ℤ) := by
  rw [pop64_eq_sum_fin51 (xor_lt_two_pow_51 ha hb)]
  have h51 : (51 : ℤ) = ∑ _j : Fin 51, (1 : ℤ) := by simp
  rw [h51, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hxor : (a ^^^ b).toNat.testBit j.val = (a.toNat.testBit j.val != b.toNat.testBit j.val) := by
    change (a.toNat ^^^ b.toNat).testBit j.val = _
    rw [Nat.testBit_xor]
  simp only [bitEntry, hxor]
  cases a.toNat.testBit j.val <;> cases b.toNat.testBit j.val <;> norm_num

/-- Exact 4-way Hadamard product sum of four 51-bit sign rows via `pop64 (a ^^^ b ^^^ c ^^^ d)`. -/
lemma bitQuad_eq_sub_two_pop64 {a b c d : UInt64}
    (ha : a.toNat < 2 ^ 51) (hb : b.toNat < 2 ^ 51)
    (hc : c.toNat < 2 ^ 51) (hd : d.toNat < 2 ^ 51) :
    (∑ j : Fin 51, bitEntry a j * bitEntry b j * bitEntry c j * bitEntry d j) =
      51 - 2 * (pop64 (a ^^^ b ^^^ c ^^^ d) : ℤ) := by
  have hlt : (a ^^^ b ^^^ c ^^^ d).toNat < 2 ^ 51 :=
    xor_lt_two_pow_51 (xor_lt_two_pow_51 (xor_lt_two_pow_51 ha hb) hc) hd
  rw [pop64_eq_sum_fin51 hlt]
  have h51 : (51 : ℤ) = ∑ _j : Fin 51, (1 : ℤ) := by simp
  rw [h51, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hxor : (a ^^^ b ^^^ c ^^^ d).toNat.testBit j.val =
      (((a.toNat.testBit j.val != b.toNat.testBit j.val) != c.toNat.testBit j.val) !=
        d.toNat.testBit j.val) := by
    change (((a.toNat ^^^ b.toNat) ^^^ c.toNat) ^^^ d.toNat).testBit j.val = _
    simp only [Nat.testBit_xor]
  simp only [bitEntry, hxor]
  cases a.toNat.testBit j.val <;> cases b.toNat.testBit j.val <;>
    cases c.toNat.testBit j.val <;> cases d.toNat.testBit j.val <;> norm_num

/-! ### 3. Pure-Kernel Ehlich Gram Checker & Soundness -/

def ehlichBlockNat (i : Nat) : Nat :=
  if i < 45 then (i % 15) / 5 else 3

lemma ehlichBlockNat_eq (i : Fin 51) : ehlichBlockNat i.val = (ehlichBlock i).val := by
  simp only [ehlichBlockNat, ehlichBlock]
  split_ifs <;> rfl

def checkWordsLt51 (rows : Array UInt64) : Bool :=
  rows.size == 51 &&
    (List.range 51).all fun i => (rows.getD i 0).toNat < 2 ^ 51

def checkEhlichGram51 (rows : Array UInt64) : Bool :=
  checkWordsLt51 rows &&
    (List.range 51).all fun i =>
      (List.range 51).all fun j =>
        if i == j then true
        else
          let target := if ehlichBlockNat i == ehlichBlockNat j then 24 else 26
          pop64 (rows.getD i 0 ^^^ rows.getD j 0) == target

lemma checkWordsLt51_sound {rows : Array UInt64} (h : checkWordsLt51 rows = true)
    (i : Fin 51) : (rows.getD i.val 0).toNat < 2 ^ 51 := by
  simp only [checkWordsLt51, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact h.2 i.val i.isLt

theorem checkEhlichGram51_sound {rows : Array UInt64} (h : checkEhlichGram51 rows = true) :
    matFromRows rows * (matFromRows rows)ᵀ = G_Ehlich := by
  simp only [checkEhlichGram51, Bool.and_eq_true] at h
  obtain ⟨hlt, hpair⟩ := h
  simp only [List.all_eq_true, List.mem_range] at hpair
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matFromRows, Matrix.of_apply,
    G_Ehlich, ehlichGramInt]
  rw [bitDot_eq_sub_two_pop64 (checkWordsLt51_sound hlt i) (checkWordsLt51_sound hlt j)]
  by_cases hij : i = j
  · subst hij
    have hself : rows.getD i.val 0 ^^^ rows.getD i.val 0 = 0 := by
      apply UInt64.eq_of_toBitVec_eq
      simp
    rw [hself]
    have hpop0 : pop64 0 = 0 := by decide
    rw [hpop0]
    norm_num
  · have hij_val : (i.val == j.val) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun h => hij (Fin.ext h)
    have hp := hpair i.val i.isLt j.val j.isLt
    simp only [hij_val, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hp
    by_cases hbij : ehlichBlock i = ehlichBlock j
    · have hbn : ehlichBlockNat i.val = ehlichBlockNat j.val := by
        rw [ehlichBlockNat_eq, ehlichBlockNat_eq, hbij]
      simp only [hbn, ↓reduceIte] at hp
      simp only [hij, hbij, ↓reduceIte, hp]
      norm_num
    · have hbn : ehlichBlockNat i.val ≠ ehlichBlockNat j.val := by
        rw [ehlichBlockNat_eq, ehlichBlockNat_eq]
        exact fun h => hbij (Fin.ext h)
      simp only [hbn, ↓reduceIte] at hp
      simp only [hij, hbij, ↓reduceIte, hp]
      norm_num

/-! ### 4. The Order-51 Witness Matrix `M_51` (Bit-Packed, Bound to `witnesses/M_51.txt`) -/

/-- The 51 rows of `M_51` packed into 51-bit `UInt64` masks (`bit j = 1 ↔ M_51[i,j] = +1`). -/
def rows51 : Array UInt64 := #[
  0x07d9e34f03352, 0x0bb3c6be062a5, 0x13770d7d0456a,
  0x22fe1adb00ed4, 0x43ecb1b7019a9, 0x073c75e0d6a4c,
  0x0a78efc0ad4b8, 0x12e1dfa05ad51, 0x23c33f60b5a83,
  0x43967ae06b526, 0x078ecc1a7c99a, 0x0b1d9c15f1715,
  0x123bb80beaa2b, 0x2267f016dd076, 0x42cf640dba4cd,
  0x2e6b24fe63d00, 0x5ac6c9ddc7a00, 0x378d179b8f420,
  0x6b1aab371ec40, 0x5635d26f35c80, 0x2f649bcc3a00f,
  0x5ad933b87401e, 0x37a2e371e041d, 0x6b5546e3c881b,
  0x56ba0de699017, 0x2e935987f01e8, 0x5b26370ee83d0,
  0x365c6a3cd83a1, 0x6aa8d479b8362, 0x5741acd3782e4,
  0x33d080aeadf4c, 0x63b1015c5beb8, 0x47720299b7971,
  0x0ef401336f6c3, 0x1be80247d6da6, 0x321075d52e997,
  0x62206f8b5570f, 0x46405f36a2e3e, 0x0e803e6d4d87d,
  0x1b0078fa934db, 0x320e86a5732fa, 0x620d896ae61f5,
  0x460b92d4cc7cb, 0x0e07a1a998fb6, 0x1a0f435239b6d,
  0x7ffffffffffff, 0x7f6b58210f39c, 0x7ed6b44216739,
  0x7fad688424e73, 0x7f5ad50841ce7, 0x7eb5ae10839ce
]

/-- The 51 columns of `M_51` (= rows of `M_51ᵀ`) packed into 51-bit `UInt64` masks. -/
def cols51 : Array UInt64 := #[
  0x3b6db09d05992, 0x72dbe11b03705, 0x67a7c61706a2a,
  0x4f5f0c2f05474, 0x1ebe985e02cc9, 0x3bb65ba023256,
  0x737c3760460ad, 0x66f8eae08455a, 0x4fe1d5e008e95,
  0x1fd32fc01192b, 0x3acb6c04ecacc, 0x7386dc08d95b8,
  0x671d3c10bab51, 0x4e3af8017d2a3, 0x1e65f402f2566,
  0x07c4afd9676c0, 0x0b995bb3c6da0, 0x1332b7678df40,
  0x22756aee1bea0, 0x42ea55fc37960, 0x0695f32cf581d,
  0x0b2b6678eb41b, 0x1256ccf1de817, 0x22ad1dc3bd40f,
  0x434abb867ac1e, 0x06be259ec83b6, 0x0b6ccb1d9836d,
  0x12d9963b382fa, 0x23a3a877701f5, 0x435750cfe03cb,
  0x6a1783582cde6, 0x562f02b151fcc, 0x2e4e8163a3bb8,
  0x5a8d82c64f371, 0x370b81ac966e3, 0x6af00705d3cd3,
  0x57e00a2aaf987, 0x2fd010745f70e, 0x5bb020c9b6e3c,
  0x377041926dc79, 0x6a00bcbac1a6f, 0x560179558b0fe,
  0x2e02768b1e1dd, 0x5a046d363479b, 0x36085e4d60f37,
  0x7ffffffffffff, 0x7ec632b5a8421, 0x7f8c616b58842,
  0x7f18c6d6b1084, 0x7e318dad6a108, 0x7e631b5ad4210
]

/-- The explicit `51 × 51` Ehlich block-Gram sign matrix `M_51`. -/
def M_51 : Matrix (Fin 51) (Fin 51) ℤ := matFromRows rows51

lemma M_51_pm1 : ∀ i j, M_51 i j = 1 ∨ M_51 i j = -1 :=
  matFromRows_pm1 rows51

lemma checkEhlichGram51_rows51 : checkEhlichGram51 rows51 = true := by
  decide

/-- Pure-kernel certification that `M_51 * M_51ᵀ = G_Ehlich([15, 15, 15, 6])`. -/
theorem M_51_gram : M_51 * M_51ᵀ = G_Ehlich :=
  checkEhlichGram51_sound checkEhlichGram51_rows51

/-- Exact integer absolute determinant of `M_51`: `|M_51.det| = 2^98 * 3^29`. -/
theorem M_51_abs_det : |M_51.det| = (2 : ℤ) ^ 98 * 3 ^ 29 := by
  have hsq : M_51.det ^ 2 = ((2 : ℤ) ^ 98 * 3 ^ 29) ^ 2 := by
    calc M_51.det ^ 2 = M_51.det * M_51.det := sq M_51.det
      _ = M_51.det * M_51ᵀ.det := by rw [Matrix.det_transpose]
      _ = (M_51 * M_51ᵀ).det := (Matrix.det_mul M_51 M_51ᵀ).symm
      _ = G_Ehlich.det := by rw [M_51_gram]
      _ = ((2 : ℤ) ^ 98 * 3 ^ 29) ^ 2 := ehlich_det_51
  have hnonneg : (0 : ℤ) ≤ 2 ^ 98 * 3 ^ 29 := by positivity
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
  rwa [abs_of_nonneg hnonneg] at habs

/-- **Main Existential Determinant Theorem at Order 51:**
    There exists a `51 × 51` matrix with entries in `{-1, +1}` whose exact determinant satisfies
      `|M.det| = 2^98 * 3^29 = 2^50 * 19317733870423975124426293248`,
    strictly beating the October 2026 Caltech published benchmark (`2^50 * 17776121037665193653653203125`)
    by `+8.672380%`. (Not the overall world record; `kgrey` reached `2^50 * 19479739192299155866376989705`
    on EinsteinArena on November 22, 2026.) -/
theorem exists_hadamard_maxdet_record_n51 :
    ∃ M : Matrix (Fin 51) (Fin 51) ℤ,
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      |M.det| = 2 ^ 98 * 3 ^ 29 ∧
      |M.det| = 2 ^ 50 * 19317733870423975124426293248 ∧
      |M.det| > 2 ^ 50 * 17776121037665193653653203125 := by
  refine ⟨M_51, M_51_pm1, M_51_abs_det, ?_, ?_⟩
  · rw [M_51_abs_det]; norm_num
  · rw [M_51_abs_det]; norm_num

/-! ### 5. Non-Self-Duality & Full Hadamard Inequivalence of `M_51` and `M_51ᵀ` -/

/-- Two `51 × 51` matrices are Hadamard-equivalent if one is obtained from the other by
    signed row and column permutations. -/
def HadamardEquiv (A B : Matrix (Fin 51) (Fin 51) ℤ) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin 51)) (r c : Fin 51 → ℤ),
    (∀ i, r i = 1 ∨ r i = -1) ∧
    (∀ j, c j = 1 ∨ c j = -1) ∧
    ∀ i j, B i j = r i * A (σ i) (τ j) * c j

/-- Number of off-diagonal entries of `A * Aᵀ` in row `i` having absolute value `3`. -/
def deg3 (A : Matrix (Fin 51) (Fin 51) ℤ) (i : Fin 51) : ℕ :=
  (univ.filter fun j : Fin 51 => j ≠ i ∧ |(A * Aᵀ) i j| = 3).card

/-- 4-way row Hadamard product profile `|∑_k A_{i1,k} A_{i2,k} A_{i3,k} A_{i4,k}|`. -/
def profile4 (A : Matrix (Fin 51) (Fin 51) ℤ) (i1 i2 i3 i4 : Fin 51) : ℤ :=
  |∑ k : Fin 51, A i1 k * A i2 k * A i3 k * A i4 k|

private lemma pm1_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma pm1_abs {x : ℤ} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- `deg3` is invariant under signed row/column permutations (Hadamard equivalence). -/
lemma deg3_invariant {A B : Matrix (Fin 51) (Fin 51) ℤ}
    {σ τ : Equiv.Perm (Fin 51)} {r c : Fin 51 → ℤ}
    (hr : ∀ i, r i = 1 ∨ r i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1)
    (hAB : ∀ i j, B i j = r i * A (σ i) (τ j) * c j) (i : Fin 51) :
    deg3 B i = deg3 A (σ i) := by
  have hgram : ∀ j : Fin 51, |(B * Bᵀ) i j| = |(A * Aᵀ) (σ i) (σ j)| := by
    intro j
    have hmul : (B * Bᵀ) i j = r i * r j * (A * Aᵀ) (σ i) (σ j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.mul_sum]
      calc ∑ k : Fin 51, B i k * B j k
          = ∑ k : Fin 51, r i * r j * (A (σ i) (τ k) * A (σ j) (τ k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hAB i k, hAB j k]
            have hck : c k * c k = 1 := pm1_sq (hc k)
            calc (r i * A (σ i) (τ k) * c k) * (r j * A (σ j) (τ k) * c k)
                = r i * r j * (A (σ i) (τ k) * A (σ j) (τ k)) * (c k * c k) := by ring
              _ = r i * r j * (A (σ i) (τ k) * A (σ j) (τ k)) := by rw [hck, mul_one]
        _ = ∑ k : Fin 51, r i * r j * (A (σ i) k * A (σ j) k) := by
            exact Equiv.sum_comp τ (fun x => r i * r j * (A (σ i) x * A (σ j) x))
    rw [hmul, abs_mul, abs_mul, pm1_abs (hr i), pm1_abs (hr j), one_mul, one_mul]
  unfold deg3
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨fun h => hj.1 (σ.injective h), by rw [← hgram j]; exact hj.2⟩
  · intro j1 _ j2 _ h; exact σ.injective h
  · intro j' hj'
    refine ⟨σ.symm j', ?_, σ.apply_symm_apply j'⟩
    simp only [mem_filter, mem_univ, true_and] at hj' ⊢
    refine ⟨fun h => hj'.1 (by rw [← h, σ.apply_symm_apply]), ?_⟩
    rw [hgram, σ.apply_symm_apply]
    exact hj'.2

/-- `profile4` is invariant under signed row/column permutations (Hadamard equivalence). -/
lemma profile4_invariant {A B : Matrix (Fin 51) (Fin 51) ℤ}
    {σ τ : Equiv.Perm (Fin 51)} {r c : Fin 51 → ℤ}
    (hr : ∀ i, r i = 1 ∨ r i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1)
    (hAB : ∀ i j, B i j = r i * A (σ i) (τ j) * c j) (i1 i2 i3 i4 : Fin 51) :
    profile4 B i1 i2 i3 i4 = profile4 A (σ i1) (σ i2) (σ i3) (σ i4) := by
  unfold profile4
  have hsum : (∑ k : Fin 51, B i1 k * B i2 k * B i3 k * B i4 k) =
      (r i1 * r i2 * r i3 * r i4) *
        ∑ k : Fin 51, A (σ i1) k * A (σ i2) k * A (σ i3) k * A (σ i4) k := by
    rw [Finset.mul_sum]
    calc ∑ k : Fin 51, B i1 k * B i2 k * B i3 k * B i4 k
        = ∑ k : Fin 51, (r i1 * r i2 * r i3 * r i4) *
            (A (σ i1) (τ k) * A (σ i2) (τ k) * A (σ i3) (τ k) * A (σ i4) (τ k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hAB i1 k, hAB i2 k, hAB i3 k, hAB i4 k]
          have hck : c k * c k = 1 := pm1_sq (hc k)
          calc (r i1 * A (σ i1) (τ k) * c k) * (r i2 * A (σ i2) (τ k) * c k) *
                (r i3 * A (σ i3) (τ k) * c k) * (r i4 * A (σ i4) (τ k) * c k)
              = (r i1 * r i2 * r i3 * r i4) *
                  (A (σ i1) (τ k) * A (σ i2) (τ k) * A (σ i3) (τ k) * A (σ i4) (τ k)) *
                  ((c k * c k) * (c k * c k)) := by ring
            _ = (r i1 * r i2 * r i3 * r i4) *
                  (A (σ i1) (τ k) * A (σ i2) (τ k) * A (σ i3) (τ k) * A (σ i4) (τ k)) := by
                rw [hck]; ring
      _ = ∑ k : Fin 51, (r i1 * r i2 * r i3 * r i4) *
            (A (σ i1) k * A (σ i2) k * A (σ i3) k * A (σ i4) k) := by
          exact Equiv.sum_comp τ (fun x => (r i1 * r i2 * r i3 * r i4) *
            (A (σ i1) x * A (σ i2) x * A (σ i3) x * A (σ i4) x))
  rw [hsum, abs_mul, abs_mul, abs_mul, abs_mul,
    pm1_abs (hr i1), pm1_abs (hr i2), pm1_abs (hr i3), pm1_abs (hr i4)]
  norm_num

def checkTransposeBits (r c : Array UInt64) : Bool :=
  (List.range 51).all fun i =>
    (List.range 51).all fun j =>
      (r.getD i 0).toNat.testBit j == (c.getD j 0).toNat.testBit i

lemma checkTransposeBits_rows_cols : checkTransposeBits rows51 cols51 = true := by
  decide

lemma checkTransposeBits_sound {r c : Array UInt64} (h : checkTransposeBits r c = true) :
    matFromRows c = (matFromRows r)ᵀ := by
  simp only [checkTransposeBits, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  ext i j
  simp only [matFromRows, Matrix.transpose_apply, Matrix.of_apply, bitEntry]
  rw [← h j.val j.isLt i.val i.isLt]

lemma matFromRows_cols51_eq_transpose : matFromRows cols51 = M_51ᵀ :=
  checkTransposeBits_sound checkTransposeBits_rows_cols

lemma checkWordsLt51_cols51 : checkWordsLt51 cols51 = true := by
  decide

/-- Every row of `M_51` has `deg3 M_51 i = 5` iff `i ≥ 45` (the unique 6-block), else `14`. -/
lemma deg3_M_51 (i : Fin 51) : deg3 M_51 i = if 45 ≤ i.val then 5 else 14 := by
  unfold deg3
  have hfilter : (univ.filter fun j : Fin 51 => j ≠ i ∧ |(M_51 * M_51ᵀ) i j| = 3) =
      (univ.filter fun j : Fin 51 => j ≠ i ∧ ehlichBlock i = ehlichBlock j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, M_51_gram, G_Ehlich, ehlichGramInt, Matrix.of_apply]
    by_cases hji : j = i
    · simp [hji]
    · have hij : i ≠ j := Ne.symm hji
      by_cases hb : ehlichBlock i = ehlichBlock j <;> simp [hji, hij, hb]
  rw [hfilter]
  have hcard : ∀ x : Fin 51,
      (univ.filter fun j : Fin 51 => j ≠ x ∧ ehlichBlock x = ehlichBlock j).card =
        if 45 ≤ x.val then 5 else 14 := by
    decide
  exact hcard i

/-- Boolean checker verifying that every row of `matFromRows cols51` has `deg3 = 5` iff `i ≥ 45`. -/
def checkColsDeg3 (cols : Array UInt64) : Bool :=
  checkWordsLt51 cols &&
    (List.range 51).all fun i =>
      let cnt := (List.range 51).countP fun j =>
        j != i &&
          (let d := pop64 (cols.getD i 0 ^^^ cols.getD j 0); d == 24 || d == 27)
      cnt == if 45 ≤ i then 5 else 14

lemma checkColsDeg3_cols51 : checkColsDeg3 cols51 = true := by
  decide

lemma checkColsDeg3_sound {cols : Array UInt64} (hchk : checkColsDeg3 cols = true) (i : Fin 51) :
    deg3 (matFromRows cols) i = if 45 ≤ i.val then 5 else 14 := by
  simp only [checkColsDeg3, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  obtain ⟨hlt, hdeg⟩ := hchk
  have hi := hdeg i.val i.isLt
  unfold deg3
  have hpred : ∀ j : Fin 51,
      (j ≠ i ∧ |(matFromRows cols * (matFromRows cols)ᵀ) i j| = 3) ↔
      (j.val ≠ i.val ∧
        (pop64 (cols.getD i.val 0 ^^^ cols.getD j.val 0) = 24 ∨
         pop64 (cols.getD i.val 0 ^^^ cols.getD j.val 0) = 27)) := by
    intro j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matFromRows, Matrix.of_apply]
    rw [bitDot_eq_sub_two_pop64 (checkWordsLt51_sound hlt i) (checkWordsLt51_sound hlt j)]
    constructor
    · rintro ⟨hne, habs⟩
      refine ⟨fun h => hne (Fin.ext h), ?_⟩
      change |51 - 2 * (pop64 (cols.getD i.val 0 ^^^ cols.getD j.val 0) : ℤ)| = 3 at habs
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 3)).mp habs with h | h <;> omega
    · rintro ⟨hne, hpop⟩
      refine ⟨fun h => hne (congrArg Fin.val h), ?_⟩
      rcases hpop with h | h <;> rw [h] <;> norm_num
  have hcard_eq : (univ.filter fun j : Fin 51 =>
        j ≠ i ∧ |(matFromRows cols * (matFromRows cols)ᵀ) i j| = 3).card =
      (List.range 51).countP fun j =>
        j != i.val &&
          (let d := pop64 (cols.getD i.val 0 ^^^ cols.getD j 0); d == 24 || d == 27) := by
    rw [List.countP_eq_length_filter]
    have h1 : (univ.filter fun j : Fin 51 =>
        j ≠ i ∧ |(matFromRows cols * (matFromRows cols)ᵀ) i j| = 3) =
      univ.filter (fun j : Fin 51 =>
        j.val ≠ i.val ∧
          (pop64 (cols.getD i.val 0 ^^^ cols.getD j.val 0) = 24 ∨
           pop64 (cols.getD i.val 0 ^^^ cols.getD j.val 0) = 27)) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; exact hpred j
    rw [h1]
    have hbi : (univ.filter (fun j : Fin 51 =>
        j.val ≠ i.val ∧
          (pop64 (cols.getD i.val 0 ^^^ cols.getD j.val 0) = 24 ∨
           pop64 (cols.getD i.val 0 ^^^ cols.getD j.val 0) = 27))).card =
        ((Finset.range 51).filter fun j : ℕ =>
          j ≠ i.val ∧
            (pop64 (cols.getD i.val 0 ^^^ cols.getD j 0) = 24 ∨
             pop64 (cols.getD i.val 0 ^^^ cols.getD j 0) = 27)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, Finset.mem_range, true_and] at hj ⊢
        exact ⟨j.isLt, hj⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro k hk
        simp only [mem_filter, Finset.mem_range, mem_univ, true_and] at hk ⊢
        exact ⟨⟨k, hk.1⟩, hk.2, rfl⟩
    rw [hbi, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext j
    simp only [mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
  rw [hcard_eq, hi]

lemma deg3_M_51_transpose (i : Fin 51) : deg3 M_51ᵀ i = if 45 ≤ i.val then 5 else 14 := by
  rw [← matFromRows_cols51_eq_transpose]
  exact checkColsDeg3_sound checkColsDeg3_cols51 i

/-- Check that every distinct 4-tuple inside the 6-block `{45..50}` of `M_51` has `|P_4| = 3 ≠ 21`. -/
def checkBlk6Profile4 (rows : Array UInt64) : Bool :=
  (List.range 6).all fun a =>
    (List.range 6).all fun b =>
      (List.range 6).all fun c =>
        (List.range 6).all fun d =>
          if a == b || a == c || a == d || b == c || b == d || c == d then true
          else
            let p := pop64 (rows.getD (45 + a) 0 ^^^ rows.getD (45 + b) 0 ^^^
              rows.getD (45 + c) 0 ^^^ rows.getD (45 + d) 0)
            p == 24 || p == 27

lemma checkBlk6Profile4_rows51 : checkBlk6Profile4 rows51 = true := by
  decide

lemma checkBlk6Profile4_sound {rows : Array UInt64}
    (hlt : checkWordsLt51 rows = true) (hchk : checkBlk6Profile4 rows = true)
    {i1 i2 i3 i4 : Fin 51}
    (h1 : 45 ≤ i1.val) (h2 : 45 ≤ i2.val) (h3 : 45 ≤ i3.val) (h4 : 45 ≤ i4.val)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4) :
    profile4 (matFromRows rows) i1 i2 i3 i4 ≠ 21 := by
  unfold profile4
  simp only [matFromRows, Matrix.of_apply]
  rw [bitQuad_eq_sub_two_pop64 (checkWordsLt51_sound hlt i1) (checkWordsLt51_sound hlt i2)
    (checkWordsLt51_sound hlt i3) (checkWordsLt51_sound hlt i4)]
  simp only [checkBlk6Profile4, List.all_eq_true, List.mem_range] at hchk
  have ha : i1.val - 45 < 6 := by omega
  have hb : i2.val - 45 < 6 := by omega
  have hc : i3.val - 45 < 6 := by omega
  have hd : i4.val - 45 < 6 := by omega
  have hp := hchk (i1.val - 45) ha (i2.val - 45) hb (i3.val - 45) hc (i4.val - 45) hd
  have hne : ((i1.val - 45 == i2.val - 45) || (i1.val - 45 == i3.val - 45) ||
      (i1.val - 45 == i4.val - 45) || (i2.val - 45 == i3.val - 45) ||
      (i2.val - 45 == i4.val - 45) || (i3.val - 45 == i4.val - 45)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨fun h => h12 (Fin.ext (by omega)), fun h => h13 (Fin.ext (by omega))⟩,
      fun h => h14 (Fin.ext (by omega))⟩, fun h => h23 (Fin.ext (by omega))⟩,
      fun h => h24 (Fin.ext (by omega))⟩, fun h => h34 (Fin.ext (by omega))⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
    show 45 + (i1.val - 45) = i1.val by omega,
    show 45 + (i2.val - 45) = i2.val by omega,
    show 45 + (i3.val - 45) = i3.val by omega,
    show 45 + (i4.val - 45) = i4.val by omega] at hp
  change ¬|51 - 2 * (pop64 (rows.getD i1.val 0 ^^^ rows.getD i2.val 0 ^^^
    rows.getD i3.val 0 ^^^ rows.getD i4.val 0) : ℤ)| = 21
  rcases hp with h | h <;> rw [h] <;> norm_num

lemma profile4_M_51_blk6_ne_21 {i1 i2 i3 i4 : Fin 51}
    (h1 : 45 ≤ i1.val) (h2 : 45 ≤ i2.val) (h3 : 45 ≤ i3.val) (h4 : 45 ≤ i4.val)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4) :
    profile4 M_51 i1 i2 i3 i4 ≠ 21 := by
  have hlt : checkWordsLt51 rows51 = true := by decide
  exact checkBlk6Profile4_sound hlt checkBlk6Profile4_rows51 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34

/-- In `M_51ᵀ`, the 4-tuple `(45, 46, 47, 49)` in the unique 6-block has `profile4 = 21`. -/
lemma profile4_M_51_transpose_witness :
    profile4 M_51ᵀ ⟨45, by omega⟩ ⟨46, by omega⟩ ⟨47, by omega⟩ ⟨49, by omega⟩ = 21 := by
  rw [← matFromRows_cols51_eq_transpose]
  unfold profile4
  simp only [matFromRows, Matrix.of_apply]
  rw [bitQuad_eq_sub_two_pop64
    (checkWordsLt51_sound checkWordsLt51_cols51 ⟨45, by omega⟩)
    (checkWordsLt51_sound checkWordsLt51_cols51 ⟨46, by omega⟩)
    (checkWordsLt51_sound checkWordsLt51_cols51 ⟨47, by omega⟩)
    (checkWordsLt51_sound checkWordsLt51_cols51 ⟨49, by omega⟩)]
  have hpop : pop64 (cols51.getD 45 0 ^^^ cols51.getD 46 0 ^^^
      cols51.getD 47 0 ^^^ cols51.getD 49 0) = 15 := by decide
  rw [hpop]
  norm_num

/-- **Non-Self-Duality:** `M_51ᵀ * M_51 ≠ M_51 * M_51ᵀ` (entry `(0, 15)` is `1 ≠ 3`). -/
theorem M_51_non_self_dual : M_51ᵀ * M_51 ≠ M_51 * M_51ᵀ := by
  intro h
  have h015 := congrFun (congrFun h ⟨0, by omega⟩) ⟨15, by omega⟩
  have hR : (M_51 * M_51ᵀ) ⟨0, by omega⟩ ⟨15, by omega⟩ = 3 := by
    rw [M_51_gram]; decide
  have hL : (M_51ᵀ * M_51) ⟨0, by omega⟩ ⟨15, by omega⟩ = 1 := by
    have hmul : M_51ᵀ * M_51 = matFromRows cols51 * (matFromRows cols51)ᵀ := by
      rw [matFromRows_cols51_eq_transpose, Matrix.transpose_transpose]
    rw [hmul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matFromRows, Matrix.of_apply]
    rw [bitDot_eq_sub_two_pop64
      (checkWordsLt51_sound checkWordsLt51_cols51 ⟨0, by omega⟩)
      (checkWordsLt51_sound checkWordsLt51_cols51 ⟨15, by omega⟩)]
    have hpop : pop64 (cols51.getD 0 0 ^^^ cols51.getD 15 0) = 25 := by decide
    rw [hpop]
    norm_num
  omega

/-- **Full Hadamard Inequivalence:** No signed row/column permutations map `M_51` to `M_51ᵀ`. -/
theorem M_51_not_hadamardEquiv_transpose : ¬ HadamardEquiv M_51 M_51ᵀ := by
  rintro ⟨σ, τ, r, c, hr, hc, hAB⟩
  have hblk6 : ∀ i : Fin 51, 45 ≤ i.val → 45 ≤ (σ i).val := by
    intro i hi
    have hd := deg3_invariant hr hc hAB i
    rw [deg3_M_51_transpose, deg3_M_51] at hd
    simp only [hi, ↓reduceIte] at hd
    by_contra hlt
    simp only [hlt, ↓reduceIte] at hd
    omega
  have hp := profile4_invariant hr hc hAB
    ⟨45, by omega⟩ ⟨46, by omega⟩ ⟨47, by omega⟩ ⟨49, by omega⟩
  rw [profile4_M_51_transpose_witness] at hp
  have hne := profile4_M_51_blk6_ne_21
    (hblk6 ⟨45, by omega⟩ (show 45 ≤ 45 by omega))
    (hblk6 ⟨46, by omega⟩ (show 45 ≤ 46 by omega))
    (hblk6 ⟨47, by omega⟩ (show 45 ≤ 47 by omega))
    (hblk6 ⟨49, by omega⟩ (show 45 ≤ 49 by omega))
    (fun h => by have := σ.injective h; simp at this)
    (fun h => by have := σ.injective h; simp at this)
    (fun h => by have := σ.injective h; simp at this)
    (fun h => by have := σ.injective h; simp at this)
    (fun h => by have := σ.injective h; simp at this)
    (fun h => by have := σ.injective h; simp at this)
  exact hne hp.symm

/-- **Second Hadamard-Inequivalent Witness Theorem:**
    `M_51ᵀ` is a `±1` matrix achieving the exact same determinant `2^98 * 3^29`,
    yet `M_51ᵀ * M_51 ≠ M_51 * M_51ᵀ` and `¬ HadamardEquiv M_51 M_51ᵀ`. -/
theorem exists_inequivalent_transpose_n51 :
    (∀ i j, M_51ᵀ i j = 1 ∨ M_51ᵀ i j = -1) ∧
    |M_51ᵀ.det| = 2 ^ 98 * 3 ^ 29 ∧
    M_51ᵀ * M_51 ≠ M_51 * M_51ᵀ ∧
    ¬ HadamardEquiv M_51 M_51ᵀ := by
  refine ⟨fun i j => M_51_pm1 j i, ?_, M_51_non_self_dual, M_51_not_hadamardEquiv_transpose⟩
  rw [Matrix.det_transpose]
  exact M_51_abs_det

/-! ### 6. Exact 179-Bit `ℤ₃ × ℤ₅` Block-Circulant Generation Theorem -/

/-- The 43 compact `ℤ₃ × ℤ₅` generator blocks `(bitmask, length)` totaling 179 bits
    (matching `witnesses/M_51_generators.json`). -/
def genBlockMask (p q d : Nat) : Nat × Nat :=
  match p, q, d with
  | 0, 0, 0 => (0x12, 5) | 0, 0, 1 => (0x1a, 5) | 0, 0, 2 => (0x0c, 5)
  | 0, 1, 0 => (0x00, 5) | 0, 1, 1 => (0x0f, 5) | 0, 1, 2 => (0x1a, 5)
  | 0, 2, 0 => (0x18, 5) | 0, 2, 1 => (0x13, 5) | 0, 2, 2 => (0x1d, 5)
  | 0, 3, 0 => (0x01, 1) | 0, 4, 0 => (0x01, 5)
  | 1, 0, 0 => (0x00, 5) | 1, 0, 1 => (0x08, 5) | 1, 0, 2 => (0x0f, 5)
  | 1, 1, 0 => (0x0c, 5) | 1, 1, 1 => (0x1e, 5) | 1, 1, 2 => (0x07, 5)
  | 1, 2, 0 => (0x09, 5) | 1, 2, 1 => (0x16, 5) | 1, 2, 2 => (0x06, 5)
  | 1, 3, 0 => (0x01, 1) | 1, 4, 0 => (0x0b, 5)
  | 2, 0, 0 => (0x0c, 5) | 2, 0, 1 => (0x1a, 5) | 2, 0, 2 => (0x17, 5)
  | 2, 1, 0 => (0x15, 5) | 2, 1, 1 => (0x0e, 5) | 2, 1, 2 => (0x05, 5)
  | 2, 2, 0 => (0x00, 5) | 2, 2, 1 => (0x01, 5) | 2, 2, 2 => (0x1d, 5)
  | 2, 3, 0 => (0x01, 1) | 2, 4, 0 => (0x0c, 5)
  | 3, 0, 0 => (0x01, 1) | 3, 1, 0 => (0x01, 1) | 3, 2, 0 => (0x01, 1)
  | 3, 3, 0 => (0x01, 1) | 3, 4, 0 => (0x01, 1)
  | 4, 0, 0 => (0x1c, 5) | 4, 1, 0 => (0x01, 5) | 4, 2, 0 => (0x16, 5)
  | 4, 3, 0 => (0x01, 1) | 4, 4, 0 => (0x1f, 5)
  | _, _, _ => (0, 1)

/-- Orbit decomposition `(class, Z_3_coord, Z_5_coord)` for an index `0 ≤ k < 51`. -/
def orbitCoords (k : Nat) : Nat × Nat × Nat :=
  if k < 45 then (k / 15, (k % 15) / 5, k % 5)
  else if k == 45 then (3, 0, 0)
  else (4, 0, k - 46)

/-- Boolean entry generated by the `ℤ₃ × ℤ₅` block-circulant specification. -/
def genBit (i j : Nat) : Bool :=
  let (p, a, u) := orbitCoords i
  let (q, b, v) := orbitCoords j
  let d := if p < 3 && q < 3 then (b + 3 - a) % 3 else 0
  let (mask, len) := genBlockMask p q d
  let idx := if len == 1 then 0 else (v + 5 - u) % 5
  mask.testBit idx

/-- The `51 × 51` matrix reconstructed directly from the 179-bit `ℤ₃ × ℤ₅` generators. -/
def M_51_from_generators : Matrix (Fin 51) (Fin 51) ℤ :=
  Matrix.of fun i j => if genBit i.val j.val then 1 else -1

def checkGenMatch (rows : Array UInt64) : Bool :=
  (List.range 51).all fun i =>
    (List.range 51).all fun j =>
      (rows.getD i 0).toNat.testBit j == genBit i j

lemma checkGenMatch_rows51 : checkGenMatch rows51 = true := by
  decide

lemma checkGenMatch_sound {rows : Array UInt64} (h : checkGenMatch rows = true) :
    matFromRows rows = M_51_from_generators := by
  simp only [checkGenMatch, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  ext i j
  simp only [matFromRows, M_51_from_generators, Matrix.of_apply, bitEntry]
  rw [h i.val i.isLt j.val j.isLt]

/-- **Compact Group-Block Generator Theorem:**
    `M_51` is identical entry-for-entry to `M_51_from_generators` (179 free bits). -/
theorem M_51_eq_generated : M_51 = M_51_from_generators :=
  checkGenMatch_sound checkGenMatch_rows51

end Hadamard51
