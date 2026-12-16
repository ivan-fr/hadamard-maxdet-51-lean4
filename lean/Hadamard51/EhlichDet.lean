module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic

@[expose] public section

/-!
# Closed-Form Determinant of the 4-Block Ehlich Gram Matrix

Proves via a `(51 + 4) × (51 + 4)` block Schur complement over `ℚ` (and exact integer
specialization) that the `51 × 51` 4-block Ehlich Gram matrix `G_Ehlich` for the block
partition `[15, 15, 15, 6]` has exact integer determinant

  `G_Ehlich.det = (2 ^ 98 * 3 ^ 29) ^ 2`.

More generally, for any `n ≥ 4` and any 4-block assignment `b : Fin n → Fin 4` with block
cardinalities `r c = |{i : Fin n | b i = c}|`, the Ehlich matrix
`G_{ij} = (n - 3) δ_{ij} + 4 · 1_{b i = b j} - 1` satisfies
`G.det = (n - 3) ^ (n - 4) * ( (n - 3) • I_4 + diag(r) * (4 I_4 - J_4) ).det`.
-/

open Matrix Finset

namespace Hadamard51

/-- The 4-block Ehlich partition `[15, 15, 15, 6]` of `Fin 51`:
    blocks `0, 1, 2` have size `15` (`{5c+u+15p : p ∈ {0,1,2}, u ∈ {0..4}}`),
    block `3` has size `6` (`{45, 46, 47, 48, 49, 50}`). -/
def ehlichBlock (i : Fin 51) : Fin 4 :=
  if i.val < 45 then ⟨(i.val % 15) / 5, by omega⟩ else ⟨3, by omega⟩

/-- General 4-block Ehlich Gram matrix over `ℤ` for any order `n` and block map `b : Fin n → Fin 4`. -/
def ehlichGramInt (n : ℕ) (b : Fin n → Fin 4) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then (n : ℤ)
    else if b i = b j then 3
    else -1

/-- Exact `51 × 51` 4-block Ehlich Gram matrix for partition `[15, 15, 15, 6]`. -/
def G_Ehlich : Matrix (Fin 51) (Fin 51) ℤ :=
  ehlichGramInt 51 ehlichBlock

/-- The `4 × 4` reduced Ehlich core matrix `C(n, r) = (n - 3) I_4 + diag(r) (4 I_4 - J_4)`. -/
def ehlichCore4 (n : ℕ) (r : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun c d =>
    if c = d then ((n : ℤ) - 3) + 3 * r c else -r c

/-- **General 4-Block Ehlich Determinant Theorem (Schur Complement Reduction):**
    For any `n ≥ 4` and any 4-block map `b : Fin n → Fin 4` with block sizes `r c`,
      `(ehlichGramInt n b).det = ((n : ℤ) - 3) ^ (n - 4) * (ehlichCore4 n r).det`. -/
theorem ehlichGramInt_det_four_blocks {n : ℕ} (hn : 4 ≤ n) (b : Fin n → Fin 4)
    (r : Fin 4 → ℤ)
    (hr : ∀ c : Fin 4, ((univ.filter fun i : Fin n => b i = c).card : ℤ) = r c) :
    (ehlichGramInt n b).det = ((n : ℤ) - 3) ^ (n - 4) * (ehlichCore4 n r).det := by
  let α : ℚ := (n : ℚ) - 3
  have hα : α ≠ 0 := by
    have : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  let Gq : Matrix (Fin n) (Fin n) ℚ := (ehlichGramInt n b).map (Int.castRingHom ℚ)
  let U : Matrix (Fin n) (Fin 4) ℚ := Matrix.of fun i c => if b i = c then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun c d => if c = d then 3 else -1
  let Cq : Matrix (Fin 4) (Fin 4) ℚ := (ehlichCore4 n r).map (Int.castRingHom ℚ)
  -- Express Gq as α • 1 + U * B * Uᵀ
  have hGq_decomp : Gq = α • (1 : Matrix (Fin n) (Fin n) ℚ) + U * B * Uᵀ := by
    ext i j
    simp only [Gq, ehlichGramInt, Matrix.map_apply, eq_intCast, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, U, B, smul_eq_mul]
    have hsum : (∑ x : Fin 4, (∑ y : Fin 4, (if b i = y then (1 : ℚ) else 0) *
        (if y = x then (3 : ℚ) else -1)) * (if b j = x then (1 : ℚ) else 0)) =
        if b i = b j then (3 : ℚ) else -1 := by
      have hinner : ∀ x : Fin 4,
          (∑ y : Fin 4, (if b i = y then (1 : ℚ) else 0) * (if y = x then (3 : ℚ) else -1)) =
          if b i = x then (3 : ℚ) else -1 := by
        intro x
        rw [Finset.sum_eq_single (b i)]
        · simp
        · intro y _ hy
          simp [Ne.symm hy]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hinner]
      rw [Finset.sum_eq_single (b j)]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, α]
      push_cast
      ring
    · by_cases hbij : b i = b j
      · simp [hij, hbij]
      · simp [hij, hbij]
  -- Compute Uᵀ * U = diag(r)
  have hUtU : Uᵀ * U = Matrix.diagonal (fun c => (r c : ℚ)) := by
    ext c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U, Matrix.diagonal_apply]
    by_cases hcd : c = d
    · subst hcd
      simp only [↓reduceIte]
      have hsq : (∑ x : Fin n, (if b x = c then (1 : ℚ) else 0) * (if b x = c then (1 : ℚ) else 0)) =
          ∑ x : Fin n, if b x = c then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : b x = c <;> simp [hx]
      rw [hsq, Finset.sum_boole]
      exact_mod_cast hr c
    · simp only [hcd, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : b x = c
      · have hx' : b x ≠ d := by rw [hx]; exact hcd
        simp [hx']
      · simp [hx]
  -- Build the (n + 4) × (n + 4) block matrix K = [[α I_n, U B], [-Uᵀ, I_4]]
  let K : Matrix (Fin n ⊕ Fin 4) (Fin n ⊕ Fin 4) ℚ :=
    Matrix.fromBlocks (α • (1 : Matrix (Fin n) (Fin n) ℚ)) (U * B) (-Uᵀ) 1
  -- Evaluation 1: det_fromBlocks₂₂ gives K.det = Gq.det
  have hK1 : K.det = Gq.det := by
    let _ : Invertible (1 : Matrix (Fin 4) (Fin 4) ℚ) := invertibleOne
    have h := Matrix.det_fromBlocks₂₂ (α • (1 : Matrix (Fin n) (Fin n) ℚ)) (U * B) (-Uᵀ)
      (1 : Matrix (Fin 4) (Fin 4) ℚ)
    simp only [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one, Matrix.mul_neg, sub_neg_eq_add] at h
    exact h.trans (congrArg Matrix.det hGq_decomp.symm)
  -- Evaluation 2: det_fromBlocks₁₁ gives K.det = α^n * det(I_4 + α⁻¹ (Uᵀ U) B)
  have hα_mul_l : (α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℚ)) * (α • (1 : Matrix (Fin n) (Fin n) ℚ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hα_mul_r : (α • (1 : Matrix (Fin n) (Fin n) ℚ)) * (α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℚ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hα, one_smul]
  let _ : Invertible (α • (1 : Matrix (Fin n) (Fin n) ℚ)) :=
    ⟨α⁻¹ • 1, hα_mul_l, hα_mul_r⟩
  have hK2 : K.det = α ^ (n - 4) * Cq.det := by
    have h := Matrix.det_fromBlocks₁₁ (α • (1 : Matrix (Fin n) (Fin n) ℚ)) (U * B) (-Uᵀ)
      (1 : Matrix (Fin 4) (Fin 4) ℚ)
    change K.det = _ at h
    rw [h]
    have hdet1 : (α • (1 : Matrix (Fin n) (Fin n) ℚ)).det = α ^ n := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hschur : (1 : Matrix (Fin 4) (Fin 4) ℚ) -
        (-Uᵀ) * (⅟(α • (1 : Matrix (Fin n) (Fin n) ℚ))) * (U * B) = α⁻¹ • Cq := by
      have hinv : (⅟(α • (1 : Matrix (Fin n) (Fin n) ℚ))) = α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℚ) := rfl
      rw [hinv, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc, hUtU]
      ext c d
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.of_apply, B, Cq, ehlichCore4, Matrix.map_apply, eq_intCast,
        smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      by_cases hcd : c = d
      · subst hcd
        simp only [↓reduceIte, α]
        push_cast
        have hα' : (n : ℚ) - 3 ≠ 0 := hα
        field_simp [hα']
      · simp only [hcd, ↓reduceIte, α]
        push_cast
        have hα' : (n : ℚ) - 3 ≠ 0 := hα
        field_simp [hα']
        ring
    rw [hdet1, hschur, Matrix.det_smul, Fintype.card_fin]
    have hpow : α ^ n * (α⁻¹) ^ 4 = α ^ (n - 4) := by
      have hn4 : n = (n - 4) + 4 := by omega
      conv_lhs => rw [hn4, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, mul_one]
    rw [← mul_assoc, hpow]
  -- Match determinants over ℚ and cast back to ℤ
  have hdet_q : Gq.det = α ^ (n - 4) * Cq.det := hK1.symm.trans hK2
  have hGq_cast : ((ehlichGramInt n b).det : ℚ) = Gq.det :=
    RingHom.map_det (Int.castRingHom ℚ) (ehlichGramInt n b)
  have hCq_cast : ((ehlichCore4 n r).det : ℚ) = Cq.det :=
    RingHom.map_det (Int.castRingHom ℚ) (ehlichCore4 n r)
  have hdet_q' : ((ehlichGramInt n b).det : ℚ) =
      ((((n : ℤ) - 3) ^ (n - 4) * (ehlichCore4 n r).det : ℤ) : ℚ) := by
    rw [hGq_cast, hdet_q, ← hCq_cast]
    simp only [α]
    push_cast
    rfl
  exact Int.cast_injective hdet_q'

/-- Block cardinalities of `ehlichBlock` on `Fin 51` are `[15, 15, 15, 6]`. -/
def blockSizes51 : Fin 4 → ℤ := ![15, 15, 15, 6]

lemma ehlichBlock_card (c : Fin 4) :
    ((univ.filter fun i : Fin 51 => ehlichBlock i = c).card : ℤ) = blockSizes51 c := by
  fin_cases c <;> decide

/-- Exact determinant of the `4 × 4` reduced Ehlich core for `[15, 15, 15, 6]`:
    `det(C) = 108^3 * 36 = 45349632`. -/
lemma ehlichCore4_51_det : (ehlichCore4 51 blockSizes51).det = 45349632 := by
  decide

/-- **Exact Closed-Form Determinant of `G_Ehlich` at Order 51:**
    `G_Ehlich.det = 48 ^ 47 * 45349632 = (2 ^ 98 * 3 ^ 29) ^ 2`. -/
theorem ehlich_det_51 : G_Ehlich.det = ((2 : ℤ) ^ 98 * 3 ^ 29) ^ 2 := by
  have h := ehlichGramInt_det_four_blocks (n := 51) (by omega) ehlichBlock blockSizes51 ehlichBlock_card
  change G_Ehlich.det = _ at h
  rw [h, ehlichCore4_51_det]
  norm_num

end Hadamard51
