module

public import Hadamard51

/-!
# Strict Axiom Audit for `Hadamard51`

Prints the exact axiom dependencies of all eight core theorems.
Every audited theorem must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
-/

#print axioms Hadamard51.ehlichGramInt_det_four_blocks
#print axioms Hadamard51.ehlich_det_51
#print axioms Hadamard51.pop64_eq_bitCount
#print axioms Hadamard51.M_51_gram
#print axioms Hadamard51.M_51_abs_det
#print axioms Hadamard51.exists_hadamard_maxdet_record_n51
#print axioms Hadamard51.exists_inequivalent_transpose_n51
#print axioms Hadamard51.M_51_eq_generated
