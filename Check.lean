import Erdos292.Proofs

/-!
# Final check (FROZEN — do not edit)

Each `example` is the exact statement from Formal Conjectures (commit 9a0845a), so the proofs
in Proofs.lean are proofs of those statements. `#print axioms` must list only
propext, Classical.choice and Quot.sound.
-/

namespace Erdos292

/-- Straus observed that $A$ is closed under multiplication. -/
example : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := erdos_292.variants.mul

/-- $A$ does not contain any prime power. -/
example : ∀ n ∈ A, ¬ IsPrimePow n := erdos_292.variants.prime_pow

/-- van Doorn observed that if $n\in A$ (with $n>1$) then $2n\in A$ also. -/
example : ∀ n ∈ A, 1 < n → 2 * n ∈ A := erdos_292.variants.two_mul

end Erdos292

#print axioms Erdos292.erdos_292.variants.mul
#print axioms Erdos292.erdos_292.variants.prime_pow
#print axioms Erdos292.erdos_292.variants.two_mul
