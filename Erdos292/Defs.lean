import Mathlib

/-!
# Erdős Problem 292: definition (FROZEN — do not edit)

The definition of `A` is copied word for word from Formal Conjectures,
FormalConjectures/ErdosProblems/292.lean at commit 9a0845a3c674a980d43abfa6910e25130389aabb:
https://github.com/google-deepmind/formal-conjectures/blob/9a0845a3c674a980d43abfa6910e25130389aabb/FormalConjectures/ErdosProblems/292.lean
-/

namespace Erdos292

/-- The set $A$ of $n\in \mathbb{N}$ such that there exist $1\leq m_1<\cdots <m_k=n$ with
$\sum\tfrac{1}{m_i}=1$. -/
def A : Set ℕ :=
  {n | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ m ∈ S, (1 : ℚ) / m = 1}

end Erdos292
