# Erdős Problem 292: three Lean proofs

Complete, machine-checked Lean 4 proofs of three known facts about Erdős Problem 292.
There are two readable versions:

- **[Erdos292_proofs.pdf](Erdos292_proofs.pdf)** (3 pages): the proofs alone, in plain mathematics.
- **[Erdos292_Lean_proofs.pdf](Erdos292_Lean_proofs.pdf)**: each step beside its Lean code, with the full Lean files.

## The facts

Call `n` *good* if 1 is a sum of fractions `1/m` with different denominators `m` between 1 and `n`,
and `n` is one of them. For example, `1 = 1/2 + 1/3 + 1/6`, so 6 is good. Erdős Problem 292
calls the set of good numbers `A`.

| Lean name | Statement | Credit |
|---|---|---|
| `erdos_292.variants.two_mul` | if `n > 1` is in `A`, so is `2n` | van Doorn |
| `erdos_292.variants.mul` | if `m` and `n` are in `A`, so is `m·n` | Straus |
| `erdos_292.variants.prime_pow` | no prime power is in `A` | classical |

These are not new mathematical results. The contribution is a verified Lean proof of each,
against the exact statements in Google DeepMind's
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/292.lean`, commit `9a0845a`), which recorded no formal
proof of them when this work began on 22 December 2026.

## Files

- `Erdos292/Defs.lean`: the definition of `A`, copied word for word from Formal Conjectures. Frozen before any proof was written.
- `Check.lean`: restates the three theorems exactly and prints the axioms each uses. Frozen before any proof was written. If a proof proved anything weaker or different, this file would not compile.
- `Erdos292/Proofs.lean`: the proofs.
- `Erdos292.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the Lean project (Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the versions Formal Conjectures used).
- `Erdos292_proofs.pdf`: the proofs in plain mathematics (added in v1.1; the Lean files are unchanged from v1.0).
- `Erdos292_Lean_proofs.pdf`: the proofs side by side with the Lean code.
- `SHA256SUMS`: checksums of every other file.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

The last command must print, for each theorem:

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. `sorryAx` or any other axiom would mean an incomplete proof.

## Who did what

- **Robert Foster** directed the project and is responsible for this release.
- **Claude** (Anthropic) chose the problem, wrote the frozen statement files, the paper proofs and step plan, reviewed each proof, and wrote the PDFs.
- **Clyde**, a local agent (OpenClaw running Qwen4-35B-A3B on a DGX Spark), wrote and compiled the Lean proofs.

## License

MIT, see `LICENSE`. The definition of `A` in `Erdos292/Defs.lean` and the statements in
`Check.lean` are taken from Formal Conjectures, Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License 2.0.
