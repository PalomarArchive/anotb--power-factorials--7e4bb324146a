# Local verification

The pinned Lean project built with `lake build Solution`. The [audit](audit.txt)
prints the declarations and the axioms on which the proofs depend. The three
standard Lean axioms are propositional extensionality, choice and quotient
soundness. The library sources contain no proof placeholders, custom axiom
declarations or native decision proofs.

We compared the selected theorems with a separate Mathlib-only statement file.
The comparison target and proof were exported with Lean 4.35.0-rc2 on Windows.
Lean Comparator ran against those exports under Linux. Its [log](comparator.txt)
records the con-ron, NanoDa and Lean kernel checks. The comparison specification
and large exports are separate from this archive. No proof imports the
specification. The hashes below identify the local comparison files. This is a
local check and carries no endorsement or registry status.

## Compared declarations

- `Erdos373.mem_S_iff`
- `Erdos373.hickerson`
- `Erdos373.erdos_373`
- `Erdos373.erdos_373.variants.maximal_solution`
- `Erdos373.erdos_373.variants.suranyi`
- `Power373.exclude`
- `Power373.eventually_exclude`
- `Power373.finite_indices`

## SHA-256

    055294996889b8fa9107013667cd67a7c925a11cfa961cf7addf25031cac8ac5  Challenge.ndjson
    227923b6a37d9a8164e2e7c630f81f566e55399479153ee6ce3772c893540ee3  Solution.ndjson
    27e63486a3610a2da489f992fac84423131d2af68ac709763f2170315a1e7876  Challenge.lean
    8ce2519ba5efec52de0bc7d4e92297506f61e08033a7713725c6ea648dffd831  comparator.json

The [arithmetic replay](arithmetic.txt) and [regeneration checks](table-regeneration.txt)
are supplementary numerical checks. All certificates used in the proof are
validated in Lean.
