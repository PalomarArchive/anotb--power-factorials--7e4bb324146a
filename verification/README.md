# Local verification

Use Lean 4.35.0-rc2 and the pinned Mathlib revision. The commands
`lake build Solution` and `lake env lean Audit.lean` build the proofs
and print the [types and dependencies](audit.txt).

The [comparison specification](../Challenge.lean) imports Mathlib alone.
Each `by sorry` in that file marks a statement to compare. The proofs
are in a separate dependency graph rooted at [Solution](../Solution.lean).
No proof imports the specification or depends on a placeholder.
The [axiom report](axioms.txt) gives the dependencies for all eleven
theorems. The allowed axioms are propositional extensionality, classical
choice and soundness of the quotient construction.

Lean's bundled exporter produced the statement and proof exports on Windows.
We ran Comparator on the exports under Linux with con-ron and NanoDa enabled
in addition to Lean's kernel. The [log](comparator.txt) records those local
checks. [comparator.json](../comparator.json) uses Palomar's configuration
format. Palomar selects its own checkers.

## Compared declarations

- `Erdos373.mem_S_iff`
- `Erdos373.hickerson`
- `Erdos373.erdos_373`
- `Erdos373.erdos_373.variants.maximal_solution`
- `Erdos373.erdos_373.variants.suranyi`
- `Power373.exclude`
- `Power373.eventually_exclude`
- `Power373.finite_indices`
- `AllPowers.classification`
- `AllPowers.generators`
- `AllPowers.nine_square_primitive`

## SHA-256

    94c784c3f3c77ad50ed42401b876df45458d32b1959a643494226ffbe1464797  Challenge.ndjson
    7e7a319af5bd9a409217333c246528efec5a89dea70ab4cc7681813f48485059  Solution.ndjson
    b8a56f61c008d59c6af90a3bfa406a2cf9bf195fdd8410830314ce7e4dda646c  Challenge.lean
    f0770e08f0cf0e237497da37b82efaacf43aa1510052a6fbc1c8fd33d4da8518  comparator.json

The [arithmetic replay](arithmetic.txt) and [table regeneration](table-regeneration.txt)
apply to the unchanged exponent-one certificates from the original release.
Lean checks the additional certificates through 128 by kernel reduction in
[First.lean](../AllPowers/First.lean). The local logs are evidence of these
checks alone and confer no registry status or endorsement.
