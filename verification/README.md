# Local verification of equal products of factorials

We built the [combined proof](../Checked.lean) with Lean 4.35.0-rc2 and Mathlib
at commit 065356127b1dc0016f66b7283ce0ce2c4055aa55 on Ubuntu. The
build completed all 5,476 jobs. The [source hashes](inputs.sha256) cover
1,180 proof and audit files and the three build inputs. The detached statements are checked separately. From the repository root,
run the following to reproduce the build and check the axioms.

```sh
sha256sum -c verification/inputs.sha256
lake exe cache get
lake build Checked
lake env lean Audit.lean
```

The [audit](audit.txt) prints the definitions, types and proof dependencies.
The [short report](axioms.txt) covers all 29 declarations selected for
comparison. They use only propositional extensionality, classical choice
and quotient soundness. There are no placeholders in the proof.

We exported the statements separately from their proofs and ran Lean
Comparator with the con-ron and NanoDa kernels under Linux. The
[comparison log](comparator.txt) records all three kernels. That comparison used the 29-statement release specification. The new detached statement file covers the 18 additional declarations only.
These checks establish the listed results, including the classification
through 128. They leave open the elimination of every exceptional primitive
above 128. They convey no registry status or third-party endorsement.

## Separate comparison of the eighteen extensions

[Challenge.lean](../Challenge.lean) contains the last eighteen statements below. [This configuration](../products/comparator.json) selects exactly those names. The [new kernel log](products-comparison.txt) and [axiom report](products-axioms.txt) cover this smaller selection. The solution and statement exports came from separate environments. The proof source files are byte-for-byte those in the [combined release](https://github.com/anotb/power-factorials/tree/da544e84540a826b90e530d7a10c4962ef1878ba). The proof imports no declaration from the detached file. Only the comparison target was added to the Lake configuration.

## Compared declarations in the release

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
- `Hickerson.Six.six`
- `Hickerson.ShiftPair.orders`
- `Separated.exclude`
- `Separated.uniform_bound`
- `Separated.finite_generation`
- `Separated.exact_generation`
- `Separated.formulas_iff`
- `Separated.mixedNineTen_injective`
- `Separated.pureSixteen_injective`
- `Separated.fiveFormulas_card`
- `Separated.primitive_formulas_iff`
- `Separated.through_128`
- `Separated.five_through_128`
- `Separated.cutoff_bound`
- `Separated.residual`
- `Separated.classification_iff`
- `Ordered.polynomial_bound`
- `Ordered.finite`

## SHA-256 of the original 29-statement comparison inputs

    9e164df4d93312d9136da6f6a309012ea01888f4abdaf52699f0d2c945c67857  Challenge.ndjson
    ba5064a3a8f39fc85e774e3e737a0cb52542510598cd6da5ad015b4b70fd8ba1  Checked.ndjson
    0ea66244b756ff06d2ade716e85f905c0c51f0d183eda17d62b34158be7a9d35  Challenge.lean
    883e28ce90b7bbff6555af207e523f89331c60eecee187d73f4f9efa536cc12a  comparator.json

The [arithmetic replay](arithmetic.txt) and [table regeneration](table-regeneration.txt)
cover the unchanged exponent-one certificates. The small-range calculations
for arbitrary multiplicities are checked by Lean.
