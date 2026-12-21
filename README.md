# Equal products of factorials

Rahil Banthia · [Separated products](paper/separated.pdf) · [Paired products](paper/ordered.pdf) · [Lean proofs](Checked.lean) · [Verification](verification/README.md) · [Statements](Challenge.lean) · [Sources](formalization.yaml)

The identity $10!=7!\,6!$ is one way to write a factorial as a product of smaller factorials. What happens if **both sides can have as many factors as we like**?

Throughout, arguments are integers at least two. Repetitions are allowed. We prove two bounds in Lean, under different assumptions on how the two lists fit together.

## Every left argument exceeds every right argument by at least two

For nonempty multisets $X,Y$, suppose

$$\prod_{x\in X} x! = \prod_{y\in Y} y!,\qquad \min X\ge\max Y+2.$$

**One absolute constant bounds every argument**, even as both lengths and all multiplicities vary. Moreover, only finitely many identities are primitive, meaning they do not split into two smaller identities.

You can multiply primitive identities provided they share a cutoff. For example, multiplying $9!=7!\,(3!)^2\,2!$ by $10!=7!\,6!$ works. Multiplying the first by $16!=14!\,5!\,2!$ puts $9$ on the left and $14$ on the right, so the separation fails. [The generation theorem](Separated/Compatible.lean) proves this rule in both directions.

| Result | Lean theorem |
| --- | --- |
| Absolute bound on all arguments | [Separated.uniform_bound](Separated/Main.lean) |
| A finite set of primitives and a rule for combining them | [Separated.exact_generation](Separated/Compatible.lean) |
| Classification with all arguments at most 128, allowing unlimited repetitions | [Separated.through_128](Separated/Scope.lean) |
| Exactly five primitives in that range | [Separated.five_through_128](Separated/Scope.lean) |

Four of the five are Hickerson's identities below. The fifth is

$$(9!)^2=(7!)^2(3!)^3\,4!.$$

The [multiplicity formulas](Separated/Formulas.lean) describe all products in the classified range. A [further theorem](Separated/Scope.lean) reduces the unrestricted classification to proving that a particular finite set of exceptional primitives is empty. **The Lean proof leaves that step open.** The bound on the arguments is far too large to enumerate directly.

## Each left argument exceeds its own partner by at least two

Match the $s$ arguments on the shorter side with the $s$ largest on the longer side. This weaker condition allows overlap. For example, $16!\,10!=14!\,7!\,6!\,5!\,2!$ works with pairs $(16,14)$ and $(10,7)$.

Let $S$ be the sum of the unpaired arguments and let $n$ be any argument on the shorter side. For every $\varepsilon>0$,

$$S,\ \log n \ll_\varepsilon s^{2+\varepsilon}.$$

The [proof](Ordered/Main.lean) uses the consecutive-integer case of [OpenAI's multiplicative abc theorem](OAI/NumberTheory/ABC/Main.lean). [Jingzhi Chen](https://doi.org/10.5281/zenodo.25436072) proved finiteness for fixed $s$ using the exponent-two bound $v+1\le J\,\operatorname{rad}(v(v+1))^2$. Under that same input with $J\ge1$, the [sharper dependence on the constant](Ordered/Polynomial.lean) gives $S,\log n\ll sJ+s^4$. The [four-page paper](paper/ordered.pdf) explains how consecutive triples yield a power bound.

## Powers of one factorial

Taking every left argument equal to $n$ gives $(n!)^e=u_1!\cdots u_t!$, with $2\le u_i\le n-2$. Already the [previous proof](Power373/Uniform.lean) gives one finite set of possible $n$ for **all** positive exponents. The [original paper](paper/powers.pdf) treats that case. [Chufeng Xiao](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/paper/hickerson.tex#L88-L165) had already proved the exponent-one list and the classification for powers of a single block of consecutive composite integers, including the square identity above.

## The complete exponent-one classification

Allow repeated factors and ignore their order. Every factor must be at least 2! and at most (n−2)!. These are all the possibilities.

| n | Factorizations of n! |
|---|---|
| 9 | 7! · 3! · 3! · 2! |
| 10 | 7! · 6! and 7! · 5! · 3! |
| 16 | 14! · 5! · 2! |

The restriction avoids the infinite family obtained from n! = (n−1)! · n when n is a product of factorials. [Erdős recorded the conjecture on page 28 in 1976](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=4).

### What the classification checks

The [solution](Solution.lean) proves the set equality `Erdos373.hickerson` and both directions of `Erdos373.mem_S_iff`. It also proves finiteness, the largest solution, and the two-factor classification using the [Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/373.lean). These results have no mathematical hypotheses. The definition of `S` is in [Statements.lean](Hickerson/Statements.lean).

Cancel the largest factorial. A short block of consecutive integers remains. If the next largest index is m, the block must be divisible by m! and have no prime factor above m. The [cyclic inequality](Hickerson/Spectral.lean) from OpenAI's work on Beal, applied to pairs in both orders, limits the size of the block. The [transfer proof](Hickerson/Transfer.lean) accounts for how often each prime occurs. The [cutoff](Hickerson/Theta.lean) forces m below 4096. The [last step](Hickerson/BySize.lean) uses divisibility and exact integer calculations to eliminate every remaining possibility outside the list.

Read the [proof](paper/classification.pdf), [consecutive-pair estimate](paper/spectral-supplement.pdf), and [worked arithmetic examples](paper/crt-supplement.pdf). The Lean declarations determine the precise scope.

## Prior work and credits

The four-solution classification was proved here independently. Xiao [released the list and the single-block theorem](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/proof/formal/upstream/Hickerson/Audit.lean#L43) on December 20, 2026, before this work began. We located that repository after our first successful full build for exponent one. The comparison with Xiao motivated the subsequent work on arbitrary powers. The [two-factor case by Siddhartha Mahajan](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000145&version=1) and [finiteness via abc](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000022&version=1) have separate proofs. No priority claim is made.

Rahil Banthia directed the project. OpenAI GPT 6.3 Astra developed the arguments, wrote the Lean proofs and drafted the papers. Gemini 4 Neon reviewed the mathematics and exposition and suggested separating the two terms in the quantitative estimate. The papers cite the height methods of OpenAI, Tariolle and Hartley. [NOTICE](NOTICE) records source attributions and the four compatibility changes for this toolchain.

## Reproduction

Use the pinned Lean and Mathlib versions. Run the following from this directory.

```sh
lake exe cache get
lake build Checked
lake env lean Audit.lean
python scripts/replay.py
```

The first three commands require Lean. The numerical cross-check uses Python 3.10 or later and its standard library. It covers the finite certificates alone. Lean checks those data by kernel reduction and does not invoke Python.

For optional regeneration in read-only mode, run `python scripts/SmallGen.py --check` and `python scripts/gen_large.py --check`. The second generator uses python-flint 0.9.0. A different set of valid relations is possible with another version of the lattice reduction library.

## Scope of this comparison

The [eleven earlier statements](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000040&version=1) cover Hickerson’s list and powers of a single factorial. They retain their original Palomar registration.

The [new comparison](products/comparator.json) selects eighteen further statements from the [v1.2.0 release](https://github.com/anotb/power-factorials/releases/tag/v1.2.0). Two concern prime divisors of shifted integers. Fourteen cover separation of the two lists, their primitive identities and the exact classification through 128. Two give the quantitative bound and finiteness for paired lists. [Challenge.lean](Challenge.lean) states them independently using Mathlib alone. Only those detached statements have placeholders. The proofs in [Checked.lean](Checked.lean) and its imports use the three standard Lean axioms and never import the comparison file.

To compare these eighteen statements using the pinned toolchain, run the following on Linux with bubblewrap available.

```sh
lake build Checked Challenge
lake comparator --config products/comparator.json
```
