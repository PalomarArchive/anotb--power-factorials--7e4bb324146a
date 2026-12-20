# Uniform finiteness for powers of factorials

**Only finitely many integers $n\ge 2$ admit a factorization**

$$
  (n!)^e = u_1!\cdots u_t!,\qquad e\ge1,\qquad 2\le u_i\le n-2.
$$

One bound works for all positive integer exponents and all numbers of factors at once. The exponent may depend on $n$. There is no condition on how many times the largest index occurs. The indices $9,10,16$ work for every exponent. Whether an additional index can work for some exponent remains unresolved here.

[Read the six-page proof](paper/powers.pdf) · [Lean statement](Power373/Main.lean) · [Axiom report](verification/audit.txt) · [Kernel checks](verification/comparator.txt)

## What changes when the exponent can vary

Choose a prime above $n/2$ and at most $n$. Exactly $e$ factors on the right contain that prime. Match each to a different copy of $n!$ and cancel. If all the matched indices coincide, what remains is a power of one block of consecutive integers. [Chufeng Xiao's Theorem 1.1 and Corollary 1.3](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/paper/hickerson.tex#L88-L165) give an exact classification in this case.

When the matched indices differ, two copies of $n!$ could, for example, leave the product $[n(n-1)]\,[n(n-1)(n-2)]$. Testing each block separately does not decide what happens to their product. The [proof](Power373/Uniform.lean) constructs functions that add under multiplication and have opposite signs on factorials and blocks of every permitted length. Mixing different lengths preserves those signs.

| Lean declaration | Result |
|---|---|
| `Power373.finite_indices` | The union over **all** exponents has finitely many indices. |
| `Power373.eventually_exclude` | All sufficiently large $n$ are ruled out simultaneously for all exponents and all lists. |
| `Power373.exclude` | A sufficient cutoff is $\log\log n\ge10^{100}$, with natural logarithms and $n\ge4$. |

The explicit cutoff is far beyond enumeration. The source uses OpenAI's cyclic height inequality from its [Beal development](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) through [the consecutive-pair estimate](Hickerson/Spectral.lean). No unproved number-theoretic conjecture is assumed.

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

## Prior work

[Jingzhi Chen's Theorem 1.1(2)](https://zenodo.org/records/25436072) gives a finiteness statement for each fixed number of factors on the left under a consecutive-integer abc bound. Taking all those indices equal treats each fixed exponent separately. The theorem here gives a single finite set of possible indices across all exponents.

The four-solution classification was proved here independently. Xiao [released the list and the single-block theorem](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/proof/formal/upstream/Hickerson/Audit.lean#L43) on December 20, 2026, before this work began. We located that repository after our first successful full build for exponent one. The comparison with Xiao motivated the subsequent work on arbitrary powers. The [two-factor case by Siddhartha Mahajan](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000145&version=1) and [finiteness via abc](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000022&version=1) have separate proofs. No priority claim is made.

Rahil Banthia directed the project. OpenAI GPT 6.3 Astra developed the arguments, wrote the Lean proofs and drafted the papers. Gemini 4 Neon reviewed the mathematics and exposition. The paper cites the height methods of OpenAI, Tariolle and Hartley. [NOTICE](NOTICE) records source attributions and the four compatibility changes for this toolchain.

## Reproduction

Use the pinned Lean and Mathlib versions. Run the following from this directory.

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
python scripts/replay.py
```

The first three commands require Lean. The numerical cross-check uses Python 3.10 or later and its standard library. It covers the finite certificates alone. Lean checks those data by kernel reduction and does not invoke Python.

For optional regeneration in read-only mode, run `python scripts/SmallGen.py --check` and `python scripts/gen_large.py --check`. The second generator uses python-flint 0.9.0. A different set of valid relations is possible with another version of the lattice reduction library.

This source tree contains the proof alone. Any isolated registry comparison specification is kept outside this tree. Axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`.
