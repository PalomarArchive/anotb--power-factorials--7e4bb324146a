# Hickerson's conjecture and powers of factorials

Which factorials are products of smaller factorials? If we let $(n-1)!$ appear, the identity $n!=n\,(n-1)!$ gives an example whenever $n$ is itself a product of factorials. [Erdős recorded the question](https://users.renyi.hu/`p_erdos/1976-39.pdf#page=4) with this construction excluded.

[Read the paper](paper/factorials.pdf) · [Statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Verification](verification/README.md)

## The four identities

For $n\ge2$, take factors $u!$ with $2\le u\le n-2$. Allow any number of factors, including repetitions, and ignore their order. The complete list for $n!$ is

$$
\begin{aligned}
 9!  &=7!\,3!\,3!\,2!,\\
 10! &=7!\,6!=7!\,5!\,3!,\\
 16! &=14!\,5!\,2!.
\end{aligned}
$$

This proves Hickerson's list. In particular the solution set is finite, the largest index is 16, and the only two-factor solution is $10!=7!\,6!$. Chufeng Xiao had already [released the complete list and a stronger single-block theorem](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/paper/hickerson.tex#L88-L165). The Lean proof here was developed independently.

## What if the left side is a power?

Allow $(n!)^e$ on the left. The exponent can be any positive integer, and can depend on $n$. **The set of all possible indices $n$ is finite.** In fact $\log\log n\ge10^{100}$ excludes all positive powers simultaneously. Both logarithms are natural.

To see why the exponent matters, take a prime $P$ in $(n/2,n]$. Exactly $e$ factorials on the right contain $P$. Cancelling each against a copy of $n!$ leaves $e$ blocks of consecutive integers. When the largest argument occurs at least $e$ times these blocks coincide. Xiao's theorem covers that case, including the example $72^2=4!\,(3!)^3$.

Without this restriction, even exponent two might leave $[n(n-1)]\,[n(n-1)(n-2)]$. A test that rules out one block in isolation can fail on another. The [uniform proof](Power373/Uniform.lean) builds functions that turn products into sums and take opposite signs on blocks and factorials. Their signs survive mixing different lengths.

At $9,10,16$ the four identities above and one further identity generate every solution uniquely by multiplication at a fixed index.

$$
                 (9!)^2=(7!)^2(3!)^3\,4!
$$

This square identity is primitive. A product of two ordinary identities at 9 cannot supply the $4!$. For example, at exponent five one may use zero, one or two copies of the square identity along with five, three or one copies of the ordinary identity, respectively.

| Index | Complete product, up to permutation | Integer parameter |
|---|---|---|
| 9 | $(7!)^e(2!)^{e-2j}(3!)^{2e-j}(4!)^j$ | $0\le 2j\le e$ |
| 10 | $(7!)^e(3!)^{e-j}(5!)^{e-j}(6!)^j$ | $0\le j\le e$ |
| 16 | $(14!)^e(2!)^e(5!)^e$ | Unique |

Lean also excludes every other index through 128. **For $e\ge2$, the Lean proofs leave the range $128<n<\exp(\exp(10^{100}))$ unresolved.** A separate computational manuscript addresses the full classification. Its additional exclusions are outside this submission.

## What is checked

The proofs are unconditional. The height estimate comes from OpenAI's [formal proof of the cyclic inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean), applied to [consecutive pairs](Hickerson/Spectral.lean). No conjectural quantitative $abc$ bound is assumed. The finite certificates for the four-solution proof and the additional initial range are checked by kernel reduction.

| Lean declarations | Content |
|---|---|
| `Erdos373.mem_S_iff`, `Erdos373.hickerson` | The list both as a membership criterion and as a set, with arguments in nonincreasing order. |
| `Erdos373.erdos_373` and its variants `maximal_solution` and `suranyi` | The three [Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/eba4bb653e77d345ced35adab1a25d20ca460701/FormalConjectures/ErdosProblems/373.lean). |
| `Power373.exclude`, `eventually_exclude`, `finite_indices` | The explicit cutoff for $n\ge4$, eventual exclusion for every exponent and list, and finiteness across all powers. |
| `AllPowers.classification` | The product formulas for $2\le n\le128$, for $e=1$, or above the cutoff. Lists may be in any order. |
| `AllPowers.generators`, `nine_square_primitive` | The unique pair of generator counts at a fixed one of the three indices and the impossibility of splitting the square identity into two solutions at exponent one. |

The empty product is allowed in the power statement. It equals 1, while $(n!)^e>1$ for $n\ge2$ and $e>0$.

## Reproduction

Use the versions pinned in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
python scripts/replay.py
```

The last command is an independent arithmetic check of the exponent-one tables. See the [valuation supplement](paper/spectral-supplement.pdf) and [congruence supplement](paper/crt-supplement.pdf) for details.

`Challenge.lean` is a separate Mathlib-only statement file for Palomar. Its eleven `by sorry` lines mark the propositions Comparator must match. **No proof imports that file.** All eleven proofs in the `Solution` import closure use only `propext`, `Classical.choice` and `Quot.sound`. The [verification record](verification/README.md) gives the exact declarations and export hashes. The [proof-only release](https://github.com/anotb/power-factorials/tree/9e9c4798a7ced494629fe69651ef0bc0e92f90ef) contains the exponent-one classification and uniform finiteness before the added generator and initial-range proofs.

## Sources and credits

[Rahil Banthia](https://github.com/anotb) directed the project. OpenAI GPT 6.3 Astra developed the arguments, wrote the Lean proofs, generated the certificates and drafted the paper. Gemini 4 Neon reviewed the mathematics and exposition. The [source record](formalization.yaml) describes the prior work, automation and review. No claim of priority or human peer review is made.

[Prizmic](https://zenodo.org/records/25135074) proved finiteness at exponent one via $abc$, and [Mahajan](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000145&version=1) proved the two-factor case. The uniform theorem here treats unequal block lengths for arbitrary exponents. [Chen's Theorem 1.1(2)](https://zenodo.org/records/25436072) gives a related result under a consecutive-integer $abc$ bound with the number of factors on the left fixed. The paper describes the differences and the related height estimates of Tariolle and Hartley.

Released under [Apache 2.0](LICENSE). The [notice](NOTICE) records the imported sources and their licenses. The four compatibility changes to the OpenAI modules are recorded in [the port patch](provenance/oai-port.patch).
