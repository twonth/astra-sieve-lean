# The Astra sieve in Lean

A formalization of the four theorems, two corollaries, optimized sieve exponent and footnote 3 from Paul Pollack's *A model proof of Brun's upper bound on the count of twin primes*. The development uses Lean and Mathlib 4.36.0.

[Read the paper (PDF)](paper/astra-sieve.pdf) · [LaTeX source](paper/astra-sieve.tex) · [Theorem statements](Challenge.lean) · [Verification](VERIFICATION.md)

## Reading the project

[Challenge.lean](Challenge.lean) contains the six numbered statements, footnote 3 and two statements from the remark after Theorem 5. Its only import is [Astra/Definitions.lean](Astra/Definitions.lean). [Solution.lean](Solution.lean) imports the proofs with the same names. Neither the solution nor its dependencies import Challenge.

| Result | Declaration | Proof |
| --- | --- | --- |
| Theorem 1 | `Astra.brun` | [Sieve](Astra/Sieve.lean), sections Twins, Cutoff and Brun |
| Theorem 2 | `Astra.twoResidue` | [Sieve](Astra/Sieve.lean), through section Two |
| Theorem 3 | `Astra.sharper` | [Analytic](Astra/Analytic.lean) |
| Corollary 4 | `Astra.almostPrimeTwins` | [Applications](Astra/Applications.lean) and [Seven](Astra/Seven.lean) |
| Theorem 5 | `Astra.kResidue` | [Product](Astra/Product.lean), [Uniform](Astra/Uniform.lean) and [Applications](Astra/Applications.lean) |
| Corollary 6 | `Astra.fundamentalLemma` | [FundBounds](Astra/FundBounds.lean) |
| Footnote 3 | `Astra.fundamentalLemmaExp` | [Footnote](Astra/Footnote.lean) |
| Remark after Theorem 5 | `Astra.optimalParameter`, `Astra.kResidueOptimized` | [Optimization](Astra/Optimization.lean) |

Corollary 6 gives a relative error of $O_k(u^{-4k})$. Footnote 3 improves this to $O_k(e^{-u/3}u^{-4k})$ for the same range $2 \le z \le x$.
The remark gives Theorem 5 for every $0 < \epsilon < 1 - \exp(-1/(\xi k))$, where $\xi > 1$ solves $\xi\log\xi=\xi+1$. This is the optimized threshold for the error estimates in the remark. The endpoint is excluded.

### Conventions

The primes through a real cutoff `z ≥ 2` form the first `j = π(z)` primes. Taking `z = pⱼ` recovers each index in the paper. Cutoff induction uses natural numbers, with unchanged quantities at composite steps. Forbidden classes use their representatives from 0 to p−1. The Boolean `l` selects (a,a+x] when true and [a,a+x) otherwise. The pair count bounds the positive starting integer, so the second member can exceed x. The list of prime factors includes multiplicity.

### How the proofs follow the manuscript

1. The two-residue induction starts with parity. `subtraction` counts disjoint removed classes. `pull_card` proves the affine permutation property using coprimality. `rescale` reindexes an entire class by n = r + pt. The two cases of `sieveStep` use the rescaled estimate or monotonicity. Equality at the switching threshold also satisfies the monotonicity argument.
2. The Euler product inequality is implemented by removing multiples from a finite harmonic sum one prime at a time. `euler_two` and `basic_ratio` give the logarithmic cutoff and eighth-power bound. `find_cut` finds the first crossing and returns its predecessor. `brun` gives the admissible constant 1024, including small x.
3. `finite_error` constructs the Chinese remainder count recursively. Each allowed class for the last prime leaves an affine copy of the earlier sieve. The number of resulting classes is the period times W. For cutoffs through N, `initial` keeps the factor W in the bound W × period(N). Since V ≤ 1, the allowed error is at least W × x(A/(log x)^k)^4. By `error_per_weight`, the factor multiplying W tends to infinity, so one H works for every initial cutoff, including when W = 0. `uniform_estimate` then handles all later cutoffs.
4. The sharper proof uses the exact twin-prime product and Euler–Mascheroni constant. The strict limiting inequality permits a fixed margin, implemented using 1/7.89 in the auxiliary ratio check. The theorem retains 7.9. Corollary 4 uses z = (x+2)^(1/8), with `seven_of_rough` applied to each member.
5. The general correction factor differs from one by Oₖ(p⁻²), implemented in `quad_error` and `factor_sum`. `Vk_limit` obtains cₖ from the product and Mertens' theorem. `bernoulli_ratio` uses exponent k/2. `main_k` uses 3.95kcₖ, and `kResidue_explicit` gives ε = 1/(4k) for k ≥ 2. The case k = 1 uses the two-residue estimate.
6. For x > H² the proof uses log(x/H) ≥ (log x)/2. In the bounded range it uses the interval count and a uniform lower bound for nonzero W. For k = 1 the estimate for k = 2 implies the claim because u ≥ 1.
7. Footnote 3 fixes $z$ throughout the induction. Periodicity handles primes through $k$, using $x e^{-u/3} \ge \sqrt{x}$. For a new prime $p>k$, `short_bound` applies Corollary 6 at $p$ when $u \le 8k$. For $u>8k$, `ratio` bounds the cost of rescaling by $2e^{1/3}\le 3$, and `step` applies the same affine pullback and error growth as Theorem 2. The product limit supplies upper and lower bounds for $V_j(\log p_j)^k$.
8. `Optimization.variableExponent` runs the sieve with real exponent $r>2$. It chooses $\epsilon < 1/a < t$ below the limiting threshold, so the rescaling cost is at most $r-1$ for all sufficiently large cutoffs. The CRT bound handles the initial cutoffs. The strict tangent inequality for the logarithm gives the unique maximum of $\log(r-1)/r$ at $r=\xi+1$. The derivative of the exponential at zero gives the large-$k$ asymptotic.

## Checking

With the pinned Lean toolchain installed, run these commands from the project root. The cache command is optional and can avoid compiling Mathlib from source.

```sh
lake exe cache get Astra/Definitions.lean PrimeNumberTheoremAnd/EulerMaclaurin.lean PrimeNumberTheoremAnd/IEANTN/Mertens.lean
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks each proof against the corresponding statement and prints its axioms. The nine intentional `sorry` placeholders live only in Challenge. The audit does not import that file.

[config.json](config.json) lists every target for [Comparator](https://github.com/leanprover/comparator) and permits only `propext`, `Classical.choice` and `Quot.sound`. Lean 4.36 includes Comparator. For a sandboxed source check on Linux, use `lake comparator --config config.json` with bubblewrap available. Lake Comparator accepted all nine names in export mode. See the [verification report](VERIFICATION.md) for the procedure and its scope.

## Dependencies and attribution

The two files under [PrimeNumberTheoremAnd](PrimeNumberTheoremAnd) are from [PNT+ commit 471f10c](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9). They supply the formal Mertens product theorem `Mertens.E₃.bound''` cited by the manuscript's argument. EulerMaclaurin.lean is unchanged. The Mertens file omits the Architect import, blueprint documentation and attributes. Its mathematical declarations are retained. The [upstream Apache 2.0 license](PrimeNumberTheoremAnd/LICENSE) applies to those two files. No license has been selected for the new development.
