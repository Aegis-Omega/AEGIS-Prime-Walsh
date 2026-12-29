# AEGIS Ω — Robust Prime-Weighted Representations in Arithmetic and Walsh Coordinates

The main result fixes one distribution on surviving primes. It realizes an arithmetic target exactly at a chosen anchor, hence also its normalized Walsh transform, and tracks both throughout a quartic cell. A separate exact mixture uses at most 65 primes. See [the manuscript](paper/prime-walsh.tex) for the proof, the common pool and the exact order of choices.

## The five comparison targets

The statements in [Challenge.lean](Challenge.lean) and proofs in [Solution.lean](Solution.lean) are under `AegisSubmission`. The original proofs have the same suffixes in `AegisOmega.KernelMean.Packet.Dyadic`.

| Name | Content | Original proof in this extraction |
|---|---|---|
| `h64_fixed` | Capped common law, measured-data representations, exact anchor and positive tolerance throughout the cell | [Forms](AegisRobust/Forms.lean) |
| `h64_balance` | Separate positive mixture of at most 65 distinct surviving primes for exact zero | [Mixtures](AegisRobust/Mixtures.lean) |
| `bagua_optimal` | Sharp divisor-sum constant 567 | [Extremal](AegisRobust/Extremal.lean) |
| `bagua_gram_optimal` | Sharp squared-norm constant 931840 | [Gram](AegisRobust/Gram.lean) |
| `many_centres` | Any nonempty finite list of distinct effective levels, any fixed deletion fraction strictly between 0 and 1/2, some positive margin | [Mixtures](AegisRobust/Mixtures.lean) |

For fixed ε > 0 the window D consists of primes d ≡ 9239 mod 18480 with U < d ≤ U^(2+ε). The cell starts at X = r⁴ with M = √(X log X). First take r sufficiently large and then U sufficiently large for that r. The set T is chosen before the erasure F. For |F| ≤ floor(0.49 |D|) the weight cap is 1 / (floor(0.49 |D|) + 1 − |F|). The anchor and target satisfy the conditions in `FixedAverages`. The target radius in each arithmetic coordinate is M / 7100000. The 64 normalized Walsh readings are determined by the 64 arithmetic readings. A new anchor or erasure can change the law.

The Lean predicate `OnOneCell` also supplies simultaneous analytic estimates. See [Statement](AegisRobust/Statement.lean) for the auxiliary choices before S and [Directions](AegisRobust/Directions.lean) for the uniform directional count. A prime set witnessing one direction may depend on that direction. Theorems 1 and 2 need not return the same law. There is no asserted polynomial cutoff for U and no zeta-zero conclusion.

## Use

The pinned release is `leanprover/lean4:v4.37.0-rc1`, Lean commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. Mathlib is pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Keep the supplied manifest. In a clean directory with the matching Lean environment and Mathlib cache, the standard commands are

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --json --config comparator.json
```

The first command is only needed to populate a missing cache. A source-based comparison can rebuild dependencies and require substantial resources. The separate EVIDENCE distribution records the local comparison from prepared exports, kernel receipts and a smaller offline audit. No hosted registry action was taken.

Challenge and Solution define the same five names in separate environments. Do not import them together. Only Challenge has five deliberate `by sorry` proof slots. It imports Mathlib and embeds the canonical statement layer verbatim. Solution imports AegisRobust and applies the five actual proofs. The statement layer was assembled once to avoid per-file changes in auxiliary lemma numbering. It contains no cache-reset commands, meta-programmed statements or custom elaborators.

For the manuscript run twice from this directory

```sh
pdflatex -no-shell-escape -halt-on-error paper/prime-walsh.tex
```

## Source boundary

The 17 modules under `AegisRobust` preserve the selected commands from 177 source modules. [ORIGINS.tsv](ORIGINS.tsv) links them back to the originals. A generated equality lemma was regenerated from its defining command. Its original owner contributes no extra source. The proof imports end at Mathlib. The project includes no ATG/OAI or Alpöge proof apparatus. [NOTICE](NOTICE) describes the shared analytic definitions and credited ideas. The `CleanRH.BaguaH64V1` namespace supplies two bit functions. The name `AegisSievePolynomialV1` refers to finite Dirichlet polynomials. No conditional polynomial threshold is used.

[formalization.yaml](formalization.yaml) records sources, assistance and scope. The manuscript's full channel classification and half-erasure obstruction are paper arguments. The separate evidence contains supplementary Lean theorems for mask 61. These are outside the five-target submission.
