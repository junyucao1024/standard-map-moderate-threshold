# A moderate threshold for positive metric entropy of the standard map

We prove that the standard map on the unit two-torus has positive
metric entropy for every real $`k \geq 1565/\pi`$. In the angular
normalization $`K = 2\pi k`$, this covers the entire range $`K \geq 3130`$,
including the endpoint and all resonant parameters.

The accompanying preprint was submitted to Hexagon and is available as
[hexagon:2612.12012v2](https://hexagonmath.org/2612.12012v2).
Appendix A of the [paper](docs/hexagon/main.pdf) connects the proof to
the Lean declarations. The [LaTeX sources](docs/hexagon/) are included here.

## Main theorem

Let $`m`$ be normalized Lebesgue area. For every $`k \geq 1565/\pi`$,
the metric entropy of the standard map $`f_k`$ satisfies

```math
0 < \log(\pi k) - \frac{11}{1250}\log(2\pi k + 4) \leq h_m(f_k).
```

All logarithms are natural. The map $`f_k`$ sends $`(x,y)`$ to
$`(x',y')`$ modulo one, where

```math
y' = y + k\sin(2\pi x), \qquad x' = x + y'.
```

## Threshold corollary

Define the threshold $`k_0`$ for positive metric entropy by

```math
k_0 = \inf \left\{ b > 0 \mid h_m(f_k) > 0 \text{ for every } k \geq b \right\}.
```

The main theorem shows that $`1565/\pi`$ belongs to this set. Hence

```math
k_0 \leq \frac{1565}{\pi}.
```

We make no claim that the bound is sharp or that the infimum is attained.

## What to check

[Challenge.lean](Challenge.lean) defines the torus, map, area and metric
entropy independently of the proof. Entropy is the supremum over finite
measurable partitions of their entropy rates. Each rate is the infimum
of the block entropy divided by the positive block length. In Lean,
`H k` is an extended nonnegative real. The quantitative inequality is
stated for `(H k).toReal`. Strict positivity of the lower bound also
rules out infinite entropy, since infinity converts to zero.

| Declaration in [Solution.lean](Solution.lean) | Conclusion |
| --- | --- |
| `StandardMapModerateThreshold.entropy_lower_bound` | The positive logarithmic lower bound on the entire closed ray |
| `StandardMapModerateThreshold.threshold_bound` | The resulting upper bound for the infimum |

[comparator.json](comparator.json) selects just these two theorems.
The [proof guide](docs/ProofGuide.md) explains how estimates for finite
products and integer certificates cover both parameter ranges.

## Local verification

Use Lean and Mathlib v4.37.1 as pinned in [lean-toolchain](lean-toolchain)
and [lake-manifest.json](lake-manifest.json). Run these commands from the
repository root with Elan and Python 3.9 or newer. The Mathlib cache
download is optional when the dependencies are already built.

```sh
lake exe cache get
lake build
python3 scripts/check-results.py
```

The last command checks each proof against a fresh copy of its Challenge
statement and prints its axiom dependencies. Both proofs use only
`propext`, `Classical.choice` and `Quot.sound`. The two deliberate
`sorry` placeholders for [Palomar](https://palomar-registry.org/how-to-submit)
are confined to Challenge. The proof library and Solution contain none.

The local sandboxed Comparator accepted both results together using
independent exports and Lean's default kernel. To run the comparison
on Linux with the pinned toolchain, use

```sh
lake comparator --config comparator.json
```

Two further checks cover the source layout and unfilled template
fields in [formalization.yaml](formalization.yaml).

```sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

All numerical witnesses and the proofs of their correctness are included.
Building and checking the repository requires neither the private research
note nor any numerical search program.

## Authorship and provenance

The quantitative entropy bound, the threshold corollary and their main
mathematical arguments are original work by
[Junyu Cao](https://github.com/junyucao1024), who maintains this
formalization. The source is his **unpublished private research note**.
Cao developed the arguments with **astra 6.3 in persistent mode**.
The 16-character identifiers in the code and
[metadata](formalization.yaml) refer to entries in that note.

OpenAI Codex adapted the arguments for Lean, refined the estimates,
implemented the proofs, generated the integer witnesses, ran the local
checks and prepared the documentation.

## Sources and licence

The included [OAI modules](OAI/Dynamics/StandardMap) adapt OpenAI's
[Lean development for the standard map](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Dynamics/StandardMap).
They supply the entropy identity and transfer theory. The proof of the
explicit threshold is in [StandardMapModerateThreshold](StandardMapModerateThreshold).

See [formalization.yaml](formalization.yaml) for the provenance and scope,
[NOTICE](NOTICE) for upstream credits and [LICENSE](LICENSE) for the
Apache 2.0 licence.

© 2026 Junyu Cao for original contributions to this project.
