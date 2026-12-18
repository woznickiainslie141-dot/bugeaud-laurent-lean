# The Bugeaud–Laurent spectrum problem for consecutive powers

This repository contains the Lean 4 proof of Theorem 1.1 in Cheng Huang's *The Bugeaud–Laurent spectrum problem for consecutive powers*. The public theorem is [`BLSpectrum.bugeaud_laurent`](BLSpectrum/Descent.lean). Its target is [`BLSpectrum.SpectrumProblem`](BLSpectrum/Statement.lean).

For a fixed positive integer $d$, approximate $x,x^2,\ldots,x^d$ with a common denominator $q$. Write $F_d(x,t)$ when arbitrarily large positive integers $q$ satisfy

$$
\max_{1\le i\le d} \operatorname{dist}(q x^i,\mathbb Z) \le q^{-t}.
$$

The theorem has three parts.

1. Every real $x$ transcendental over $\mathbb Q$ satisfies $F_d(x,1/d)$.
2. For every real $b\ge 1/d$, there is a transcendental real $x$ with $F_d(x,t)$ for all $t<b$ and failure for all $t>b$.
3. Some transcendental real $x$ satisfies $F_d(x,t)$ for every real $t$.

The second clause leaves the inequality at $t=b$ open. The witness may depend on $d$ and $b$. No claim about Hausdorff dimension or a single witness for several degrees is part of the target. See Bugeaud and Laurent, [*Exponents of Diophantine approximation*](https://arxiv.org/abs/math/0611354), Problem 5 in the preprint, Problem 5.5 in print.

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan) and Git. The repository pins Lean 4.35.0 and mathlib v4.35.0. Keep `lake-manifest.json` in place. Run the following commands from the repository root. The first command fetches precompiled mathlib dependencies and can be omitted if you prefer to build them locally.

```sh
lake exe cache get
lake build
```

The following optional checks use Python 3 with only its standard library. Use `python3` in place of `python` if necessary.

```sh
python scripts/accept.py
python scripts/recheck.py
```

- `accept.py` checks the normalized hash of the statement file, builds the library, checks the imported theorem against the target, reports its axioms and scans the project sources for selected proof shortcuts.
- `recheck.py` exports the theorem's dependency closure, checks the axiom list and replays the export through `leanchecker` and `leanchecker-paranoid` from the pinned toolchain. The generated files stay in `.work/`. The export alone takes about 250 MiB.
- To print the axioms of 24 selected declarations, run `lake env lean --stdin < scripts/stages.txt` in a POSIX shell or `Get-Content -Raw scripts/stages.txt | lake env lean --stdin` in PowerShell.

For a direct check, save the following as a temporary Lean file outside the library and run `lake env lean` on it from the project root.

```lean
import BLSpectrum
#check BLSpectrum.bugeaud_laurent
example : BLSpectrum.SpectrumProblem := BLSpectrum.bugeaud_laurent
#print axioms BLSpectrum.bugeaud_laurent
```

The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. See [the verification record](VERIFICATION.md) for the tested revision of mathlib and the statement digest.

## Reading the formalization

Start with [Statement](BLSpectrum/Statement.lean) for the quantifiers and [Descent](BLSpectrum/Descent.lean) for the final argument. The formal proof uses a subsequence for a fixed polynomial relation and a Baire argument for the last selection. The paper and the formalization share the theorem statement but differ in some intermediate arguments.

## Provenance and license

Cheng Huang selected the problem and reviewed the content of the theorem and the scope of the Lean checks. OpenAI Codex (GPT-6.3 Astra) developed the main arguments, drafted the paper and produced the Lean formalization. No independent, step-by-step human verification of the proofs is claimed.

The project code is distributed under the [Apache License 2.0](LICENSE). Dependencies retain their own licenses. The companion paper is distributed separately.
