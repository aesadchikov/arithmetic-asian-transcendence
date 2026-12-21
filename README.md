# Arithmetic Asian option prices

[Paper](paper/main.pdf) · [Zenodo preprint](https://zenodo.org/records/25468190) · [LaTeX source](paper/main.tex) · [Lean companion](lean/README.md)

In this project, we prove that the price of a discretely sampled arithmetic Asian put or call has no closed-form formula within the broad class of differentially algebraic functions. The result holds in a standard Black–Scholes setting.

With all other inputs fixed, the price is **differentially transcendental in strike**. That means no nonzero polynomial relation among the strike, the price, and finitely many of its strike derivatives holds on any open interval of positive strikes. In particular, no finite formula can price these options using functions such as exp, sin, and the standard normal CDF combined by arithmetic (including multiplication) and composition.

The Black–Scholes result is formally verified in Lean 4.

## Lean

The Lean 4.36 declaration [`AsianOption.discreteAsian`](lean/AsianOption/TailFinal.lean) covers both discounted payoffs. The audit reports only Lean’s standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

[Build results](https://github.com/aesadchikov/arithmetic-asian-transcendence/actions/workflows/lean.yml)

## Contributors

- **Andrei Sadchikov** (author)
- **OpenAI Codex** (AI assistance with research and the manuscript)
