# Arithmetic Asian option prices

[Paper](paper/main.pdf) · [Zenodo preprint](https://zenodo.org/records/25468190) · [LaTeX source](paper/main.tex) · [Lean companion](lean/README.md)

Under Black–Scholes, with positive volatility and positive weights on at least two distinct future fixing dates, neither the fixed-strike arithmetic Asian call nor the put satisfies a nonzero algebraic ODE in strike on any open interval of positive strikes. All other inputs are fixed.

## Lean

Lean 4.36 verifies the full theorem for the discounted call and put payoffs. [`AsianOption.discreteAsian`](lean/AsianOption/TailFinal.lean) rules out a nonzero polynomial ODE in strike under the stated model assumptions. The audit reports only Lean’s standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

[Build results](https://github.com/aesadchikov/arithmetic-asian-transcendence/actions/workflows/lean.yml)
