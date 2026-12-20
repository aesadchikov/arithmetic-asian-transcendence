# Arithmetic Asian option prices

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean companion](lean/README.md) · [Figure scripts](numerics/)

Under Black–Scholes, with positive volatility and positive weights on at least two distinct future fixing dates, neither the fixed-strike arithmetic Asian call nor the put satisfies a nonzero algebraic ODE in strike on any open interval of positive strikes. All other inputs are fixed.

## Lean

The companion formalizes parts of the proof. Its final theorem assumes Maillet’s coefficient bound and the analytic passage from a price ODE to an identity for the Gaussian tail expansion.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

[Build results](https://github.com/aesadchikov/arithmetic-asian-transcendence/actions/workflows/lean.yml)
