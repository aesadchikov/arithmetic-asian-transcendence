# Discrete Asian option formalization on Lean 4.36

The Lake configuration pins AmericanPut to commit
`3fe4ef4f0ac3061a2a77cc2017bfff03df907c5a` and uses its Mathlib 4.36
dependency. This is the active project. The original Lean 4.28 project in
`../lean` is a historical copy. Its vendored differential algebra and
meromorphic germ modules are supplied here by the pinned AmericanPut package.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

[TailFinal.lean](AsianOption/TailFinal.lean) proves
`AsianOption.discreteAsian : AsianOption.DiscreteAsianTheorem`. The theorem
covers the actual discounted call and put payoffs for every strictly
increasing grid of at least two positive fixing times, with positive
weights, spot, volatility, and discount factor. The polynomial ODE
exclusion applies on every nonempty open interval of positive strikes.
[Check.lean](Check.lean) checks the theorem's type and prints its axioms.

- [DensityODE.lean](AsianOption/DensityODE.lean) carries a price ODE to an
  autonomous polynomial ODE for the entire normalized density.
- [TailRegions.lean](AsianOption/TailRegions.lean) bounds the integrated
  remainder on horizontal strips. The estimate includes paths where an
  earlier fixing dominates.
- [TailCoefficients.lean](AsianOption/TailCoefficients.lean) evaluates the
  integrated Taylor terms as finite sums of polynomials times exponentials.
  [NormalizedFiniteTail.lean](AsianOption/NormalizedFiniteTail.lean)
  identifies the coefficients at equality in the rate and degree bound.
- [FiniteTailAssembly.lean](AsianOption/FiniteTailAssembly.lean) derives
  the slow Euler equation from the finite approximations and applies the
  Gevrey growth restriction proved in [Maillet.lean](AsianOption/Maillet.lean).
