# Lean Companion

This Lake project pins Lean and Mathlib 4.28.0.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The formalization checks the price-to-density identities given the continuous density law, the leading-tail uniqueness lemma, the coefficient extraction and the Gaussian growth contradiction. The assembled theorem takes `EulerMaillet` and `PriceODETailIdentity` as explicit hypotheses. The latter includes the analytic estimates for the actual price and the transfer from its ODE to the Gaussian tail identity.

| Module | Contents |
| --- | --- |
| [Model](AsianOption/Model.lean) | Black–Scholes sampling grid, actual call and put prices, and the target proposition |
| [DensityPrice](AsianOption/DensityPrice.lean) and [DensityBridge](AsianOption/DensityBridge.lean) | Strike derivatives and the payoff law |
| [Rates](AsianOption/Rates.lean), [TailUniqueness](AsianOption/TailUniqueness.lean), and [TailAlgebra](AsianOption/TailAlgebra.lean) | Exponential rates, polynomial degrees, and the projection giving the formal ODE |
| [Growth](AsianOption/Growth.lean) and [FormalSeries](AsianOption/FormalSeries.lean) | Growth obstruction for the formal Euler equation |
| [Assembly](AsianOption/Assembly.lean) | The Gaussian coefficients and the conditional call and put theorem |

The source contains no `sorry` placeholders. `Check.lean` displays the premises and kernel axioms of the checked declarations. See [the preprint](../paper/main.pdf) for the full mathematical proof.
