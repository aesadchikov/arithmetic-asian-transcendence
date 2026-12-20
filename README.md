# Differential Transcendence of Discrete Arithmetic Asian Option Prices

Andrei Sadchikov, Bocconi University

The paper proves that under Black–Scholes, the price of a fixed-strike arithmetic Asian call or put with positive volatility and positive weights on at least two distinct future fixing dates is differentially transcendental in strike. The result holds on every nonempty open interval of positive strikes and extends to lognormal baskets with a nondegenerate Gaussian log vector and a unique largest marginal variance.

- [Preprint PDF](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Lean verification guide](lean/README.md)
- [Reproducible figures and numerical checks](numerics/)
- [Study questions](docs/study-questions.md) and [citation metadata](CITATION.cff)

## Lean status

The companion formalizes parts of the Black–Scholes proof. The final declaration `discreteAsian_of_maillet_of_tailIdentity` takes two explicit premises. `EulerMaillet` supplies the coefficient bound for formal solutions of algebraic ODEs. `PriceODETailIdentity` supplies the analytic passage from an ODE for the price to the identity for its Gaussian tail expansion. The preprint gives the full mathematical argument.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

## Reproduce the paper

The checked-in vector figures are included in the LaTeX build.

```sh
cd paper
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
```

To regenerate the figures, install Matplotlib and run the following from the repository root.

```sh
python3 numerics/check_tail.py
python3 numerics/plot_study_figures.py
```

To regenerate the source archive for a preprint submission, run `python3 tools/package_arxiv.py <output.zip>` from the repository root.

## Provenance

The paper acknowledges AI assistance in developing and checking the proof and in drafting and revising the manuscript. The Lean project adapts the ODE evaluator from the American put formalization. See [third-party notices](THIRD_PARTY.md) for attribution and licensing.
