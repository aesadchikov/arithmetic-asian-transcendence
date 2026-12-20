# Study Questions

Read the proof roadmap in [Section 1 of the paper](../paper/main.pdf), then work through the example in Section 3 and the coefficient growth argument in Section 4.

1. Why do the call and put have the same second strike derivative?
2. Which conditional Gaussian moment produces the quadratic term in the coefficient index?
3. If two terms decay at the same exponential rate, how does the proof distinguish them?
4. Why does outgrowing a single factorial power fail to give the Maillet contradiction?

## Answers

1. Put–call parity makes the difference of the prices affine in strike. Its second derivative is zero.
2. The conditional Gaussian moment of the log-price gap gives a factor `exp(j² Γ/2)` at index `j`. The two-fixing example has conditional variance `Γ = 1/2`.
3. Compare polynomial degrees in centered log strike. At rate `2/3`, two factors of rate `1/3` can reach degree two. A single factor at rate `2/3` reaches at most degree one.
4. Maillet allows an arbitrary finite factorial exponent and an exponential prefactor. The proof compares logarithmic growth of order `j²` with `O(j log j)` for every fixed exponent.
