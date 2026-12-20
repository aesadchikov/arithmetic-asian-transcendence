"""Cross-check the third density correction and its derivative in review.md."""

from decimal import Decimal as D, localcontext


PI = D("3.14159265358979323846264338327950288419716939937510582097494")
WEIGHT = D("1.5")


def midpoint_samples(denominator):
    step = 1 / D(denominator)
    samples = []
    for i in range(-20 * denominator, 42 * denominator):
        y = (D(i) + D("0.5")) * step
        samples.append((y * y / 2, (y.exp() + WEIGHT).ln()))
    return samples, step / PI.sqrt()


def normalized_density(t, samples, factor):
    value = derivative = D(0)
    for half_square, log_sum in samples:
        v = (t * t / 4 - half_square - (t - log_sum) ** 2 / 2).exp()
        value += v
        derivative += v * (log_sum - t / 2)
    return value * factor, derivative * factor


def correction(t, j):
    a = (t + j) / 2
    if j == 1:
        poly, derivative = a, D("0.5")
    elif j == 2:
        poly = a * (a - 1) - D("0.5")
        derivative = a - D("0.5")
    elif j == 3:
        poly = a * (a - 1) * (a - 2) - D("1.5") * (a - 1)
        derivative = (3 * (a - 1) ** 2 - D("2.5")) / 2
    else:
        raise ValueError("Only corrections of order 1 through 3 are implemented")
    scale = WEIGHT**j * (D(j * j) / 4 - j * t / 2).exp() / (1, 2, 6)[j - 1]
    return scale * poly, scale * (derivative - j * poly / 2)


def main():
    print("step  t     density ratio   derivative ratio")
    for denominator in (16, 32):
        samples, factor = midpoint_samples(denominator)
        for t in map(D, range(16, 37, 4)):
            h, dh = normalized_density(t, samples, factor)
            h -= 1
            for j in (1, 2):
                term, dt = correction(t, j)
                h -= term
                dh -= dt
            term, dt = correction(t, 3)
            print(f"1/{denominator} {t}  {h / term:.14f}  {dh / dt:.14f}")


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 60
        main()
