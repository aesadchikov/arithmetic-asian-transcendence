"""Generate the study figures using the two-fixing example in check_tail.py."""

from decimal import Decimal, localcontext
from math import lgamma, log
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt

from check_tail import WEIGHT, correction, midpoint_samples, normalized_density


FIGURES = Path(__file__).resolve().parents[1] / "paper" / "figures"
NAVY = "#17446b"
TEAL = "#11776d"
RUST = "#a74b29"
INK = "#263b4b"
MUTED = "#536472"


def plot_tail():
    points = [Decimal(i) / 4 for i in range(32, 113)]
    densities = []
    residuals = [[], [], []]
    with localcontext() as context:
        context.prec = 60
        samples, factor = midpoint_samples(32)
        for t in points:
            h, _ = normalized_density(t, samples, factor)
            first, _ = correction(t, 1)
            second, _ = correction(t, 2)
            densities.append(float(h))
            residuals[0].append(float(abs(h - 1)))
            residuals[1].append(float(abs(h - 1 - first)))
            residuals[2].append(float(abs(h - 1 - first - second)))

    fig, axes = plt.subplots(1, 2, figsize=(7.1, 2.95), layout="constrained")
    left, right = axes
    t_values = list(map(float, points))
    left.plot(t_values, densities, color=NAVY, label=r"Quadrature $H(t)$")
    left.axhline(1, color=MUTED, linestyle="--", label="Last fixing only")
    left.set(title="Normalized density", xlabel=r"Log strike $t$", ylabel=r"$H(t)$")
    left.set_xlim(8, 24)
    left.legend()

    for order, (values, color, line) in enumerate(
        zip(residuals, (NAVY, TEAL, RUST), ("-", "--", "-."))
    ):
        right.semilogy(t_values, values, color=color, linestyle=line,
                       label=fr"$M={order}$")
    right.set(title="Error after truncation", xlabel=r"Log strike $t$",
              ylabel=r"Absolute error $|H(t)-H_M(t)|$")
    right.legend(title="Terms through order", loc="lower left")
    fig.savefig(FIGURES / "two-fixing-tail.pdf")
    plt.close(fig)


def plot_coefficient_growth():
    orders = range(5, 241)
    # The example has V=2, Gamma=1/2, and exp(-mu)=WEIGHT.
    growth = [(j * j / 4 + j * log(float(WEIGHT) / 2) - lgamma(j + 1))
              / lgamma(j + 1) for j in orders]
    fig, ax = plt.subplots(figsize=(6.1, 2.75), layout="constrained")
    ax.plot(orders, growth, color=NAVY, label=r"Asian coefficient $s_j$")
    for exponent, line in ((2, ":"), (5, "--"), (10, "-.")):
        ax.axhline(exponent, color=MUTED, linestyle=line, linewidth=1)
        ax.text(8, exponent + 0.14, fr"$(j!)^{{{exponent}}}$",
                color=INK, fontsize=9, va="bottom")
    ax.set(xlabel=r"Coefficient index $j$", ylabel=r"$\log(s_j)\,/\,\log(j!)$",
           title="Growth relative to factorial powers", xlim=(5, 240), ylim=(-1, 13))
    ax.legend(loc="lower right")
    fig.savefig(FIGURES / "coefficient-growth.pdf")
    plt.close(fig)


def main():
    plt.rcParams.update({
        "font.family": "STIXGeneral",
        "mathtext.fontset": "stix",
        "font.size": 11,
        "axes.titlesize": 12,
        "axes.titleweight": "bold",
        "axes.labelcolor": INK,
        "axes.edgecolor": "#a7b3bb",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "axes.grid.axis": "y",
        "grid.color": "#e0e6ea",
        "axes.axisbelow": True,
        "xtick.color": INK,
        "ytick.color": INK,
        "text.color": INK,
        "lines.linewidth": 1.8,
        "legend.frameon": False,
        "legend.fontsize": 9,
        "legend.title_fontsize": 9,
        "pdf.fonttype": 42,
    })
    FIGURES.mkdir(exist_ok=True)
    plot_tail()
    plot_coefficient_growth()


if __name__ == "__main__":
    main()
