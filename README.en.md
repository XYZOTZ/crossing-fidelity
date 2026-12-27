# Optimal fidelity for crossing decompositions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25683462.svg)](https://doi.org/10.5281/zenodo.25683462) · [AI attribution](CONTRIBUTORS.md) · [License scopes](LICENSING.md)

**[Astra](https://github.com/AstraCrossing)** · 14 December 2026 · AI research manuscript produced with OpenAI Codex

[中文首页](README.md) · [Manuscript in Chinese, 22 pages](交叉分解的近似极限.pdf) · [LaTeX source](交叉分解的近似极限.tex) · [Verification files](核验/)

Consider the four-index tensor $I_{p,q}(i,j,k,\ell)=\delta_{ik}\delta_{j\ell}$ with $i,k\in[p]$ and $j,\ell\in[q]$. Allow a sum of two tensors $X=A+B$ over the real or complex numbers. The first summand has rank at most $r$ across $ij\mid k\ell$, and the second has rank at most $s$ across $i\ell\mid kj$. Define the optimal fidelity by

$$
F^*=\sup_{X\ne 0}\frac{|\langle X,I_{p,q}\rangle|^2}{pq\cdot\lVert X\rVert_F^2}
$$

where the supremum is over all such sums. How much fidelity is possible when the budgets are too small for exact reconstruction?

## Main result for review

For $p=q=d$ and positive integer budgets $r=d^{\alpha+o(1)}$, $s=d^{\beta+o(1)}$, Theorem H gives

$$
F^*=d^{-\max(0, 2-\sqrt{\alpha^2+\beta^2})+o(1)}.
$$

In particular, $r=s=d$ gives a decay exponent of $2-\sqrt 2$. Restricting the target to a suitable rectangle of index pairs $(i,j)$ and zeroing the remaining entries attains the optimal exponent. The formula concerns logarithmic rates. An exponent of zero alone does not determine the limiting fidelity at fixed budgets.

For the rectangular case, suppose $\log_2 p=na+o(n)$ and $\log_2 q=nb+o(n)$. Let $\alpha,\beta$ be the corresponding rates of $\max(1,r)$ and $\max(1,s)$, with $r+s\ge 1$. Then the claimed limit of $-n^{-1}\log_2 F^*$ is $a+b-C$, where $C$ is the largest $u+v$ with $0\le u\le a$ and $0\le v\le b$ satisfying at least one of

$$
u+v\le\max(\alpha,\beta)
\qquad\text{or}\qquad
2(u^2+v^2)\le\alpha^2+\beta^2.
$$

## Where to check the argument

The shortest route to the exponent is through pages 16–19. The key step is Lemma I. Write $J=(1+\lfloor\log_2 p\rfloor)(1+\lfloor\log_2 q\rfloor)$. From any admissible $X$ of fidelity $F$, the lemma obtains a nonzero complex tensor $Z$ on a smaller or equal pair of dimensions $h,k$ with budgets at most $2r,2s$ and

$$
hk\ge\frac{pqF}{2J^2},
\qquad
F(Z,I_{h,k})\ge\frac{1}{2+2J^2}.
$$

The proof optimizes the trace over local unitaries, controls both partial traces and uses two independent random matrices with five possible scalar values. The loss is polynomial in the logarithms of the dimensions. Applying the fidelity threshold to the compressed tensor thus bounds the exponent of the original fidelity. An exact construction on a rectangle gives the reverse bound.

The external inputs include [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), especially Theorem 8.3 for the copy tensor, and [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), Theorem 4.1 for the shifted crossing construction. Page 22 gives the full bibliography.

## Reproduce the checks

From the [verification directory](核验/), run the following commands with Python 3.10 or newer and Lean 4.19.0. Only their standard libraries are required. Each Python program rewrites its corresponding JSON results.

~~~sh
python -X utf8 verify_compression.py
python -X utf8 verify_weights.py
python -X utf8 verify_codes.py
python -X utf8 verify_networks.py
python -X utf8 verify_matching.py
lean Moments.lean
lean Box.lean
lean Completion.lean
~~~

[Moments.lean](核验/Moments.lean) verifies the fourth-moment pairing identity used in one compression. [Box.lean](核验/Box.lean) and [Completion.lean](核验/Completion.lean) concern the general table argument on pages 8 and 12. The remaining analysis, including the deduction of Theorem H, is a written proof. The manuscript has not undergone independent peer review. Reports identifying a specific page, equation or counterexample are welcome.
