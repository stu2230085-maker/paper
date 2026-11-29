# Equitable Orientations of Arbitrary Uniform Hypergraphs

Positive resolution of **Problem 7** of Caro, West, and Yuster (*Electronic Journal of Combinatorics* **18** (2011), #P121), showing that $f(p, r, n)$ is always bounded independently of $n$ for every $r \ge 2$, $1 \le p \le r-1$, and every finite $r$-uniform multihypergraph.

## Overview

- **Theorem 1 (Positive Resolution of Problem 7):** Direct simplex iterated rounding with threshold $K = 2\binom{r}{p}$ gives $|d_S(U) - d_H(U)/\binom{r}{p}| < 2\binom{r}{p} - 1$ and $f(p, r, n) \le 4\binom{r}{p} - 3$ for all finite $r$-uniform multihypergraphs and all $n$.
- **Theorem 2 (Sequential Position-Peeling & Polynomial-Time Algorithm):** Peeling positions $m = r, \dots, 2$ with threshold $K_{\mathrm{peel}} = 2\binom{r-2}{p-1}$ reduces the error to $(2\binom{r-2}{p-1}-1)\Sigma(S) \le (2\binom{r-2}{p-1}-1)H_{r-1}$ and runs in $\operatorname{poly}(|E|, \binom{r}{p})$ arithmetic time, giving $f(p, r, n) \le \lceil 2(2\binom{r-2}{p-1}-1)\Sigma_{\max}(p,r)\rceil - 1 = O(\binom{r-2}{p-1}\log r)$.
- **Theorem 3 (Simultaneous, Ordered, and Weighted Extensions):** Simultaneous balance for all $p \in [r-1]$ ($m_p \le 2^{r+2}-11$ directly; $\lceil 2(2^{r-1}-1)H_{r-1}\rceil - 1$ via peeling), ordered $p$-tuples ($m_p^{\mathrm{ord}} \le 4\frac{r!}{(r-p)!} - 3$), and arbitrary rational target weights.
- **Theorem 4 (Vertex-Position Discrepancy Identity & Complete $q$-adic Obstructions):** For $1 < p < r-1$, infinitely many $n \ge r$ satisfy $\binom{r}{p} \mid \binom{n-p}{r-p}$ while $r \nmid \binom{n-1}{r-1}$ (forcing $f_p(K_n^{(r)}) \ge 2$) if and only if $\gcd(r, p) > 1$. Includes exact small values $f_2(K_6^{(4)}) = 2$, $f_2(K_7^{(4)}) = f_2(K_8^{(4)}) = f_2(K_9^{(4)}) = 1$, $f_2(K_6^{(5)}) = 1$, $f_2(K_7^{(5)}) = 0$, $f_2(2K_6^{(4)}) = 0$, and $f_2(3K_6^{(4)}) = 2$.

## Directory Structure

- `paper/main.tex` / `paper/main.pdf`: Full mathematical manuscript with complete proofs, TikZ diagram, comparison tables, and bibliography.
- `scripts/verify_all.py`: Exact rational arithmetic (`fractions.Fraction`) verification of Theorems 1–4, algorithms, exhaustive $\Sigma(S) \le H_{r-1}$ checks, $q$-adic constructions, and explicit orientation certificates.
- `lean/`: Standalone Lean 4 formalization (`EquitableOrientations.lean`, pure Lean 4.36.0 core with zero external dependencies, zero `sorry`s, and zero custom axioms) covering the linear-algebraic nullspace kernel, double-counting inequalities, simplex iterated rounding step and termination, strict deviation-to-imbalance lemma, binomial telescoping identity, $K_6^{(4)}$ parity obstruction, and kernel-checked orientation certificates.

## Verification

1. **Formal verification (Lean 4):**
   ```bash
   cd lean && lake build
   ```
2. **Computational exact-rational verification (Python 3):**
   ```bash
   python3 scripts/verify_all.py
   ```
3. **Manuscript compilation (LaTeX):**
   ```bash
   cd paper && pdflatex main.tex && pdflatex main.tex
   ```
