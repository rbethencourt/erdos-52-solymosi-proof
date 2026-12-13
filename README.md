# Erdős Problem #52 (`sumProductExponentReal`): Solymosi's (2009) `4/3` Sum-Product Lower Bound in Lean 4

A complete, self-contained, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib) formalization of József Solymosi's (2009) elementary multiplicative-energy proof of the `4/3` sum-product bound over `ℝ`, establishing the lower bound `4 / 3 ≤ Erdos52.sumProductExponentReal` (together with the trivial quadratic upper bound `Erdos52.sumProductExponentReal ≤ 2`) for optimization constant `"84b"` in `FormalConjectures/ErdosProblems/52.lean`.

## Main Proved Theorems

All five theorems declared in `Challenge.lean` and listed in `comparator.json` are proved in `Solution.lean` (`Erdos52/Solymosi.lean` and `Erdos52/Exponent.lean`) using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, and zero `native_decide`:

1. **`Erdos52.solymosi_sum_product_pos`** (`Erdos52/Solymosi.lean`):
   For every finite nonempty positive set $B \subset (0, \infty)$,
   $$|B|^4 \le 8 (\lfloor \log_2 |B| \rfloor + 1) \cdot |B \cdot B| \cdot |B + B|^2.$$
2. **`Erdos52.solymosi_sum_product_explicit`** (`Erdos52/Solymosi.lean`):
   For every finite nonempty set $A \subset \mathbb{R}$,
   $$|A|^4 \le 648 (\lfloor \log_2 |A| \rfloor + 1) \cdot (\max(|A + A|, |A \cdot A|))^3.$$
3. **`Erdos52.solymosi_sum_product_exponent`** (`Erdos52/Exponent.lean`):
   For every $\varepsilon > 0$, there exists $C > 0$ such that for every finite nonempty $A \subset \mathbb{R}$,
   $$\max(|A + A|, |A \cdot A|) \ge C \cdot |A|^{4/3 - \varepsilon}.$$
4. **`Erdos52.solymosi_lower_bound`** (`Erdos52/Exponent.lean`):
   $$\frac{4}{3} \le \mathrm{Erdos52.sumProductExponentReal}.$$
5. **`Erdos52.sumProductExponentReal_le_two`** (`Erdos52/Exponent.lean`):
   $$\mathrm{Erdos52.sumProductExponentReal} \le 2.$$

## Proof Overview

Solymosi's 2009 proof requires no Szemerédi–Trotter incidence theorem:
1. **Cauchy–Schwarz & Ratio Energy**: For $B \subset (0, \infty)$, $|B|^4 \le |B \cdot B| \cdot E^\times(B)$, where the multiplicative energy $E^\times(B) = \sum_{s \in B/B} |L_s|^2$ counts points on origin rays $L_s = \{(x, y) \in B \times B \mid y = sx\}$.
2. **Dyadic Pigeonholing**: Partitioning the slopes $s \in B/B$ into $\lfloor \log_2 |B| \rfloor + 1$ dyadic buckets $2^j \le |L_s| < 2^{j+1}$ extracts a single bucket $D$ with $E^\times(B) \le 4 (\lfloor \log_2 |B| \rfloor + 1) |D| (2^j)^2$.
3. **2D Slope-Sector Disjointness**: Sorting $D = \{s_0 < s_1 < \dots < s_{m-1}\}$ via `Finset.orderEmbOfFin`, the pairwise vector sumsets $P_i = L_{s_i} + L_{s_{i+1}} \subseteq (B + B) \times (B + B)$ have size $|L_{s_i}| \cdot |L_{s_{i+1}}| \ge (2^j)^2$ (by linear independence of distinct rays) and are pairwise disjoint (each $(u, v) \in P_i$ satisfies $u > 0$ and $s_i u < v < s_{i+1} u$), giving $|D| (2^j)^2 \le 2 |B + B|^2$.
4. **Sign Reduction & Asymptotics**: Reducing arbitrary finite nonempty $A \subset \mathbb{R}$ to a positive subset of size $\ge |A|/3$ and applying $\ln(n^{3\varepsilon}) \le n^{3\varepsilon}$ yields `4 / 3 ≤ sumProductExponentReal`, while $|A+A|, |AA| \le |A|^2$ yields `BddAbove` and `sumProductExponentReal ≤ 2`.

## Verification

```bash
lake build
```

Verified with Lean `v4.35.0-rc2` (`lean-toolchain`). All five theorems in `comparator.json` depend solely on `[propext, Classical.choice, Quot.sound]`.

## Context

- Integer conjecture `Erdos52.erdos_52` remains open (`$250` prize).
- Over $\mathbb{R}$, the standing lower-bound record is $4/3 + 10/4407$ (Cushman, Dec 2025, arXiv:2512.13849), improving on Bloom (2025, $4/3 + 2/951$) and Rudnev–Stevens (2022, $4/3 + 2/1167$), while the real sum-product conjecture `sumProductExponentReal = 2` was disproved in May 2026 by Bloom, Sawin, Schildkraut, and Zhelezov (arXiv:2605.28781), proving `sumProductExponentReal ≤ 2 - c < 2`.
