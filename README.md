# OddPartTwoPowFact

[![CI](https://github.com/WenVil/odd-part-two-pow-fact/actions/workflows/ci.yml/badge.svg)](https://github.com/WenVil/odd-part-two-pow-fact/actions/workflows/ci.yml)

Lean 4 (`leanprover/lean4:v4.36.0`) formalization of Donald M. Davis, *"Some 2-adic Integers Related to the Odd Part of $2^e!$,"* *Journal of Integer Sequences*, Vol. 29 (2026), Article 26.3.1 ([preprint arXiv:2510.22078](https://arxiv.org/abs/2510.22078)), proving both 2-adic and modular congruence conjectures originating in [OEIS A359349](https://oeis.org/A359349) along with their supporting structure theorems.

Built following the [Palomar Registry](https://palomar-registry.org/) Challenge/Solution specification (`module` headers, `comparator.json`, and `formalization.yaml` v0.4).

## Mathematical Overview and Statement Alignment

Let $\operatorname{od}(n) = n / 2^{\nu_2(n)}$ (`oddPart n`), $\operatorname{odpr}(\ell, m) = \prod_{\ell \le j \le m,\, j \text{ odd}} j$ (`oddProd l m`), $h(m) = \operatorname{odpr}(2^{m-1}+1, 2^m - 1)$ (`blockOddProd m`), $(2^e - 1)!! = \operatorname{odpr}(1, 2^e - 1)$ (`oddDoubleFact e`), and $S_e = \{1 \le j < 2^e \mid j \text{ odd}\}$ (`oddResidues e`).

| Paper Result (JIS Vol. 29, `davis9.pdf`) | Comparator Target (`Challenge.lean` / `Solution.lean`) | Module | Summary |
| --- | --- | --- | --- |
| **Theorem 1** (OEIS A359349, conj. 1) | `OddPartTwoPowFact.thm1_unstable_stable` | `OddPartTwoPowFact.Section2` | Exists $K \in \mathbb{Z}_2$ such that $\operatorname{uns}(e, d) + K \equiv \operatorname{stab}(e+1, d) \pmod{2^d}$ for all $d < e$. |
| **Proposition 3** | `OddPartTwoPowFact.prop3_oddPart_factorial_pow_two` | `OddPartTwoPowFact.Basic` | For $e \ge 1$, $\operatorname{od}(2^e!) = \prod_{m=2}^{e} h(m)^{e + 1 - m}$. |
| **Theorem 4** (OEIS A359349, conj. 2) | `OddPartTwoPowFact.thm4_blockOddProd_mod_pow_two` | `OddPartTwoPowFact.Theorem4` | For $4 \le m$ and $m - 1 \le B \le 3m - 7$ with $d = (B + 4 - m)/2$, $h(m) \equiv \operatorname{odpr}(2^{m-1}+1, 2^{m-1}+2^d-1)^{2^{m-1-d}} \pmod{2^B}$. |
| **Cor. 8, Cor. 10 / Def. 11, Thm. 12, Thm. 14** | `OddPartTwoPowFact.thm14_explicit_K` | `OddPartTwoPowFact.Section2` | Explicit $z, w \in \mathbb{Z}_2$ realizing $\operatorname{od}(2^e!) \pmod{2^{e+1}}$ ($e \ge 2$), $((2^e-1)!! - 1)/2^e \pmod{2^{e-1}}$ ($e \ge 3$), $(\operatorname{od}(2^e!) - \operatorname{od}(2^{e-1}!))/2^e \equiv zw \pmod{2^{e-1}}$ ($e \ge 3$), and $K = -zw$. |
| **Theorem 16** | `OddPartTwoPowFact.thm16_shifted_oddProd_mod` | `OddPartTwoPowFact.Section3` | For $e \ge 2$ and $A \in \mathbb{Z}$, $\prod_{i \in S_e} (A \cdot 2^e + i) \equiv \prod_{i \in S_e} i \pmod{2^{3e-1}}$. |
| **Corollary 17** | `OddPartTwoPowFact.cor17_shifted_oddProd_pow_mod` | `OddPartTwoPowFact.Section3` | For $e \ge 2$, $j \ge 0$, and $A, B \in \mathbb{Z}$, $\prod_{i \in S_e} (A \cdot 2^e + i)^{2^j} \equiv \prod_{i \in S_e} (B \cdot 2^e + i)^{2^j} \pmod{2^{3e-1+j}}$. |

### Documented Divergences and Boundary Precision

1. **Arithmetic bit-window definitions**: `uns(e, d)` and `stab(k, d)` are defined directly by Euclidean right-shift and remainder modulo $2^d$ rather than string reversal of backward binary expansions.
2. **Theorem 4 sharp lower bound**: The paper states $2 \le m - 1 \le B \le 3m - 7$, which admits $(m, B) = (3, 2)$ ($d = 1$), where $h(3) = 35 \equiv 3 \not\equiv 5^2 \pmod{4}$. `Challenge.lean` uses the sharp bound `4 ≤ m`, under which all $m - 1 \le B \le 3m - 7$ hold and `(B + 4 - m) / 2` in `ℕ` equals $2 + \lfloor(B - m)/2\rfloor$.
3. **Theorem 14 sub-clause indices**: Corollary 8's $z$-congruence is stated for `2 ≤ e` (`z ≡ od(2^e!) [MOD 2^(e+1)]`, avoiding the `e = 1` mismatch `od(2^1!) = 1 ≢ 3 [MOD 4]`), and `w` / Theorem 12 are stated for `3 ≤ e` with explicit divisibility and ordering guarantees (`2^e ∣ oddDoubleFact e - 1`, `oddPart (2^(e-1))! ≤ oddPart (2^e)!`, and `2^e ∣ oddPart (2^e)! - oddPart (2^(e-1))!`).

## Proof Architecture

Rather than computing directly inside the Cauchy-sequence representation of `ℤ_[2]`, all modular congruences are proved in elementary integer arithmetic (`ℕ`, `ℤ`, `ZMod (2 ^ k)`) and lifted to `PadicInt 2` (`z`, `w`, `K = -(z * w)`) only at the final packaging layer (`OddPartTwoPowFact/Section2.lean`):

- [Challenge.lean](Challenge.lean): Self-contained 187-line auditable statement surface (imports Mathlib only; holds the 6 deliberate statement-surface `sorry`s required by Comparator).
- [OddPartTwoPowFact/Defs.lean](OddPartTwoPowFact/Defs.lean): Verbatim shared definitions (`oddPart`, `oddProd`, `blockOddProd`, `oddDoubleFact`, `oddResidues`, `uns`, `stab`).
- [OddPartTwoPowFact/Basic.lean](OddPartTwoPowFact/Basic.lean): Lemma 5 (`Finset.prod_bij`), Proposition 3, Lemma 6 (`Finset.prod_involution` mod `2^e`), and Proposition 9 (`oddProd_shift_mod_two_mul`).
- [OddPartTwoPowFact/Section2.lean](OddPartTwoPowFact/Section2.lean): Corollaries 7–8, division-free Corollary 10 / Definition 11, Cauchy-compatible `PadicInt 2` constructors `zConst` / `wConst`, Theorem 12, Theorem 14, and Theorem 1.
- [OddPartTwoPowFact/Section3.lean](OddPartTwoPowFact/Section3.lean): Division-free symmetrized sums `sigmaHat1` and `sigmaHat2` over `ℤ` (`Finset.erase` / `Finset.powersetCard`), Lemma 18, 4-to-1 quadratic-residue fibers (Lemmas 20–21, Proposition 22), Lemma 19, Theorem 16, and LTE squaring induction for Corollary 17.
- [OddPartTwoPowFact/Theorem4.lean](OddPartTwoPowFact/Theorem4.lean): Boundary reduction (`B = m - 1`) via Lemma 6 and dyadic interval-halving induction applying Corollary 17 for `m ≤ B ≤ 3 * m - 7`.
- [Solution.lean](Solution.lean): Zero-`sorry` implementation of the 6 theorems in [comparator.json](comparator.json).

## Local & CI Verification

Requirements: [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.36.0`, Python 3, and (for `lake comparator` sandboxing on Linux) `bubblewrap`.

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh   # Linux: runs lake comparator with NanoDa & con-ron
```

All six compared declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` or `sorryAx` outside [Challenge.lean](Challenge.lean). GitHub Actions (`.github/workflows/ci.yml`) validates metadata against `formalization.yaml` v0.4, runs source checks, executes `lake build` and axiom checks, and runs `lake comparator` on `ubuntu-latest`.

## Provenance & Licence

- **Author & Maintainer**: `WenVil` (human-directed three-stage formalization: Phase 1 manual statement design & audit of `Challenge.lean`; Phase 2A/2B modular proof construction in `OddPartTwoPowFact/*` assisted by Antigravity running `gemini-4-hydrogen-xhigh` under a Lean 4.36.0 compiler feedback loop; Phase 3 audit, CI, and Comparator verification).
- **Licence**: [MIT License](LICENSE).
