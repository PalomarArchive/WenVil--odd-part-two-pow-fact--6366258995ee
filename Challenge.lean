module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Odd Part of `2^e!` and Related 2-adic Integers

Formal statement surface for Donald M. Davis,
*"Some 2-adic Integers Related to the Odd Part of $2^e!$*,"
*Journal of Integer Sequences*, Vol. 29 (2026), Article 26.3.1
(`arXiv:2510.22078`).

Theorem, Proposition, Corollary, and Definition numbers below follow the
published JIS Vol. 29 article (`davis9.pdf`).
-/

namespace OddPartTwoPowFact

open scoped BigOperators Nat

/--
Odd part $\operatorname{od}(n) = n / 2^{\nu_2(n)}$ of a natural number $n$
(Davis 2026, Section 1, p. 1).
Implemented using Mathlib's `ordCompl[2] n`. In particular,
`oddPart (2 ^ e)! = (2 ^ e)! / 2 ^ (2 ^ e - 1)`.
-/
def oddPart (n : ℕ) : ℕ :=
  ordCompl[2] n

/--
Product $\operatorname{odpr}(\ell, m)$ of all odd natural numbers $j$ with
$\ell \le j \le m$ (Davis 2026, Section 1, p. 3).
-/
def oddProd (l m : ℕ) : ℕ :=
  ∏ j ∈ (Finset.Icc l m).filter (fun j => j % 2 = 1), j

/--
Dyadic-block odd product $h(m) = \operatorname{odpr}(2^{m-1} + 1, 2^m - 1)$
(Davis 2026, Equation (2), p. 3).
-/
def blockOddProd (m : ℕ) : ℕ :=
  oddProd (2 ^ (m - 1) + 1) (2 ^ m - 1)

/--
Odd double factorial $(2^e - 1)!! = \operatorname{odpr}(1, 2^e - 1)$
(Davis 2026, Section 2, p. 5).
-/
def oddDoubleFact (e : ℕ) : ℕ :=
  oddProd 1 (2 ^ e - 1)

/--
Finset $S_e = \{j \in \mathbb{N} \mid j \text{ odd and } 1 \le j < 2^e\}$
of odd positive residues less than $2^e$ (Davis 2026, Lemma 5, p. 4).
-/
def oddResidues (e : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ e)).filter (fun j => j % 2 = 1)

/--
The integer $\operatorname{uns}(e, d)$ formed by the first $d$ unstable bits
(bit positions $e + 1$ through $e + d$) of $\operatorname{od}(2^e!)$, defined
arithmetically by right-shifting by $e + 1$ bits and reducing modulo $2^d$
(Davis 2026, Section 1, pp. 2–3).
-/
def uns (e d : ℕ) : ℕ :=
  (oddPart (2 ^ e)! / 2 ^ (e + 1)) % 2 ^ d

/--
The integer $\operatorname{stab}(k, d)$ formed by $d$ bits starting at bit
position $k$ of $\operatorname{od}(2^{k + d - 1}!)$. For $k = e + 1$,
$\operatorname{stab}(e + 1, d)$ captures the last $d$ stable bits (positions
$e + 1$ through $e + d$) of $\operatorname{od}(2^{e + d}!)$
(Davis 2026, Section 1, pp. 2–3).
-/
def stab (k d : ℕ) : ℕ :=
  (oddPart (2 ^ (k + d - 1))! / 2 ^ k) % 2 ^ d

/--
**Davis (2026), Theorem 1** (first conjecture of OEIS A359349).

There exists a 2-adic integer $K \in \mathbb{Z}_2$ such that for all $d, e$
with $e > d$,
$\operatorname{uns}(e, d) + K \equiv \operatorname{stab}(e + 1, d) \pmod{2^d}$,
expressed via the canonical projection `PadicInt.toZModPow d : ℤ_[2] →+* ZMod (2 ^ d)`.
-/
theorem thm1_unstable_stable :
    ∃ K : ℤ_[2], ∀ d e : ℕ, d < e →
      (uns e d : ZMod (2 ^ d)) + PadicInt.toZModPow d K =
        (stab (e + 1) d : ZMod (2 ^ d)) := by
  sorry

/--
**Davis (2026), Proposition 3.**

For every $e \ge 1$, the odd part of $2^e!$ factors into powers of the dyadic
block products $h(m)$:
$\operatorname{od}(2^e!) = \prod_{m=2}^{e} h(m)^{e + 1 - m}$.
-/
theorem prop3_oddPart_factorial_pow_two (e : ℕ) (he : 1 ≤ e) :
    oddPart (2 ^ e)! = ∏ m ∈ Finset.Icc 2 e, (blockOddProd m) ^ (e + 1 - m) := by
  sorry

/--
**Davis (2026), Theorem 4** (second conjecture of OEIS A359349).

If $4 \le m$ and $m - 1 \le B \le 3m - 7$, with
$d = (B + 4 - m) / 2 = 2 + \lfloor (B - m) / 2 \rfloor$, then
$h(m) \equiv \operatorname{odpr}(2^{m-1} + 1, 2^{m-1} + 2^d - 1)^{2^{m-1-d}} \pmod{2^B}$.

*Boundary note*: The paper writes $2 \le m - 1 \le B \le 3m - 7$, which
admits $(m, B) = (3, 2)$ with $d = 1$, where $h(3) = 35 \equiv 3 \not\equiv 5^2 \pmod{4}$.
We require the sharp bound $4 \le m$, under which all $m - 1 \le B \le 3m - 7$ hold
and `(B + 4 - m) / 2` in `ℕ` matches $2 + \lfloor (B - m) / 2 \rfloor$.
-/
theorem thm4_blockOddProd_mod_pow_two (m B : ℕ)
    (hm : 4 ≤ m) (hB₁ : m - 1 ≤ B) (hB₂ : B ≤ 3 * m - 7) :
    let d := (B + 4 - m) / 2
    blockOddProd m ≡
      (oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ d - 1)) ^ (2 ^ (m - 1 - d))
        [MOD 2 ^ B] := by
  sorry

/--
**Davis (2026), Corollary 8, Corollary 10 / Definition 11, Theorem 12, and Theorem 14.**

There exist 2-adic integers $z, w \in \mathbb{Z}_2$ such that:
1. *(Corollary 8, corrected at $e = 2$)*: for all $e \ge 2$,
   $z \equiv \operatorname{od}(2^e!) \pmod{2^{e+1}}$ (equivalently
   $z \equiv \operatorname{od}(2^{e-1}!) \pmod{2^e}$ for all $e \ge 3$);
2. *(Corollary 10 / Definition 11)*: for all $e \ge 3$,
   $w \equiv ((2^e - 1)!! - 1) / 2^e \pmod{2^{e-1}}$;
3. *(Theorem 12)*: for all $e \ge 3$,
   $(\operatorname{od}(2^e!) - \operatorname{od}(2^{e-1}!)) / 2^e \equiv z w \pmod{2^{e-1}}$;
4. *(Theorem 14)*: the 2-adic constant $K = -z w$ satisfies the Theorem 1
   relation $\operatorname{uns}(e, d) + (-z w) \equiv \operatorname{stab}(e + 1, d) \pmod{2^d}$
   for all $d < e$.
-/
theorem thm14_explicit_K :
    ∃ z w : ℤ_[2],
      (∀ e : ℕ, 2 ≤ e →
        PadicInt.toZModPow (e + 1) z = (oddPart (2 ^ e)! : ZMod (2 ^ (e + 1)))) ∧
      (∀ e : ℕ, 3 ≤ e →
        1 ≤ oddDoubleFact e ∧
        2 ^ e ∣ oddDoubleFact e - 1 ∧
        PadicInt.toZModPow (e - 1) w =
          (((oddDoubleFact e - 1) / 2 ^ e : ℕ) : ZMod (2 ^ (e - 1)))) ∧
      (∀ e : ℕ, 3 ≤ e →
        oddPart (2 ^ (e - 1))! ≤ oddPart (2 ^ e)! ∧
        2 ^ e ∣ oddPart (2 ^ e)! - oddPart (2 ^ (e - 1))! ∧
        (((oddPart (2 ^ e)! - oddPart (2 ^ (e - 1))!) / 2 ^ e : ℕ) : ZMod (2 ^ (e - 1))) =
          PadicInt.toZModPow (e - 1) (z * w)) ∧
      (∀ d e : ℕ, d < e →
        (uns e d : ZMod (2 ^ d)) + PadicInt.toZModPow d (-(z * w)) =
          (stab (e + 1) d : ZMod (2 ^ d))) := by
  sorry

/--
**Davis (2026), Theorem 16.**

For any integer $A$ and $e \ge 2$, shifting each odd residue $i \in S_e$ by
$A \cdot 2^e$ preserves the product modulo $2^{3e - 1}$:
$\prod_{i \in S_e} (A \cdot 2^e + i) \equiv \prod_{i \in S_e} i \pmod{2^{3e - 1}}$.
-/
theorem thm16_shifted_oddProd_mod (e : ℕ) (he : 2 ≤ e) (A : ℤ) :
    (∏ i ∈ oddResidues e, (A * (2 : ℤ) ^ e + (i : ℤ))) ≡
      (∏ i ∈ oddResidues e, (i : ℤ)) [ZMOD (2 : ℤ) ^ (3 * e - 1)] := by
  sorry

/--
**Davis (2026), Corollary 17.**

For any integers $A, B$ and natural numbers $j, e$ with $e \ge 2$,
$\prod_{i \in S_e} (A \cdot 2^e + i)^{2^j} \equiv \prod_{i \in S_e} (B \cdot 2^e + i)^{2^j} \pmod{2^{3e - 1 + j}}$.
-/
theorem cor17_shifted_oddProd_pow_mod (e j : ℕ) (he : 2 ≤ e) (A B : ℤ) :
    (∏ i ∈ oddResidues e, (A * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j)) ≡
      (∏ i ∈ oddResidues e, (B * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j))
        [ZMOD (2 : ℤ) ^ (3 * e - 1 + j)] := by
  sorry

end OddPartTwoPowFact
