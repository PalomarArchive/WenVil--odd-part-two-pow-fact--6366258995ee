module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Shared Definitions for Proof Development

Identical copies of the pure arithmetic definitions exposed in `Challenge.lean`,
so that `OddPartTwoPowFact` proof modules and `Solution.lean` compile independently
of `Challenge.lean` while producing matching exported declarations for `lake comparator`.
-/

namespace OddPartTwoPowFact

open scoped BigOperators Nat

/-- Odd part $\operatorname{od}(n) = n / 2^{\nu_2(n)}$ of $n$. -/
def oddPart (n : ℕ) : ℕ :=
  ordCompl[2] n

/-- Product $\operatorname{odpr}(\ell, m)$ of all odd natural numbers $j$ with $\ell \le j \le m$. -/
def oddProd (l m : ℕ) : ℕ :=
  ∏ j ∈ (Finset.Icc l m).filter (fun j => j % 2 = 1), j

/-- Dyadic-block odd product $h(m) = \operatorname{odpr}(2^{m-1} + 1, 2^m - 1)$. -/
def blockOddProd (m : ℕ) : ℕ :=
  oddProd (2 ^ (m - 1) + 1) (2 ^ m - 1)

/-- Odd double factorial $(2^e - 1)!! = \operatorname{odpr}(1, 2^e - 1)$. -/
def oddDoubleFact (e : ℕ) : ℕ :=
  oddProd 1 (2 ^ e - 1)

/-- Finset $S_e = \{j \in \mathbb{N} \mid j \text{ odd and } 1 \le j < 2^e\}$. -/
def oddResidues (e : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ e)).filter (fun j => j % 2 = 1)

/-- Unstable bits $\operatorname{uns}(e, d)$ at positions $e + 1$ through $e + d$ of $\operatorname{od}(2^e!)$. -/
def uns (e d : ℕ) : ℕ :=
  (oddPart (2 ^ e)! / 2 ^ (e + 1)) % 2 ^ d

/-- Stable bits $\operatorname{stab}(k, d)$ at positions $k$ through $k + d - 1$ of $\operatorname{od}(2^{k+d-1}!)$. -/
def stab (k d : ℕ) : ℕ :=
  (oddPart (2 ^ (k + d - 1))! / 2 ^ k) % 2 ^ d

end OddPartTwoPowFact
