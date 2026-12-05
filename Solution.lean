module

public import OddPartTwoPowFact

@[expose] public section

/-!
# Complete Verification Solution

This module connects all six advertised theorems (`thm1_unstable_stable`,
`prop3_oddPart_factorial_pow_two`, `thm4_blockOddProd_mod_pow_two`,
`thm14_explicit_K`, `thm16_shifted_oddProd_mod`, and `cor17_shifted_oddProd_pow_mod`)
to their zero-`sorry` proofs in `OddPartTwoPowFact`.
-/

namespace OddPartTwoPowFact

open scoped BigOperators Nat

theorem thm1_unstable_stable :
    ∃ K : ℤ_[2], ∀ d e : ℕ, d < e →
      (uns e d : ZMod (2 ^ d)) + PadicInt.toZModPow d K =
        (stab (e + 1) d : ZMod (2 ^ d)) :=
  thm1_proof

theorem prop3_oddPart_factorial_pow_two (e : ℕ) (he : 1 ≤ e) :
    oddPart (2 ^ e)! = ∏ m ∈ Finset.Icc 2 e, (blockOddProd m) ^ (e + 1 - m) :=
  prop3_proof e he

theorem thm4_blockOddProd_mod_pow_two (m B : ℕ)
    (hm : 4 ≤ m) (hB₁ : m - 1 ≤ B) (hB₂ : B ≤ 3 * m - 7) :
    let d := (B + 4 - m) / 2
    blockOddProd m ≡
      (oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ d - 1)) ^ (2 ^ (m - 1 - d))
        [MOD 2 ^ B] :=
  thm4_proof m B hm hB₁ hB₂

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
          (stab (e + 1) d : ZMod (2 ^ d))) :=
  thm14_proof

theorem thm16_shifted_oddProd_mod (e : ℕ) (he : 2 ≤ e) (A : ℤ) :
    (∏ i ∈ oddResidues e, (A * (2 : ℤ) ^ e + (i : ℤ))) ≡
      (∏ i ∈ oddResidues e, (i : ℤ)) [ZMOD (2 : ℤ) ^ (3 * e - 1)] :=
  thm16_proof e he A

theorem cor17_shifted_oddProd_pow_mod (e j : ℕ) (he : 2 ≤ e) (A B : ℤ) :
    (∏ i ∈ oddResidues e, (A * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j)) ≡
      (∏ i ∈ oddResidues e, (B * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j))
        [ZMOD (2 : ℤ) ^ (3 * e - 1 + j)] :=
  cor17_proof e j he A B

end OddPartTwoPowFact
