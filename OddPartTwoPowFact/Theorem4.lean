module

public import OddPartTwoPowFact.Section3

@[expose] public section

/-!
# Theorem 4: Modular Reduction of `blockOddProd m` (Davis 2026)

This module proves **Theorem 4** (`thm4_proof`):
for `4 ≤ m` and `m - 1 ≤ B ≤ 3 * m - 7`, with `d = (B + 4 - m) / 2`,
`blockOddProd m ≡ (oddProd (2^(m-1) + 1) (2^(m-1) + 2^d - 1)) ^ (2^(m-1-d)) [MOD 2^B]`.
-/

namespace OddPartTwoPowFact

open scoped BigOperators Nat

private lemma oddProd_split_half (M e : ℕ) (hM : M % 2 = 0) (he : 1 ≤ e) :
    oddProd (M + 1) (M + 2 ^ (e + 1) - 1) =
      oddProd (M + 1) (M + 2 ^ e - 1) *
        oddProd (M + 2 ^ e + 1) (M + 2 ^ (e + 1) - 1) := by
  unfold oddProd
  have h2e : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
  have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel he, pow_succ']; omega
  have hpart :
      (Finset.Icc (M + 1) (M + 2 ^ (e + 1) - 1)).filter (fun j => j % 2 = 1) =
        (Finset.Icc (M + 1) (M + 2 ^ e - 1)).filter (fun j => j % 2 = 1) ∪
          (Finset.Icc (M + 2 ^ e + 1) (M + 2 ^ (e + 1) - 1)).filter (fun j => j % 2 = 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hj3⟩
      have hne : j ≠ M + 2 ^ e := by omega
      rcases (by omega : j ≤ M + 2 ^ e - 1 ∨ M + 2 ^ e + 1 ≤ j) with hL | hR
      · left; exact ⟨⟨hj1, hL⟩, hj3⟩
      · right; exact ⟨⟨hR, hj2⟩, hj3⟩
    · rintro (⟨⟨hj1, hj2⟩, hj3⟩ | ⟨⟨hj1, hj2⟩, hj3⟩) <;> exact ⟨⟨by omega, by omega⟩, hj3⟩
  have hdisj : Disjoint
      ((Finset.Icc (M + 1) (M + 2 ^ e - 1)).filter (fun j => j % 2 = 1))
      ((Finset.Icc (M + 2 ^ e + 1) (M + 2 ^ (e + 1) - 1)).filter (fun j => j % 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj1 hj2
    omega
  rw [hpart, Finset.prod_union hdisj]

private lemma oddProd_eq_prod_add_oddResidues (M e : ℕ) (hM : M % 2 = 0) (_he : 1 ≤ e) :
    oddProd (M + 1) (M + 2 ^ e - 1) = ∏ i ∈ oddResidues e, (M + i) := by
  unfold oddProd oddResidues
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
  refine Finset.prod_bij (fun j _ => j - M) ?hi ?hinj ?hsurj ?hh
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hb ⊢
    refine ⟨M + b, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    omega

private lemma thm4_boundary (m : ℕ) (hm : 4 ≤ m) :
    blockOddProd m ≡
      (oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ 1 - 1)) ^ (2 ^ (m - 1 - 1))
        [MOD 2 ^ (m - 1)] := by
  have hshift := oddProd_shift_mod_two_mul (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at hshift
  have hdbl := oddDoubleFact_mod_pow_two_succ (m - 1) (by omega)
  have hshift' : blockOddProd m ≡ oddDoubleFact (m - 1) [MOD 2 ^ (m - 1)] := by
    unfold blockOddProd
    exact hshift.of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hdbl' : oddDoubleFact (m - 1) ≡ 2 ^ (m - 1) + 1 [MOD 2 ^ (m - 1)] :=
    hdbl.of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hbase : 2 ^ (m - 1) + 1 ≡ 1 [MOD 2 ^ (m - 1)] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  have hlhs : blockOddProd m ≡ 1 [MOD 2 ^ (m - 1)] := (hshift'.trans hdbl').trans hbase
  have hrhs_base : oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ 1 - 1) = 2 ^ (m - 1) + 1 := by
    have heven : 2 ^ (m - 1) % 2 = 0 := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ m - 1), pow_succ']; omega
    rw [show 2 ^ (m - 1) + 2 ^ 1 - 1 = 2 ^ (m - 1) + 2 ^ 1 - 1 from rfl,
      oddProd_eq_prod_add_oddResidues (2 ^ (m - 1)) 1 heven (by decide)]
    have h1 : oddResidues 1 = {1} := by decide
    rw [h1, Finset.prod_singleton]
  have hrhs : (oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ 1 - 1)) ^ (2 ^ (m - 1 - 1)) ≡
      1 [MOD 2 ^ (m - 1)] := by
    rw [hrhs_base]
    simpa [one_pow] using hbase.pow (2 ^ (m - 1 - 1))
  exact hlhs.trans hrhs.symm

/-- **Theorem 4** (Davis 2026):
For `4 ≤ m` and `m - 1 ≤ B ≤ 3 * m - 7`, with `d = (B + 4 - m) / 2`,
`blockOddProd m ≡ (oddProd (2^(m-1) + 1) (2^(m-1) + 2^d - 1)) ^ (2^(m-1-d)) [MOD 2^B]`. -/
theorem thm4_proof (m B : ℕ)
    (hm : 4 ≤ m) (hB₁ : m - 1 ≤ B) (hB₂ : B ≤ 3 * m - 7) :
    let d := (B + 4 - m) / 2
    blockOddProd m ≡
      (oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ d - 1)) ^ (2 ^ (m - 1 - d))
        [MOD 2 ^ B] := by
  intro d
  rcases eq_or_lt_of_le hB₁ with rfl | hBm
  · have hd1 : d = 1 := by omega
    rw [hd1]
    exact thm4_boundary m hm
  · have hd2 : 2 ≤ d := by omega
    have hdm2 : d ≤ m - 2 := by omega
    have hBd : B ≤ 2 * d + m - 3 := by omega
    have hstep : ∀ t : ℕ, t ≤ m - 1 - d →
        blockOddProd m ≡
          (oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ (m - 1 - t) - 1)) ^ (2 ^ t)
            [MOD 2 ^ B] := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.sub_zero, pow_zero, pow_one]
        have hsum : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
          rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hsum]
        unfold blockOddProd
        exact Nat.ModEq.rfl
      | succ t ih =>
        intro ht
        have iht := ih (by omega)
        set e := m - 2 - t
        have he2 : 2 ≤ e := by omega
        have he_succ : m - 1 - t = e + 1 := by omega
        have he_next : m - 1 - (t + 1) = e := by omega
        have hB_bound : B ≤ 3 * e - 1 + t := by omega
        have heven_m1 : 2 ^ (m - 1) % 2 = 0 := by
          rw [← Nat.sub_add_cancel (by omega : 1 ≤ m - 1), pow_succ']; omega
        have hsplit := oddProd_split_half (2 ^ (m - 1)) e heven_m1 (by omega)
        let L := oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ e - 1)
        let R := oddProd (2 ^ (m - 1) + 2 ^ e + 1) (2 ^ (m - 1) + 2 ^ (e + 1) - 1)
        have hL_eq : (L : ℤ) =
            ∏ i ∈ oddResidues e, ((2 ^ (t + 1) : ℤ) * (2 : ℤ) ^ e + (i : ℤ)) := by
          have hL_nat := oddProd_eq_prod_add_oddResidues (2 ^ (m - 1)) e heven_m1 (by omega)
          have hcast := congrArg (Nat.cast : ℕ → ℤ) hL_nat
          push_cast at hcast
          rw [hcast]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hpow : (2 : ℤ) ^ (t + 1) * (2 : ℤ) ^ e = (2 : ℤ) ^ (m - 1) := by
            rw [← pow_add, show t + 1 + e = m - 1 by omega]
          rw [hpow]
        have heven_me : (2 ^ (m - 1) + 2 ^ e) % 2 = 0 := by
          have : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']; omega
          omega
        have hR_eq : (R : ℤ) =
            ∏ i ∈ oddResidues e, (((2 ^ (t + 1) : ℤ) + 1) * (2 : ℤ) ^ e + (i : ℤ)) := by
          have h2e : 2 ^ (m - 1) + 2 ^ (e + 1) - 1 = (2 ^ (m - 1) + 2 ^ e) + 2 ^ e - 1 := by
            have : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
            omega
          have hR_nat : R = oddProd ((2 ^ (m - 1) + 2 ^ e) + 1) ((2 ^ (m - 1) + 2 ^ e) + 2 ^ e - 1) := by
            dsimp only [R]; rw [h2e]
          rw [hR_nat, oddProd_eq_prod_add_oddResidues (2 ^ (m - 1) + 2 ^ e) e heven_me (by omega)]
          push_cast
          refine Finset.prod_congr rfl fun i _ => ?_
          have hpow : ((2 : ℤ) ^ (t + 1) + 1) * (2 : ℤ) ^ e = (2 : ℤ) ^ (m - 1) + (2 : ℤ) ^ e := by
            have hpow' : (2 : ℤ) ^ (t + 1) * (2 : ℤ) ^ e = (2 : ℤ) ^ (m - 1) := by
              rw [← pow_add, show t + 1 + e = m - 1 by omega]
            calc ((2 : ℤ) ^ (t + 1) + 1) * (2 : ℤ) ^ e
                = (2 : ℤ) ^ (t + 1) * (2 : ℤ) ^ e + (2 : ℤ) ^ e := by ring
              _ = (2 : ℤ) ^ (m - 1) + (2 : ℤ) ^ e := by rw [hpow']
          rw [hpow, add_assoc]
        have hcor := cor17_proof e t he2 ((2 ^ (t + 1) : ℤ) + 1) (2 ^ (t + 1) : ℤ)
        rw [Finset.prod_pow, Finset.prod_pow, ← hR_eq, ← hL_eq] at hcor
        have hcor_nat : R ^ (2 ^ t) ≡ L ^ (2 ^ t) [MOD 2 ^ B] := by
          have hdiv : ((2 : ℤ) ^ B) ∣ (2 : ℤ) ^ (3 * e - 1 + t) := pow_dvd_pow (2 : ℤ) hB_bound
          have hcor' : ((R ^ (2 ^ t) : ℕ) : ℤ) ≡ ((L ^ (2 ^ t) : ℕ) : ℤ) [ZMOD ((2 ^ B : ℕ) : ℤ)] := by
            push_cast
            exact hcor.of_dvd (by simpa [Int.cast_pow] using hdiv)
          exact Int.natCast_modEq_iff.mp hcor'
        rw [he_succ] at iht
        rw [he_next]
        have hstep_mod :
            (oddProd (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ (e + 1) - 1)) ^ (2 ^ t) ≡
              L ^ (2 ^ (t + 1)) [MOD 2 ^ B] := by
          rw [hsplit, mul_pow]
          have hmul := (Nat.ModEq.refl (L ^ (2 ^ t))).mul hcor_nat
          simpa [← pow_add, show 2 ^ t + 2 ^ t = 2 ^ (t + 1) by rw [pow_succ, mul_two]] using hmul
        exact iht.trans hstep_mod
    have hfinal := hstep (m - 1 - d) le_rfl
    rw [show m - 1 - (m - 1 - d) = d by omega] at hfinal
    exact hfinal

end OddPartTwoPowFact
