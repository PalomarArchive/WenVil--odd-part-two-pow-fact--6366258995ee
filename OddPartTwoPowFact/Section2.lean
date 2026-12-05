module

public import OddPartTwoPowFact.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 2: Construction of `z`, `w`, and `K = -zw` (Davis 2026, Corollaries 7–10, Definition 11, Theorems 12, 14, 1)

This module proves:
1. **Corollary 7** (`cor7_oddPart_factorial_mod`) and strengthened Corollary 8 (`oddPart_factorial_two_pow_mod_succ`).
2. **Corollary 10** (`cor10_wRatio_mod`): division-free proof that
   `wRatio e ≡ wRatio (e + 1) [MOD 2 ^ (e - 1)]` for `3 ≤ e`.
3. Packaging `zConst` and `wConst` in `ℤ_[2]` via `PadicInt.ofIntSeq` and `PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub`.
4. **Theorem 12** (`thm12_step_diff`): modular formula for `(od(2^e!) - od(2^(e-1)!)) / 2^e`.
5. **Theorem 14** (`thm14_explicit_K`) and **Theorem 1** (`thm1_unstable_stable`).
-/

namespace OddPartTwoPowFact

open scoped BigOperators Nat

/-! ### Corollary 7, Corollary 8, and construction of `z` -/

theorem cor7_oddPart_factorial_mod (e : ℕ) (he : 3 ≤ e) :
    oddPart (2 ^ (e - 1))! ≡ oddPart (2 ^ e)! [MOD 2 ^ e] := by
  rw [oddPart_factorial_two_pow_succ e (by omega)]
  have h6 : oddDoubleFact e ≡ 2 ^ e + 1 [MOD 2 ^ (e + 1)] :=
    oddDoubleFact_mod_pow_two_succ e he
  have h6e : oddDoubleFact e ≡ 2 ^ e + 1 [MOD 2 ^ e] :=
    h6.of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have h1 : 2 ^ e + 1 ≡ 1 [MOD 2 ^ e] := by
    simp only [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  have hd : oddDoubleFact e ≡ 1 [MOD 2 ^ e] := h6e.trans h1
  simpa [mul_one] using (Nat.ModEq.mul_left (oddPart (2 ^ (e - 1))!) hd).symm

lemma oddPart_factorial_two_pow_mod_succ (e : ℕ) (he : 2 ≤ e) :
    oddPart (2 ^ e)! ≡ oddPart (2 ^ (e + 1))! [MOD 2 ^ (e + 1)] := by
  simpa using cor7_oddPart_factorial_mod (e + 1) (by omega)

def zSeq (n : ℕ) : ℤ :=
  if n ≤ 2 then (oddPart (2 ^ 2)! : ℤ) else (oddPart (2 ^ n)! : ℤ)

lemma zSeq_dvd (i : ℕ) : (2 : ℤ) ^ i ∣ zSeq (i + 1) - zSeq i := by
  rcases Nat.lt_trichotomy i 2 with hi | rfl | hi
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [zSeq]
    · simp [zSeq]
  · simp only [zSeq]
    norm_num
    have hmod := oddPart_factorial_two_pow_mod_succ 2 le_rfl
    have hdvd : ((2 ^ 3 : ℕ) : ℤ) ∣ (oddPart (2 ^ 3)! : ℤ) - (oddPart (2 ^ 2)! : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
    exact (pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ 3)).trans hdvd
  · have hmod := oddPart_factorial_two_pow_mod_succ i (by omega)
    have h1 : ¬ (i + 1 ≤ 2) := by omega
    have h2 : ¬ (i ≤ 2) := by omega
    simp only [zSeq, h1, h2, ↓reduceIte]
    have hdvd : ((2 ^ (i + 1) : ℕ) : ℤ) ∣ (oddPart (2 ^ (i + 1))! : ℤ) - (oddPart (2 ^ i)! : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
    have hpow : (2 : ℤ) ^ i ∣ ((2 ^ (i + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_dvd_pow (2 : ℤ) (by omega)
    exact hpow.trans hdvd

noncomputable def zConst : ℤ_[2] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub zSeq 2 zSeq_dvd)

lemma zConst_toZModPow_eq (e : ℕ) (he : 2 ≤ e) :
    PadicInt.toZModPow (e + 1) zConst = (oddPart (2 ^ e)! : ZMod (2 ^ (e + 1))) := by
  rw [zConst, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub zSeq 2 zSeq_dvd (e + 1)]
  have hnot : ¬ (e + 1 ≤ 2) := by omega
  simp only [zSeq, hnot, ↓reduceIte, Int.cast_natCast]
  rw [ZMod.natCast_eq_natCast_iff]
  exact (oddPart_factorial_two_pow_mod_succ e he).symm

/-! ### Divisibility, division-free Corollary 10, and construction of `w` -/

def wRatio (e : ℕ) : ℕ :=
  (oddDoubleFact e - 1) / 2 ^ e

lemma oddDoubleFact_sub_one_dvd (e : ℕ) (he : 3 ≤ e) :
    2 ^ e ∣ oddDoubleFact e - 1 := by
  have h6 : oddDoubleFact e ≡ 2 ^ e + 1 [MOD 2 ^ (e + 1)] :=
    oddDoubleFact_mod_pow_two_succ e he
  have hlt : 2 ^ e + 1 < 2 ^ (e + 1) := by
    have h4 : 4 ≤ 2 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ e)
    rw [pow_succ']
    omega
  have hmod : oddDoubleFact e % 2 ^ (e + 1) = 2 ^ e + 1 := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at h6
    exact h6
  have hdiv := Nat.div_add_mod (oddDoubleFact e) (2 ^ (e + 1))
  rw [hmod] at hdiv
  refine ⟨2 * (oddDoubleFact e / 2 ^ (e + 1)) + 1, ?_⟩
  have hpow : 2 ^ (e + 1) = 2 ^ e * 2 := by rw [pow_succ]
  rw [hpow] at hdiv
  calc oddDoubleFact e - 1
      = 2 ^ e * 2 * (oddDoubleFact e / (2 ^ e * 2)) + 2 ^ e := by omega
    _ = 2 ^ e * (2 * (oddDoubleFact e / (2 ^ e * 2)) + 1) := by ring

lemma two_pow_mul_wRatio (e : ℕ) (he : 3 ≤ e) :
    2 ^ e * wRatio e = oddDoubleFact e - 1 :=
  Nat.mul_div_cancel' (oddDoubleFact_sub_one_dvd e he)

theorem cor10_wRatio_mod (e : ℕ) (he : 3 ≤ e) :
    wRatio e ≡ wRatio (e + 1) [MOD 2 ^ (e - 1)] := by
  set u : ℤ := (wRatio e : ℤ)
  set v : ℤ := (wRatio (e + 1) : ℤ)
  have hpos_e : 1 ≤ oddDoubleFact e := oddDoubleFact_pos e
  have hpos_s : 1 ≤ oddDoubleFact (e + 1) := oddDoubleFact_pos (e + 1)
  have hAe : (oddDoubleFact e : ℤ) = (2 : ℤ) ^ e * u + 1 := by
    have hmul : 2 ^ e * wRatio e + 1 = oddDoubleFact e := by
      have := two_pow_mul_wRatio e he
      omega
    dsimp [u]
    exact_mod_cast hmul.symm
  have hAs : (oddDoubleFact (e + 1) : ℤ) = (2 : ℤ) ^ (e + 1) * v + 1 := by
    have hmul : 2 ^ (e + 1) * wRatio (e + 1) + 1 = oddDoubleFact (e + 1) := by
      have := two_pow_mul_wRatio (e + 1) (by omega)
      omega
    dsimp [v]
    exact_mod_cast hmul.symm
  have hshift : oddProd (2 ^ e + 1) (2 ^ (e + 1) - 1) ≡ oddDoubleFact e [MOD 2 ^ (2 * e)] :=
    oddProd_shift_mod_two_mul e (by omega)
  have hshift' : oddDoubleFact e ≡ blockOddProd (e + 1) [MOD 2 ^ (2 * e)] := by
    unfold blockOddProd
    simpa [Nat.add_sub_cancel] using hshift.symm
  have hshift_z : ((2 ^ (2 * e) : ℕ) : ℤ) ∣
      (blockOddProd (e + 1) : ℤ) - (oddDoubleFact e : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hshift')
  obtain ⟨k, hk⟩ := hshift_z
  have hBk : (blockOddProd (e + 1) : ℤ) = (2 : ℤ) ^ e * u + 1 + (2 : ℤ) ^ (2 * e) * k := by
    have : (blockOddProd (e + 1) : ℤ) = (oddDoubleFact e : ℤ) + ((2 ^ (2 * e) : ℕ) : ℤ) * k := by
      linarith [hk]
    rw [this, hAe]
    push_cast
    ring
  have hprod : (oddDoubleFact (e + 1) : ℤ) = (oddDoubleFact e : ℤ) * (blockOddProd (e + 1) : ℤ) := by
    exact_mod_cast oddDoubleFact_succ_eq e (by omega)
  have hdiff_eq : (2 : ℤ) ^ (e + 1) * (v - u) =
      (2 : ℤ) ^ (2 * e) * (u ^ 2 + ((2 : ℤ) ^ e * u + 1) * k) := by
    have h2pow : (2 : ℤ) ^ (e + 1) = 2 * (2 : ℤ) ^ e := by rw [pow_succ']
    have h2e_sq : (2 : ℤ) ^ (2 * e) = (2 : ℤ) ^ e * (2 : ℤ) ^ e := by rw [← pow_add, two_mul]
    calc (2 : ℤ) ^ (e + 1) * (v - u)
        = ((2 : ℤ) ^ (e + 1) * v + 1) - 1 - 2 * ((2 : ℤ) ^ e * u) := by rw [h2pow]; ring
      _ = (oddDoubleFact (e + 1) : ℤ) - 1 - 2 * ((2 : ℤ) ^ e * u) := by rw [hAs]
      _ = ((2 : ℤ) ^ e * u + 1) * ((2 : ℤ) ^ e * u + 1 + (2 : ℤ) ^ (2 * e) * k) - 1 -
            2 * ((2 : ℤ) ^ e * u) := by rw [hprod, hAe, hBk]
      _ = ((2 : ℤ) ^ e * (2 : ℤ) ^ e) * u ^ 2 + ((2 : ℤ) ^ e * u + 1) * (2 : ℤ) ^ (2 * e) * k := by
            ring
      _ = (2 : ℤ) ^ (2 * e) * (u ^ 2 + ((2 : ℤ) ^ e * u + 1) * k) := by
            rw [← h2e_sq]; ring
  have hsplit_pow : (2 : ℤ) ^ (2 * e) = (2 : ℤ) ^ (e + 1) * (2 : ℤ) ^ (e - 1) := by
    rw [← pow_add, show e + 1 + (e - 1) = 2 * e by omega]
  rw [hsplit_pow, mul_assoc] at hdiff_eq
  have hnz : (2 : ℤ) ^ (e + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hcancel : v - u = (2 : ℤ) ^ (e - 1) * (u ^ 2 + ((2 : ℤ) ^ e * u + 1) * k) :=
    mul_left_cancel₀ hnz hdiff_eq
  have hdvd : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ (wRatio (e + 1) : ℤ) - (wRatio e : ℤ) := by
    refine ⟨u ^ 2 + ((2 : ℤ) ^ e * u + 1) * k, ?_⟩
    push_cast
    exact hcancel
  have hmodZ : (wRatio e : ℤ) ≡ (wRatio (e + 1) : ℤ) [ZMOD ((2 ^ (e - 1) : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr hdvd
  exact Int.natCast_modEq_iff.mp hmodZ

def wSeq (n : ℕ) : ℤ :=
  if n ≤ 1 then (wRatio 3 : ℤ) else (wRatio (n + 1) : ℤ)

lemma wSeq_dvd (i : ℕ) : (2 : ℤ) ^ i ∣ wSeq (i + 1) - wSeq i := by
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · have : i = 0 := by omega
    subst this
    simp [wSeq]
  · simp [wSeq]
  · have h1 : ¬ (i + 1 ≤ 1) := by omega
    have h2 : ¬ (i ≤ 1) := by omega
    simp only [wSeq, h1, h2, ↓reduceIte]
    have hmod : wRatio (i + 1) ≡ wRatio (i + 2) [MOD 2 ^ i] := by
      simpa [Nat.add_sub_cancel] using cor10_wRatio_mod (i + 1) (by omega)
    have hdvd : ((2 ^ i : ℕ) : ℤ) ∣ (wRatio (i + 2) : ℤ) - (wRatio (i + 1) : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hdvd

noncomputable def wConst : ℤ_[2] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub wSeq 2 wSeq_dvd)

lemma wConst_toZModPow_eq (e : ℕ) (he : 3 ≤ e) :
    PadicInt.toZModPow (e - 1) wConst = (wRatio e : ZMod (2 ^ (e - 1))) := by
  rw [wConst, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub wSeq 2 wSeq_dvd (e - 1)]
  have hnot : ¬ (e - 1 ≤ 1) := by omega
  simp only [wSeq, hnot, ↓reduceIte, show e - 1 + 1 = e by omega, Int.cast_natCast]

/-! ### Theorem 12, Theorem 14, and Theorem 1 -/

lemma oddPart_factorial_two_pow_le (e : ℕ) (he : 1 ≤ e) :
    oddPart (2 ^ (e - 1))! ≤ oddPart (2 ^ e)! := by
  rw [oddPart_factorial_two_pow_succ e he]
  exact Nat.le_mul_of_pos_right _ (oddDoubleFact_pos e)

lemma oddPart_factorial_sub_eq_mul (e : ℕ) (he : 3 ≤ e) :
    oddPart (2 ^ e)! - oddPart (2 ^ (e - 1))! = 2 ^ e * (oddPart (2 ^ (e - 1))! * wRatio e) := by
  rw [oddPart_factorial_two_pow_succ e (by omega)]
  have hmul : oddPart (2 ^ (e - 1))! * oddDoubleFact e - oddPart (2 ^ (e - 1))! =
      oddPart (2 ^ (e - 1))! * (oddDoubleFact e - 1) := by
    simpa [mul_one] using (Nat.mul_sub_left_distrib (oddPart (2 ^ (e - 1))!) (oddDoubleFact e) 1).symm
  rw [hmul, ← two_pow_mul_wRatio e he]
  ring

lemma oddPart_factorial_sub_dvd (e : ℕ) (he : 3 ≤ e) :
    2 ^ e ∣ oddPart (2 ^ e)! - oddPart (2 ^ (e - 1))! :=
  ⟨oddPart (2 ^ (e - 1))! * wRatio e, oddPart_factorial_sub_eq_mul e he⟩

lemma thm12_step_diff (e : ℕ) (he : 3 ≤ e) :
    (((oddPart (2 ^ e)! - oddPart (2 ^ (e - 1))!) / 2 ^ e : ℕ) : ZMod (2 ^ (e - 1))) =
      PadicInt.toZModPow (e - 1) (zConst * wConst) := by
  rw [oddPart_factorial_sub_eq_mul e he, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  push_cast
  rw [map_mul, wConst_toZModPow_eq e he]
  have hz_e : PadicInt.toZModPow (e - 1 + 1) zConst = (oddPart (2 ^ (e - 1))! : ZMod (2 ^ (e - 1 + 1))) :=
    zConst_toZModPow_eq (e - 1) (by omega)
  have hz_cast := congrArg (ZMod.cast : ZMod (2 ^ (e - 1 + 1)) → ZMod (2 ^ (e - 1))) hz_e
  rw [PadicInt.cast_toZModPow (e - 1) (e - 1 + 1) (by omega) zConst,
    ZMod.cast_natCast (Nat.pow_dvd_pow 2 (by omega))] at hz_cast
  rw [hz_cast]

private lemma oddPart_factorial_diff_sum (e : ℕ) (he : 2 ≤ e) :
    ∀ d : ℕ,
      oddPart (2 ^ e)! ≤ oddPart (2 ^ (e + d))! ∧
      oddPart (2 ^ (e + d))! = oddPart (2 ^ e)! +
        2 ^ (e + 1) * ∑ i ∈ Finset.Icc 1 d,
          2 ^ (i - 1) * ((oddPart (2 ^ (e + i))! - oddPart (2 ^ (e + i - 1))!) / 2 ^ (e + i))
  | 0 => by simp
  | d + 1 => by
    obtain ⟨hle_d, heq_d⟩ := oddPart_factorial_diff_sum e he d
    have hstep_le : oddPart (2 ^ (e + d))! ≤ oddPart (2 ^ (e + d + 1))! := by
      simpa [Nat.add_sub_cancel] using oddPart_factorial_two_pow_le (e + d + 1) (by omega)
    have hstep_eq : oddPart (2 ^ (e + d + 1))! - oddPart (2 ^ (e + d))! =
        2 ^ (e + d + 1) *
          ((oddPart (2 ^ (e + d + 1))! - oddPart (2 ^ (e + d))!) / 2 ^ (e + d + 1)) := by
      have hdvd := oddPart_factorial_sub_dvd (e + d + 1) (by omega)
      simpa [Nat.add_sub_cancel] using (Nat.mul_div_cancel' hdvd).symm
    have hsum_split :
        ∑ i ∈ Finset.Icc 1 (d + 1),
            2 ^ (i - 1) * ((oddPart (2 ^ (e + i))! - oddPart (2 ^ (e + i - 1))!) / 2 ^ (e + i)) =
          2 ^ d * ((oddPart (2 ^ (e + d + 1))! - oddPart (2 ^ (e + d))!) / 2 ^ (e + d + 1)) +
            ∑ i ∈ Finset.Icc 1 d,
              2 ^ (i - 1) * ((oddPart (2 ^ (e + i))! - oddPart (2 ^ (e + i - 1))!) / 2 ^ (e + i)) := by
      have hins : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel, ← add_assoc]
    refine ⟨hle_d.trans hstep_le, ?_⟩
    rw [show e + (d + 1) = e + d + 1 by omega]
    have hpow_split : 2 ^ (e + d + 1) = 2 ^ (e + 1) * 2 ^ d := by
      rw [← pow_add, show e + 1 + d = e + d + 1 by omega]
    rw [hsum_split, mul_add, ← mul_assoc, ← hpow_split]
    omega

private lemma sum_Icc_two_pow (d : ℕ) :
    ∑ i ∈ Finset.Icc 1 d, 2 ^ (i - 1) = 2 ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hins : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma unstable_stable_explicit (d e : ℕ) (hde : d < e) :
    (uns e d : ZMod (2 ^ d)) + PadicInt.toZModPow d (-(zConst * wConst)) =
      (stab (e + 1) d : ZMod (2 ^ d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · change (uns e 0 : ZMod 1) + PadicInt.toZModPow 0 (-(zConst * wConst)) = (stab (e + 1) 0 : ZMod 1)
    exact Subsingleton.elim _ _
  · have he2 : 2 ≤ e := by omega
    obtain ⟨_, hdecomp⟩ := oddPart_factorial_diff_sum e he2 d
    set Q := ∑ i ∈ Finset.Icc 1 d,
      2 ^ (i - 1) * ((oddPart (2 ^ (e + i))! - oddPart (2 ^ (e + i - 1))!) / 2 ^ (e + i))
    have hdiv : oddPart (2 ^ (e + d))! / 2 ^ (e + 1) = oddPart (2 ^ e)! / 2 ^ (e + 1) + Q := by
      rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    have huns : (uns e d : ZMod (2 ^ d)) = ((oddPart (2 ^ e)! / 2 ^ (e + 1) : ℕ) : ZMod (2 ^ d)) := by
      unfold uns
      rw [ZMod.natCast_mod]
    have hstab : (stab (e + 1) d : ZMod (2 ^ d)) =
        ((oddPart (2 ^ (e + d))! / 2 ^ (e + 1) : ℕ) : ZMod (2 ^ d)) := by
      unfold stab
      rw [show e + 1 + d - 1 = e + d by omega, ZMod.natCast_mod]
    have hQ : (Q : ZMod (2 ^ d)) = PadicInt.toZModPow d (-(zConst * wConst)) := by
      have hterm : ∀ i ∈ Finset.Icc 1 d,
          (2 : ZMod (2 ^ d)) ^ (i - 1) *
            (((oddPart (2 ^ (e + i))! - oddPart (2 ^ (e + i - 1))!) / 2 ^ (e + i) : ℕ) :
              ZMod (2 ^ d)) =
            (2 : ZMod (2 ^ d)) ^ (i - 1) * PadicInt.toZModPow d (zConst * wConst) := by
        intro i hi
        simp only [Finset.mem_Icc] at hi
        have hstep := thm12_step_diff (e + i) (by omega)
        have hcast := congrArg (ZMod.cast : ZMod (2 ^ (e + i - 1)) → ZMod (2 ^ d)) hstep
        rw [PadicInt.cast_toZModPow d (e + i - 1) (by omega),
          ZMod.cast_natCast (Nat.pow_dvd_pow 2 (by omega))] at hcast
        rw [hcast]
      have hsum : (Q : ZMod (2 ^ d)) =
          (∑ i ∈ Finset.Icc 1 d, (2 : ZMod (2 ^ d)) ^ (i - 1)) *
            PadicInt.toZModPow d (zConst * wConst) := by
        dsimp [Q]
        push_cast
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hgeom : ∑ i ∈ Finset.Icc 1 d, (2 : ZMod (2 ^ d)) ^ (i - 1) = -1 := by
        have hg := sum_Icc_two_pow d
        have hcast := congrArg (Nat.cast : ℕ → ZMod (2 ^ d)) hg
        push_cast at hcast
        rw [Nat.cast_sub Nat.one_le_two_pow,
          show ((2 ^ d : ℕ) : ZMod (2 ^ d)) = 0 from ZMod.natCast_self _] at hcast
        simpa using hcast
      rw [hsum, hgeom, neg_one_mul, map_neg]
    rw [huns, hstab, hdiv, Nat.cast_add, hQ]

theorem thm14_proof :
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
  refine ⟨zConst, wConst, zConst_toZModPow_eq, ?_, ?_, unstable_stable_explicit⟩
  · intro e he
    exact ⟨oddDoubleFact_pos e, oddDoubleFact_sub_one_dvd e he, wConst_toZModPow_eq e he⟩
  · intro e he
    exact ⟨oddPart_factorial_two_pow_le e (by omega), oddPart_factorial_sub_dvd e he,
      thm12_step_diff e he⟩

theorem thm1_proof :
    ∃ K : ℤ_[2], ∀ d e : ℕ, d < e →
      (uns e d : ZMod (2 ^ d)) + PadicInt.toZModPow d K =
        (stab (e + 1) d : ZMod (2 ^ d)) :=
  ⟨-(zConst * wConst), unstable_stable_explicit⟩

end OddPartTwoPowFact
