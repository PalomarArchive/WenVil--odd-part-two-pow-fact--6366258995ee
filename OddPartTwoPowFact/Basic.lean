module

public import OddPartTwoPowFact.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Basic Combinatorial and Modular Lemmas (Davis 2026, Proposition 3, Lemma 5, Lemma 6, Proposition 9)

This module proves:
1. Elementary properties of `oddPart`, `oddProd`, `oddResidues`, `oddDoubleFact`, and `blockOddProd`.
2. **Lemma 5** (`oddPart_prod_Ioc` & `oddPart_factorial_two_pow_succ`):
   `oddPart` induces a bijection from `Finset.Ioc (2 ^ (e - 1)) (2 ^ e)` onto `oddResidues e`,
   yielding `oddPart (2 ^ e)! = oddPart (2 ^ (e - 1))! * oddDoubleFact e` for `1 ≤ e`.
3. **Proposition 3** (`prop3_oddPart_factorial_pow_two`):
   `oddPart (2 ^ e)! = ∏ m ∈ Finset.Icc 2 e, (blockOddProd m) ^ (e + 1 - m)` for `1 ≤ e`.
4. **Lemma 6** (`oddDoubleFact_mod_pow_two_succ`):
   `oddDoubleFact e ≡ 2 ^ e + 1 [MOD 2 ^ (e + 1)]` for `3 ≤ e`.
5. **Proposition 9** (`oddProd_shift_mod_two_mul`):
   `oddProd (2 ^ e + 1) (2 ^ (e + 1) - 1) ≡ oddDoubleFact e [MOD 2 ^ (2 * e)]` for `2 ≤ e`.
-/

namespace OddPartTwoPowFact

open scoped BigOperators Nat

/-! ### Elementary properties of `oddPart` and odd products -/

lemma oddPart_eq_self {n : ℕ} (hn : n % 2 = 1) : oddPart n = n := by
  unfold oddPart
  rw [Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two]
  right
  omega

lemma oddPart_two_pow_mul (t u : ℕ) (hu : u % 2 = 1) : oddPart (2 ^ t * u) = u := by
  unfold oddPart
  apply Nat.ordCompl_pow_mul_of_not_dvd t Nat.prime_two
  omega

lemma oddPart_mul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b :=
  Nat.ordCompl_mul a b 2

lemma oddPart_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    oddPart (∏ i ∈ s, f i) = ∏ i ∈ s, oddPart (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [oddPart]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, oddPart_mul, ih]

lemma oddPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < oddPart n :=
  Nat.ordCompl_pos 2 hn

lemma oddPart_le (n : ℕ) : oddPart n ≤ n :=
  Nat.ordCompl_le n 2

lemma oddPart_mod_two {n : ℕ} (hn : n ≠ 0) : oddPart n % 2 = 1 := by
  have hnd : ¬ 2 ∣ oddPart n := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

lemma ordProj_two_mul_oddPart (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

lemma oddDoubleFact_eq_prod_oddResidues (e : ℕ) :
    oddDoubleFact e = ∏ j ∈ oddResidues e, j := by
  unfold oddDoubleFact oddProd oddResidues
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  omega

private lemma prod_odd_mod_two (s : Finset ℕ) (hs : ∀ j ∈ s, j % 2 = 1) :
    (∏ j ∈ s, j) % 2 = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod]
    have ha1 : a % 2 = 1 := hs a (Finset.mem_insert_self a s)
    have hs1 : (∏ j ∈ s, j) % 2 = 1 := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [ha1, hs1]

lemma oddProd_pos (l m : ℕ) : 1 ≤ oddProd l m := by
  unfold oddProd
  exact Finset.one_le_prod fun j hj => by
    have := (Finset.mem_filter.mp hj).2
    omega

lemma oddDoubleFact_pos (e : ℕ) : 1 ≤ oddDoubleFact e :=
  oddProd_pos 1 (2 ^ e - 1)

lemma blockOddProd_pos (m : ℕ) : 1 ≤ blockOddProd m :=
  oddProd_pos _ _

lemma oddProd_mod_two (l m : ℕ) : oddProd l m % 2 = 1 := by
  unfold oddProd
  exact prod_odd_mod_two _ fun j hj => (Finset.mem_filter.mp hj).2

lemma oddDoubleFact_mod_two (e : ℕ) : oddDoubleFact e % 2 = 1 :=
  oddProd_mod_two _ _

/-! ### Lemma 5 and Proposition 3 -/

private lemma exists_pow_two_mul_in_Ioc_aux (e : ℕ) (he : 1 ≤ e) :
    ∀ n u : ℕ, 2 ^ e - u ≤ n → 1 ≤ u → u ≤ 2 ^ e →
      ∃ t : ℕ, 2 ^ (e - 1) < 2 ^ t * u ∧ 2 ^ t * u ≤ 2 ^ e
  | 0, u, hn, hu1, hu2 => by
    have hlt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
    have hue : u = 2 ^ e := by omega
    subst hue
    exact ⟨0, by simpa using hlt, by simp⟩
  | n + 1, u, hn, hu1, hu2 => by
    by_cases hgt : 2 ^ (e - 1) < u
    · exact ⟨0, by simpa using hgt, by simpa using hu2⟩
    · have hle : u ≤ 2 ^ (e - 1) := Nat.le_of_not_lt hgt
      have h2u_le : 2 * u ≤ 2 ^ e := by
        calc 2 * u ≤ 2 * 2 ^ (e - 1) := Nat.mul_le_mul_left 2 hle
        _ = 2 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
      have hdrop : 2 ^ e - 2 * u ≤ n := by omega
      obtain ⟨t, ht1, ht2⟩ := exists_pow_two_mul_in_Ioc_aux e he n (2 * u) hdrop (by omega) h2u_le
      refine ⟨t + 1, ?_, ?_⟩
      · simpa [pow_succ, mul_assoc] using ht1
      · simpa [pow_succ, mul_assoc] using ht2

lemma oddPart_prod_Ioc (e : ℕ) (he : 1 ≤ e) :
    ∏ i ∈ Finset.Ioc (2 ^ (e - 1)) (2 ^ e), oddPart i = oddDoubleFact e := by
  rw [oddDoubleFact_eq_prod_oddResidues]
  have hpow_ge1 : 1 ≤ 2 ^ (e - 1) := Nat.one_le_two_pow
  refine Finset.prod_bij (fun i _ => oddPart i) ?hi ?hinj ?hsurj (fun _ _ => rfl)
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hi0 : i ≠ 0 := by omega
    have hmod : oddPart i % 2 = 1 := oddPart_mod_two hi0
    have hpos : 1 ≤ oddPart i := oddPart_pos hi0
    have hle : oddPart i ≤ 2 ^ e := (oddPart_le i).trans hi.2
    have heven : 2 ^ e % 2 = 0 := by
      rw [← Nat.sub_add_cancel he, pow_succ']
      omega
    have hne : oddPart i ≠ 2 ^ e := by omega
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hpos, lt_of_le_of_ne hle hne⟩, hmod⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_Ioc] at ha₁ ha₂
    have h1 : 2 ^ a₁.factorization 2 * oddPart a₁ = a₁ := ordProj_two_mul_oddPart a₁
    have h2 : 2 ^ a₂.factorization 2 * oddPart a₁ = a₂ := heq ▸ ordProj_two_mul_oddPart a₂
    have ha1_ne : a₁ ≠ 0 := by omega
    have ha2_ne : a₂ ≠ 0 := by omega
    have hu_pos : 1 ≤ oddPart a₁ := oddPart_pos ha1_ne
    have h2pow : 2 * 2 ^ (e - 1) = 2 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
    rcases lt_trichotomy (a₁.factorization 2) (a₂.factorization 2) with hlt | heq' | hgt
    · exfalso
      have hpow : 2 * 2 ^ a₁.factorization 2 ≤ 2 ^ a₂.factorization 2 := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) hlt
      have hmul : 2 * a₁ ≤ a₂ := by
        calc 2 * a₁ = (2 * 2 ^ a₁.factorization 2) * oddPart a₁ := by nth_rw 1 [← h1]; ring
        _ ≤ 2 ^ a₂.factorization 2 * oddPart a₁ := Nat.mul_le_mul_right _ hpow
        _ = a₂ := h2
      omega
    · rw [← h1, ← h2, heq']
    · exfalso
      have hpow : 2 * 2 ^ a₂.factorization 2 ≤ 2 ^ a₁.factorization 2 := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) hgt
      have hmul : 2 * a₂ ≤ a₁ := by
        calc 2 * a₂ = (2 * 2 ^ a₂.factorization 2) * oddPart a₁ := by nth_rw 1 [← h2]; ring
        _ ≤ 2 ^ a₁.factorization 2 * oddPart a₁ := Nat.mul_le_mul_right _ hpow
        _ = a₁ := h1
      omega
  · intro u hu
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hu
    obtain ⟨t, ht1, ht2⟩ := exists_pow_two_mul_in_Ioc_aux e he (2 ^ e) u (by omega) hu.1.1 hu.1.2.le
    refine ⟨2 ^ t * u, Finset.mem_Ioc.mpr ⟨ht1, ht2⟩, ?_⟩
    exact oddPart_two_pow_mul t u hu.2

private lemma factorial_eq_prod_Ioc (n : ℕ) : n ! = ∏ i ∈ Finset.Ioc 0 n, i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Finset.prod_Ioc_succ_top (Nat.zero_le n), ih, mul_comm]

private lemma prod_Ioc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ i ∈ Finset.Ioc a c, i) = (∏ i ∈ Finset.Ioc a b, i) * ∏ i ∈ Finset.Ioc b c, i := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ c hbc ih =>
    rw [Finset.prod_Ioc_succ_top (hab.trans hbc), Finset.prod_Ioc_succ_top hbc, ih, mul_assoc]

theorem oddPart_factorial_two_pow_succ (e : ℕ) (he : 1 ≤ e) :
    oddPart (2 ^ e)! = oddPart (2 ^ (e - 1))! * oddDoubleFact e := by
  have hle : 2 ^ (e - 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  have hfac : (2 ^ e)! = (2 ^ (e - 1))! * ∏ i ∈ Finset.Ioc (2 ^ (e - 1)) (2 ^ e), i := by
    rw [factorial_eq_prod_Ioc (2 ^ e), factorial_eq_prod_Ioc (2 ^ (e - 1))]
    exact prod_Ioc_split (Nat.zero_le _) hle
  rw [hfac, oddPart_mul, oddPart_prod, oddPart_prod_Ioc e he]

private lemma icc_succ_right_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

lemma oddDoubleFact_succ_eq (e : ℕ) (he : 1 ≤ e) :
    oddDoubleFact (e + 1) = oddDoubleFact e * blockOddProd (e + 1) := by
  unfold oddDoubleFact blockOddProd oddProd
  have heven : 2 ^ e % 2 = 0 := by
    rw [← Nat.sub_add_cancel he, pow_succ']
    omega
  have hdisj : Disjoint
      ((Finset.Icc 1 (2 ^ e - 1)).filter (fun j => j % 2 = 1))
      ((Finset.Icc (2 ^ e + 1) (2 ^ (e + 1) - 1)).filter (fun j => j % 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj1 hj2
    omega
  have hunion :
      (Finset.Icc 1 (2 ^ (e + 1) - 1)).filter (fun j => j % 2 = 1) =
        ((Finset.Icc 1 (2 ^ e - 1)).filter (fun j => j % 2 = 1)) ∪
          ((Finset.Icc (2 ^ e + 1) (2 ^ (e + 1) - 1)).filter (fun j => j % 2 = 1)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have hp1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hp2 : 2 ^ e ≤ 2 ^ (e + 1) := by rw [pow_succ']; omega
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hjodd⟩
      by_cases hlt : j ≤ 2 ^ e - 1
      · exact Or.inl ⟨⟨hj1, hlt⟩, hjodd⟩
      · have hne : j ≠ 2 ^ e := by omega
        exact Or.inr ⟨⟨by omega, hj2⟩, hjodd⟩
    · rintro (⟨⟨hj1, hj2⟩, hjodd⟩ | ⟨⟨hj1, hj2⟩, hjodd⟩)
      · exact ⟨⟨hj1, by omega⟩, hjodd⟩
      · exact ⟨⟨by omega, hj2⟩, hjodd⟩
  rw [show e + 1 - 1 = e by omega, hunion, Finset.prod_union hdisj]

lemma oddDoubleFact_eq_prod_blockOddProd (e : ℕ) :
    oddDoubleFact e = ∏ m ∈ Finset.Icc 2 e, blockOddProd m := by
  induction e with
  | zero => simp [oddDoubleFact, oddProd]
  | succ e ih =>
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [oddDoubleFact, oddProd]
    · rw [oddDoubleFact_succ_eq e he, ih,
        icc_succ_right_eq_insert (by omega : 2 ≤ e + 1),
        Finset.prod_insert (by simp), mul_comm]

theorem prop3_proof (e : ℕ) (he : 1 ≤ e) :
    oddPart (2 ^ e)! = ∏ m ∈ Finset.Icc 2 e, (blockOddProd m) ^ (e + 1 - m) := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [pow_one, Nat.factorial_two, show (2 : ℕ) = 2 ^ 1 * 1 by decide, oddPart_two_pow_mul 1 1 rfl]
    simp
  | succ e he ih =>
    rw [oddPart_factorial_two_pow_succ (e + 1) (by omega), Nat.add_sub_cancel,
      ih, oddDoubleFact_eq_prod_blockOddProd (e + 1),
      icc_succ_right_eq_insert (by omega : 2 ≤ e + 1),
      Finset.prod_insert (by simp)]
    conv_rhs =>
      rw [Finset.prod_insert (by simp), show e + 1 + 1 - (e + 1) = 1 by omega, pow_one]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    refine congrArg (blockOddProd (e + 1) * ·) (Finset.prod_congr rfl fun m hm => ?_)
    simp only [Finset.mem_Icc] at hm
    rw [← pow_succ, show e + 1 - m + 1 = e + 2 - m by omega]

/-! ### Lemma 6: `(2 ^ e - 1)!! ≡ 2 ^ e + 1 [MOD 2 ^ (e + 1)]` for `3 ≤ e` -/

private lemma zmod_two_pow_eq_zero {n m : ℕ} (h : n ∣ 2 ^ m) : (2 : ZMod n) ^ m = 0 := by
  rw [show (2 : ZMod n) ^ m = ((2 ^ m : ℕ) : ZMod n) by norm_cast, ZMod.natCast_eq_zero_iff]
  exact h

private lemma zmod_natCast_inj_lt {n a b : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have : NeZero n := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private def selfInvSet (e : ℕ) : Finset ℕ :=
  {1, 2 ^ (e - 1) - 1, 2 ^ (e - 1) + 1, 2 ^ e - 1}

private lemma selfInvSet_subset_oddResidues (e : ℕ) (he : 3 ≤ e) :
    selfInvSet e ⊆ oddResidues e := by
  have h2e1 : 4 ≤ 2 ^ (e - 1) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ e - 1)
    simpa using this
  have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hhalf_even : 2 ^ (e - 1) % 2 = 0 := by
    have : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
      rw [← pow_succ', show e - 2 + 1 = e - 1 by omega]
    omega
  intro j hj
  simp only [selfInvSet, Finset.mem_insert, Finset.mem_singleton] at hj
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
  rcases hj with rfl | rfl | rfl | rfl <;> omega

private lemma selfInvSet_sub_mem_iff (e j : ℕ) (he : 3 ≤ e) (hj : j ≤ 2 ^ e) :
    2 ^ e - j ∈ selfInvSet e ↔ j ∈ selfInvSet e := by
  have h2e1 : 4 ≤ 2 ^ (e - 1) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ e - 1)
    simpa using this
  have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  simp only [selfInvSet, Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (h | h | h | h) <;> omega

private lemma selfInvSet_prod_zmod (e : ℕ) (he : 3 ≤ e) :
    ∏ j ∈ selfInvSet e, (j : ZMod (2 ^ (e + 1))) = ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) := by
  have h2e1 : 4 ≤ 2 ^ (e - 1) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ e - 1)
    simpa using this
  have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hd1 : (1 : ℕ) ∉ ({2 ^ (e - 1) - 1, 2 ^ (e - 1) + 1, 2 ^ e - 1} : Finset ℕ) := by
    simp; omega
  have hd2 : (2 ^ (e - 1) - 1 : ℕ) ∉ ({2 ^ (e - 1) + 1, 2 ^ e - 1} : Finset ℕ) := by
    simp; omega
  have hd3 : (2 ^ (e - 1) + 1 : ℕ) ≠ 2 ^ e - 1 := by omega
  simp only [selfInvSet]
  rw [Finset.prod_insert hd1, Finset.prod_insert hd2, Finset.prod_pair hd3, Nat.cast_one, one_mul]
  have h1 : ((2 ^ (e - 1) - 1 : ℕ) : ZMod (2 ^ (e + 1))) =
      (2 : ZMod (2 ^ (e + 1))) ^ (e - 1) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (e - 1))]; push_cast; rfl
  have h2 : ((2 ^ (e - 1) + 1 : ℕ) : ZMod (2 ^ (e + 1))) =
      (2 : ZMod (2 ^ (e + 1))) ^ (e - 1) + 1 := by push_cast; rfl
  have h3 : ((2 ^ e - 1 : ℕ) : ZMod (2 ^ (e + 1))) = (2 : ZMod (2 ^ (e + 1))) ^ e - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
  have hz1 : (2 : ZMod (2 ^ (e + 1))) ^ (2 * e - 2) = 0 :=
    zmod_two_pow_eq_zero (Nat.pow_dvd_pow 2 (by omega))
  have hpow2 : (2 : ZMod (2 ^ (e + 1))) ^ (e - 1) * (2 : ZMod (2 ^ (e + 1))) ^ (e - 1) =
      (2 : ZMod (2 ^ (e + 1))) ^ (2 * e - 2) := by
    rw [← pow_add, show e - 1 + (e - 1) = 2 * e - 2 by omega]
  have hneg : -((2 : ZMod (2 ^ (e + 1))) ^ e) = (2 : ZMod (2 ^ (e + 1))) ^ e := by
    rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, ← two_mul, ← pow_succ']
    exact zmod_two_pow_eq_zero dvd_rfl
  rw [h1, h2, h3]
  calc (((2 : ZMod (2 ^ (e + 1))) ^ (e - 1) - 1) *
          (((2 : ZMod (2 ^ (e + 1))) ^ (e - 1) + 1) * ((2 : ZMod (2 ^ (e + 1))) ^ e - 1)))
      = ((2 : ZMod (2 ^ (e + 1))) ^ (e - 1) * (2 : ZMod (2 ^ (e + 1))) ^ (e - 1) - 1) *
          ((2 : ZMod (2 ^ (e + 1))) ^ e - 1) := by ring
    _ = ((2 : ZMod (2 ^ (e + 1))) ^ (2 * e - 2) - 1) * ((2 : ZMod (2 ^ (e + 1))) ^ e - 1) := by
          rw [hpow2]
    _ = -((2 : ZMod (2 ^ (e + 1))) ^ e) + 1 := by rw [hz1]; ring
    _ = ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) := by
          rw [hneg]; push_cast; rfl

private lemma sq_eq_one_mod_two_pow_iff (e j : ℕ) (he : 3 ≤ e) (hj : j ∈ oddResidues e) :
    (j : ZMod (2 ^ e)) * (j : ZMod (2 ^ e)) = 1 ↔ j ∈ selfInvSet e := by
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hj
  have hj_le : j < 2 ^ e := hj.1.2
  have hj_odd : j % 2 = 1 := hj.2
  obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
  have h2e_eq : 2 ^ e = 4 * 2 ^ (e - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (e - 2) = e by omega]
  have h2e1_eq : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
    rw [← pow_succ', show e - 2 + 1 = e - 1 by omega]
  constructor
  · intro hsq
    have hdvd : 2 ^ e ∣ (j - 1) * (j + 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hj.1.1, Nat.cast_add, Nat.cast_one]
      linear_combination hsq
    have hj1 : j - 1 = 2 * k := by omega
    have hj2 : j + 1 = 2 * (k + 1) := by omega
    have hprod_k : (j - 1) * (j + 1) = 4 * (k * (k + 1)) := by rw [hj1, hj2]; ring
    rw [h2e_eq, hprod_k, Nat.mul_dvd_mul_iff_left (by decide)] at hdvd
    have hsplit : 2 ^ (e - 2) ∣ k ∨ 2 ^ (e - 2) ∣ k + 1 := by
      by_cases hk2 : k % 2 = 0
      · left
        have hcop : Nat.Coprime (2 ^ (e - 2)) (k + 1) :=
          Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
        exact hcop.dvd_of_dvd_mul_right hdvd
      · right
        have hcop : Nat.Coprime (2 ^ (e - 2)) k :=
          Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
        exact hcop.dvd_of_dvd_mul_left hdvd
    simp only [selfInvSet, Finset.mem_insert, Finset.mem_singleton]
    rcases hsplit with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_lt : m < 2 := by nlinarith [h2e1_eq, h2e_eq]
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · left; omega
      · right; right; left; omega
    · have hm_lt : m ≤ 2 := by nlinarith [h2e1_eq, h2e_eq]
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; simp at hm
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · right; left; omega
      · right; right; right; omega
  · intro hmem
    simp only [selfInvSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    have h2e1_pos : 1 ≤ 2 ^ (e - 1) := Nat.one_le_two_pow
    have hz1 : (2 : ZMod (2 ^ e)) ^ (2 * e - 2) = 0 :=
      zmod_two_pow_eq_zero (Nat.pow_dvd_pow 2 (by omega))
    have hz2 : 2 * (2 : ZMod (2 ^ e)) ^ (e - 1) = 0 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact zmod_two_pow_eq_zero dvd_rfl
    have hpow2 : (2 : ZMod (2 ^ e)) ^ (2 * e - 2) =
        (2 : ZMod (2 ^ e)) ^ (e - 1) * (2 : ZMod (2 ^ e)) ^ (e - 1) := by
      rw [← pow_add, show e - 1 + (e - 1) = 2 * e - 2 by omega]
    rcases hmem with rfl | rfl | rfl | rfl
    · simp
    · rw [Nat.cast_sub h2e1_pos]; push_cast
      calc ((2 : ZMod (2 ^ e)) ^ (e - 1) - 1) * ((2 : ZMod (2 ^ e)) ^ (e - 1) - 1)
          = (2 : ZMod (2 ^ e)) ^ (2 * e - 2) - 2 * (2 : ZMod (2 ^ e)) ^ (e - 1) + 1 := by
            rw [hpow2]; ring
        _ = 1 := by rw [hz1, hz2, sub_zero, zero_add]
    · push_cast
      calc ((2 : ZMod (2 ^ e)) ^ (e - 1) + 1) * ((2 : ZMod (2 ^ e)) ^ (e - 1) + 1)
          = (2 : ZMod (2 ^ e)) ^ (2 * e - 2) + 2 * (2 : ZMod (2 ^ e)) ^ (e - 1) + 1 := by
            rw [hpow2]; ring
        _ = 1 := by rw [hz1, hz2, add_zero, zero_add]
    · rw [Nat.cast_sub (Nat.one_le_two_pow)]
      have hzero : ((2 ^ e : ℕ) : ZMod (2 ^ e)) = 0 := ZMod.natCast_self _
      push_cast at hzero ⊢
      rw [hzero]
      ring

private noncomputable def invMod (e j : ℕ) : ℕ :=
  ((j : ZMod (2 ^ e))⁻¹).val

private lemma coprime_two_pow_of_odd (e j : ℕ) (hj : j % 2 = 1) : Nat.Coprime j (2 ^ e) := by
  apply Nat.Coprime.pow_right
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm

private lemma invMod_props {e j : ℕ} (he : 1 ≤ e) (hj : j ∈ oddResidues e) :
    invMod e j ∈ oddResidues e ∧
    (j : ZMod (2 ^ e)) * (invMod e j : ZMod (2 ^ e)) = 1 ∧
    invMod e (invMod e j) = j := by
  have hj' := hj
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hj'
  have hcop : Nat.Coprime j (2 ^ e) := coprime_two_pow_of_odd e j hj'.2
  have : NeZero (2 ^ e) := ⟨pow_ne_zero _ (by decide)⟩
  have : Nontrivial (ZMod (2 ^ e)) := ZMod.nontrivial_iff.mpr (by
    have := Nat.one_lt_pow (by omega : e ≠ 0) (by decide : 1 < 2)
    omega)
  have hmul : (j : ZMod (2 ^ e)) * (invMod e j : ZMod (2 ^ e)) = 1 := by
    unfold invMod
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one j hcop]
  have hlt : invMod e j < 2 ^ e := ZMod.val_lt _
  have hpos : 1 ≤ j * invMod e j := by
    by_contra h0
    have hz : j * invMod e j = 0 := by omega
    have h0' : ((j * invMod e j : ℕ) : ZMod (2 ^ e)) = 0 := by rw [hz, Nat.cast_zero]
    rw [Nat.cast_mul, hmul] at h0'
    exact one_ne_zero h0'
  have hdvd : 2 ^ e ∣ j * invMod e j - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_mul, hmul, Nat.cast_one, sub_self]
  have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hodd : invMod e j % 2 = 1 := by
    by_contra hne
    have h2m : 2 ∣ invMod e j := ⟨invMod e j / 2, by omega⟩
    have h2jm : 2 ∣ j * invMod e j := dvd_mul_of_dvd_right h2m j
    have h2sub : 2 ∣ j * invMod e j - 1 := h2dvd.trans hdvd
    have h2one : 2 ∣ j * invMod e j - (j * invMod e j - 1) := Nat.dvd_sub h2jm h2sub
    rw [show j * invMod e j - (j * invMod e j - 1) = 1 by omega] at h2one
    omega
  have hmem : invMod e j ∈ oddResidues e := by
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, hlt⟩, hodd⟩
  have hinv_inv : invMod e (invMod e j) = j := by
    have hcop2 : Nat.Coprime (invMod e j) (2 ^ e) := coprime_two_pow_of_odd e _ hodd
    have hmul2 : (invMod e j : ZMod (2 ^ e)) * (invMod e (invMod e j) : ZMod (2 ^ e)) = 1 := by
      nth_rw 2 [invMod]
      rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ hcop2]
    have hunit : IsUnit (invMod e j : ZMod (2 ^ e)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop2
    have hmod : (invMod e (invMod e j) : ZMod (2 ^ e)) = (j : ZMod (2 ^ e)) :=
      hunit.mul_left_cancel (by rw [hmul2, mul_comm, hmul])
    exact zmod_natCast_inj_lt (Nat.pow_pos (by decide)) (ZMod.val_lt _) hj'.1.2 hmod
  exact ⟨hmem, hmul, hinv_inv⟩

private lemma invMod_eq_self_iff {e j : ℕ} (he : 3 ≤ e) (hj : j ∈ oddResidues e) :
    invMod e j = j ↔ j ∈ selfInvSet e := by
  have hj' := hj
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hj'
  have ⟨_, hmul, _⟩ := invMod_props (by omega) hj
  rw [← sq_eq_one_mod_two_pow_iff e j he hj]
  constructor
  · intro heq
    have hmul' : (j : ZMod (2 ^ e)) * (j : ZMod (2 ^ e)) = 1 := by
      rw [← heq]
      nth_rw 1 [heq]
      exact hmul
    exact hmul'
  · intro hsq
    have hcop : Nat.Coprime j (2 ^ e) := coprime_two_pow_of_odd e j hj'.2
    have hunit : IsUnit (j : ZMod (2 ^ e)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have hmod : (invMod e j : ZMod (2 ^ e)) = (j : ZMod (2 ^ e)) :=
      hunit.mul_left_cancel (by rw [hmul, hsq])
    exact zmod_natCast_inj_lt (Nat.pow_pos (by decide)) (ZMod.val_lt _) hj'.1.2 hmod

private lemma invMod_sub_eq {e j : ℕ} (he : 1 ≤ e) (hj : j ∈ oddResidues e) :
    invMod e (2 ^ e - invMod e j) = 2 ^ e - j := by
  have hj' := hj
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hj'
  have ⟨hmem, hmul, _⟩ := invMod_props he hj
  have hmem' := hmem
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hmem'
  have heven : 2 ^ e % 2 = 0 := by
    rw [← Nat.sub_add_cancel he, pow_succ']; omega
  have hsub_mem : 2 ^ e - invMod e j ∈ oddResidues e := by
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have ⟨_, hmul2, _⟩ := invMod_props he hsub_mem
  have hcop : Nat.Coprime (2 ^ e - invMod e j) (2 ^ e) :=
    coprime_two_pow_of_odd e _ (by omega)
  have hunit : IsUnit ((2 ^ e - invMod e j : ℕ) : ZMod (2 ^ e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hmul3 : ((2 ^ e - invMod e j : ℕ) : ZMod (2 ^ e)) * ((2 ^ e - j : ℕ) : ZMod (2 ^ e)) = 1 := by
    rw [Nat.cast_sub hmem'.1.2.le, Nat.cast_sub hj'.1.2.le, ZMod.natCast_self, zero_sub, zero_sub,
      neg_mul_neg, mul_comm, hmul]
  have hmod : (invMod e (2 ^ e - invMod e j) : ZMod (2 ^ e)) = ((2 ^ e - j : ℕ) : ZMod (2 ^ e)) :=
    hunit.mul_left_cancel (by rw [hmul2, hmul3])
  exact zmod_natCast_inj_lt (Nat.pow_pos (by decide)) (ZMod.val_lt _) (by omega) hmod

theorem oddDoubleFact_mod_pow_two_succ (e : ℕ) (he : 3 ≤ e) :
    oddDoubleFact e ≡ 2 ^ e + 1 [MOD 2 ^ (e + 1)] := by
  classical
  rw [oddDoubleFact_eq_prod_oddResidues, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  have hsub := selfInvSet_subset_oddResidues e he
  rw [← Finset.prod_sdiff hsub, selfInvSet_prod_zmod e he]
  set R := oddResidues e \ selfInvSet e
  suffices hR : ∏ j ∈ R, (j : ZMod (2 ^ (e + 1))) = 1 by
    rw [hR, one_mul]
    push_cast
    rfl
  have hR_inv : ∀ j ∈ R, invMod e j ∈ R ∧ invMod e j ≠ j := by
    intro j hj
    simp only [R, Finset.mem_sdiff] at hj ⊢
    obtain ⟨hj1, hj2⟩ := hj
    have ⟨hmem, _, hinv⟩ := invMod_props (by omega) hj1
    have hne : invMod e j ≠ j := by rwa [ne_eq, invMod_eq_self_iff he hj1]
    have hnotin : invMod e j ∉ selfInvSet e := by
      intro hmem_s
      have := (invMod_eq_self_iff he hmem).mpr hmem_s
      rw [hinv] at this
      exact hne this.symm
    exact ⟨⟨hmem, hnotin⟩, hne⟩
  set R_lt := R.filter (fun j => j < invMod e j)
  set R_gt := R.filter (fun j => invMod e j < j)
  have hR_part : ∏ j ∈ R, (j : ZMod (2 ^ (e + 1))) =
      (∏ j ∈ R_lt, (j : ZMod (2 ^ (e + 1)))) * ∏ j ∈ R_gt, (j : ZMod (2 ^ (e + 1))) := by
    have hflt : R.filter (fun j => ¬ j < invMod e j) = R_gt := by
      ext j
      simp only [Finset.mem_filter, R_gt]
      constructor
      · rintro ⟨hjR, hnot⟩
        have hne := (hR_inv j hjR).2
        exact ⟨hjR, by omega⟩
      · rintro ⟨hjR, hgt⟩
        exact ⟨hjR, by omega⟩
    rw [← hflt]
    exact (Finset.prod_filter_mul_prod_filter_not R (fun j => j < invMod e j) _).symm
  have hR_gt_eq : ∏ j ∈ R_gt, (j : ZMod (2 ^ (e + 1))) =
      ∏ j ∈ R_lt, (invMod e j : ZMod (2 ^ (e + 1))) := by
    refine Finset.prod_bij (fun j _ => invMod e j) ?hi ?hinj ?hsurj ?hh
    · intro j hj
      simp only [R_gt, Finset.mem_filter] at hj
      have hjR := (Finset.mem_sdiff.mp hj.1).1
      have ⟨_, _, hinv⟩ := invMod_props (by omega) hjR
      simp only [R_lt, Finset.mem_filter]
      exact ⟨(hR_inv j hj.1).1, by rw [hinv]; exact hj.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [R_gt, Finset.mem_filter] at ha₁ ha₂
      have h1 := (Finset.mem_sdiff.mp ha₁.1).1
      have h2 := (Finset.mem_sdiff.mp ha₂.1).1
      have ⟨_, _, hi1⟩ := invMod_props (by omega) h1
      have ⟨_, _, hi2⟩ := invMod_props (by omega) h2
      rw [← hi1, ← hi2, heq]
    · intro b hb
      simp only [R_lt, Finset.mem_filter] at hb
      have hbR := (Finset.mem_sdiff.mp hb.1).1
      have ⟨_, _, hinv⟩ := invMod_props (by omega) hbR
      refine ⟨invMod e b, ?_, hinv⟩
      simp only [R_gt, Finset.mem_filter]
      exact ⟨(hR_inv b hb.1).1, by rw [hinv]; exact hb.2⟩
    · intro j hj
      simp only [R_gt, Finset.mem_filter] at hj
      have hjR := (Finset.mem_sdiff.mp hj.1).1
      have ⟨_, _, hinv⟩ := invMod_props (by omega) hjR
      rw [hinv]
  let pairProd : ℕ → ZMod (2 ^ (e + 1)) := fun j =>
    (j : ZMod (2 ^ (e + 1))) * (invMod e j : ZMod (2 ^ (e + 1)))
  rw [hR_part, hR_gt_eq, ← Finset.prod_mul_distrib]
  have hpair_cases : ∀ j ∈ oddResidues e,
      pairProd j = 1 ∨ pairProd j = ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) := by
    intro j hj
    have ⟨hmem_inv, hmul, _⟩ := invMod_props (by omega) hj
    have hj' := (Finset.mem_filter.mp hj).1
    have hm' := (Finset.mem_filter.mp hmem_inv).1
    simp only [Finset.mem_Ico] at hj' hm'
    have hpos : 1 ≤ j * invMod e j := by nlinarith
    have hmul_div : 2 ^ e ∣ j * invMod e j - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_mul, hmul, Nat.cast_one, sub_self]
    obtain ⟨q, hq⟩ := hmul_div
    have hj_eq : j * invMod e j = 2 ^ e * q + 1 := by omega
    have hpair : pairProd j = ((2 ^ e * q + 1 : ℕ) : ZMod (2 ^ (e + 1))) := by
      dsimp [pairProd]; rw [← Nat.cast_mul, hj_eq]
    rw [hpair]
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · left
      have hdvd : 2 ^ (e + 1) ∣ 2 ^ e * q := by
        obtain ⟨r, hr⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
        rw [hr, ← mul_assoc, mul_comm (2 ^ e) 2, ← pow_succ']
        exact dvd_mul_right _ _
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
    · right
      obtain ⟨r, hr⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
      have heq : 2 ^ e * q + 1 = 2 ^ (e + 1) * r + (2 ^ e + 1) := by
        rw [hr, pow_succ']; ring
      rw [heq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hz2e_z : (2 : ZMod (2 ^ (e + 1))) ^ (2 * e) = 0 :=
    zmod_two_pow_eq_zero (Nat.pow_dvd_pow 2 (by omega))
  have h2pow_z : 2 * (2 : ZMod (2 ^ (e + 1))) ^ e = 0 := by
    rw [← pow_succ']
    exact zmod_two_pow_eq_zero dvd_rfl
  have hz_sum_zero : ∀ a b : ℕ, 2 ∣ a + b →
      (2 : ZMod (2 ^ (e + 1))) ^ e * ((b : ZMod (2 ^ (e + 1))) + (a : ZMod (2 ^ (e + 1)))) = 0 := by
    intro a b ⟨t, ht⟩
    have hab : (b : ZMod (2 ^ (e + 1))) + (a : ZMod (2 ^ (e + 1))) =
        (2 : ZMod (2 ^ (e + 1))) * (t : ZMod (2 ^ (e + 1))) := by
      have : ((a + b : ℕ) : ZMod (2 ^ (e + 1))) = ((2 * t : ℕ) : ZMod (2 ^ (e + 1))) := by rw [ht]
      push_cast at this
      linear_combination this
    rw [hab, ← mul_assoc, mul_comm ((2 : ZMod (2 ^ (e + 1))) ^ e) 2, h2pow_z, zero_mul]
  set P := R_lt.filter (fun j => pairProd j ≠ 1)
  have hP_split : ∏ j ∈ R_lt, pairProd j = ∏ j ∈ P, pairProd j := by
    rw [← Finset.prod_filter_mul_prod_filter_not R_lt (fun j => pairProd j ≠ 1) pairProd]
    have htriv : ∏ j ∈ R_lt.filter (fun j => ¬ pairProd j ≠ 1), pairProd j = 1 :=
      Finset.prod_eq_one fun j hj => by
        simpa using (Finset.mem_filter.mp hj).2
    rw [htriv, mul_one]
  rw [hP_split]
  refine Finset.prod_involution (fun j _ => 2 ^ e - invMod e j) ?hg1 ?hg3 ?hg_mem ?hg4
  · intro j hj
    simp only [P, Finset.mem_filter, R_lt] at hj
    have hjR := (Finset.mem_sdiff.mp hj.1.1).1
    have hP1 : pairProd j = ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) :=
      (hpair_cases j hjR).resolve_left hj.2
    have hmem_inv := (invMod_props (by omega) hjR).1
    have hj_lt := (Finset.mem_filter.mp hjR).1
    have hm_lt := (Finset.mem_filter.mp hmem_inv).1
    simp only [Finset.mem_Ico] at hj_lt hm_lt
    have hodd_j := (Finset.mem_filter.mp hjR).2
    have hodd_m := (Finset.mem_filter.mp hmem_inv).2
    have hz_sum := hz_sum_zero j (invMod e j) ⟨(j + invMod e j) / 2, by omega⟩
    have hsub_eq : pairProd (2 ^ e - invMod e j) = pairProd j := by
      dsimp [pairProd]
      rw [invMod_sub_eq (by omega) hjR, Nat.cast_sub hm_lt.2.le, Nat.cast_sub hj_lt.2.le]
      push_cast
      have hsq2e : (2 : ZMod (2 ^ (e + 1))) ^ e * (2 : ZMod (2 ^ (e + 1))) ^ e = 0 := by
        rw [← pow_add, ← two_mul]; exact hz2e_z
      calc ((2 : ZMod (2 ^ (e + 1))) ^ e - invMod e j) * ((2 : ZMod (2 ^ (e + 1))) ^ e - j)
          = (2 : ZMod (2 ^ (e + 1))) ^ e * (2 : ZMod (2 ^ (e + 1))) ^ e -
              (2 : ZMod (2 ^ (e + 1))) ^ e * ((invMod e j : ZMod (2 ^ (e + 1))) + j) +
              j * invMod e j := by ring
        _ = (j : ZMod (2 ^ (e + 1))) * (invMod e j : ZMod (2 ^ (e + 1))) := by
            rw [hsq2e, hz_sum, sub_zero, zero_add]
    rw [hsub_eq, hP1]
    push_cast
    calc ((2 : ZMod (2 ^ (e + 1))) ^ e + 1) * ((2 : ZMod (2 ^ (e + 1))) ^ e + 1)
        = (2 : ZMod (2 ^ (e + 1))) ^ e * (2 : ZMod (2 ^ (e + 1))) ^ e +
            2 * (2 : ZMod (2 ^ (e + 1))) ^ e + 1 := by ring
      _ = 1 := by rw [show (2 : ZMod (2 ^ (e + 1))) ^ e * (2 : ZMod (2 ^ (e + 1))) ^ e = 0 by
            rw [← pow_add, ← two_mul]; exact hz2e_z, h2pow_z, zero_add, zero_add]
  · intro j hj hne1 heq
    simp only [P, Finset.mem_filter, R_lt] at hj
    have hjR := (Finset.mem_sdiff.mp hj.1.1).1
    have hP1 : pairProd j = ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) :=
      (hpair_cases j hjR).resolve_left hj.2
    have hm_lt := (Finset.mem_filter.mp (invMod_props (by omega) hjR).1).1
    simp only [Finset.mem_Ico] at hm_lt
    have hinv_eq : invMod e j = 2 ^ e - j := by omega
    have hj_le : j ≤ 2 ^ e := ((Finset.mem_filter.mp hjR).1 |> Finset.mem_Ico.mp).2.le
    have hmod_z : ((2 : ℤ) ^ (e + 1)) ∣ (j : ℤ) * ((2 : ℤ) ^ e - j) - ((2 : ℤ) ^ e + 1) := by
      have hcast : ((j * (2 ^ e - j) : ℕ) : ZMod (2 ^ (e + 1))) =
          ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) := by
        simpa [pairProd, hinv_eq, Nat.cast_mul] using hP1
      have heqZ : ((j * (2 ^ e - j) : ℕ) : ℤ) = (j : ℤ) * ((2 : ℤ) ^ e - j) := by
        rw [Nat.cast_mul, Nat.cast_sub hj_le]; push_cast; rfl
      have heqZ2 : ((2 ^ e + 1 : ℕ) : ℤ) = (2 : ℤ) ^ e + 1 := by push_cast; rfl
      rw [← heqZ, ← heqZ2, show (2 : ℤ) ^ (e + 1) = ((2 ^ (e + 1) : ℕ) : ℤ) by push_cast; rfl,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast,
        sub_self]
    have h8 : (8 : ℤ) ∣ (j : ℤ) * ((2 : ℤ) ^ e - j) - ((2 : ℤ) ^ e + 1) :=
      (show (8 : ℤ) ∣ (2 : ℤ) ^ (e + 1) by
        rw [show (8 : ℤ) = 2 ^ 3 by decide]
        exact pow_dvd_pow 2 (by omega)).trans hmod_z
    have h8e : (8 : ℤ) ∣ (2 : ℤ) ^ e := by
      rw [show (8 : ℤ) = 2 ^ 3 by decide]
      exact pow_dvd_pow 2 he
    have h8sq : (8 : ℤ) ∣ (j : ℤ) * (j : ℤ) + 1 := by
      have hid : -((j : ℤ) * (j : ℤ) + 1) =
          ((j : ℤ) * ((2 : ℤ) ^ e - j) - ((2 : ℤ) ^ e + 1)) - ((j : ℤ) - 1) * (2 : ℤ) ^ e := by ring
      exact dvd_neg.mp (hid ▸ dvd_sub h8 (dvd_mul_of_dvd_right h8e _))
    have h8nat : 8 ∣ j * j + 1 := by
      rw [← Int.natCast_dvd_natCast]
      push_cast
      exact h8sq
    have hodd : j % 2 = 1 := (Finset.mem_filter.mp hjR).2
    have hr : j % 8 = 1 ∨ j % 8 = 3 ∨ j % 8 = 5 ∨ j % 8 = 7 := by omega
    have hmod8 : (j * j + 1) % 8 = 2 := by
      rw [Nat.add_mod, Nat.mul_mod]
      rcases hr with h | h | h | h <;> simp [h]
    omega
  · intro j hj
    simp only [P, Finset.mem_filter, R_lt] at hj
    have hjR := (Finset.mem_sdiff.mp hj.1.1).1
    have hmem_inv := (invMod_props (by omega) hjR).1
    have hj_lt := (Finset.mem_filter.mp hjR).1
    have hm_lt := (Finset.mem_filter.mp hmem_inv).1
    simp only [Finset.mem_Ico] at hj_lt hm_lt
    have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']; omega
    have hodd_j := (Finset.mem_filter.mp hjR).2
    have hodd_m := (Finset.mem_filter.mp hmem_inv).2
    have hsub_mem : 2 ^ e - invMod e j ∈ oddResidues e := by
      simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hnot_s : 2 ^ e - invMod e j ∉ selfInvSet e := by
      rw [selfInvSet_sub_mem_iff e _ he hm_lt.2.le]
      exact (Finset.mem_sdiff.mp (hR_inv j hj.1.1).1).2
    have hsub_R : 2 ^ e - invMod e j ∈ R := Finset.mem_sdiff.mpr ⟨hsub_mem, hnot_s⟩
    have hlt_new : 2 ^ e - invMod e j < invMod e (2 ^ e - invMod e j) := by
      rw [invMod_sub_eq (by omega) hjR]
      have := hj.1.2
      omega
    have hP_new : pairProd (2 ^ e - invMod e j) = ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) := by
      have hP1 : pairProd j = ((2 ^ e + 1 : ℕ) : ZMod (2 ^ (e + 1))) :=
        (hpair_cases j hjR).resolve_left hj.2
      have hz_sum := hz_sum_zero j (invMod e j) ⟨(j + invMod e j) / 2, by omega⟩
      dsimp [pairProd] at hP1 ⊢
      rw [invMod_sub_eq (by omega) hjR, Nat.cast_sub hm_lt.2.le, Nat.cast_sub hj_lt.2.le]
      push_cast
      have hsq2e : (2 : ZMod (2 ^ (e + 1))) ^ e * (2 : ZMod (2 ^ (e + 1))) ^ e = 0 := by
        rw [← pow_add, ← two_mul]; exact hz2e_z
      calc ((2 : ZMod (2 ^ (e + 1))) ^ e - invMod e j) * ((2 : ZMod (2 ^ (e + 1))) ^ e - j)
          = (2 : ZMod (2 ^ (e + 1))) ^ e * (2 : ZMod (2 ^ (e + 1))) ^ e -
              (2 : ZMod (2 ^ (e + 1))) ^ e * ((invMod e j : ZMod (2 ^ (e + 1))) + j) +
              j * invMod e j := by ring
        _ = (2 : ZMod (2 ^ (e + 1))) ^ e + 1 := by
            rw [hsq2e, hz_sum, sub_zero, zero_add, hP1]; push_cast; rfl
    have hne1_new : pairProd (2 ^ e - invMod e j) ≠ 1 := by
      rw [hP_new]
      intro h1
      have hdvd : 2 ^ (e + 1) ∣ 2 ^ e := by
        rw [← ZMod.natCast_eq_zero_iff]
        have := congrArg (fun x : ZMod (2 ^ (e + 1)) => x - 1) h1
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hle := Nat.le_of_dvd (Nat.one_le_two_pow) hdvd
      have hlt : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    simp only [P, Finset.mem_filter, R_lt]
    exact ⟨⟨hsub_R, hlt_new⟩, hne1_new⟩
  · intro j hj
    simp only [P, Finset.mem_filter, R_lt] at hj
    have hjR := (Finset.mem_sdiff.mp hj.1.1).1
    have hj_lt := (Finset.mem_filter.mp hjR).1
    simp only [Finset.mem_Ico] at hj_lt
    rw [invMod_sub_eq (by omega) hjR]
    omega

/-! ### Proposition 9: Shortcut `oddProd (2^e + 1) (2^(e+1) - 1) ≡ (2^e - 1)!! [MOD 2^(2e)]` -/

lemma oddProd_shift_eq_prod_add (e : ℕ) (he : 1 ≤ e) :
    oddProd (2 ^ e + 1) (2 ^ (e + 1) - 1) = ∏ i ∈ oddResidues e, (2 ^ e + i) := by
  unfold oddProd oddResidues
  have heven : 2 ^ e % 2 = 0 := by
    rw [← Nat.sub_add_cancel he, pow_succ']; omega
  refine Finset.prod_bij (fun j _ => j - 2 ^ e) ?hi ?hinj ?hsurj ?hh
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hb ⊢
    have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
    refine ⟨2 ^ e + b, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    omega

theorem oddProd_shift_mod_two_mul (e : ℕ) (he : 2 ≤ e) :
    oddProd (2 ^ e + 1) (2 ^ (e + 1) - 1) ≡ oddDoubleFact e [MOD 2 ^ (2 * e)] := by
  classical
  rw [oddProd_shift_eq_prod_add e (by omega), oddDoubleFact_eq_prod_oddResidues,
    ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [Finset.prod_add (f := fun _ : ℕ => (2 : ZMod (2 ^ (2 * e))) ^ e)
    (g := fun i : ℕ => (i : ZMod (2 ^ (2 * e)))) (s := oddResidues e)]
  set S := oddResidues e
  let F : Finset ℕ → ZMod (2 ^ (2 * e)) := fun t =>
    (∏ _i ∈ t, (2 : ZMod (2 ^ (2 * e))) ^ e) * ∏ i ∈ S \ t, (i : ZMod (2 ^ (2 * e)))
  have hpart : ∑ t ∈ S.powerset, F t =
      F ∅ + (∑ t ∈ S.powerset.filter (fun t => t.card = 1), F t) +
        ∑ t ∈ S.powerset.filter (fun t => 2 ≤ t.card), F t := by
    have hsplit1 : ∑ t ∈ S.powerset, F t =
        (∑ t ∈ S.powerset.filter (fun t => t.card ≤ 1), F t) +
          ∑ t ∈ S.powerset.filter (fun t => ¬ t.card ≤ 1), F t :=
      (Finset.sum_filter_add_sum_filter_not S.powerset (fun t => t.card ≤ 1) F).symm
    have hsplit0 : ∑ t ∈ S.powerset.filter (fun t => t.card ≤ 1), F t =
        (∑ t ∈ (S.powerset.filter (fun t => t.card ≤ 1)).filter (fun t => t.card = 0), F t) +
          ∑ t ∈ (S.powerset.filter (fun t => t.card ≤ 1)).filter (fun t => t.card ≠ 0), F t :=
      (Finset.sum_filter_add_sum_filter_not _ (fun t => t.card = 0) F).symm
    have hflt0 : (S.powerset.filter (fun t => t.card ≤ 1)).filter (fun t => t.card = 0) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; simp
    have hflt1 : (S.powerset.filter (fun t => t.card ≤ 1)).filter (fun t => t.card ≠ 0) =
        S.powerset.filter (fun t => t.card = 1) := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ht, h1⟩, h0⟩ => ⟨ht, by omega⟩, fun ⟨ht, h1⟩ => ⟨⟨ht, by omega⟩, by omega⟩⟩
    have hflt2 : S.powerset.filter (fun t => ¬ t.card ≤ 1) =
        S.powerset.filter (fun t => 2 ≤ t.card) := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨ht, h⟩ => ⟨ht, by omega⟩, fun ⟨ht, h⟩ => ⟨ht, by omega⟩⟩
    rw [hsplit1, hsplit0, hflt0, Finset.sum_singleton, hflt1, hflt2]
  have hF0 : F ∅ = ∏ i ∈ S, (i : ZMod (2 ^ (2 * e))) := by simp [F]
  have hF2 : ∑ t ∈ S.powerset.filter (fun t => 2 ≤ t.card), F t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hcard : 2 ≤ t.card := (Finset.mem_filter.mp ht).2
    have hpow0 : ∏ _i ∈ t, (2 : ZMod (2 ^ (2 * e))) ^ e = 0 := by
      rw [Finset.prod_const, ← pow_mul]
      exact zmod_two_pow_eq_zero (Nat.pow_dvd_pow 2 (by nlinarith))
    dsimp [F]
    rw [hpow0, zero_mul]
  have hF1 : ∑ t ∈ S.powerset.filter (fun t => t.card = 1), F t =
      ∑ i ∈ S, (2 : ZMod (2 ^ (2 * e))) ^ e * ∏ j ∈ S.erase i, (j : ZMod (2 ^ (2 * e))) := by
    symm
    refine Finset.sum_bij (fun i _ => {i}) ?hi ?hinj ?hsurj ?hh
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
        Finset.card_singleton, and_true]
      exact hi
    · intro a₁ _ a₂ _ heq
      exact Finset.singleton_injective heq
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powerset] at ht
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp ht.2
      exact ⟨i, ht.1 (hi_eq ▸ Finset.mem_singleton_self i), hi_eq.symm⟩
    · intro i _
      dsimp [F]
      simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
  have hsum1_zero :
      ∑ i ∈ S, (2 : ZMod (2 ^ (2 * e))) ^ e * ∏ j ∈ S.erase i, (j : ZMod (2 ^ (2 * e))) = 0 := by
    refine Finset.sum_involution (fun i _ => 2 ^ e - i) ?hg1 ?hg3 ?hg_mem ?hg4
    · intro i hi
      have hi' := hi
      simp only [S, oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
      have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']; omega
      have hsub_mem : 2 ^ e - i ∈ S := by
        simp only [S, oddResidues, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      have h4 : 4 ∣ 2 ^ e := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.pow_dvd_pow 2 he
      have hne : 2 ^ e - i ≠ i := by omega
      have hmem_erase1 : 2 ^ e - i ∈ S.erase i := Finset.mem_erase.mpr ⟨hne, hsub_mem⟩
      have hmem_erase2 : i ∈ S.erase (2 ^ e - i) := Finset.mem_erase.mpr ⟨hne.symm, hi⟩
      rw [← Finset.mul_prod_erase (S.erase i) (fun j => (j : ZMod (2 ^ (2 * e)))) hmem_erase1]
      rw [← Finset.mul_prod_erase (S.erase (2 ^ e - i)) (fun j => (j : ZMod (2 ^ (2 * e)))) hmem_erase2]
      have herase_eq : (S.erase i).erase (2 ^ e - i) = (S.erase (2 ^ e - i)).erase i := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [herase_eq]
      set P := ∏ j ∈ (S.erase (2 ^ e - i)).erase i, (j : ZMod (2 ^ (2 * e)))
      have hadd : (2 : ZMod (2 ^ (2 * e))) ^ e * (((2 ^ e - i : ℕ) : ZMod (2 ^ (2 * e))) * P) +
          (2 : ZMod (2 ^ (2 * e))) ^ e * ((i : ZMod (2 ^ (2 * e))) * P) =
          (((2 ^ e * (2 ^ e - i + i) : ℕ) : ZMod (2 ^ (2 * e)))) * P := by
        push_cast; ring
      rw [hadd, show 2 ^ e - i + i = 2 ^ e by omega, ← Nat.pow_add, ← two_mul, ZMod.natCast_self,
        zero_mul]
    · intro i hi _
      have hi' := hi
      simp only [S, oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
      have h4 : 4 ∣ 2 ^ e := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.pow_dvd_pow 2 he
      omega
    · intro i hi
      have hi' := hi
      simp only [S, oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
      have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']; omega
      simp only [S, oddResidues, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi' := hi
      simp only [S, oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
      omega
  rw [hpart, hF0, hF2, add_zero, hF1, hsum1_zero, add_zero]

end OddPartTwoPowFact
