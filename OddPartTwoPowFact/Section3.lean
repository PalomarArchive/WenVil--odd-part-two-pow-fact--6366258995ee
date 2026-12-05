module

public import OddPartTwoPowFact.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 3: Symmetrized Sums, Theorem 16, and Corollary 17 (Davis 2026)

This module develops the division-free integer modular machinery for Section 3:
1. Cardinalities of `oddResidues e` and `quadResSet e`.
2. Generic `c`-to-1 fiber identity `sum_erase_fiber_const` for `∑ a ∈ A, ∏ x ∈ A.erase a, v (g x)`.
3. **Lemma 18** (`lem18_sigmaHat1`): `∑ i ∈ S_e, ∏ k ∈ S_e.erase i, k ≡ 2^(2e-2) [ZMOD 2^(2e-1)]` for `e ≥ 2`.
4. **Lemma 20** (`lem20_sqMod_four_to_one`), **Lemma 21** (`lem21_quadRes_sum`), and **Proposition 22** (`prop22_sum_sq_mod`).
5. **Lemma 19** (`lem19_sigmaHat2`): `sigmaHat2 S_e ≡ 2^(e-2) [ZMOD 2^(e-1)]` for `e ≥ 2`.
6. **Theorem 16** (`thm16_proof`) and **Corollary 17** (`cor17_proof`).
-/

namespace OddPartTwoPowFact

open scoped BigOperators Nat

/-! ### Cardinalities and generic `c`-to-1 fiber collapse -/

lemma oddResidues_card (e : ℕ) (he : 1 ≤ e) :
    (oddResidues e).card = 2 ^ (e - 1) := by
  have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
  rw [← Finset.card_range (2 ^ (e - 1))]
  symm
  refine Finset.card_bij (fun k _ => 2 * k + 1) ?hi ?hinj ?hsurj
  · intro k hk
    rw [Finset.mem_range] at hk
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a₁ _ a₂ _ h
    omega
  · intro j hj
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩

def quadResSet (e : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ e)).filter (fun q => q % 8 = 1)

lemma quadResSet_card (e : ℕ) (he : 3 ≤ e) :
    (quadResSet e).card = 2 ^ (e - 3) := by
  have h2e : 2 ^ e = 8 * 2 ^ (e - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (e - 3) = e by omega]
  rw [← Finset.card_range (2 ^ (e - 3))]
  symm
  refine Finset.card_bij (fun k _ => 8 * k + 1) ?hi ?hinj ?hsurj
  · intro k hk
    rw [Finset.mem_range] at hk
    simp only [quadResSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro a₁ _ a₂ _ h
    omega
  · intro q hq
    simp only [quadResSet, Finset.mem_filter, Finset.mem_range] at hq
    refine ⟨q / 8, Finset.mem_range.mpr (by omega), by omega⟩

private lemma prod_odd_mod_two_aux (s : Finset ℕ) (hs : ∀ r ∈ s, r % 2 = 1) :
    (∏ r ∈ s, r) % 2 = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
      ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))]

private lemma quadResSet_prod_odd (e : ℕ) : (∏ r ∈ quadResSet e, r) % 2 = 1 :=
  prod_odd_mod_two_aux (quadResSet e) fun r hr => by
    have := (Finset.mem_filter.mp hr).2; omega

private lemma sum_erase_fiber_const {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing R]
    (A : Finset ι) (B : Finset κ) (g : ι → κ) (v : κ → R) (c : ℕ)
    (hc : 1 ≤ c) (hmap : ∀ a ∈ A, g a ∈ B)
    (hcard : ∀ b ∈ B, (A.filter (fun a => g a = b)).card = c) :
    ∑ a ∈ A, ∏ x ∈ A.erase a, v (g x) =
      (c : R) * (∏ b ∈ B, v b) ^ (c - 1) * ∑ b ∈ B, ∏ y ∈ B.erase b, v y := by
  have hterm : ∀ a ∈ A,
      ∏ x ∈ A.erase a, v (g x) = (∏ b ∈ B, v b) ^ (c - 1) * ∏ y ∈ B.erase (g a), v y := by
    intro a ha
    have hmap' : ∀ x ∈ A.erase a, g x ∈ B := fun x hx => hmap x (Finset.mem_of_mem_erase hx)
    rw [← Finset.prod_fiberwise_of_maps_to' hmap' v]
    have hfib : ∀ b ∈ B, ∏ x ∈ A.erase a with g x = b, v b =
        if b = g a then v b ^ (c - 1) else v b ^ c := by
      intro b hb
      rw [Finset.prod_const]
      have hflt : {x ∈ A.erase a | g x = b} = {x ∈ A | g x = b}.erase a := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hflt]
      split_ifs with hbg
      · subst hbg
        have hmem : a ∈ {x ∈ A | g x = g a} := Finset.mem_filter.mpr ⟨ha, rfl⟩
        rw [Finset.card_erase_of_mem hmem, hcard _ hb]
      · have hnot : a ∉ {x ∈ A | g x = b} := by
          simp only [Finset.mem_filter, not_and]
          intro _; exact Ne.symm hbg
        rw [Finset.erase_eq_self.mpr hnot, hcard b hb]
    rw [Finset.prod_congr rfl hfib]
    have hlhs : ∏ b ∈ B, (if b = g a then v b ^ (c - 1) else v b ^ c) =
        v (g a) ^ (c - 1) * ∏ b ∈ B.erase (g a), v b ^ c := by
      rw [← Finset.mul_prod_erase B _ (hmap a ha)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      simp [Finset.ne_of_mem_erase hb]
    have hrhs : (∏ b ∈ B, v b) ^ (c - 1) * ∏ y ∈ B.erase (g a), v y =
        v (g a) ^ (c - 1) * ∏ b ∈ B.erase (g a), v b ^ c := by
      rw [← Finset.prod_pow, ← Finset.mul_prod_erase B (fun b => v b ^ (c - 1)) (hmap a ha),
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← pow_succ, Nat.sub_add_cancel hc]
    exact hlhs.trans hrhs.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun b => ∏ y ∈ B.erase b, v y)]
  have hfib_sum : ∀ b ∈ B, ∑ _a ∈ A with g _a = b, ∏ y ∈ B.erase b, v y =
      (c : R) * ∏ y ∈ B.erase b, v y := by
    intro b hb
    rw [Finset.sum_const, hcard b hb, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib_sum, ← Finset.mul_sum]
  ring

/-! ### Lemma 18: `σ̂₁(S_e) ≡ 2^(2e-2) [ZMOD 2^(2e-1)]` -/

def sigmaHat1 (s : Finset ℕ) : ℤ :=
  ∑ i ∈ s, ∏ k ∈ s.erase i, (k : ℤ)

private lemma oddResidues_succ_split (e : ℕ) (he : 1 ≤ e) :
    oddResidues (e + 1) = oddResidues e ∪ (oddResidues e).image (fun k => 2 ^ e + k) := by
  have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel he, pow_succ']; omega
  have h2e : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
  ext x
  simp only [Finset.mem_union, Finset.mem_image, oddResidues, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hxodd⟩
    by_cases hlt : x < 2 ^ e
    · exact Or.inl ⟨⟨hx1, hlt⟩, hxodd⟩
    · refine Or.inr ⟨x - 2 ^ e, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · rintro (⟨⟨hx1, hx2⟩, hxodd⟩ | ⟨k, ⟨⟨hk1, hk2⟩, hkodd⟩, rfl⟩)
    · exact ⟨⟨hx1, by omega⟩, hxodd⟩
    · exact ⟨⟨by omega, by omega⟩, by omega⟩

def halfSumH (e : ℕ) : ℤ :=
  ∑ i ∈ oddResidues (e - 1), ∏ k ∈ ((oddResidues e).erase i).erase (2 ^ e - i), (k : ℤ)

private lemma sigmaHat1_eq_pow_mul_halfSumH (e : ℕ) (he : 2 ≤ e) :
    sigmaHat1 (oddResidues e) = (2 : ℤ) ^ e * halfSumH e := by
  have hhalf_lt : ∀ i ∈ oddResidues (e - 1), i < 2 ^ (e - 1) := by
    intro i hi
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
  have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have heven : 2 ^ e % 2 = 0 := by omega
  have hsub_mem : ∀ i ∈ oddResidues (e - 1), 2 ^ e - i ∈ oddResidues e ∧ 2 ^ (e - 1) < 2 ^ e - i := by
    intro i hi
    have hi' := hi
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hsplit : oddResidues e = oddResidues (e - 1) ∪ (oddResidues (e - 1)).image (fun i => 2 ^ e - i) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, oddResidues, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxodd⟩
      by_cases hlt : x < 2 ^ (e - 1)
      · exact Or.inl ⟨⟨hx1, hlt⟩, hxodd⟩
      · have hne : x ≠ 2 ^ (e - 1) := by
          have : 2 ^ (e - 1) % 2 = 0 := by
            rw [← Nat.sub_add_cancel (by omega : 1 ≤ e - 1), pow_succ']; omega
          omega
        exact Or.inr ⟨2 ^ e - x, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro (⟨⟨hx1, hx2⟩, hxodd⟩ | ⟨y, ⟨⟨hy1, hy2⟩, hyodd⟩, rfl⟩)
      · exact ⟨⟨hx1, by omega⟩, hxodd⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint (oddResidues (e - 1)) ((oddResidues (e - 1)).image (fun i => 2 ^ e - i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, hy, heq⟩ := hx2
    have := hhalf_lt x hx1
    have := (hsub_mem y hy).2
    omega
  have himg : ∑ x ∈ (oddResidues (e - 1)).image (fun i => 2 ^ e - i),
        ∏ k ∈ (oddResidues e).erase x, (k : ℤ) =
      ∑ i ∈ oddResidues (e - 1), ∏ k ∈ (oddResidues e).erase (2 ^ e - i), (k : ℤ) := by
    rw [Finset.sum_image]
    intro a₁ ha₁ a₂ ha₂ heq
    dsimp only at heq
    have hlt_pow : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha₁).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha₂).1).2
    omega
  unfold sigmaHat1 halfSumH
  nth_rw 1 [hsplit]
  rw [Finset.sum_union hdisj, himg, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := hi
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
  have hi_mem : i ∈ oddResidues e := by
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hi'.1.1, by omega⟩, hi'.2⟩
  have hsi := (hsub_mem i hi).1
  have hne : 2 ^ e - i ≠ i := by omega
  have hm1 : 2 ^ e - i ∈ (oddResidues e).erase i := Finset.mem_erase.mpr ⟨hne, hsi⟩
  have hm2 : i ∈ (oddResidues e).erase (2 ^ e - i) := Finset.mem_erase.mpr ⟨hne.symm, hi_mem⟩
  rw [← Finset.mul_prod_erase ((oddResidues e).erase i) (fun k => (k : ℤ)) hm1]
  rw [← Finset.mul_prod_erase ((oddResidues e).erase (2 ^ e - i)) (fun k => (k : ℤ)) hm2]
  have herase : ((oddResidues e).erase (2 ^ e - i)).erase i = ((oddResidues e).erase i).erase (2 ^ e - i) := by
    ext x; simp only [Finset.mem_erase]; tauto
  rw [herase]
  set P := ∏ k ∈ ((oddResidues e).erase i).erase (2 ^ e - i), (k : ℤ)
  have hsum_coef : ((2 ^ e - i : ℕ) : ℤ) + (i : ℤ) = (2 : ℤ) ^ e := by
    rw [Nat.cast_sub (by omega : i ≤ 2 ^ e)]; push_cast; ring
  calc ((2 ^ e - i : ℕ) : ℤ) * P + (i : ℤ) * P
      = (((2 ^ e - i : ℕ) : ℤ) + (i : ℤ)) * P := by ring
    _ = (2 : ℤ) ^ e * P := by rw [hsum_coef]

private lemma halfSumH_mod (e : ℕ) (he : 2 ≤ e) :
    (halfSumH e : ZMod (2 ^ (e - 1))) = (2 : ZMod (2 ^ (e - 1))) ^ (e - 2) := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [show e + 1 - 1 = e by omega, show e + 1 - 2 = e - 1 by omega]
    have hterm : ∀ i ∈ oddResidues e,
        ∏ k ∈ ((oddResidues (e + 1)).erase i).erase (2 ^ (e + 1) - i), (k : ZMod (2 ^ e)) =
          (oddDoubleFact e : ZMod (2 ^ e)) *
            ∏ k ∈ ((oddResidues e).erase i).erase (2 ^ e - i), (k : ZMod (2 ^ e)) := by
      intro i hi
      have hi' := hi
      simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
      have h2e : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
      have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']; omega
      have hsub_e : 2 ^ e - i ∈ oddResidues e := by
        simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hpart_s :
          ((oddResidues (e + 1)).erase i).erase (2 ^ (e + 1) - i) =
            (oddResidues e).erase i ∪ ((oddResidues e).erase (2 ^ e - i)).image (fun k => 2 ^ e + k) := by
        rw [oddResidues_succ_split e (by omega)]
        ext x
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, oddResidues,
          Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨hxne1, hxne2, hx_mem⟩
          rcases hx_mem with hx_lo | ⟨k, hk_lo, rfl⟩
          · exact Or.inl ⟨hxne2, hx_lo⟩
          · refine Or.inr ⟨k, ⟨?_, hk_lo⟩, rfl⟩
            omega
        · rintro (⟨hxne, hx_lo⟩ | ⟨k, ⟨hkne, hk_lo⟩, rfl⟩)
          · exact ⟨by omega, hxne, Or.inl hx_lo⟩
          · exact ⟨by omega, by omega, Or.inr ⟨k, hk_lo, rfl⟩⟩
      have hdisj : Disjoint ((oddResidues e).erase i)
          (((oddResidues e).erase (2 ^ e - i)).image (fun k => 2 ^ e + k)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx2
        obtain ⟨k, _, rfl⟩ := hx2
        have hx_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx1)).1).2
        omega
      rw [hpart_s, Finset.prod_union hdisj]
      have himg_prod :
          ∏ x ∈ ((oddResidues e).erase (2 ^ e - i)).image (fun k : ℕ => 2 ^ e + k), (x : ZMod (2 ^ e)) =
            ∏ k ∈ (oddResidues e).erase (2 ^ e - i), (k : ZMod (2 ^ e)) := by
        calc ∏ x ∈ ((oddResidues e).erase (2 ^ e - i)).image (fun k : ℕ => 2 ^ e + k), (x : ZMod (2 ^ e))
            = ∏ k ∈ (oddResidues e).erase (2 ^ e - i), ((2 ^ e + k : ℕ) : ZMod (2 ^ e)) :=
              Finset.prod_image (fun a _ b _ hab => by omega)
          _ = ∏ k ∈ (oddResidues e).erase (2 ^ e - i), (k : ZMod (2 ^ e)) :=
              Finset.prod_congr rfl fun k _ => by rw [Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [himg_prod]
      have h4 : 4 ∣ 2 ^ e := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 he
      have hne : 2 ^ e - i ≠ i := by omega
      have hm1 : 2 ^ e - i ∈ (oddResidues e).erase i := Finset.mem_erase.mpr ⟨hne, hsub_e⟩
      have hm2 : i ∈ (oddResidues e).erase (2 ^ e - i) := Finset.mem_erase.mpr ⟨hne.symm, hi⟩
      rw [← Finset.mul_prod_erase ((oddResidues e).erase i) (fun k => (k : ZMod (2 ^ e))) hm1]
      rw [← Finset.mul_prod_erase ((oddResidues e).erase (2 ^ e - i)) (fun k => (k : ZMod (2 ^ e))) hm2]
      have herase : ((oddResidues e).erase (2 ^ e - i)).erase i =
          ((oddResidues e).erase i).erase (2 ^ e - i) := by
        ext x; simp only [Finset.mem_erase]; tauto
      rw [herase]
      set U := ∏ k ∈ ((oddResidues e).erase i).erase (2 ^ e - i), (k : ZMod (2 ^ e))
      have hod : (oddDoubleFact e : ZMod (2 ^ e)) =
          (i : ZMod (2 ^ e)) * ((2 ^ e - i : ℕ) : ZMod (2 ^ e)) * U := by
        rw [oddDoubleFact_eq_prod_oddResidues]
        push_cast
        rw [← Finset.mul_prod_erase (oddResidues e) (fun k => (k : ZMod (2 ^ e))) hi]
        rw [← Finset.mul_prod_erase ((oddResidues e).erase i) (fun k => (k : ZMod (2 ^ e))) hm1]
        ring
      rw [hod]
      ring
    have hstep : (halfSumH (e + 1) : ZMod (2 ^ e)) =
        (oddDoubleFact e : ZMod (2 ^ e)) * (2 : ZMod (2 ^ e)) * (halfSumH e : ZMod (2 ^ e)) := by
      unfold halfSumH
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hhalf_lt : ∀ i ∈ oddResidues (e - 1), i < 2 ^ (e - 1) := fun i hi =>
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
      have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have heven : 2 ^ e % 2 = 0 := by omega
      have hsplit : oddResidues e =
          oddResidues (e - 1) ∪ (oddResidues (e - 1)).image (fun i => 2 ^ e - i) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, oddResidues, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hxodd⟩
          by_cases hlt : x < 2 ^ (e - 1)
          · exact Or.inl ⟨⟨hx1, hlt⟩, hxodd⟩
          · have hne : x ≠ 2 ^ (e - 1) := by
              have : 2 ^ (e - 1) % 2 = 0 := by
                rw [← Nat.sub_add_cancel (by omega : 1 ≤ e - 1), pow_succ']; omega
              omega
            exact Or.inr ⟨2 ^ e - x, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · rintro (⟨⟨hx1, hx2⟩, hxodd⟩ | ⟨y, ⟨⟨hy1, hy2⟩, hyodd⟩, rfl⟩)
          · exact ⟨⟨hx1, by omega⟩, hxodd⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hdisj : Disjoint (oddResidues (e - 1)) ((oddResidues (e - 1)).image (fun i => 2 ^ e - i)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx2
        obtain ⟨y, hy, heq⟩ := hx2
        have hx_lt := hhalf_lt x hx1
        have hy_lt := hhalf_lt y hy
        omega
      have himg_sum :
          ∑ x ∈ (oddResidues (e - 1)).image (fun i => 2 ^ e - i),
              ∏ k ∈ ((oddResidues e).erase x).erase (2 ^ e - x), (k : ZMod (2 ^ e)) =
            ∑ i ∈ oddResidues (e - 1),
              ∏ k ∈ ((oddResidues e).erase i).erase (2 ^ e - i), (k : ZMod (2 ^ e)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hilt := hhalf_lt i hi
          have her : ((oddResidues e).erase (2 ^ e - i)).erase (2 ^ e - (2 ^ e - i)) =
              ((oddResidues e).erase i).erase (2 ^ e - i) := by
            rw [show 2 ^ e - (2 ^ e - i) = i by omega]
            ext x; simp only [Finset.mem_erase]; tauto
          rw [her]
        · intro a₁ ha₁ a₂ ha₂ heq
          dsimp only at heq
          have ha1 := hhalf_lt a₁ ha₁
          have ha2 := hhalf_lt a₂ ha₂
          omega
      nth_rw 1 [hsplit]
      rw [Finset.sum_union hdisj, himg_sum, ← two_mul]
      ring
    rw [hstep]
    have h2H : ((2 : ZMod (2 ^ e)) * (halfSumH e : ZMod (2 ^ e))) = (2 : ZMod (2 ^ e)) ^ (e - 1) := by
      have hdvd : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ halfSumH e - (2 : ℤ) ^ (e - 2) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
        push_cast
        rw [ih, sub_self]
      obtain ⟨t, ht⟩ := hdvd
      have hmul2 : (2 : ℤ) * halfSumH e =
          ((2 ^ e : ℕ) : ℤ) * t + ((2 ^ (e - 1) : ℕ) : ℤ) := by
        have hp1 : ((2 ^ (e - 1) : ℕ) : ℤ) * 2 = ((2 ^ e : ℕ) : ℤ) := by
          push_cast; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hp2 : (2 : ℤ) * (2 : ℤ) ^ (e - 2) = ((2 ^ (e - 1) : ℕ) : ℤ) := by
          push_cast; rw [← pow_succ', show e - 2 + 1 = e - 1 by omega]
        have hsub : halfSumH e = ((2 ^ (e - 1) : ℕ) : ℤ) * t + (2 : ℤ) ^ (e - 2) := by linarith [ht]
        rw [hsub, mul_add, ← mul_assoc, mul_comm (2 : ℤ) ((2 ^ (e - 1) : ℕ) : ℤ), hp1, hp2]
      have hcast := congrArg (Int.cast : ℤ → ZMod (2 ^ e)) hmul2
      push_cast at hcast
      rw [show (2 : ZMod (2 ^ e)) ^ e = ((2 ^ e : ℕ) : ZMod (2 ^ e)) by norm_cast,
        ZMod.natCast_self, zero_mul, zero_add] at hcast
      exact hcast
    rw [mul_assoc, h2H]
    obtain ⟨q, hq⟩ : ∃ q : ℕ, oddDoubleFact e = 2 * q + 1 :=
      ⟨oddDoubleFact e / 2, by have := oddDoubleFact_mod_two e; omega⟩
    rw [hq]
    push_cast
    have hz : (2 : ZMod (2 ^ e)) * (2 : ZMod (2 ^ e)) ^ (e - 1) = 0 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega),
        show (2 : ZMod (2 ^ e)) ^ e = ((2 ^ e : ℕ) : ZMod (2 ^ e)) by norm_cast, ZMod.natCast_self]
    calc ((2 : ZMod (2 ^ e)) * q + 1) * (2 : ZMod (2 ^ e)) ^ (e - 1)
        = q * (2 * (2 : ZMod (2 ^ e)) ^ (e - 1)) + (2 : ZMod (2 ^ e)) ^ (e - 1) := by ring
      _ = (2 : ZMod (2 ^ e)) ^ (e - 1) := by rw [hz, mul_zero, zero_add]

theorem lem18_sigmaHat1 (e : ℕ) (he : 2 ≤ e) :
    sigmaHat1 (oddResidues e) ≡ (2 : ℤ) ^ (2 * e - 2) [ZMOD (2 : ℤ) ^ (2 * e - 1)] := by
  rw [sigmaHat1_eq_pow_mul_halfSumH e he]
  have hdvd : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ halfSumH e - (2 : ℤ) ^ (e - 2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    push_cast
    rw [halfSumH_mod e he, sub_self]
  obtain ⟨t, ht⟩ := hdvd
  rw [Int.modEq_iff_dvd]
  refine ⟨-t, ?_⟩
  have hpow1 : (2 : ℤ) ^ e * (2 : ℤ) ^ (e - 2) = (2 : ℤ) ^ (2 * e - 2) := by
    rw [← pow_add, show e + (e - 2) = 2 * e - 2 by omega]
  have hpow2 : (2 : ℤ) ^ e * ((2 ^ (e - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (2 * e - 1) := by
    push_cast; rw [← pow_add, show e + (e - 1) = 2 * e - 1 by omega]
  calc (2 : ℤ) ^ (2 * e - 2) - (2 : ℤ) ^ e * halfSumH e
      = (2 : ℤ) ^ e * ((2 : ℤ) ^ (e - 2) - halfSumH e) := by rw [← hpow1]; ring
    _ = ((2 : ℤ) ^ e * ((2 ^ (e - 1) : ℕ) : ℤ)) * (-t) := by rw [← neg_sub (halfSumH e), ht]; ring
    _ = (2 : ℤ) ^ (2 * e - 1) * (-t) := by rw [hpow2]

/-! ### Lemma 20, Lemma 21, and Proposition 22 -/

private lemma exists_odd_sq_mod (e : ℕ) (he : 3 ≤ e) :
    ∀ q : ℕ, q % 8 = 1 → ∃ i ∈ oddResidues e, (i * i) % 2 ^ e = q % 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base =>
    intro q hq
    refine ⟨1, ?_, ?_⟩
    · simp [oddResidues]
    · norm_num [hq]
  | succ e he ih =>
    intro q hq
    obtain ⟨i, hi, hisq⟩ := ih q hq
    have hi' := hi
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hi'
    have hdvd' : ((2 ^ e : ℕ) : ℤ) ∣ (q : ℤ) - (i : ℤ) * i := by
      have hm : i * i ≡ q [MOD 2 ^ e] := hisq
      have hz := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm)
      simpa [Nat.cast_mul] using hz
    obtain ⟨c, hc⟩ := hdvd'
    rcases Int.emod_two_eq_zero_or_one c with hc0 | hc1
    · obtain ⟨t, ht⟩ : ∃ t : ℤ, c = 2 * t := ⟨c / 2, by omega⟩
      refine ⟨i, ?_, ?_⟩
      · simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
        have hlt : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        exact ⟨⟨hi'.1.1, by omega⟩, hi'.2⟩
      · have hd : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ (q : ℤ) - ((i * i : ℕ) : ℤ) := by
          refine ⟨t, ?_⟩
          have h2 : ((2 ^ (e + 1) : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) * 2 := by
            push_cast; rw [pow_succ]
          calc (q : ℤ) - ((i * i : ℕ) : ℤ) = (q : ℤ) - (i : ℤ) * i := by push_cast; rfl
            _ = ((2 ^ e : ℕ) : ℤ) * (2 * t) := by rw [hc, ht]
            _ = ((2 ^ (e + 1) : ℕ) : ℤ) * t := by rw [h2]; ring
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
    · obtain ⟨t, ht⟩ : ∃ t : ℤ, c = 2 * t + 1 := ⟨c / 2, by omega⟩
      have h2e_eq : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2e1_lt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
      have heven : 2 ^ (e - 1) % 2 = 0 := by
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ e - 1), pow_succ']; omega
      have hi'_pos : 1 ≤ i + 2 ^ (e - 1) := by omega
      have hi'_lt : i + 2 ^ (e - 1) < 2 ^ (e + 1) := by
        have h2e_s : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
        omega
      refine ⟨i + 2 ^ (e - 1), ?_, ?_⟩
      · simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hi'_pos, hi'_lt⟩, by omega⟩
      · have hd : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ (q : ℤ) - (((i + 2 ^ (e - 1)) * (i + 2 ^ (e - 1)) : ℕ) : ℤ) := by
          have hpow1 : (2 : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
            push_cast; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          have hpow2 : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ ((2 ^ (e - 1) : ℕ) : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ) := by
            push_cast; rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
          obtain ⟨s, hs⟩ := hpow2
          obtain ⟨r, hr⟩ : ∃ r : ℤ, (i : ℤ) = 2 * r + 1 := ⟨(i / 2 : ℕ), by omega⟩
          refine ⟨t - r - s, ?_⟩
          have h2 : ((2 ^ (e + 1) : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) * 2 := by
            push_cast; rw [pow_succ]
          calc (q : ℤ) - (((i + 2 ^ (e - 1)) * (i + 2 ^ (e - 1)) : ℕ) : ℤ)
              = ((q : ℤ) - (i : ℤ) * i) - ((2 : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ)) * i -
                  ((2 ^ (e - 1) : ℕ) : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ) := by push_cast; ring
            _ = ((2 ^ e : ℕ) : ℤ) * (2 * t + 1) - ((2 ^ e : ℕ) : ℤ) * (2 * r + 1) -
                  ((2 ^ (e + 1) : ℕ) : ℤ) * s := by rw [hc, ht, hpow1, hr, hs]
            _ = (((2 ^ e : ℕ) : ℤ) * 2) * (t - r) - ((2 ^ (e + 1) : ℕ) : ℤ) * s := by ring
            _ = ((2 ^ (e + 1) : ℕ) : ℤ) * (t - r - s) := by rw [← h2]; ring
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)

def sqMod (e i : ℕ) : ℕ := (i * i) % 2 ^ e

theorem lem20_sqMod_four_to_one (e : ℕ) (he : 3 ≤ e) :
    (∀ i ∈ oddResidues e, sqMod e i ∈ quadResSet e) ∧
    (∀ q ∈ quadResSet e, ((oddResidues e).filter (fun i => sqMod e i = q)).card = 4) := by
  have hmaps : ∀ i ∈ oddResidues e, sqMod e i ∈ quadResSet e := by
    intro i hi
    have hi_odd := (Finset.mem_filter.mp hi).2
    have h8 : 8 ∣ 2 ^ e := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 he
    have hr : i % 8 = 1 ∨ i % 8 = 3 ∨ i % 8 = 5 ∨ i % 8 = 7 := by omega
    have hsq8 : (i * i) % 8 = 1 := by
      rw [Nat.mul_mod]; rcases hr with h | h | h | h <;> simp [h]
    have hmod8 : ((i * i) % 2 ^ e) % 8 = (i * i) % 8 := Nat.mod_mod_of_dvd _ h8
    simp only [quadResSet, sqMod, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), by rw [hmod8, hsq8]⟩
  have hge4 : ∀ q ∈ quadResSet e, 4 ≤ ((oddResidues e).filter (fun i => sqMod e i = q)).card := by
    intro q hq
    simp only [quadResSet, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨j, hj, hjsq⟩ := exists_odd_sq_mod e he q hq.2
    have hj' := hj
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hj'
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have heven_e : 2 ^ e % 2 = 0 := by omega
    have heven_half : 2 ^ (e - 1) % 2 = 0 := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ e - 1), pow_succ']; omega
    have h4half : 4 ≤ 2 ^ (e - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ e - 1)
    have h4dvd_half : 2 ^ (e - 1) % 4 = 0 := by
      have : 4 ∣ 2 ^ (e - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
      omega
    obtain ⟨a, ha_def⟩ : ∃ a : ℕ, a = if j < 2 ^ (e - 1) then j else 2 ^ e - j := ⟨_, rfl⟩
    have ha_lt : a < 2 ^ (e - 1) := by
      rw [ha_def]
      split_ifs with hlt
      · exact hlt
      · have hne : j ≠ 2 ^ (e - 1) := by omega
        omega
    have ha_odd : a % 2 = 1 := by
      rw [ha_def]; split_ifs <;> omega
    have ha_pos : 1 ≤ a := by omega
    have ha_lt_e : a < 2 ^ e := by omega
    have hasq : sqMod e a = q := by
      unfold sqMod
      have hjsq' : j * j ≡ q [MOD 2 ^ e] := hjsq
      rw [ha_def]
      split_ifs
      · exact hjsq.trans (Nat.mod_eq_of_lt hq.1)
      · have hmod : (2 ^ e - j) * (2 ^ e - j) ≡ j * j [MOD 2 ^ e] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_sub hj'.1.2.le,
            ZMod.natCast_self, zero_sub, neg_mul_neg, Nat.cast_mul]
        exact Eq.trans (hmod.trans hjsq') (Nat.mod_eq_of_lt hq.1)
    let F : Finset ℕ := {a, 2 ^ (e - 1) - a, 2 ^ (e - 1) + a, 2 ^ e - a}
    have hF_sub : F ⊆ (oddResidues e).filter (fun i => sqMod e i = q) := by
      have hsq_half : ∀ x : ℕ, (x + 2 ^ (e - 1)) * (x + 2 ^ (e - 1)) ≡ x * x [MOD 2 ^ e] := by
        intro x
        have hd : ((2 ^ e : ℕ) : ℤ) ∣ ((x * x : ℕ) : ℤ) - ((x + 2 ^ (e - 1)) * (x + 2 ^ (e - 1)) : ℕ) := by
          have h2 : (2 : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
            push_cast; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          have hpow2 : ((2 ^ e : ℕ) : ℤ) ∣ ((2 ^ (e - 1) : ℕ) : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ) := by
            push_cast; rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
          obtain ⟨s, hs⟩ := hpow2
          refine ⟨-(x + s), ?_⟩
          calc ((x * x : ℕ) : ℤ) - ((x + 2 ^ (e - 1)) * (x + 2 ^ (e - 1)) : ℕ)
              = -(((2 : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ)) * x +
                  ((2 ^ (e - 1) : ℕ) : ℤ) * ((2 ^ (e - 1) : ℕ) : ℤ)) := by push_cast; ring
            _ = -(((2 ^ e : ℕ) : ℤ) * x + ((2 ^ e : ℕ) : ℤ) * s) := by rw [h2, hs]
            _ = ((2 ^ e : ℕ) : ℤ) * -(x + s) := by ring
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
      have hsq_sub : ∀ x : ℕ, x ≤ 2 ^ (e - 1) →
          (2 ^ (e - 1) - x) * (2 ^ (e - 1) - x) ≡ x * x [MOD 2 ^ e] := by
        intro x hx
        have h1 : (2 ^ (e - 1) - x + 2 ^ (e - 1)) = 2 ^ e - x := by omega
        have h2 := hsq_half (2 ^ (e - 1) - x)
        rw [h1] at h2
        have h3 : (2 ^ e - x) * (2 ^ e - x) ≡ x * x [MOD 2 ^ e] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_sub (by omega),
            ZMod.natCast_self, zero_sub, neg_mul_neg, Nat.cast_mul]
        exact h2.symm.trans h3
      intro i hi
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      have hasq' : a * a ≡ q [MOD 2 ^ e] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hq.1]; exact hasq
      have mem_odd : ∀ k : ℕ, 1 ≤ k → k < 2 ^ e → k % 2 = 1 → k ∈ oddResidues e := fun k hk1 hk2 hk3 => by
        simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hk1, hk2⟩, hk3⟩
      rcases hi with h_eq | h_eq | h_eq | h_eq <;> rw [h_eq]
      · exact ⟨mem_odd a ha_pos ha_lt_e ha_odd, hasq⟩
      · exact ⟨mem_odd (2 ^ (e - 1) - a) (by omega) (by omega) (by omega),
          by rw [sqMod, ← Nat.mod_eq_of_lt hq.1]; exact (hsq_sub a ha_lt.le).trans hasq'⟩
      · exact ⟨mem_odd (2 ^ (e - 1) + a) (by omega) (by omega) (by omega),
          by rw [sqMod, ← Nat.mod_eq_of_lt hq.1, add_comm (2 ^ (e - 1)) a]
             exact (hsq_half a).trans hasq'⟩
      · have hm : (2 ^ e - a) * (2 ^ e - a) ≡ a * a [MOD 2 ^ e] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_sub ha_lt_e.le,
            ZMod.natCast_self, zero_sub, neg_mul_neg, Nat.cast_mul]
        exact ⟨mem_odd (2 ^ e - a) (by omega) (by omega) (by omega),
          by rw [sqMod, ← Nat.mod_eq_of_lt hq.1]; exact hm.trans hasq'⟩
    have hd1 : a ∉ ({2 ^ (e - 1) - a, 2 ^ (e - 1) + a, 2 ^ e - a} : Finset ℕ) := by
      simp; omega
    have hd2 : (2 ^ (e - 1) - a) ∉ ({2 ^ (e - 1) + a, 2 ^ e - a} : Finset ℕ) := by
      simp; omega
    have hd3 : 2 ^ (e - 1) + a ≠ 2 ^ e - a := by omega
    have hF_card : F.card = 4 := by
      simp only [F, Finset.card_insert_of_notMem hd1, Finset.card_insert_of_notMem hd2,
        Finset.card_pair hd3]
    exact hF_card ▸ Finset.card_le_card hF_sub
  have hsum : ∑ q ∈ quadResSet e, ((oddResidues e).filter (fun i => sqMod e i = q)).card =
      ∑ _q ∈ quadResSet e, 4 := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, oddResidues_card e (by omega),
      Finset.sum_const, quadResSet_card e he, smul_eq_mul, mul_comm,
      show 4 = 2 ^ 2 by decide, ← pow_add, show 2 + (e - 3) = e - 1 by omega]
  have hle_all : ∀ q ∈ quadResSet e, ((oddResidues e).filter (fun i => sqMod e i = q)).card = 4 := by
    intro q hq
    by_contra hne
    have hgt : 5 ≤ ((oddResidues e).filter (fun i => sqMod e i = q)).card := by
      have := hge4 q hq; omega
    have hlt_sum : ∑ _q ∈ quadResSet e, 4 <
        ∑ q' ∈ quadResSet e, ((oddResidues e).filter (fun i => sqMod e i = q')).card := by
      rw [← Finset.add_sum_erase (quadResSet e) (fun _ => 4) hq]
      rw [← Finset.add_sum_erase (quadResSet e) (fun q' => ((oddResidues e).filter (fun i => sqMod e i = q')).card) hq]
      have hrest : ∑ q' ∈ (quadResSet e).erase q, 4 ≤
          ∑ q' ∈ (quadResSet e).erase q, ((oddResidues e).filter (fun i => sqMod e i = q')).card :=
        Finset.sum_le_sum fun q' hq' => hge4 q' (Finset.mem_of_mem_erase hq')
      omega
    omega
  exact ⟨hmaps, hle_all⟩

private lemma quadResSet_four_to_one (e : ℕ) (he : 3 ≤ e) :
    (∀ q ∈ quadResSet (e + 2), q % 2 ^ e ∈ quadResSet e) ∧
    (∀ u ∈ quadResSet e, ((quadResSet (e + 2)).filter (fun q => q % 2 ^ e = u)).card = 4) := by
  have h8 : 8 ∣ 2 ^ e := by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 he
  have h2e2 : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add, show 2 ^ 2 = 4 by decide, mul_comm]
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [quadResSet, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), by rw [Nat.mod_mod_of_dvd _ h8, hq.2]⟩
  · intro u hu
    simp only [quadResSet, Finset.mem_filter, Finset.mem_range] at hu
    have hfib : {q ∈ quadResSet (e + 2) | q % 2 ^ e = u} =
        {u, u + 2 ^ e, u + 2 * 2 ^ e, u + 3 * 2 ^ e} := by
      ext q
      simp only [Finset.mem_filter, quadResSet, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hq3⟩
        have hq_div := Nat.div_add_mod q (2 ^ e)
        obtain ⟨k, hk_def⟩ : ∃ k, k = q / 2 ^ e := ⟨q / 2 ^ e, rfl⟩
        rw [← hk_def] at hq_div
        have hq_eq : 2 ^ e * k + u = q := by omega
        have hq_lt : q < 2 ^ e * 4 := by rw [mul_comm]; exact h2e2 ▸ hq1
        have hk : k < 4 := by rw [hk_def]; exact Nat.div_lt_of_lt_mul hq_lt
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
          hk0 | hk1 | hk2 | hk3
        · left; rw [hk0] at hq_eq; omega
        · right; left; rw [hk1] at hq_eq; omega
        · right; right; left; rw [hk2] at hq_eq; omega
        · right; right; right; rw [hk3] at hq_eq; omega
      · have hmod_add : ∀ k : ℕ, (u + k * 2 ^ e) % 8 = u % 8 := fun k => by
          obtain ⟨m, hm⟩ := h8
          rw [hm, show u + k * (8 * m) = u + 8 * (k * m) by ring, Nat.add_mul_mod_self_left]
        rintro (rfl | rfl | rfl | rfl)
        · exact ⟨⟨by omega, hu.2⟩, Nat.mod_eq_of_lt hu.1⟩
        · exact ⟨⟨by omega, by simpa using (hmod_add 1).trans hu.2⟩, by
            rw [show u + 2 ^ e = u + 2 ^ e * 1 by ring, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hu.1]⟩
        · exact ⟨⟨by omega, (hmod_add 2).trans hu.2⟩, by
            rw [show u + 2 * 2 ^ e = u + 2 ^ e * 2 by ring, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hu.1]⟩
        · exact ⟨⟨by omega, (hmod_add 3).trans hu.2⟩, by
            rw [show u + 3 * 2 ^ e = u + 2 ^ e * 3 by ring, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hu.1]⟩
    have hpos : 0 < 2 ^ e := Nat.pow_pos (by decide)
    have hd1 : u ∉ ({u + 2 ^ e, u + 2 * 2 ^ e, u + 3 * 2 ^ e} : Finset ℕ) := by simp
    have hd2 : u + 2 ^ e ∉ ({u + 2 * 2 ^ e, u + 3 * 2 ^ e} : Finset ℕ) := by simp
    have hd3 : u + 2 * 2 ^ e ≠ u + 3 * 2 ^ e := by omega
    rw [hfib, Finset.card_insert_of_notMem hd1, Finset.card_insert_of_notMem hd2, Finset.card_pair hd3]

theorem lem21_quadRes_sum (e : ℕ) (he : 3 ≤ e) :
    (4 : ZMod (2 ^ e)) * (∏ r ∈ quadResSet e, (r : ZMod (2 ^ e))) ^ 3 *
      ∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, (r : ZMod (2 ^ e)) =
      (2 : ZMod (2 ^ e)) ^ (e - 1) := by
  induction e using Nat.strong_induction_on with | ind e ih => ?_
  rcases (by omega : e = 3 ∨ e = 4 ∨ 5 ≤ e) with rfl | rfl | he5
  · decide
  · decide
  · obtain ⟨hmaps, hcard⟩ := quadResSet_four_to_one (e - 2) (by omega)
    rw [show e - 2 + 2 = e by omega] at hmaps hcard
    have ih' := ih (e - 2) (by omega) (by omega)
    have hfib := sum_erase_fiber_const (quadResSet e) (quadResSet (e - 2)) (fun q => q % 2 ^ (e - 2))
      (fun u => (u : ZMod (2 ^ (e - 2)))) 4 (by decide) hmaps hcard
    have hlhs :
        (∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, (r : ZMod (2 ^ (e - 2)))) =
          ∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, ((r % 2 ^ (e - 2) : ℕ) : ZMod (2 ^ (e - 2))) := by
      refine Finset.sum_congr rfl fun q _ => Finset.prod_congr rfl fun r _ => ?_
      rw [ZMod.natCast_mod]
    have hsig_eq :
        ((∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, (r : ℤ) : ℤ) : ZMod (2 ^ (e - 2))) =
          (2 : ZMod (2 ^ (e - 2))) ^ (e - 3) := by
      push_cast
      rw [hlhs, hfib, show (4 - 1 : ℕ) = 3 by rfl]
      simpa [show e - 2 - 1 = e - 3 by omega, show ((4 : ℕ) : ZMod (2 ^ (e - 2))) = 4 by norm_cast] using ih'
    have hdvd : ((2 ^ (e - 2) : ℕ) : ℤ) ∣
        (∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, (r : ℤ)) - (2 : ℤ) ^ (e - 3) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hsig_eq]
      push_cast
      rw [sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have hp_odd : (∏ r ∈ quadResSet e, r) % 2 = 1 := quadResSet_prod_odd e
    have hp3_odd : ((∏ r ∈ quadResSet e, r) ^ 3) % 2 = 1 := by
      rw [pow_three, Nat.mul_mod, Nat.mul_mod (∏ r ∈ quadResSet e, r), hp_odd]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ((∏ r ∈ quadResSet e, (r : ℤ)) ^ 3) = 2 * m + 1 := by
      have hnat : (∏ r ∈ quadResSet e, r) ^ 3 = 2 * (((∏ r ∈ quadResSet e, r) ^ 3) / 2) + 1 := by omega
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
      push_cast at hcast
      exact ⟨_, hcast⟩
    have hz_dvd : ((2 ^ e : ℕ) : ℤ) ∣
        (4 : ℤ) * ((∏ r ∈ quadResSet e, (r : ℤ)) ^ 3) *
            (∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, (r : ℤ)) - (2 : ℤ) ^ (e - 1) := by
      refine ⟨(2 * m + 1) * t + m, ?_⟩
      have hpow1 : (4 : ℤ) * ((2 ^ (e - 2) : ℕ) : ℤ) = ((2 ^ e : ℕ) : ℤ) := by
        push_cast; rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add, show 2 + (e - 2) = e by omega]
      have hpow2 : (4 : ℤ) * (2 : ℤ) ^ (e - 3) = (2 : ℤ) ^ (e - 1) := by
        rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add, show 2 + (e - 3) = e - 1 by omega]
      have hpow3 : (2 : ℤ) * (2 : ℤ) ^ (e - 1) = ((2 ^ e : ℕ) : ℤ) := by
        push_cast; rw [← pow_succ', show e - 1 + 1 = e by omega]
      have hsum_eq : (∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, (r : ℤ)) =
          ((2 ^ (e - 2) : ℕ) : ℤ) * t + (2 : ℤ) ^ (e - 3) := by linarith
      calc (4 : ℤ) * ((∏ r ∈ quadResSet e, (r : ℤ)) ^ 3) *
              (∑ q ∈ quadResSet e, ∏ r ∈ (quadResSet e).erase q, (r : ℤ)) - (2 : ℤ) ^ (e - 1)
          = (4 : ℤ) * (2 * m + 1) * (((2 ^ (e - 2) : ℕ) : ℤ) * t + (2 : ℤ) ^ (e - 3)) -
              (2 : ℤ) ^ (e - 1) := by rw [hm, hsum_eq]
        _ = (4 * ((2 ^ (e - 2) : ℕ) : ℤ)) * ((2 * m + 1) * t) +
              (4 * (2 : ℤ) ^ (e - 3)) * (2 * m + 1) - (2 : ℤ) ^ (e - 1) := by ring
        _ = ((2 ^ e : ℕ) : ℤ) * ((2 * m + 1) * t) +
              (2 : ℤ) ^ (e - 1) * (2 * m + 1) - (2 : ℤ) ^ (e - 1) := by rw [hpow1, hpow2]
        _ = ((2 ^ e : ℕ) : ℤ) * ((2 * m + 1) * t) +
              ((2 : ℤ) * (2 : ℤ) ^ (e - 1)) * m := by ring
        _ = ((2 ^ e : ℕ) : ℤ) * ((2 * m + 1) * t + m) := by rw [hpow3]; ring
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub] at hz_dvd
    push_cast at hz_dvd
    exact sub_eq_zero.mp hz_dvd

theorem prop22_sum_sq_mod (e : ℕ) (he : 1 ≤ e) :
    ∑ i ∈ oddResidues e, ∏ k ∈ (oddResidues e).erase i, (k : ZMod (2 ^ e)) ^ 2 =
      (2 : ZMod (2 ^ e)) ^ (e - 1) := by
  rcases (by omega : e = 1 ∨ e = 2 ∨ 3 ≤ e) with rfl | rfl | he3
  · decide
  · decide
  · obtain ⟨hmaps, hcard⟩ := lem20_sqMod_four_to_one e he3
    have hfib := sum_erase_fiber_const (oddResidues e) (quadResSet e) (sqMod e)
      (fun q => (q : ZMod (2 ^ e))) 4 (by decide) hmaps hcard
    have hlhs :
        (∑ i ∈ oddResidues e, ∏ k ∈ (oddResidues e).erase i, (k : ZMod (2 ^ e)) ^ 2) =
          ∑ i ∈ oddResidues e, ∏ k ∈ (oddResidues e).erase i, ((sqMod e k : ℕ) : ZMod (2 ^ e)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
      unfold sqMod
      rw [ZMod.natCast_mod, Nat.cast_mul, sq]
    rw [hlhs, hfib, show (4 - 1 : ℕ) = 3 by rfl, show ((4 : ℕ) : ZMod (2 ^ e)) = 4 by norm_cast]
    exact lem21_quadRes_sum e he3

/-! ### Lemma 19, Theorem 16, and Corollary 17 -/

/-- Division-free second elementary symmetrized sum
`σ̂₂(s) = ∑_{|t|=2, t ⊆ s} ∏_{k ∈ s \ t} k` over `ℤ`. -/
def sigmaHat2 (s : Finset ℕ) : ℤ :=
  ∑ t ∈ s.powersetCard 2, ∏ k ∈ s \ t, (k : ℤ)

private lemma oddResidues_succ_mod_fiber (e : ℕ) (he : 1 ≤ e) (w : ℕ)
    (hw : w ∈ oddResidues e) :
    (oddResidues (e + 1)).filter (fun k => k % 2 ^ e = w) = {w, w + 2 ^ e} := by
  have hw' := hw
  simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hw'
  have h2e : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
  have heven : 2 ^ e % 2 = 0 := by
    rw [← Nat.sub_add_cancel he, pow_succ']; omega
  ext k
  simp only [Finset.mem_filter, oddResidues, Finset.mem_Ico, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨hk1, hk2⟩, hk3⟩, hkmod⟩
    have hk_div := Nat.div_add_mod k (2 ^ e)
    obtain ⟨q, hq_def⟩ : ∃ q, q = k / 2 ^ e := ⟨_, rfl⟩
    rw [← hq_def] at hk_div
    have hq_lt : q < 2 := by rw [hq_def]; exact Nat.div_lt_of_lt_mul (by omega)
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · left; omega
    · right; omega
  · rintro (rfl | rfl)
    · exact ⟨⟨⟨hw'.1.1, by omega⟩, hw'.2⟩, Nat.mod_eq_of_lt hw'.1.2⟩
    · refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
      rw [show w + 2 ^ e = w + 2 ^ e * 1 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hw'.1.2]

private lemma oddResidues_succ_prod_diff_erase (e : ℕ) (he : 1 ≤ e) {u v u' v' : ℕ}
    (hu : u ∈ oddResidues e) (hv : v ∈ oddResidues e) (huv : u ≠ v)
    (hu' : u' ∈ ({u, u + 2 ^ e} : Finset ℕ)) (hv' : v' ∈ ({v, v + 2 ^ e} : Finset ℕ)) :
    ∏ k ∈ oddResidues (e + 1) \ {u', v'}, (k : ZMod (2 ^ e)) =
      (∏ r ∈ oddResidues e, (r : ZMod (2 ^ e))) *
        ∏ w ∈ oddResidues e \ {u, v}, (w : ZMod (2 ^ e)) := by
  have hu_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
  have hv_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).2
  let S : Finset ℕ := oddResidues (e + 1) \ {u', v'}
  have hmap : ∀ k ∈ S, k % 2 ^ e ∈ oddResidues e := by
    intro k hk
    have hk' := (Finset.mem_sdiff.mp hk).1
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hk' ⊢
    have hmod_lt : k % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel he, pow_succ']; omega
    have hdvd2 : 2 ∣ 2 ^ e := Nat.dvd_of_mod_eq_zero heven
    have hmod_odd : (k % 2 ^ e) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd k hdvd2]; exact hk'.2
    exact ⟨⟨by omega, hmod_lt⟩, hmod_odd⟩
  have hcast : ∏ k ∈ S, (k : ZMod (2 ^ e)) = ∏ k ∈ S, ((k % 2 ^ e : ℕ) : ZMod (2 ^ e)) :=
    Finset.prod_congr rfl fun k _ => by rw [ZMod.natCast_mod]
  rw [hcast, ← Finset.prod_fiberwise_of_maps_to' hmap (fun w => (w : ZMod (2 ^ e)))]
  have hfib_card : ∀ w ∈ oddResidues e,
      (S.filter (fun k => k % 2 ^ e = w)).card =
        if w ∈ ({u, v} : Finset ℕ) then 1 else 2 := by
    intro w hw
    have hw_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2
    have hflt : S.filter (fun k => k % 2 ^ e = w) = ({w, w + 2 ^ e} : Finset ℕ) \ {u', v'} := by
      rw [← oddResidues_succ_mod_fiber e he w hw]
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hflt]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
    by_cases hwu : w = u
    · rw [hwu] at hflt ⊢
      simp only [Finset.mem_insert, true_or, ↓reduceIte]
      rcases hu' with hu_eq | hu_eq
      · rw [hu_eq]
        have hs : ({u, u + 2 ^ e} : Finset ℕ) \ {u, v'} = {u + 2 ^ e} := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          rcases hv' with hv_eq | hv_eq <;> omega
        rw [hs, Finset.card_singleton]
      · rw [hu_eq]
        have hs : ({u, u + 2 ^ e} : Finset ℕ) \ {u + 2 ^ e, v'} = {u} := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          rcases hv' with hv_eq | hv_eq <;> omega
        rw [hs, Finset.card_singleton]
    · by_cases hwv : w = v
      · rw [hwv] at hflt ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
        rcases hv' with hv_eq | hv_eq
        · rw [hv_eq]
          have hs : ({v, v + 2 ^ e} : Finset ℕ) \ {u', v} = {v + 2 ^ e} := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            rcases hu' with hu_eq | hu_eq <;> omega
          rw [hs, Finset.card_singleton]
        · rw [hv_eq]
          have hs : ({v, v + 2 ^ e} : Finset ℕ) \ {u', v + 2 ^ e} = {v} := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            rcases hu' with hu_eq | hu_eq <;> omega
          rw [hs, Finset.card_singleton]
      · have hnot_uv : w ∉ ({u, v} : Finset ℕ) := by simp [hwu, hwv]
        simp only [hnot_uv, ↓reduceIte]
        have hs : ({w, w + 2 ^ e} : Finset ℕ) \ {u', v'} = {w, w + 2 ^ e} := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          rcases hu' with hu_eq | hu_eq <;> rcases hv' with hv_eq | hv_eq <;> omega
        rw [hs, Finset.card_pair (by omega)]
  have hlhs_congr :
      (∏ w ∈ oddResidues e, ∏ _k ∈ S with _k % 2 ^ e = w, (w : ZMod (2 ^ e))) =
        ∏ w ∈ oddResidues e, (w : ZMod (2 ^ e)) ^ (if w ∈ ({u, v} : Finset ℕ) then 1 else 2) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [Finset.prod_const, hfib_card w hw]
  rw [hlhs_congr]
  have huv_sub : ({u, v} : Finset ℕ) ⊆ oddResidues e := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hsplit := (Finset.prod_sdiff huv_sub (f := fun w : ℕ =>
    (w : ZMod (2 ^ e)) ^ (if w ∈ ({u, v} : Finset ℕ) then 1 else 2))).symm
  rw [hsplit]
  have hdiff_p :
      (∏ w ∈ oddResidues e \ {u, v},
          (w : ZMod (2 ^ e)) ^ (if w ∈ ({u, v} : Finset ℕ) then 1 else 2)) =
        (∏ w ∈ oddResidues e \ {u, v}, (w : ZMod (2 ^ e))) *
          ∏ w ∈ oddResidues e \ {u, v}, (w : ZMod (2 ^ e)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hnot : w ∉ ({u, v} : Finset ℕ) := (Finset.mem_sdiff.mp hw).2
    simp only [hnot, ↓reduceIte, sq]
  have huv_p :
      (∏ w ∈ ({u, v} : Finset ℕ),
          (w : ZMod (2 ^ e)) ^ (if w ∈ ({u, v} : Finset ℕ) then 1 else 2)) =
        ∏ w ∈ ({u, v} : Finset ℕ), (w : ZMod (2 ^ e)) := by
    refine Finset.prod_congr rfl fun w hw => by simp [hw]
  rw [hdiff_p, huv_p]
  have hfull : (∏ r ∈ oddResidues e, (r : ZMod (2 ^ e))) =
      (∏ w ∈ oddResidues e \ {u, v}, (w : ZMod (2 ^ e))) * ∏ w ∈ ({u, v} : Finset ℕ), (w : ZMod (2 ^ e)) := by
    rw [← Finset.prod_sdiff huv_sub]
  rw [hfull]
  ring

private lemma oddResidues_succ_prod_same_erase (e : ℕ) (he : 1 ≤ e) {u : ℕ}
    (hu : u ∈ oddResidues e) :
    ∏ k ∈ oddResidues (e + 1) \ {u, u + 2 ^ e}, (k : ZMod (2 ^ e)) =
      ∏ w ∈ (oddResidues e).erase u, (w : ZMod (2 ^ e)) ^ 2 := by
  let S : Finset ℕ := oddResidues (e + 1) \ {u, u + 2 ^ e}
  have hmap : ∀ k ∈ S, k % 2 ^ e ∈ (oddResidues e).erase u := by
    intro k hk
    have hk_sdiff := Finset.mem_sdiff.mp hk
    have hk' := hk_sdiff.1
    simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hk'
    have hmod_lt : k % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel he, pow_succ']; omega
    have hmod_odd : (k % 2 ^ e) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd k (Nat.dvd_of_mod_eq_zero heven)]; exact hk'.2
    have hne : k % 2 ^ e ≠ u := by
      intro hmod_eq
      have hmem_fib : k ∈ (oddResidues (e + 1)).filter (fun x => x % 2 ^ e = u) :=
        Finset.mem_filter.mpr ⟨hk_sdiff.1, hmod_eq⟩
      rw [oddResidues_succ_mod_fiber e he u hu] at hmem_fib
      exact hk_sdiff.2 hmem_fib
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hmod_lt⟩, hmod_odd⟩⟩
  have hcast : ∏ k ∈ S, (k : ZMod (2 ^ e)) = ∏ k ∈ S, ((k % 2 ^ e : ℕ) : ZMod (2 ^ e)) :=
    Finset.prod_congr rfl fun k _ => by rw [ZMod.natCast_mod]
  rw [hcast, ← Finset.prod_fiberwise_of_maps_to' hmap (fun w => (w : ZMod (2 ^ e)))]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hw' := Finset.mem_erase.mp hw
  have hw_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw'.2).1).2
  have hu_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
  have hflt : S.filter (fun k => k % 2 ^ e = w) = {w, w + 2 ^ e} := by
    rw [← oddResidues_succ_mod_fiber e he w hw'.2]
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_sdiff, oddResidues, Finset.mem_Ico,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk1, _⟩, hkmod⟩; exact ⟨hk1, hkmod⟩
    · rintro ⟨hk1, hkmod⟩
      refine ⟨⟨hk1, ?_⟩, hkmod⟩
      rintro (rfl | rfl)
      · exact hw'.1 (hkmod.symm.trans (Nat.mod_eq_of_lt hu_lt))
      · have hmu : (u + 2 ^ e) % 2 ^ e = u := by
          rw [show u + 2 ^ e = u + 2 ^ e * 1 by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hu_lt]
        exact hw'.1 (hkmod.symm.trans hmu)
  rw [Finset.prod_const, hflt, Finset.card_pair (by omega)]

/-- **Lemma 19** (Davis 2026):
`σ̂₂(Sₑ) ≡ 2^(e-2) [ZMOD 2^(e-1)]` for all `e ≥ 2`. -/
theorem lem19_sigmaHat2 (e : ℕ) (he : 2 ≤ e) :
    sigmaHat2 (oddResidues e) ≡ (2 : ℤ) ^ (e - 2) [ZMOD (2 : ℤ) ^ (e - 1)] := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [Int.ModEq]
    decide
  | succ e he ih =>
    have hsucc_eq :
        ((sigmaHat2 (oddResidues (e + 1)) : ℤ) : ZMod (2 ^ e)) = (2 : ZMod (2 ^ e)) ^ (e - 1) := by
      let sameSet : Finset (Finset ℕ) :=
        (oddResidues e).image (fun u => ({u, u + 2 ^ e} : Finset ℕ))
      let diffSet : Finset (Finset ℕ) :=
        (oddResidues (e + 1)).powersetCard 2 \ sameSet
      have hsame_sub : sameSet ⊆ (oddResidues (e + 1)).powersetCard 2 := by
        intro t ht
        simp only [sameSet, Finset.mem_image] at ht
        rcases ht with ⟨u, hu, rfl⟩
        have hu' := hu
        simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hu'
        have h2e : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ']
        have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']; omega
        rw [Finset.mem_powersetCard]
        refine ⟨fun k hk => ?_, Finset.card_pair (by omega)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico]
        rcases hk with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hcast_sum :
          ((sigmaHat2 (oddResidues (e + 1)) : ℤ) : ZMod (2 ^ e)) =
            ∑ t ∈ (oddResidues (e + 1)).powersetCard 2,
              ∏ k ∈ oddResidues (e + 1) \ t, (k : ZMod (2 ^ e)) := by
        unfold sigmaHat2
        push_cast
        rfl
      rw [hcast_sum, ← Finset.sum_sdiff hsame_sub]
      have hsame_sum :
          (∑ t ∈ sameSet, ∏ k ∈ oddResidues (e + 1) \ t, (k : ZMod (2 ^ e))) =
            (2 : ZMod (2 ^ e)) ^ (e - 1) := by
        have hinj : ∀ u ∈ oddResidues e, ∀ v ∈ oddResidues e,
            ({u, u + 2 ^ e} : Finset ℕ) = {v, v + 2 ^ e} → u = v := by
          intro u hu v hv huv
          have hu_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
          have hv_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).2
          have hmem : u ∈ ({v, v + 2 ^ e} : Finset ℕ) := huv ▸ Finset.mem_insert_self u _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · exact h1
          · omega
        rw [Finset.sum_image hinj]
        have hcongr :
            (∑ u ∈ oddResidues e, ∏ k ∈ oddResidues (e + 1) \ {u, u + 2 ^ e}, (k : ZMod (2 ^ e))) =
              ∑ u ∈ oddResidues e, ∏ w ∈ (oddResidues e).erase u, (w : ZMod (2 ^ e)) ^ 2 :=
          Finset.sum_congr rfl fun u hu => oddResidues_succ_prod_same_erase e (by omega) hu
        rw [hcongr, prop22_sum_sq_mod e (by omega)]
      have hdiff_maps :
          ∀ t ∈ diffSet, t.image (fun x => x % 2 ^ e) ∈ (oddResidues e).powersetCard 2 := by
        intro t ht
        have ht' := Finset.mem_sdiff.mp ht
        obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.mp ht'.1
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht_card
        have ha_mem := ht_sub (Finset.mem_insert_self a _)
        have hb_mem := ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have heven : 2 ^ e % 2 = 0 := by rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']; omega
        have hmod_mem : ∀ x ∈ oddResidues (e + 1), x % 2 ^ e ∈ oddResidues e := by
          intro x hx
          have hx' := hx
          simp only [oddResidues, Finset.mem_filter, Finset.mem_Ico] at hx' ⊢
          have hlt : x % 2 ^ e < 2 ^ e := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 2))
          have hodd : (x % 2 ^ e) % 2 = 1 := by
            rw [Nat.mod_mod_of_dvd x (Nat.dvd_of_mod_eq_zero heven)]; exact hx'.2
          exact ⟨⟨by omega, hlt⟩, hodd⟩
        have hne_mod : a % 2 ^ e ≠ b % 2 ^ e := by
          intro heq
          have ha_fiber : a ∈ (oddResidues (e + 1)).filter (fun x => x % 2 ^ e = a % 2 ^ e) :=
            Finset.mem_filter.mpr ⟨ha_mem, rfl⟩
          have hb_fiber : b ∈ (oddResidues (e + 1)).filter (fun x => x % 2 ^ e = a % 2 ^ e) :=
            Finset.mem_filter.mpr ⟨hb_mem, heq.symm⟩
          rw [oddResidues_succ_mod_fiber e (by omega) (a % 2 ^ e) (hmod_mem a ha_mem)] at ha_fiber hb_fiber
          have hsub_pair : ({a, b} : Finset ℕ) ⊆ {a % 2 ^ e, a % 2 ^ e + 2 ^ e} := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard_eq : ({a, b} : Finset ℕ).card = ({a % 2 ^ e, a % 2 ^ e + 2 ^ e} : Finset ℕ).card := by
            rw [Finset.card_pair hab, Finset.card_pair (by omega)]
          have hpair_eq := Finset.eq_of_subset_of_card_le hsub_pair (le_of_eq hcard_eq.symm)
          exact ht'.2 (Finset.mem_image.mpr ⟨a % 2 ^ e, hmod_mem a ha_mem, hpair_eq.symm⟩)
        rw [Finset.image_insert, Finset.image_singleton, Finset.mem_powersetCard]
        refine ⟨fun w hw => ?_, Finset.card_pair hne_mod⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hmod_mem a ha_mem
        · exact hmod_mem b hb_mem
      have hdiff_sum_eq :
          (∑ t ∈ diffSet, ∏ k ∈ oddResidues (e + 1) \ t, (k : ZMod (2 ^ e))) =
            (4 : ZMod (2 ^ e)) * (∏ r ∈ oddResidues e, (r : ZMod (2 ^ e))) *
              (sigmaHat2 (oddResidues e) : ZMod (2 ^ e)) := by
        rw [← Finset.sum_fiberwise_of_maps_to hdiff_maps
          (fun t => ∏ k ∈ oddResidues (e + 1) \ t, (k : ZMod (2 ^ e)))]
        have hinner : ∀ p ∈ (oddResidues e).powersetCard 2,
            (∑ t ∈ diffSet with t.image (fun x => x % 2 ^ e) = p,
                ∏ k ∈ oddResidues (e + 1) \ t, (k : ZMod (2 ^ e))) =
              (4 : ZMod (2 ^ e)) * (∏ r ∈ oddResidues e, (r : ZMod (2 ^ e))) *
                ∏ w ∈ oddResidues e \ p, (w : ZMod (2 ^ e)) := by
          intro p hp
          obtain ⟨hp_sub, hp_card⟩ := Finset.mem_powersetCard.mp hp
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp_card
          have hu : u ∈ oddResidues e := hp_sub (Finset.mem_insert_self u _)
          have hv : v ∈ oddResidues e := hp_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          have hu_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
          have hv_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).2
          let F4 : Finset (Finset ℕ) :=
            {({u, v} : Finset ℕ), {u, v + 2 ^ e}, {u + 2 ^ e, v}, {u + 2 ^ e, v + 2 ^ e}}
          have hfib_eq : diffSet.filter (fun t => t.image (fun x => x % 2 ^ e) = {u, v}) = F4 := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_sdiff, diffSet, Finset.mem_powersetCard,
              F4, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨⟨ht_sub, ht_card⟩, ht_nsame⟩, himg⟩
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht_card
              have ha_mem := ht_sub (Finset.mem_insert_self a _)
              have hb_mem := ht_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              rw [Finset.image_insert, Finset.image_singleton] at himg
              have ha_uv : a % 2 ^ e ∈ ({u, v} : Finset ℕ) :=
                himg ▸ Finset.mem_insert_self (a % 2 ^ e) _
              have hb_uv : b % 2 ^ e ∈ ({u, v} : Finset ℕ) :=
                himg ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (b % 2 ^ e))
              have hdisj : (a % 2 ^ e = u ∧ b % 2 ^ e = v) ∨ (a % 2 ^ e = v ∧ b % 2 ^ e = u) := by
                have hu_in : u ∈ ({a % 2 ^ e, b % 2 ^ e} : Finset ℕ) :=
                  himg.symm ▸ Finset.mem_insert_self u _
                have hv_in : v ∈ ({a % 2 ^ e, b % 2 ^ e} : Finset ℕ) :=
                  himg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha_uv hb_uv hu_in hv_in
                tauto
              rcases hdisj with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
              · have ha_fib : a ∈ ({u, u + 2 ^ e} : Finset ℕ) := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) u hu]
                  exact Finset.mem_filter.mpr ⟨ha_mem, hau⟩
                have hb_fib : b ∈ ({v, v + 2 ^ e} : Finset ℕ) := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) v hv]
                  exact Finset.mem_filter.mpr ⟨hb_mem, hbv⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fib hb_fib
                rcases ha_fib with rfl | rfl <;> rcases hb_fib with rfl | rfl
                · left; rfl
                · right; left; rfl
                · right; right; left; rfl
                · right; right; right; rfl
              · have ha_fib : a ∈ ({v, v + 2 ^ e} : Finset ℕ) := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) v hv]
                  exact Finset.mem_filter.mpr ⟨ha_mem, hav⟩
                have hb_fib : b ∈ ({u, u + 2 ^ e} : Finset ℕ) := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) u hu]
                  exact Finset.mem_filter.mpr ⟨hb_mem, hbu⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fib hb_fib
                rcases hb_fib with rfl | rfl <;> rcases ha_fib with rfl | rfl
                · left; exact Finset.pair_comm _ _
                · right; left; exact Finset.pair_comm _ _
                · right; right; left; exact Finset.pair_comm _ _
                · right; right; right; exact Finset.pair_comm _ _
            · have mk_mem : ∀ {u' v'}, u' ∈ ({u, u + 2 ^ e} : Finset ℕ) →
                  v' ∈ ({v, v + 2 ^ e} : Finset ℕ) →
                  (({u', v'} ⊆ oddResidues (e + 1) ∧ ({u', v'} : Finset ℕ).card = 2) ∧
                    ({u', v'} : Finset ℕ) ∉ sameSet) ∧
                    ({u', v'} : Finset ℕ).image (fun x => x % 2 ^ e) = {u, v} := by
                intro u' v' hu' hv'
                have hu'_mem : u' ∈ oddResidues (e + 1) := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) u hu] at hu'
                  exact (Finset.mem_filter.mp hu').1
                have hv'_mem : v' ∈ oddResidues (e + 1) := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) v hv] at hv'
                  exact (Finset.mem_filter.mp hv').1
                have hu'_mod : u' % 2 ^ e = u := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) u hu] at hu'
                  exact (Finset.mem_filter.mp hu').2
                have hv'_mod : v' % 2 ^ e = v := by
                  rw [← oddResidues_succ_mod_fiber e (by omega) v hv] at hv'
                  exact (Finset.mem_filter.mp hv').2
                have huv' : u' ≠ v' := fun h => huv (hu'_mod.symm.trans (h ▸ hv'_mod))
                have himg' : ({u', v'} : Finset ℕ).image (fun x => x % 2 ^ e) = {u, v} := by
                  rw [Finset.image_insert, Finset.image_singleton, hu'_mod, hv'_mod]
                have hnsame' : ({u', v'} : Finset ℕ) ∉ sameSet := by
                  intro hsame
                  simp only [sameSet, Finset.mem_image] at hsame
                  rcases hsame with ⟨w, hw, hweq⟩
                  have hw_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2
                  have himgw : ({w, w + 2 ^ e} : Finset ℕ).image (fun x => x % 2 ^ e) = {w} := by
                    rw [Finset.image_insert, Finset.image_singleton, Nat.mod_eq_of_lt hw_lt,
                      show w + 2 ^ e = w + 2 ^ e * 1 by ring, Nat.add_mul_mod_self_left,
                      Nat.mod_eq_of_lt hw_lt, Finset.pair_eq_singleton]
                  have hcard2 : ({u, v} : Finset ℕ) = {w} := by rw [← himg', ← hweq, himgw]
                  have := congrArg Finset.card hcard2
                  rw [Finset.card_pair huv, Finset.card_singleton] at this
                  omega
                refine ⟨⟨⟨fun x hx => ?_, Finset.card_pair huv'⟩, hnsame'⟩, himg'⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              rintro (rfl | rfl | rfl | rfl)
              · exact mk_mem (Finset.mem_insert_self u _) (Finset.mem_insert_self v _)
              · exact mk_mem (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · exact mk_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self v _)
              · exact mk_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [hfib_eq]
          have hd1 : ({u, v} : Finset ℕ) ∉
              ({{u, v + 2 ^ e}, {u + 2 ^ e, v}, {u + 2 ^ e, v + 2 ^ e}} : Finset (Finset ℕ)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h)
            · have hv2 : v + 2 ^ e ∈ ({u, v} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv2; omega
            · have hu2 : u + 2 ^ e ∈ ({u, v} : Finset ℕ) := h ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu2; omega
            · have hu2 : u + 2 ^ e ∈ ({u, v} : Finset ℕ) := h ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu2; omega
          have hd2 : ({u, v + 2 ^ e} : Finset ℕ) ∉
              ({{u + 2 ^ e, v}, {u + 2 ^ e, v + 2 ^ e}} : Finset (Finset ℕ)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h)
            · have hu1 : u ∈ ({u + 2 ^ e, v} : Finset ℕ) := h ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1; omega
            · have hu1 : u ∈ ({u + 2 ^ e, v + 2 ^ e} : Finset ℕ) := h ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1; omega
          have hd3 : ({u + 2 ^ e, v} : Finset ℕ) ≠ ({u + 2 ^ e, v + 2 ^ e} : Finset ℕ) := by
            intro h
            have hv1 : v ∈ ({u + 2 ^ e, v + 2 ^ e} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1; omega
          dsimp only [F4]
          rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
          rw [oddResidues_succ_prod_diff_erase e (by omega) hu hv huv
              (Finset.mem_insert_self u _) (Finset.mem_insert_self v _),
            oddResidues_succ_prod_diff_erase e (by omega) hu hv huv
              (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            oddResidues_succ_prod_diff_erase e (by omega) hu hv huv
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self v _),
            oddResidues_succ_prod_diff_erase e (by omega) hu hv huv
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          ring
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        congr 1
        unfold sigmaHat2
        push_cast
        rfl
      have hdiff_zero :
          (4 : ZMod (2 ^ e)) * (∏ r ∈ oddResidues e, (r : ZMod (2 ^ e))) *
            (sigmaHat2 (oddResidues e) : ZMod (2 ^ e)) = 0 := by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ih
        have h4 : (4 : ZMod (2 ^ e)) * (sigmaHat2 (oddResidues e) : ZMod (2 ^ e)) = 0 := by
          rw [show (4 : ZMod (2 ^ e)) * (sigmaHat2 (oddResidues e) : ZMod (2 ^ e)) =
              ((4 * sigmaHat2 (oddResidues e) : ℤ) : ZMod (2 ^ e)) by push_cast; rfl,
            ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine ⟨1 - 2 * k, ?_⟩
          have hpow1 : (4 : ℤ) * (2 : ℤ) ^ (e - 2) = ((2 ^ e : ℕ) : ℤ) := by
            push_cast
            rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_add, show 2 + (e - 2) = e by omega]
          have hpow2 : (2 : ℤ) * (2 : ℤ) ^ (e - 1) = ((2 ^ e : ℕ) : ℤ) := by
            push_cast
            rw [← pow_succ', show e - 1 + 1 = e by omega]
          have hsig : sigmaHat2 (oddResidues e) = (2 : ℤ) ^ (e - 2) - (2 : ℤ) ^ (e - 1) * k := by
            linarith
          calc 4 * sigmaHat2 (oddResidues e)
              = 4 * ((2 : ℤ) ^ (e - 2) - (2 : ℤ) ^ (e - 1) * k) := by rw [hsig]
            _ = (4 * (2 : ℤ) ^ (e - 2)) - 2 * ((2 : ℤ) * (2 : ℤ) ^ (e - 1)) * k := by ring
            _ = ((2 ^ e : ℕ) : ℤ) * (1 - 2 * k) := by rw [hpow1, hpow2]; ring
        calc (4 : ZMod (2 ^ e)) * (∏ r ∈ oddResidues e, (r : ZMod (2 ^ e))) *
                (sigmaHat2 (oddResidues e) : ZMod (2 ^ e))
            = (∏ r ∈ oddResidues e, (r : ZMod (2 ^ e))) *
                ((4 : ZMod (2 ^ e)) * (sigmaHat2 (oddResidues e) : ZMod (2 ^ e))) := by ring
          _ = 0 := by rw [h4, mul_zero]
      rw [hdiff_sum_eq, hdiff_zero, hsame_sum, zero_add]
    have hdvd : ((2 ^ e : ℕ) : ℤ) ∣ sigmaHat2 (oddResidues (e + 1)) - (2 : ℤ) ^ (e + 1 - 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hsucc_eq]
      push_cast
      rw [sub_self]
    rw [show e + 1 - 1 = e by omega]
    exact Int.modEq_iff_dvd.mpr (by simpa [Int.cast_pow] using hdvd) |>.symm

private lemma oddResidues_two : oddResidues 2 = {1, 3} := by decide

/-- **Theorem 16** (Davis 2026):
For `e ≥ 2` and `A : ℤ`, `∏_{i ∈ Sₑ} (A · 2^e + i) ≡ ∏_{i ∈ Sₑ} i [ZMOD 2^(3e - 1)]`. -/
theorem thm16_proof (e : ℕ) (he : 2 ≤ e) (A : ℤ) :
    (∏ i ∈ oddResidues e, (A * (2 : ℤ) ^ e + (i : ℤ))) ≡
      (∏ i ∈ oddResidues e, (i : ℤ)) [ZMOD (2 : ℤ) ^ (3 * e - 1)] := by
  have heven_A : (2 : ℤ) ∣ A * (A + 1) := by
    have hmod := Int.emod_two_eq_zero_or_one A
    refine Int.dvd_of_emod_eq_zero ?_
    rcases hmod with h | h <;> simp [Int.mul_emod, Int.add_emod, h]
  obtain ⟨m, hm⟩ := heven_A
  rcases (by omega : e = 2 ∨ 3 ≤ e) with rfl | he3
  · rw [oddResidues_two]
    have hd : (2 : ℤ) ^ (3 * 2 - 1) ∣
        (∏ i ∈ ({1, 3} : Finset ℕ), (i : ℤ)) -
          (∏ i ∈ ({1, 3} : Finset ℕ), (A * (2 : ℤ) ^ 2 + (i : ℤ))) := by
      refine ⟨-m, ?_⟩
      have h13 : (1 : ℕ) ∉ ({3} : Finset ℕ) := by decide
      simp only [Finset.prod_insert h13, Finset.prod_singleton]
      norm_num
      linarith
    exact Int.modEq_iff_dvd.mpr hd
  · have hzmod :
        (∏ i ∈ oddResidues e,
            ((A : ZMod (2 ^ (3 * e - 1))) * (2 : ZMod (2 ^ (3 * e - 1))) ^ e +
              (i : ZMod (2 ^ (3 * e - 1))))) =
          ∏ i ∈ oddResidues e, (i : ZMod (2 ^ (3 * e - 1))) := by
      let N := 2 ^ (3 * e - 1)
      let G : Finset ℕ → ZMod N := fun t =>
        (∏ _i ∈ t, ((A : ZMod N) * (2 : ZMod N) ^ e)) *
          ∏ i ∈ oddResidues e \ t, (i : ZMod N)
      have hexp :
          (∏ i ∈ oddResidues e, ((A : ZMod N) * (2 : ZMod N) ^ e + (i : ZMod N))) =
            ∑ t ∈ (oddResidues e).powerset, G t := by
        rw [Finset.prod_add]
      rw [hexp]
      rw [← Finset.sum_filter_add_sum_filter_not ((oddResidues e).powerset) (fun t => t.card = 0)]
      have h0 : ∑ t ∈ (oddResidues e).powerset with t.card = 0, G t =
          ∏ i ∈ oddResidues e, (i : ZMod N) := by
        have hflt : ((oddResidues e).powerset.filter (fun t => t.card = 0)) = {∅} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
            Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h, fun h => by subst h; exact ⟨Finset.empty_subset _, rfl⟩⟩
        rw [hflt, Finset.sum_singleton]
        simp [G]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((oddResidues e).powerset.filter (fun t => ¬ t.card = 0)) (fun t => t.card = 1)]
      have h1 :
          ∑ t ∈ ((oddResidues e).powerset.filter (fun t => ¬ t.card = 0)) with t.card = 1, G t =
            (A : ZMod N) * (2 : ZMod N) ^ e * (sigmaHat1 (oddResidues e) : ZMod N) := by
        have hflt :
            (((oddResidues e).powerset.filter (fun t => ¬ t.card = 0)).filter (fun t => t.card = 1)) =
              (oddResidues e).image (fun x => ({x} : Finset ℕ)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
          constructor
          · rintro ⟨⟨ht_sub, _⟩, ht1⟩
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ht1
            exact ⟨x, ht_sub (Finset.mem_singleton_self x), rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨⟨Finset.singleton_subset_iff.mpr hx, by simp⟩, Finset.card_singleton x⟩
        rw [hflt, Finset.sum_image (fun x _ y _ hxy => Finset.singleton_injective hxy)]
        unfold sigmaHat1
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [G, Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]
      rw [← Finset.sum_filter_add_sum_filter_not
        (((oddResidues e).powerset.filter (fun t => ¬ t.card = 0)).filter (fun t => ¬ t.card = 1))
        (fun t => t.card = 2)]
      have h2 :
          ∑ t ∈ (((oddResidues e).powerset.filter (fun t => ¬ t.card = 0)).filter
              (fun t => ¬ t.card = 1)) with t.card = 2, G t =
            ((A : ZMod N) * (2 : ZMod N) ^ e) ^ 2 * (sigmaHat2 (oddResidues e) : ZMod N) := by
        have hflt :
            ((((oddResidues e).powerset.filter (fun t => ¬ t.card = 0)).filter
                (fun t => ¬ t.card = 1)).filter (fun t => t.card = 2)) =
              (oddResidues e).powersetCard 2 := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨⟨hsub, _⟩, _⟩, hc⟩; exact ⟨hsub, hc⟩
          · rintro ⟨hsub, hc⟩; exact ⟨⟨⟨hsub, by omega⟩, by omega⟩, hc⟩
        rw [hflt]
        unfold sigmaHat2
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_card := (Finset.mem_powersetCard.mp ht).2
        simp only [G, Finset.prod_const, ht_card]
      have h3 :
          ∑ t ∈ (((oddResidues e).powerset.filter (fun t => ¬ t.card = 0)).filter
              (fun t => ¬ t.card = 1)) with ¬ t.card = 2, G t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        simp only [Finset.mem_filter] at ht
        have ht3 : 3 ≤ t.card := by omega
        have hpow_zero : (2 : ZMod N) ^ (e * t.card) = 0 := by
          rw [show (2 : ZMod N) ^ (e * t.card) = ((2 ^ (e * t.card) : ℕ) : ZMod N) by norm_cast,
            ZMod.natCast_eq_zero_iff]
          exact Nat.pow_dvd_pow 2
            (le_trans (Nat.sub_le (3 * e) 1) (by rw [mul_comm 3 e]; exact Nat.mul_le_mul_left e ht3))
        simp only [G, Finset.prod_const, mul_pow, ← pow_mul, hpow_zero, mul_zero, zero_mul]
      have hterm1 :
          (A : ZMod N) * (2 : ZMod N) ^ e * (sigmaHat1 (oddResidues e) : ZMod N) =
            (A : ZMod N) * (2 : ZMod N) ^ (3 * e - 2) := by
        have hs1 := lem18_sigmaHat1 e (by omega)
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hs1
        have hdiff_zero :
            (((2 : ℤ) ^ e * sigmaHat1 (oddResidues e) - (2 : ℤ) ^ (3 * e - 2) : ℤ) : ZMod N) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine ⟨-k, ?_⟩
          have hpow1 : (2 : ℤ) ^ e * (2 : ℤ) ^ (2 * e - 2) = (2 : ℤ) ^ (3 * e - 2) := by
            rw [← pow_add, show e + (2 * e - 2) = 3 * e - 2 by omega]
          have hpow2 : (2 : ℤ) ^ e * (2 : ℤ) ^ (2 * e - 1) = ((N : ℕ) : ℤ) := by
            push_cast [N]; rw [← pow_add, show e + (2 * e - 1) = 3 * e - 1 by omega]
          have hsig : sigmaHat1 (oddResidues e) = (2 : ℤ) ^ (2 * e - 2) - (2 : ℤ) ^ (2 * e - 1) * k := by
            linarith
          calc (2 : ℤ) ^ e * sigmaHat1 (oddResidues e) - (2 : ℤ) ^ (3 * e - 2)
              = (2 : ℤ) ^ e * ((2 : ℤ) ^ (2 * e - 2) - (2 : ℤ) ^ (2 * e - 1) * k) -
                  (2 : ℤ) ^ (3 * e - 2) := by rw [hsig]
            _ = (2 : ℤ) ^ (3 * e - 2) - ((N : ℕ) : ℤ) * k - (2 : ℤ) ^ (3 * e - 2) := by
                  rw [mul_sub, hpow1, ← mul_assoc, hpow2]
            _ = ((N : ℕ) : ℤ) * (-k) := by ring
        rw [Int.cast_sub, sub_eq_zero] at hdiff_zero
        push_cast at hdiff_zero
        rw [mul_assoc, hdiff_zero]
      have hterm2 :
          ((A : ZMod N) * (2 : ZMod N) ^ e) ^ 2 * (sigmaHat2 (oddResidues e) : ZMod N) =
            (A : ZMod N) ^ 2 * (2 : ZMod N) ^ (3 * e - 2) := by
        have hs2 := lem19_sigmaHat2 e (by omega)
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hs2
        have hdiff_zero :
            (((2 : ℤ) ^ (2 * e) * sigmaHat2 (oddResidues e) - (2 : ℤ) ^ (3 * e - 2) : ℤ) : ZMod N) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine ⟨-k, ?_⟩
          have hpow1 : (2 : ℤ) ^ (2 * e) * (2 : ℤ) ^ (e - 2) = (2 : ℤ) ^ (3 * e - 2) := by
            rw [← pow_add, show 2 * e + (e - 2) = 3 * e - 2 by omega]
          have hpow2 : (2 : ℤ) ^ (2 * e) * (2 : ℤ) ^ (e - 1) = ((N : ℕ) : ℤ) := by
            push_cast [N]; rw [← pow_add, show 2 * e + (e - 1) = 3 * e - 1 by omega]
          have hsig : sigmaHat2 (oddResidues e) = (2 : ℤ) ^ (e - 2) - (2 : ℤ) ^ (e - 1) * k := by
            linarith
          calc (2 : ℤ) ^ (2 * e) * sigmaHat2 (oddResidues e) - (2 : ℤ) ^ (3 * e - 2)
              = (2 : ℤ) ^ (2 * e) * ((2 : ℤ) ^ (e - 2) - (2 : ℤ) ^ (e - 1) * k) -
                  (2 : ℤ) ^ (3 * e - 2) := by rw [hsig]
            _ = (2 : ℤ) ^ (3 * e - 2) - ((N : ℕ) : ℤ) * k - (2 : ℤ) ^ (3 * e - 2) := by
                  rw [mul_sub, hpow1, ← mul_assoc, hpow2]
            _ = ((N : ℕ) : ℤ) * (-k) := by ring
        rw [Int.cast_sub, sub_eq_zero] at hdiff_zero
        push_cast at hdiff_zero
        calc ((A : ZMod N) * (2 : ZMod N) ^ e) ^ 2 * (sigmaHat2 (oddResidues e) : ZMod N)
            = (A : ZMod N) ^ 2 * ((2 : ZMod N) ^ (2 * e) * (sigmaHat2 (oddResidues e) : ZMod N)) := by
                rw [mul_pow, ← pow_mul, mul_comm e 2, mul_assoc]
          _ = (A : ZMod N) ^ 2 * (2 : ZMod N) ^ (3 * e - 2) := by rw [hdiff_zero]
      have herr_zero :
          (A : ZMod N) * (2 : ZMod N) ^ (3 * e - 2) +
            (A : ZMod N) ^ 2 * (2 : ZMod N) ^ (3 * e - 2) = 0 := by
        have hm' : ((2 ^ (3 * e - 2) * (A * (A + 1)) : ℤ) : ZMod N) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine ⟨m, ?_⟩
          have hpow : (2 : ℤ) ^ (3 * e - 2) * 2 = ((N : ℕ) : ℤ) := by
            push_cast [N]; rw [← pow_succ, show 3 * e - 2 + 1 = 3 * e - 1 by omega]
          calc (2 : ℤ) ^ (3 * e - 2) * (A * (A + 1))
              = ((2 : ℤ) ^ (3 * e - 2) * 2) * m := by rw [hm]; ring
            _ = ((N : ℕ) : ℤ) * m := by rw [hpow]
        push_cast at hm'
        calc (A : ZMod N) * (2 : ZMod N) ^ (3 * e - 2) + (A : ZMod N) ^ 2 * (2 : ZMod N) ^ (3 * e - 2)
            = (2 : ZMod N) ^ (3 * e - 2) * ((A : ZMod N) * ((A : ZMod N) + 1)) := by ring
          _ = 0 := hm'
      rw [h0, h1, h2, h3, hterm1, hterm2]
      calc (∏ i ∈ oddResidues e, (i : ZMod N)) +
              ((A : ZMod N) * (2 : ZMod N) ^ (3 * e - 2) +
                ((A : ZMod N) ^ 2 * (2 : ZMod N) ^ (3 * e - 2) + 0))
          = (∏ i ∈ oddResidues e, (i : ZMod N)) +
              ((A : ZMod N) * (2 : ZMod N) ^ (3 * e - 2) +
                (A : ZMod N) ^ 2 * (2 : ZMod N) ^ (3 * e - 2)) := by ring
        _ = ∏ i ∈ oddResidues e, (i : ZMod N) := by rw [herr_zero, add_zero]
    have hdvd : ((2 ^ (3 * e - 1) : ℕ) : ℤ) ∣
        (∏ i ∈ oddResidues e, (i : ℤ)) - ∏ i ∈ oddResidues e, (A * (2 : ℤ) ^ e + (i : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      push_cast
      rw [hzmod, sub_self]
    exact Int.modEq_iff_dvd.mpr (by simpa [Int.cast_pow] using hdvd)

/-- **Corollary 17** (Davis 2026):
For `e ≥ 2`, `j ≥ 0`, and `A B : ℤ`,
`∏_{i ∈ Sₑ} (A · 2^e + i)^(2^j) ≡ ∏_{i ∈ Sₑ} (B · 2^e + i)^(2^j) [ZMOD 2^(3e - 1 + j)]`. -/
theorem cor17_proof (e j : ℕ) (he : 2 ≤ e) (A B : ℤ) :
    (∏ i ∈ oddResidues e, (A * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j)) ≡
      (∏ i ∈ oddResidues e, (B * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j))
        [ZMOD (2 : ℤ) ^ (3 * e - 1 + j)] := by
  let P : ℤ → ℤ := fun C => ∏ i ∈ oddResidues e, (C * (2 : ℤ) ^ e + (i : ℤ))
  have hP_odd : ∀ C : ℤ, (P C : ZMod 2) = 1 := by
    intro C
    dsimp only [P]
    push_cast
    refine Finset.prod_eq_one fun i hi => ?_
    have hi_odd := (Finset.mem_filter.mp hi).2
    have h2e : ((2 : ZMod 2) ^ e) = 0 := by
      rw [show (2 : ZMod 2) ^ e = ((2 ^ e : ℕ) : ZMod 2) by norm_cast, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self 2 (by omega)
    have hi_one : (i : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, hi_odd]; rfl
    rw [h2e, mul_zero, zero_add, hi_one]
  have hmain : ∀ k : ℕ, (P A) ^ (2 ^ k) ≡ (P B) ^ (2 ^ k) [ZMOD (2 : ℤ) ^ (3 * e - 1 + k)] := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, pow_one, add_zero]
      exact (thm16_proof e he A).trans (thm16_proof e he B).symm
    | succ k ih =>
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ih
      have hadd_even : (2 : ℤ) ∣ (P B) ^ (2 ^ k) + (P A) ^ (2 ^ k) := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
          Int.cast_add, Int.cast_pow, Int.cast_pow, hP_odd B, hP_odd A]
        simp
        decide
      obtain ⟨s, hs⟩ := hadd_even
      rw [Int.modEq_iff_dvd]
      refine ⟨t * s, ?_⟩
      have hpow2 : (2 : ℤ) ^ (3 * e - 1 + k) * 2 = (2 : ℤ) ^ (3 * e - 1 + (k + 1)) := by
        rw [← pow_succ, add_assoc]
      calc (P B) ^ (2 ^ (k + 1)) - (P A) ^ (2 ^ (k + 1))
          = ((P B) ^ (2 ^ k)) ^ 2 - ((P A) ^ (2 ^ k)) ^ 2 := by
              rw [← pow_mul, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by rw [pow_succ]]
        _ = ((P B) ^ (2 ^ k) - (P A) ^ (2 ^ k)) * ((P B) ^ (2 ^ k) + (P A) ^ (2 ^ k)) := by ring
        _ = ((2 : ℤ) ^ (3 * e - 1 + k) * t) * (2 * s) := by rw [ht, hs]
        _ = (2 : ℤ) ^ (3 * e - 1 + (k + 1)) * (t * s) := by rw [← hpow2]; ring
  simpa only [P, Finset.prod_pow] using hmain j

end OddPartTwoPowFact
