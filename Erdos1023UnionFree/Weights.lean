module

public import Erdos1023UnionFree.Definitions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open Finset

namespace Erdos1023

/-- In a nonempty member of the family there is a point missed by every smaller member. -/
private theorem private_point {S : Finset (Finset ℕ)} (h : S.SubfamilyUnionFree)
    {U : Finset ℕ} (hu : U ∈ S) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ A ∈ S, A ⊂ U → x ∉ A := by
  classical
  let T := (S.erase U).filter (· ⊆ U)
  by_contra! hbad
  have he : T.sup id = U := by
    apply le_antisymm
    · exact Finset.sup_le fun A hA ↦ (mem_filter.mp hA).2
    · intro x hx
      obtain ⟨A, ha, hlt, hxa⟩ := hbad x hx
      exact (le_sup (f := id) (mem_filter.mpr ⟨mem_erase.mpr ⟨hlt.ne, ha⟩, hlt.le⟩) :
        A ⊆ T.sup id) hxa
  have ht : T.Nonempty := by
    by_contra! hz
    simp [hz] at he
    exact hne.ne_empty he.symm
  exact h U hu T (filter_subset _ _) ht he

private noncomputable def weight (n a : ℕ) : ℝ := ((a : ℝ) * n.choose a)⁻¹

private lemma weight_step {n a : ℕ} (ha : a ≤ n) (hp : 0 < a) :
    (n + 1 : ℝ) * weight (n+1) a = (n + 1 - a : ℝ) * weight n a := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n a)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h
  push_cast at h
  have hn : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have hn' : ((n+1).choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : a ≤ n+1)).ne'
  have hap : (a : ℝ) ≠ 0 := by positivity
  unfold weight
  field_simp
  linear_combination h

/-- A family supported on ranks at least r has total inverse rank-binomial
weight at most 1/r. Delete one ground point and average, unless the ground
set itself is present, in which case its private point gives a single deletion. -/
public theorem rank_bound {r : ℕ} (hr : 0 < r) (U : Finset ℕ) (S : Finset (Finset ℕ))
    (hs : ∀ A ∈ S, A ⊆ U) (hf : S.SubfamilyUnionFree) (hl : ∀ A ∈ S, r ≤ A.card) :
    ∑ A ∈ S, ((A.card : ℝ) * U.card.choose A.card)⁻¹ ≤ (r : ℝ)⁻¹ := by
  classical
  change ∑ A ∈ S, weight U.card A.card ≤ _
  generalize hn : U.card = n
  induction n generalizing U S with
  | zero =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha ↦ by
      have := card_le_card (hs A ha)
      have := hl A ha
      omega
    simp [he]
  | succ n ih =>
    let D (x : ℕ) := S.filter (fun A ↦ x ∉ A)
    have hb (x : ℕ) (hx : x ∈ U) :
        ∑ A ∈ D x, weight n A.card ≤ (r : ℝ)⁻¹ := by
      apply ih (U.erase x) (D x)
      · intro A ha
        obtain ⟨has, hax⟩ := mem_filter.mp ha
        exact fun y hy ↦ mem_erase.mpr ⟨fun e ↦ hax (e ▸ hy), hs A has hy⟩
      · intro A ha T ht
        apply hf A (mem_filter.mp ha).1 T
        exact fun B hB ↦ mem_erase.mpr ⟨(mem_erase.mp (ht hB)).1,
          (mem_filter.mp (mem_erase.mp (ht hB)).2).1⟩
      · exact fun A ha ↦ hl A (mem_filter.mp ha).1
      · rw [card_erase_of_mem hx, hn]; omega
    have hmul : 0 < (n + 1 : ℝ) := by positivity
    apply le_of_mul_le_mul_left (a := (n+1 : ℝ)) _ hmul
    by_cases hu : U ∈ S
    · obtain ⟨x, hx, hprivate⟩ := private_point hf hu (card_pos.mp (by omega))
      have hd : D x = S.erase U := by
        ext A
        simp only [D, mem_filter, mem_erase]
        constructor
        · rintro ⟨ha, hxa⟩
          exact ⟨fun e ↦ hxa (e ▸ hx), ha⟩
        · rintro ⟨hne, ha⟩
          exact ⟨ha, hprivate A ha ((hs A ha).ssubset_of_ne hne)⟩
      have hrn := hl U hu
      have hdpos : 0 ≤ (n+1-r : ℝ) := by exact sub_nonneg.mpr (by exact_mod_cast (hn ▸ hrn))
      have hsum : (n+1 : ℝ) * ∑ A ∈ D x, weight (n+1) A.card ≤
          (n+1-r : ℝ) * ∑ A ∈ D x, weight n A.card := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun A ha ↦ ?_
        obtain ⟨hne, has⟩ := mem_erase.mp (hd ▸ ha)
        have hac := card_lt_card ((hs A has).ssubset_of_ne hne)
        rw [weight_step (by omega) (hr.trans_le (hl A has))]
        apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
        have := hl A has
        exact sub_le_sub_left (by exact_mod_cast this) _
      have hs' := hsum.trans (mul_le_mul_of_nonneg_left (hb x hx) hdpos)
      rw [hd] at hs'
      rw [← add_sum_erase S _ hu, hn, mul_add]
      have htop : (n+1 : ℝ) * weight (n+1) (n+1) = 1 := by
        simp [weight, hmul.ne']
      rw [htop]
      have hri : (r : ℝ) * (r : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      linarith
    · have hh := sum_le_sum (s := U) fun x hx ↦ hb x hx
      simp only [D, sum_filter] at hh
      rw [sum_comm] at hh
      have he (A : Finset ℕ) (ha : A ∈ S) :
          ∑ x ∈ U, (if x ∉ A then weight n A.card else 0) =
            (n+1 : ℝ) * weight (n+1) A.card := by
        have hac := card_lt_card ((hs A ha).ssubset_of_ne (fun e ↦ hu (e ▸ ha)))
        rw [weight_step (by omega) (hr.trans_le (hl A ha)), ← sum_filter]
        have heq : U.filter (fun x ↦ x ∉ A) = U \ A := by ext; simp
        rw [heq, sum_const, nsmul_eq_mul, card_sdiff_of_subset (hs A ha),
          Nat.cast_sub (card_le_card (hs A ha)), hn, Nat.cast_succ]
      simpa only [sum_congr rfl he, ← mul_sum, sum_const, nsmul_eq_mul, hn, Nat.cast_succ] using hh

end Erdos1023
