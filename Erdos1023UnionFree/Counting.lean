module

public import Erdos1023UnionFree.Weights
import Mathlib.Tactic

namespace Erdos1023
open Finset

private def peak (n i : ℕ) : ℝ := n.choose (min i (n/2))

private lemma peak_step (n i : ℕ) :
    0 ≤ peak n (i+1) - peak n i ∧
      (n.choose (i+1) : ℝ) - n.choose i ≤ peak n (i+1) - peak n i := by
  by_cases h : i < n/2
  · simp only [peak, min_eq_left h.le, min_eq_left (Nat.succ_le_iff.mpr h), le_refl, and_true]
    exact sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_succ_of_lt_half_left h)
  · have h' : n/2 ≤ i := by omega
    simp only [peak, min_eq_right h', min_eq_right (by omega : n/2 ≤ i+1), sub_self,
      le_refl, true_and, sub_nonpos]
    have hmul := Nat.choose_succ_right_eq n i
    have hle : n.choose (i+1) * (i+1) ≤ n.choose i * (i+1) := by
      rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast Nat.le_of_mul_le_mul_right hle (by omega : 0 < i+1)

/-- These nonnegative multipliers pay for the increase in rank times layer size. -/
private def coeff (n i : ℕ) : ℝ :=
  ((i : ℝ)+1) * (peak n (i+1) - peak n i) + n.choose i

private lemma coeff_nonneg (n i : ℕ) : 0 ≤ coeff n i := by
  unfold coeff
  have := (peak_step n i).1
  positivity

private lemma cover (n a : ℕ) :
    (a : ℝ) * n.choose a ≤ ∑ i ∈ range a, coeff n i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hs := mul_le_mul_of_nonneg_left (peak_step n a).2 (by positivity : 0 ≤ (a:ℝ)+1)
    unfold coeff at ih ⊢
    linarith

private lemma total_cost (n : ℕ) :
    1 + ∑ i ∈ range n, coeff n i * (((i : ℝ)+1)⁻¹) ≤
      n.choose (n/2) + (2 : ℝ)^(n+1)/(n+1) := by
  have hcost (i : ℕ) : coeff n i * (((i : ℝ)+1)⁻¹) =
      (peak n (i+1) - peak n i) + ((n+1).choose (i+1) : ℝ) / (n+1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n i)
    push_cast at h
    unfold coeff
    field_simp
    linear_combination h
  simp_rw [hcost]
  rw [sum_add_distrib, sum_range_sub, ← sum_div]
  simp only [peak, min_eq_right (Nat.div_le_self n 2), zero_min, Nat.choose_zero_right,
    Nat.cast_one]
  have hsum : ∑ i ∈ range n, ((n+1).choose (i+1) : ℝ) ≤ 2^(n+1) := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose (n+1))
    push_cast at he
    rw [sum_range_succ', sum_range_succ] at he
    linarith [show (0 : ℝ) ≤ (n+1).choose (n+1) by positivity]
  linarith [div_le_div_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ n+1)]

/-- A finite, explicit error term for the extremal bound. -/
public theorem family_bound (U : Finset ℕ) (S : Finset (Finset ℕ))
    (hs : ∀ A ∈ S, A ⊆ U) (hf : S.SubfamilyUnionFree) :
    (S.card : ℝ) ≤ U.card.choose (U.card/2) + (2 : ℝ)^(U.card+1)/(U.card+1) := by
  classical
  let n := U.card
  let g (A : Finset ℕ) := ((A.card : ℝ) * n.choose A.card)⁻¹
  let T (i : ℕ) := S.filter (fun A ↦ i < A.card)
  have hrank (i : ℕ) : ∑ A ∈ T i, g A ≤ ((i : ℝ)+1)⁻¹ := by
    simpa only [Nat.cast_succ] using rank_bound (r := i+1) (by omega) U (T i)
      (fun A ha ↦ hs A (mem_filter.mp ha).1)
      (fun A ha Q hQ ↦ hf A (mem_filter.mp ha).1 Q fun B hb ↦
        mem_erase.mpr ⟨(mem_erase.mp (hQ hb)).1, (mem_filter.mp (mem_erase.mp (hQ hb)).2).1⟩)
      (fun _ ha ↦ (mem_filter.mp ha).2)
  have hw (A : Finset ℕ) (ha : A ∈ S) (hz : A ≠ ∅) :
      1 ≤ ∑ i ∈ range n, (if i < A.card then coeff n i * g A else 0) := by
    have hak : A.card ≤ n := card_le_card (hs A ha)
    have hq : 0 < (A.card : ℝ) * n.choose A.card :=
      mul_pos (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
        (by exact_mod_cast Nat.choose_pos hak)
    rw [← sum_filter]
    have he : (range n).filter (· < A.card) = range A.card := by ext; simp; omega
    rw [he, ← sum_mul]
    change 1 ≤ _ * ((A.card : ℝ) * n.choose A.card)⁻¹
    simpa only [mul_inv_cancel₀ hq.ne'] using
      mul_le_mul_of_nonneg_right (cover n A.card) (inv_nonneg.mpr hq.le)
  have heach (A : Finset ℕ) (ha : A ∈ S.erase ∅) := hw A (mem_erase.mp ha).2 (mem_erase.mp ha).1
  have hcard : (S.card : ℝ) ≤ 1 + ((S.erase ∅).card : ℝ) := by
    exact_mod_cast (by by_cases h : ∅ ∈ S <;> simp [h, card_erase_of_mem]; omega :
      S.card ≤ 1 + (S.erase ∅).card)
  apply le_trans hcard
  apply le_trans _ (total_cost n)
  apply add_le_add_right
  calc
    ((S.erase ∅).card : ℝ) = ∑ _ ∈ S.erase ∅, (1 : ℝ) := by simp
    _ ≤ ∑ A ∈ S.erase ∅, ∑ i ∈ range n, (if i < A.card then coeff n i * g A else 0) :=
      sum_le_sum heach
    _ ≤ ∑ A ∈ S, ∑ i ∈ range n, (if i < A.card then coeff n i * g A else 0) := by
      apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      intro A _ _
      apply sum_nonneg
      intro i _
      split_ifs
      · exact mul_nonneg (coeff_nonneg ..) (by unfold g; positivity)
      · rfl
    _ = ∑ i ∈ range n, coeff n i * ∑ A ∈ T i, g A := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, ← sum_filter]
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrank i) (coeff_nonneg ..)

end Erdos1023
