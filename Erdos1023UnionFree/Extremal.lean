module

public import Erdos1023UnionFree.Counting
import Mathlib.Tactic

namespace Erdos1023
open Finset

private lemma uniform_family (U : Finset ℕ) (k : ℕ) : (U.powersetCard k).SubfamilyUnionFree := by
  intro A ha T ht hne he
  obtain ⟨B, hb⟩ := hne
  have hba : B ⊆ A := he ▸ (Finset.le_sup (f := id) hb : B ⊆ T.sup id)
  obtain ⟨hne', hB⟩ := mem_erase.mp (ht hb)
  have hlt := card_lt_card (hba.ssubset_of_ne hne')
  rw [(mem_powersetCard.mp ha).2, (mem_powersetCard.mp hB).2] at hlt
  exact hlt.false

public theorem extremal_bounds (n : ℕ) :
    n.choose (n/2) ≤ F n ∧ (F n : ℝ) ≤ n.choose (n/2) + (2 : ℝ)^(n+1)/(n+1) := by
  let U := Icc 1 n
  have hsize : U.card = n := by simp [U, Nat.card_Icc]
  let E := {m : ℕ | ∃ S ⊆ U.powerset, S.SubfamilyUnionFree ∧ S.card = m}
  have hb : BddAbove E := ⟨U.powerset.card, by rintro m ⟨S, hs, _, rfl⟩; exact card_le_card hs⟩
  have hm : n.choose (n/2) ∈ E := ⟨U.powersetCard (n/2),
    fun A ha ↦ mem_powerset.mpr (mem_powersetCard.mp ha).1, uniform_family U (n/2),
    by rw [card_powersetCard, hsize]⟩
  refine ⟨le_csSup hb hm, ?_⟩
  obtain ⟨S, hs, hf, he⟩ := Nat.sSup_mem ⟨_, hm⟩ hb
  have h := family_bound U S (fun A ha ↦ mem_powerset.mp (hs ha)) hf
  rwa [hsize, he] at h

end Erdos1023
