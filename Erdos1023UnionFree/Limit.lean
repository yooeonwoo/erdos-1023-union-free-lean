module

public import Erdos1023UnionFree.Extremal
public import Erdos1023UnionFree.Middle
import Mathlib.Tactic

namespace Erdos1023
open Filter Real Asymptotics
open scoped Topology

private lemma error_limit :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n+1) * √(n : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hs (a := (2 : ℝ)))
  · exact Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < √(n : ℝ) := by positivity
    apply (le_div_iff₀ hp).mpr
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
    field_simp
    linarith

private lemma extremal_limit :
    Tendsto (fun n : ℕ ↦ (F n : ℝ) / 2^n * √(n : ℝ)) atTop (𝓝 (√(1/(π/2)))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le middle_limit
    (by simpa only [add_zero] using middle_limit.add error_limit)
  · intro n
    have h : (n.choose (n/2) : ℝ) ≤ F n := by exact_mod_cast (extremal_bounds n).1
    dsimp
    gcongr
  · intro n
    have h := (extremal_bounds n).2
    have h' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^n)) (Real.sqrt_nonneg (n:ℝ))
    dsimp
    convert h' using 1
    rw [pow_succ]
    field_simp

public theorem middle_equiv :
    (fun n : ℕ => (F n : ℝ)) ~[atTop] (fun n : ℕ => (n.choose (n/2) : ℝ)) := by
  apply isEquivalent_of_tendsto_one
  have hc : √(1/(π/2)) ≠ 0 := by positivity
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from
    (div_self hc ▸ extremal_limit.div middle_limit hc)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ((F n : ℝ) / 2^n * √(n:ℝ)) / ((n.choose (n/2) : ℝ) / 2^n * √(n:ℝ)) = _
  have hs : √(n:ℝ) ≠ 0 := by positivity
  simp [field]

public theorem scaled_equiv :
    (fun n : ℕ => (F n : ℝ)) ~[atTop]
      (fun n : ℕ => √(1/(π/2)) * 2^n / (n:ℝ)^(1/2:ℝ)) := by
  apply isEquivalent_of_tendsto_one
  have hc : √(1/(π/2)) ≠ 0 := by positivity
  have h := extremal_limit.div_const (√(1/(π/2)))
  rw [div_self hc] at h
  apply h.congr
  intro n
  change (F n : ℝ) / 2^n * √(n:ℝ) / _ = (F n : ℝ) / (_ * 2^n / (n:ℝ)^(1/2:ℝ))
  rw [← Real.sqrt_eq_rpow]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

end Erdos1023
