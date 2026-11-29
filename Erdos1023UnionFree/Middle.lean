module

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace Erdos1023
open Filter Real
open scoped Topology

/-- Normalized layer sizes at an odd index and the following even index agree. -/
private lemma rounded_layer (n : ℕ) :
    (n.choose (n/2) : ℝ) / 2^n =
      ((2*((n+1)/2)).choose ((n+1)/2) : ℝ) / 2^(2*((n+1)/2)) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h : n = 2*k := by omega
    rw [show (n+1)/2 = k by omega, show n/2 = k by omega, h]
  · have h : n = 2*k+1 := by omega
    rw [show (n+1)/2 = k+1 by omega, show n/2 = k by omega, h,
      show 2*(k+1) = (2*k+1)+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half, pow_succ]
    push_cast
    ring

private lemma wallis_layer (k : ℕ) :
    (((2*k).choose k : ℝ) / 2^(2*k))^2 * (2*k+1) = (Wallis.W k)⁻¹ := by
  have hf := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2*k))
  rw [show 2*k-k=k by omega] at hf
  push_cast at hf
  rw [Wallis.W_eq_factorial_ratio, ← hf, show 4*k = (2*k)*2 by omega, pow_mul (2 : ℝ) (2*k) 2]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Wallis's product gives the normalization for every index, including odd indices. -/
public theorem middle_limit :
    Tendsto (fun n : ℕ ↦ (n.choose (n/2) : ℝ) / 2^n * √(n : ℝ))
      atTop (𝓝 (√(1 / (π/2)))) := by
  let k (n : ℕ) := (n+1)/2
  have hk : Tendsto k atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨2*b, fun a ha ↦ by dsimp [k]; omega⟩
  have hw := Wallis.tendsto_W_nhds_pi_div_two.comp hk
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2*(k n : ℝ)+1)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_natCast_div_add_atTop (2 : ℝ))
      tendsto_const_nhds
    · intro n
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (by dsimp [k]; omega : 2*k n + 1 ≤ n+2)
    · intro n
      apply (div_le_one (by positivity)).mpr
      have hn : n ≤ 2*k n+1 := by dsimp [k]; omega
      have hh : (n : ℝ) ≤ ((2*k n+1 : ℕ) : ℝ) := Nat.cast_le.mpr hn
      push_cast at hh
      exact hh
  apply ((hratio.div hw (by positivity : π/2 ≠ 0)).sqrt).congr
  intro n
  dsimp [Function.comp_def]
  rw [rounded_layer]
  have h := wallis_layer (k n)
  change √((n : ℝ) / (2*(k n : ℝ)+1) / Wallis.W (k n)) =
    (((2*k n).choose (k n) : ℝ) / 2^(2*k n)) * √(n : ℝ)
  have hW := Wallis.W_pos (k n)
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity)]
  have hp : (2*(k n : ℝ)+1) ≠ 0 := by positivity
  rw [div_eq_mul_inv _ (Wallis.W _), ← h]
  field_simp

end Erdos1023
