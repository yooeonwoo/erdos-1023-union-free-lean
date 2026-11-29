module

/- Copyright 2026 The Formal Conjectures Authors (upstream declarations).
   SPDX-License-Identifier: Apache-2.0 -/

public import Erdos1023UnionFree
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Asymptotics

namespace Erdos1023

theorem erdos_1023 :
    ∃ c : ℝ, 0 < c ∧
      ((fun n : ℕ => (F n : ℝ)) ~[atTop]
        (fun n : ℕ => c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ))) := by
  exact ⟨_, by positivity, scaled_equiv⟩

theorem erdos_1023.variants.erdos_kleitman :
    (fun n : ℕ => (F n : ℝ)) =Θ[atTop] (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := erdos_1023
  have hθ := h.isTheta
  simp only [mul_div_assoc] at hθ
  exact hθ.of_const_mul_right hc.ne'

theorem erdos_1023.variants.hunter :
    (fun n : ℕ => (F n : ℝ)) ~[atTop] (fun n : ℕ => (n.choose (n / 2) : ℝ)) := by
  exact middle_equiv

end Erdos1023
