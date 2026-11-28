module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_solution_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_mixed_wronskian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_3_solution_transport_v1 : T_5_3_mixed_wronskian → T_5_3_solution_transport := by
  intro conserved A _ _ D κ F y dy connected fundamental sol t ht
  obtain ⟨opened, hzero, init, columns⟩ := fundamental
  have col (j : Fin 2) := fun (u : ℂ) (hu : u ∈ D) => columns u hu j
  have a := conserved A D κ y dy (fun u => F u 0 1) (fun u => F u 1 1)
    opened connected sol (col 1) t ht 0 hzero
  have b := conserved A D κ (fun u => F u 0 0) (fun u => F u 1 0) y dy
    opened connected (col 0) sol t ht 0 hzero
  have det := conserved A D κ (fun u => F u 0 0) (fun u => F u 1 0)
    (fun u => F u 0 1) (fun u => F u 1 1) opened connected (col 0) (col 1) t ht 0 hzero
  simp [init] at a b det
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · calc
      y t = y t * (F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0) := by rw [det, mul_one]
      _ = F t 0 0 * (y t * F t 1 1 - F t 0 1 * dy t) +
          F t 0 1 * (F t 0 0 * dy t - y t * F t 1 0) := by ring
      _ = _ := by rw [a, b]
  · calc
      dy t = dy t * (F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0) := by rw [det, mul_one]
      _ = F t 1 0 * (y t * F t 1 1 - F t 0 1 * dy t) +
          F t 1 1 * (F t 0 0 * dy t - y t * F t 1 0) := by ring
      _ = _ := by rw [a, b]

end ProjectiveTwistorEinsteinGerms.Cards
