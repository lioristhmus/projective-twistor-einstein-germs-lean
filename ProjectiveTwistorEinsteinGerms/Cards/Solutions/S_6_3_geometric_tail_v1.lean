module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_3_geometric_tail_v1 : T_6_3_geometric_tail := by
  unfold T_6_3_geometric_tail
  intro E _ a s M q hq0 hq1 hs ha N
  have ht : HasSum (fun n => a (n + (N + 1))) (s - ∑ i ∈ Finset.range (N + 1), a i) :=
    (hasSum_nat_add_iff' (N + 1)).mpr hs
  have hg : HasSum (fun n : ℕ => M * q ^ (N + 1) * q ^ n) (M * q ^ (N + 1) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * q ^ (N + 1))
  have hb : ∀ n : ℕ, ‖a (n + (N + 1))‖ ≤ M * q ^ (N + 1) * q ^ n := by
    intro n
    have h := ha (n + (N + 1))
    rw [pow_add, mul_comm (q ^ n), ← mul_assoc] at h
    exact h
  rw [div_eq_mul_inv]
  exact ht.norm_le_of_bounded hg hb

end ProjectiveTwistorEinsteinGerms.Cards
