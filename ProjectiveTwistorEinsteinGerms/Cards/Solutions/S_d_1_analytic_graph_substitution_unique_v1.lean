module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_graph_substitution_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_graph_normal_ideal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

theorem S_d_1_analytic_graph_substitution_unique_v1 (hdivision : T_d_1_analytic_graph_normal_ideal) :
    T_d_1_analytic_graph_substitution_unique := by
  intro E ι R _ _ _ _ _ _ q g hg I hI F G hparameters hnormal hmem
  let Rg := d1_analyticGraph_restrict g hg
  let s := d1_analyticGraph_parameters q (g q)
  let normal := d1_analyticGraph_normal g hg
  have hpow (n : ℕ) (p : D1AnalyticGerm (q, g q)) : F p - G p ∈ I ^ n := by
    induction n generalizing p with
    | zero => simp [Ideal.one_eq_top]
    | succ n ih =>
      obtain ⟨a, ha, _⟩ := (hdivision q g hg).2 p
      let z := ∑ i, a i * normal i
      have hp : p = s (Rg p) + z := sub_eq_iff_eq_add'.mp ha
      have hdiff : F p - G p = ∑ i, (F (a i) - G (a i)) * F (normal i) := by
        calc
          F p - G p = F (s (Rg p) + z) - G (s (Rg p) + z) :=
            congrArg (fun x => F x - G x) hp
          _ = F z - G z := by simp only [s, map_add, hparameters, add_sub_add_left_eq_sub]
          _ = _ := by
            dsimp [z]
            rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, map_mul, ← hnormal i, sub_mul]
      rw [hdiff, pow_succ]
      exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul (ih (a i)) (hmem i)
  obtain ⟨n, hn⟩ := hI
  ext p
  have hp := hpow n p
  rw [hn, Ideal.zero_eq_bot] at hp
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hp)

end ProjectiveTwistorEinsteinGerms.Cards
