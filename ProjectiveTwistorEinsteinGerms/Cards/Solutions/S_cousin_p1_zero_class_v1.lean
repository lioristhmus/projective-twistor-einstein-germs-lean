module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_zero_class
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `e_N = b_N + A_N`, `e_S = b_S + A_S`; compatibility from the `(i, i)` relation and
`c i i = 0`. -/
theorem S_cousin_p1_zero_class_v1 : T_cousin_p1_zero_class := by
  intro E _ _ ι m W c x₀ r R F AN AS b hcompat hcoc hb hbc hbF hAN hAS hF
  refine ⟨fun s i p => b s i p + cond s (AS p) (AN p), fun s i => ?_, fun s i j p hp => ?_,
    fun i x ζ hx h1 h2 hi => ?_⟩
  · cases s
    · exact (hb false i).add (hAN.mono Set.inter_subset_right)
    · exact (hb true i).add (hAS.mono Set.inter_subset_right)
  · show c s i j p = (b s j p + cond s (AS p) (AN p)) - (b s i p + cond s (AS p) (AN p))
    rw [hbc s i j p hp]
    ring
  · have hζ0 : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg ζ) h2
      exact absurd h1 (not_lt.2 (inv_pos.2 hRpos).le)
    have hiS : (x, ζ⁻¹) ∈ W true i := (hcompat i x ζ hζ0).1 hi
    have e := hbF i i x ζ hx h1 h2 hi hiS
    have hcii := hcoc false i i i (x, ζ) ⟨⟨hi, hi⟩, hi⟩
    have hFx := hF x hx ζ h1 h2
    show b false i (x, ζ) + AN (x, ζ) = ζ ^ m * (b true i (x, ζ⁻¹) + AS (x, ζ⁻¹))
    linear_combination e + hFx - hcii

end ProjectiveTwistorEinsteinGerms.Cards
