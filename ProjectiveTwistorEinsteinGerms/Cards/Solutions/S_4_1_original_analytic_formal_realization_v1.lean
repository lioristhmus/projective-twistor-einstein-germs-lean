module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_original_analytic_formal_realization

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_1_original_analytic_formal_realization_v1 :
    T_4_1_original_analytic_formal_realization := by
  unfold T_4_1_original_analytic_formal_realization
  intro R M hR hM X₀ hX₀
  exact OriginalAnalyticFormalRealization.original_analytic_formal_realization R M hR hM X₀ hX₀

end ProjectiveTwistorEinsteinGerms.Cards
