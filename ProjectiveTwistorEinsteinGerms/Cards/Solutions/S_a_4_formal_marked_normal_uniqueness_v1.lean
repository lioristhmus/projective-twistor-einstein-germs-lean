module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_a_4_formal_marked_normal_uniqueness_v1 : T_a_4_formal_marked_normal_uniqueness := by
  unfold T_a_4_formal_marked_normal_uniqueness
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ U Λ
    obtain ⟨g, hg, hu⟩ :=
      OriginalFormalEinstein.existsUnique_marked_normal_prescribed_Einstein (R := R) U Λ
    exact ⟨g, ⟨hg.1, hg.2.1, hg.2.2.1⟩, fun g' h' => hu g' ⟨h'.1, h'.2.1, h'.2.2,
      OriginalFormalEinstein.einstein_of_completed_curvature g' h'.1 h'.2.1 U Λ h'.2.2⟩⟩
  · intro R _ _ U Λ g hm hgeo hC b c
    exact OriginalFormalEinstein.einstein_of_completed_curvature g hm hgeo U Λ hC b c
  · intro g h Λ hg hh hsg hsh h0g h0h hEg hEh hRg hRh hRec
    exact OriginalNormalGermUniqueness.germ_eq_of_same_complete_records g h Λ
      hg hh hsg hsh h0g h0h hEg hEh hRg hRh hRec

end ProjectiveTwistorEinsteinGerms.Cards
