module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_hausdorff_open_germ_restriction_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

theorem S_h_4c2d_hausdorff_open_germ_restriction_v1_v1 :
    T_h_4c2d_hausdorff_open_germ_restriction_v1 := by
  intro ι A _ r hOpen hDiag V hV hT2
  have hChartC (i : ι) : Continuous (h4c2dGermQuotientChartV1 r i) :=
    continuous_quotient_mk'.comp continuous_sigmaMk
  have hChartO (i : ι) : IsOpenMap (h4c2dGermQuotientChartV1 r i) :=
    hOpen.comp isOpenMap_sigmaMk
  have hLocus (i : ι) : IsOpen (h4c2dGermRestrictedLocusV1 r V i) :=
    hV.preimage (hChartC i)
  have hCont (i : ι) : Continuous (h4c2dGermRestrictedChartV1 r V i) :=
    ((hChartC i).comp continuous_subtype_val).subtype_mk (fun x => x.property)
  have hOpen' (i : ι) : IsOpenMap (h4c2dGermRestrictedChartV1 r V i) :=
    ((hChartO i).comp (hLocus i).isOpenMap_subtype_val).subtype_mk (fun x => x.property)
  have hEq (i j : ι) (x : ↥(h4c2dGermRestrictedLocusV1 r V i))
      (y : ↥(h4c2dGermRestrictedLocusV1 r V j)) :
      h4c2dGermRestrictedChartV1 r V i x = h4c2dGermRestrictedChartV1 r V j y ↔
        r.r (Sigma.mk i x.val) (Sigma.mk j y.val) := by
    constructor
    · intro h
      exact Quotient.exact (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext (Quotient.sound h)
  refine ⟨?_, ?_, hEq, ?_⟩
  · intro i
    refine ⟨hLocus i, IsOpenEmbedding.of_continuous_injective_isOpenMap (hCont i) ?_ (hOpen' i)⟩
    intro x y h
    exact Subtype.ext (hDiag i x.val y.val ((hEq i i x y).mp h))
  · intro z
    have hSurj : Function.Surjective (Quotient.mk r) := isQuotientMap_quotient_mk'.surjective
    obtain ⟨⟨i, x⟩, hx⟩ := hSurj z.val
    have hxV : x ∈ h4c2dGermRestrictedLocusV1 r V i := by
      change Quotient.mk r (Sigma.mk i x) ∈ V
      rw [hx]
      exact z.property
    exact ⟨i, ⟨x, hxV⟩, Subtype.ext hx⟩
  · intro i j
    have hSet :
        {w : ↥(h4c2dGermRestrictedLocusV1 r V i) × ↥(h4c2dGermRestrictedLocusV1 r V j) |
          h4c2dGermRestrictedChartV1 r V i w.1 = h4c2dGermRestrictedChartV1 r V j w.2} =
        {w : ↥(h4c2dGermRestrictedLocusV1 r V i) × ↥(h4c2dGermRestrictedLocusV1 r V j) |
          r.r (Sigma.mk i w.1.val) (Sigma.mk j w.2.val)} :=
      Set.ext fun w => hEq i j w.1 w.2
    rw [← hSet]
    exact @isClosed_eq _ _ _ _ hT2 _ _
      ((hCont i).comp continuous_fst) ((hCont j).comp continuous_snd)

end ProjectiveTwistorEinsteinGerms.Cards
end
