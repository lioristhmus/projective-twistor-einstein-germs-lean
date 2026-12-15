module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_ideal_membership_opens
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_generated_membership

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

set_option maxHeartbeats 40000 in
theorem S_d_1_artin_analytic_ideal_membership_opens_v1
    (hspan : T_d_1_artin_analytic_generated_membership) :
    T_d_1_artin_analytic_ideal_membership_opens := by
  intro X E ι κ A _ _ _ _ _ _ H I U V hU hV x hxV s g hg hs
  let Z := U ∩ V
  let hZ := hU.inter hV
  let hZU : Z ⊆ U := Set.inter_subset_left
  let hZV : Z ⊆ V := Set.inter_subset_right
  let xZ : Z := ⟨x.1, ⟨x.property, hxV⟩⟩
  let t := H.artinSectionRestrict A hU hZ hZU s
  let generators (k : κ) := H.artinSectionRestrict A hV hZ hZV (g k)
  have hstart : s.val x ∈ Ideal.span (Set.range fun k => (g k).val ⟨x.1, hxV⟩) :=
    Eq.mp (congrArg (fun K : Ideal (H.ArtinStalk A x.1) => s.val x ∈ K) (hg ⟨x.1, hxV⟩)) hs
  have ht : H.artinSectionGerm A hZ xZ t ∈
      Ideal.span (Set.range fun k => H.artinSectionGerm A hZ xZ (generators k)) := hstart
  obtain ⟨W, hW, hWZ, hxW, hw⟩ := hspan H Z hZ xZ generators t ht
  refine ⟨W, hW, hWZ.trans hZU, hxW, fun y => ?_⟩
  let a := s.val ⟨y.1, (hWZ.trans hZU) y.property⟩
  exact Eq.mpr (congrArg (fun K : Ideal (H.ArtinStalk A y.1) => a ∈ K)
    (hg ⟨y.1, hZV (hWZ y.property)⟩)) (hw y)

end ProjectiveTwistorEinsteinGerms.Cards
