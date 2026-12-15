module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_quotient_neighborhood_agreement
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_ideal_membership_opens

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

set_option maxHeartbeats 40000 in
theorem S_d_1_analytic_quotient_neighborhood_agreement_v1
    (hmem : T_d_1_artin_analytic_ideal_membership_opens) :
    T_d_1_analytic_quotient_neighborhood_agreement := by
  intro X E ι A _ _ _ _ _ _ H I hspan U hU x q r hqr
  obtain ⟨V, hV, hVU, hxV, f, hf⟩ := q.property x
  obtain ⟨W, hW, hWU, hxW, g, hg⟩ := r.property x
  let Z := V ∩ W
  let hZ := hV.inter hW
  let hZV : Z ⊆ V := Set.inter_subset_left
  let hZW : Z ⊆ W := Set.inter_subset_right
  let xZ : Z := ⟨x.1, ⟨hxV, hxW⟩⟩
  let fZ := H.artinSectionRestrict A hV hZ hZV f
  let gZ := H.artinSectionRestrict A hW hZ hZW g
  have hq : Ideal.Quotient.mk (I x.1) (fZ.val xZ) = Ideal.Quotient.mk (I x.1) (gZ.val xZ) :=
    (hf ⟨x, hxV⟩).symm.trans (hqr.trans (hg ⟨x, hxW⟩))
  have hI : (fZ - gZ).val xZ ∈ I x.1 := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hq
  obtain ⟨O, hO, hxO, κ, _, generators, hgenerators⟩ := hspan x.1
  obtain ⟨S, hS, hSZ, hxS, hzero⟩ := hmem H I Z O hZ hO xZ hxO (fZ - gZ) generators hgenerators hI
  refine ⟨S, hS, (hSZ.trans hZV).trans hVU, hxS, ?_⟩
  apply Subtype.ext
  funext y
  have hyV : y.1 ∈ V := hZV (hSZ y.property)
  have hyW : y.1 ∈ W := hZW (hSZ y.property)
  change q.val ⟨y, hVU hyV⟩ = r.val ⟨y, hWU hyW⟩
  have hm : f.val ⟨y, hyV⟩ - g.val ⟨y, hyW⟩ ∈ I y.1 := hzero y
  exact (hf ⟨y, hyV⟩).trans
    (((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hm).trans (hg ⟨y, hyW⟩).symm)

end ProjectiveTwistorEinsteinGerms.Cards
