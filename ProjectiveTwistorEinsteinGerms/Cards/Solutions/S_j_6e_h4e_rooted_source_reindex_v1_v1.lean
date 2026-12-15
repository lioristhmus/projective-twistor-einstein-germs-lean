module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_rooted_source_reindex_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_operator_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_slit_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_parent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

theorem S_j_6e_h4e_rooted_source_reindex_v1_v1
    (hCore : T_j_6e_h4e_source_reindex_operator_core_v1)
    (hCover : T_j_6e_h4e_source_reindex_slit_cover_v1)
    (hParent : T_j_6e_h4e_source_reindex_parent_v1) :
    T_j_6e_h4e_rooted_source_reindex_v1 := by
  intro ι κ α β _ _ O P rho E phi psi F hF0 c hFan hFD rs rt C D hOld hStd hFlat
  rcases hCover F hF0 c (rs := rs) (rt := rt) C D hStd hFlat
    (fun A => by
      rcases hParent F hF0 c A with ⟨B, hI, hJ, hC, hr, hs, ha, hinv, _, _⟩
      exact ⟨B, hI, hJ, hC, hr, hs, ha, hinv⟩)
    hOld.2.2.2.2.2.2.2.2.2.2 with ⟨Cp, hTrans, hStdCp, hFlatCp, hNewCover⟩
  exact ⟨Cp, hTrans, hStdCp, hFlatCp, hCore F c hFan hF0 hFD C D hOld Cp _ hNewCover⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
