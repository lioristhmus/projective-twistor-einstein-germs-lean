module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_chosen_record_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_independent_ray_pair_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_iff_via

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



set_option maxHeartbeats 800000 in
theorem S_8_1_chosen_record_comparison_v4_v1
    (pair : T_8_1_independent_ray_pair_v4)
    (recognize : T_4_3_ray_recognition)
    (congr : T_4_3_marked_einstein_germ_congr)
    (invariant : T_4_1_record_fixed_mark_invariant)
    (isom : T_4_1_marked_isometry_uniqueness)
    (via : T_2_4_fixed_mark_isometric_iff_via) :
    T_8_1_chosen_record_comparison_v4 := by
  intro ι κ _ _ k Ω L S T hS hT p hp aS aT H
  apply pair S T hS hT p hp aS aT
  filter_upwards [H,hS.1.mem_nhds hp] with q h hq
  have eqn {α : Type} [Fintype α] (U : RayTuple α) (hU : IsRayObjectT (L q) U)
      (g : MetricField) (h : RayRecoversT U g) : IsMarkedEinsteinGerm (L q) g := by
    have e := (recognize (L q) α inferInstance U hU).1
    obtain ⟨g₀,hr,hg⟩ := e.1
    exact congr _ g g₀ (e.2 g g₀ h hr) hg
  have s := hS.2.2.1 q hq
  have t := hT.2.2.1 q hq
  have ri := (recognize (L q) ι inferInstance (S q) s).2.2 κ inferInstance (T q) t
  have ex : ∃ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h := by
    rcases h with given | ⟨g,g',hg,hg',ep,em⟩
    · exact given
    obtain ⟨F,hF⟩ := (via g g').mp (isom _ g g'
      (eqn _ s g hg) (eqn _ t g' hg') ep em)
    obtain ⟨a,b,_⟩ := (ri g g' hg hg').2.1 F hF
    exact ⟨a,b⟩
  obtain ⟨f,hf⟩ := ex
  intro g g' hg hg'
  exact invariant _ g g' (eqn _ s g hg) (eqn _ t g' hg') <|
    (via g g').mpr ⟨_,(ri _ _ hg hg').1 f hf⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
