module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_single_P_shared_generation_and_roundtrip_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_conditioned_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_real_and_chiral_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_original_unit_for_same_generated_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_arbitrary_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_retained_original_operator_root_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_geometric_root_to_angular_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_angular_calibration_root_supply_v1

/-!
# Solution Card: Unified Single-`(P, pick)` Diagrams, Chiral/Lorentz-Real Families, and Rooted Inverses (`S_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1_v1`)

Thin assembly unpacking the single `(P, src)` from `T_9_10_single_P_shared_generation_and_roundtrip_v1`,
setting `pick := sameRootedSourceSelection src`, and instantiating all diagram, Lorentz-real,
pure-chiral, original-unit, arbitrary/retained counit, and geometric-root counit packages on that
exact same `(P, pick)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proof of `T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1` from Card S1a and seven
closed theorem cards on the exact same `(P, pick)`. -/
theorem S_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1_v1
    (hShared : T_9_10_single_P_shared_generation_and_roundtrip_v1)
    (hDiag : T_2_1_single_P_conditioned_diagrams_v1)
    (hRealChiral : T_2_1_single_P_real_and_chiral_families_v1)
    (hUnit : T_9_10_original_unit_for_same_generated_source_v1)
    (hArbitrary : T_9_10_arbitrary_rooted_source_counit_v1)
    (hRootInput : T_9_10_retained_original_operator_root_input_v1)
    (hGeom : T_h_1_fixed_geometric_root_to_angular_v1)
    (hSupply : T_h_1_fixed_angular_calibration_root_supply_v1) :
    T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1 := by
  obtain ⟨P, src, hP, hRT⟩ := hShared
  have hCond : HasSinglePConditionedDiagramCommonDomain P := hDiag P hP hRT
  obtain ⟨hReal, hChiral⟩ := hRealChiral P hP hRT hCond
  have hIndep : HasSameRootedIndependentCounit P (sameRootedSourceSelection src) :=
    hArbitrary src hP.1
  have hRetained : HasSameRootedRetainedIndependentCounit P (sameRootedSourceSelection src) := by
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites B u hu Q Λ s x
    obtain ⟨hs, hO, hx, K, hKeep, hActual, hCover, hFrame⟩ := hRootInput B u hu
    exact ⟨hs, hO, hx, K, hKeep, hActual, hCover, hFrame,
      hIndep Λ ι α Q x _ hO hx hActual hCover hFrame⟩
  refine ⟨P, sameRootedSourceSelection src, hP, hRT, hCond, hReal, hChiral,
    fun a ha => hUnit src a ha,
    fun Λ a ha => hUnit src (singleGenerationInput Λ a) (sameRootedSingleInput Λ a ha),
    hIndep, hRetained, ?_⟩
  intro ι Λ Q G
  obtain ⟨A, hBasis, hSquare, hBase⟩ := hGeom G
  obtain ⟨anchor, hAnchor, α, R, hStd, hCover, hFlat, hAngular, hSlit⟩ := hSupply A
  exact ⟨A, anchor, α, R, hBasis, hSquare, hBase, hAnchor, hFlat, hAngular, hSlit,
    hIndep Λ ι α Q (fun _ => 0) R A.original rfl hStd hCover hFlat⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
