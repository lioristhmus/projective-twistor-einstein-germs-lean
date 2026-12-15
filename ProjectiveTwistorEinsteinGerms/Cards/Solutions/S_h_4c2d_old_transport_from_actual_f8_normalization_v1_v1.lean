module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_old_transport_from_actual_f8_normalization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_exact_op_transport_through_analytic_path_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private lemma actualF8_formal_fibre {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {m : ℤ} {Ω : Set B} {U : Set F1PhasePt} {A : B → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : B} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1,
    fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ :=
      hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

theorem S_h_4c2d_old_transport_from_actual_f8_normalization_v1_v1
    (hPath : T_h_4c2d_exact_op_transport_through_analytic_path_v1) :
    T_h_4c2d_old_transport_from_actual_f8_normalization_v1 := by
  intro B iB iC Ω Us Ui K old C hK hC hCstar hF
  exact hPath.1 Ω Us Us Ui (fun _ A => A) K old C (fun _ _ h => h) hK hC hCstar
    (fun m A hA p hp => hF p hp m (A p) (actualF8_formal_fibre hA hp))

end ProjectiveTwistorEinsteinGerms.Cards
end
