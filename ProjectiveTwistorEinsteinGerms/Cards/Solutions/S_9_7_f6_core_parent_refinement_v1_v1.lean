module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f6_core_parent_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_central_sky_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_tube_shrink_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private lemma unit_section_continuous : Continuous (fun x : P9Pt => f1ContactToPhase x 1) := by
  refine (continuous_pi fun r => ?_).prodMk (continuous_pi fun r => ?_)
  · fin_cases r
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 4
  · fin_cases r
    · exact continuous_const
    · exact continuous_const.mul (continuous_apply 2)
    · exact continuous_const.mul (continuous_apply 3)

private lemma unit_section_projection (x : P9Pt) : f1PhaseToContact (f1ContactToPhase x 1) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase]

private lemma phase_from_unit (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1,
        (q.2 0) • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q := by
  have h : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext r
    fin_cases r <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext r
    fin_cases r <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h]

theorem S_9_7_f6_core_parent_refinement_v1_v1
    (hCore : T_9_7_stored_central_sky_core_v1) (hShrink : T_9_7_finite_contact_tube_shrink_v1) :
    T_9_7_f6_core_parent_refinement_v1 := by
  classical
  intro Lam C W hC hCenter hW hParent
  obtain ⟨hCompact, hIn, hCover, hMatch⟩ := hCore Lam C hC hCenter
  have hAtlas : IsHoloAtlas 5 C.U C.O C.phi := hC.1.1
  let J := Fin 4 → K5Chart
  let parent (d : J) := (fun x : P9Pt => f1ContactToPhase x 1) ⁻¹' W d
  have hUnit (d : J) (z : Fin 4 → P9Pt)
      (hK : ∀ b, CompactModelSky (z b))
      (hG : ∀ b c, z b ∈ C.O (d b) (d c) ∧ C.phi (d b) (d c) (z b) = z c) :
      z 0 ∈ parent d := by
    apply hParent d (f1ContactToPhase (z 0) 1) (by simp [f1ConicSector, f1ContactToPhase])
    rw [unit_section_projection]
    intro b
    have he := (hG 0 b).2
    exact hMatch (d 0) (d b) (z 0) (hK 0) (hG 0 b).1 (he.symm ▸ hK b)
  obtain ⟨V, hV, hTube⟩ := hShrink K5Chart J C.U C.O C.phi
    (fun _ => {z | CompactModelSky z}) id parent hAtlas (fun i => ⟨hCompact, hIn i⟩)
    (fun d => (hW d).1.preimage unit_section_continuous) hUnit
  refine ⟨V, hV, ?_, ?_⟩
  · intro a b q
    obtain ⟨i, hi, hz⟩ := hCover a b q
    exact ⟨i, hi, (hV i).2.1 hz⟩
  · intro d q hq hDom
    let z := f1PhaseToContact q
    let x (b : Fin 4) := C.phi (d 0) (d b) z
    have hStart : x 0 = z := (hAtlas.2.2.1 (d 0)).2 z ((hAtlas.2.1 _ _).2 (hDom 0).1)
    have hGraph (b c : Fin 4) : x b ∈ C.O (d b) (d c) ∧ C.phi (d b) (d c) (x b) = x c := by
      have hrev := hAtlas.2.2.2.2.1 (d 0) (d b) (hDom b).1
      have hinv := hAtlas.2.2.2.2.2.1 (d 0) (d b) z (hDom b).1
      obtain ⟨hIn, he⟩ := hAtlas.2.2.2.2.2.2.1 (d b) (d 0) (d c) (x b) hrev (by
        rw [hinv]
        exact (hDom c).1)
      exact ⟨hIn, he.symm.trans (congrArg (C.phi (d 0) (d c)) hinv)⟩
    have hUnitIn := hTube d x (fun b => (hDom b).2) hGraph
    change f1ContactToPhase (x 0) 1 ∈ W d at hUnitIn
    rw [hStart] at hUnitIn
    have hScaled := (hW d).2 (f1ContactToPhase z 1) hUnitIn (q.2 0) hq
    rw [phase_from_unit q hq] at hScaled
    exact hScaled

end ProjectiveTwistorEinsteinGerms.Cards

end
