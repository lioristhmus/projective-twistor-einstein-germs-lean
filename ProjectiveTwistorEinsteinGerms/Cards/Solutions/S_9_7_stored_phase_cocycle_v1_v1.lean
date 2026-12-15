module

public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_cocycles_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

private theorem phaseCocycle_project (z : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase z t) = z := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem phaseCocycle_lift {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by
    fin_cases i
    · rfl
    · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
    · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

theorem S_9_7_stored_phase_cocycle_v1_v1 (hCocycle : T_6_3_stored_cocycles_affine_v1) :
    T_9_7_stored_phase_cocycle_v1 := by
  intro k P a W B ha hB p hp t ht S J A
  obtain ⟨hId, hInv, hComp⟩ := (hCocycle k P a W B ha hB).1 p hp t ht
  let X := fun i j : K5Chart => storedPoint (B.Y p t) i j
  let c := fun i j : K5Chart => B.Y p t (.multiplier i j false)
  have hScale (i j : K5Chart) (q : F1PhasePt) (hq : q ∈ J i j) :
      (c i j (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := by
    have hc : c i j (f1PhaseToContact q) ≠ 0 := left_ne_zero_of_mul (by
      rw [(hInv i j _ hq.2).2.2.1]
      exact one_ne_zero)
    exact mul_ne_zero (inv_ne_zero hc) hq.1
  have hProj (i j : K5Chart) (q : F1PhasePt) (hq : q ∈ J i j) :
      f1PhaseToContact (A i j q) = X i j (f1PhaseToContact q) :=
    phaseCocycle_project _ (hScale i j q hq)
  have hCompose (i j l : K5Chart) (q : F1PhasePt) (hq : q ∈ J i j)
      (z' : P9Pt) (r : ℂ)
      (hX : X j l (X i j (f1PhaseToContact q)) = z')
      (hc : c j l (X i j (f1PhaseToContact q)) * c i j (f1PhaseToContact q) = r) :
      A j l (A i j q) = f1ContactToPhase z' (r⁻¹ * q.2 0) := by
    let z := f1PhaseToContact q
    change f1ContactToPhase (X j l (f1PhaseToContact (A i j q)))
      ((c j l (f1PhaseToContact (A i j q)))⁻¹ * ((c i j z)⁻¹ * q.2 0)) = _
    rw [hProj i j q hq, hX, ← mul_assoc, ← mul_inv_rev, mul_comm (c i j z) (c j l (X i j z)), hc]
  refine ⟨?_, ?_, ?_⟩
  · intro i q hq hChart
    obtain ⟨hx, hc', _, _⟩ := hId i _ hChart
    unfold A f1ContactSymplect
    rw [hx, hc', inv_one, one_mul]
    exact phaseCocycle_lift hq
  · intro i j q hq
    obtain ⟨hBack, hx, _, hc', _⟩ := hInv i j _ hq.2
    have hp' := hProj i j q hq
    refine ⟨⟨hScale i j q hq, ?_⟩, ?_, hp'⟩
    · rw [hp']
      exact hBack
    · rw [hCompose i j i q hq _ 1 hx hc', inv_one, one_mul]
      exact phaseCocycle_lift hq.1
  · intro i j l q hq hr
    have hr' := hr.2
    rw [hProj i j q hq] at hr'
    obtain ⟨hDirect, hx, hc', _⟩ := hComp i j l _ hq.2 hr'
    exact ⟨⟨hq.1, hDirect⟩, hCompose i j l q hq _ _ hx hc'⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
