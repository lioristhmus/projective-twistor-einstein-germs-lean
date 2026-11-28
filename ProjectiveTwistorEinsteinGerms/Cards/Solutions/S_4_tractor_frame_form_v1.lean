module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_frame_form

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_tractor_frame_form_v1.idx (p : Index) :
    trIdx p ≠ 0 ∧ trIdx p ≠ 5 ∧ trUnIdx (trIdx p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem S_4_tractor_frame_form_v1.mu_vec (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trMu (trVec σ μ ρ) = μ := by
  funext p
  obtain ⟨h0, h5, hu⟩ := S_4_tractor_frame_form_v1.idx p
  simp [trMu, trVec, h0, h5, hu]

theorem S_4_tractor_frame_form_v1 : T_4_tractor_frame_form := by
  intro m F hF u u'
  have key : metricPair m (F.mulVec (trMu u)) (F.mulVec (trMu u')) =
      metricPair FixedTangent.metric (trMu u) (trMu u') := by
    unfold metricPair
    rw [← hF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (trMu u) F.transpose, Matrix.vecMul_transpose]
  have h0 : ∀ v : Fin 6 → ℂ, trFrame F v 0 = v 0 := by
    intro v
    simp [trFrame, trVec]
  have h5 : ∀ v : Fin 6 → ℂ, trFrame F v 5 = v 5 := by
    intro v
    simp [trFrame, trVec]
  have hmu : ∀ v : Fin 6 → ℂ, trMu (trFrame F v) = F.mulVec (trMu v) := by
    intro v
    exact S_4_tractor_frame_form_v1.mu_vec _ _ _
  unfold trForm
  rw [h0, h0, h5, h5, hmu, hmu, key]

end ProjectiveTwistorEinsteinGerms.Cards
