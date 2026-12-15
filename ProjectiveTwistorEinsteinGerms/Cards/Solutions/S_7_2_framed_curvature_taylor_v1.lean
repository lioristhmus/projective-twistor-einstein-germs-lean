module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_framed_curvature_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_framed_curvature_bounded
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_jet_identity
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- A radius `R > 1` with `R ‖x‖ < ρ`. -/
theorem S_7_2_framed_curvature_taylor_v1.radius (ρ : ℝ) (x : Point) (hx : ‖x‖ < ρ) :
    1 < 2 * ρ / (ρ + ‖x‖) ∧ 2 * ρ / (ρ + ‖x‖) * ‖x‖ < ρ := by
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpos : 0 < ρ + ‖x‖ := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith

theorem S_7_2_framed_curvature_taylor_v1 (h₁ : T_4_1_framed_curvature_bounded)
    (h₂ : T_4_1_ray_jet_identity) : T_7_2_framed_curvature_taylor := by
  have hB := h₁
  unfold T_4_1_framed_curvature_bounded at hB
  have hJ := h₂
  unfold T_4_1_ray_jet_identity at hJ
  unfold T_7_2_framed_curvature_taylor
  intro Λ g ρ E hg hE x hx a b c d
  obtain ⟨hR1, hRx⟩ := S_7_2_framed_curvature_taylor_v1.radius ρ x (mem_ball_zero_iff.mp hx)
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => framedCurvature g E (t • x) a b c d)
      (Metric.ball (0 : ℂ) (2 * ρ / (ρ + ‖x‖))) := by
    intro t ht
    have htx : t • x ∈ Metric.ball (0 : Point) ρ := by
      rw [mem_ball_zero_iff, norm_smul]
      have ht' : ‖t‖ < 2 * ρ / (ρ + ‖x‖) := mem_ball_zero_iff.mp ht
      calc ‖t‖ * ‖x‖ ≤ 2 * ρ / (ρ + ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ht'.le (norm_nonneg x)
        _ < ρ := hRx
    have hA := (hB Λ g ρ E hg hE).1 a b c d (t • x) htx
    exact (hA.differentiableAt.comp t (differentiableAt_id.smul_const x)).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρ / (ρ + ‖x‖)) := by
    rw [mem_ball_zero_iff, norm_one]
    exact hR1
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff h1
  simp only [sub_zero, one_pow, one_smul, smul_eq_mul, one_mul] at hT
  have hJ' : ∀ n : ℕ, iteratedDeriv n (fun t : ℂ => framedCurvature g E (t • x) a b c d) 0 =
      ∑ w : Fin n → Index, (∏ i : Fin n, x (w i)) *
        ActualFullRiemannJets.riemannJet g n 0 (Sum.elim w ![a, b, c, d]) :=
    fun n => hJ Λ g ρ E hg hE x n a b c d
  simp only [hJ'] at hT
  exact hT

end ProjectiveTwistorEinsteinGerms.Cards
