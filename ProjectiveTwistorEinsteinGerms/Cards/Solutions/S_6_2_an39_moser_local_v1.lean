module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_moser_local
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Proof solution for `T_6_2_an39_moser_local` (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

private theorem s_an28_moser_analytic {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ} (i : K5Chart)
    (inv : Bool) (h : ∀ q, StoredRayAnalyticOn base Tc D Y (.moser i inv q))
    {p : GenerationParam k} {ε : ℂ} {z : P9Pt} (hp : p ∈ base)
    (hε : ε ∈ Metric.closedBall (0 : ℂ) Tc) (hz : ∀ q, z ∈ D.parent (.moser i inv q)) :
    AnalyticAt ℂ (storedMoser (Y p ε) i inv) z := by
  rw [analyticAt_pi_iff]
  intro q
  have hq : AnalyticAt ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y v.1 v.2.1 (.moser i inv q) v.2.2) (p, ε, z) :=
    h q (p, ε, z) ⟨hp, hε, hz q⟩
  have hin : AnalyticAt ℂ (fun y : P9Pt => (p, ε, y)) z :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact AnalyticAt.comp
    (g := fun v : GenerationParam k × ℂ × P9Pt => Y v.1 v.2.1 (.moser i inv q) v.2.2)
    (f := fun y : P9Pt => (p, ε, y)) hq hin

private theorem s_an28_multiplier_analytic {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ} (i : K5Chart)
    (inv : Bool) (h : StoredRayAnalyticOn base Tc D Y (.moserMultiplier i inv))
    {p : GenerationParam k} {ε : ℂ} {z : P9Pt} (hp : p ∈ base)
    (hε : ε ∈ Metric.closedBall (0 : ℂ) Tc) (hz : z ∈ D.parent (.moserMultiplier i inv)) :
    AnalyticAt ℂ (fun z' : P9Pt => Y p ε (.moserMultiplier i inv) z') z := by
  have hq : AnalyticAt ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y v.1 v.2.1 (.moserMultiplier i inv) v.2.2)
      (p, ε, z) :=
    h (p, ε, z) ⟨hp, hε, hz⟩
  have hin : AnalyticAt ℂ (fun y : P9Pt => (p, ε, y)) z :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact AnalyticAt.comp
    (g := fun v : GenerationParam k × ℂ × P9Pt => Y v.1 v.2.1 (.moserMultiplier i inv) v.2.2)
    (f := fun y : P9Pt => (p, ε, y)) hq hin

private theorem s_an37_rayForms_eq' {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) :
    generationRayForms (W.ray p ε) =
      hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart := by
  rw [(hW.2.2.2.2.2 p hp ε hε).2.2.2.2.2.2.1]
  rfl

/-- Unconditional proof of `T_6_2_an39_moser_local` (0 `uses`). -/
theorem S_6_2_an39_moser_local_v1 : T_6_2_an39_moser_local := by
  intro k P a W B hW p hpa ε hεW hAn hp hε i z hzf hzi hzμ hH
  refine ⟨s_an28_moser_analytic i false (fun q => hAn (.moser i false q)) hp hε hzf,
    s_an28_moser_analytic i true (fun q => hAn (.moser i true q)) hp hε hzi,
    (s_an28_multiplier_analytic i false (hAn (.moserMultiplier i false)) hp hε hzμ).differentiableAt,
    ?_⟩
  rw [s_an37_rayForms_eq' hW hpa hεW]
  exact hH.differentiableAt

end ProjectiveTwistorEinsteinGerms.Cards
