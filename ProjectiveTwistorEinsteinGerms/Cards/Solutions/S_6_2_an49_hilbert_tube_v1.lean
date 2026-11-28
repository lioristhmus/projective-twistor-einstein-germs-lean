module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_hilbert_tube
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Proof of `T_6_2_an49_hilbert_tube` (Section 6.2, Supplier #13)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

private theorem an49h_hitBase_analytic (c : Bool × Bool) (w : Fin 5 → ℂ) :
    AnalyticAt ℂ (hitBase c) w := by
  rw [analyticAt_pi_iff]
  intro p
  have hl : ∀ i : Fin 5, AnalyticAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => analyticAt_pi_iff.mp analyticAt_id i
  show AnalyticAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact analyticAt_const
  · exact hl 0
  · exact hl 1
  · exact hl 2

private theorem an49h_nullDir_analytic (c : Bool × Bool) (w : Fin 5 → ℂ) :
    AnalyticAt ℂ (fun w' : Fin 5 → ℂ => nullDir c (hitDir w')) w := by
  have h3 : AnalyticAt ℂ (fun w' : Fin 5 → ℂ => w' 3) w :=
    analyticAt_pi_iff.mp analyticAt_id (3 : Fin 5)
  have h4 : AnalyticAt ℂ (fun w' : Fin 5 → ℂ => w' 4) w :=
    analyticAt_pi_iff.mp analyticAt_id (4 : Fin 5)
  rw [analyticAt_pi_iff]
  intro p
  show AnalyticAt ℂ (fun w' : Fin 5 → ℂ => p1Spinor c.1 (w' 3) p.1 * p1Spinor c.2 (w' 4) p.2) w
  refine AnalyticAt.mul ?_ ?_
  · unfold p1Spinor; split_ifs; exact analyticAt_const; exact h3
  · unfold p1Spinor; split_ifs; exact analyticAt_const; exact h4

private theorem an49h_canonDir_analytic {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {R : ℝ} (hF : IsRadialFrameOn g R F) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : ‖hitBase c w‖ < R) : AnalyticAt ℂ (canonDir F c) w := by
  have hbase := an49h_hitBase_analytic c w
  have hdir := an49h_nullDir_analytic c w
  have hmem : hitBase c w ∈ Metric.ball (0 : Point) R := mem_ball_zero_iff.mpr hw
  rw [analyticAt_pi_iff]
  intro p
  show AnalyticAt ℂ (fun w' : Fin 5 → ℂ =>
    ∑ q : Index, F (hitBase c w') p q * nullDir c (hitDir w') q) w
  refine Finset.analyticAt_fun_sum Finset.univ fun q _ => ?_
  have h1 : AnalyticAt ℂ (fun w' : Fin 5 → ℂ => F (hitBase c w') p q) w :=
    AnalyticAt.comp (g := fun y => F y p q) (f := hitBase c) ((hF.2 _ hmem).1 p q) hbase
  have h2 : AnalyticAt ℂ (fun w' : Fin 5 → ℂ => nullDir c (hitDir w') q) w :=
    analyticAt_pi_iff.mp hdir q
  exact h1.mul h2

/-- Unconditional proof of `T_6_2_an49_hilbert_tube`. -/
theorem S_6_2_an49_hilbert_tube_v1 : T_6_2_an49_hilbert_tube := by
  unfold T_6_2_an49_hilbert_tube
  intro k P a W hW p hp ε hε δ₁ R₁ hδR i y hy
  have hflow : IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius := (hW.2.2.2.2.2 p hp ε hε).2.2.2.1
  have ht : ‖y 0‖ < δ₁ ∧ ‖y 1‖ < δ₁ ∧ ‖y 2‖ < δ₁ ∧ ‖y 3‖ < R₁ ∧ ‖y 4‖ < R₁ := hy
  obtain ⟨h0, h1, h2, -, -⟩ := ht
  have hδ : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg _) h0
  have hb : ‖hitBase (P.physicalChart i) y‖ < δ₁ := by
    rw [pi_norm_lt_iff hδ]
    intro q
    simp only [hitBase]
    split_ifs
    · rw [norm_zero]
      exact hδ
    · exact h0
    · exact h1
    · exact h2
  have hw : ‖hitBase (P.physicalChart i) y‖ < W.chartRadius := lt_of_lt_of_le hb hδR
  have hρ : ‖hitBase (P.physicalChart i) y‖ < W.radius := lt_trans hw hflow.2.2.1
  have hk : AnalyticAt ℂ (canonDir (W.frame p ε) (P.physicalChart i)) y :=
    an49h_canonDir_analytic hflow.2.2.2.2.2.1 (P.physicalChart i) hw
  have hcov : ∀ q : Index,
      AnalyticAt ℂ (fun w' : Fin 5 → ℂ =>
        hilbertCovec (W.metric p ε) (W.frame p ε) (P.physicalChart i) w' q) y := by
    intro q
    show AnalyticAt ℂ (fun w' : Fin 5 → ℂ =>
      ∑ r : Index, canonDir (W.frame p ε) (P.physicalChart i) w' r *
        W.metric p ε (hitBase (P.physicalChart i) w') r q) y
    refine Finset.analyticAt_fun_sum Finset.univ fun r _ => ?_
    have h1' : AnalyticAt ℂ (fun w' : Fin 5 → ℂ =>
        canonDir (W.frame p ε) (P.physicalChart i) w' r) y :=
      analyticAt_pi_iff.mp hk r
    have h2' : AnalyticAt ℂ (fun w' : Fin 5 → ℂ =>
        W.metric p ε (hitBase (P.physicalChart i) w') r q) y :=
      AnalyticAt.comp (g := fun x => W.metric p ε x r q) (f := hitBase (P.physicalChart i))
        ((hflow.2.2.2.2.1 _ hρ).1 r q) (an49h_hitBase_analytic (P.physicalChart i) y)
    exact h1'.mul h2'
  show AnalyticAt ℂ (fun w' : Fin 5 → ℂ =>
    ∑ q : Index, hilbertCovec (W.metric p ε) (W.frame p ε) (P.physicalChart i) w' q •
      hitCoordCLM (P.physicalChart i) q) y
  exact Finset.analyticAt_fun_sum Finset.univ fun q _ => (hcov q).fun_smul analyticAt_const

end ProjectiveTwistorEinsteinGerms.Cards
