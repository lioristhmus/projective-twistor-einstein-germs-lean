module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators

/-- `hitCoordCLM c q` reads the coordinate `q` of `hitBase c`. -/
theorem S_4_2_hilbert_form_holo_v1.coord_apply (c : Bool × Bool) (q : Index) (δ : Fin 5 → ℂ) :
    hitCoordCLM c q δ = hitBase c δ q := by
  unfold hitCoordCLM hitBase
  split_ifs <;> simp

theorem S_4_2_hilbert_form_holo_v1.eval {ι : Type} (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (e : ι ≃ Bool × Bool) (i : ι) (w δ : Fin 5 → ℂ) :
    hilbertForm g F e i w δ =
      metricPair (g (hitBase (e i) w)) (canonDir F (e i) w) (hitBase (e i) δ) := by
  have h1 : hilbertForm g F e i w δ =
      ∑ q, hilbertCovec g F (e i) w q * hitBase (e i) δ q := by
    simp only [hilbertForm, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      S_4_2_hilbert_form_holo_v1.coord_apply]
  rw [h1]
  simp only [hilbertCovec, metricPair, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem S_4_2_hilbert_form_holo_v1.hitBase_diff (c : Bool × Bool) :
    Differentiable ℂ (hitBase c) := by
  intro w
  rw [differentiableAt_pi]
  intro p
  have hl : ∀ i : Fin 5, DifferentiableAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => differentiableAt_pi.mp differentiableAt_id i
  show DifferentiableAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact differentiableAt_const 0
  · exact hl 0
  · exact hl 1
  · exact hl 2

theorem S_4_2_hilbert_form_holo_v1.nullDir_diff (c : Bool × Bool) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => nullDir c (w 3, w 4)) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  have hl : ∀ i : Fin 5, Differentiable ℂ (fun w : Fin 5 → ℂ => w i) :=
    fun i w => differentiableAt_pi.mp differentiableAt_id i
  intro w
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 (w 3)).comp w (hl 3 w)).mul ((hs c.2 p.2 (w 4)).comp w (hl 4 w))

theorem S_4_2_hilbert_form_holo_v1.canonDir_diff (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool)
    (w : Fin 5 → ℂ) (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hfun : canonDir F c = fun w => (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hfun, differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  have h1 := ((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (S_4_2_hilbert_form_holo_v1.hitBase_diff c w)
  have h2 := differentiableAt_pi.mp (S_4_2_hilbert_form_holo_v1.nullDir_diff c w) b
  exact h1.mul h2

theorem S_4_2_hilbert_form_holo_v1 : T_4_2_hilbert_form_holo := by
  unfold T_4_2_hilbert_form_holo
  intro g F γ ρ₀ R K T r ι e hD hrR
  obtain ⟨-, -, hRρ, -, hg, hF, -, -, -, -, -, -, -⟩ := hD
  refine ⟨fun i w δ => S_4_2_hilbert_form_holo_v1.eval g F e i w δ, ?_⟩
  intro i w hw
  have hwR : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hw.1 hrR
  have hwρ : ‖hitBase (e i) w‖ < ρ₀ := lt_trans hwR hRρ
  have dK := S_4_2_hilbert_form_holo_v1.canonDir_diff g F R hF (e i) w hwR
  have hcov : ∀ q, DifferentiableAt ℂ (fun w => hilbertCovec g F (e i) w q) w := by
    intro q
    unfold hilbertCovec
    apply DifferentiableAt.fun_sum
    intro p _
    have h1 := differentiableAt_pi.mp dK p
    have h2 := ((hg _ hwρ).1 p q).differentiableAt.comp w
      (S_4_2_hilbert_form_holo_v1.hitBase_diff (e i) w)
    exact h1.mul h2
  have hd : DifferentiableAt ℂ (hilbertForm g F e i) w := by
    have hfun : hilbertForm g F e i =
        fun w => ∑ q, hilbertCovec g F (e i) w q • hitCoordCLM (e i) q := rfl
    rw [hfun]
    apply DifferentiableAt.fun_sum
    intro q _
    exact (hcov q).smul_const (hitCoordCLM (e i) q)
  exact hd.differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
