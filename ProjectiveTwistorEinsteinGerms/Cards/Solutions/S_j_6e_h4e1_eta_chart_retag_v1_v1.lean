module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e1_eta_chart_retag_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem h4e1_jac_comp {F G : Point → Point} {x : Point}
    (hG : DifferentiableAt ℂ G x) (hF : DifferentiableAt ℂ F (G x)) :
    ActualNonlinearMetricPullback.jacobian (fun y => F (G y)) x =
      ActualNonlinearMetricPullback.jacobian F (G x) *
        ActualNonlinearMetricPullback.jacobian G x := by
  unfold ActualNonlinearMetricPullback.jacobian
  rw [show (fun y => F (G y)) = F ∘ G from rfl, fderiv_comp x hF hG]
  exact LinearMap.toMatrix'_comp _ _

private theorem h4e1_jac_congr {F G : Point → Point} {x : Point} (h : F =ᶠ[𝓝 x] G) :
    ActualNonlinearMetricPullback.jacobian F x = ActualNonlinearMetricPullback.jacobian G x := by
  unfold ActualNonlinearMetricPullback.jacobian
  rw [h.fderiv_eq]

private theorem h4e1_jac_id {F : Point → Point} {x : Point} (h : F =ᶠ[𝓝 x] id) :
    ActualNonlinearMetricPullback.jacobian F x = 1 := by
  rw [h4e1_jac_congr h]
  unfold ActualNonlinearMetricPullback.jacobian
  rw [fderiv_id]
  exact LinearMap.toMatrix'_id

private theorem h4e1_pb_comp_at {F G : Point → Point} {g : MetricField} {x : Point}
    (hG : DifferentiableAt ℂ G x) (hF : DifferentiableAt ℂ F (G x)) :
    ActualNonlinearMetricPullback.pullback (fun y => F (G y)) g x =
      ActualNonlinearMetricPullback.pullback G (ActualNonlinearMetricPullback.pullback F g) x := by
  simp only [ActualNonlinearMetricPullback.pullback]
  rw [h4e1_jac_comp hG hF, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem h4e1_pb_comp {F G : Point → Point} {g : MetricField} {x : Point}
    (hG : AnalyticAt ℂ G x) (hF : AnalyticAt ℂ F (G x)) :
    ActualNonlinearMetricPullback.pullback (fun y => F (G y)) g =ᶠ[𝓝 x]
      ActualNonlinearMetricPullback.pullback G (ActualNonlinearMetricPullback.pullback F g) := by
  have hT : Tendsto G (𝓝 x) (𝓝 (G x)) := hG.continuousAt.tendsto
  filter_upwards [hG.eventually_analyticAt, hT.eventually hF.eventually_analyticAt] with y hy1 hy2
  exact h4e1_pb_comp_at hy1.differentiableAt hy2.differentiableAt

private theorem h4e1_pb_congr_metric {G : Point → Point} {g₁ g₂ : MetricField} {x : Point}
    (hG : ContinuousAt G x) (h : g₁ =ᶠ[𝓝 (G x)] g₂) :
    ActualNonlinearMetricPullback.pullback G g₁ =ᶠ[𝓝 x]
      ActualNonlinearMetricPullback.pullback G g₂ := by
  filter_upwards [hG.tendsto.eventually h] with y hy
  simp only [ActualNonlinearMetricPullback.pullback, hy]

private theorem h4e1_pb_congr_map {χ₁ χ₂ : Point → Point} {g : MetricField} {x : Point}
    (h : χ₁ =ᶠ[𝓝 x] χ₂) :
    ActualNonlinearMetricPullback.pullback χ₁ g =ᶠ[𝓝 x]
      ActualNonlinearMetricPullback.pullback χ₂ g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [ActualNonlinearMetricPullback.pullback, h4e1_jac_congr hy, hy.self_of_nhds]

private theorem h4e1_tendsto0 {F : Point → Point} (hF : AnalyticAt ℂ F 0) (h0 : F 0 = 0) :
    Tendsto F (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
  have h := hF.continuousAt.tendsto
  rwa [h0] at h

theorem S_j_6e_h4e1_eta_chart_retag_v1_v1
    (h24 : T_2_4_metric_level)
    (h41 : T_4_1_marked_isometry_uniqueness)
    (hGG : T_8_3_general_germ_physical_hom_v1) :
    T_j_6e_h4e1_eta_chart_retag_v1 := by
  refine ⟨?_, ?_⟩
  · intro Λ g g' hN hN' ρ ρ' E E' φ ψ φ' ψ' η hg hg' hη hC hC' hρ hρ'
    rcases hη with ⟨ηan, η0, ηD, ηpb⟩
    rcases hC with ⟨hMN, hRF, φan, φ0, φD, ψan, ψ0, ψD, _, _, hBall⟩
    rcases hC' with ⟨hMN', hRF', φan', φ0', φD', ψan', ψ0', ψD', _, hφψ', hBall'⟩
    have hRec := (h24 Λ).2.2.2 g g' hg hg' ⟨η, ηan, η0, ηD, ηpb⟩
    have hζ := h41 Λ g' g hg' hg hRec.1.symm hRec.2.symm
    rcases hζ with ⟨ζ, ζan, ζ0, ζD, ζpb⟩
    have hB0 := hBall 0 (Metric.mem_ball_self hρ)
    have hB0' := hBall' 0 (Metric.mem_ball_self hρ')
    have hψpb : ActualNonlinearMetricPullback.pullback ψ hN =ᶠ[𝓝 (0 : Point)] g := by
      have h := hB0.2.2.2.2
      rwa [φ0] at h
    have hψpb' : ActualNonlinearMetricPullback.pullback ψ' hN' =ᶠ[𝓝 (0 : Point)] g' := by
      have h := hB0'.2.2.2.2
      rwa [φ0'] at h
    -- second chart of `g`: `(hN', ρ', E', ζ ∘ φ', ψ' ∘ η)`
    have ζan' : AnalyticAt ℂ ζ (φ' 0) := by rw [φ0']; exact ζan
    have ψan'' : AnalyticAt ℂ ψ' (η 0) := by rw [η0]; exact ψan'
    have hφ2an : AnalyticAt ℂ (fun x => ζ (φ' x)) 0 := ζan'.comp φan'
    have hφ20 : (fun x => ζ (φ' x)) 0 = 0 := by simp only [φ0', ζ0]
    have hφ2D : HasFDerivAt (fun x => ζ (φ' x)) (ContinuousLinearMap.id ℂ Point) 0 := by
      have hζD' : HasFDerivAt ζ (ContinuousLinearMap.id ℂ Point) (φ' 0) := by rw [φ0']; exact ζD
      have h := hζD'.comp (0 : Point) φD'
      simpa using h
    have hφ2pb : ActualNonlinearMetricPullback.pullback (fun x => ζ (φ' x)) g =ᶠ[𝓝 (0 : Point)] hN' := by
      have h1 := h4e1_pb_comp (g := g) φan' ζan'
      have h2 : ActualNonlinearMetricPullback.pullback φ' (ActualNonlinearMetricPullback.pullback ζ g)
          =ᶠ[𝓝 (0 : Point)] ActualNonlinearMetricPullback.pullback φ' g' :=
        h4e1_pb_congr_metric φan'.continuousAt (by rw [φ0']; exact ζpb)
      exact h1.trans (h2.trans hB0'.2.2.2.1)
    have hψ2an : AnalyticAt ℂ (fun x => ψ' (η x)) 0 := ψan''.comp ηan
    have hψ20 : (fun x => ψ' (η x)) 0 = 0 := by simp only [η0, ψ0']
    have hψ2D : HasFDerivAt (fun x => ψ' (η x)) (ContinuousLinearMap.id ℂ Point) 0 := by
      have hψD' : HasFDerivAt ψ' (ContinuousLinearMap.id ℂ Point) (η 0) := by rw [η0]; exact ψD'
      have h := hψD'.comp (0 : Point) ηD
      simpa using h
    have hψ2pb : ActualNonlinearMetricPullback.pullback (fun x => ψ' (η x)) hN' =ᶠ[𝓝 (0 : Point)] g := by
      have h1 := h4e1_pb_comp (g := hN') ηan ψan''
      have h2 : ActualNonlinearMetricPullback.pullback η (ActualNonlinearMetricPullback.pullback ψ' hN')
          =ᶠ[𝓝 (0 : Point)] ActualNonlinearMetricPullback.pullback η g' :=
        h4e1_pb_congr_metric ηan.continuousAt (by rw [η0]; exact hψpb')
      exact h1.trans (h2.trans ηpb)
    have hUniq := (hGG.1 Λ g hg).2 hN hN' ρ ρ' E E' φ ψ (fun x => ζ (φ' x)) (fun x => ψ' (η x))
      hMN hRF hMN' hRF' φan φ0 φD hB0.2.2.2.1 ψan ψ0 ψD hψpb
      hφ2an hφ20 hφ2D hφ2pb hψ2an hψ20 hψ2D hψ2pb
    have ψeq : ψ =ᶠ[𝓝 (0 : Point)] (fun x => ψ' (η x)) := hUniq.2.2.1
    have Eeq : E =ᶠ[𝓝 (0 : Point)] E' := hUniq.2.2.2
    have hP : ∀ᶠ x in 𝓝 (0 : Point),
        (ψ =ᶠ[𝓝 x] (fun y => ψ' (η y))) ∧ AnalyticAt ℂ η x ∧ φ' (ψ' (η x)) = η x :=
      ψeq.eventuallyEq_nhds.and (ηan.eventually_analyticAt.and
        ((h4e1_tendsto0 ηan η0).eventually hφψ'))
    have hQ : ∀ᶠ p in 𝓝 (0 : Point),
        ((ψ =ᶠ[𝓝 (φ p)] (fun y => ψ' (η y))) ∧ AnalyticAt ℂ η (φ p) ∧
          φ' (ψ' (η (φ p))) = η (φ p)) ∧ E p = E' p :=
      ((h4e1_tendsto0 φan φ0).eventually hP).and Eeq
    rcases Metric.mem_nhds_iff.mp hQ with ⟨ε, hε, hεsub⟩
    refine ⟨min ε (min ρ ρ'), lt_min hε (lt_min hρ hρ'), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), ?_⟩
    intro x hx hφψx
    have hxε : ψ x ∈ Metric.ball (0 : Point) ε := Metric.ball_subset_ball (min_le_left _ _) hx
    have hxρ : ψ x ∈ Metric.ball (0 : Point) ρ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
    have hxρ' : ψ x ∈ Metric.ball (0 : Point) ρ' :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
    have hQx : ((ψ =ᶠ[𝓝 (φ (ψ x))] (fun y => ψ' (η y))) ∧ AnalyticAt ℂ η (φ (ψ x)) ∧
        φ' (ψ' (η (φ (ψ x)))) = η (φ (ψ x))) ∧ E (ψ x) = E' (ψ x) := hεsub hxε
    rw [hφψx] at hQx
    rcases hQx with ⟨⟨hψx, hηx, hφ'x⟩, hEx⟩
    have hpsi : ψ' (η x) = ψ x := hψx.self_of_nhds.symm
    have hφ'p : φ' (ψ x) = η x := by rw [← hpsi]; exact hφ'x
    -- J1 : Dψ(x) Dφ(ψ x) = 1
    have hB := hBall (ψ x) hxρ
    have hJ1 : ActualNonlinearMetricPullback.jacobian ψ x *
        ActualNonlinearMetricPullback.jacobian φ (ψ x) = 1 := by
      have hid : (fun y => ψ (φ y)) =ᶠ[𝓝 (ψ x)] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxρ] with y hy using (hBall y hy).2.2.1
      have h := h4e1_jac_comp (F := ψ) (G := φ) (x := ψ x) hB.1.differentiableAt hB.2.1.differentiableAt
      rw [h4e1_jac_id hid, hφψx] at h
      exact h.symm
    -- J2 : Dψ'(η x) Dφ'(ψ x) = 1
    have hB' := hBall' (ψ x) hxρ'
    have hJ2 : ActualNonlinearMetricPullback.jacobian ψ' (η x) *
        ActualNonlinearMetricPullback.jacobian φ' (ψ x) = 1 := by
      have hid : (fun y => ψ' (φ' y)) =ᶠ[𝓝 (ψ x)] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxρ'] with y hy using (hBall' y hy).2.2.1
      have h := h4e1_jac_comp (F := ψ') (G := φ') (x := ψ x) hB'.1.differentiableAt hB'.2.1.differentiableAt
      rw [h4e1_jac_id hid, hφ'p] at h
      exact h.symm
    -- J3 : Dψ(x) = Dψ'(η x) Dη(x)
    have hψ'an : AnalyticAt ℂ ψ' (η x) := by
      have h := hB'.2.1
      rwa [hφ'p] at h
    have hJ3 : ActualNonlinearMetricPullback.jacobian ψ x =
        ActualNonlinearMetricPullback.jacobian ψ' (η x) *
          ActualNonlinearMetricPullback.jacobian η x := by
      rw [h4e1_jac_congr hψx]
      exact h4e1_jac_comp hηx.differentiableAt hψ'an.differentiableAt
    have hBA : ActualNonlinearMetricPullback.jacobian φ' (ψ x) *
        ActualNonlinearMetricPullback.jacobian ψ' (η x) = 1 := mul_eq_one_comm.mp hJ2
    have hA : ActualNonlinearMetricPullback.jacobian ψ' (η x) *
        (ActualNonlinearMetricPullback.jacobian η x *
          ActualNonlinearMetricPullback.jacobian φ (ψ x)) = 1 := by
      rw [← Matrix.mul_assoc, ← hJ3]; exact hJ1
    have hJφ : ActualNonlinearMetricPullback.jacobian φ' (ψ x) =
        ActualNonlinearMetricPullback.jacobian η x * ActualNonlinearMetricPullback.jacobian φ (ψ x) := by
      calc ActualNonlinearMetricPullback.jacobian φ' (ψ x)
          = ActualNonlinearMetricPullback.jacobian φ' (ψ x) *
              (ActualNonlinearMetricPullback.jacobian ψ' (η x) *
                (ActualNonlinearMetricPullback.jacobian η x *
                  ActualNonlinearMetricPullback.jacobian φ (ψ x))) := by rw [hA, Matrix.mul_one]
        _ = ActualNonlinearMetricPullback.jacobian η x *
              ActualNonlinearMetricPullback.jacobian φ (ψ x) := by
          rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
    refine ⟨hηx, hpsi, hφ'x, ?_⟩
    rw [hpsi, ← hEx, hJφ, Matrix.mul_assoc]
  · intro g g' η η' hη heq
    rcases hη with ⟨ηan, η0, ηD, ηpb⟩
    refine ⟨ηan.congr heq.symm, heq.self_of_nhds.trans η0, ηD.congr_of_eventuallyEq heq, ?_⟩
    exact (h4e1_pb_congr_map heq).trans ηpb

end ProjectiveTwistorEinsteinGerms.Cards

end
