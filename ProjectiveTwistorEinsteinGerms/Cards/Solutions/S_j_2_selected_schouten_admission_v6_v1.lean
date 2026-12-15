module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_selected_schouten_admission_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_1_normal_spin_transport_and_defect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_projective_infinity_tractor_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)

private theorem ntp_card_index : (∑ _ : Index, (1 : ℂ)) = 4 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4
  rw [Fintype.card_prod, Fintype.card_fin]
  norm_num

private theorem ntp_inv_symm {M : Matrix Index Index ℂ}
    (hsym : ∀ a b, M a b = M b a) (a b : Index) :
    M⁻¹ a b = M⁻¹ b a := by
  have hT : M.transpose = M := Matrix.ext fun i j => hsym j i
  have hinvT : (M⁻¹).transpose = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hT]
  exact congrArg (fun N : Matrix Index Index ℂ => N b a) hinvT

private theorem ntp_mul_inv_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M a m * M⁻¹ m b) = (1 : Matrix Index Index ℂ) a b := by
  have h := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet)
  exact congrArg (fun N : Matrix Index Index ℂ => N a b) h

private theorem ntp_inv_mul_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M⁻¹ a m * M m b) = (1 : Matrix Index Index ℂ) a b := by
  have h := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet)
  exact congrArg (fun N : Matrix Index Index ℂ => N a b) h

private theorem normalSchoutenTrace_eq (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) :
    normalSchoutenTrace g x =
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 6 := by
  have his : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := ntp_inv_symm hsym
  unfold normalSchoutenTrace normalSchoutenSharp normalSchouten
  simp only [Matrix.mul_apply, Matrix.of_apply, WaveMetricGeometry.schouten]
  have hsplit : ∀ i j : Index, (g x)⁻¹ i j *
      ((WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x j i -
        WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 6 * g x j i) / 2) =
      ((g x)⁻¹ j i * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x j i) / 2 -
      (WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 12) *
        ((g x)⁻¹ i j * g x j i) := by
    intro i j; rw [his i j]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have htr1 : (∑ i : Index, ∑ j : Index, (g x)⁻¹ i j * g x j i) = 4 := by
    simp_rw [ntp_inv_mul_entry hdet, Matrix.one_apply, ite_true]
    exact ntp_card_index
  have htr2 : (∑ i : Index, ∑ j : Index,
      (g x)⁻¹ j i * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x j i) =
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x := by
    rw [Finset.sum_comm]; rfl
  rw [htr1, htr2]; ring

private theorem generationEinsteinTrace_eq_normalSchoutenTrace (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) :
    generationEinsteinTrace g x = (3 / 2 : ℂ) * normalSchoutenTrace g x := by
  rw [normalSchoutenTrace_eq g x hdet hsym]
  unfold generationEinsteinTrace generationRicci WaveMetricGeometry.scalarCurvature
  ring

private theorem generationRicci_eq_normalSchouten (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) (b c : Index) :
    generationRicci g x b c =
      2 * normalSchouten g x b c + normalSchoutenTrace g x * g x b c := by
  rw [normalSchoutenTrace_eq g x hdet hsym]
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten, generationRicci]
  ring

private theorem generationTraceFreeSchouten_eq_normalSchouten (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) (b c : Index) :
    generationTraceFreeSchouten g x b c =
      normalSchouten g x b c - (normalSchoutenTrace g x / 4) * g x b c := by
  unfold generationTraceFreeSchouten
  rw [generationRicci_eq_normalSchouten g x hdet hsym b c,
    generationEinsteinTrace_eq_normalSchoutenTrace g x hdet hsym]
  ring

private theorem j6_coordPartial_congr {f₁ f₂ : Point → ℂ} {x : Point}
    (he : f₁ =ᶠ[𝓝 x] f₂) (a : Index) : coordPartial a f₁ x = coordPartial a f₂ x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem j6_connection_congr {g₁ g₂ : MetricField} {x : Point}
    (hg : g₁ =ᶠ[𝓝 x] g₂) (b c m : Index) :
    connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x b c m =
    connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x b c m := by
  have hmf : metricFirst g₁ x = metricFirst g₂ x := by
    funext i p q
    exact j6_coordPartial_congr (hg.mono fun y hy => congrFun (congrFun hy p) q) i
  simp only [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse,
    hg.self_of_nhds, hmf]

private theorem j6_ricci_congr {g₁ g₂ : MetricField} {x : Point}
    (hg : g₁ =ᶠ[𝓝 x] g₂) (b c : Index) :
    WaveMetricGeometry.ricci g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x b c =
    WaveMetricGeometry.ricci g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x b c := by
  have hconn : ∀ a d m,
      (fun y => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a d m) =ᶠ[𝓝 x]
      (fun y => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) y a d m) :=
    fun a d m => hg.eventually_nhds.mono fun y hy => j6_connection_congr hy a d m
  have hrc : ∀ a d e m,
      raisedCurvature g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x a d e m =
      raisedCurvature g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x a d e m := by
    intro a d e m
    simp only [raisedCurvature]
    rw [j6_coordPartial_congr (hconn d e m) a, j6_coordPartial_congr (hconn a e m) d]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [j6_connection_congr hg a n m, j6_connection_congr hg d e n,
      j6_connection_congr hg d n m, j6_connection_congr hg a e n]
  simp only [WaveMetricGeometry.ricci, curvature,
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hg.self_of_nhds, hrc]

private theorem spin_connection_eq (hj1 : T_j_1_normal_spin_transport_and_defect_v1)
    (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ) :
    j1FullSpinConn U V (c • θ) θ = i3FullLTConn c U V θ := by
  unfold j1FullSpinConn i3FullLTConn i3DiagSpinConn i3SpinConnBlock i3SpinConnBlockOver
  rw [hj1.2.1.1 c θ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [j1Block4, i3Block4, j1Adj2, i3Adjugate2, mul_comm]

private theorem sharp_eq {Λ : ℂ} {g : MetricField} (hE : IsMarkedEinsteinGerm Λ g) :
    ∀ᶠ x in 𝓝 (0 : Point), normalSchoutenSharp g x = (Λ / 6) • (1 : Matrix Index Index ℂ) := by
  have hd : (g 0).det ≠ 0 := by
    rw [hE.2.2.1]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  filter_upwards [hE.2.1, hE.2.2.2, (AnalyticMatrixInverse.analyticAt_det g hE.1).continuousAt.eventually_ne hd]
    with x hs hric hdet
  have hsc : WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x = Λ * 4 := by
    unfold WaveMetricGeometry.scalarCurvature
    have heq : ∀ i j : Index, (ordinaryMetricInverse g x) i j *
        WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x i j =
        Λ * ((g x)⁻¹ i j * g x j i) := by
      intro i j
      rw [hric i j, hs j i]
      unfold ordinaryMetricInverse
      ring
    simp_rw [heq, ← Finset.mul_sum, ntp_inv_mul_entry hdet, Matrix.one_apply, ite_true]
    rw [ntp_card_index]
  have hp : normalSchouten g x = (Λ / 6) • g x := by
    ext a b
    simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten,
      hsc, hric, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold normalSchoutenSharp
  rw [hp, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]

private theorem scalar_suffices (g : MetricField) (x : Point) (c : ℂ)
    (hd : (g x).det ≠ 0) (hs : ∀ i j, g x i j = g x j i)
    (hp : normalSchoutenSharp g x = c • (1 : Matrix Index Index ℂ)) :
    ∀ i j, generationTraceFreeSchouten g x i j = 0 := by
  have he : normalSchouten g x = c • g x := by
    have h := congrArg (fun A : Matrix Index Index ℂ => g x * A) hp
    dsimp only [normalSchoutenSharp] at h
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd),
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
  have ht : normalSchoutenTrace g x = 4 * c := by
    simp [normalSchoutenTrace, hp, Fintype.card_prod, Fintype.card_fin]
  intro i j
  rw [generationTraceFreeSchouten_eq_normalSchouten g x hd hs i j, he, ht]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

theorem S_j_2_selected_schouten_admission_v6_v1
    (hj1 : T_j_1_normal_spin_transport_and_defect_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1) : T_j_2_selected_schouten_admission_v6 := by
  refine ⟨?_, scalar_suffices, ?_⟩
  · intro Λ g hE
    filter_upwards [sharp_eq hE] with x hx
    refine ⟨hx, fun F v => ?_⟩
    unfold j2RegularLTConnV6 j6EinsteinLTConn
    dsimp only
    have hθ : ∀ (w : Point), i3SolderMat ((Λ/6) • w) = (Λ/6) • i3SolderMat w := fun _ => rfl
    rw [hx, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hθ]
    exact spin_connection_eq hj1 _ _ _ _
  intro ι D hReg C
  obtain ⟨g,hrec,hg0,huniq,hJ⟩ := hj2.2.2.1.2.2.1 ι D hReg
  refine ⟨g,hrec,hg0,huniq,?_⟩
  have he0_ne : D.e0 ≠ 0 := hReg.2.2.2.2.2.2.1
  intro ω hω hω0 L
  let gAux := normalRescaledMetric g ω
  let I := normalProlongationI gAux ω
  have hω_ne : ∀ᶠ x in 𝓝 (0 : Point), ω x ≠ 0 :=
    hω.continuousAt.eventually_ne (by rw [hω0]; exact he0_ne)
  have hgAux_an : ∀ i j : Index, AnalyticAt ℂ (fun y => gAux y i j) 0 := fun i j =>
    (hω.pow 2).fun_mul (hrec.1 i j)
  have hgAux_sym : ∀ᶠ y in 𝓝 (0 : Point), ∀ i j : Index, gAux y i j = gAux y j i :=
    hrec.2.mono fun y hy i j => by simp [gAux, normalRescaledMetric, hy.1 i j]
  have hgAux0 : gAux 0 = (D.e0 ^ 2) • FixedTangent.metric := by
    ext a b; simp [gAux, normalRescaledMetric, hω0, hg0]
  have hgAux_det0 : (gAux 0).det ≠ 0 := by
    rw [hgAux0, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin]
    have hmdet : FixedTangent.metric.det ≠ 0 := by
      have := hrec.2.self_of_nhds.2.1; rwa [hg0] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 he0_ne)) hmdet
  have hgAux_det_ev : ∀ᶠ x in 𝓝 (0 : Point), (gAux x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det gAux hgAux_an).continuousAt.eventually_ne hgAux_det0
  have hgAux_an_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j : Index, AnalyticAt ℂ (fun y => gAux y i j) x := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (hgAux_an i j).eventually_analyticAt
  have haux : normalRescaledMetric gAux (fun z => (ω z)⁻¹) =ᶠ[𝓝 (0 : Point)] g := by
    filter_upwards [hω_ne] with y hy
    simp only [normalRescaledMetric, gAux, smul_smul, ← mul_pow, inv_mul_cancel₀ hy, one_pow, one_smul]
  have hpoint : ∀ᶠ x in 𝓝 (0 : Point),
      j2SelectedCovV6 g ω x = i3InfinityCov (L x / 6) ∧
      trFormAt (gAux x) (I x) (I x) = -(L x) / 3 ∧
      ((∀ a b, generationTraceFreeSchouten g x a b = 0) ↔
        (∀ a b, j1TraceFreeHessSchouten gAux ω x a b = 0)) := by
    filter_upwards [hgAux_an_ev, hgAux_det_ev, hgAux_sym.eventually_nhds, hω.eventually_analyticAt,
      hω_ne, haux.eventually_nhds] with x ha hd hs ho hn hx
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hN,hchange⟩ := hj1.2.2 gAux ω x ha hd hs ho
    have ⟨hI,htf⟩ := hchange hn
    refine ⟨?_,hN,?_⟩
    · unfold j2SelectedCovV6
      dsimp only
      rw [show normalTractorScaleChange (normalRescaledMetric g ω) (fun y => (ω y)⁻¹) x
        (normalProlongationI (normalRescaledMetric g ω) ω x) = trI (L x) from hI]
      exact (hj2.2.2.2.1.1 (L x)).1
    · have he : ∀ a b, generationTraceFreeSchouten g x a b =
          (ω x)⁻¹ * j1TraceFreeHessSchouten gAux ω x a b := by
        intro a b
        rw [← htf a b]
        simp only [generationTraceFreeSchouten, generationEinsteinTrace, generationRicci,
          ordinaryMetricInverse, hx.self_of_nhds, j6_ricci_congr hx]
      simp only [he, mul_eq_zero, inv_eq_zero, hn, false_or]
  have hJ' := hJ ω hω hω0
  obtain ⟨_,_,_,_,_,_,_,_,_,hequiv,_⟩ := hj1.2.2 gAux ω 0 hgAux_an hgAux_det0 hgAux_sym hω
  refine ⟨hpoint.mono (fun _ h => h.1), ?_, ?_⟩
  · refine hJ'.2.2.1.trans (hequiv.trans ?_)
    exact eventually_congr (hpoint.mono fun _ h => h.2.2.symm)
  intro had
  have hn := (hJ'.2.2.2.mp had).2.2.2.2.2.2.2.2.2.2
  obtain ⟨gE,_,huniqE,hEin,_⟩ := hi3b.1.2.2.1 (L 0) ι C had.2
  have heg := huniqE g hrec
  refine ⟨⟨hrec.1,hrec.2.mono (fun _ h => h.1),hg0,?_⟩,?_⟩
  · filter_upwards [heg.eventually_nhds,hEin.2.2.2] with x hx hr i j
    rw [j6_ricci_congr hx i j,hx.self_of_nhds,hr i j]
  · filter_upwards [hn,hpoint] with x hnorm h
    have e : L x = L 0 := by
      have e1 : -(L x) / 3 = -(L 0) / 3 := h.2.1.symm.trans hnorm
      linear_combination -3 * e1
    exact ⟨e,h.1.trans (by rw [e])⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
