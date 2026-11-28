module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_family_normal_spin
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_metric_family_normal_spin
public import ProjectiveTwistorEinsteinGerms.Analysis.UniformOriginalEinsteinMetric

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalNormalCoordinates UniformOriginalEinsteinMetric
open ActualNonlinearMetricPullback (pullback)
open scoped Topology BigOperators

theorem S_4_1_uniform_family_normal_spin_v1.refl_id :
    (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  apply ContinuousLinearMap.ext
  intro v
  change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
  rw [LinearEquiv.coe_toContinuousLinearEquiv']
  rfl

/-- A chart with derivative the identity at the mark does not change the free record. -/
theorem S_4_1_uniform_family_normal_spin_v1.records {A R M : ℝ} {X₀ : Record R}
    (C : OriginalNativeCartanChart.Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : OriginalNativeCartanCoframe.HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = 0)
    (hχD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hd : (pullback χ (actualMetric C) 0).det ≠ 0) (r : ℕ) :
    germPlusRecord (scalarField (toFamily R X₀)) (pullback χ (actualMetric C)) r =
        (freeFields (toFamily R X₀) r).1 ∧
      germMinusRecord (scalarField (toFamily R X₀)) (pullback χ (actualMetric C)) r =
        (freeFields (toFamily R X₀) r).2 := by
  obtain ⟨N⟩ := exists_normalChart C
  have hzero : (0 : Point) ∈ Metric.ball 0 C.radius := Metric.mem_ball_self C.radius_pos
  have hD' : HasFDerivAt χ
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [S_4_1_uniform_family_normal_spin_v1.refl_id]
    exact hχD
  have hI : (fun i p : Index => (Pi.single i (1 : ℂ) : Point) p) =
      fun i p => if i = p then 1 else 0 := by
    funext i p
    simp only [Pi.single_apply, eq_comm]
  have hJ : ∀ n : ℕ, ActualFullRiemannJets.riemannJet (pullback χ (actualMetric C)) n 0 =
      ActualFullRiemannJets.riemannJet (normalMetric N) n 0 := by
    intro n
    funext v
    have he := ActualFullJetCoordinateNaturality.riemannJet_marked_origin χ (actualMetric C) 0
      hχ hχ0 (fun p q => analyticAt_actualMetric_entry C 0 hzero p q)
      (Eventually.of_forall (fun y p q => actualMetric_symmetric C y p q)) hd
      (LinearEquiv.refl ℂ Point) hD' n v
    change _ = FormalFiniteCovariantTensor.transform (fun i p => Pi.single i (1 : ℂ) p)
      (ActualFullRiemannJets.riemannJet (actualMetric C) n 0) v at he
    rw [hI, FormalFiniteCovariantTensor.transform_identity] at he
    exact he.trans (normal_riemannJet_origin N n v).symm
  have hP : germRecordPair (scalarField (toFamily R X₀)) (pullback χ (actualMetric C)) r =
      germRecordPair (scalarField (toFamily R X₀)) (normalMetric N) r := by
    unfold germRecordPair ActualPointMarkedScalarProjection.framedFamily
    simp only [hJ]
  have hQ : germRecordPair (scalarField (toFamily R X₀)) (normalMetric N) r =
      freeFields (toFamily R X₀) r :=
    OriginalAnalyticFormalRealization.normal_framed_sourceProjection_of_record N
      (normal_riemannJet_record C hC ρ hρ hρC hD N) r
  rw [hQ] at hP
  exact ⟨congrArg Prod.fst hP, congrArg Prod.snd hP⟩

/-- Pointwise transfer: the pullback of the uniform Cartan metric by an exponential chart is a
marked normal Einstein germ with the original record. -/
theorem S_4_1_uniform_family_normal_spin_v1.point {A R M : ℝ} {X₀ : Record R}
    (C : OriginalNativeCartanChart.Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : OriginalNativeCartanCoframe.HasCoframe C) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hρ₀C : ρ₀ ≤ C.radius) (hD : MetricDomain C ρ₀)
    (hE : OriginalHorizontalEinstein.HasEinstein C ρ₀)
    (g : MetricField) (hgC : g = actualMetric C) (ρ : ℝ) (hρ : 0 < ρ)
    (χ : Point → Point) (F : Point → Matrix Index Index ℂ) (hχ0 : χ 0 = 0)
    (hχD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hAn : ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ i j,
      AnalyticAt ℂ (fun y => pullback χ g y i j) x)
    (hball : ∀ x ∈ Metric.ball (0 : Point) ρ,
      AnalyticAt ℂ χ x ∧ χ x ∈ Metric.ball (0 : Point) ρ₀ ∧ (pullback χ g x).det ≠ 0 ∧
      ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection (pullback χ g)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (pullback χ g))
          x a b m * x a * x b) = 0)
    (hF : IsRadialFrameOn (pullback χ g) ρ F) :
    IsMarkedEinsteinGerm (scalarField (toFamily R X₀)) (pullback χ g) ∧
    IsMarkedNormalEinsteinOn (scalarField (toFamily R X₀)) (pullback χ g) ρ ∧
    IsRadialFrameOn (pullback χ g) ρ F ∧
    ∀ r : ℕ,
      germPlusRecord (scalarField (toFamily R X₀)) (pullback χ g) r =
        (freeFields (toFamily R X₀) r).1 ∧
      germMinusRecord (scalarField (toFamily R X₀)) (pullback χ g) r =
        (freeFields (toFamily R X₀) r).2 := by
  subst hgC
  have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hρ
  have hGram : (ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
      actualMetric C 0 * ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) =
        metric := by
    rw [identity_frameMatrix, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      actualMetric_mark]
  have hD' : HasFDerivAt χ
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [S_4_1_uniform_family_normal_spin_v1.refl_id]
    exact hχD
  have hmark : pullback χ (actualMetric C) 0 = metric :=
    ActualNonlinearMetricPullback.pullback_origin χ (actualMetric C) 0
      (LinearEquiv.refl ℂ Point) hχ0 hD' hGram
  have hsym : ∀ x : Point, ∀ i j : Index,
      pullback χ (actualMetric C) x i j = pullback χ (actualMetric C) x j i := fun x =>
    ActualNonlinearMetricPullback.pullback_symmetric_at χ (actualMetric C) x
      (fun a b => actualMetric_symmetric C (χ x) a b)
  have hEx : ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ b c : Index,
      WaveMetricGeometry.ricci (pullback χ (actualMetric C))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
          (pullback χ (actualMetric C))) x b c =
        scalarField (toFamily R X₀) * pullback χ (actualMetric C) x b c := by
    intro x hx b c
    obtain ⟨hχx, hmem, hdx, _⟩ := hball x hx
    have h := ActualRicciCoordinateNaturality.einstein_pullback χ (actualMetric C) x hχx
      (fun p q => analyticAt_actualMetric_entry C (χ x)
        (Metric.ball_subset_ball hρ₀C hmem) p q)
      (Eventually.of_forall (fun y p q => actualMetric_symmetric C y p q)) hdx _
      (hE (χ x) hmem) b c
    rw [OriginalHorizontalFrameEinstein.evaluation_Lambda] at h
    exact h
  refine ⟨⟨hAn 0 h0, Eventually.of_forall (fun x i j => hsym x i j), hmark, ?_⟩,
    ⟨hρ, hmark, ?_⟩, hF, fun r => S_4_1_uniform_family_normal_spin_v1.records C hC ρ₀ hρ₀
      hρ₀C hD χ (hball 0 h0).1 hχ0 hχD (hball 0 h0).2.2.1 r⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with x hx
    exact hEx x hx
  · intro x hx
    exact ⟨hAn x hx, (hball x hx).2.2.1, hsym x, hEx x hx, (hball x hx).2.2.2⟩

/-- Family form from the record-free uniform normal-coordinate theorem, applied to the uniform
Cartan metric family `jointMetric` on the open union of the baseline balls. -/
theorem S_4_1_uniform_family_normal_spin_v1 (h₁ : T_4_1_metric_family_normal_spin) :
    T_4_1_uniform_family_normal_spin := by
  unfold T_4_1_uniform_family_normal_spin
  intro R M hR hM
  have hK := h₁
  unfold T_4_1_metric_family_normal_spin at hK
  let G := buildUniformOriginalMetricSystem R M hR hM
  obtain ⟨ρ, hρ, _hρρ₀, hfam⟩ := hK G.rho entryBound G.rho_pos
  refine ⟨ρ, hρ, ?_⟩
  intro P _ _ Ω X hX hXM
  let U : Set (Record R) :=
    ⋃ (X₀ : Record R) (_ : ‖X₀‖ ≤ M), Metric.ball X₀ G.tenSystem.radius
  have hUo : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hmemU : ∀ q : Record R, ‖q‖ ≤ M → q ∈ U := fun q hq =>
    Set.mem_iUnion₂.mpr ⟨q, hq, Metric.mem_ball_self G.tenSystem.radius_pos⟩
  have hU : ∀ p ∈ U ×ˢ Metric.ball (0 : Point) G.rho, ∃ X₀ : Record R, ‖X₀‖ ≤ M ∧
      p ∈ Metric.ball X₀ G.tenSystem.radius ×ˢ Metric.ball (0 : Point) G.rho := by
    intro p hp
    obtain ⟨X₀, hX₀, h1⟩ := Set.mem_iUnion₂.mp hp.1
    exact ⟨X₀, hX₀, h1, hp.2⟩
  have hA : ∀ a b, AnalyticOnNhd ℂ (fun p => jointMetric G.tenSystem p a b)
      (U ×ˢ Metric.ball (0 : Point) G.rho) := by
    intro a b p hp
    obtain ⟨X₀, hX₀, hp'⟩ := hU p hp
    exact G.joint_analytic_metric_entry X₀ hX₀ a b p
      ⟨hp'.1, Metric.ball_subset_ball G.rho_le_radius hp'.2⟩
  have hB : ∀ p ∈ U ×ˢ Metric.ball (0 : Point) G.rho,
      (∀ a b, jointMetric G.tenSystem p a b = jointMetric G.tenSystem p b a) ∧
      (jointMetric G.tenSystem p).det ≠ 0 ∧
      ∀ a b, ‖jointMetric G.tenSystem p a b‖ ≤ entryBound ∧
        ‖(jointMetric G.tenSystem p)⁻¹ a b‖ ≤ entryBound := by
    intro p hp
    obtain ⟨X₀, hX₀, hp'⟩ := hU p hp
    obtain ⟨_, _, _, _, _, hinv, hdet, hsym, hbd⟩ := G.joint_sliceTheta_bounds X₀ hX₀ p hp'
    refine ⟨hsym, hdet, fun a b => ?_⟩
    rw [← hinv]
    exact hbd a b
  obtain ⟨χ, Fr, hPA, hFA, hpt⟩ := hfam (Record R) U (jointMetric G.tenSystem) hUo hA hB
  have hmap : ∀ p : P × Point, p.1 ∈ Ω →
      AnalyticAt ℂ (fun p : P × Point => (X p.1, p.2)) p := fun p hp =>
    ((hX p.1 hp).comp analyticAt_fst).prod analyticAt_snd
  refine ⟨fun p => pullback (fun z => χ (X p.1, z)) (fun z => jointMetric G.tenSystem (X p.1, z))
      p.2, fun p => Fr (X p.1, p.2), ?_, ?_, ?_⟩
  · intro i j p hp
    exact AnalyticAt.comp (f := fun p : P × Point => (X p.1, p.2))
      (g := fun p' : Record R × Point => pullback (fun z => χ (p'.1, z))
        (fun z => jointMetric G.tenSystem (p'.1, z)) p'.2 i j)
      (hPA i j (X p.1, p.2) ⟨hmemU _ (hXM p.1 hp.1), hp.2⟩) (hmap p hp.1)
  · intro i j p hp
    exact AnalyticAt.comp (f := fun p : P × Point => (X p.1, p.2))
      (g := fun p' : Record R × Point => Fr p' i j)
      (hFA i j (X p.1, p.2) ⟨hmemU _ (hXM p.1 hp.1), hp.2⟩) (hmap p hp.1)
  · intro y hy
    have hyM := hXM y hy
    have hqU := hmemU (X y) hyM
    obtain ⟨hχ0, hχD, hball, hframe⟩ := hpt (X y) hqU
    have hρC : G.rho ≤ (G.tenSystem.chart (X y) hyM).radius := by
      rw [G.tenSystem.chart_radius (X y) hyM]
      exact G.rho_le_radius
    have hgC : (fun z => jointMetric G.tenSystem (X y, z)) =
        actualMetric (G.tenSystem.chart (X y) hyM) :=
      funext (fun z => jointMetric_eq G.tenSystem (X y) hyM z)
    have hAn : ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ i j, AnalyticAt ℂ
        (fun z => pullback (fun z' => χ (X y, z')) (fun z' => jointMetric G.tenSystem (X y, z'))
          z i j) x := by
      intro x hx i j
      exact AnalyticAt.comp (f := fun z : Point => (X y, z))
        (g := fun p' : Record R × Point => pullback (fun z => χ (p'.1, z))
          (fun z => jointMetric G.tenSystem (p'.1, z)) p'.2 i j)
        (hPA i j (X y, x) ⟨hqU, hx⟩) (analyticAt_const.prod analyticAt_id)
    exact S_4_1_uniform_family_normal_spin_v1.point (G.tenSystem.chart (X y) hyM)
      (G.tenSystem.chart_hasCoframe (X y) hyM) G.rho G.rho_pos hρC (G.metricDomain (X y) hyM)
      (G.einstein (X y) hyM) _ hgC ρ hρ (fun z => χ (X y, z)) (fun x => Fr (X y, x)) hχ0 hχD
      hAn hball (hframe (jointMetric_mark G.tenSystem (X y) hyM))

end ProjectiveTwistorEinsteinGerms.Cards
