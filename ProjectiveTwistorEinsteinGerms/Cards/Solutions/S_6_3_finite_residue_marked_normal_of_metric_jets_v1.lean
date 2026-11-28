module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_residue_marked_normal_of_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)

open scoped Topology

/-- Equal amplitude jets near the mark identify the residue metrics as
germs. The ordinary Ricci equation and normal-coordinate condition on the
Cartan residue therefore hold on an open ball for the finite residue. -/
private theorem finiteResidueMarkedNormal_of_metricJets
    (residueRead : T_6_jet_trunc_residue) (einsteinCongr : T_4_3_marked_einstein_germ_congr)
    (N : ℕ) (Λ : ℂ) (g h : ℂ → MetricField) {ρ : ℝ}
    (normal : IsMarkedNormalEinsteinOn Λ (g 0) ρ)
    (jets : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j,
      jetTrunc N (fun ε => h ε x i j) = jetTrunc N (fun ε => g ε x i j)) :
    ∃ r : ℝ, 0 < r ∧ IsMarkedNormalEinsteinOn Λ (h 0) r := by
  have same : h 0 =ᶠ[𝓝 (0 : Point)] g 0 := jets.mono fun x hx => by
    apply Matrix.ext
    intro i j
    calc
      h 0 x i j = residue N (jetTrunc N (fun ε => h ε x i j)) :=
        (residueRead N (fun ε => h ε x i j)).symm
      _ = residue N (jetTrunc N (fun ε => g ε x i j)) := congrArg (residue N) (hx i j)
      _ = g 0 x i j := residueRead N (fun ε => g ε x i j)
  have near : ∀ᶠ x in 𝓝 (0 : Point), x ∈ Metric.ball (0 : Point) ρ :=
    Metric.ball_mem_nhds 0 normal.1
  have cartanGerm : IsMarkedEinsteinGerm Λ (g 0) :=
    ⟨(normal.2.2 0 (Metric.mem_ball_self normal.1)).1,
      near.mono (fun x hx => (normal.2.2 x hx).2.2.1), normal.2.1,
      near.mono (fun x hx => (normal.2.2 x hx).2.2.2.1)⟩
  have finiteGerm := einsteinCongr Λ (h 0) (g 0) same cartanGerm
  have sameConnection {x : Point} (hx : h 0 =ᶠ[𝓝 x] g 0) :
      connection (h 0) (ordinaryMetricInverse (h 0)) x =
        connection (g 0) (ordinaryMetricInverse (g 0)) x := by
    have first : metricFirst (h 0) x = metricFirst (g 0) x := by
      funext a b c
      exact ActualCoordinateCalculus.coordPartial_congr
        (hx.mono (fun y hy => congrArg (fun A : Matrix Index Index ℂ => A b c) hy)) a
    funext a b m
    simp only [connection, ordinaryMetricInverse, first, hx.self_of_nhds]
  obtain ⟨r, hr, jointly⟩ := Metric.eventually_nhds_iff.mp
    ((near.and same.eventuallyEq_nhds).and finiteGerm.2.2.2)
  refine ⟨r, hr, hr, finiteGerm.2.2.1, ?_⟩
  intro x hx
  obtain ⟨⟨hxρ, sameAt⟩, ricci⟩ := jointly (y := x) hx
  have cartan := normal.2.2 x hxρ
  have value := sameAt.self_of_nhds
  refine ⟨fun i j => (cartan.1 i j).congr
    (sameAt.symm.mono fun y hy => congrArg (fun A : Matrix Index Index ℂ => A i j) hy),
    ?_, ?_, ricci, ?_⟩
  · simpa only [value] using cartan.2.1
  · simpa only [value] using cartan.2.2.1
  · simpa only [sameConnection sameAt] using cartan.2.2.2.2

/-- The card `T_6_3_finite_residue_marked_normal_of_metric_jets`. -/
theorem S_6_3_finite_residue_marked_normal_of_metric_jets_v1
    (h1 : T_6_jet_trunc_residue)
    (h2 : T_4_3_marked_einstein_germ_congr) :
    T_6_3_finite_residue_marked_normal_of_metric_jets := by
  unfold T_6_3_finite_residue_marked_normal_of_metric_jets
  intro N Λ g h ρ normal jets
  exact @finiteResidueMarkedNormal_of_metricJets h1 h2 N Λ g h ρ normal jets

end ProjectiveTwistorEinsteinGerms.Cards
