module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_1_record_fixed_mark_invariant_v1.refl_id :
    (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by
  apply ContinuousLinearMap.ext
  intro v
  change ((LinearEquiv.refl ℂ Point).toContinuousLinearEquiv : Point → Point) v = v
  rw [LinearEquiv.coe_toContinuousLinearEquiv']
  rfl

theorem S_4_1_record_fixed_mark_invariant_v1.jet_value (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet
      (ActualMarkedMetricTaylor.matrixTaylor g hg) r v) =
      ActualFullRiemannJets.riemannJet g r 0 v :=
  (congrArg MvPowerSeries.constantCoeff
    (ActualMetricTaylorCurvature.taylor_riemannJet g hg hd hs r v).symm).trans
    (ActualSpinTaylor.taylor_value _ _)

/-- Eventually equal analytic metric germs have the same ordered jets at the mark. -/
theorem S_4_1_record_fixed_mark_invariant_v1.jet_germ (g h : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hdg : (g 0).det ≠ 0) (hdh : (h 0).det ≠ 0)
    (hsg : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (he : g =ᶠ[𝓝 (0 : Point)] h) (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    ActualFullRiemannJets.riemannJet g r 0 v = ActualFullRiemannJets.riemannJet h r 0 v := by
  have hT := ActualMarkedMetricTaylor.matrixTaylor_germ_eq g h hg hh he
  rw [← S_4_1_record_fixed_mark_invariant_v1.jet_value g hg hdg hsg r v,
    ← S_4_1_record_fixed_mark_invariant_v1.jet_value h hh hdh hsh r v, hT]

theorem S_4_1_record_fixed_mark_invariant_v1.jets (g h : MetricField)
    (hgA : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hgS : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (hg0 : g 0 = metric)
    (hhA : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0)
    (hhS : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i)
    (F : Point → Point) (hFA : AnalyticAt ℂ F 0) (hF0 : F 0 = 0)
    (hFD : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) 0)
    (hFe : ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g)
    (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    ActualFullRiemannJets.riemannJet g r 0 v = ActualFullRiemannJets.riemannJet h r 0 v := by
  have hdg : (g 0).det ≠ 0 := by
    rw [hg0]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)
  have hdp : (ActualNonlinearMetricPullback.pullback F h 0).det ≠ 0 := by
    rw [hFe.self_of_nhds]
    exact hdg
  have hpA := ActualNonlinearMetricPullback.pullback_analytic F hFA h 0 hF0 hhA
  have hpS := ActualNonlinearMetricPullback.pullback_symmetric_germ F hFA h 0 hF0 hhS
  have hD : HasFDerivAt F
      (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [S_4_1_record_fixed_mark_invariant_v1.refl_id]
    exact hFD
  have h1 := S_4_1_record_fixed_mark_invariant_v1.jet_germ g
    (ActualNonlinearMetricPullback.pullback F h) hgA hpA hdg hdp hgS hpS hFe.symm r v
  have he := ActualFullJetCoordinateNaturality.riemannJet_marked_origin F h 0 hFA hF0 hhA hhS
    hdp (LinearEquiv.refl ℂ Point) hD r v
  change _ = FormalFiniteCovariantTensor.transform (fun i p => Pi.single i (1 : ℂ) p)
    (ActualFullRiemannJets.riemannJet h r 0) v at he
  have hI : (fun i p : Index => (Pi.single i (1 : ℂ) : Point) p) =
      fun i p => if i = p then 1 else 0 := by
    funext i p
    simp only [Pi.single_apply, eq_comm]
  rw [hI, FormalFiniteCovariantTensor.transform_identity] at he
  exact h1.trans he

theorem S_4_1_record_fixed_mark_invariant_v1 : T_4_1_record_fixed_mark_invariant := by
  unfold T_4_1_record_fixed_mark_invariant
  intro Λ g h hg hh hgh
  obtain ⟨hgA, hgS, hg0, _hgE⟩ := hg
  obtain ⟨hhA, hhS, _hh0, _hhE⟩ := hh
  obtain ⟨F, hFA, hF0, hFD, hFe⟩ := hgh
  have hJ : ∀ r : ℕ, ActualFullRiemannJets.riemannJet g r 0 =
      ActualFullRiemannJets.riemannJet h r 0 := fun r => funext (fun v =>
    S_4_1_record_fixed_mark_invariant_v1.jets g h hgA hgS hg0 hhA hhS F hFA hF0 hFD hFe r v)
  have hP : ∀ r : ℕ, germRecordPair Λ g r = germRecordPair Λ h r := by
    intro r
    unfold germRecordPair ActualPointMarkedScalarProjection.framedFamily
    simp only [hJ]
  exact ⟨funext (fun r => congrArg Prod.fst (hP r)), funext (fun r => congrArg Prod.snd (hP r))⟩

end ProjectiveTwistorEinsteinGerms.Cards
