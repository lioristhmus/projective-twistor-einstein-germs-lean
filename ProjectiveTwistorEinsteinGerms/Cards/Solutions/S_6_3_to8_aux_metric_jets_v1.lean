module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_aux_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_pullback_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Metric

open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback

open scoped Topology

/-- The amplitude jets of the entries of the auxiliary metrics agree near the mark. -/
private theorem to8_auxMetricJets (pullbackMetricJets : T_6_jet_multivariate_comp_vec → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_jet_trunc_ring_hom → T_6_3_pullback_metric_jets) (comp : T_6_jet_multivariate_comp_vec)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (ring : T_6_jet_trunc_ring_hom) (N : ℕ)
    (Ef Ec : ℂ × MPt → MPt) (hEf : AnalyticAt ℂ Ef (0, 0)) (hEc : AnalyticAt ℂ Ec (0, 0))
    (zf : Ef (0, 0) = 0) (zc : Ec (0, 0) = 0)
    (ej : ∀ᶠ y in 𝓝 (0:MPt), jetTruncVec N (fun ε => Ef (ε, y)) = jetTruncVec N (fun ε => Ec (ε, y)))
    (σf σc : ℂ × MPt → ℂ) (hσf : AnalyticAt ℂ σf (0, 0)) (hσc : AnalyticAt ℂ σc (0, 0))
    (σj : ∀ᶠ y in 𝓝 (0:MPt), jetTrunc N (fun ε => σf (ε, y)) = jetTrunc N (fun ε => σc (ε, y)))
    (gf gc : ℂ → CoordinateFields.MetricField) (r : ℝ) (hr : 0 < r)
    (agf : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => gf u.1 u.2 a b) (ball 0 r ×ˢ ball 0 r))
    (agc : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => gc u.1 u.2 a b) (ball 0 r ×ˢ ball 0 r))
    (gj : ∀ y ∈ ball (0:PlaneWaves.Point) r, ∀ a b,
      jetTrunc N (fun ε => gf ε y a b) = jetTrunc N (fun ε => gc ε y a b)) :
    ∀ᶠ x in 𝓝 (0:MPt), ∀ a b,
      jetTrunc N (fun ε => ((σf (ε, x) ^ 2) • pullback (fun y => Ef (ε, y)) (gf ε) x) a b) =
        jetTrunc N (fun ε => ((σc (ε, x) ^ 2) • pullback (fun y => Ec (ε, y)) (gc ε) x) a b) := by
  have pj := pullbackMetricJets comp commute reads ring N Ef Ec hEf hEc zf zc ej gf gc r hr agf agc gj
  have slice : ∀ {s : ℂ × MPt → ℂ}, AnalyticAt ℂ s (0, 0) →
      ∀ᶠ x in 𝓝 (0:MPt), AnalyticAt ℂ (fun ε => s (ε, x)) 0 := by
    intro s hs
    have ht : Tendsto (fun x : MPt => ((0 : ℂ), x)) (𝓝 (0 : MPt)) (𝓝 ((0 : ℂ), (0 : MPt))) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [ht.eventually hs.eventually_analyticAt] with x hx
    exact AnalyticAt.comp (g := s) (f := fun ε : ℂ => (ε, x)) hx
      (analyticAt_id.prod analyticAt_const)
  filter_upwards [pj, slice hσf, slice hσc, σj] with x hp hf hc hj a b
  have sqf : AnalyticAt ℂ (fun ε => σf (ε, x) ^ 2) 0 := hf.pow 2
  have sqc : AnalyticAt ℂ (fun ε => σc (ε, x) ^ 2) 0 := hc.pow 2
  have sq : jetTrunc N (fun ε => σf (ε, x) ^ 2) = jetTrunc N (fun ε => σc (ε, x) ^ 2) :=
    calc jetTrunc N (fun ε => σf (ε, x) ^ 2)
        = jetTrunc N (fun ε => σf (ε, x) * σf (ε, x)) := by simp only [pow_two]
      _ = jetTrunc N (fun ε => σf (ε, x)) * jetTrunc N (fun ε => σf (ε, x)) :=
          (ring N _ _ hf hf).2.1
      _ = jetTrunc N (fun ε => σc (ε, x)) * jetTrunc N (fun ε => σc (ε, x)) := by rw [hj]
      _ = jetTrunc N (fun ε => σc (ε, x) * σc (ε, x)) := ((ring N _ _ hc hc).2.1).symm
      _ = jetTrunc N (fun ε => σc (ε, x) ^ 2) := by simp only [pow_two]
  calc jetTrunc N (fun ε => ((σf (ε, x) ^ 2) • pullback (fun y => Ef (ε, y)) (gf ε) x) a b)
      = jetTrunc N (fun ε => σf (ε, x) ^ 2 * pullback (fun y => Ef (ε, y)) (gf ε) x a b) := by
        simp only [Matrix.smul_apply, smul_eq_mul]
    _ = jetTrunc N (fun ε => σf (ε, x) ^ 2) *
          jetTrunc N (fun ε => pullback (fun y => Ef (ε, y)) (gf ε) x a b) :=
        (ring N _ _ sqf (hp a b).1).2.1
    _ = jetTrunc N (fun ε => σc (ε, x) ^ 2) *
          jetTrunc N (fun ε => pullback (fun y => Ec (ε, y)) (gc ε) x a b) := by
        rw [sq, (hp a b).2.2]
    _ = jetTrunc N (fun ε => σc (ε, x) ^ 2 * pullback (fun y => Ec (ε, y)) (gc ε) x a b) :=
        ((ring N _ _ sqc (hp a b).2.1).2.1).symm
    _ = jetTrunc N (fun ε => ((σc (ε, x) ^ 2) • pullback (fun y => Ec (ε, y)) (gc ε) x) a b) := by
        simp only [Matrix.smul_apply, smul_eq_mul]

/-- The card `T_6_3_to8_aux_metric_jets`. -/
theorem S_6_3_to8_aux_metric_jets_v1
    (h1 : T_6_3_pullback_metric_jets)
    (h2 : T_6_jet_multivariate_comp_vec)
    (h3 : T_6_amp_coeff_spatial_deriv)
    (h4 : T_6_jet_coeff_trunc_formula)
    (h5 : T_6_jet_trunc_ring_hom) :
    T_6_3_to8_aux_metric_jets := by
  unfold T_6_3_to8_aux_metric_jets
  intro N Ef Ec hEf hEc zf zc ej σf σc hσf hσc σj gf gc r hr agf agc gj
  exact @to8_auxMetricJets (fun _ _ _ _ => h1) h2 h3 h4 h5 N Ef Ec hEf hEc zf zc ej σf σc hσf hσc σj gf gc r hr agf agc gj

end ProjectiveTwistorEinsteinGerms.Cards
