module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_of_bound
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter ProjectiveTwistorEinsteinGerms.Amplitude
open scoped Topology

private theorem S_6_jet_multivariate_comp_inner_v1.core
    (hTaylor : T_6_jet_trunc_eq_of_bound) {ι : Type} [Fintype ι] (N : ℕ)
    (F : ℂ × (ι → ℂ) → ℂ) (Y Z H : ℂ → ι → ℂ)
    (hY : AnalyticAt ℂ Y 0) (hZ : AnalyticAt ℂ Z 0) (hF : AnalyticAt ℂ F (0, Y 0))
    (h0 : Y 0 = Z 0)
    (hEq : ∀ᶠ ε in 𝓝 (0 : ℂ), Y ε - Z ε = ε ^ (N + 1) • H ε)
    (hHBound : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖H ε‖ < ‖H 0‖ + 1) :
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => F (ε, Z ε)) := by
  have hPairY : AnalyticAt ℂ (fun ε => (ε, Y ε)) 0 := analyticAt_id.prod hY
  have hPairZ : AnalyticAt ℂ (fun ε => (ε, Z ε)) 0 := analyticAt_id.prod hZ
  have hFZ : AnalyticAt ℂ F (0, Z 0) := h0 ▸ hF
  obtain ⟨K, U, hU, hLip⟩ := hF.hasStrictFDerivAt.exists_lipschitzOnWith
  have hUZ : U ∈ 𝓝 ((0 : ℂ), Z 0) := h0 ▸ hU
  have hBound : ∀ᶠ ε in 𝓝 (0 : ℂ),
      ‖F (ε, Y ε) - F (ε, Z ε)‖ ≤ ((K : ℝ) * (‖H 0‖ + 1)) * ‖ε‖ ^ (N + 1) := by
    filter_upwards [hPairY.continuousAt.preimage_mem_nhds hU,
      hPairZ.continuousAt.preimage_mem_nhds hUZ, hEq, hHBound] with ε hεY hεZ hε hεH
    have hDiff : ‖(ε, Y ε) - (ε, Z ε)‖ = ‖ε‖ ^ (N + 1) * ‖H ε‖ := by
      change max ‖ε - ε‖ ‖Y ε - Z ε‖ = _
      rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), hε, norm_smul, norm_pow]
    calc
      _ ≤ (K : ℝ) * ‖(ε, Y ε) - (ε, Z ε)‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul _ hεY _ hεZ
      _ = (K : ℝ) * ‖H ε‖ * ‖ε‖ ^ (N + 1) := by rw [hDiff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεH.le K.coe_nonneg) (pow_nonneg (norm_nonneg ε) _)
  have hCompY : AnalyticAt ℂ (fun ε => F (ε, Y ε)) 0 :=
    hF.comp (f := fun ε => (ε, Y ε)) hPairY
  have hCompZ : AnalyticAt ℂ (fun ε => F (ε, Z ε)) 0 :=
    hFZ.comp (f := fun ε => (ε, Z ε)) hPairZ
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (hBound.and (hCompY.eventually_analyticAt.and hCompZ.eventually_analyticAt))
  exact hTaylor N _ _ r _ hr
    (fun ε hε => (hb hε).2.1.differentiableAt.differentiableWithinAt)
    (fun ε hε => (hb hε).2.2.differentiableAt.differentiableWithinAt)
    (fun ε hε => (hb hε).1)

theorem S_6_jet_multivariate_comp_inner_v1
    (hResidue : T_6_jet_trunc_residue) (hCong : T_6_jet_trunc_eq_iff_congruent)
    (hTaylor : T_6_jet_trunc_eq_of_bound) : T_6_jet_multivariate_comp_inner := by
  intro ι _ N F Y Z hY hZ hF hj
  have h0 : Y 0 = Z 0 := by
    funext i
    exact (hResidue N (fun ε => Y ε i)).symm.trans <|
      (congrArg (residue N) (congrFun hj i)).trans (hResidue N (fun ε => Z ε i))
  have hCoord (i : ι) : JetCongruent N (fun ε => Y ε i) (fun ε => Z ε i) :=
    (hCong N _ _ (analyticAt_pi_iff.mp hY i) (analyticAt_pi_iff.mp hZ i)).mp (congrFun hj i)
  unfold JetCongruent at hCoord
  choose Q hQ hEq using hCoord
  let H : ℂ → ι → ℂ := fun ε i => Q i ε
  have hH : AnalyticAt ℂ H 0 := analyticAt_pi_iff.mpr hQ
  have hEqAll : ∀ᶠ ε in 𝓝 (0 : ℂ), Y ε - Z ε = ε ^ (N + 1) • H ε := by
    filter_upwards [Filter.eventually_all.mpr hEq] with ε hε
    exact funext hε
  have hHBound : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖H ε‖ < ‖H 0‖ + 1 :=
    hH.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  exact S_6_jet_multivariate_comp_inner_v1.core hTaylor N F Y Z H hY hZ hF h0 hEqAll hHBound

end ProjectiveTwistorEinsteinGerms.Cards
