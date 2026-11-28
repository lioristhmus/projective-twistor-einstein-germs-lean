module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amp_coeff_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amplitude_metric_entry_germ_eq_of_taylor

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

theorem S_6_3_amplitude_metric_entry_germ_eq_of_taylor_v1.main
    (hc : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic)
    (amplitudeCoeff_spatialTaylorSlice : T_6_3_amp_coeff_spatial_taylor_slice)
    (N : ℕ) {U : Set Point} {r : ℝ} (hU : IsOpen U) (h0 : (0 : Point) ∈ U) (hr : 0 < r)
    (f g : ℂ × Point → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ U))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r ×ˢ U))
    (same : ∀ d : Index →₀ ℕ, jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice f ε)) =
      jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice g ε))) :
    (fun x => jetTrunc N (fun ε => f (ε, x))) =ᶠ[𝓝 (0 : Point)]
      (fun x => jetTrunc N (fun ε => g (ε, x))) := by
  unfold T_6_3_amp_coeff_spatial_taylor_slice at amplitudeCoeff_spatialTaylorSlice
  have sameCoeff (k : Fin (N + 1)) :
      (fun x => ampTaylorCoeff (fun ε => f (ε, x)) k) =ᶠ[𝓝 (0 : Point)]
        (fun x => ampTaylorCoeff (fun ε => g (ε, x)) k) := by
    apply ActualTaylorGerm.spin_eventuallyEq _ _
      ((hc Point U r f hU hr hf).1 k 0 h0) ((hc Point U r g hU hr hg).1 k 0 h0)
    apply MvPowerSeries.ext
    intro d
    have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
    have h := congrArg (fun x => jetCoeff N x k) (same d)
    rw [reads, reads, ite_eq_left hk, ite_eq_left hk,
      amplitudeCoeff_spatialTaylorSlice hU h0 hr k d f hf ((hc Point U r f hU hr hf).1 k 0 h0),
      amplitudeCoeff_spatialTaylorSlice hU h0 hr k d g hg ((hc Point U r g hU hr hg).1 k 0 h0)] at h
    exact h
  filter_upwards [Filter.eventually_all.mpr sameCoeff] with x hx
  apply (basic N).2.2.2.2.2
  intro k hk
  rw [reads, reads, ite_eq_left hk, ite_eq_left hk]
  exact hx ⟨k, Nat.lt_succ_of_le hk⟩

theorem S_6_3_amplitude_metric_entry_germ_eq_of_taylor_v1 (h₁ : T_6_amp_coeff_spatial_deriv)
    (h₂ : T_6_jet_coeff_trunc_formula) (h₃ : T_5_jet_coeff_basic)
    (h₄ : T_6_3_amp_coeff_spatial_taylor_slice) :
    T_6_3_amplitude_metric_entry_germ_eq_of_taylor := by
  unfold T_6_3_amplitude_metric_entry_germ_eq_of_taylor
  exact S_6_3_amplitude_metric_entry_germ_eq_of_taylor_v1.main h₁ h₂ h₃ h₄

end ProjectiveTwistorEinsteinGerms.Cards
