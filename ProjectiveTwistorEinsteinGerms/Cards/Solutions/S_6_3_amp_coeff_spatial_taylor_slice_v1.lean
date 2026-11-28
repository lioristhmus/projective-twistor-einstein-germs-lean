module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amp_coeff_coordinate_partial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amp_coeff_spatial_taylor_slice

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology

theorem S_6_3_amp_coeff_spatial_taylor_slice_v1.amplitudeCoeff_congr_germ (k : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : ampTaylorCoeff f k = ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

theorem S_6_3_amp_coeff_spatial_taylor_slice_v1.analyticAt_spatial_slice {f : ℂ × Point → ℂ} {ε : ℂ} {x : Point}
    (h : AnalyticAt ℂ f (ε, x)) : AnalyticAt ℂ (fun y => f (ε, y)) x := by
  have hline : AnalyticAt ℂ (fun y : Point => (ε, y)) x :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp_of_eq (g := f) (f := fun y => (ε, y)) h hline rfl

theorem S_6_3_amp_coeff_spatial_taylor_slice_v1.spatialTaylorSlice_at_analytic {f : ℂ × Point → ℂ} {ε : ℂ}
    (h : AnalyticAt ℂ (fun x => f (ε, x)) 0) :
    spatialTaylorSlice f ε = ActualSpinTaylor.taylor (fun x => f (ε, x)) h := by
  simp only [spatialTaylorSlice, dite_eq_left h]

theorem S_6_3_amp_coeff_spatial_taylor_slice_v1.amplitudeCoeff_mul_fixed (f : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    ampTaylorCoeff (fun ε => f ε * c) k = ampTaylorCoeff f k * c := by
  unfold ampTaylorCoeff
  rw [iteratedDeriv_mul_const_field]
  simp only [smul_eq_mul, mul_assoc]

/-- The statement, with the analyticity proof supplied by `T_6_amp_coeff_spatial_deriv`. -/
theorem S_6_3_amp_coeff_spatial_taylor_slice_v1.main (hc : T_6_amp_coeff_spatial_deriv)
    (amplitudeCoeff_coordinatePartial : T_6_3_amp_coeff_coordinate_partial)
    {U : Set Point} {r : ℝ} (hU : IsOpen U) (h0 : (0 : Point) ∈ U) (hr : 0 < r)
    (k : ℕ) (d : Index →₀ ℕ) (f : ℂ × Point → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ U)) :
    ampTaylorCoeff (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice f ε)) k =
      MvPowerSeries.coeff d (ActualSpinTaylor.taylor
        (fun x => ampTaylorCoeff (fun ε => f (ε, x)) k)
        ((hc Point U r f hU hr hf).1 k 0 h0)) := by
  unfold T_6_3_amp_coeff_coordinate_partial at amplitudeCoeff_coordinatePartial
  have aux : ∀ (n : ℕ) (a : Index →₀ ℕ), a.degree = n →
      ∀ (F : ℂ × Point → ℂ) (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U)),
        ampTaylorCoeff (fun ε => MvPowerSeries.coeff a (spatialTaylorSlice F ε)) k =
          MvPowerSeries.coeff a (ActualSpinTaylor.taylor
            (fun x => ampTaylorCoeff (fun ε => F (ε, x)) k)
            ((hc Point U r F hU hr hF).1 k 0 h0)) := by
    intro n
    induction n with
    | zero =>
      intro a ha F hF
      obtain rfl := (Finsupp.degree_eq_zero_iff a).mp ha
      calc
        _ = ampTaylorCoeff (fun ε => F (ε, 0)) k := by
          apply amplitudeCoeff_congr_germ k
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε hε
          rw [spatialTaylorSlice_at_analytic (analyticAt_spatial_slice (hF (ε, 0) ⟨hε, h0⟩)),
            MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ActualSpinTaylor.taylor_value]
        _ = _ := by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ActualSpinTaylor.taylor_value]
    | succ n ih =>
      intro a ha F hF
      have aNonzero : a ≠ 0 := by
        intro eq
        subst a
        simp at ha
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! h
        exact aNonzero (Finsupp.ext fun i => by simpa using h i)
      let b := a - Finsupp.single i 1
      have hb : b + Finsupp.single i 1 = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      have hdeg : b.degree = n := by
        have he := congrArg (fun c : Index →₀ ℕ => c.degree) hb
        change (b + Finsupp.single i 1).degree = a.degree at he
        rw [map_add, Finsupp.degree_single, ha] at he
        exact Nat.add_right_cancel he
      let spatialDerivative := coordinatePartial i F
      have hPartial : AnalyticOnNhd ℂ spatialDerivative (Metric.ball (0 : ℂ) r ×ˢ U) :=
        fun z hz => analyticAt_coordinatePartial (hF z hz) i
      let A := fun x => ampTaylorCoeff (fun ε => F (ε, x)) k
      let B := fun x => ampTaylorCoeff (fun ε => spatialDerivative (ε, x)) k
      have hA := (hc Point U r F hU hr hF).1 k 0 h0
      have hB := (hc Point U r spatialDerivative hU hr hPartial).1 k 0 h0
      have hDeriv : coordPartial i A =ᶠ[𝓝 (0 : Point)] B := by
        filter_upwards [hU.mem_nhds h0] with x hx
        exact amplitudeCoeff_coordinatePartial F hU hr hF k i hx
      have formalShift : MvPowerSeries.coeff b (ActualSpinTaylor.taylor B hB) =
          MvPowerSeries.coeff a (ActualSpinTaylor.taylor A hA) * ((b i : ℂ) + 1) := by
        rw [← ActualSpinTaylor.taylor_germ_eq (coordPartial i A) B
          (ActualSpinTaylor.analytic_coordPartial A hA i) hB hDeriv,
          ActualSpinTaylor.taylor_coordPartial A hA i, MvPowerSeries.coeff_pderiv, hb]
      have sliceShift : (fun ε => MvPowerSeries.coeff b (spatialTaylorSlice spatialDerivative ε)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => MvPowerSeries.coeff a (spatialTaylorSlice F ε) * ((b i : ℂ) + 1) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε hε
        have hSlice := analyticAt_spatial_slice (hF (ε, 0) ⟨hε, h0⟩)
        rw [spatialTaylorSlice_at_analytic (analyticAt_spatial_slice (hPartial (ε, 0) ⟨hε, h0⟩)),
          spatialTaylorSlice_at_analytic hSlice]
        change MvPowerSeries.coeff b
          (ActualSpinTaylor.taylor (coordPartial i (fun y => F (ε, y))) _) = _
        rw [ActualSpinTaylor.taylor_coordPartial _ hSlice i, MvPowerSeries.coeff_pderiv, hb]
      have hShift := amplitudeCoeff_congr_germ k sliceShift
      rw [amplitudeCoeff_mul_fixed] at hShift
      have hc₀ : (b i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b i)
      exact mul_right_cancel₀ hc₀ (hShift.symm.trans ((ih b hdeg spatialDerivative hPartial).trans formalShift))
  exact aux d.degree d rfl f hf

/-- The card form follows from the explicit form for every analyticity proof (proof irrelevance). -/
theorem S_6_3_amp_coeff_spatial_taylor_slice_v1 (h₁ : T_6_amp_coeff_spatial_deriv)
    (h₂ : T_6_3_amp_coeff_coordinate_partial) : T_6_3_amp_coeff_spatial_taylor_slice := by
  unfold T_6_3_amp_coeff_spatial_taylor_slice
  exact fun hU h0 hr k d f hf _ => S_6_3_amp_coeff_spatial_taylor_slice_v1.main h₁ h₂ hU h0 hr k d f hf

/-- Conversely, the card form gives back the explicit form (instantiate `hA`). -/
theorem S_6_3_amp_coeff_spatial_taylor_slice_v1.draft_form (hc : T_6_amp_coeff_spatial_deriv)
    (h : T_6_3_amp_coeff_spatial_taylor_slice)
    {U : Set Point} {r : ℝ} (hU : IsOpen U) (h0 : (0 : Point) ∈ U) (hr : 0 < r)
    (k : ℕ) (d : Index →₀ ℕ) (f : ℂ × Point → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ U)) :
    ampTaylorCoeff (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice f ε)) k =
      MvPowerSeries.coeff d (ActualSpinTaylor.taylor
        (fun x => ampTaylorCoeff (fun ε => f (ε, x)) k)
        ((hc Point U r f hU hr hf).1 k 0 h0)) := by
  unfold T_6_3_amp_coeff_spatial_taylor_slice at h
  exact h hU h0 hr k d f hf ((hc Point U r f hU hr hf).1 k 0 h0)

end ProjectiveTwistorEinsteinGerms.Cards
