module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_counit_shared_ray_selected_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_density_evaluation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_marked_density_frames_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

private theorem actual_ray_clock_square
    (hLocal : T_5_7_d78_metric_ricci_bridge_v1) (hEval : T_h_5_vertical_density_evaluation_v1)
    {ι : Type} {Λ : ℂ} (C : CalibratedAffineTuple ι) (g : MetricField)
    (hC : IsCalibratedAffineObject Λ C) (hg : CalibratedAffineRecovers C g)
    (i : ι) (z : P9Pt) (s₀ : ℂ) (a b : Bool) (X : ℂ → MPt) (w : ℂ → ℂ × ℂ)
    (σ : MPt → ℂ) (hX : AnalyticAt ℂ X s₀) (hw : AnalyticAt ℂ w s₀) (h0 : X s₀ = 0)
    (hRay : ∀ᶠ s in 𝓝 s₀, AtlasSame C.O C.phi (C.Q (X s) a b (w s)) (i,z) ∧
      h5VerticalDensityEval C g (X s) a b (w s) i = (σ (X s)) ^ 2 • deriv X s) :
    ∀ᶠ s in 𝓝 s₀, σ (X s) ≠ 0 ∧
      σ (X s) ^ 2 * deriv (fun t => C.tau (X t) a b (w t) i) s = 1 := by
  let P := h5IncidencePoint C a b i
  let τ := h5IncidenceClock C a b i
  let γ := fun s => (X s,w s)
  have hNearX : Tendsto X (𝓝 s₀) (𝓝 (0 : MPt)) := by
    simpa only [h0] using hX.continuousAt.tendsto
  have hLocalX := hNearX.eventually (hLocal.2.1 ι C hC.1 hC.2.2.2.2.1)
  have hVertX := hNearX.eventually (hEval Λ C g hC hg)
  have hRayNear := eventually_eventually_nhds.2 hRay
  have hXd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℂ X s :=
    hX.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hwd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℂ w s :=
    hw.eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hLocalX,hVertX,hRay,hRayNear,hXd,hwd] with s hJ hV hY hYnear hXd hwd
  have hγ : HasDerivAt γ (deriv X s, deriv w s) s := hXd.hasDerivAt.prodMk hwd.hasDerivAt
  have hPconst : (P ∘ γ) =ᶠ[𝓝 s] fun _ => z := hYnear.mono fun _ h => h.1.2
  obtain ⟨hP,hτ,_⟩ := hJ a b (w s) i hY.1.1
  have hPD : DifferentiableAt ℂ P (γ s) := (analyticAt_pi_iff.mpr hP).differentiableAt
  have hτD : DifferentiableAt ℂ τ (γ s) := hτ.differentiableAt
  have hPzero : fderiv ℂ P (γ s) (deriv X s,deriv w s) = 0 :=
    (hPD.hasFDerivAt.comp_hasDerivAt s hγ).unique
      ((hasDerivAt_const s z).congr_of_eventuallyEq hPconst)
  obtain ⟨hVne,_,v,hv,_⟩ := hV.1 a b (w s) i hY.1.1
  have hScale := hv.2.2.2 (deriv X s,deriv w s) hPzero
  let d := fderiv ℂ τ (γ s) (deriv X s,deriv w s)
  have hTimeDer := (hτD.hasFDerivAt.comp_hasDerivAt s hγ).deriv
  have hFirst : deriv X s = d • h5VerticalDensityEval C g (X s) a b (w s) i := by
    have hE := congrArg Prod.fst hScale
    change deriv X s = d • v.1 at hE
    exact hE.trans (congrArg (fun v : MPt => d • v) hv.2.2.1)
  have hXne : deriv X s ≠ 0 := by
    intro hz
    apply hVne
    rw [hY.2,hz,smul_zero]
  have hSigmaNe : σ (X s) ≠ 0 := by
    intro hz
    apply hVne
    rw [hY.2,hz,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_smul]
  obtain ⟨l,hl⟩ : ∃ l : Index, deriv X s l ≠ 0 := by
    by_contra! hh
    exact hXne (funext hh)
  have hFirst' : deriv X s = (d * σ (X s) ^ 2) • deriv X s := by
    calc
      deriv X s = d • h5VerticalDensityEval C g (X s) a b (w s) i := hFirst
      _ = d • (σ (X s) ^ 2 • deriv X s) := congrArg (fun v : MPt => d • v) hY.2
      _ = (d * σ (X s) ^ 2) • deriv X s := (mul_smul _ _ _).symm
  have hCoef : 1 * deriv X s l = (d * σ (X s) ^ 2) * deriv X s l := by
    simpa only [one_mul,Pi.smul_apply,smul_eq_mul] using congrArg (fun v : MPt => v l) hFirst'
  refine ⟨hSigmaNe,?_⟩
  change σ (X s) ^ 2 * deriv (τ ∘ γ) s = 1
  rw [hTimeDer,mul_comm]
  exact (mul_right_cancel₀ hl hCoef).symm

theorem S_h_5_counit_shared_ray_selected_root_v1_v1
    (hLocal : T_5_7_d78_metric_ricci_bridge_v1)
    (hEval : T_h_5_vertical_density_evaluation_v1)
    (hMarked : T_h_5_trial_marked_density_frames_v1) :
    T_h_5_counit_shared_ray_selected_root_v1 := by
  intro ι κ Λ C D gS h hC hD hRec hClock heC i j z s₀ a b A B X w σ Q₀ hz hj hX hw hx0
    hσ hσ0 hQ₀ hRay τS σS u
  have hEq := actual_ray_clock_square hLocal hEval C gS hC hRec i z s₀ a b X w σ hX hw hx0 hRay
  have hEq' : (fun s => deriv τS s) =ᶠ[𝓝 s₀] fun s => (σS s)⁻¹ ^ 2 := by
    filter_upwards [hEq] with s ⟨_,hm⟩
    change deriv τS s = (σ (X s))⁻¹ ^ 2
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right hm
  have hσS : AnalyticAt ℂ σS s₀ := hσ.comp hX
  have hσS0 : σS s₀ = 1 := hσ0
  have hτS' : AnalyticAt ℂ (deriv τS) s₀ :=
    ((hσS.inv (by rw [hσS0]; exact one_ne_zero)).pow 2).congr hEq'.symm
  have hτS1 : deriv τS s₀ = 1 := by rw [hEq'.eq_of_nhds,hσS0,inv_one,one_pow]
  have hRateOne : deriv (fun s => C.tau (X s) a b (w s) i) s₀ = 1 := hτS1
  have hτS : AnalyticAt ℂ τS s₀ := by
    let γ := fun s => (X s,w s)
    have hγ : AnalyticAt ℂ γ s₀ := hX.prod hw
    have hJ := (hLocal.2.1 ι C hC.1 hC.2.2.2.2.1).self_of_nhds a b (w s₀) i
    have hAt : AtlasInChart C.O (C.Q (X s₀) a b (w s₀)) i := hRay.self_of_nhds.1.1
    rw [hx0] at hAt
    have ht₀ : AnalyticAt ℂ (h5IncidenceClock C a b i) (0,w s₀) := (hJ hAt).2.1
    have ht : AnalyticAt ℂ (h5IncidenceClock C a b i) (γ s₀) := by
      change AnalyticAt ℂ (h5IncidenceClock C a b i) (X s₀,w s₀)
      rwa [hx0]
    exact ht.comp hγ
  obtain ⟨Q,hQ0,_,hQ,hQan⟩ := hClock.2 i j z s₀ X a b A B w Q₀ hz hj hX.continuousAt hx0
    (hRay.mono fun _ h => h.1) hQ₀
  have hQa : AnalyticAt ℂ Q s₀ := by
    obtain ⟨h1,h2⟩ := hQan hτS
    change AnalyticAt ℂ (fun t => ((Q t).1,(Q t).2)) s₀
    exact h1.prod h2
  have hRayQ := (hRay.mono fun _ h => h.1).and hQ
  have hComp := hClock.1 i j z s₀ X a b A B w Q hz hj hX.continuousAt hx0 hRayQ
  obtain ⟨hr,hB,σ₁,σ₂,hσ₁,hσ₂,hσ₁0,hσ₂0,hRoots,hUni₁,hUni₂⟩ :=
    hMarked.2 Λ C D h hC hD hClock.1 i j z s₀ X a b A B w Q hz hj
      hX.continuousAt hx0 hRayQ hτS' (by rw [hτS1]; exact one_ne_zero)
  have hβC : C.beta0 = 1 := by simpa only [heC,one_pow,mul_one] using hC.2.2.2.2.2.2.2.1
  have hσSsq : ∀ᶠ s in 𝓝 s₀, σS s ^ 2 = (deriv τS s)⁻¹ := by
    filter_upwards [hEq'] with s hs
    rw [hs,← inv_pow,inv_inv]
  have hSame₁ : σS =ᶠ[𝓝 s₀] σ₁ :=
    hUni₁ σS hσS.continuousAt (hσS0.trans heC.symm) (by simpa only [hβC,hRateOne,div_one,one_mul] using hσSsq)
  let σD := fun s => D.e0 * σS s
  have hSame₂ : σD =ᶠ[𝓝 s₀] σ₂ := by
    filter_upwards [hRoots,hSame₁] with s hR hS
    simpa only [σD,hS,heC,div_one] using hR.2.2.2.2.symm
  refine ⟨Q,hQ0,hQa,hQ,hComp.1,hτS1,?_,?_,hComp.2.1,?_,?_,?_,?_,?_⟩
  · simpa only [hRateOne,mul_one] using hr
  · simpa only [heC,div_one,hβC,hRateOne,mul_one] using hB
  · exact analyticAt_const.fun_mul hσS
  · simp only [hσS0,mul_one]
  · filter_upwards [hRoots,hSame₁,hSame₂,hσSsq] with s hR h1 h2 hSq
    refine ⟨h1.symm ▸ hR.1,?_,hSq,?_⟩
    · change σD s ≠ 0
      rw [h2]
      exact hR.2.1
    · change D.beta0 / deriv (fun t => D.tau (h.base (X t)) A B (Q t) j) s₀ * σD s ^ 2 = _
      rw [h2]
      exact hR.2.2.2.1
  · intro f hf hf0 hSq
    exact (hUni₁ f hf hf0 (by simpa only [hβC,hRateOne,div_one,one_mul] using hSq)).trans hSame₁.symm
  · intro f hf hf0 hSq
    exact (hUni₂ f hf hf0 hSq).trans hSame₂.symm

end ProjectiveTwistorEinsteinGerms.Cards
end
