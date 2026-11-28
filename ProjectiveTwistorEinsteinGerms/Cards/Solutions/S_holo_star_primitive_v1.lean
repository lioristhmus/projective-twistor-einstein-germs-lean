module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearODE
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_holo_star_primitive_v1 (hI : T_holo_interval_integral_fderiv)
    (hCD : T_holo_contDiffOn) : T_holo_star_primitive := by
  unfold T_holo_star_primitive
  intro E _ _ _ Ω f hΩ hstar hf
  have hI' := hI
  unfold T_holo_interval_integral_fderiv at hI'
  have hCD' := hCD
  unfold T_holo_contDiffOn at hCD'
  have hcont : ContinuousOn (fun q : (E × ℂ) × ℝ => q.1.2 * f (q.1.1, (q.2 : ℂ) * q.1.2))
      (Ω ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hh : Continuous (fun q : (E × ℂ) × ℝ => (q.1.1, (q.2 : ℂ) * q.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_snd.comp continuous_fst))
    exact (continuous_snd.comp continuous_fst).continuousOn.mul
      (hf.continuousOn.comp hh.continuousOn fun q hq => hstar q.1 hq.1 q.2 hq.2)
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun p : E × ℂ => p.2 * f (p.1, (s : ℂ) * p.2)) Ω := by
    intro s hs
    have hl : Differentiable ℂ (fun p : E × ℂ => (p.1, (s : ℂ) * p.2)) :=
      differentiable_fst.prodMk (differentiable_snd.const_mul _)
    exact differentiable_snd.differentiableOn.mul
      (hf.comp hl.differentiableOn fun p hp => hstar p hp s hs)
  obtain ⟨hD, hfd⟩ := hI' (E × ℂ) Ω (fun p s => p.2 * f (p.1, (s : ℂ) * p.2)) 0 1 hΩ
    zero_le_one hcont hdiff
  refine ⟨hD, ?_⟩
  intro p hp
  -- the slice through `p`
  have hV : IsOpen {σ : ℂ | (p.1, σ) ∈ Ω} :=
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hfsV : DifferentiableOn ℂ (fun σ : ℂ => f (p.1, σ)) {σ : ℂ | (p.1, σ) ∈ Ω} :=
    hf.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn fun _ h => h
  have hfs' : ∀ σ : ℂ, (p.1, σ) ∈ Ω →
      HasDerivAt (fun σ : ℂ => f (p.1, σ)) (deriv (fun σ : ℂ => f (p.1, σ)) σ) σ :=
    fun σ hσ => (hfsV.differentiableAt (hV.mem_nhds hσ)).hasDerivAt
  have hcd : ContinuousOn (deriv (fun σ : ℂ => f (p.1, σ))) {σ : ℂ | (p.1, σ) ∈ Ω} :=
    (hCD' ℂ _ _ hV hfsV 1).continuousOn_deriv_of_isOpen hV (by norm_num)
  have hmem : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (p.1, (s : ℂ) * p.2) ∈ Ω := fun s hs =>
    hstar p hp s (by rwa [Set.uIcc_of_le zero_le_one] at hs)
  -- the integrand, canonical form
  let D : ℝ → ℂ := fun s => f (p.1, (s : ℂ) * p.2) +
    (s : ℂ) * p.2 * deriv (fun σ : ℂ => f (p.1, σ)) ((s : ℂ) * p.2)
  have hline : HasDerivAt (fun τ : ℂ => (p.1, τ)) ((0 : E), (1 : ℂ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      fderiv ℂ (fun y : E × ℂ => y.2 * f (y.1, (s : ℂ) * y.2)) p ((0 : E), (1 : ℂ)) = D s := by
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
    have hΦd := ((hdiff s hsI) p hp).differentiableAt (hΩ.mem_nhds hp)
    have hA := hΦd.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hline rfl
    have hB : HasDerivAt (fun τ : ℂ => τ * f (p.1, (s : ℂ) * τ))
        (1 * f (p.1, (s : ℂ) * p.2) +
          p.2 * (deriv (fun σ : ℂ => f (p.1, σ)) ((s : ℂ) * p.2) * ((s : ℂ) * 1))) p.2 :=
      (hasDerivAt_id' p.2).mul ((hfs' _ (hmem s hs)).comp p.2
        ((hasDerivAt_id' p.2).const_mul (s : ℂ)))
    rw [hA.unique hB]
    simp only [D]
    ring
  -- the fundamental theorem of calculus along the real segment
  have hH : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => ((r : ℂ) * 1) * f (p.1, ((r : ℂ) * 1) * p.2)) (D s) s := by
    intro s hs
    have hσ : HasDerivAt (fun σ : ℂ => σ * f (p.1, σ * p.2))
        (1 * f (p.1, ((s : ℂ) * 1) * p.2) +
          ((s : ℂ) * 1) * (deriv (fun σ : ℂ => f (p.1, σ)) (((s : ℂ) * 1) * p.2) * (1 * p.2)))
        ((s : ℂ) * 1) := by
      have hm : (p.1, ((s : ℂ) * 1) * p.2) ∈ Ω := by rw [mul_one]; exact hmem s hs
      exact (hasDerivAt_id' _).mul (HasDerivAt.comp (h₂ := fun σ : ℂ => f (p.1, σ))
        (h := fun y : ℂ => y * p.2) ((s : ℂ) * 1) (hfs' _ hm)
        ((hasDerivAt_id' ((s : ℂ) * 1)).mul_const p.2))
    have h := AnalyticLinearODE.hasDerivAt_real_complex_line
      (fun σ : ℂ => σ * f (p.1, σ * p.2)) 1 s _ hσ
    convert h using 1
    simp only [D, mul_one, one_mul, one_smul]
    ring
  have hDc : ContinuousOn D (Set.uIcc (0 : ℝ) 1) := by
    have hsm : ContinuousOn (fun s : ℝ => (s : ℂ) * p.2) (Set.uIcc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have h1 : ContinuousOn (fun s : ℝ => f (p.1, (s : ℂ) * p.2)) (Set.uIcc (0 : ℝ) 1) :=
      hfsV.continuousOn.comp hsm fun s hs => hmem s hs
    have h2 : ContinuousOn (fun s : ℝ => deriv (fun σ : ℂ => f (p.1, σ)) ((s : ℂ) * p.2))
        (Set.uIcc (0 : ℝ) 1) := hcd.comp hsm fun s hs => hmem s hs
    exact h1.add (hsm.mul h2)
  have hint : ∫ s in (0 : ℝ)..1,
      fderiv ℂ (fun y : E × ℂ => y.2 * f (y.1, (s : ℂ) * y.2)) p ((0 : E), (1 : ℂ)) = f p := by
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hH hDc.intervalIntegrable]
    simp
  have hG := ((hD p hp).differentiableAt (hΩ.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt_of_eq
    p.2 hline rfl
  rw [hfd p hp _, hint] at hG
  exact hG

end ProjectiveTwistorEinsteinGerms.Cards
