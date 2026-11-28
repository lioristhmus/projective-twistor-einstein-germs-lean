module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_cauchy_slope_jets_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_cauchy_slope_jets_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Metric

open scoped Topology

private theorem to8_cauchySlopeJets_local (to7_cauchySlopeJets_abstract : T_6_jet_multivariate_comp_congruent → T_6_jet_trunc_ring_hom → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_3_to7_cauchy_slope_jets_abstract) (comp : T_6_jet_multivariate_comp_congruent)
    (ring : T_6_jet_trunc_ring_hom) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula)
    {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) {Z : Type} [TopologicalSpace Z] {z₀ : Z}
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {σF σB : ℂ × (ι → ℂ) → ℂ} {GF GB : ℂ × ((ι → ℂ) × K) → ℂ}
    {AF AB : ℂ × (ι → ℂ) → Matrix ι ι ℂ} {θ : Z → K} {θ₀ : K}
    {sF sB : Z → ℂ → ι → ℂ} {cF cB : Z → ℂ → ℂ}
    (aσF : AnalyticAt ℂ σF ((0 : ℂ), (0 : ι → ℂ)))
    (aσB : AnalyticAt ℂ σB ((0 : ℂ), (0 : ι → ℂ)))
    (aAF : ∀ a b, AnalyticAt ℂ (fun p => AF p a b) ((0 : ℂ), (0 : ι → ℂ)))
    (aAB : ∀ a b, AnalyticAt ℂ (fun p => AB p a b) ((0 : ℂ), (0 : ι → ℂ)))
    (aGF : AnalyticAt ℂ GF ((0 : ℂ), ((0 : ι → ℂ), θ₀)))
    (aGB : AnalyticAt ℂ GB ((0 : ℂ), ((0 : ι → ℂ), θ₀)))
    (dF : ∀ᶠ y in 𝓝 (0 : ι → ℂ), (AF (0, y)).det ≠ 0)
    (dB : ∀ᶠ y in 𝓝 (0 : ι → ℂ), (AB (0, y)).det ≠ 0)
    (jσ : ∀ᶠ y in 𝓝 (0 : ι → ℂ),
      jetTrunc N (fun ε => σF (ε, y)) = jetTrunc N (fun ε => σB (ε, y)))
    (jA : ∀ᶠ y in 𝓝 (0 : ι → ℂ), ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b))
    (jG : ∀ᶠ w in 𝓝 ((0 : ι → ℂ), θ₀),
      jetTrunc N (fun ε => GF (ε, w)) = jetTrunc N (fun ε => GB (ε, w)))
    (hθ : Tendsto θ (𝓝 z₀) (𝓝 θ₀))
    (hs : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ (sF z) 0 ∧ AnalyticAt ℂ (sB z) 0 ∧
      jetTruncVec N (sF z) = jetTruncVec N (sB z))
    (hs0 : Tendsto (fun z => sF z 0) (𝓝 z₀) (𝓝 0))
    (hc : ∀ᶠ z in 𝓝 z₀,
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        cF z ε = to7SlopeOuter σF (fun p => GF (p.1, (p.2, θ z))) AF (ε, sF z ε)) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ),
        cB z ε = to7SlopeOuter σB (fun p => GB (p.1, (p.2, θ z))) AB (ε, sB z ε)) :
    ∀ᶠ z in 𝓝 z₀, jetTrunc N (cF z) = jetTrunc N (cB z) := by
  have hsnd : Tendsto (fun u : ℂ × (ι → ℂ) => u.2) (𝓝 ((0 : ℂ), (0 : ι → ℂ))) (𝓝 0) :=
    continuous_snd.tendsto _
  have H1 : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : ι → ℂ)),
      (AnalyticAt ℂ σF u ∧ AnalyticAt ℂ σB u) ∧
      (∀ a b, AnalyticAt ℂ (fun p => AF p a b) u ∧ AnalyticAt ℂ (fun p => AB p a b) u) ∧
      ((AF (0, u.2)).det ≠ 0 ∧ (AB (0, u.2)).det ≠ 0) ∧
      (jetTrunc N (fun ε => σF (ε, u.2)) = jetTrunc N (fun ε => σB (ε, u.2)) ∧
        ∀ a b, jetTrunc N (fun ε => AF (ε, u.2) a b) = jetTrunc N (fun ε => AB (ε, u.2) a b)) := by
    refine (aσF.eventually_analyticAt.and aσB.eventually_analyticAt).and
      ((Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
        (aAF a b).eventually_analyticAt.and (aAB a b).eventually_analyticAt).and
      ((hsnd.eventually (dF.and dB)).and (hsnd.eventually (jσ.and jA))))
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.mp H1
  have hsnd2 : Tendsto (fun w : ℂ × ((ι → ℂ) × K) => w.2)
      (𝓝 ((0 : ℂ), ((0 : ι → ℂ), θ₀))) (𝓝 ((0 : ι → ℂ), θ₀)) := continuous_snd.tendsto _
  have H2 : ∀ᶠ w in 𝓝 ((0 : ℂ), ((0 : ι → ℂ), θ₀)),
      AnalyticAt ℂ GF w ∧ AnalyticAt ℂ GB w ∧
        jetTrunc N (fun ε => GF (ε, w.2)) = jetTrunc N (fun ε => GB (ε, w.2)) :=
    aGF.eventually_analyticAt.and (aGB.eventually_analyticAt.and (hsnd2.eventually jG))
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.mp H2
  set r := min ρ₁ ρ₂
  have hr : 0 < r := lt_min hρ₁ hρ₂
  have hr₁ : r ≤ ρ₁ := min_le_left _ _
  have hr₂ : r ≤ ρ₂ := min_le_right _ _
  have box₁ : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ι → ℂ) r, p ∈ ball ((0 : ℂ), (0 : ι → ℂ)) ρ₁ := by
    intro p hp
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball hr₁ hp.1, ball_subset_ball hr₁ hp.2⟩
  have mem₂ : ∀ (ε : ℂ) (y : ι → ℂ) (t : K), ε ∈ ball (0 : ℂ) r → y ∈ ball (0 : ι → ℂ) r →
      t ∈ ball θ₀ r → (ε, (y, t)) ∈ ball ((0 : ℂ), ((0 : ι → ℂ), θ₀)) ρ₂ := by
    intro ε y t hε hy ht
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨ball_subset_ball hr₂ hε, ball_subset_ball hr₂ hy, ball_subset_ball hr₂ ht⟩
  have y0 : ∀ y ∈ ball (0 : ι → ℂ) r, ((0 : ℂ), y) ∈ ball ((0 : ℂ), (0 : ι → ℂ)) ρ₁ :=
    fun y hy => box₁ _ ⟨mem_ball_self hr, hy⟩
  have hf : ∀ᶠ z in 𝓝 z₀,
      AnalyticOnNhd ℂ (fun p : ℂ × (ι → ℂ) => GF (p.1, (p.2, θ z)))
        (ball (0 : ℂ) r ×ˢ ball (0 : ι → ℂ) r) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × (ι → ℂ) => GB (p.1, (p.2, θ z)))
        (ball (0 : ℂ) r ×ˢ ball (0 : ι → ℂ) r) ∧
      ∀ y ∈ ball (0 : ι → ℂ) r, jetTrunc N (fun ε => GF (ε, (y, θ z))) =
        jetTrunc N (fun ε => GB (ε, (y, θ z))) := by
    filter_upwards [hθ.eventually (ball_mem_nhds θ₀ hr)] with z hz
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun y hy => ?_⟩
    · exact AnalyticAt.comp (g := GF) (f := fun p : ℂ × (ι → ℂ) => (p.1, (p.2, θ z)))
        (hb₂ _ (mem₂ p.1 p.2 (θ z) hp.1 hp.2 hz)).1
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    · exact AnalyticAt.comp (g := GB) (f := fun p : ℂ × (ι → ℂ) => (p.1, (p.2, θ z)))
        (hb₂ _ (mem₂ p.1 p.2 (θ z) hp.1 hp.2 hz)).2.1
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    · exact (hb₂ _ (mem₂ 0 y (θ z) (mem_ball_self hr) hy hz)).2.2
  have hs' : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ (sF z) 0 ∧ AnalyticAt ℂ (sB z) 0 ∧
      sF z 0 ∈ ball (0 : ι → ℂ) r ∧ jetTruncVec N (sF z) = jetTruncVec N (sB z) := by
    filter_upwards [hs, hs0.eventually (ball_mem_nhds 0 hr)] with z h1 h2
    exact ⟨h1.1, h1.2.1, h2, h1.2.2⟩
  exact to7_cauchySlopeJets_abstract comp ring commute reads N isOpen_ball hr
    (fun p hp => (hb₁ p (box₁ p hp)).1.1) (fun p hp => (hb₁ p (box₁ p hp)).1.2)
    (fun a b p hp => ((hb₁ p (box₁ p hp)).2.1 a b).1)
    (fun a b p hp => ((hb₁ p (box₁ p hp)).2.1 a b).2)
    (fun y hy => (hb₁ _ (y0 y hy)).2.2.1.1) (fun y hy => (hb₁ _ (y0 y hy)).2.2.1.2)
    (fun y hy => (hb₁ _ (y0 y hy)).2.2.2.1) (fun y hy => (hb₁ _ (y0 y hy)).2.2.2.2)
    hf hs' hc

/-- The card `T_6_3_to8_cauchy_slope_jets_local`. -/
theorem S_6_3_to8_cauchy_slope_jets_local_v1
    (h1 : T_6_3_to7_cauchy_slope_jets_abstract)
    (h2 : T_6_jet_multivariate_comp_congruent)
    (h3 : T_6_jet_trunc_ring_hom)
    (h4 : T_6_amp_coeff_spatial_deriv)
    (h5 : T_6_jet_coeff_trunc_formula) :
    T_6_3_to8_cauchy_slope_jets_local := by
  unfold T_6_3_to8_cauchy_slope_jets_local
  intro ι x_6 x_7 N Z x_10 z₀ K x_13 x_14 σF σB GF GB AF AB θ θ₀ sF sB cF cB aσF aσB aAF aAB aGF aGB dF dB jσ jA jG hθ hs hs0 hc
  exact @to8_cauchySlopeJets_local (fun _ _ _ _ => h1) h2 h3 h4 h5 ι x_6 x_7 N Z x_10 z₀ K x_13 x_14 σF σB GF GB AF AB θ θ₀ sF sB cF cB aσF aσB aAF aAB aGF aGB dF dB jσ jA jG hθ hs hs0 hc

end ProjectiveTwistorEinsteinGerms.Cards
