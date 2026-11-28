module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_cauchy_slope_jets_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_slope_outer_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_slope_outer_jets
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

private theorem to7JetOfCoeffs (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ k ≤ N, ampTaylorCoeff f k = ampTaylorCoeff g k) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private theorem to7JetCongrGerm (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc N f = jetTrunc N g := by
  apply to7JetOfCoeffs N
  intro k _
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

/-- The jets of the slope of the Cauchy state agree near `z₀` (abstract form). The outer
functions are `to7SlopeOuter` with the density `σ`, the graph slice `f z` at the angle of `z` and
the auxiliary metric `A`; `s z` is the ray start and `c z` the stored slope at `z`. -/
private theorem to7_cauchySlopeJets_abstract (to7SlopeOuter_analyticAt : T_6_3_to7_slope_outer_analytic_at) (to7SlopeOuter_jets : T_6_jet_trunc_ring_hom → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_3_to7_slope_outer_jets) (comp : T_6_jet_multivariate_comp_congruent)
    (ring : T_6_jet_trunc_ring_hom) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula)
    {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) {Z : Type} [TopologicalSpace Z] {z₀ : Z}
    {U : Set (ι → ℂ)} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {σF σB : ℂ × (ι → ℂ) → ℂ} {fF fB : Z → ℂ × (ι → ℂ) → ℂ}
    {AF AB : ℂ × (ι → ℂ) → Matrix ι ι ℂ} {sF sB : Z → ℂ → ι → ℂ} {cF cB : Z → ℂ → ℂ}
    (aσF : AnalyticOnNhd ℂ σF (ball (0 : ℂ) r ×ˢ U))
    (aσB : AnalyticOnNhd ℂ σB (ball (0 : ℂ) r ×ˢ U))
    (aAF : ∀ a b, AnalyticOnNhd ℂ (fun p => AF p a b) (ball (0 : ℂ) r ×ˢ U))
    (aAB : ∀ a b, AnalyticOnNhd ℂ (fun p => AB p a b) (ball (0 : ℂ) r ×ˢ U))
    (dF : ∀ y ∈ U, (AF (0, y)).det ≠ 0) (dB : ∀ y ∈ U, (AB (0, y)).det ≠ 0)
    (jσ : ∀ y ∈ U, jetTrunc N (fun ε => σF (ε, y)) = jetTrunc N (fun ε => σB (ε, y)))
    (jA : ∀ y ∈ U, ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b))
    (hf : ∀ᶠ z in 𝓝 z₀, AnalyticOnNhd ℂ (fF z) (ball (0 : ℂ) r ×ˢ U) ∧
      AnalyticOnNhd ℂ (fB z) (ball (0 : ℂ) r ×ˢ U) ∧
      ∀ y ∈ U, jetTrunc N (fun ε => fF z (ε, y)) = jetTrunc N (fun ε => fB z (ε, y)))
    (hs : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ (sF z) 0 ∧ AnalyticAt ℂ (sB z) 0 ∧ sF z 0 ∈ U ∧
      jetTruncVec N (sF z) = jetTruncVec N (sB z))
    (hc : ∀ᶠ z in 𝓝 z₀,
      (∀ᶠ ε in 𝓝 (0 : ℂ), cF z ε = to7SlopeOuter σF (fF z) AF (ε, sF z ε)) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), cB z ε = to7SlopeOuter σB (fB z) AB (ε, sB z ε)) :
    ∀ᶠ z in 𝓝 z₀, jetTrunc N (cF z) = jetTrunc N (cB z) := by
  filter_upwards [hf, hs, hc] with z hfz hsz hcz
  obtain ⟨afF, afB, jf⟩ := hfz
  obtain ⟨asF, asB, hsU, js⟩ := hsz
  obtain ⟨eF, eB⟩ := hcz
  have mem : ((0 : ℂ), sF z 0) ∈ ball (0 : ℂ) r ×ˢ U := ⟨mem_ball_self hr, hsU⟩
  have hFan : AnalyticAt ℂ (to7SlopeOuter σF (fF z) AF) ((0 : ℂ), sF z 0) :=
    to7SlopeOuter_analyticAt (aσF _ mem) (afF _ mem) (fun a b => aAF a b _ mem) (dF _ hsU)
  have hGan : AnalyticAt ℂ (to7SlopeOuter σB (fB z) AB) ((0 : ℂ), sF z 0) :=
    to7SlopeOuter_analyticAt (aσB _ mem) (afB _ mem) (fun a b => aAB a b _ mem) (dB _ hsU)
  have hjets : ∀ᶠ y in 𝓝 (sF z 0), jetTrunc N (fun ε => to7SlopeOuter σF (fF z) AF (ε, y)) =
      jetTrunc N (fun ε => to7SlopeOuter σB (fB z) AB (ε, y)) := by
    filter_upwards [hU.mem_nhds hsU] with y hy
    exact to7SlopeOuter_jets ring commute reads N hU hr aσF aσB afF afB aAF aAB jσ jf jA hy
      (dF y hy) (dB y hy)
  have key := comp ι N (to7SlopeOuter σF (fF z) AF) (to7SlopeOuter σB (fB z) AB) (sF z) (sB z)
    asF asB hFan hGan hjets js
  exact (to7JetCongrGerm N (f := cF z)
    (g := fun ε => to7SlopeOuter σF (fF z) AF (ε, sF z ε)) eF).trans
    (key.trans (to7JetCongrGerm N (f := cB z)
      (g := fun ε => to7SlopeOuter σB (fB z) AB (ε, sB z ε)) eB).symm)

/-- The card `T_6_3_to7_cauchy_slope_jets_abstract`. -/
theorem S_6_3_to7_cauchy_slope_jets_abstract_v1
    (h1 : T_6_3_to7_slope_outer_analytic_at)
    (h2 : T_6_3_to7_slope_outer_jets)
    (h3 : T_6_jet_multivariate_comp_congruent)
    (h4 : T_6_jet_trunc_ring_hom)
    (h5 : T_6_amp_coeff_spatial_deriv)
    (h6 : T_6_jet_coeff_trunc_formula) :
    T_6_3_to7_cauchy_slope_jets_abstract := by
  unfold T_6_3_to7_cauchy_slope_jets_abstract
  intro ι x_6 x_7 N Z x_10 z₀ U hU r hr σF σB fF fB AF AB sF sB cF cB aσF aσB aAF aAB dF dB jσ jA hf hs hc
  exact @to7_cauchySlopeJets_abstract h1 (fun _ _ _ => h2) h3 h4 h5 h6 ι x_6 x_7 N Z x_10 z₀ U hU r hr σF σB fF fB AF AB sF sB cF cB aσF aσB aAF aAB dF dB jσ jA hf hs hc

end ProjectiveTwistorEinsteinGerms.Cards
