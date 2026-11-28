module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_cartan_realization_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_general_germ_converse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- B1: chart pieces are monotone in the radii. -/
theorem S_2_4_metric_level_v1.chart_mono {δ ρ δ' ρ' : ℝ} (hδ : δ ≤ δ') (hρ : ρ ≤ ρ') :
    cechChartDomain δ ρ ⊆ cechChartDomain δ' ρ' := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  exact ⟨lt_of_lt_of_le h1 hδ, lt_of_lt_of_le h2 hρ⟩

/-- B1: overlaps are monotone in the radii. -/
theorem S_2_4_metric_level_v1.overlap_mono {δ ρ δ' ρ' : ℝ} (hδ : δ ≤ δ') (hρ : ρ ≤ ρ') :
    cechOverlapDomain δ ρ ⊆ cechOverlapDomain δ' ρ' := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨S_2_4_metric_level_v1.chart_mono hδ hρ h1, h2,
    S_2_4_metric_level_v1.chart_mono hδ hρ h3⟩

/-- B1: a representative restricts to a smaller standard neighborhood. -/
theorem S_2_4_metric_level_v1.rep_mono {δ ρ δ' ρ' : ℝ} {F : CechPt → ℂ}
    (hF : IsCechRep δ ρ F) (h0 : 0 < δ') (h1 : 1 < ρ') (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) :
    IsCechRep δ' ρ' F := by
  obtain ⟨-, -, hd⟩ := hF
  exact ⟨h0, h1, hd.mono (S_2_4_metric_level_v1.overlap_mono hδ hρ)⟩

/-- B2 + B3: if the same series sums to `G` and to `F - cechDiff m aN aS`, then `G` and `F`
are cohomologous, on the common neighborhood `(δ, ρ)`. -/
theorem S_2_4_metric_level_v1.cohom_of_hasSum (m : ℤ) {δ ρ δ' ρ' δ₁ ρ₁ δE ρE : ℝ}
    {F G aN aS : CechPt → ℂ} (f : ℕ → CechPt → ℂ)
    (hδ : 0 < δ) (hρ : 1 < ρ) (hδ' : δ ≤ δ') (hρ' : ρ ≤ ρ') (hδ₁ : δ ≤ δ₁) (hρ₁ : ρ ≤ ρ₁)
    (hδE : δ ≤ δE) (hρE : ρ ≤ ρE)
    (hN : DifferentiableOn ℂ aN (cechChartDomain δ' ρ'))
    (hS : DifferentiableOn ℂ aS (cechChartDomain δ' ρ'))
    (hF : ∀ p ∈ cechOverlapDomain δ' ρ', HasSum (fun n => f n p) (F p - cechDiff m aN aS p))
    (hG : ∀ p ∈ cechOverlapDomain δ ρ, HasSum (fun n => f n p) (G p)) :
    CechCohomologous m δE ρE G δ₁ ρ₁ F := by
  refine ⟨δ, ρ, hδ, hρ, hδE, hδ₁, hρE, hρ₁, ?_⟩
  refine ⟨-aN, -aS, (hN.mono (S_2_4_metric_level_v1.chart_mono hδ' hρ')).neg,
    (hS.mono (S_2_4_metric_level_v1.chart_mono hδ' hρ')).neg, ?_⟩
  intro p hp
  have h := (hG p hp).unique (hF p (S_2_4_metric_level_v1.overlap_mono hδ' hρ' hp))
  simp only [cechDiff, Pi.neg_apply] at h ⊢
  rw [h]
  ring

theorem S_2_4_metric_level_v1 (hR : T_3_1_residue_correspondence)
    (hP : T_4_1_cartan_realization_einstein_germ) (hC : T_4_1_general_germ_converse)
    (hI : T_4_1_record_fixed_mark_invariant) : T_2_4_metric_level := by
  unfold T_3_1_residue_correspondence at hR
  unfold T_4_1_cartan_realization_einstein_germ at hP
  unfold T_4_1_general_germ_converse at hC
  unfold T_4_1_record_fixed_mark_invariant at hI
  obtain ⟨⟨R1, R2, R3⟩, ⟨R1m, R2m, R3m⟩⟩ := hR
  obtain ⟨P1, -, P3⟩ := hP
  unfold T_2_4_metric_level
  intro Λ
  refine ⟨?_, ?_, ?_, hI Λ⟩
  · -- (1) realization
    intro a ha
    obtain ⟨⟨δ₁, ρ₁, F₁⟩, ⟨δ₂, ρ₂, F₂⟩⟩ := a
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨Up, hUp, δp, ρp, hδp, hρp, hδp1, hρp1, aNp, aSp, hNp, hSp, hsp⟩ := R1 δ₁ ρ₁ F₁ h1
    obtain ⟨Um, hUm, δm, ρm, hδm, hρm, hδm1, hρm1, aNm, aSm, hNm, hSm, hsm⟩ := R1m δ₂ ρ₂ F₂ h2
    obtain ⟨g, -, hg, -, -, hgp, hgm⟩ := P1 Up Um Λ hUp hUm
    obtain ⟨δE, ρE, hrepE, hsumE⟩ := R3 Up hUp
    obtain ⟨δF, ρF, hrepF, hsumF⟩ := R3m Um hUm
    have hE := hrepE
    have hF := hrepF
    obtain ⟨hδE, hρE, -⟩ := hE
    obtain ⟨hδF, hρF, -⟩ := hF
    obtain ⟨δ, hδ0, hδp', hδm', hδE', hδF'⟩ :
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δp ∧ δ ≤ δm ∧ δ ≤ δE ∧ δ ≤ δF :=
      ⟨min (min δp δm) (min δE δF), lt_min (lt_min hδp hδm) (lt_min hδE hδF),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨ρ, hρ1, hρp', hρm', hρE', hρF'⟩ :
        ∃ ρ : ℝ, 1 < ρ ∧ ρ ≤ ρp ∧ ρ ≤ ρm ∧ ρ ≤ ρE ∧ ρ ≤ ρF :=
      ⟨min (min ρp ρm) (min ρE ρF), lt_min (lt_min hρp hρm) (lt_min hρE hρF),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨g, hg, ?_, ?_, δ, ρ, ?_, ?_⟩
    · rw [hgp]
      exact hUp
    · rw [hgm]
      exact hUm
    · simp only [germInput, hgp, hgm]
      exact And.intro (S_2_4_metric_level_v1.rep_mono hrepE hδ0 hρ1 hδE' hρE')
        (S_2_4_metric_level_v1.rep_mono hrepF hδ0 hρ1 hδF' hρF')
    · simp only [germInput, hgp, hgm]
      exact And.intro
        (S_2_4_metric_level_v1.cohom_of_hasSum 2 (cechNormalTerm 2 (residuePlusArray Up))
          hδ0 hρ1 hδp' hρp' (hδp'.trans hδp1) (hρp'.trans hρp1) le_rfl le_rfl hNp hSp hsp
          (fun p hp => hsumE p (S_2_4_metric_level_v1.overlap_mono hδE' hρE' hp)))
        (S_2_4_metric_level_v1.cohom_of_hasSum (-6) (cechNormalTerm (-6) (residueMinusArray Um))
          hδ0 hρ1 hδm' hρm' (hδm'.trans hδm1) (hρm'.trans hρm1) le_rfl le_rfl hNm hSm hsm
          (fun p hp => hsumF p (S_2_4_metric_level_v1.overlap_mono hδF' hρF' hp)))
  · -- (2) totality
    intro g hg
    obtain ⟨hp, hm⟩ := hC Λ g hg
    obtain ⟨δE, ρE, hrepE, -⟩ := R3 _ hp
    obtain ⟨δF, ρF, hrepF, -⟩ := R3m _ hm
    have hE := hrepE
    have hF := hrepF
    obtain ⟨hδE, hρE, -⟩ := hE
    obtain ⟨hδF, hρF, -⟩ := hF
    refine ⟨hp, hm, min δE δF, min ρE ρF, ?_⟩
    exact And.intro
      (S_2_4_metric_level_v1.rep_mono hrepE (lt_min hδE hδF) (lt_min hρE hρF)
        (min_le_left _ _) (min_le_left _ _))
      (S_2_4_metric_level_v1.rep_mono hrepF (lt_min hδE hδF) (lt_min hρE hρF)
        (min_le_right _ _) (min_le_right _ _))
  · -- (3) injectivity
    intro g h hg hh δ₁ ρ₁ δ₂ ρ₂ _ _ heq
    obtain ⟨hgp, hgm⟩ := hC Λ g hg
    obtain ⟨hhp, hhm⟩ := hC Λ h hh
    obtain ⟨e1, e2⟩ := heq
    exact P3 Λ g h hg hh (R2 _ _ hgp hhp δ₁ ρ₁ δ₂ ρ₂ e1) (R2m _ _ hgm hhm δ₁ ρ₁ δ₂ ρ₂ e2)

end ProjectiveTwistorEinsteinGerms.Cards
