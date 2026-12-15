module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_main_correspondence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_public_candidate_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_ray_record_classification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ordinary_physical_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_chiral_limits_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_chiral_cotangent_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_conditioned_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_real_and_chiral_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_affine_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ordinary_coupled_reality_v1

/-!
# Proof of `T_2_4_main_correspondence_v1` (`S_2_4_main_correspondence_v1_v1`)

Thin final assembly (zero `Cards.Closed.*` or `Cards.Solutions.*` imports) unpacking ONE SINGLE
fixed presentation `P : GenerationPresentation` once from `T_6_3_public_candidate_v2`, building
`HasSinglePRoundTrip P`, and instantiating every single-`P` pillar (Theorems 7.4, 8.2, 8.3,
Definition 2.1 conditioned and Lorentz-real families, and Proposition 8.4) on that exact same `P`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

private theorem single_isGenerationInput_mc (Λ : ℂ) {a : OriginalInputRep}
    (ha : IsOriginalInput a) : IsGenerationInput (singleGenerationInput Λ a) :=
  ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty 0, Set.subset_univ _,
    fun _ _ => ha, Or.inl rfl⟩

/-- Unified single-`P` proof of Theorem 2.4 (`T_2_4_main_correspondence_v1`) from 16 theorem
cards (13 already-registered cards + 3 Stage-1 single-`P` helper cards). -/
theorem S_2_4_main_correspondence_v1_v1
    (hCand : T_6_3_public_candidate_v2)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hMetric : T_2_4_metric_level)
    (hRayClass : T_2_4_ray_record_classification)
    (hProp81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hProp73 : T_7_3_ordinary_registration)
    (hT74 : T_7_4_ordinary_counits_and_cross_inverses)
    (hT83RayAff : T_8_3_ray_affine_physical_hom_v1)
    (hT83Ord : T_8_3_ordinary_physical_arrows_v1)
    (hChiralCore : T_8_2_chiral_limits_core_v1)
    (hCurvedCot : T_8_2_curved_chiral_cotangent_atlas_v1)
    (hSingleCond : T_2_1_single_P_conditioned_diagrams_v1)
    (hSingleRealChiral : T_2_1_single_P_real_and_chiral_families_v1)
    (hRealSpin : T_8_4_real_spin_arrows_v1)
    (hRayAffReal : T_8_4_ray_affine_reality_v1)
    (hT84Ord : T_8_4_ordinary_coupled_reality_v1) :
    T_2_4_main_correspondence_v1 := by
  -- Unpack ONE SINGLE fixed presentation `P` from `T_6_3_public_candidate_v2`
  obtain ⟨_, P, hP, _, ⟨hFamCand, _⟩, hPrefix, _⟩ := hCand
  -- Build Pillar 1: `HasSinglePRoundTrip P`
  have hGen : ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      HasSinglePUnifiedGeneration P a := by
    intro k a ha
    obtain ⟨E, F, hV3, hFR, hNC, hFull, hSix, _, hAnalytic⟩ := hFamCand k a ha
    refine ⟨E, F, hV3, hFR, hNC, hFull, hSix, ?_⟩
    intro Tc Tb Tin hTc hTcTb hTbTin
    obtain ⟨hWEx, hWAll⟩ := hAnalytic Tc Tb Tin hTc hTcTb hTbTin
    refine ⟨hWEx, fun W hW => ?_⟩
    obtain ⟨_, B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB, hAgreeB, ⟨hAnPt, hAnUnif⟩,
      hSixCompPt, hSixCompUnif, _⟩ := hWAll W hW
    refine ⟨B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB, hAgreeB,
      ⟨hAnUnif, hSixCompPt, hSixCompUnif⟩, fun p hp => ?_⟩
    refine ⟨hBridge.1 P k a W B ha hW.2.2.2.2.1 hUnifB.1 p hp, ?_⟩
    obtain ⟨rB, hrBpos, hrBle, hAtEps, hSumEps⟩ := hAnPt p hp
    have hOne : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) B.Tc := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one, hBTc]
      exact le_of_lt hTc
    obtain ⟨hσ0, hBall, _⟩ := hAtEps 1 hOne
    simp only [one_mul] at hBall
    exact ⟨rB, hrBpos, hrBle, hσ0, hBall, fun x hx q => (hSumEps x hx q).2⟩
  have hRT : HasSinglePRoundTrip P := by
    refine ⟨hGen, fun Λ a ha => hGen 0 (singleGenerationInput Λ a) (single_isGenerationInput_mc Λ ha),
      hPrefix, ?_, ?_⟩
    · intro Λ g₀ hg₀
      obtain ⟨_, _, δ, ρ, hOrig⟩ := (hMetric Λ).2.1 g₀ hg₀
      let a₀ := singleGenerationInput Λ (germInput Λ g₀ δ ρ)
      have ha₀ : IsGenerationInput a₀ := single_isGenerationInput_mc Λ hOrig
      obtain ⟨hRecP, hRecM⟩ := hBridge.2 Λ g₀ hg₀ δ ρ hOrig
      refine ⟨δ, ρ, hOrig, hGen 0 a₀ ha₀, ?_⟩
      intro _ _ _ W B _ _ _ _ _ _ _ _ hW hUnifB
      have h0Mem : (0 : GenerationParam 0) ∈ B.nearby := hUnifB.1.1.2.1 (Set.mem_singleton 0)
      have hRay := hBridge.1 P 0 a₀ W B ha₀ hW.2.2.2.2.1 hUnifB.1 0 h0Mem
      obtain ⟨_, _, _, g, hgRec, hgUniq, hgEin, _, _, _, _, _, hgp, hgm, _, hUniqG, _⟩ := hRay
      change germPlusRecord Λ g = generationPlus (germInput Λ g₀ δ ρ) at hgp
      change germMinusRecord Λ g = generationMinus (germInput Λ g₀ δ ρ) at hgm
      obtain ⟨hIso1, hIso2⟩ := hUniqG g₀ hg₀ hRecP.symm hRecM.symm
      exact ⟨g, hgRec, hgUniq, hgEin, hIso1, hIso2, hgp.trans hRecP, hgm.trans hRecM⟩
    · intro Λ ι hι S hS
      refine ⟨(hRayClass Λ).2.2.2.1 ι hι S hS, fun gS hgS => ?_⟩
      have hgSEin : IsMarkedEinsteinGerm Λ gS := (hProp81.2.2.2.2.1 Λ ι hι S hS gS hgS).1
      obtain ⟨_, _, δ, ρ, hOrig⟩ := (hMetric Λ).2.1 gS hgSEin
      let aS := singleGenerationInput Λ (germInput Λ gS δ ρ)
      have haS : IsGenerationInput aS := single_isGenerationInput_mc Λ hOrig
      obtain ⟨hRecP, hRecM⟩ := hBridge.2 Λ gS hgSEin δ ρ hOrig
      refine ⟨hgSEin, δ, ρ, hOrig, hGen 0 aS haS, ?_⟩
      intro _ _ _ W B _ _ _ _ _ _ _ _ hW hUnifB
      have h0Mem : (0 : GenerationParam 0) ∈ B.nearby := hUnifB.1.1.2.1 (Set.mem_singleton 0)
      have hRay := hBridge.1 P 0 aS W B haS hW.2.2.2.2.1 hUnifB.1 0 h0Mem
      obtain ⟨_, _, _, g, hgRec, hgUniq, hgEin, _, _, _, _, _, hgp, hgm, _, hUniqG, hCompG⟩ := hRay
      change germPlusRecord Λ g = generationPlus (germInput Λ gS δ ρ) at hgp
      change germMinusRecord Λ g = generationMinus (germInput Λ gS δ ρ) at hgm
      obtain ⟨hIso1, hIso2⟩ := hUniqG gS hgSEin hRecP.symm hRecM.symm
      obtain ⟨hh₁, hh₂, hC1, hC2, hFaith1, hFaith2⟩ :=
        hCompG ι hι S hS gS hgS hRecP.symm hRecM.symm
      exact ⟨g, hgRec, hgUniq, hgEin, hIso1, hIso2, hgp.trans hRecP, hgm.trans hRecM,
        hh₁, hh₂, hC1, hC2, hFaith1, hFaith2⟩
  -- Instantiate all single-`P` pillars on this exact same `P`
  have hT74P : HasThm74OrdinaryCounitsAndCrossInverses P :=
    ⟨hT74.1, hT74.2.1, hT74.2.2.1, hT74.2.2.2.1, hT74.2.2.2.2 P hP hRT⟩
  have hT83OrdP : HasThm83OrdinaryPhysicalArrowsAndCalibration P :=
    ⟨hT83Ord.1,
      ⟨hT83Ord.2.1.1,
       fun Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ =>
         ⟨(hT74P.2.2.2.2.1 Λ ι₁ W₁ hW₁).1,
          (hT74P.2.2.2.2.1 Λ ι₂ W₂ hW₂).1,
          hT83Ord.2.1.2.1 P hP hRT Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂⟩,
       hT83Ord.2.1.2.2⟩,
      hT83Ord.2.2.1, hT83Ord.2.2.2⟩
  have hCond : HasSinglePConditionedDiagramCommonDomain P := hSingleCond P hP hRT
  obtain ⟨hRealFam, hChiralFam⟩ := hSingleRealChiral P hP hRT hCond
  have hT84OrdP : HasProp84OrdinaryCoupledReality P :=
    ⟨hT84Ord.1,
      ⟨hT84Ord.2.1.1,
       fun Λ ι W hW =>
         ⟨(hT74P.2.2.2.2.1 (Λ : ℂ) ι W hW).1,
          hT84Ord.2.1.2.1 P hP hRT Λ ι W hW⟩,
       hT84Ord.2.1.2.2.1, hT84Ord.2.1.2.2.2⟩,
      hT84Ord.2.2⟩
  exact ⟨P, hP, hRT, hRayClass, hProp81, hProp73, hT74P,
    hT83RayAff, hT83OrdP, hChiralCore, hCurvedCot, hChiralFam,
    hCond, hRealFam, hRealSpin, hRayAffReal, hT84OrdP⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
