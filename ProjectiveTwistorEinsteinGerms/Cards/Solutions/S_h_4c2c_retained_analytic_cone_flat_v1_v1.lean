module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_analytic_cone_flat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private theorem cone_trivialization_ratio
    {g1 g2 : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {h1 h2 : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (ht1 : f1IsConeLocalSystemIso g1 f1TrivialConeLocalSystem h1)
    (ht2 : f1IsConeLocalSystemIso g2 f1TrivialConeLocalSystem h2) :
    f1IsConeLocalSystemIso g2 g1 (fun I q => h2 I q / h1 I q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I q hq
    obtain ⟨r1, hr1, hr1eq⟩ := ht1.1 I q hq
    obtain ⟨r2, hr2, hr2eq⟩ := ht2.1 I q hq
    refine ⟨min r1 r2, lt_min hr1 hr2, fun z hz hDist => ?_⟩
    change h2 I z / h1 I z = h2 I q / h1 I q
    rw [hr1eq z hz (hDist.trans_le (min_le_left _ _)),
      hr2eq z hz (hDist.trans_le (min_le_right _ _))]
  · intro I q hq
    exact div_ne_zero (ht2.2.1 I q hq) (ht1.2.1 I q hq)
  · intro I J q hq
    have h1I := ht1.2.1 I q hq.1
    have h1J := ht1.2.1 J q hq.2
    have h1eq : h1 I q = g1 I J q * h1 J q := by
      simpa only [f1TrivialConeLocalSystem, mul_one] using ht1.2.2 I J q hq
    have h2eq : h2 I q = g2 I J q * h2 J q := by
      simpa only [f1TrivialConeLocalSystem, mul_one] using ht2.2.2 I J q hq
    change h2 I q / h1 I q * g1 I J q = g2 I J q * (h2 J q / h1 J q)
    field_simp [h1I, h1J]
    rw [h1eq, h2eq]
    ring

private def refChart : F1ConeCoverIdx := ((false,false),false)

private theorem refMem (hG : T_g_3_moving_modules_and_framing_v1) :
    f1CalibratedConePt ∈ f1SkyConeSlitDom refChart :=
  (hG.2.2.2.2.1 refChart).1

private theorem normalized_flat_at_unique (hG : T_g_3_moving_modules_and_framing_v1)
    {g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ} {e : ℂ}
    (hg : f1IsConeLocalSystem g) (he : e ≠ 0)
    {f₁ f₂ : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hf₁ : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem f₁)
    (hf₂ : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem f₂)
    (h₁ : f₁ refChart f1CalibratedConePt = e) (h₂ : f₂ refChart f1CalibratedConePt = e) :
    ∀ I z, z ∈ f1SkyConeSlitDom I → f₁ I z = f₂ I z := by
  let S : Set ℂ := Set.univ
  let g₁ := fun _ : ℂ => g
  let g₂ := g4TrivialRelConeLocalSystem (E_S := ℂ)
  let I₀ := fun _ : ℂ => refChart
  let z₀ := fun _ : ℂ => f1CalibratedConePt
  let v := fun _ : ℂ => e
  let one := fun _ : ℂ => (1 : ℂ)
  have hG₁ : g4IsRelConeLocalSystem S g₁ :=
    ⟨isOpen_univ,fun _ _ => hg,fun _ _ _ _ => analyticOnNhd_const⟩
  have hFrame₁ : g4IsWholeParamFrame S I₀ z₀ v :=
    ⟨fun _ _ => refMem hG,fun _ _ => he,analyticOnNhd_const⟩
  have hFrame₂ : g4IsWholeParamFrame S I₀ z₀ one :=
    ⟨fun _ _ => refMem hG,fun _ _ => one_ne_zero,analyticOnNhd_const⟩
  let hG4 := hG.2.2.2.2.2.1 ℂ S isOpen_univ
  have hIso₁ : g4IsRelConeLocalSystemIso S g₁ g₂ (fun _ => f₁) :=
    ⟨fun _ _ => hf₁,fun _ _ _ => analyticOnNhd_const⟩
  have hIso₂ : g4IsRelConeLocalSystemIso S g₁ g₂ (fun _ => f₂) :=
    ⟨fun _ _ => hf₂,fun _ _ _ => analyticOnNhd_const⟩
  have hNor₁ : g4PreservesWholeFrame S I₀ z₀ v one (fun _ => f₁) := by
    intro _ _
    exact (mul_one _).trans h₁
  have hNor₂ : g4PreservesWholeFrame S I₀ z₀ v one (fun _ => f₂) := by
    intro _ _
    exact (mul_one _).trans h₂
  exact (hG4.2.2.2.2.2.1 g₁ g₂ I₀ z₀ v one hG₁ hG4.1 hFrame₁ hFrame₂
    (fun _ _ => Filter.Eventually.of_forall (fun _ => rfl))).2 _ _ hIso₁ hNor₁ hIso₂ hNor₂ 0 trivial

private theorem ratio_along_maps {B C : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] {S W : Set B} {T : Set C}
    {g₁ : B → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {g₂ : C → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {e₁ : B → ℂ} {e₂ : C → ℂ}
    {f₁ : B → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {f₂ : C → F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hm : f1CalibratedConePt ∈ f1SkyConeSlitDom refChart)
    (h₁ : h4HasNormalizedConeFlatV1 S g₁ e₁ f₁)
    (h₂ : h4HasNormalizedConeFlatV1 T g₂ e₂ f₂)
    {u : B → C} (hWS : W ⊆ S) (hMap : Set.MapsTo u W T) (hAn : AnalyticOnNhd ℂ u W) :
    let ρ := h4ConeRatioAlongV1 f₁ f₂ u
    let ρInv := h4ConeRatioAlongV1 (f₂ ∘ u) f₁ id
    g4IsRelConeLocalSystemIso W (g₂ ∘ u) g₁ ρ ∧
    g4PreservesWholeFrame W (fun _ => refChart) (fun _ => f1CalibratedConePt)
      (e₂ ∘ u) e₁ ρ ∧
    g4IsRelConeLocalSystemIso W g₁ (g₂ ∘ u) ρInv ∧
    g4PreservesWholeFrame W (fun _ => refChart) (fun _ => f1CalibratedConePt)
      e₁ (e₂ ∘ u) ρInv ∧
    ∀ s ∈ W, ∀ I z, z ∈ f1SkyConeSlitDom I → ρ s I z * ρInv s I z = 1 := by
  intro ρ ρInv
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩,?_,?_⟩
  · intro s hs
    exact cone_trivialization_ratio (h₁.1.1 s (hWS hs)) (h₂.1.1 (u s) (hMap hs))
  · intro I z hz s hs
    exact ((h₂.1.2 I z hz (u s) (hMap hs)).comp (hAn s hs)).div
      (h₁.1.2 I z hz s (hWS hs)) ((h₁.1.1 s (hWS hs)).2.1 I z hz)
  · intro s hs
    have hn := (h₁.1.1 s (hWS hs)).2.1 refChart f1CalibratedConePt hm
    change f₂ (u s) refChart f1CalibratedConePt / f₁ s refChart f1CalibratedConePt * e₁ s = e₂ (u s)
    have hRef : e₁ s = f₁ s refChart f1CalibratedConePt := (h₁.2 s (hWS hs)).symm
    rw [hRef,div_mul_cancel₀ _ hn]
    exact h₂.2 (u s) (hMap hs)
  · intro s hs
    exact cone_trivialization_ratio (h₂.1.1 (u s) (hMap hs)) (h₁.1.1 s (hWS hs))
  · intro I z hz s hs
    exact (h₁.1.2 I z hz s (hWS hs)).div
      ((h₂.1.2 I z hz (u s) (hMap hs)).comp (hAn s hs))
      ((h₂.1.1 (u s) (hMap hs)).2.1 I z hz)
  · intro s hs
    have hn := (h₂.1.1 (u s) (hMap hs)).2.1 refChart f1CalibratedConePt hm
    change f₁ s refChart f1CalibratedConePt / f₂ (u s) refChart f1CalibratedConePt * e₂ (u s) = e₁ s
    have hRef : e₂ (u s) = f₂ (u s) refChart f1CalibratedConePt := (h₂.2 (u s) (hMap hs)).symm
    rw [hRef,div_mul_cancel₀ _ hn]
    exact h₁.2 s (hWS hs)
  · intro s hs I z hz
    change f₂ (u s) I z / f₁ s I z * (f₁ s I z / f₂ (u s) I z) = 1
    field_simp [(h₁.1.1 s (hWS hs)).2.1 I z hz,(h₂.1.1 (u s) (hMap hs)).2.1 I z hz]

theorem S_h_4c2c_retained_analytic_cone_flat_v1_v1
    (hG : T_g_3_moving_modules_and_framing_v1) :
    T_h_4c2c_retained_analytic_cone_flat_v1 := by
  refine ⟨?_,?_,?_⟩
  · intro B _ _ P K g e hg he hKP heK S
    have hSo : IsOpen S := he.continuousOn.isOpen_inter_preimage hg.1 isOpen_ne
    have hKS : K ⊆ S := fun s hs => ⟨hKP hs,heK s hs⟩
    have hGS : g4IsRelConeLocalSystem S g :=
      ⟨hSo,fun s hs => hg.2.1 s hs.1, fun I J z hz => (hg.2.2 I J z hz).mono Set.inter_subset_left⟩
    let I₀ := fun _ : B => refChart
    let z₀ := fun _ : B => f1CalibratedConePt
    let one := fun _ : B => (1 : ℂ)
    have hf₁ : g4IsWholeParamFrame S I₀ z₀ e :=
      ⟨fun _ _ => refMem hG,fun _ hs => hs.2,he.mono Set.inter_subset_left⟩
    have hf₂ : g4IsWholeParamFrame S I₀ z₀ one :=
      ⟨fun _ _ => refMem hG,fun _ _ => one_ne_zero,analyticOnNhd_const⟩
    let hG4 := hG.2.2.2.2.2.1 B S hSo
    obtain ⟨f,hf,hEq⟩ := (hG4.2.2.2.2.2.1 g g4TrivialRelConeLocalSystem I₀ z₀ e one
      hGS hG4.1 hf₁ hf₂ (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)).1
    have hRef s (hs : s ∈ S) : f s refChart f1CalibratedConePt = e s := (mul_one _).symm.trans (hEq s hs)
    refine ⟨hSo,hKS,f,⟨hf,hRef⟩,?_⟩
    intro s hs v hv hV
    exact normalized_flat_at_unique hG (hGS.2.1 s hs) hs.2 hv (hf.1 s hs) hV (hRef s hs)
  · intro B C _ _ _ _ S T g₁ g₂ e₁ e₂ f₁ f₂ hSo hTo h₁ h₂ D K u hDo hU hK hMaps W ρ ρInv
    have hWo : IsOpen W := (hU.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
      (hDo.inter hSo) hTo
    exact ⟨hWo,fun s hs => ⟨hK hs,hMaps hs⟩,Set.inter_subset_left,(fun _ hs => hs.2),
      ratio_along_maps (refMem hG) h₁ h₂ (fun _ hs => hs.1.2) (fun _ hs => hs.2) (hU.mono fun _ hs => hs.1.1)⟩
  · intro B C D _ _ _ _ _ _ S₁ U K S₂ V S₃ g₁ g₂ g₃ e₁ e₂ e₃ f₁ f₂ f₃ u v
      hS₁ hS₂ hS₃ hU hV h₁ h₂ h₃ hAnU hAnV hK hMu hMv W ρ₁₂ ρ₂₃ ρ₁₃
    have hVo : IsOpen (V ∩ S₂ ∩ v ⁻¹' S₃) :=
      (hAnV.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage (hV.inter hS₂) hS₃
    have hWo : IsOpen W :=
      (hAnU.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage (hU.inter hS₁) hVo
    have hMaps₁ : Set.MapsTo u W (V ∩ S₂) := fun _ hs => hs.2.1
    have hMaps₂ : Set.MapsTo (v ∘ u) W S₃ := fun _ hs => hs.2.2
    have hAn : AnalyticOnNhd ℂ (v ∘ u) W :=
      fun s hs => (hAnV (u s) hs.2.1.1).comp (hAnU s hs.1.1)
    have hWS : W ⊆ S₁ := fun _ hs => hs.1.2
    have hρ := ratio_along_maps (refMem hG) h₁ h₃ hWS hMaps₂ hAn
    refine ⟨hWo,fun s hs => ⟨hK hs,hMu hs,hMv hs⟩,hMaps₁,hMaps₂,hρ.1,hρ.2.1,?_⟩
    intro s hs I z hz
    change f₃ (v (u s)) I z / f₂ (u s) I z * (f₂ (u s) I z / f₁ s I z) =
      f₃ (v (u s)) I z / f₁ s I z
    field_simp [(h₁.1.1 s hs.1.2).2.1 I z hz,(h₂.1.1 (u s) hs.2.1.2).2.1 I z hz]

end ProjectiveTwistorEinsteinGerms.Cards

end
