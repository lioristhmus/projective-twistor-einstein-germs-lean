module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_core_construction_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an9_original_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an9_material_sky_hit_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an9_moser_supply_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an38_stored_supply_v2

/-!
# Proof card: core construction on `an11Domains` (Section 6.2, block AN49, supplier #1)

Proves `T_6_2_an49_core_construction_v2` (`AN49CoreConstructionOnM an11Domains`) from
`T_6_2_an9_original_family_v2`, `T_6_2_an9_material_sky_hit_v2`, `T_6_2_an9_moser_supply_v2`, and
`T_6_2_an38_stored_supply_v2`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1247, L1249–1277.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Metric Filter
open scoped Topology

private theorem an49c_moserCore {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (moser : IsPrescribedMoser P α D Y) :
    ∀ j, ∀ v ∈ D.chart j, ∀ s, storedMoser Y j false v ∈ D.core (.moser j true s) := by
  obtain ⟨_, _, hm⟩ := moser
  exact fun j v hv s => (hm j v hv).2.2.2.2.2.1 s

private theorem an49c_moserLeft {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (moser : IsPrescribedMoser P α D Y) :
    AN49MoserLeftOnCharts Y D.chart := by
  obtain ⟨_, _, hm⟩ := moser
  exact fun j v hv => (hm j v hv).2.2.1

private theorem an49c_normalizedRay_chartNormalization {P : GenerationPresentation}
    (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) (α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G₀ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H₀ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I₀ X₀ T₀ : K5Chart → P9Pt → (Fin 6 → ℂ))
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ))
    (hMcore : ∀ j, ∀ v ∈ D.chart j, ∀ s, storedMoser Y j false v ∈ D.core (.moser j true s))
    (heval : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
      storedEval Y false (storedEval Y true x) = x ∧
      storedEval Y false x = generationEvaluation
        (fun q => Y (.graphBeforeEvaluation (false, false)) (x, q)) ∧
      Y (.density false) x * Y (.density true) x = 1 ∧
      (x = 0 → Y (.density false) x = 1))
    (graph : AN49GraphClause P D Y D.chart O₀ φ₀ Q₀)
    (hrest : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ i (q : K5Dir),
      ‖q‖ < D.directionRadius →
      atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i ∈ U₀ i ∧
      (∀ s, atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i ∈ D.core (.moser i true s)) ∧
      (storedEval Y true x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
      Y (.graph i) (x, q) = Y (.graphBeforeEvaluation i) (storedEval Y true x, q)) :
    IsLaunchChartNormalization P D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
      (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀ G H I X T) := by
  unfold IsLaunchChartNormalization an49NormalizedRay
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro i j z hz
    have hc : ∀ s, φ₀ i j (storedMoser Y i false z) ∈ D.core (.moser j true s) := by
      intro s
      obtain ⟨v, hv, hMv⟩ := hz.2.2
      rw [← hMv]
      exact hMcore j v hv s
    exact ⟨hz.2.1, hc, rfl, rfl⟩
  · intro x hx
    obtain ⟨e1, e2, e3, e4⟩ := heval x hx
    refine ⟨e1, e2, e3, e4, fun i q hq => ?_⟩
    obtain ⟨g1, g2, g7⟩ := graph x hx i q hq
    obtain ⟨g3, g4, g5, g6⟩ := hrest x hx i q hq
    exact ⟨g1, g2, g3, g4, g5, g6, g7⟩

private theorem an49c_normalizedRay_centralStorage (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ))
    (left : AN49MoserLeftOnCharts Y D.chart)
    (hMcore : ∀ j, ∀ v ∈ D.chart j, ∀ s, storedMoser Y j false v ∈ D.core (.moser j true s))
    (heval0 : storedEval Y false 0 = 0 ∧ storedEval Y true 0 = 0 ∧
      HasFDerivAt (storedEval Y false) (ContinuousLinearMap.id ℂ MPt) 0 ∧
      HasFDerivAt (storedEval Y true) (ContinuousLinearMap.id ℂ MPt) 0)
    (central : AN49CentralSkyClause D Y D.chart O₀ φ₀ Q₀)
    (inChart : ∀ i z, ModelSkyIn D z → z ∈ D.chart i)
    (flat : ∀ i, ∀ z ∈ D.chart i, ModelSkyIn D z →
      storedMoser Y i false z = generationFlatToPhysical z ∧
      fderiv ℂ (storedMoser Y i false) z = fderiv ℂ generationFlatToPhysical z)
    (phys : ∀ i j z, ModelSkyOverlap D i j z →
      generationFlatToPhysical z ∈ O₀ i j ∧
      φ₀ i j (generationFlatToPhysical z) = generationFlatToPhysical (k5Transition i j z)) :
    IsActualCentralStorage D Y (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀ G H I X T) := by
  unfold IsActualCentralStorage an49NormalizedRay
  obtain ⟨e1, e2, e3, e4⟩ := heval0
  refine ⟨e1, e2, e3, e4, central, ?_, ?_⟩
  · intro i z hz hm
    obtain ⟨f1, f2⟩ := flat i z hz hm
    have back : storedMoser Y i true (generationFlatToPhysical z) = z := by
      rw [← f1]
      exact left i z hz
    have core : ∀ s, generationFlatToPhysical z ∈ D.core (.moser i true s) := by
      intro s
      rw [← f1]
      exact hMcore i z hz s
    exact ⟨f1, back, f2, core⟩
  · intro i j z hz
    have zi := inChart i z hz.1
    have tj := inChart j (k5Transition i j z) hz.2.2
    obtain ⟨p1, p2⟩ := phys i j z hz
    have Mz := (flat i z zi hz.1).1
    have Mt := (flat j _ tj hz.2.2).1
    have mid : storedMoser Y i false z ∈ O₀ i j := by
      rw [Mz]
      exact p1
    have img : φ₀ i j (storedMoser Y i false z) = storedMoser Y j false (k5Transition i j z) := by
      rw [Mz, p2, Mt]
    have dest : φ₀ i j (storedMoser Y i false z) ∈ storedMoser Y j false '' D.chart j := by
      rw [img]
      exact mem_image_of_mem _ tj
    have tr : launchConjugateTransition Y φ₀ i j z = k5Transition i j z := by
      change storedMoser Y j true (φ₀ i j (storedMoser Y i false z)) = k5Transition i j z
      rw [img]
      exact left j _ tj
    exact ⟨⟨zi, mid, dest⟩, tr⟩

private theorem an49c_normalizedRay_conjugateOverlaps (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) (α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G₀ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H₀ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I₀ X₀ T₀ : K5Chart → P9Pt → (Fin 6 → ℂ))
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ)) :
    IsConjugateNormalizedOverlaps D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
      (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀ G H I X T) := by
  unfold IsConjugateNormalizedOverlaps an49NormalizedRay
  intro i j
  rfl

private theorem an49c_pushedSkyPoint (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) (atlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (into : ∀ j, ∀ v ∈ D.chart j, storedMoser Y j false v ∈ U₀ j)
    (left : AN49MoserLeftOnCharts Y D.chart) (old : K5Chart × P9Pt) (v : P9Pt)
    (hv : v ∈ D.chart old.1) (hMv : storedMoser Y old.1 false v = old.2) :
    ∃ j, ∃ z ∈ D.chart j, AtlasInChart O₀ old j ∧
      atlasCoord φ₀ old j = storedMoser Y j false z ∧
      AtlasSame (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀)
        (old.1, storedMoser Y old.1 true old.2) (j, z) := by
  have hU : old.2 ∈ U₀ old.1 := by
    rw [← hMv]
    exact into old.1 v hv
  obtain ⟨hOU, hid⟩ := atlas.2.2.1 old.1
  have hJ : storedMoser Y old.1 true old.2 = v := by
    rw [← hMv]
    exact left old.1 v hv
  have hin : old.2 ∈ O₀ old.1 old.1 := by
    rw [hOU]
    exact hU
  have hco : φ₀ old.1 old.1 old.2 = storedMoser Y old.1 false v := by
    rw [hid old.2 hU, hMv]
  have hMO : storedMoser Y old.1 false v ∈ O₀ old.1 old.1 := by
    rw [hMv]
    exact hin
  have hMimg : φ₀ old.1 old.1 (storedMoser Y old.1 false v) ∈
      storedMoser Y old.1 false '' D.chart old.1 := by
    rw [hMv, hid old.2 hU]
    exact ⟨v, hv, hMv⟩
  have hmem : v ∈ launchConjugateOverlap Y D.chart O₀ φ₀ old.1 old.1 := ⟨hv, hMO, hMimg⟩
  have htr : launchConjugateTransition Y φ₀ old.1 old.1 v = v := by
    have e : launchConjugateTransition Y φ₀ old.1 old.1 v =
        storedMoser Y old.1 true (φ₀ old.1 old.1 (storedMoser Y old.1 false v)) := rfl
    rw [e, hMv, hid old.2 hU, hJ]
  refine ⟨old.1, v, hv, hin, hco, ?_⟩
  rw [hJ]
  exact ⟨hmem, htr⟩

private theorem an49c_normalizedRay_pushedForwardSkies (D : GenerationDomains)
    (Y : StoredRayTuple ℂ)
    (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) (α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G₀ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H₀ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I₀ X₀ T₀ : K5Chart → P9Pt → (Fin 6 → ℂ))
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ))
    (atlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (into : ∀ j, ∀ v ∈ D.chart j, storedMoser Y j false v ∈ U₀ j)
    (left : AN49MoserLeftOnCharts Y D.chart)
    (sky : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      ∃ v ∈ D.chart (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).1,
        storedMoser Y (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).1 false v =
          (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).2) :
    IsPushedForwardSkies D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
      (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀ G H I X T) := by
  unfold IsPushedForwardSkies an49NormalizedRay
  intro x hx a b u
  obtain ⟨v, hv, hMv⟩ := sky x hx a b u
  exact an49c_pushedSkyPoint D Y U₀ O₀ φ₀ atlas into left
    (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)) v hv hMv

private theorem an49c_normalBound (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem an49c_normalizedRay_amplitudeCore {P : GenerationPresentation}
    (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) (α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G₀ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H₀ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I₀ X₀ T₀ : K5Chart → P9Pt → (Fin 6 → ℂ))
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ))
    (moser : IsPrescribedMoser P α₀ D Y)
    (hMcore : ∀ j, ∀ v ∈ D.chart j, ∀ s, storedMoser Y j false v ∈ D.core (.moser j true s))
    (heval : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
      storedEval Y false (storedEval Y true x) = x ∧
      storedEval Y false x = generationEvaluation
        (fun q => Y (.graphBeforeEvaluation (false, false)) (x, q)) ∧
      Y (.density false) x * Y (.density true) x = 1 ∧
      (x = 0 → Y (.density false) x = 1))
    (graph : AN49GraphClause P D Y D.chart O₀ φ₀ Q₀)
    (hrest : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ i (q : K5Dir),
      ‖q‖ < D.directionRadius →
      atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i ∈ U₀ i ∧
      (∀ s, atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i ∈ D.core (.moser i true s)) ∧
      (storedEval Y true x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
      Y (.graph i) (x, q) = Y (.graphBeforeEvaluation i) (storedEval Y true x, q))
    (left : AN49MoserLeftOnCharts Y D.chart)
    (heval0 : storedEval Y false 0 = 0 ∧ storedEval Y true 0 = 0 ∧
      HasFDerivAt (storedEval Y false) (ContinuousLinearMap.id ℂ MPt) 0 ∧
      HasFDerivAt (storedEval Y true) (ContinuousLinearMap.id ℂ MPt) 0)
    (central : AN49CentralSkyClause D Y D.chart O₀ φ₀ Q₀)
    (inChart : ∀ i z, ModelSkyIn D z → z ∈ D.chart i)
    (flat : ∀ i, ∀ z ∈ D.chart i, ModelSkyIn D z →
      storedMoser Y i false z = generationFlatToPhysical z ∧
      fderiv ℂ (storedMoser Y i false) z = fderiv ℂ generationFlatToPhysical z)
    (phys : ∀ i j z, ModelSkyOverlap D i j z →
      generationFlatToPhysical z ∈ O₀ i j ∧
      φ₀ i j (generationFlatToPhysical z) = generationFlatToPhysical (k5Transition i j z))
    (direction : CentralDirectionStorage Y)
    (atlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (into : ∀ j, ∀ v ∈ D.chart j, storedMoser Y j false v ∈ U₀ j)
    (sky : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      ∃ v ∈ D.chart (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).1,
        storedMoser Y (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).1 false v =
          (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).2) :
    AN49AmplitudeCore P D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
      (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀ G H I X T) :=
  ⟨moser,
    an49c_normalizedRay_chartNormalization D Y U₀ O₀ φ₀ α₀ c₀ Q₀ G₀ H₀ I₀ X₀ T₀ G H I X T
      hMcore heval graph hrest,
    an49c_normalizedRay_centralStorage D Y O₀ φ₀ c₀ Q₀ G H I X T left hMcore heval0 central
      inChart flat phys,
    direction,
    an49c_normalizedRay_pushedForwardSkies D Y U₀ O₀ φ₀ α₀ c₀ Q₀ G₀ H₀ I₀ X₀ T₀ G H I X T
      atlas into left sky,
    an49c_normalizedRay_conjugateOverlaps D Y U₀ O₀ φ₀ α₀ c₀ Q₀ G₀ H₀ I₀ X₀ T₀ G H I X T⟩

private theorem an49c_amplitudeCore {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ} (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (inChart : ∀ i z, ModelSkyIn D z → z ∈ D.chart i)
    (inputs : AN49StoredInputs P W p ε D Y)
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ)) :
    IsPresentationRayAtlas P (W.ray p ε) ∧
    AN49AmplitudeCore P D Y (W.ray p ε)
      (an49NormalizedRay D Y (an49Overlap P W p ε) (an49Transition P W p ε) (an49Scale P W p ε)
        (an49PhysSky P W p ε) G H I X T) := by
  obtain ⟨_, _, _, _, _, hall⟩ := hW
  obtain ⟨_, _, _, hflow, _, _, hray, _, hobj, _⟩ := hall p hp ε hε
  obtain ⟨⟨moser, flat, into⟩, ⟨heval, heval0, direction⟩, ⟨graph, hrest, central⟩, phys,
    skyB⟩ := inputs
  rw [hray] at hobj ⊢
  have atlas : IsHoloAtlas 5 (an49Charts P W p ε) (an49Overlap P W p ε) (an49Transition P W p ε) :=
    hobj.1.1.1
  have sky : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      ∃ v ∈ D.chart (an49PhysSky P W p ε (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).1,
        storedMoser Y (an49PhysSky P W p ε (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).1 false v =
          (an49PhysSky P W p ε (storedEval Y true x) (!a) (!b) (-u.1, -u.2)).2 :=
    fun x hx a b u => skyB x hx (skyChart (!a) (!b) (-u.1, -u.2))
      (skyCoord (!a) (!b) (-u.1, -u.2)) (an49c_normalBound (!a) (-u.1))
      (an49c_normalBound (!b) (-u.2))
  refine ⟨?_, ?_⟩
  · show ∃ r : ℝ, 0 < r ∧
      ∀ i, canonChart W.chartRadius (P.physicalChart i) = canonChart r (P.physicalChart i)
    exact ⟨W.chartRadius, hflow.1, fun _ => rfl⟩
  · exact an49c_normalizedRay_amplitudeCore D Y (an49Charts P W p ε) (an49Overlap P W p ε)
      (an49Transition P W p ε) (an49Forms P W p ε) (an49Scale P W p ε) (an49PhysSky P W p ε)
      (tractorTransition (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) W.timeRadius
        P.physicalChart (an49Transition P W p ε))
      tractorChartForm (tractorI (ε * a.label p)) tractorY (tractorT P.physicalChart)
      G H I X T moser (an49c_moserCore moser) heval graph hrest (an49c_moserLeft moser) heval0
      central inChart flat phys direction atlas into sky

private theorem an49c_launchCore {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hW : IsCartanGenerationWitness P a W) (outer : AN49OuterClause a W B)
    (inputs : AN49NormalizerInputs P W B) : AN49LaunchCore P a W B := by
  obtain ⟨hn, hbuf, hT1, hT2, hcore, hin⟩ := outer
  refine ⟨hn, hbuf, hT1, hT2, hcore, fun p hp ε hε => ?_⟩
  obtain ⟨⟨G, H, I, X, T, hr⟩, hs⟩ := inputs p hp ε hε
  rw [hr]
  exact an49c_amplitudeCore hW (hn.2.2 hp) (Metric.closedBall_subset_closedBall hT2.le hε)
    B.D (B.Y p ε) hin hs G H I X T

private theorem an49c_data {Wfn : ConstructedPhysicalFamily} {Tb Tin : ℝ}
    (original : IsOriginalPhysicalFamily Wfn Tb Tin) (P : GenerationPresentation) {k : ℕ}
    (a : GenerationInput k) (ha : IsGenerationInput a) (p : GenerationParam k × ℂ)
    (hp : p ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin) :
    IsHitFlowData ((Wfn P k a ha).metric p.1 p.2) (fun y => an9Frame (Wfn P k a ha) (p, y))
      (fun x v t => an9Geodesic (Wfn P k a ha) (p, x, v, t))
      (Wfn P k a ha).radius (Wfn P k a ha).chartRadius (Wfn P k a ha).velocityBound
      (Wfn P k a ha).timeRadius ∧
    IsHitTransition (fun y => an9Frame (Wfn P k a ha) (p, y))
      (fun x v t => an9Geodesic (Wfn P k a ha) (p, x, v, t))
      (Wfn P k a ha).timeRadius (Wfn P k a ha).chartRadius P.physicalChart
      (hitTransition (fun y => an9Frame (Wfn P k a ha) (p, y))
        (fun x v t => an9Geodesic (Wfn P k a ha) (p, x, v, t))
        (Wfn P k a ha).timeRadius (Wfn P k a ha).chartRadius P.physicalChart) := by
  obtain ⟨eqTb, eqTin, witness, extend, _, _⟩ := original P k a ha
  have hb : 1 < (Wfn P k a ha).Tb := witness.1
  have hbt : (Wfn P k a ha).Tb < (Wfn P k a ha).Tin := witness.2.1
  rw [eqTb] at hb
  rw [eqTb, eqTin] at hbt
  have hB : 1 < max Tb ‖p.2‖ := hb.trans_le (le_max_left _ _)
  have hSmall : max Tb ‖p.2‖ < Tin := max_lt hbt (mem_ball_zero_iff.mp hp.2)
  obtain ⟨_, _, _, _, _, read⟩ := extend (max Tb ‖p.2‖) hB hSmall
  have he : p.2 ∈ Metric.closedBall (0 : ℂ) (max Tb ‖p.2‖) :=
    mem_closedBall_zero_iff.mpr (le_max_right _ _)
  have h := read p.1 hp.1 p.2 he
  exact ⟨h.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem an49c_witnessGeodesic {Wfn : ConstructedPhysicalFamily} {Tb Tin : ℝ}
    (original : IsOriginalPhysicalFamily Wfn Tb Tin) (P : GenerationPresentation) {k : ℕ}
    (a : GenerationInput k) (ha : IsGenerationInput a) :
    AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        (Wfn P k a ha).geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) (Wfn P k a ha).Tin) ×ˢ
        flowDom (Wfn P k a ha).chartRadius (Wfn P k a ha).velocityBound
          (Wfn P k a ha).timeRadius) := by
  obtain ⟨_, eqTin, _, _, geo, _⟩ := original P k a ha
  rw [eqTin]
  exact geo

private def an49c_multTuple (Y : StoredRayTuple ℂ) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) : StoredRayTuple ℂ
  | .multiplier i j false => an49NormalizedMultiplier Y φ₀ c₀ i j
  | .multiplier i j true => fun z => (an49NormalizedMultiplier Y φ₀ c₀ i j z)⁻¹
  | s => Y s

/-- Proof of `T_6_2_an49_core_construction_v2` (`AN49CoreConstructionOnM an11Domains`). -/
theorem S_6_2_an49_core_construction_v2_v1
    (origFam : T_6_2_an9_original_family_v2)
    (matHit : T_6_2_an9_material_sky_hit_v2)
    (moser : T_6_2_an9_moser_supply_v2)
    (stored : T_6_2_an38_stored_supply_v2) :
    T_6_2_an49_core_construction_v2 := by
  obtain ⟨Wfn, original⟩ := origFam
  intro P hP k a ha
  obtain ⟨eqTb, _, hW, _, geo, _⟩ := original P k a ha
  obtain ⟨Ω, nR, dR, M, μ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    moser Wfn original P hP k a ha
  obtain ⟨I, E4, ρE, hρE, hcapAll⟩ :=
    stored P hP k a ha (Wfn P k a ha) hW eqTb (fun p hp => an49c_data original P a ha p hp)
      (fun i => matHit original P a ha i)
      (an49c_witnessGeodesic original P a ha) Ω nR dR M μ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨Wfn P k a ha, hW, eqTb, geo, I, E4, ρE, hρE, ?_⟩
  intro cap hcap
  obtain ⟨N, δ, Rd, r, rg, aff, δ₁, R₁, η, m, J, G, hδ₁c, hδ₁E, hδ₁R, htube, hball, hGev, hδ, -,
    hRd, -, hRd54, hr, hrg, haff, hm, hδ₁, hR₁, hη, hηm, hdens, hevY, hsup, hcm, hov, hall,
    hR₁c, hphys, hdir, hlam, hmar, himg, hE2, hrE, hSx, hI5⟩ :=
    hcapAll cap hcap
  refine ⟨N, δ, Rd, r, rg, aff, δ₁, R₁, η, m,
    fun dens p ε => an49c_multTuple (launchMoserFields M J μ
      (fun q => an49Transition P (Wfn P k a ha) q.1 q.2) (G dens (p, ε)) (p, ε))
      (an49Transition P (Wfn P k a ha) p ε) (an49Scale P (Wfn P k a ha) p ε),
    hδ₁c, hδ₁E, hδ₁R, htube, hball, hGev,
    hδ, hRd, hRd54, hr, hrg, haff, hm, hδ₁, hR₁, hη, hηm, hdens, hevY, ?_,
    fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, ?_, fun _ _ _ _ _ _ => rfl,
    fun dens p hp ε hε i j => hov dens p hp ε hε i j, ?_, hR₁c, hphys, hdir, hlam, hmar, himg,
    hE2, hrE, hSx, hI5⟩
  · intro dens r' m' e1 e2 e3 s hs
    cases s <;> first
      | exact hsup dens r' m' e1 e2 e3 _ hs
      | exact False.elim hs
  · intro dens r' m' e1 e2 e3 i j
    obtain ⟨hc, hmu, hn⟩ := hcm dens r' m' e1 e2 e3 i j
    refine ⟨hc, fun inv => ?_, hn⟩
    cases inv
    · exact hmu
    · intro v hv
      exact (hmu v ⟨hv.1, hv.2.1, hv.2.2⟩).inv (hn v.1 hv.1 v.2.1 hv.2.1 v.2.2 hv.2.2)
  intro r' hr' hr'r m' hm' hm'm dens hd hd0 opt bound Gt Ht It Xt Tt comparison
  obtain ⟨outer, inputs⟩ :=
    hall r' hr' hr'r m' hm' hm'm dens hd hd0 opt bound Gt Ht It Xt Tt comparison
  exact ⟨outer, inputs, an49c_launchCore hW outer inputs⟩

end ProjectiveTwistorEinsteinGerms.Cards
