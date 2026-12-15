module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_incidence_quotient_contour_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_transport_identity_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_short_leaf_e2_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_second_spin_germ_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_joint_incidence_split_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_selected_normal_frame_germ_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import Mathlib.Tactic.Choose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_incidence_quotient_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_quotient_contour_rigidity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

set_option maxHeartbeats 2300000
set_option maxRecDepth 4000
open Set
open scoped Classical

private def qbToLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem dec_atlasInChart_mem_O {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) = p.2 := hAtlas.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by rw [h2]; exact hj
  exact (hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h3).1

private theorem dec_isLineCentralCalibration_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {σ : Bool → ℂ → ι × (Fin 3 → ℂ)} {k : Bool → ℂ → ι → ℂ}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hk : IsLineCentralCalibration O φ lam₁ τ σ k) :
    IsLineCentralCalibration O φ lam₂ τ σ k :=
  ⟨hk.1, fun a ζ i j hi hj => by
    rw [← hlam i j _ (dec_atlasInChart_mem_O hAtlas hi hj)]
    exact hk.2.1 a ζ i j hi hj,
    hk.2.2⟩

private theorem dec_isOrdinaryPhysicalScale_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {h : MetricField}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hPhys : IsOrdinaryPhysicalScale O φ ℓ lam₁ aK τ h) :
    IsOrdinaryPhysicalScale O φ ℓ lam₂ aK τ h := by
  refine ⟨hPhys.1, hPhys.2.mono fun x hx => ?_⟩
  obtain ⟨Ex, m, k, u, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  exact ⟨Ex, m, k, u, h1, h2, h3, h4, h5,
    dec_isLineCentralCalibration_lam_congr hAtlas hlam h6, h7⟩

private theorem dec_isOrdinaryObject_lam_congr {ι : Type} {Λ : ℂ}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hObj : IsOrdinaryObject Λ U O φ ℓ lam₁ aK τ β κ) :
    IsOrdinaryObject Λ U O φ ℓ lam₂ aK τ β κ := by
  have hAtlas : IsHoloAtlas 3 U O φ := hObj.1.1.1
  have hL1 : IsHoloLineBundle U O φ lam₁ := hObj.1.1.2.1
  have hL2 : IsHoloLineBundle U O φ lam₂ := by
    refine ⟨fun i j => (hL1.1 i j).congr (fun z hz => (hlam i j z hz).symm),
      fun i z hz => ?_, fun i j l z hij hjl => ?_⟩
    · have hzO : z ∈ O i i := by rw [(hAtlas.2.2.1 i).1]; exact hz
      rw [← hlam i i z hzO]; exact hL1.2.1 i z hz
    · have hil : z ∈ O i l := (hAtlas.2.2.2.2.2.2.1 i j l z hij hjl).1
      rw [← hlam i j z hij, ← hlam j l _ hjl, ← hlam i l z hil]
      exact hL1.2.2 i j l z hij hjl
  have hP := hObj.1.1
  refine ⟨⟨⟨hAtlas, hL2, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1,
    fun i j y hy => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.1 i j y hy,
    hP.2.2.2.2.2.2.2.1,
    fun i j y hy w => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.2.2.1 i j y hy w,
    hP.2.2.2.2.2.2.2.2.2.1,
    fun i j l y hij hjl => by rw [← hlam i j y hij]; exact hP.2.2.2.2.2.2.2.2.2.2.1 i j l y hij hjl,
    hP.2.2.2.2.2.2.2.2.2.2.2.1,
    fun a ζ i j hi hj => by
      rw [← hlam i j _ (dec_atlasInChart_mem_O hAtlas hi hj)]
      exact hP.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i j hi hj,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, hObj.1.2⟩, ?_⟩
  obtain ⟨g, hgPhys, hgΛ⟩ := hObj.2
  exact ⟨g, dec_isOrdinaryPhysicalScale_lam_congr hAtlas hlam hgPhys, hgΛ⟩

private theorem dec_ordinaryComparable_lam_congr_target {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₁' lam₂' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
    {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κc' : Bool → ℂ → κ' → ℂ}
    (hAtlas' : IsHoloAtlas 3 U' O' φ')
    (hlam' : ∀ i' j', ∀ z ∈ O' i' j', lam₁' i' j' z = lam₂' i' j' z)
    (hC : OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam₁' aK' τ' β' κc') :
    OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam₂' aK' τ' β' κc' := by
  obtain ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hC
  refine ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h14, h15, h16⟩
  intro i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'
  have hsame' : AtlasSame O' φ' (f (i, y)) (f (i₂, y₂)) := h6.1 (i, y) (i₂, y₂) hy hy₂ hsame
  have hi₂'_of_i : AtlasInChart O' (f (i, y)) i₂' :=
    (hAtlas'.2.2.2.2.2.2.1 (f (i, y)).1 (f (i₂, y₂)).1 i₂' (f (i, y)).2
      hsame'.1 (by rw [hsame'.2]; exact hi₂')).1
  rw [← hlam' i' i₂' _ (dec_atlasInChart_mem_O hAtlas' hi' hi₂'_of_i)]
  exact h13 i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'

private theorem v4_read_quotient
    (hOrdEq : T_2_3_ordinary_comparable_equiv)
    (hB1 : T_7_1_ordinary_transport_identity_v4)
    (hE2Bridge : T_7_2_short_leaf_e2_bridge)
    (hM : T_7_4_ordinary_counits_and_cross_inverses)
    (hC : T_7_1_incidence_quotient_contour_v4) (hRig : T_7_2_quotient_contour_rigidity) :
  ∀ {ι : Type} {Λ : ℂ} (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
    ∃ (g h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
      (χ : Point → Point) (A B : Point → Matrix SpinIndex SpinIndex ℂ)
      (E_W : Point → Matrix Index Index ℂ)
      (u_W : Point → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ))
      (k_W : Point → Bool → ℂ → ι → ℂ)
      (Ψ : Point → (Fin 4 → SpinIndex) → ℂ),
      IsOrdinaryPhysicalScale W.O W.φ W.ℓ W.lam W.aK W.τ g ∧
      IsMarkedEinsteinGerm Λ g ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E_q ∧
      generationPlus (ordinaryTupleDecodeInput Λ W) = germPlusRecord Λ h ∧
      generationMinus (ordinaryTupleDecodeInput Λ W) = negMasslessFreeRecord Ψ ∧
      AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0 ∧
      ActualNonlinearMetricPullback.pullback χ g =ᶠ[𝓝 (0 : MPt)] h ∧
      B 0 = 1 ∧ (∀ i j, AnalyticAt ℂ (fun x => B x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), (A x).det = 1 ∧ (B x).det = 1 ∧
        ActualNonlinearMetricPullback.jacobian χ x * E_q x =
          E_W (χ x) * SpinTransportProduct.productMatrix (A x) (B x)) ∧
      (∀ᶠ x in 𝓝 (0 : Point),
        IsLineEmbedding W.O W.φ (W.ℓ x) ∧
        IsOrdinaryMarking W.O W.φ (fun y => W.ℓ (x + (E_W x).mulVec y)) (u_W x) ∧
        IsLineCentralCalibration W.O W.φ W.lam W.τ (W.ℓ x) (k_W x) ∧
        IsOrdinaryRootCalibration W.O W.φ (fun y => W.ℓ (x + (E_W x).mulVec y)) W.aK (k_W x) (u_W x)) ∧
      (∀ (Z : OrdinaryTuple Bool) (h' : MetricField) (ρ' : ℝ) (E' : Point → Matrix Index Index ℂ)
       (R' r' ε' : ℝ) (H' : Bool → Point × ℂ → Fin 3 → ℂ)
       (Γ' : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
       IsNormalizedQuotientOrdinary Λ h' ρ' E' R' r' ε' Z.U Z.O Z.φ H' Γ' Z.aK Z.τ Z.β Z.κ →
       Z.ℓ = e1QuotientSkyLine H' → Z.lam = e1TwoChartBundleTrans h' E' Z.φ Γ' →
       OrdinaryTupleComparable Z W →
       h =ᶠ[𝓝 (0 : MPt)] h' ∧ E_q =ᶠ[𝓝 (0 : MPt)] E' ∧
       Ψ =ᶠ[𝓝 (0 : MPt)] e1CurvedContour2Chart h' E' H' Γ' (Z.β false true)) ∧
      let L := fun (a : Bool) (p : Point × ℂ) =>
        W.ℓ (χ p.1) a (spinMobius (B p.1) a p.2)
      let K := fun (a : Bool) (i : ι) (p : Point × ℂ) =>
        spinMobiusMult (B p.1) a p.2 * k_W (χ p.1) a (spinMobius (B p.1) a p.2) i
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (F : ℂ → ℂ) (b : Bool → ι → ℂ → ℂ) (V : Bool → ι → Set ℂ),
      (∀ a i, IsOpen (V a i) ∧ ∀ z ∈ V a i, AtlasInChart W.O (L a (x,z)) i) →
      (∀ a z, ‖z‖ < 4/3 → ∃ i, z ∈ V a i) →
      ContinuousOn F (sphere 0 1) →
      (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) →
      let c := fun a i j (z : ℂ) => (K a i (x,z))⁻¹ ^ 6 * W.β i j (atlasCoord W.φ (L a (x,z)) i)
      (∀ a i j z, z ∈ V a i → z ∈ V a j → c a i j z = b a j z - b a i z) →
      (∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 → z ∈ V false i → z⁻¹ ∈ V true j →
        c false i j z - F z = z ^ (-6 : ℤ) * b true j z⁻¹ - b false i z) →
      ∀ B', Ψ x B' = e1Spin4Contour (fun u => F u.2) x B' := by
  intro ι Λ W hW
  obtain ⟨g,h,ρ,R₀,r,E_q,U_q,O_q,φ_q,Ψ_q,H_q,Γ_q,ℓ_q,tFactor,lam_q,aK_q,τ_q,β_pulled,κ_q,
    χ,A,B,E_W,u_W,k_W,f',b₀,
    hg,hGEin,-,-,hhEin,hhNorm,hEqRad,-,-,hΨ0,
    hR₀_pos,hR₀_le,hFlat_body,hSLQ,htF_diff,htF_base,hLamQ_sl,hτQ_desc,
    -,hOrdPull,hPhysQ,hComp_fwd,hComp_bwd,hχ,hχ0,hχd,hpb,hB,hBa,hAB,hW',-,hd,hL,hK,hβ⟩ := hB1 hW
  have hFlatComm : HasFlatCommutingAlpha h E_q R₀ := ⟨hR₀_pos, hFlat_body⟩
  obtain ⟨U', O', ε, hU'_sub, hO'_eq, _, hE2, hTE, hLam_eq, _, _, _, _, hRestr⟩ :=
    hE2Bridge Λ h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
      hhNorm hEqRad hΨ0 hR₀_pos hR₀_le hFlatComm hSLQ htF_diff htF_base
      hOrdPull.1.1.2.1 hLamQ_sl hτQ_desc
  have hO'_sub : ∀ i j, O' i j ⊆ O_q i j := fun i j z hz => by
    rw [hO'_eq i j] at hz; exact hz.1
  have hβ_diff' : ∀ i j, DifferentiableOn ℂ (β_pulled i j) (O' i j) :=
    fun i j => (hOrdPull.1.1.2.2.2.2.2.2.2.2.2.1 i j).mono (hO'_sub i j)
  have hβ_coc' : ∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
      β_pulled i l z = β_pulled i j z + lam_q i j z ^ 6 * β_pulled j l (φ_q i j z) :=
    fun i j l z hij hjl =>
      hOrdPull.1.1.2.2.2.2.2.2.2.2.2.2.1 i j l z (hO'_sub i j hij) (hO'_sub j l hjl)
  have hR := hRestr κ_q β_pulled β_pulled hOrdPull hPhysQ hβ_diff' hβ_coc'
  have ⟨_, hε_pos, _, _, hAtlas', hΓH, _, _, hH_in_U, _, _⟩ := hE2
  have hSky_mem : ∀ a ζ, (e1QuotientSkyLine H_q 0 a ζ).2 ∈ U' (e1QuotientSkyLine H_q 0 a ζ).1 := by
    intro a ζ
    unfold e1QuotientSkyLine
    by_cases hζ : ‖ζ‖ ≤ 1
    · simp only [hζ, ↓reduceIte]
      exact (hH_in_U a 0 (mem_ball_self hε_pos) ζ (by rw [mem_ball_zero_iff]; linarith)).1
    · simp only [hζ, ↓reduceIte]
      push Not at hζ
      have hinv : ‖ζ⁻¹‖ < (4 / 3 : ℝ) := by
        rw [norm_inv]
        have h1 : ‖ζ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hζ
        linarith
      exact (hH_in_U (!a) 0 (mem_ball_self hε_pos) ζ⁻¹ (by simpa [mem_ball_zero_iff] using hinv)).1
  have hClassRefl : OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β_pulled β_pulled :=
    hOrdEq.1 hAtlas' hSky_mem
  have hComp_restr := hR.2.2 hClassRefl
  have hObj_norm : IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q :=
    dec_isOrdinaryObject_lam_congr hLam_eq hR.1
  have hPhys_norm : IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q h :=
    dec_isOrdinaryPhysicalScale_lam_congr hAtlas' hLam_eq hR.2.1
  have hτ_sec : ∀ c : Bool, ∀ z ∈ U' c, ∀ v : Point × ℂ,
      alphaThetaForm h E_q c (e1AlphaSection c z) v =
        τ_q c z (fderiv ℂ (H_q c) (e1AlphaSection c z) v) := by
    intro c z hz v
    have hz_q : z ∈ U_q c := (hU'_sub c).2 hz
    have h0_mem : (0 : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_self (by linarith [hSLQ.1])
    have hdesc := hτQ_desc c z hz_q 0 h0_mem v
    have ht0 : tFactor c 0 z = 1 := (htF_base c z hz_q).1
    have hΓ0 : Γ_q c 0 z = e1AlphaSection c z := ((hΓH c).2.2.1 z hz).1
    rw [ht0, hΓ0] at hdesc
    simpa using hdesc
  have hW_to_norm : OrdinaryComparable W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q :=
    dec_ordinaryComparable_lam_congr_target hAtlas' hLam_eq
      (hOrdEq.2.2.2.2.2 hW.1.1 hOrdPull.1.1 hR.1.1.1 hComp_fwd hComp_restr.2)
  let Ψ := e1CurvedContour2Chart h E_q H_q Γ_q (β_pulled false true)
  obtain ⟨hu,hdc,-,hp,hm⟩ := hM.1 Λ ι W hW
  have hx : IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      (germPlusRecord Λ h) (negMasslessFreeRecord Ψ) :=
    ⟨h,ρ,E_q,R₀,r/2,ε,U',O',φ_q,H_q,Γ_q,aK_q,τ_q,β_pulled,κ_q,
      ⟨hhNorm,hEqRad,hΨ0,hR₀_le,hE2,hObj_norm,hPhys_norm,hτ_sec⟩,hW_to_norm,rfl,rfl⟩
  have e := hu.unique (y₁ := (ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ,
    ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ))
    (y₂ := (germPlusRecord Λ h,negMasslessFreeRecord Ψ)) hdc hx
  refine ⟨g,h,ρ,E_q,χ,A,B,E_W,u_W,k_W,Ψ,hg,hGEin,hhNorm,hEqRad,
    hp.trans (congrArg Prod.fst e), hm.trans (congrArg Prod.snd e),hχ,hχ0,hχd,hpb,hB,hBa,hAB,hW',?_,?_⟩
  · intro Z h' ρ' E' R' r' ε' H' Γ' hN hℓ hlam hZW
    have hC₁ : OrdinaryComparable Z.U Z.O Z.φ (e1QuotientSkyLine H')
        (e1TwoChartBundleTrans h' E' Z.φ Γ') Z.aK Z.τ Z.β Z.κ
        W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := by
      rw [← hℓ, ← hlam]
      exact hZW
    have hc := hOrdEq.2.2.2.2.2 hN.2.2.2.2.2.1.1.1 hW.1.1 hObj_norm.1.1 hC₁ hW_to_norm
    have hi := hRig Λ h' ρ' R' r' ε' E' Z.U Z.O Z.φ H' Γ'
      (e1TwoChartBundleTrans h' E' Z.φ Γ') Z.aK Z.τ Z.β Z.κ
      h ρ R₀ (r/2) ε E_q U' O' φ_q H_q Γ_q
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q
      hN.1 hN.2.1 hN.2.2.2.1 hhNorm hEqRad hR₀_le hN.2.2.2.2.1 hE2
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hN.2.2.2.2.2.2.2 hτ_sec hN.2.2.2.2.2.1 hObj_norm hN.2.2.2.2.2.2.1 hPhys_norm
    obtain ⟨-,e₀,e₁,d,hd,-,hdc⟩ := hi.1 hc
    exact ⟨e₀.symm,e₁.symm,eventually_of_mem (ball_mem_nhds _ hd)
      (fun x hx => funext fun i => (hdc x hx i).symm)⟩
  have hn : ∀ᶠ x in 𝓝 (0 : Point), ‖qbToLp2CLM x‖ < r :=
    (qbToLp2CLM.continuous.continuousAt.norm.eventually_lt continuousAt_const
      (by simp only [map_zero,norm_zero]; exact hSLQ.1))
  have diag (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U_q a) : β_pulled a a z = 0 := by
    have ho : z ∈ O_q a a := by rw [(hOrdPull.1.1.1.2.2.1 a).1]; exact hz
    have θ := (hOrdPull.1.1.1.2.2.1 a).2 z hz
    have eq := hOrdPull.1.1.2.2.2.2.2.2.2.2.2.2.1 a a a z ho (by rw [θ]; exact ho)
    rw [θ,hOrdPull.1.1.2.1.2.1 a z hz,one_pow,one_mul] at eq
    exact (add_eq_left.mp eq.symm)
  filter_upwards [ball_mem_nhds (0 : Point) hε_pos,hn] with x hx hx'
  exact hC (β := W.β) (f := f') (d := b₀)
    (L := fun a p => W.ℓ (χ p.1) a (spinMobius (B p.1) a p.2))
    (K := fun a i p => spinMobiusMult (B p.1) a p.2 * k_W (χ p.1) a (spinMobius (B p.1) a p.2) i)
    (t := tFactor) hW.1.1.1 hOrdPull.1.1.1 hOrdPull.1.1.2.1 diag hE2
    (fun a => (hU'_sub a).2) hO'_sub htF_diff (fun a z hz => (htF_base a z hz).2)
    hTE (hLamQ_sl false) hd hL hK hβ x hx hx'

private lemma qpoSphere (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
    (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3 := by
  rw [mem_sphere, dist_zero_right] at hz
  rw [hz]
  norm_num

private lemma qpoAnalytic (hoc : T_holo_circle_integral_differentiable) (hos : T_holo_osgood)
    {k : ℕ} {p : GenerationParam k} {r : ℝ}
    (F : (GenerationParam k × MPt) × ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ
      {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3})) (B : Fin 4 → SpinIndex) :
    AnalyticOnNhd ℂ (fun t : GenerationParam k × MPt =>
      e1Spin4Contour (fun u => F (t,u.2)) t.2 B) (ball (p,(0 : MPt)) r) := by
  let U := ball (p,(0 : MPt)) r
  let w := fun ζ : ℂ => ∏ i : Fin 4, e1AlphaPiLow false ζ (B i)
  have hw : Continuous w := by
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases h : B i = 0
    · simp only [e1AlphaPiLow, Bool.false_eq_true, ↓reduceIte,h]
      exact continuous_const
    · simp only [e1AlphaPiLow, Bool.false_eq_true, ↓reduceIte,h]
      exact continuous_id
  have hs : U ×ˢ sphere (0 : ℂ) |(1 : ℝ)| ⊆ U ×ˢ
      {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3} := by
    rw [abs_one]
    exact fun y hy => ⟨hy.1,qpoSphere _ hy.2⟩
  have H := hoc _ U (fun t z => w z * F (t,z)) 0 1 isOpen_ball
    ((hw.comp continuous_snd).continuousOn.mul (hF.continuousOn.mono hs))
    (fun z hz => (differentiableOn_const _).mul
      (hF.comp (differentiableOn_id.prodMk (differentiableOn_const z))
        (fun t ht => hs (show (t,z) ∈ _ from ⟨ht,hz⟩))))
  exact hos _ U _ isOpen_ball ((differentiableOn_const _).mul H)

theorem S_7_4_joint_incidence_quotient_v4_v1
    (hOrdEq : T_2_3_ordinary_comparable_equiv)
    (hB1 : T_7_1_ordinary_transport_identity_v4)
    (hE2Bridge : T_7_2_short_leaf_e2_bridge)
    (hM : T_7_4_ordinary_counits_and_cross_inverses)
    (hC : T_7_1_incidence_quotient_contour_v4) (hRig : T_7_2_quotient_contour_rigidity)
    (hsp : T_7_1_second_spin_germ_v4)
    (hspl : T_7_1_joint_incidence_split_v4)
    (hfr : T_7_1_selected_normal_frame_germ_v4)
    (hml : T_2_4_metric_level) (hos : T_holo_osgood) (hoc : T_holo_circle_integral_differentiable) :
    T_7_4_joint_incidence_quotient_v4 := by
  classical
  intro k ι Ω U W l g hW hU hsub hg hd hw
  choose! g₀ h ρ E χ A B E₁ u l' Ψ hf using
    fun q (hq : q ∈ U) => v4_read_quotient hOrdEq hB1 hE2Bridge hM hC hRig (W q) (hw q hq).1
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hs,_,hN,_,eh,em,ha,z,d,b,_⟩ := hf q hq
    have he := (hw q hq).2.2 _ hs
    have hi : IsMarkedEinsteinGerm (l q) (h q) := by
      have m := ball_mem_nhds (0 : MPt) hN.1
      exact ⟨(hN.2.2 _ (mem_ball_self hN.1)).1,
        eventually_of_mem m (fun x hx => (hN.2.2 x hx).2.2.1),hN.2.1,
        eventually_of_mem m (fun x hx => (hN.2.2 x hx).2.2.2.1)⟩
    exact ⟨eh.trans (((hml (l q)).2.2.2 (h q) (g q) hi (hw q hq).2.1
      ⟨χ q,ha,z,d,(OriginalAnalyticFormalRealization.pullback_congr_germ _ _ _ ha z he.symm).trans b⟩).1),em⟩
  · intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hZ,_⟩ := hf p hp
    intro Z h₂ ρ₂ E₂ R₂ r₂ ε₂ H₂ Γ₂ hn hl hm hz
    exact (hZ Z h₂ ρ₂ E₂ R₂ r₂ ε₂ H₂ Γ₂ hn hl hm hz).2.2
  intro p hp
  obtain ⟨X,M,hX,hM,eq⟩ := hfr p g h l ρ E χ (hg p hp) (hd p hp) (by
    filter_upwards [hU.mem_nhds hp] with q hq
    obtain ⟨hs,_,hN,hR,_,_,ha,z,d,b,_⟩ := hf q hq
    have he := (hw q hq).2.2 _ hs
    exact ⟨(hw q hq).2.1.2.2.1,hN,hR,ha,z,d,
      (OriginalAnalyticFormalRealization.pullback_congr_germ _ _ _ ha z he.symm).trans b⟩)
  obtain ⟨b,hb,eb⟩ := hsp W hW.1 p (hsub hp) X M B hX hM (by
    filter_upwards [hU.mem_nhds hp,eq] with q hq e
    obtain ⟨_,_,_,_,_,_,ha,z,_,_,b0,ba,ab,hmark,_⟩ := hf q hq
    refine ⟨e.self_of_nhds.1.trans z,b0,fun i j => (ba i j).continuousAt,?_⟩
    have ht := ha.continuousAt.tendsto
    rw [z] at ht
    filter_upwards [e,ab,ht.eventually hmark] with x ex ax mx
    refine ⟨E₁ q (χ q x),A q x,u q (χ q x),l' q (χ q x),ax.1,ax.2.1,ex.2.trans ax.2.2,?_⟩
    rw [ex.1]
    exact mx.2)
  obtain ⟨r,F,d,V,hr,hv,hc,hdF,hdB,hs⟩ := hspl W hW p (hsub hp) X b
    (fun q x => l' q (χ q x)) hX hb (by
      filter_upwards [hU.mem_nhds hp,eq,eb] with q hq e e'
      obtain ⟨_,_,_,_,_,_,ha,z,_,_,b0,_,_,hmark,_⟩ := hf q hq
      refine ⟨e.self_of_nhds.1.trans z,e'.self_of_nhds.trans b0,?_⟩
      have ht := ha.continuousAt.tendsto
      rw [z] at ht
      filter_upwards [e,ht.eventually hmark] with x ex mx
      rw [ex.1]
      exact ⟨mx.1,mx.2.2.1⟩)
  have hread : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
      Ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i := by
    filter_upwards [hU.mem_nhds hp,eq,eb,hs,ball_mem_nhds p hr] with q hq e e' he hqp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hx⟩ := hf q hq
    filter_upwards [e,e',he,hx,ball_mem_nhds (0 : MPt) hr] with x ex bx de hx' hxr
    have hqx : (q,x) ∈ ball (p,(0 : MPt)) r := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt hqp hxr
    intro J
    apply hx' (fun z => F ((q,x),z)) (fun a i z => d a i ((q,x),z))
      (fun a i => (fun z => ((q,x),z)) ⁻¹' V a i)
    · intro a i
      refine ⟨(hv a i).1.preimage (continuous_const.prodMk continuous_id),fun z hz => ?_⟩
      have hn := (hv a i).2 ((q,x),z) hz
      dsimp only at hn ⊢
      rw [ex.1,bx] at hn
      exact hn
    · exact fun a z hz => hc a _ hqx z hz
    · exact hdF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨hqx,qpoSphere _ hz⟩)
    · exact fun a i => (hdB a i).comp ((differentiableOn_const (q,x)).prodMk differentiableOn_id)
        (fun _ hz => hz)
    · intro a i j z hi hj
      have h₁ := de.1 a i j z hi hj
      dsimp only at h₁ ⊢
      rw [ex.1,bx] at h₁
      exact h₁
    · intro i j z hz hz' hi hj
      have h₂ := de.2 i j z hz hz' hi hj
      dsimp only at h₂ ⊢
      rw [ex.1,bx] at h₂
      exact h₂
  refine ⟨fun t B' => e1Spin4Contour (fun u => F (t,u.2)) t.2 B',?_,?_,
    X,b,(fun q x => l' q (χ q x)),hX,hb,?_,r,F,d,V,hr,hv,hc,hdF,hdB,hs,hread⟩
  · filter_upwards [ball_mem_nhds (p,(0 : MPt)) hr] with t ht
    exact fun B' => qpoAnalytic hoc hos F hdF B' t ht
  · filter_upwards [hU.mem_nhds hp,hread] with q hq e
    exact ⟨hq,e.mono (fun x ex => funext fun i => (ex i).symm)⟩
  filter_upwards [hU.mem_nhds hp,eq,eb] with q hq e e'
  obtain ⟨_,_,_,_,_,_,ha,z,_,_,b0,_,_,hmark,_⟩ := hf q hq
  refine ⟨e.self_of_nhds.1.trans z,e'.self_of_nhds.trans b0,?_⟩
  have ht := ha.continuousAt.tendsto
  rw [z] at ht
  filter_upwards [e,ht.eventually hmark] with x ex mx
  rw [ex.1]
  exact ⟨mx.1,mx.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
