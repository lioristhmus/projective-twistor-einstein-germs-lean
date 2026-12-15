module

public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_param_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_laurent_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_normal_cochain_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_comparison_naturality_and_root_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_selected_normal_frame_germ_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_common_parameter_germ_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_family_einstein_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_joint_negative_field_bound_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_restrict_decoded_representative_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_scaled_negative_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_einstein_registration_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_bounded_input_registration_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_registered_forms_joint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_incidence_quotient_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

private lemma odgEq {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ}
    (heq : ψ₁ =ᶠ[𝓝 (0 : Point)] ψ₂) :
    negMasslessFreeRecord ψ₁ = negMasslessFreeRecord ψ₂ := by
  funext r
  unfold negMasslessFreeRecord
  congr 1
  funext u p
  unfold negMasslessArray
  have hev : (fun x => ψ₁ x (fun i => u (Sum.inr i))) =ᶠ[𝓝 (0 : Point)]
      fun x => ψ₂ x (fun i => u (Sum.inr i)) :=
    heq.mono fun x hx => congrFun hx _
  rw [(hev.iteratedFDeriv ℂ r).eq_of_nhds]

private lemma odgRep (c : T_7_4_ordinary_counits_and_cross_inverses)
    {ι : Type} (Z : OrdinaryTuple ι) {Λ : ℂ} (hz : IsOrdinaryTuple Λ Z) :
    let d := ordinaryTupleDecodeInput Λ Z
    IsOriginalInput d ∧ d.1.2.2 = residueEncoderPlus (generationPlus d) ∧
      d.2.2.2 = residueEncoderMinus (generationMinus d) := by
  obtain ⟨_,_,hi,ep,em⟩ := c.1 Λ ι Z hz
  refine ⟨hi,?_,?_⟩
  · rw [ep]
    unfold ordinaryTupleDecodeInput ordinaryDecodeInput ordinaryEncodePlusRep
    split <;> rfl
  · rw [em]
    unfold ordinaryTupleDecodeInput ordinaryDecodeInput ordinaryEncodeMinusRep
    split <;> rfl

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4000 in
private theorem oj_reg
    (hE : T_7_1_ordinary_family_einstein_v1)
    (hL : T_7_4_joint_incidence_quotient_v4)
    (hP : T_4_1_common_parameter_germ_gluing_v1)
    (hN : T_7_1_joint_negative_field_bound_v4)
    (hR : T_2_4_restrict_decoded_representative_family_v4)
    (hC : T_7_4_ordinary_counits_and_cross_inverses)
    (hD : T_7_3_ordinary_registration)
    (hReg : T_7_3_bounded_input_registration_v5)
    (hJ : T_7_3_registered_forms_joint_v1) :
    ∀ (P : GenerationPresentation) {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W₀ : GenerationParam k → OrdinaryTuple ι),
    IsOrdinaryRepresentativeFamilyV4 Ω W₀ →
    ∀ K : Set (GenerationParam k), IsCompact K → K.Nonempty → K ⊆ Ω →
    ∃ (a : GenerationInput k) (r s : ℝ) (g : GenerationParam k → MetricField)
      (ψ₀ : GenerationParam k → Point → (Fin 4 → SpinIndex) → ℂ),
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧ a.retained = K ∧
      closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < r ∧ 0 < s ∧
      AnalyticOnNhd ℂ a.label a.base ∧
      (∀ i j, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => g y.1 y.2 i j)
        (a.base ×ˢ ball (0 : MPt) r)) ∧
      (∀ i, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => ψ₀ y.1 y.2 i)
        (a.base ×ˢ ball (0 : MPt) s)) ∧
      IsResidueHoloPlusFamily k a.base (fun p => generationPlus (a.input p)) ∧
      IsResidueHoloMinusFamily k a.base (fun p => generationMinus (a.input p)) ∧
      (∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n
        (generationPlus (a.input p) n) b j) a.base ∧
        AnalyticOnNhd ℂ (fun p => residueMinusComp n
        (generationMinus (a.input p) n) b j) a.base) ∧
      (∀ p ∈ a.base, let Z := W₀ p
        let d := ordinaryTupleDecodeInput (a.label p) Z
        IsOrdinaryTuple (a.label p) Z ∧
        IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ (g p) ∧
        a.label p = markScalarCurvature (g p) / 4 ∧
        IsMarkedEinsteinGerm (a.label p) (g p) ∧
        (a.input p).1.2.2 = d.1.2.2 ∧ (a.input p).2.2.2 = d.2.2.2 ∧
        OriginalInputEquiv (a.input p) d ∧ OriginalInputEquiv d (a.input p) ∧
        generationPlus (a.input p) = germPlusRecord (a.label p) (g p) ∧
        generationMinus (a.input p) = negMasslessFreeRecord (ψ₀ p) ∧
        ∀ {τ : Type} (A : OrdinaryTuple τ), IsOrdinaryTuple (a.label p) A →
          OriginalInputEquiv (ordinaryTupleDecodeInput (a.label p) A) (a.input p) →
          OrdinaryTupleComparable A Z ∧ OrdinaryTupleComparable Z A) ∧
      (∀ p ∈ a.base, ∃ (χ : GenerationParam k × MPt → MPt)
        (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
        (l : GenerationParam k → MPt → Bool → ℂ → ι → ℂ),
        AnalyticAt ℂ χ (p,0) ∧ (∀ i j, AnalyticAt ℂ (fun t => B t i j) (p,0)) ∧
        (∀ᶠ q in 𝓝 p,
          χ (q,0) = 0 ∧ B (q,0) = 1 ∧
          ∀ᶠ x in 𝓝 (0 : MPt),
            IsLineEmbedding (W₀ q).O (W₀ q).φ ((W₀ q).ℓ (χ (q,x))) ∧
            IsLineCentralCalibration (W₀ q).O (W₀ q).φ (W₀ q).lam (W₀ q).τ ((W₀ q).ℓ (χ (q,x))) (l q x)) ∧
      let L := fun (a : Bool) (t : GenerationParam k × MPt) (z : ℂ) =>
        (W₀ t.1).ℓ (χ t) a (spinMobius (B t) a z)
      let K := fun (a : Bool) (i : ι) (t : GenerationParam k × MPt) (z : ℂ) =>
        spinMobiusMult (B t) a z * l t.1 t.2 a (spinMobius (B t) a z) i
      let C := fun a i j (t : GenerationParam k × MPt) z =>
        (K a i t z)⁻¹ ^ 6 * (W₀ t.1).β i j (atlasCoord (W₀ t.1).φ (L a t z) i)
      ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
        (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
        (V : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
        0 < r ∧ (∀ a i, IsOpen (V a i) ∧
          ∀ u ∈ V a i, AtlasInChart (W₀ u.1.1).O (L a u.1 u.2) i) ∧
        (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ V a i) ∧
        DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
        (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) ∧
        (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
          (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
            C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
          ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
            ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
            C false i j (q,x) z - F ((q,x),z) =
              z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z)) ∧
        ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
          ψ₀ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i) ∧
      ∃ e : GenerationParam (k + 1) ≃L[ℂ] (GenerationParam k × ℂ),
        let b := scaledNegativeInputV1 a e
        IsGenerationInput b ∧ IsBoundedGenerationInput b ∧
        (∀ p ∈ a.base, ∀ t ∈ ball (0 : ℂ) 2,
          e.symm (p,t) ∈ b.base ∧ b.label (e.symm (p,t)) = a.label p ∧
          generationPlus (b.input (e.symm (p,t))) = generationPlus (a.input p) ∧
          generationMinus (b.input (e.symm (p,t))) = fun r => t • generationMinus (a.input p) r) ∧
        (∃ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc) ∧
        ∀ Wc : CartanGenerationWitness (k + 1), IsCartanGenerationWitness P b Wc →
        ∀ Tc : ℝ, 1 ≤ Tc → Tc < Wc.Tb →
          let W := a.base ×ˢ ball (0 : ℂ) Wc.Tb
          let K := a.retained ×ˢ closedBall (0 : ℂ) Tc
          let Λ := fun q : GenerationParam k × ℂ => q.2 * a.label q.1
          let g := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.metric (e.symm (q.1,t)) q.2
          let E := fun (q : GenerationParam k × ℂ) (t : ℂ) => Wc.frame (e.symm (q.1,t)) q.2
          let ψ := fun q => linearizedNegWeyl (Λ q) (g q) (E q)
          (∀ q ∈ W, ∀ t ∈ ball (0 : ℂ) 2,
            IsMarkedNormalEinsteinOn (Λ q) (g q t) Wc.radius ∧
            IsRadialFrameOn (g q t) Wc.radius (E q t) ∧
            germPlusRecord (Λ q) (g q t) = (fun r => q.2 • generationPlus (a.input q.1) r) ∧
            germMinusRecord (Λ q) (g q t) = fun r => t • q.2 • generationMinus (a.input q.1) r) ∧
          (∀ B, AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × Point => ψ q.1 q.2 B) (W ×ˢ ball (0 : Point) Wc.radius)) ∧
          (∀ q ∈ W,
            (∀ x ∈ ball (0 : Point) Wc.radius, ∀ A B C D : SpinIndex,
              negativeWeylSpinor (Λ q) (g q 0) (E q 0) x A B C D = 0) ∧
            IsNegMasslessOn (g q 0) (E q 0) Wc.radius (ψ q) ∧
            negMasslessFreeRecord (ψ q) = fun r => q.2 • generationMinus (a.input q.1) r) ∧
          ∃ Z : GenerationParam k × ℂ → OrdinaryTuple Bool,
            HasEinsteinRegistrationFamilyV1 W K Λ (fun q => g q 0) Wc.radius (fun q => E q 0) ψ Z ∧
            (∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ a : Bool, ∀ z : ℂ, ‖z‖ ≤ 1 → (Z q).κ a z a = 1) ∧
            (∃ (J : Set (GenerationParam k)) (O : Set (Fin 3 → ℂ)),
              IsOpen J ∧ a.retained ⊆ J ∧ J ⊆ a.base ∧
              IsOpen O ∧ (∀ ζ : ℂ, (5 / 4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5 / 4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
              AnalyticOnNhd ℂ (fun q : GenerationParam k × (Fin 3 → ℂ) => (Z (q.1,1)).β false true q.2)
                (J ×ˢ O) ∧
              (∀ C : Set (Fin 3 → ℂ), IsCompact C → C ⊆ O →
                ∃ L : ℝ, ∀ p ∈ a.retained, ∀ z ∈ C, ‖(Z (p,1)).β false true z‖ ≤ L) ∧
              ∀ p ∈ J,
                let A := Z (p,1)
                O ⊆ A.O false true ∧
                IsOrdinaryTuple (a.label p) A ∧
                IsOrdinaryRegisteredObj (a.label p) (a.input p) A ∧
                IsOriginalInput (ordinaryTupleDecodeInput (a.label p) A) ∧
                generationPlus (ordinaryTupleDecodeInput (a.label p) A) = generationPlus (a.input p) ∧
                generationMinus (ordinaryTupleDecodeInput (a.label p) A) = generationMinus (a.input p) ∧
                OriginalInputEquiv (ordinaryTupleDecodeInput (a.label p) A) (a.input p) ∧
                OriginalInputEquiv (a.input p) (ordinaryTupleDecodeInput (a.label p) A) ∧
                OrdinaryTupleComparable A (ordinaryRegister (a.label p) (a.input p)) ∧
                OrdinaryTupleComparable (ordinaryRegister (a.label p) (a.input p)) A ∧
                OrdinaryTupleComparable A (W₀ p) ∧ OrdinaryTupleComparable (W₀ p) A ∧
                ∀ x ∈ ball (0 : Point) (min s Wc.radius), ψ₀ p x = ψ (p,1) x) ∧
            ∃ (I : Set (GenerationParam k × ℂ)) (U : Bool → Set (Fin 3 → ℂ)) (O : Set (Fin 3 → ℂ)),
              IsOpen I ∧ K ⊆ I ∧ I ⊆ W ∧ (∀ a, IsOpen (U a)) ∧ IsOpen O ∧
              (∀ a : Bool, ∀ ζ ∈ closedBall (0 : ℂ) (11 / 10 : ℝ), (![0,0,ζ] : Fin 3 → ℂ) ∈ U a) ∧
              (∀ ζ : ℂ, (5/4 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 5/4 → (![0,0,ζ] : Fin 3 → ℂ) ∈ O) ∧
              (∀ p ∈ I, (∀ a, U a ⊆ (Z p).U a) ∧ O ⊆ (Z p).O false true ∧
                ∀ z ∈ O, (Z p).φ false true z ∈ U true) ∧
              AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).φ false true q.2) (I ×ˢ O) ∧
              AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).lam false true q.2) (I ×ˢ O) ∧
              AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).β false true q.2) (I ×ˢ O) ∧
              ∀ a : Bool,
                (∀ p ∈ I, ∀ z ∈ U a,
                  (∀ j : Fin 3, (Z p).τ a z (Pi.single j 1) =
                    alphaThetaForm (g p 0) (E p 0) a (alphaSection a z) (alphaSectionVec a j)) ∧
                  (Z p).aK a z = (if a then (1 : ℂ) else -1) * ((E p 0 (alphaSection a z).1)⁻¹).det *
                    (alphaFreeMinor (E p 0) a (alphaSection a z)).det) ∧
                (∀ j : Fin 3, AnalyticOnNhd ℂ
                  (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).τ a q.2 (Pi.single j 1)) (I ×ˢ U a)) ∧
                AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Fin 3 → ℂ) => (Z q.1).aK a q.2) (I ×ˢ U a) := by
  classical
  intro P k ι Ω W hW K hK he hsub
  obtain ⟨a,r,g,ha,hb,hrK,hcl,_,hr,hl,hg,_,hd,hw,C,R,hC₀,hR₀,hB,hpos⟩ :=
    hE W hW.1 K hK he hsub
  have hK₀ : K ⊆ a.base := hrK ▸ ha.2.2.2.1
  have hsub₀ : a.base ⊆ Ω := subset_closure.trans hcl
  have hb0 : (0 : MPt) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨φ,hrc,hlook,hFit⟩ := hL W a.label g hW ha.1 hsub₀
    (fun q h i j => hg i j _ ⟨h,hb0⟩)
    (fun q h => eventually_of_mem ((ha.1.prod isOpen_ball).mem_nhds
      (show (q,(0 : MPt)) ∈ a.base ×ˢ ball 0 r from ⟨h,hb0⟩))
        (fun z hz => hd _ hz.1 _ hz.2))
    (fun q h => ⟨(hw q h).1,(hw q h).2.2.2.2.2.1,(hw q h).2.2.1⟩)
  obtain ⟨V,s,H,hV,hKV,hV₀,hs,hH,hφ⟩ := hP φ (Ω := a.base) (fun p hp => by
    obtain ⟨F,hF,heq,_⟩ := hFit p hp
    exact ⟨F,hF,heq⟩) K hK hK₀
  obtain ⟨U,hU,hKU,hUV,hUc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  have h₁ : U ⊆ V := subset_closure.trans hUV
  have h₂ : U ⊆ a.base := h₁.trans hV₀
  let ψ := fun p x => H (p,x)
  let d := fun p => ordinaryTupleDecodeInput (a.label p) (W p)
  have hrecords (p) (hp : p ∈ U) :
      generationPlus (d p) = germPlusRecord (a.label p) (g p) ∧
      generationMinus (d p) = negMasslessFreeRecord (ψ p) := by
    obtain ⟨e,f⟩ := hrc p (h₂ hp)
    exact ⟨e,f.trans (odgEq (hφ p (h₁ hp))).symm⟩
  obtain ⟨hminus,C',R',hc',hr',hnb⟩ := hN ψ hUc hUV hs hH
  have an (n b j) :
      AnalyticOnNhd ℂ (fun p => residuePlusComp n (generationPlus (d p) n) b j) U ∧
      AnalyticOnNhd ℂ (fun p => residueMinusComp n (generationMinus (d p) n) b j) U := by
    constructor
    · intro p hp
      apply (hpos n b j p (h₂ hp)).congr
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [(hrecords q hq).1]
    · intro p hp
      apply (hminus n b j p (h₁ hp)).congr
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [(hrecords q hq).2]
  have hplus : IsResidueHoloPlusFamily k U (fun p => generationPlus (d p)) := by
    refine ⟨hU,⟨C,R,hC₀,hR₀,?_⟩,fun n b j => (an n b j).1.differentiableOn⟩
    intro p hp n
    have h := h₂ hp
    obtain ⟨_,_,_,_,_,_,ep,_⟩ := hw p h
    change residueEvNormPlus n (generationPlus (d p) n) ≤ _
    rw [(hrecords p hp).1,← ep]
    exact hB p h n
  have hm : IsResidueHoloMinusFamily k U (fun p => generationMinus (d p)) := by
    refine ⟨hU,⟨C',R',hc',hr',?_⟩,fun n b j => (an n b j).2.differentiableOn⟩
    intro p hp n
    change residueEvNormMinus n (generationMinus (d p) n) ≤ _
    rw [(hrecords p hp).2]
    exact hnb p (subset_closure hp) n
  have hcl₀ := hUV.trans hV₀
  obtain ⟨δ,ρ,hgen,hbd,heq⟩ := hR U K a.label d hK he hKU
    (hl.differentiableOn.mono h₂)
    (by
      obtain ⟨M,hM⟩ := hUc.exists_bound_of_continuousOn (hl.continuousOn.mono hcl₀)
      exact ⟨M,fun p hp => hM p (subset_closure hp)⟩)
    (fun p hp => odgRep hC (W p) (hw p (h₂ hp)).1) hplus hm
  let b : GenerationInput k := ⟨U,K,a.label,fun p => ((δ,ρ,(d p).1.2.2),
    (δ,ρ,(d p).2.2.2)),fun _ _ => 1,fun _ _ => 1⟩
  refine ⟨b,r,s,g,ψ,hgen,hbd,rfl,hcl₀.trans hsub₀,hUc,hr,hs,hl.mono h₂,
    fun i j => (hg i j).mono (prod_mono h₂ Subset.rfl),
    fun i => (hH i).mono (prod_mono h₁ Subset.rfl),hplus,hm,an,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hz,hs₀,_,el,_,ein,_⟩ := hw p (h₂ hp)
    refine ⟨hz,hs₀,el,ein,rfl,rfl,(heq p hp).1,(heq p hp).2,(hrecords p hp).1,(hrecords p hp).2,?_⟩
    intro τ A hA ea
    have hi := (hC.1 _ _ A hA).2.2.1
    have hj := (hC.1 _ _ _ hz).2.2.1
    have e := (hD.1 _ _ hi (hgen.2.2.2.2.1 _ hp)).mp ea
    exact ⟨(hC.2.2.2.1 _ _ _ _ _ hA hz).mpr ((hD.1 _ _ hi hj).mpr e),
      (hC.2.2.2.1 _ _ _ _ _ hz hA).mpr ((hD.1 _ _ hj hi).mpr ⟨e.1.symm,e.2.symm⟩)⟩
  · intro p hp
    obtain ⟨-, -, -, X,B,l,hX,hB,hc,r₀,F,d₀,V₀,hr₀,hv,he₀,hF,hd₀,hC₁,hgerm⟩ :=
      hFit p (h₂ hp)
    refine ⟨X,B,l,hX,hB,hc,r₀,F,d₀,V₀,hr₀,hv,he₀,hF,hd₀,hC₁,?_⟩
    filter_upwards [hgerm,hU.mem_nhds hp] with q hq hq₀
    filter_upwards [hq,hφ q (h₁ hq₀)] with x hx hx₀
    exact fun i => (congrFun hx₀ i).trans (hx i)
  obtain ⟨e,ha₁,hb₁,hd₁,hWc₀,ht⟩ := hReg P k b hgen hbd
  refine ⟨e,ha₁,hb₁,hd₁,hWc₀,?_⟩
  intro Wc hWc Tc h1 hc
  obtain ⟨hsp,han,hlw,Z,hZ,hκ,J,O,hJ₀,hret₀,hsubJ,hO,hcov,hβ,hM,hj⟩ :=
    ht Wc hWc Tc h1 hc
  refine ⟨hsp,han,hlw,Z,hZ,hκ,?_,hJ _ _ _ _ _ _ _ _ _ hZ⟩
  obtain ⟨V₁,R₁,s₁,t₁,r₁,M₁,Ψ,H₁,Γ,_,_,hVW,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    I,ε,_,_,hKI,hIV,hεp,_,hFam,_,_,_,hZp⟩ := hZ
  let U₁ := J ∩ (fun p : GenerationParam k => (p,(1:ℂ))) ⁻¹' I
  have hJK : b.retained ⊆ U₁ := by
    intro p hp
    exact ⟨hret₀ hp,hKI ⟨hp,by simpa only [mem_closedBall,dist_zero_right,norm_one] using h1⟩⟩
  have hJU : U₁ ⊆ J := inter_subset_left
  refine ⟨U₁,O,hJ₀.inter (hFam.1.preimage (continuous_id.prodMk continuous_const)),
    hJK,hJU.trans hsubJ,hO,hcov,hβ.mono (prod_mono hJU Subset.rfl),hM,?_⟩
  intro p hp
  obtain ⟨hO₁,hA,hreg,hi,hp₁,hm₁,hf,hb₂,hf₀,hb₀⟩ := hj p hp.1
  have hpU : p ∈ U := hsubJ hp.1
  have hz := (hw p (h₂ hpU)).1
  have hi' := (hC.1 _ _ _ hz).2.2.1
  have eq₂ := (hD.1 _ _ hi (hgen.2.2.2.2.1 _ hpU)).mp hf
  have ef := (hD.1 _ _ hi hi').mpr eq₂
  have eb := (hD.1 _ _ hi' hi).mpr ⟨eq₂.1.symm,eq₂.2.symm⟩
  have eAZ := (hC.2.2.2.1 _ _ _ _ _ hA hz).mpr ef
  have eZA := (hC.2.2.2.1 _ _ _ _ _ hz hA).mpr eb
  refine ⟨hO₁,hA,hreg,hi,hp₁,hm₁,hf,hb₂,hf₀,hb₀,eAZ,eZA,?_⟩
  have hpI : (p,(1:ℂ)) ∈ I := hp.2
  have hpW := hVW (hIV hpI)
  obtain ⟨-, -, hphi, hℓ, hLam, -, hN₁, -, -, hCF, -⟩ := hZp (p,1) hpI
  have η := hN₁
  dsimp only at η hLam hphi
  simp only [one_mul] at η
  rw [← hphi] at hLam
  have econt := hlook p (h₂ hpU) (Z (p,1)) _ _ _ _ _ _ _ _ η hℓ hLam eAZ
  let Ψ₁ := linearizedNegWeyl ((1:ℂ) * b.label p)
    (fun t => Wc.metric (e.symm (p,t)) 1) (fun t => Wc.frame (e.symm (p,t)) 1)
  have heqg : ψ p =ᶠ[𝓝 (0 : Point)] Ψ₁ := by
    refine ((hφ p (h₁ hpU)).trans econt).trans ?_
    exact eventually_of_mem (ball_mem_nhds _ hεp)
      (fun x hx => funext fun j => hCF x hx j)
  let D := ball (0 : Point) (min s Wc.radius)
  have hd₀ : (0 : Point) ∈ D := mem_ball_self (lt_min hs (hlw (p,1) hpW).2.1.1)
  intro x hx
  funext i
  have a₁ : AnalyticOnNhd ℂ (fun x => ψ p x i) D := by
    intro y hy
    exact (hH i (p,y) ⟨h₁ hpU,ball_subset_ball (min_le_left s Wc.radius) hy⟩).comp
      (analyticAt_const.prod analyticAt_id)
  have a₂ : AnalyticOnNhd ℂ (fun x => Ψ₁ x i) D := by
    intro y hy
    exact (han i ((p,1),y) ⟨hpW,ball_subset_ball (min_le_right s Wc.radius) hy⟩).comp
      (analyticAt_const.prod analyticAt_id)
  exact a₁.eqOn_of_preconnected_of_eventuallyEq a₂ (convex_ball _ _).isPreconnected hd₀
    (heqg.mono (fun _ hy => congrFun hy i)) hx

private theorem onc_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem onc_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hqp := onc_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 i := by rw [hqp.2]; exact hi
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 i q.2 hqp.1 h1
  exact ⟨h2.1, by dsimp only [atlasCoord]; rw [← h2.2, hqp.2]⟩

private theorem onc_atlasInChart_transition {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j :=
  onc_atlasSame_inChart hA (p := p) (q := (i, atlasCoord φ p i)) ⟨hi, rfl⟩ hj

private theorem onc_isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {f : E → ι × (Fin n → ℂ)} {x : E} {i j : ι}
    (hA : IsHoloAtlas n U O φ) (hf : IsAtlasHolAt O φ f x j) (hi : AtlasInChart O (f x) i) :
    IsAtlasHolAt O φ f x i := by
  have hxj : AtlasInChart O (f x) j := hf.1.self_of_nhds
  have hji : atlasCoord φ (f x) j ∈ O j i := (onc_atlasInChart_transition hA hxj hi).1
  have hmem : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) j ∈ O j i :=
    hf.2.continuousAt.eventually ((hA.2.1 j i).1.mem_nhds hji)
  have hni : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) i ∧
      atlasCoord φ (f y) i = φ j i (atlasCoord φ (f y) j) := by
    filter_upwards [hf.1, hmem] with y hyj hyji
    have htr := hA.2.2.2.2.2.2.1 (f y).1 j i (f y).2 hyj hyji
    exact ⟨htr.1, by dsimp only [atlasCoord]; exact htr.2.symm⟩
  refine ⟨hni.mono fun _ h => h.1, ?_⟩
  have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (f x) j) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hji)
  exact (hφ_diff.comp x hf.2).congr_of_eventuallyEq (hni.mono fun _ h => h.2)

set_option maxHeartbeats 1700000 in
private lemma onc_witness (hNat : T_7_1_comparison_naturality_and_root_lift)
    (osg : T_holo_osgood) {ι : Type} {Λ : ℂ}
    (A : OrdinaryTuple Bool) (Z₀ : OrdinaryTuple ι) (h g : MetricField)
    (ha : IsOrdinaryTuple Λ A) (hz : IsOrdinaryTuple Λ Z₀)
    (hn : IsOrdinaryPhysicalScale A.O A.φ A.ℓ A.lam A.aK A.τ h)
    (hg : IsOrdinaryPhysicalScale Z₀.O Z₀.φ Z₀.ℓ Z₀.lam Z₀.aK Z₀.τ g)
    (hc : OrdinaryTupleComparable A Z₀) :
    ∃ Y : MPt → MPt, IsFixedMarkIsometryVia Y h g ∧
    ∀ X : MPt → MPt, X =ᶠ[𝓝 (0 : MPt)] Y →
    IsFixedMarkIsometryVia X h g ∧
    ∃ (V : Bool → Set (Fin 3 → ℂ)) (V' : ι → Set (Fin 3 → ℂ))
      (f : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)) (f' : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ))
      (L v : Bool → ι → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd A.U A.O A.φ V {p | ∃ a ζ, p = A.ℓ 0 a ζ} ∧
      IsAtlasNbhd Z₀.U Z₀.O Z₀.φ V' {q | ∃ a ζ, q = Z₀.ℓ 0 a ζ} ∧
      IsAtlasMapOn A.O A.φ Z₀.O Z₀.φ V f ∧ IsAtlasMapOn Z₀.O Z₀.φ A.O A.φ V' f' ∧
      (∀ y z, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z → AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y) ∧
      (∀ y z, AtlasMapsTo Z₀.O Z₀.φ A.O A.φ V' f' z y → AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f y z) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∃ d : Bool → ℂ → Bool × ℂ, ∀ a ζ,
        AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ x a ζ) (Z₀.ℓ (X x) (d a ζ).1 (d a ζ).2)) ∧
      (∀ a ζ, AtlasMapsTo A.O A.φ Z₀.O Z₀.φ V f (A.ℓ 0 a ζ) (Z₀.ℓ 0 a ζ)) ∧
      let D := fun a i => {y | y ∈ V a ∧ AtlasInChart Z₀.O (f (a,y)) i}
      let F := fun a i y => atlasCoord Z₀.φ (f (a,y)) i
      (∀ a i, IsOpen (D a i) ∧ AnalyticOnNhd ℂ (F a i) (D a i) ∧
        AnalyticOnNhd ℂ (L a i) (D a i) ∧ AnalyticOnNhd ℂ (v a i) (D a i) ∧
        AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) ∧
        ∀ C, IsCompact C → C ⊆ D a i → ∃ M : ℝ, ∀ y ∈ C,
          ‖v a i y‖ ≤ M ∧ ‖(L a i y)⁻¹ ^ 6 * v a i y‖ ≤ M) ∧
      (∀ a b i j y z, y ∈ D a i → z ∈ D b j → AtlasSame A.O A.φ (a,y) (b,z) →
        L b j z * A.lam a b y = Z₀.lam i j (F a i y) * L a i y) ∧
      (∀ a i, ∀ y ∈ D a i, L a i y ≠ 0 ∧
        Z₀.aK i (F a i y) * (transJac (F a i) y).det = L a i y ^ 4 * A.aK a y ∧
        ∀ w, Z₀.τ i (F a i y) (fderiv ℂ (F a i) y w) = L a i y ^ 2 * A.τ a y w) ∧
      (∀ c ζ a i, AtlasInChart A.O (A.ℓ 0 c ζ) a →
        atlasCoord A.φ (A.ℓ 0 c ζ) a ∈ D a i → AtlasInChart Z₀.O (Z₀.ℓ 0 c ζ) i →
        A.κ c ζ a = L a i (atlasCoord A.φ (A.ℓ 0 c ζ) a) * Z₀.κ c ζ i) ∧
      ∀ a b i j y, y ∈ A.O a b → y ∈ D a i → A.φ a b y ∈ D b j →
        let z := A.φ a b y
        A.β a b y - L a i y ^ 6 * Z₀.β i j (F a i y) =
          A.lam a b y ^ 6 * v b j z - v a i y ∧
        (L a i y)⁻¹ ^ 6 * A.β a b y - Z₀.β i j (F a i y) =
          Z₀.lam i j (F a i y) ^ 6 * ((L b j z)⁻¹ ^ 6 * v b j z) -
            (L a i y)⁻¹ ^ 6 * v a i y := by
  obtain ⟨Y,V,V',f,f',L,v,hY,h0,hid,hV,hV',hf,hf',hr,hl,hline,hcen,hd,htrans,hpres,hcal,hβ⟩ := hc
  have hpb := hNat.1 ha.1 hz.1 hn hg hY h0 hid hV hV' hf hf' hr hl hline hcen
    (fun i j => (hd i j).1) htrans hpres
  refine ⟨Y,⟨hY,h0,hid,hpb⟩,?_⟩
  intro X hX
  refine ⟨⟨hY.congr hX.symm,hX.eq_of_nhds.trans h0,hid.congr_of_eventuallyEq hX,?_⟩,
    V,V',f,f',L,v,hV,hV',hf,hf',hr,hl,?_,hcen,?_⟩
  · filter_upwards [hX,(show fderiv ℂ X =ᶠ[𝓝 (0 : MPt)] fderiv ℂ Y from hX.fderiv),hpb] with x he he' hp
    unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian at hp ⊢
    rw [he,he']
    exact hp
  · filter_upwards [hX,hline] with x hx hx'
    rw [hx]
    exact hx'
  intro D F
  refine ⟨?_,fun a b i j y z hy hz' e => htrans a b i j y z hy.1 hz'.1 e hy.2 hz'.2,
    fun a i y hy => hpres a i y hy.1 hy.2,
    fun c ζ a i ha' hy hi => hcal c ζ a i ha' hy.1 hy.2 hi,?_⟩
  · intro a i
    have hvis (y) (hy : y ∈ D a i) :
        IsAtlasHolAt Z₀.O Z₀.φ (fun t => f (a,t)) y i := by
      obtain ⟨j,hj⟩ := hf.2 (a,y) hy.1
      exact onc_isAtlasHolAt_change_chart hz.1.1.1 hj hy.2
    have ho : IsOpen (D a i) := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      filter_upwards [(hV.1 a).1.mem_nhds hy.1,(hvis y hy).1] with z h₁ h₂
      exact ⟨h₁,h₂⟩
    have hL := osg _ _ (L a i) ho (hd a i).1
    have hv := osg _ _ (v a i) ho (hd a i).2
    have hi : AnalyticOnNhd ℂ (fun y => (L a i y)⁻¹ ^ 6 * v a i y) (D a i) :=
      fun y hy => (((hL y hy).inv (hpres a i y hy.1 hy.2).1).pow 6).mul (hv y hy)
    refine ⟨ho,?_,hL,hv,hi,?_⟩
    · intro y hy
      refine AnalyticAt.pi fun c => osg _ _ (fun z => F a i z c) ho ?_ y hy
      intro z hz'
      exact ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp z
        (hvis z hz').2).differentiableWithinAt
    · intro C hc hs
      obtain ⟨u,hu⟩ := hc.exists_bound_of_continuousOn (hv.continuousOn.mono hs)
      obtain ⟨w,hw⟩ := hc.exists_bound_of_continuousOn (hi.continuousOn.mono hs)
      exact ⟨max u w,fun y hy =>
        ⟨(hu y hy).trans (le_max_left _ _),(hw y hy).trans (le_max_right _ _)⟩⟩
  · intro a b i j y ho hy hz'
    let z := A.φ a b y
    have h₁ := (hpres a i y hy.1 hy.2).1
    have h₂ := (hpres b j z hz'.1 hz'.2).1
    have eq := hβ a b i j y ho hy.1 hz'.1 hy.2 hz'.2
    have et : L b j z * A.lam a b y = Z₀.lam i j (F a i y) * L a i y :=
      htrans a b i j y z hy.1 hz'.1 ⟨ho,rfl⟩ hy.2 hz'.2
    have er : (L a i y)⁻¹ * A.lam a b y = Z₀.lam i j (F a i y) * (L b j z)⁻¹ := by
      field_simp
      linear_combination et
    refine ⟨eq,?_⟩
    calc
      _ = (L a i y)⁻¹ ^ 6 * (A.β a b y - L a i y ^ 6 * Z₀.β i j (F a i y)) := by
        field_simp
      _ = (L a i y)⁻¹ ^ 6 * (A.lam a b y ^ 6 * v b j z - v a i y) :=
        congrArg _ eq
      _ = _ := by
        rw [mul_sub,← mul_assoc,← mul_pow,er,mul_pow,mul_assoc]

private lemma onc_isometries (hN : T_7_1_selected_normal_frame_germ_v4)
    (hP : T_4_1_common_parameter_germ_gluing_v1)
    {k : ℕ} (l : GenerationParam k → ℂ) (g h : GenerationParam k → MetricField)
    (E : GenerationParam k → Point → Matrix Index Index ℂ)
    (Y : GenerationParam k → MPt → MPt)
    {r ρ : ℝ} {U K : Set (GenerationParam k)} (hU : IsOpen U) (hK : IsCompact K) (hk : K ⊆ U)
    (hr : 0 < r)
    (hg : ∀ i j, AnalyticOnNhd ℂ (fun t : GenerationParam k × MPt => g t.1 t.2 i j)
      (U ×ˢ ball (0 : MPt) r))
    (hstd : ∀ p ∈ U, IsMarkedEinsteinGerm (l p) (g p) ∧
      IsMarkedNormalEinsteinOn (l p) (h p) ρ ∧ IsRadialFrameOn (h p) ρ (E p) ∧
      IsFixedMarkIsometryVia (Y p) (h p) (g p)) :
    ∃ (J : Set (GenerationParam k)) (R : ℝ) (χ : GenerationParam k × MPt → MPt),
      IsOpen J ∧ K ⊆ J ∧ J ⊆ U ∧ 0 < R ∧
      AnalyticOnNhd ℂ χ (J ×ˢ ball (0 : MPt) R) ∧
      (∃ M : ℝ, ∀ p ∈ K, ∀ x ∈ closedBall (0 : MPt) (R/2), ‖χ (p,x)‖ ≤ M) ∧
      ∀ p ∈ J, (fun x => χ (p,x)) =ᶠ[𝓝 (0 : MPt)] Y p := by
  have hz : (0 : MPt) ∈ ball 0 r := mem_ball_self hr
  have hlocal (p) (hp : p ∈ U) :
      ∃ F : GenerationParam k × MPt → MPt,
        (∀ᶠ s in 𝓝 (p,(0 : MPt)), ∀ i, AnalyticAt ℂ (fun z => F z i) s) ∧
        (∀ᶠ q in 𝓝 p, q ∈ U ∧ (fun x => F (q,x)) =ᶠ[𝓝 (0 : MPt)] Y q) := by
    have h0 : (g p 0).det ≠ 0 := by
      rw [(hstd p hp).1.2.2.1]
      intro hdet
      have hm : (FixedTangent.metric * FixedTangent.metric).det = 1 := by
        rw [metric_mul_self,Matrix.det_one]
      rw [Matrix.det_mul,hdet,zero_mul] at hm
      exact zero_ne_one hm
    have ha (i j) := hg i j (p,0) ⟨hp,hz⟩
    have hdet := (AnalyticMatrixInverse.analyticAt_det
      (fun t : GenerationParam k × MPt => g t.1 t.2) ha).continuousAt.eventually_ne h0
    have hs : ∀ᶠ t : GenerationParam k × MPt in 𝓝 (p,0),
        (g t.1 t.2).det ≠ 0 ∧ ∀ i j, g t.1 t.2 i j = g t.1 t.2 j i := by
      filter_upwards [hdet,(hU.prod isOpen_ball).mem_nhds
        (show (p,(0 : MPt)) ∈ U ×ˢ ball 0 r from ⟨hp,hz⟩)] with t ht hu
      refine ⟨ht,?_⟩
      intro i j
      have an (a b) : AnalyticOnNhd ℂ (fun x => g t.1 x a b) (ball (0 : MPt) r) :=
        fun x hx => (hg a b (t.1,x) ⟨hu.1,hx⟩).comp (analyticAt_const.prod analyticAt_id)
      exact (an i j).eqOn_of_preconnected_of_eventuallyEq (an j i)
        (convex_ball _ _).isPreconnected hz
        ((hstd t.1 hu.1).1.2.1.mono fun _ hy => hy i j) hu.2
    obtain ⟨F,_,hF,_,heq⟩ := hN p g h l (fun _ => ρ) E Y ha hs
      ((hU.eventually_mem hp).mono fun q hq => ⟨(hstd q hq).1.2.2.1,(hstd q hq).2⟩)
    refine ⟨F,?_,?_⟩
    · filter_upwards [hF.eventually_analyticAt] with t ht
      intro i
      exact ((ContinuousLinearMap.proj i : MPt →L[ℂ] ℂ).analyticAt _).comp ht
    · filter_upwards [heq,hU.eventually_mem hp] with q hq hq'
      exact ⟨hq',hq.mono fun _ e => e.1⟩
  obtain ⟨J,R,χ,hJ,hkJ,hJU,hR,hχ,heq⟩ := hP Y hlocal K hK hk
  have ha : AnalyticOnNhd ℂ χ (J ×ˢ ball (0 : MPt) R) :=
    fun y hy => AnalyticAt.pi (fun i => hχ i y hy)
  refine ⟨J,R,χ,hJ,hkJ,hJU,hR,ha,?_,heq⟩
  have hh := hK.prod (isCompact_closedBall (0 : MPt) (R/2))
  obtain ⟨M,hM⟩ := hh.exists_bound_of_continuousOn
    (ha.continuousOn.mono (prod_mono hkJ (closedBall_subset_ball (half_lt_self hR))))
  exact ⟨M,fun p hp x hx => hM (p,x) ⟨hp,hx⟩⟩


private lemma onc_weight (j : Fin 5) :
    ∃ B : Fin 4 → SpinIndex, ∀ z : ℂ,
      (∏ i : Fin 4, e1AlphaPiLow false z (B i)) = z ^ (j : ℕ) := by
  let B : Fin 4 → SpinIndex := fun i => if (i : ℕ) < (j : ℕ) then 1 else 0
  have he : ∑ i : Fin 4, (B i : ℕ) = (j : ℕ) := by fin_cases j <;> decide
  refine ⟨B,?_⟩
  intro z
  have e (i : Fin 4) : e1AlphaPiLow false z (B i) = z ^ (B i : ℕ) := by
    generalize B i = b
    fin_cases b <;> simp [e1AlphaPiLow]
  simp_rw [e,Finset.prod_pow_eq_pow_sum,he]

private lemma onc_moment (f g : ℂ → ℂ) (hf : ContinuousOn f (sphere 0 1))
    (hg : ContinuousOn g (sphere 0 1)) (x : MPt)
    (he : ∀ B, e1Spin4Contour (fun t => f t.2) x B =
      e1Spin4Contour (fun t => g t.2) x B) (j : ℕ) (hj : j < 5) :
    circleIntegral (fun z => z ^ j * (g z - f z)) 0 1 = 0 := by
  obtain ⟨B,hB⟩ := onc_weight ⟨j,hj⟩
  have e := he B
  unfold e1Spin4Contour at e
  simp_rw [hB] at e
  have non : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have u := ContinuousOn.circleIntegrable zero_le_one ((continuous_id.pow j).continuousOn.mul hf)
  have w := ContinuousOn.circleIntegrable zero_le_one ((continuous_id.pow j).continuousOn.mul hg)
  simp_rw [mul_sub]
  exact (circleIntegral.integral_sub w u).trans
    (sub_eq_zero.mpr (mul_left_cancel₀ (inv_ne_zero non) e).symm)

set_option maxHeartbeats 1300000 in
private lemma onc_laurent
    (osg : T_holo_osgood) (hoc : T_holo_circle_integral_differentiable)
    (hLaurent : T_cousin_p1_laurent_split)
    {k : ℕ} {J : Set (GenerationParam k)} (hJ : IsOpen J)
    {p : GenerationParam k} (hp : p ∈ J) {r₀ ε : ℝ} (hr : 0 < r₀) (hε : 0 < ε)
    (F G : (GenerationParam k × MPt) × ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball (p,(0 : MPt)) r₀ ×ˢ
      {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}))
    (hG : AnalyticOnNhd ℂ G ((J ×ˢ ball (0 : MPt) ε) ×ˢ
      {z : ℂ | (5/4 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 5/4}))
    (heq : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ B,
      e1Spin4Contour (fun u => F ((q,x),u.2)) x B =
        e1Spin4Contour (fun u => G ((q,x),u.2)) x B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₀ ∧ δ ≤ ε ∧ ball p δ ⊆ J ∧
      let Q := ball p δ ×ˢ ball (0 : MPt) δ
      let D := Q ×ˢ ball (0 : ℂ) (6/5)
      ∃ v : Bool → (GenerationParam k × MPt) × ℂ → ℂ,
        (∀ a, AnalyticOnNhd ℂ (v a) D) ∧
        (∀ C, IsCompact C → C ⊆ D → ∃ M : ℝ, ∀ t ∈ C, ∀ a, ‖v a t‖ ≤ M) ∧
        (∀ t ∈ Q, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
          G (t,z) - F (t,z) = z ^ (-6 : ℤ) * v true (t,z⁻¹) - v false (t,z)) ∧
        (∀ a (b : (GenerationParam k × MPt) × ℂ → ℂ) (V : Set ((GenerationParam k × MPt) × ℂ)),
          IsOpen V → DifferentiableOn ℂ b V →
          let hit := fun u : GenerationParam k × (Fin 3 → ℂ) =>
            ((u.1,(e1AlphaSection a u.2).1),(e1AlphaSection a u.2).2)
          let U := (ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)) ∩ hit ⁻¹' V
          AnalyticOnNhd ℂ (fun u => v a (hit u) - b (hit u)) U ∧
          ∀ C, IsCompact C → C ⊆ U → ∃ M : ℝ, ∀ u ∈ C, ‖v a (hit u) - b (hit u)‖ ≤ M) ∧
        (∀ t ∈ Q, ∀ z : ℂ, (5/6 : ℝ) < ‖z‖ → ‖z‖ < 6/5 →
          ∀ c bN bS : ℂ, c - F (t,z) = z ^ (-6 : ℤ) * bS - bN →
            G (t,z) - c = z ^ (-6 : ℤ) * (v true (t,z⁻¹) - bS) - (v false (t,z) - bN)) ∧
        ∀ a, let hit := fun u : GenerationParam k × (Fin 3 → ℂ) =>
          ((u.1,(e1AlphaSection a u.2).1),(e1AlphaSection a u.2).2)
        let U := ball p δ ×ˢ e1QuotientBox δ (11 / 10 : ℝ)
        AnalyticOnNhd ℂ (fun u => v a (hit u)) U ∧
        ∀ C, IsCompact C → C ⊆ U → ∃ M : ℝ, ∀ u ∈ C, ‖v a (hit u)‖ ≤ M := by
  obtain ⟨t,ht,ht'⟩ := Metric.mem_nhds_iff.mp (inter_mem (hJ.mem_nhds hp) heq)
  let δ := min t (min r₀ ε)
  have hδ : 0 < δ := lt_min ht (lt_min hr hε)
  have hδr : δ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hts := ball_subset_ball (x := p) (show δ ≤ t from min_le_left _ _)
  have hj : ball p δ ⊆ J := fun _ h => (ht' (hts h)).1
  refine ⟨δ,hδ,hδr,hδε,hj,?_⟩
  intro Q D
  let R := {z : ℂ | (5/4 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 5/4}
  have hQ : IsOpen Q := isOpen_ball.prod isOpen_ball
  have hf : DifferentiableOn ℂ F (Q ×ˢ R) := by
    apply hF.mono
    intro u hu
    refine ⟨?_,lt_trans (by norm_num : (4/3 : ℝ)⁻¹ < (5/4 : ℝ)⁻¹) hu.2.1,
      lt_trans hu.2.2 (by norm_num)⟩
    rw [mem_ball,Prod.dist_eq]
    exact (max_lt (mem_ball.mp hu.1.1) (mem_ball.mp hu.1.2)).trans_le hδr
  have hg : DifferentiableOn ℂ G (Q ×ˢ R) :=
    hG.differentiableOn.mono (prod_mono (prod_mono hj (ball_subset_ball hδε)) Subset.rfl)
  let Δ := fun u => G u - F u
  have hd : DifferentiableOn ℂ Δ (Q ×ˢ R) := hg.sub hf
  have hu : Q ×ˢ sphere (0 : ℂ) |(1 : ℝ)| ⊆ Q ×ˢ R := by
    rw [abs_one]
    intro u h
    have en := mem_sphere_zero_iff_norm.mp h.2
    refine ⟨h.1,?_⟩
    change (5/4 : ℝ)⁻¹ < ‖u.2‖ ∧ ‖u.2‖ < 5/4
    rw [en]
    norm_num
  have hzero (u) (h : u ∈ Q) (j : ℕ) (hj' : j < 5) :
      circleIntegral (fun z : ℂ => z ^ j * Δ (u,z)) 0 1 = 0 := by
    let M := fun y => circleIntegral (fun z : ℂ => z ^ j * Δ (y,z)) 0 1
    have hM : AnalyticOnNhd ℂ M Q := by
      refine osg _ _ M hQ (hoc _ Q (fun y z => z ^ j * Δ (y,z)) 0 1 hQ
        ((continuous_snd.pow j).continuousOn.mul (hd.continuousOn.mono hu)) ?_)
      intro z hz
      exact (differentiableOn_const _).mul (hd.comp
        (differentiableOn_id.prodMk (differentiableOn_const z))
        (fun y hy => hu (show (y,z) ∈ _ from ⟨hy,hz⟩)))
    have an : AnalyticOnNhd ℂ (fun x => M (u.1,x)) (ball (0 : MPt) δ) :=
      fun x hx => (hM (u.1,x) ⟨h.1,hx⟩).comp (analyticAt_const.prod analyticAt_id)
    have za : AnalyticOnNhd ℂ (fun _ : MPt => (0 : ℂ)) (ball (0 : MPt) δ) :=
      fun _ _ => analyticAt_const
    refine an.eqOn_of_preconnected_of_eventuallyEq za (convex_ball _ _).isPreconnected
      (mem_ball_self hδ) ?_ h.2
    filter_upwards [(ht' (hts h.1)).2,ball_mem_nhds (0 : MPt) hδ] with x hx hx'
    have sm : MapsTo (fun z : ℂ => ((u.1,x),z)) (sphere 0 1) (Q ×ˢ R) := by
      intro z hz
      exact hu ⟨⟨h.1,hx'⟩,by simpa only [abs_one] using hz⟩
    exact onc_moment (fun z => F ((u.1,x),z)) (fun z => G ((u.1,x),z))
      (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn sm)
      (hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn sm) x hx j hj'
  obtain ⟨N,S,hn,hs,he⟩ := hLaurent _ Q Δ 5 (5/4 : ℝ)⁻¹ (5/4) (5/6) (6/5)
    hQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd hzero
  rw [show (5/6 : ℝ)⁻¹ = 6/5 by norm_num] at hs
  let v := fun a : Bool => if a then S else N
  have hv (a) : AnalyticOnNhd ℂ (v a) D := by
    apply osg _ D _ (hQ.prod isOpen_ball)
    cases a
    · exact hn
    · exact hs
  have anHit (a : Bool) (u : GenerationParam k × (Fin 3 → ℂ)) :
      AnalyticAt ℂ (fun t : GenerationParam k × (Fin 3 → ℂ) =>
        ((t.1,(e1AlphaSection a t.2).1),(e1AlphaSection a t.2).2)) u := by
    have co (j : Fin 3) : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) => u.2 j) u :=
      ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
    have h₁ : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) =>
        (e1AlphaSection a u.2).1) u := by
      refine AnalyticAt.pi ?_
      rintro ⟨i,j⟩
      cases a <;> fin_cases i <;> fin_cases j <;>
        first | exact analyticAt_const | exact co 0 | exact co 1
    have h₂ : AnalyticAt ℂ (fun u : GenerationParam k × (Fin 3 → ℂ) =>
        (e1AlphaSection a u.2).2) u := by cases a <;> exact co 2
    exact (analyticAt_fst.prod h₁).prod h₂
  have hvhit (a) :
      AnalyticOnNhd ℂ (fun t : GenerationParam k × (Fin 3 → ℂ) =>
        v a ((t.1,(e1AlphaSection a t.2).1),(e1AlphaSection a t.2).2))
        (ball p δ ×ˢ e1QuotientBox δ (11/10 : ℝ)) := by
    intro u h
    have hnorm : ‖(e1AlphaSection a u.2).1‖ < δ := by
      rw [pi_norm_lt_iff hδ]
      intro idx
      rcases idx with ⟨i,j⟩
      cases a <;> fin_cases i <;> fin_cases j <;>
        simp [e1AlphaSection,e1AlphaMkPoint,h.2.1,h.2.2.1,hδ]
    have hz : (e1AlphaSection a u.2).2 = u.2 2 := by cases a <;> rfl
    have hh : ((u.1,(e1AlphaSection a u.2).1),(e1AlphaSection a u.2).2) ∈ D :=
      ⟨⟨h.1,mem_ball_zero_iff.mpr hnorm⟩,mem_ball_zero_iff.mpr (by
        rw [hz]
        exact lt_trans h.2.2.2 (by norm_num : (11/10 : ℝ) < 6/5))⟩
    exact (hv a _ hh).comp (f := fun t : GenerationParam k × (Fin 3 → ℂ) =>
      ((t.1,(e1AlphaSection a t.2).1),(e1AlphaSection a t.2).2)) (anHit a u)
  have split (u) (hu' : u ∈ Q) (z : ℂ) (h₁ : (5/6 : ℝ) < ‖z‖) (h₂ : ‖z‖ < 6/5) :
      G (u,z) - F (u,z) = z ^ (-6 : ℤ) * v true (u,z⁻¹) - v false (u,z) := he u hu' z h₁ h₂
  refine ⟨v,hv,?_,split,?_,?_,?_⟩
  · intro C hc hsub
    obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn ((hv false).continuousOn.mono hsub)
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn ((hv true).continuousOn.mono hsub)
    refine ⟨max A B,?_⟩
    intro y hy a
    cases a
    · exact (hA y hy).trans (le_max_left _ _)
    · exact (hB y hy).trans (le_max_right _ _)
  · intro a b V ho hb hit U
    have an : AnalyticOnNhd ℂ (fun t => v a (hit t) - b (hit t)) U := by
      intro t ht
      exact (hvhit a t ht.1).sub (((osg _ _ b ho hb) (hit t) ht.2).comp (f := hit) (anHit a t))
    exact ⟨an,fun C hc hs' => hc.exists_bound_of_continuousOn (an.continuousOn.mono hs')⟩
  · intro t ht z h₁ h₂ c bN bS eq
    linear_combination (split t ht z h₁ h₂) - eq
  · intro a hit U
    exact ⟨hvhit a,fun C hc hs' =>
      hc.exists_bound_of_continuousOn ((hvhit a).continuousOn.mono hs')⟩

/- Keep Z, the scaled input and the two fields. Natural pullback identifies the
particular line map of the threefold comparison. Uniqueness of initialized normal
coordinates glues these very germs. The last calculation changes the zero-cochain
frame with the inverse sixth power of that comparison's bundle map. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem S_7_4_ordinary_normal_cochain_v5_v1
    (hE : T_7_1_ordinary_family_einstein_v1)
    (hL : T_7_4_joint_incidence_quotient_v4)
    (hNb : T_7_1_joint_negative_field_bound_v4)
    (hR : T_2_4_restrict_decoded_representative_family_v4)
    (hC : T_7_4_ordinary_counits_and_cross_inverses)
    (hD : T_7_3_ordinary_registration)
    (hReg : T_7_3_bounded_input_registration_v5)
    (hJ : T_7_3_registered_forms_joint_v1)
    (hNat : T_7_1_comparison_naturality_and_root_lift)
    (hN : T_7_1_selected_normal_frame_germ_v4)
    (hP : T_4_1_common_parameter_germ_gluing_v1)
    (hoc : T_holo_circle_integral_differentiable)
    (hLaurent : T_cousin_p1_laurent_split)
    (hParam : T_e_5_param_core)
    (osg : T_holo_osgood) : T_7_4_ordinary_normal_cochain_v5 := by
  classical
  intro P k ι Ω W₀ hw K hK he hs
  obtain ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,hout⟩ := oj_reg hE hL hP hNb hR hC hD hReg hJ P W₀ hw K hK he hs
  refine ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,?_⟩
  intro Wc hc Tc ht hT' W K' Λ g E ψ
  obtain ⟨hgen,hψg,hneg,Z,hZ,hκ,⟨J,O,hJ,hKJ,hJa,hO,hcov,hβ,hM,hreg⟩,hforms⟩ :=
    hout Wc hc Tc ht hT'
  refine ⟨hgen,hψg,hneg,Z,hZ,hκ,?_,hforms⟩
  obtain ⟨V,R,s₁,t₁,r₁,M,Ψ,H,Γ,_,_,hVW,ht0,hst,_,_,_,_,_,_,hanH,_,_,_,_,_,_,_,_,_,_,_,_,
    I,ε,_,O_in,hKI,hIV,hε,_,hFam,hβin,_,_,hZp⟩ := hZ
  let U := J ∩ (fun p : GenerationParam k => (p,(1:ℂ))) ⁻¹' I
  have hU : IsOpen U := hJ.inter (hFam.1.preimage (continuous_id.prodMk continuous_const))
  have hKU : a.retained ⊆ U := by
    intro p hp'
    exact ⟨hKJ hp',hKI ⟨hp',by simpa only [mem_closedBall,dist_zero_right,norm_one] using ht⟩⟩
  let h := fun p => g (p,1) 0
  let D := fun p => E (p,1) 0
  have normal (p) (hu : p ∈ U) :
      IsMarkedNormalEinsteinOn (a.label p) (h p) Wc.radius ∧
      IsRadialFrameOn (h p) Wc.radius (D p) ∧
      let A := Z (p,1)
      IsOrdinaryPhysicalScale A.O A.φ A.ℓ A.lam A.aK A.τ (h p) := by
    obtain ⟨-, -, hphi, hℓ, hLam, -, hN₁, -⟩ := hZp (p,1) hu.2
    dsimp only at hN₁ hLam hphi hℓ
    simp only [one_mul] at hN₁
    rw [← hphi] at hLam
    refine ⟨hN₁.1,hN₁.2.1,?_⟩
    dsimp only
    rw [hℓ,hLam]
    exact hN₁.2.2.2.2.2.2.1
  choose! Y hY using fun p (hu : p ∈ U) =>
    onc_witness hNat osg (Z (p,1)) (W₀ p) (h p) (g₀ p)
      (hreg p hu.1).2.1 (hobj p (hJa hu.1)).1 (normal p hu).2.2
      (hobj p (hJa hu.1)).2.1 (hreg p hu.1).2.2.2.2.2.2.2.2.2.2.1
  have hret : IsCompact a.retained := hk.symm ▸ hK
  obtain ⟨J',rX,χ,hJ',hk',hsub',hrX,hχ,hbound,hagree⟩ :=
    onc_isometries hN hP a.label g₀ h D Y hU hret hKU hr
      (fun i j => (hg i j).mono (prod_mono (show U ⊆ a.base from inter_subset_left.trans hJa)
        Subset.rfl))
      (fun p hu => ⟨(hobj p (hJa hu.1)).2.2.2.1,(normal p hu).1,(normal p hu).2.1,(hY p hu).1⟩)
  have hsub : J' ⊆ J := hsub'.trans inter_subset_left
  refine ⟨J',O,hJ',hk',hsub.trans hJa,hO,hcov,hβ.mono (prod_mono hsub Subset.rfl),
    hM,rX,χ,hrX,hχ,hbound,?_,?_⟩
  · refine ⟨R,r₁/2,ε,(fun p => H (p,1)),(fun p => Γ (p,1)),hε,?_,?_,?_⟩
    · intro p hp'
      obtain ⟨-, -, hphi, hℓ, hLam, -, hN₁, -⟩ := hZp (p,1) (hsub' hp').2
      dsimp only at hN₁ hLam hphi
      simp only [one_mul] at hN₁
      rw [← hphi] at hLam
      exact ⟨hℓ,hLam,hN₁⟩
    · intro p hp' a z hz
      let f := fun u : (GenerationParam k × MPt) × ℂ => ((u.1.1,(1:ℂ)),(u.1.2,u.2))
      have hf : AnalyticAt ℂ f ((p,0),z) :=
        ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const).prod
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
      have h₀ : 0 < s₁ := lt_of_lt_of_le (by linarith : 0 < 4 * t₁) hst
      exact (hanH a ((p,1),(0,z)) ⟨hIV (hsub' hp').2,mem_ball_self h₀,by
        rw [mem_ball,dist_zero_right]; linarith⟩).comp (f := f) hf
    intro G
    have hcore := hParam.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFam
    have hpg := hcore.2.2.2.1 I O_in ε (5/4 : ℝ)⁻¹ (5/4) Subset.rfl le_rfl
      (by norm_num) (fun p hp' => (hFam.2.2.2.2.2.1 p hp').2.2.2.2.2.2)
      (fun p => (Z p).β false true) hβin
    have hG : AnalyticOnNhd ℂ G ((J' ×ˢ ball (0 : MPt) ε) ×ˢ
        {z : ℂ | (5/4 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 5/4}) := by
      let f := fun u : (GenerationParam k × MPt) × ℂ => ((u.1.1,(1:ℂ)),(u.1.2,u.2))
      intro u hu
      have hf : AnalyticAt ℂ f u :=
        ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const).prod
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
      exact (hpg (f u) ⟨(hsub' hu.1.1).2, hu.1.2, hu.2⟩).comp (f := f) hf
    refine ⟨hG,?_⟩
    intro p hp' r₀ F hr₀ hF hread
    refine onc_laurent osg hoc hLaurent hJ' hp' hr₀ hε F G hF hG ?_
    filter_upwards [hread,hJ'.eventually_mem hp'] with q hq hq'
    obtain ⟨-, -, -, -, -, -, -, -, -, hCF, -⟩ := hZp (q,1) (hsub' hq').2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, heq⟩ := hreg q (hsub hq')
    have hρ := (normal q (hsub' hq')).1.1
    filter_upwards [hq,ball_mem_nhds (0 : MPt) (lt_min hs₀ hρ),
      ball_mem_nhds (0 : MPt) hε] with x hx hx' hε'
    intro i
    exact (hx i).symm.trans ((congrFun (heq x hx') i).trans (hCF x hε' i).symm)
  intro p hp'
  obtain ⟨ho,ha',hr',hi,hpp,hm',hf,hrv,har,hra,haw,hwa,hfie⟩ := hreg p (hsub hp')
  refine ⟨ho,ha',hr',hi,hpp,hm',hf,hrv,har,hra,haw,hwa,hfie,?_⟩
  exact (hY p (hsub' ‹p ∈ J'›)).2 _ (hagree p ‹p ∈ J'›)

end ProjectiveTwistorEinsteinGerms.Cards
end
