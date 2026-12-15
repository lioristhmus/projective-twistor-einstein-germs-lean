module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_root_chart_selected_physical_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_same_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Lift the given physical full-spin representative to actual finite
restrictions of its two independent objects. Both overlap identities are
available on this pair. At the actual two endpoints, original root atlases
covering the selected module chart domains produce a glued marked module map
on this same quantization. -/
def T_h_4c2c_moving_full_spin_finite_operator_lift_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ α₀ β₀ : Type)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsCalibratedAffinePhysicalArrow C D rho E phi psi h A →
    h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    (∀ᶠ x in 𝓝 (h.base 0), h4MovingAffineClockAtV1 O2 x) →
    ∀ (parent1 : α₀ → ι) (U : α₀ → Set P9Pt) (parent2 : β₀ → κ) (V : β₀ → Set P9Pt),
    (∀ a, IsOpen (U a)) → h4c2c_chartsCoverSky O1 0 parent1 U →
    (∀ b, IsOpen (V b)) → (∀ b, V b ⊆ O2.UY (parent2 b)) →
    h4c2c_chartsCoverSky O2 0 parent2 V → h4c2c_chartsCoverSky O2 (h.base 0) parent2 V →
    ∃ (m n : ℕ) (p₁ : Fin m → α₀) (p₂ : Fin n → β₀)
      (c₁ : Fin m → P9Pt) (c₂ : Fin n → P9Pt) (r₁ : Fin m → ℝ) (r₂ : Fin n → ℝ),
      let ref1 := parent1 ∘ p₁
      let ref2 := parent2 ∘ p₂
      let U₁ := fun a => Metric.ball (c₁ a) (r₁ a)
      let U₂ := fun b => Metric.ball (c₂ b) (r₂ b)
      ∃ (R1 : H4C2cChosenRefinement Lam O1 ref1 U₁) (R2 : H4C2cChosenRefinement Lam O2 ref2 U₂)
        (H : CalibratedAffineHom (Fin m) (Fin n)) (k : Fin m → Fin n → F1ZSym → F1ZSym),
      (∀ a, 0 < r₁ a ∧ Metric.closedBall (c₁ a) (r₁ a) ⊆ U (p₁ a)) ∧
      (∀ b, 0 < r₂ b ∧ Metric.closedBall (c₂ b) (r₂ b) ⊆ V (p₂ b)) ∧
      h4c2c_chartsCoverSky O1 0 ref1 U₁ ∧
      h4c2c_chartsCoverSky O2 0 ref2 U₂ ∧ h4c2c_chartsCoverSky O2 (h.base 0) ref2 U₂ ∧
      H.base = h.base ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine R1.object) (opToCalibratedAffine R2.object)
        (H,A) (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom,A) ∧
      h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi H A k ∧
      h4HasLocalSkyModuleDataV1 R1.object 0 ∧ h4HasLocalSkyModuleDataV1 R2.object (h.base 0) ∧
      h4IsOpRefinementNear O1 R1.object ref1 0 ∧ h4IsOpRefinementNear O2 R2.object ref2 (h.base 0) ∧
      (∀ᶠ x in 𝓝 (h.base 0), h4MovingAffineClockAtV1 R2.object x) ∧
      ∃ T : Fin m → Fin m → Fin n → Fin n → F1ZSym,
        h4c2cHasOperatorOverlapUnits R1.object R2.object H k T ∧
        (∀ (W₁ W₂ : Set MPt), W₁ ∈ 𝓝 (0 : MPt) → W₂ ∈ 𝓝 (h.base 0) →
          ∀ (f₁ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
          (∀ x ∈ W₁, f1IsConeLocalSystemIso (O1.coneLocSys x) f1TrivialConeLocalSystem (f₁ x)) →
          (∀ x ∈ W₂, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x)) →
          (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₁ x I z) W₁) →
          (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W₂) →
          (∀ x ∈ W₁, f₁ x ((false,false),false) f1CalibratedConePt = O1.coneFrame x ∧ O1.coneFrame x ≠ 0) →
          (∀ x ∈ W₂, f₂ x ((false,false),false) f1CalibratedConePt = O2.coneFrame x) →
          let ρ := fun x I z => f₂ (h.base x) I z / f₁ x I z
          ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ W ⊆ W₁ ∧ Set.MapsTo h.base W W₂ ∧
            (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => ρ x I z) W) ∧
            ∀ x ∈ W, f1IsConeLocalSystemIso (R2.object.coneLocSys (H.base x))
                (R1.object.coneLocSys x) (ρ x) ∧
              ρ x ((false,false),false) f1CalibratedConePt * R1.object.coneFrame x =
                R2.object.coneFrame (H.base x)) ∧
        (∀ (α β : Type) [Fintype α] [Fintype β]
        (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
        (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt),
      x_s 0 = 0 → x_t 0 = h.base 0 →
      (∀ a, 0 ∈ Cs.X a → ∀ W, IsOpen W → W ⊆ Cs.V a →
        (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModIsAnalytic 0 (h1SymbolCone W) (Cs.standard a 0 v)) ∧
        (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModEqOn (h1SymbolCone W) (Cs.standard a 0 (opModSmul c v))
            (opModSmul c (Cs.standard a 0 v)))) →
      (∀ a, 0 ∈ Ct.X a → ∀ W, IsOpen W → W ⊆ Ct.V a →
        (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModIsAnalytic 0 (h1SymbolCone W) (Ct.standard a 0 v)) ∧
        (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModEqOn (h1SymbolCone W) (Ct.standard a 0 (opModSmul c v))
            (opModSmul c (Ct.standard a 0 v)))) →
      (∀ a q, ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a → rs 0 (ref1 a) q) →
      (∀ a q, ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom (h.base 0) a → rt 0 (ref2 a) q) →
      Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
      Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame (h.base 0) →
      let keep₁ : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
        ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
      let keep₂ : MPt → Fin n → H3ModQ → Prop := fun _ a q =>
        ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom (H.base 0) a
      ∃ (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
        letI := fγ
        letI := fδ
        ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R1.object) (fun _ => (0 : MPt)) keep₁)
          (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => R2.object) (fun _ => H.base 0) keep₂)
          (old1 : γ → α) (old2 : δ → β),
          (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧ (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
          (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
          (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
          (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
          h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
          ∃ M : h4HasSliceGluedModuleMapsV1 R1.object R2.object H k T N1 N2,
            let F := Classical.choose (Classical.choose_spec M)
            ∀ P : H4RootedPhysicalSliceWindowV1 (h := H) (k := k) N1 N2,
              h4GluedSliceWindowSlitMarkComparisonV1 P F)

end ProjectiveTwistorEinsteinGerms.Cards

end
