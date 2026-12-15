module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_relative_actual_double_buffer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1, H.4 and J.6. After an analytic parameter change through the
marked point, all needed edges and old associators have joint windows.
The triple uses the original incidence test on those three charts.
The quadruple uses the original quadruple test alone. Its six edges
and four faces use a single base with the prescribed phase in chart i
and its actual image in chart j. Further open restrictions are allowed. -/
def T_9_12_original_common_windows_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ),
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let p := s.1
    let idx := F.base.rootAtlas.index
    let i := idx c
    let σ := (Q p).modPatch i
    let root (d : α) :=
      let τ := (Q p).modPatch (idx d)
      (s,h912OldAngleV1 σ τ q) ∈ F.base.rootCore d ∧
      (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)
    let r₀ : H1PassiveParameterV1 k × MPt × ℂ × ℂ := (p,s.2,q 0,q 1)
    let sky (r : H1PassiveParameterV1 k × MPt × ℂ × ℂ) :=
      (Q r.1).Q r.2.1 σ.1 σ.2 r.2.2
    let active (j : ι) (r : H1PassiveParameterV1 k × MPt × ℂ × ℂ) :=
      AtlasInChart (Q r.1).OY (sky r) j
    let y (r : H1PassiveParameterV1 k × MPt × ℂ × ℂ) :=
      atlasCoord (Q r.1).phiY (sky r) i
    let Φ (i j : ι) := f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)
    let tag (i j : ι) (x : F1PhasePt) :=
      ∃ b : β, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
        p ∈ (F.base.opParent b).param ∧ x ∈ (F.base.opParent b).U_i
    (s,q) ∈ F.base.rootCore c →
    ∀ (d e : α), root d → root e → ∀ t : ℂ, t ≠ 0 →
      let j := idx d
      let l := idx e
      let x := f1ContactToPhase (y r₀) t
      ∀ {ℓ : ℕ} (π : H1PassiveParameterV1 ℓ → H1PassiveParameterV1 k)
        (Δ : Set (H1PassiveParameterV1 ℓ)) (μ₀ : H1PassiveParameterV1 ℓ),
        let R := Q ∘ π
        let edge (B : Set (H1PassiveParameterV1 ℓ)) (i j : ι) (z : F1PhasePt) :=
          tag i j z ∧ ∃ (S T V I : Set F1PhasePt) (ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
            z ∈ I ∧ Φ i j z ∈ V ∧
            (∀ μ ∈ B, S ⊆ (R μ).UOp j ∧ T ⊆ (R μ).OOp i j ∧ V ⊆ (R μ).OOp j i) ∧
            ∀ Γ, IsOpen Γ → Γ ⊆ B →
              h912InverseEdgeV1 Γ S T V I (h912OldPhaseV1 R i j) (h912OldPhaseV1 R j i)
                (h912OldOpV1 R i j) (ψ ∘ π)
        let face (B : Set (H1PassiveParameterV1 ℓ)) (W : Set F1PhasePt) (i j l : ι) :=
          ∀ Γ Z, IsOpen Γ → Γ ⊆ B → IsOpen Z → f1IsConic Z → Z ⊆ W →
            h912OriginalAssociatorV1 Γ Z R i j l
        let base (B : Set (H1PassiveParameterV1 ℓ)) :=
          IsOpen B ∧ μ₀ ∈ B ∧ B ⊆ Δ ∧ B ⊆ π ⁻¹' F.param ∧
          ∀ μ ∈ B, IsIndependentOperatorObjectV2 (L (π μ).1 (π μ).2) (R μ)
        let three (B : Set (H1PassiveParameterV1 ℓ)) (W : Set F1PhasePt) :=
          base B ∧ IsOpen W ∧ f1IsConic W ∧ x ∈ W ∧
          edge B i j x ∧ edge B j l (Φ i j x) ∧ edge B i l x ∧
          Φ j l (Φ i j x) = Φ i l x ∧ face B W i j l
        IsOpen Δ → AnalyticOnNhd ℂ π Δ → μ₀ ∈ Δ → π μ₀ = p →
        ((∀ᶠ r in 𝓝 r₀, active i r → active j r → active l r →
            f1ContactToPhase (y r) 1 ∈ (Q r.1).O3Op i j l) →
          ∃ B W, three B W) ∧
        ∀ f : α, root f →
          let n := idx f
          (∀ᶠ r in 𝓝 r₀, active i r → active j r → active l r → active n r →
            f1ContactToPhase (y r) 1 ∈ (Q r.1).O4Op i j l n) →
          ∃ B W J, three B W ∧ IsOpen J ∧ f1IsConic J ∧ Φ i j x ∈ J ∧
            edge B i n x ∧ edge B j n (Φ i j x) ∧ edge B l n (Φ i l x) ∧
            Φ l n (Φ i l x) = Φ i n x ∧ Φ j n (Φ i j x) = Φ i n x ∧
            Φ l n (Φ j l (Φ i j x)) = Φ j n (Φ i j x) ∧
            (∀ μ ∈ B, W ⊆ (R μ).O4Op i j l n) ∧
            face B W i l n ∧ face B W i j n ∧ face B J j l n

end ProjectiveTwistorEinsteinGerms.Cards
end
