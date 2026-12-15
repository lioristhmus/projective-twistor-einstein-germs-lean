module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_operator_comparison_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_relative_actual_double_buffer_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- H.1 and H.4 on a supplied original family. The first clause reads
a tagged old edge and its local inverse. The second uses three such
tags and the interior of the literal triple. The third obtains this
interior from a guarded moving incidence submersion. The scale is any
prescribed nonzero complex number. The old associator and its adjoint
are jointly analytic, and the action equation holds with all mixed jets
also on further open restrictions. -/
def T_9_12_original_triangle_windows_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let Φ (i j : ι) (p : H1PassiveParameterV1 k) :=
      f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)
    let tag (i j : ι) (p : H1PassiveParameterV1 k) (q : F1PhasePt) :=
      ∃ b : β, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
        p ∈ (F.base.opParent b).param ∧ q ∈ (F.base.opParent b).U_i
    let result (i j l : ι) (p₀ : H1PassiveParameterV1 k) (q₀ : F1PhasePt) :=
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (S W : Set F1PhasePt),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ F.param ∧ IsOpen W ∧ f1IsConic W ∧ q₀ ∈ W ∧
        (∀ p ∈ Ω, MapsTo (Φ i j p) W ((Q p).OOp j l) ∧ MapsTo (Φ i l p) W S) ∧
        ∀ (Δ : Set (H1PassiveParameterV1 k)) (Z : Set F1PhasePt),
          IsOpen Δ → Δ ⊆ Ω → IsOpen Z → f1IsConic Z → Z ⊆ W →
          h912TriangleWindowsV1 Δ S Z Q i j l ∧
          f4FamilyIsAnalytic 0 Δ Z (fun p => (Q p).COp i j l) ∧
          f4FamilyIsAnalytic 0 Δ Z (fun p => f1ZAdjoint 0 ((Q p).COp i j l)) ∧
          ∀ m X, f4FamilyIsAnalytic m Δ S X →
            h912SymbolEquationV1 m Δ Z
              (fun p => (Q p).phiOp i j ((Q p).phiOp j l (X p)))
              (fun p => f1ZProd m 0 (f1ZProd 0 m ((Q p).COp i j l) ((Q p).phiOp i l (X p)))
                (f1ZAdjoint 0 ((Q p).COp i j l)))
    (∀ i j p₀ q₀, p₀ ∈ F.param → tag i j p₀ q₀ →
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (S T V W : Set F1PhasePt)
        (r : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ F.param ∧ q₀ ∈ W ∧
        (∀ p ∈ Ω, S ⊆ (Q p).UOp j ∧ T ⊆ (Q p).OOp i j ∧ V ⊆ (Q p).OOp j i) ∧
        ∀ Δ, IsOpen Δ → Δ ⊆ Ω →
          h912InverseEdgeV1 Δ S T V W (Φ i j) (Φ j i) (fun p => (Q p).phiOp i j) r) ∧
    (∀ i j l p₀ q₀, q₀ ∈ f1ConicSector →
      (p₀,f1PhaseToContact q₀) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
        u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O3Op i j l} →
      tag i j p₀ q₀ → tag j l p₀ (Φ i j p₀ q₀) → tag i l p₀ q₀ →
      result i j l p₀ q₀) ∧
    ∀ (i j l : ι) (b c : Bool) (u₀ : H1PassivePointV1 k × (ℂ × ℂ)),
      let sky (u : H1PassivePointV1 k × (ℂ × ℂ)) := (Q u.1.1).Q u.1.2 b c u.2
      let lift (u : H1PassivePointV1 k × (ℂ × ℂ)) :=
        (u.1.1, atlasCoord (Q u.1.1).phiY (sky u) i)
      ∀ W : H1PassiveParameterV1 k → Set MPt,
        (∀ p ∈ F.param, ∀ x ∈ W p, ∀ (b c : Bool) (z : ℂ × ℂ),
          ∀ i j l : ι, AtlasInChart (Q p).OY ((Q p).Q x b c z) i →
            AtlasInChart (Q p).OY ((Q p).Q x b c z) j →
            AtlasInChart (Q p).OY ((Q p).Q x b c z) l →
            f1ContactToPhase (atlasCoord (Q p).phiY ((Q p).Q x b c z) i) 1 ∈ (Q p).O3Op i j l) →
        (∀ p ∈ F.param, ∀ x ∈ W p, ∀ (b c : Bool) (z : ℂ × ℂ),
          ∀ i j l n : ι, AtlasInChart (Q p).OY ((Q p).Q x b c z) i →
            AtlasInChart (Q p).OY ((Q p).Q x b c z) j →
            AtlasInChart (Q p).OY ((Q p).Q x b c z) l →
            AtlasInChart (Q p).OY ((Q p).Q x b c z) n →
            f1ContactToPhase (atlasCoord (Q p).phiY ((Q p).Q x b c z) i) 1 ∈ (Q p).O4Op i j l n) →
        (∀ᶠ u in 𝓝 u₀, u.1.1 ∈ F.param ∧ u.1.2 ∈ W u.1.1 ∧
          AtlasInChart (Q u.1.1).OY (sky u) i ∧ AtlasInChart (Q u.1.1).OY (sky u) j ∧
          AtlasInChart (Q u.1.1).OY (sky u) l) →
        AnalyticAt ℂ lift u₀ →
        Function.Surjective (fderiv ℂ
          (fun v : MPt × (ℂ × ℂ) => (lift ((u₀.1.1,v.1),v.2)).2) (u₀.1.2,u₀.2)) →
        ∀ t : ℂ, t ≠ 0 →
          let p₀ := u₀.1.1
          let q₀ := f1ContactToPhase (lift u₀).2 t
          tag i j p₀ q₀ → tag j l p₀ (Φ i j p₀ q₀) → tag i l p₀ q₀ →
          result i j l p₀ q₀

end ProjectiveTwistorEinsteinGerms.Cards
end
