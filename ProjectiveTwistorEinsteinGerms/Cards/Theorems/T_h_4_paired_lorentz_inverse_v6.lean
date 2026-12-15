module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- H.4, lines 4756–4760, and G.5. On the two actual square windows
the reflected arrow, corrected by the adjoint of its own normalized
square, is the inverse of the given operator. Both directed squares
hold on all smaller windows. Each retained core incidence belongs to
this very pair at every nonzero scale, with no extra hypothesis on
the phase point or on the size of the parameter window. -/
def T_h_4_paired_lorentz_inverse_v6 : Prop :=
  ∀ {h : ℕ} {ι V E U₀ C₀ α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U₀] [Fintype C₀] [Fintype α] [Fintype β]
    {a₀ : GenerationInput h} {Tin Rrad : ℝ} {D₀ : ConditionedDiagramData h V E U₀ C₀}
    {L₀ : GenerationParam h → ℂ → ℂ} {O₀ : GenerationParam h → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 h)}
    (H₀ : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a₀ Tin Rrad D₀ L₀ O₀ sites)
    (f₁ : H1PassivePointV1 h → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (K₀ Ω₀ : Set (H1PassiveParameterV1 h)) (ε : ℝ)
    {n : ℕ} (C₁ C₂ : H4FineRealChartV1 (k := h) (ι := ι) n),
    IsH4FineRealSideV1Projective H₀ f₁ K₀ H₀.param ε Ω₀ C₁ C₂ →
    IsH4FineRealSideV1Projective H₀ f₁ K₀ H₀.param ε (h4ConjParamV1 ⁻¹' Ω₀) C₂ C₁ →
    ∀ i : Fin n,
    let D := H1PassiveParameterV1 h
    let j := C₁.chartSwap i
    let O' := fun p : D => conjOpTuple (C₂.R (h4ConjParamV1 p))
    let g := fun p : D => opCompPhaseMap (O' p)
      (conjCalibratedAffineHom (C₂.J_aff (h4ConjParamV1 p))) i j
    let s := fun (p : D) (x : F1PhasePt) => g5ConjPhasePt (opCompPhaseMap
      (conjOpTuple (C₁.R p)) (conjCalibratedAffineHom (C₁.J_aff p)) j i (g5ConjPhasePt x))
    let k := fun p : D => C₁.JOp p i
    let k' := fun (p : D) (Q : F1ZSym) => f1ZConj (C₂.JOp (h4ConjParamV1 p) j (f1ZConj Q))
    let Za := fun p : D => C₁.ZOp p j
    let Zb := fun p : D => f1ZConj (C₂.ZOp (h4ConjParamV1 p) i)
    let A := C₁.U_sq j
    let B := f1ConjPhaseSet (C₂.U_sq i)
    let back := fun p => h4AdUnit B (f1ZAdjoint 0 (Zb p)) ∘ k' p
    C₂.chartSwap j = i ∧ H3ConicPairV5 Ω₀ A B g s k back ∧
    ∀ p ∈ Ω₀,
      LeftInvOn (s p) (g p) A ∧ LeftInvOn (g p) (s p) B ∧
      (∀ (a b : Bool) (z : ℂ × ℂ), C₁.InCore p j a b z → ∀ t : ℂ, t ≠ 0 →
        let q := f1ContactToPhase (atlasCoord (C₁.R p).phiY ((C₁.R p).Q 0 a b z) j) t
        q ∈ A ∧ g p q ∈ B) ∧
      (∀ X, IsOpen X → f1IsConic X → X ⊆ A → ∀ m P, f1ZIsAnalytic m X P →
        f1ZEqOn X (k p (k' p P)) (g5Ad (Za p) m P)) ∧
      (∀ Y, IsOpen Y → f1IsConic Y → Y ⊆ B → ∀ m P, f1ZIsAnalytic m Y P →
        f1ZEqOn Y (k' p (k p P)) (g5Ad (Zb p) m P) ∧ f1ZEqOn Y (back p (k p P)) P) ∧
      ∀ X Y, IsOpen X → f1IsConic X → X ⊆ A → IsOpen Y → f1IsConic Y → Y ⊆ B →
        MapsTo (s p) Y X → ∀ m P, f1ZIsAnalytic m X P →
        f1ZEqOn Y (back p P) (g5Ad (f1ZAdjoint 0 (Zb p)) m (k' p P)) ∧
        f1ZEqOn Y (k' p P) (g5Ad (Zb p) m (back p P)) ∧
        (MapsTo (g p) X Y → f1ZEqOn X (k p (back p P)) P)

end ProjectiveTwistorEinsteinGerms.Cards
end
