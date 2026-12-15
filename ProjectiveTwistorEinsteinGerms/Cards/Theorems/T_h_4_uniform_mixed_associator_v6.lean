module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Three actual moving squares. On each fibre the two products agree
through *every* point of the literal triple domains. On any shared
operator parent only jointness of the original associator is needed to
transport this equation with all mixed jets, including adjoints. -/
def T_h_4_uniform_mixed_associator_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (l m n : H4NativeLinkV6 D ι κ)
    {Δ₁ Δ₂ Δ₃ : Set D}
    {A₁ M₁ N₁ S₁ A₂ M₂ N₂ S₂ A₃ M₃ N₃ S₃ : Set F1PhasePt}
    {U V R : D → F1ZSym},
    l.square m O Z Δ₁ A₁ M₁ N₁ S₁ U →
    m.square n O Z Δ₂ A₂ M₂ N₂ S₂ V →
    l.square n O Z Δ₃ A₃ M₃ N₃ S₃ R →
    let f := fun b => f1ContactSymplect ((O b).phiY l.i m.i) ((O b).cY l.i m.i)
    let Co := fun b => (O b).COp l.i m.i n.i
    let Cz := fun b => (Z b).COp l.j m.j n.j
    let X := fun b => f1ZProd 0 0 (f1ZProd 0 0 (U b) ((O b).phiOp l.i m.i (V b))) (Co b)
    let Y := fun b => f1ZProd 0 0 (l.k b (Cz b)) (R b)
    let good := fun b z => z ∈ (O b).O3Op l.i m.i n.i ∧
      l.g b z ∈ (Z b).O3Op l.j m.j n.j ∧
      z ∈ A₁ ∧ f b z ∈ A₂ ∧ z ∈ A₃
    (∀ {b : D} {μ ν : ℂ}, H3OriginAlgebraV4 μ (O b) → H3OriginAlgebraV4 ν (Z b) →
      b ∈ Δ₁ → b ∈ Δ₂ → b ∈ Δ₃ →
      ∀ z, good b z → ∃ W : Set F1PhasePt, IsOpen W ∧ f1IsConic W ∧ z ∈ W ∧
        W ⊆ (O b).O3Op l.i m.i n.i ∩ A₁ ∩ A₃ ∧
        g5IsNormalizedUnitary W (X b) ∧ g5IsNormalizedUnitary W (Y b) ∧
        f1ZEqOn W (X b) (Y b) ∧ f1ZEqOn W (f1ZAdjoint 0 (X b)) (f1ZAdjoint 0 (Y b))) ∧
    ∀ {Λ Λ' : D → ℂ} {Δ : Set D} {W : Set F1PhasePt},
      Δ ⊆ Δ₁ ∩ Δ₂ ∩ Δ₃ →
      (∀ b ∈ Δ, H3OriginAlgebraV4 (Λ b) (O b) ∧ H3OriginAlgebraV4 (Λ' b) (Z b)) →
      (∀ b ∈ Δ, ∀ z ∈ W, good b z) →
      f4FamilyIsAnalytic 0 Δ W Co →
      h912SymbolEquationV1 0 Δ W X Y ∧
      h912SymbolEquationV1 0 Δ W (fun b => f1ZAdjoint 0 (X b)) (fun b => f1ZAdjoint 0 (Y b))

end ProjectiveTwistorEinsteinGerms.Cards
end
