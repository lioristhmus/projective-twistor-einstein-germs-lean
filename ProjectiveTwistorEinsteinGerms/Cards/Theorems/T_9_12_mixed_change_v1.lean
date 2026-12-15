module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4, J.6. Three old labels and three actual labels of a finite refinement
read one marked sky point. At the ancestors of the latter, the ordered ratio
of the two old associators is a normalized unit. It compares both operator
routes on every smaller conic test, satisfies descent with both associators,
and intertwines the module routes on arbitrarily small pointed angular
windows. The refined phase edge and the refined associator are read on the
same windows. The comparison along the physical leg comes after this step. -/
def T_9_12_mixed_change_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ} {r : κ → ι},
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ J →
    IsOpFiniteRefinementV2 O J r →
    ∀ (s t : Bool) (z : ℂ × ℂ) (i j k : ι) (a b c : κ) (u v w x y h : ℂ × ℂ),
    P1P1Same s t z (O.modPatch i).1 (O.modPatch i).2 u →
    P1P1Same s t z (O.modPatch j).1 (O.modPatch j).2 v →
    P1P1Same s t z (O.modPatch k).1 (O.modPatch k).2 w →
    h912ActualLabelV1 O J r i a u x →
    h912ActualLabelV1 O J r j b v y →
    h912ActualLabelV1 O J r k c w h →
    let A := r a
    let B := r b
    let C := r c
    let Θ (l n : ι) := f1ContactSymplect (O.phiY l n) (O.cY l n)
    let Ψ := f1ContactSymplect (J.phiY a b) (J.cY a b)
    let R := f1ZProd 0 0 (O.COp A i j) (f1ZAdjoint 0 (O.COp A B j))
    let S := f1ZProd 0 0 (O.COp B j k) (f1ZAdjoint 0 (O.COp B C k))
    let T := f1ZProd 0 0 (O.COp A i k) (f1ZAdjoint 0 (O.COp A C k))
    ∀ (V M₀ N₀ : Set F1PhasePt),
    IsOpen V → f1IsConic V → V ⊆ O.UOp j → f1ContactToPhase (h912LegCoordV1 O j v) 1 ∈ V →
    IsOpen M₀ → f1IsConic M₀ → f1ContactToPhase (h912LegCoordV1 J a x) 1 ∈ M₀ →
    IsOpen N₀ → f1IsConic N₀ → f1ContactToPhase (h912LegCoordV1 J b y) 1 ∈ N₀ →
    ∃ (M N : Set F1PhasePt),
      IsOpen M ∧ f1IsConic M ∧ M ⊆ M₀ ∧ M ⊆ J.O3Op a b c ∧
      IsOpen N ∧ f1IsConic N ∧ N ⊆ N₀ ∧ N ⊆ J.UOp b ∧
      (∀ d : ℂ, d ≠ 0 →
        f1ContactToPhase (h912LegCoordV1 J a x) d ∈ M ∧
        f1ContactToPhase (h912LegCoordV1 J b y) d ∈ N) ∧
      M ⊆ O.O3Op A i j ∩ O.O3Op A B j ∧
      M ⊆ O.O4Op A i j k ∩ O.O4Op A B j k ∩ O.O4Op A B C k ∧
      N ⊆ O.O3Op B j k ∩ O.O3Op B C k ∧
      MapsTo (Θ A B) M N ∧ MapsTo (Θ B j) N V ∧ EqOn Ψ (Θ A B) M ∧
      g5IsNormalizedUnitary M R ∧ g5IsNormalizedUnitary N S ∧
      g5IsNormalizedUnitary M T ∧
      (∀ V' M', IsOpen V' → f1IsConic V' → V' ⊆ V →
        IsOpen M' → f1IsConic M' → M' ⊆ M → MapsTo (Θ B j ∘ Θ A B) M' V' →
        ∀ m P, f1ZIsAnalytic m V' P →
          f1ZEqOn M' (O.phiOp A i (O.phiOp i j P))
            (g5Ad R m (O.phiOp A B (O.phiOp B j P)))) ∧
      g5SatisfiesBothAssocDescent M (O.phiOp A i) (O.phiOp A B) R S T
        (O.COp A B C) (O.COp i j k) ∧
      f1ZEqOn M (J.COp a b c) (O.COp A B C) ∧
      (∀ m P, f1ZIsAnalytic m N P → f1ZEqOn M (J.phiOp a b P) (O.phiOp A B P)) ∧
      ∀ X₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ), ∀ L₀ ∈ 𝓝 (![x.1,x.2] : H3ModQ),
      ∃ X L : Set H3ModQ,
        let W := h1SymbolCone X
        let Z := h1SymbolCone L
        IsOpen X ∧ (![v.1,v.2] : H3ModQ) ∈ X ∧ X ⊆ X₀ ∧
        IsOpen L ∧ (![x.1,x.2] : H3ModQ) ∈ L ∧ L ⊆ L₀ ∧
        OpModDomLiftsInto O 0 j V W ∧ OpModDomLiftsInto O 0 A M Z ∧
        OpModDomLiftsInto J 0 a M Z ∧ OpModOvPair O 0 A j W Z ∧
        Z ⊆ opModDom3 O 0 A i j ∧ Z ⊆ opModDom3 O 0 A B j ∧
        W ⊆ opModDomOv O 0 j i ∩ opModDomOv O 0 j B ∧
        (∀ d v', opModIsAnalytic d W v' →
          opModEqOn Z (O.tauMod 0 A i (O.tauMod 0 i j v'))
            (O.modAct 0 A R (O.tauMod 0 A B (O.tauMod 0 B j v')))) ∧
        ∀ d v', opModIsAnalytic d Z v' →
          opModEqOn Z (J.modAct 0 a R v') (O.modAct 0 A R v')

end ProjectiveTwistorEinsteinGerms.Cards
end
