module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_framed_local_hom_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

open Metric
open scoped Matrix

/-- Finite actual standardizations of a given locally standard module
on the retained sky. A single marked change of these coordinates
intertwines the original transitions with all the chosen representative
arrows on arbitrarily small angular neighbourhoods. -/
def T_h_3_calibrated_fibre_gluing_v5 : Prop :=
  ∀ {D ι I : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Fintype I]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt)
    (lab : I → ι) (N : I → H3JointVertexV5 (D × MPt))
    (core : I → Set ((D × MPt) × H3ModQ)) (η : ℝ),
    let Y := O p.1
    let angle := fun i => Y.modPatch (lab i)
    let same := fun (γ : P1P1Chart) (w : ℂ × ℂ) i (q : H3ModQ) =>
      P1P1Same γ.1 γ.2 w (angle i).1 (angle i).2 (q 0,q 1)
    let x := p.2
    IsHoloAtlas 5 Y.UY Y.OY Y.phiY →
    IsSkyChartCompatible Y.OY Y.phiY (Y.Q x) →
    f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
      (opClassicalSymbolMap Y.phiY Y.cY) →
    (∀ m n, f1IsSheafLocalOpMap (Y.UOp n) (Y.OOp m n) (Y.phiOp m n)
      (f1ContactSymplect (Y.phiY m n) (Y.cY m n))) →
    (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
      AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) →
    (∀ m n l (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
      AtlasInChart Y.OY d n → AtlasInChart Y.OY d l →
      f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.O3Op m n l) →
    (∀ i, Y.UOp i ⊆ f1ConicSector) →
    OpIsLocallyStandardModuleAtV2 Y x →
    (∀ i, H3VertexRealizesV5 O (lab i) (N i)) →
    (∀ i, IsCompact (core i) ∧ ∀ q, (p,q) ∈ core i → p ∈ (N i).W ∧ q ∈ (N i).V) →
    0 < η →
    (∀ γ w, ∃ i, ∃ q, same γ w i q ∧ closedBall (p,q) η ⊆ core i) →
    ∃ (α : Type) (_ : Fintype α) (slot : α → I) (A : α → H3FibreWindowV5)
      (Z : α → Set F1QuadricPt),
      let U := fun i => f1SkyConeSet ∩ Z i
      let label := lab ∘ slot
      let q := fun i z => (h1FrameConePointV1 (angle (slot i),false) z).1
      (∀ i, H3FibreWindowFitsV5 O p (label i) (N (slot i)) (A i) ∧
        IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
        ContinuousOn (q i) (U i) ∧ ∀ z ∈ U i, z ∈ f1SkyConeChartDom (angle (slot i)) ∧
          q i z ∈ (A i).V ∧ (p,q i z) ∈ core (slot i)) ∧
      (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j, h3FibreMoveV5 Y (label i) (label j) (q i z) = q j z) ∧
      ∀ (T : I → I → H3ModQ → OpModSec → OpModSec) (J : I → I → H3ModQ → ℂ),
        let meets := fun i j (u v : H3ModQ) =>
          (p,u) ∈ core i ∧ (p,v) ∈ core j ∧ same (angle i) (u 0,u 1) j v
        (∀ i j u v, meets i j u v →
          H3FibreEdgeV5 O p (lab i) (lab j) (N i) (N j) u (T i j u) (J i j)) →
        (∀ i j k u v w, meets i j u v → meets j k v w → meets i k u w →
          opModPrincipal 0 (T i j u (T j k v opModGen0)) (u 0,u 1) 1 = J i k u) →
        let c := fun i j z =>
          h3FibreRatioV5 Y x (label i) (label j) (A i) (A j) (J (slot i) (slot j)) (q i z)
        let solves := fun b : α → ℂ => ∀ i j, ∀ z ∈ U i ∩ U j, b i * c i j z = b j
        (∀ i j, ∀ z ∈ U i ∩ U j,
          H3FibreGermRatioV5 Y x (label i) (label j) (A i) (A j) (q i z)
            (T (slot i) (slot j) (q i z)) (J (slot i) (slot j))) ∧
        (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c i j z * c j k z = c i k z) ∧
        ∀ (o : α) (r : ℂ), r ≠ 0 → ∃ b : α → ℂ, b o = r ∧
          (∀ i, b i ≠ 0) ∧ solves b ∧ (∀ f, solves f → ∀ i, f i = (f o / r) * b i) ∧
          ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
            H3FibreEdgeV5 O p (label i) (label j) (N (slot i)) (N (slot j))
              (q i z) Q' (J (slot i) (slot j)) →
            let u := q i z
            let w := h3FibreMoveV5 Y (label i) (label j) u
            ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
              ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A i).V ∧
                IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A j).V ∧
                let Wi := h1SymbolCone X
                let Wj := h1SymbolCone W
                OpModOvPair Y x (label i) (label j) Wj Wi ∧
                OpModOvPair Y x (label j) (label i) Wi Wj ∧
                (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                ∀ d v, opModIsAnalytic d Wj v →
                  opModEqOn Wi
                    (opModSmul (b i) ((A i).read (Y.tauMod x (label i) (label j) ((A j).back v))))
                    (Q' (opModSmul (b j) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
