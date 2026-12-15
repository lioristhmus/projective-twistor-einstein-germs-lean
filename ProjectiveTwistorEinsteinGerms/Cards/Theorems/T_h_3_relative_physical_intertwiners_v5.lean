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

/-- Actual comparisons for families over a common angular atlas. The two
analytic inputs on an overlap are the leading coefficient of the
original transport in its local coordinates and the prescribed symbol
of the new transport. Neither the existence of an intertwiner nor the
cocycle law of its coordinates is a hypothesis. The frame scalar is fixed by its two
coordinates at the anchor. -/
def T_h_3_relative_physical_intertwiners_v5 : Prop :=
  ∀ {E D ι α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (S : Set E) (O : D → IndependentOperatorTuple ι) (p : E → D × MPt)
    (o : α) (Z : α → Set F1QuadricPt) (q : α → F1QuadricPt → H3ModQ)
    (lab : α → ι) (N : α → H3JointVertexV5 (D × MPt)) (A : E → α → H3FibreWindowV5)
    (Q : E → α → α → F1QuadricPt → OpModSec → OpModSec) (J : E → α → α → H3ModQ → ℂ),
    let U := fun i => f1SkyConeSet ∩ Z i
    let Y := fun s => O (p s).1
    let x := fun s => (p s).2
    let rep := fun s i j => (A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back opModGen0))
    let sym := fun s i j z => opModPrincipal 0 (rep s i j) (q i z 0,q i z 1) 1
    let c := fun s i j z => h3FibreRatioV5 (Y s) (x s) (lab i) (lab j) (A s i) (A s j)
      (J s i j) (q i z)
    let solves := fun s (b : α → ℂ) =>
      ∀ i j, ∀ z ∈ U i ∩ U j, b i * c s i j z = b j
    IsOpen S →
    (∀ i, IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i)) →
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
    (∀ i, ContinuousOn (q i) (U i)) →
    (∀ s ∈ S, let Y := Y s
      IsHoloAtlas 5 Y.UY Y.OY Y.phiY ∧
      IsSkyChartCompatible Y.OY Y.phiY (Y.Q (x s)) ∧
      f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
        (opClassicalSymbolMap Y.phiY Y.cY) ∧
      (∀ m n, f1IsSheafLocalOpMap (Y.UOp n) (Y.OOp m n) (Y.phiOp m n)
        (f1ContactSymplect (Y.phiY m n) (Y.cY m n))) ∧
      (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
        AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) ∧
      (∀ m n l (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
        AtlasInChart Y.OY d n → AtlasInChart Y.OY d l →
        f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.O3Op m n l) ∧
      OpIsLocallyStandardModuleAtV2 Y (x s) ∧
      (∀ i, H3FibreWindowFitsV5 O (p s) (lab i) (N i) (A s i) ∧ ∀ z ∈ U i, q i z ∈ (A s i).V) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j,
        h3FibreMoveV5 Y (lab i) (lab j) (q i z) = q j z ∧
        H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) (Q s i j z) (J s i j)) ∧
      ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
        opModPrincipal 0 (Q s i j z (Q s j k z opModGen0)) (q i z 0,q i z 1) 1 = J s i k (q i z)) →
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => sym s i j z) S ∧
      AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S) →
    (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
    (∀ s ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) ∧
    ∀ f g : E → ℂ, AnalyticOnNhd ℂ f S → AnalyticOnNhd ℂ g S →
      (∀ s ∈ S, f s ≠ 0 ∧ g s ≠ 0) →
      ∃ b : E → α → ℂ,
        (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
        ∀ s ∈ S, b s o * f s = g s ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
          (∀ t, solves s t → t o * f s = g s → t = b s) ∧
          (∀ i, (b s i)⁻¹ * b s i = 1 ∧ b s i * (b s i)⁻¹ = 1) ∧
          ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
            H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
            let u := q i z
            let w := h3FibreMoveV5 (Y s) (lab i) (lab j) u
            ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
              ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                let Wi := h1SymbolCone X
                let Wj := h1SymbolCone W
                OpModOvPair (Y s) (x s) (lab i) (lab j) Wj Wi ∧
                OpModOvPair (Y s) (x s) (lab j) (lab i) Wi Wj ∧
                (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                ∀ d v, opModIsAnalytic d Wj v →
                  opModEqOn Wi
                    (opModSmul (b s i) ((A s i).read ((Y s).tauMod (x s) (lab i) (lab j) ((A s j).back v))))
                    (Q' (opModSmul (b s j) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
