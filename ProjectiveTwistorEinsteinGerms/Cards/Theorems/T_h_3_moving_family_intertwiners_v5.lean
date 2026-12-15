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

/-- The moving physical standardizations are supplied separately on open
parameter and angle sets. The cover of all retained parameters, the
common cone charts, the comparison and its normalization are conclusions.
The only old module coefficient used in the analytic hypothesis is
the symbol of its transition in these local coordinates. -/
def T_h_3_moving_family_intertwiners_v5 : Prop :=
  ∀ {D ι I : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Fintype I]
    (O : D → IndependentOperatorTuple ι) (B G : Set (D × MPt))
    (mark : I → ι) (N₀ : I → H3JointVertexV5 (D × MPt))
    (angle : I → P1P1Chart) (core : I → Set ((D × MPt) × H3ModQ)) (η : ℝ)
    (val : D × MPt → I → I → H3ModQ → ℂ)
    (hit : D × MPt → I → I → H3ModQ → (OpModSec → OpModSec) → Prop),
    let p := fun s : D × MPt => s
    let same := fun (γ : P1P1Chart) w i (u : H3ModQ) =>
      P1P1Same γ.1 γ.2 w (angle i).1 (angle i).2 (u 0,u 1)
    let meet := fun s i j (u v : H3ModQ) =>
      (p s,u) ∈ core i ∧ (p s,v) ∈ core j ∧ same (angle i) (u 0,u 1) j v
    IsOpen G → B ⊆ G → IsCompact B → (∀ i, IsCompact (core i)) → 0 < η →
    (∀ s ∈ B, ∀ γ w, ∃ i, ∃ u, same γ w i u ∧ closedBall (p s,u) η ⊆ core i) →
    (∀ s i u, (p s,u) ∈ core i → (O (p s).1).modPatch (mark i) = angle i) →
    (∀ s ∈ G, let Y := O (p s).1
      IsHoloAtlas 5 Y.UY Y.OY Y.phiY ∧
      IsSkyChartCompatible Y.OY Y.phiY (Y.Q (p s).2) ∧
      f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
        (opClassicalSymbolMap Y.phiY Y.cY) ∧
      (∀ m n, f1IsSheafLocalOpMap (Y.UOp n) (Y.OOp m n) (Y.phiOp m n)
        (f1ContactSymplect (Y.phiY m n) (Y.cY m n))) ∧
      (∀ m n (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
        AtlasInChart Y.OY d n → f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.OOp m n) ∧
      (∀ m n l (d : ι × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart Y.OY d m →
        AtlasInChart Y.OY d n → AtlasInChart Y.OY d l →
        f1ContactToPhase (atlasCoord Y.phiY d m) t ∈ Y.O3Op m n l) ∧
      OpIsLocallyStandardModuleAtV2 Y (p s).2) →
    (∀ s ∈ G, ∀ i j u v, meet s i j u v →
        AnalyticAt ℂ (fun y => val y i j u) s ∧ ∃ T, hit s i j u T) →
    (∀ s ∈ G, ∀ i j u Q, hit s i j u Q →
      H3FibreEdgeV5 O (p s) (mark i) (mark j) (N₀ i) (N₀ j) u Q (val s i j)) →
    (∀ s ∈ G, ∀ i j k u v w, meet s i j u v → meet s j k v w → meet s i k u w →
      ∀ Q₁ Q₂ Q₃, hit s i j u Q₁ → hit s j k v Q₂ → hit s i k u Q₃ →
      opModPrincipal 0 (Q₁ (Q₂ opModGen0)) (u 0,u 1) 1 = val s i k u) →
    ∀ {K : Type} (slot : K → I) (W : K → Set (D × MPt)) (V : K → Set H3ModQ)
      (F : D × MPt → K → H3FibreWindowV5),
    (∀ k, IsOpen (W k) ∧ IsOpen (V k) ∧
      ∀ s ∈ W k, H3FibreWindowFitsV5 O (p s) (mark (slot k)) (N₀ (slot k)) (F s k) ∧
        V k ⊆ (F s k).V) →
    (∀ s ∈ B, ∀ i u, closedBall (p s,u) η ⊆ core i → ∃ k, slot k = i ∧ s ∈ W k ∧ u ∈ V k) →
    (∀ k l, ∀ s ∈ W k ∩ W l, ∀ u ∈ V k,
      h3FibreMoveV5 (O (p s).1) (mark (slot k)) (mark (slot l)) u ∈ V l →
      AnalyticAt ℂ (fun y => opModPrincipal 0 ((F y k).read
        ((O (p y).1).tauMod (p y).2 (mark (slot k)) (mark (slot l)) ((F y l).back opModGen0))) (u 0,u 1) 1) s) →
    ∃ (L : Finset ↥B) (P : ↥B → Set (D × MPt)), (B ⊆ ⋃ b ∈ L, P b) ∧
    ∀ b ∈ L, let S := P b
      IsOpen S ∧ b.val ∈ S ∧ S ⊆ G ∧
      ∃ (α : Type) (_ : Fintype α) (idx : α → K) (Z : α → Set F1QuadricPt),
        let l := slot ∘ idx
        let lab := mark ∘ l
        let N := N₀ ∘ l
        let A := fun s i => F s (idx i)
        let J := fun s i j => val s (l i) (l j)
        let q := fun i z => (h1FrameConePointV1 (angle (l i),false) z).1
        let U := fun i => f1SkyConeSet ∩ Z i
        let c := fun s i j z => h3FibreRatioV5 (O (p s).1) (p s).2 (lab i) (lab j) (A s i) (A s j)
          (J s i j) (q i z)
        let solves := fun s (r : α → ℂ) =>
          ∀ i j, ∀ z ∈ U i ∩ U j, r i * c s i j z = r j
        (∀ i, S ⊆ W (idx i) ∧ IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
          ContinuousOn (q i) (U i) ∧
          ∀ z ∈ U i, q i z ∈ V (idx i) ∧ ∀ s ∈ S, (p s,q i z) ∈ core (l i)) ∧
        (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
        (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S ∧
          ∀ s ∈ S, ∃ R, hit s (l i) (l j) (q i z) R) ∧
        ∀ o : α,
        (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticOnNhd ℂ (fun s => c s i j z) S) ∧
        (∀ s ∈ S, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c s i j z * c s j k z = c s i k z) ∧
        ∀ f g : D × MPt → ℂ, AnalyticOnNhd ℂ f S → AnalyticOnNhd ℂ g S →
          (∀ s ∈ S, f s ≠ 0 ∧ g s ≠ 0) →
          ∃ b : D × MPt → α → ℂ,
            (∀ i, AnalyticOnNhd ℂ (fun s => b s i) S ∧ AnalyticOnNhd ℂ (fun s => (b s i)⁻¹) S) ∧
            ∀ s ∈ S, b s o * f s = g s ∧ (∀ i, b s i ≠ 0) ∧ solves s (b s) ∧
              (∀ t, solves s t → t o * f s = g s → t = b s) ∧
              (∀ i, (b s i)⁻¹ * b s i = 1 ∧ b s i * (b s i)⁻¹ = 1) ∧
              ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
                H3FibreEdgeV5 O (p s) (lab i) (lab j) (N i) (N j) (q i z) Q' (J s i j) →
                let u := q i z
                let w := h3FibreMoveV5 (O (p s).1) (lab i) (lab j) u
                ∀ X₀ W₀ : Set H3ModQ, IsOpen X₀ → u ∈ X₀ → IsOpen W₀ → w ∈ W₀ →
                  ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ X₀ ∩ (A s i).V ∧
                    IsOpen W ∧ w ∈ W ∧ W ⊆ W₀ ∩ (A s j).V ∧
                    let Wi := h1SymbolCone X
                    let Wj := h1SymbolCone W
                    OpModOvPair (O (p s).1) (p s).2 (lab i) (lab j) Wj Wi ∧
                    OpModOvPair (O (p s).1) (p s).2 (lab j) (lab i) Wi Wj ∧
                    (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
                    ∀ d v, opModIsAnalytic d Wj v →
                      opModEqOn Wi
                        (opModSmul (b s i) ((A s i).read ((O (p s).1).tauMod (p s).2 (lab i) (lab j) ((A s j).back v))))
                        (Q' (opModSmul (b s j) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
