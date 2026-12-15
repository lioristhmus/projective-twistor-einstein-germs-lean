module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- For every moving point of the selected finite system, the original
tile, the two specified lifts, and any normalized square on their
common domain recover the actual fourth edge at every order. One
choice of weights, unique at fixed cone value, works for all of them. -/
def T_h_4_native_global_gluing_v6 : Prop :=
  ∀ {D ι κ β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (A : H3OriginAtlasV6 D ι β E)
    (R : ∀ b, H3GeometricRootV4 (O b)) (G : Set (D × MPt))
    (n : ℕ) (r : Fin n → Fin A.M) (L : Fin n → H4NativeLinkV6 D ι κ)
    (V : Fin n → Set H3ModQ) (μ : D × MPt) (B : Set D) (s η t : ℝ),
    let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
    let W := Y μ.1
    A.valid O R G B s η t → (∀ e, A.liveEdge O e) → A.liveTriangles O →
    μ ∈ B ×ˢ closedBall (0 : MPt) s →
    (∀ b, (L b).i = A.lab (A.slot (r b)) ∧ (L b).a = A.N (A.slot (r b)) ∧
      (L b).valid O Z f h p ∧ IsOpen (V b) ∧ V b ⊆ (L b).St) →
    (∀ b, μ ∈ (L b).Ω) →
    (∀ i x, (μ,x) ∈ A.core i → ∃ b, r b = i ∧ x ∈ V b) →
    (∀ b d, ∀ u ∈ V b, ∀ v ∈ V d,
      let σ := A.angle (r b)
      let τ := A.angle (r d)
      P1P1Same σ.1 σ.2 (u 0,u 1) τ.1 τ.2 (v 0,v 1) →
      ∃ Δ P M N S U, μ.1 ∈ Δ ∧ (L b).a.f μ (h1ChosenStraighteningAxisV1 u 1) ∈ P ∧
        (L b).square (L d) O Z Δ P M N S U) →
    IsHoloAtlas 5 W.UY W.OY W.phiY →
    IsSkyChartCompatible W.OY W.phiY (W.Q μ.2) →
    IsSkyEmbedding W.OY W.phiY (W.Q μ.2) →
    H3AngularDomainsAtV4 W μ.2 →
    (∀ i j (d : κ × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart W.OY d i →
      AtlasInChart W.OY d j → f1ContactToPhase (atlasCoord W.phiY d i) t ∈ W.OOp i j) →
    (∀ i j, MapsTo f1PhaseToContact (W.OOp i j) (W.OY i j)) →
    OpIsLocallyStandardModuleAtV2 W μ.2 →
    (∀ i j, f1IsSheafLocalOpMap (W.UOp j) (W.OOp i j) (W.phiOp i j)
      (f1ContactSymplect (W.phiY i j) (W.cY i j))) →
    (∀ j, W.UOp j ⊆ f1ConicSector) →
    f1IsStructuredQuantization W.UOp W.OOp W.O3Op W.O4Op W.phiOp W.COp
      (opClassicalSymbolMap W.phiY W.cY) →
    (∀ i j k (d : κ × P9Pt) (t : ℂ), t ≠ 0 → AtlasInChart W.OY d i →
      AtlasInChart W.OY d j → AtlasInChart W.OY d k →
      f1ContactToPhase (atlasCoord W.phiY d i) t ∈ W.O3Op i j k) →
    ∃ (α : Type) (_ : Fintype α) (d : α → Fin n)
      (F : α → H3FibreWindowV5) (Z₀ : α → Set F1QuadricPt),
      let l := L ∘ d
      let u := r ∘ d
      let σ := A.angle ∘ u
      let U := fun i => f1SkyConeSet ∩ Z₀ i
      let q := fun i z => (h1FrameConePointV1 (σ i,false) z).1
      let w := fun i z => (l i).χ μ (q i z)
      let a := A.slot ∘ u
      let label := fun i => (l i).j
      let mv := fun i j => h3FibreMoveV5 (O μ.1) (l i).i (l j).i
      let J := fun i j y =>
        let x := (l i).χInv μ y
        (l j).gain μ (mv i j x) * A.symbol O (a i) (a j) μ x * ((l i).gain μ x)⁻¹
      let old := fun i j z e => A.left e = a i ∧ A.right e = a j ∧
        μ ∈ (A.tile e).W ∧ q i z ∈ (A.tile e).X
      let mixed := fun i j z T => ∃ Δ P M N S,
        μ.1 ∈ Δ ∧ (l i).a.f μ (h1ChosenStraighteningAxisV1 (q i z) 1) ∈ P ∧
          (l i).square (l j) O Z Δ P M N S T
      let transported := fun i j e (T : D → F1ZSym) v =>
        (l i).G μ (h3OriginActionV6 (l i).a μ (T μ.1) ((A.tile e).send μ ((l j).F μ v)))
      (∀ i, H3FibreWindowFitsV5 Y μ (l i).j (l i).b (F i) ∧
        IsOpen (Z₀ i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
        ContinuousOn (q i) (U i) ∧ ContinuousOn (w i) (U i) ∧
        ∀ z ∈ U i, z ∈ f1SkyConeChartDom (σ i) ∧ (μ,q i z) ∈ A.core (u i) ∧
          q i z ∈ V (d i) ∧ w i z ∈ (F i).V) ∧
      (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j,
        P1P1Same (σ i).1 (σ i).2 (q i z 0,q i z 1) (σ j).1 (σ j).2 (q j z 0,q j z 1) ∧
        (let v := p1p1Coord (σ i) (σ j) (q i z 0,q i z 1)
         (![v.1,v.2] : H3ModQ)) = q j z) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j,
        mv i j (q i z) = q j z ∧ h3FibreMoveV5 W (label i) (label j) (w i z) = w j z ∧
        J i j (w i z) = (l j).gain μ (q j z) * A.symbol O (a i) (a j) μ (q i z) /
          (l i).gain μ (q i z) ∧
        (∃ e, old i j z e) ∧ (∃ T, mixed i j z T) ∧
        ∀ e T, old i j z e → mixed i j z T →
          H3FibreGermRatioV5 W μ.2 (label i) (label j) (F i) (F j) (w i z)
            (transported i j e T) (J i j) ∧
          ∀ R, IsOpen R → w j z ∈ R → ∀ v, opModIsAnalytic 0 (h1SymbolCone R) v →
            opModPrincipal 0 (transported i j e T v) (w i z 0,w i z 1) 1 =
              opModPrincipal 0 v (w j z 0,w j z 1) 1 * J i j (w i z)) ∧
      (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, J i j (w i z) * J j k (w j z) = J i k (w i z)) ∧
      let c := fun i j z => h3FibreRatioV5 (Y μ.1) μ.2 (label i) (label j) (F i) (F j) (J i j) (w i z)
      let solves := fun b : α → ℂ => ∀ i j, ∀ z ∈ U i ∩ U j, b i * c i j z = b j
      ∀ o, ∀ r : ℂ, r ≠ 0 → ∃ b : α → ℂ, b o = r ∧ (∀ i, b i ≠ 0) ∧ solves b ∧
        (∀ f, solves f → ∀ i, f i = (f o / r) * b i) ∧
        ∀ i j, ∀ z ∈ U i ∩ U j, ∀ Q' : OpModSec → OpModSec,
          H3FibreGermRatioV5 (Y μ.1) μ.2 (label i) (label j) (F i) (F j) (w i z) Q' (J i j) →
          let u := w i z
          let dest := h3FibreMoveV5 (Y μ.1) (label i) (label j) u
          ∀ T S : Set H3ModQ, IsOpen T → u ∈ T → IsOpen S → dest ∈ S →
            ∃ X W : Set H3ModQ, IsOpen X ∧ u ∈ X ∧ X ⊆ T ∩ (F i).V ∧
              IsOpen W ∧ dest ∈ W ∧ W ⊆ S ∩ (F j).V ∧
              let Wi := h1SymbolCone X
              let Wj := h1SymbolCone W
              OpModOvPair (Y μ.1) μ.2 (label i) (label j) Wj Wi ∧
              OpModOvPair (Y μ.1) μ.2 (label j) (label i) Wi Wj ∧
              (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q' v)) ∧
              ∀ d v, opModIsAnalytic d Wj v →
                opModEqOn Wi
                  (opModSmul (b i) ((F i).read ((Y μ.1).tauMod μ.2 (label i) (label j) ((F j).back v))))
                  (Q' (opModSmul (b j) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
