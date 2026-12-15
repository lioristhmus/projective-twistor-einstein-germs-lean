module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Read the symbol and actual mixed square on any simultaneous
source cone cover. Individual coordinate changes may be arbitrary,
but after removal of their principal constants the quotient is given
by the same analytic formula throughout each component. -/
def T_h_4_returned_ratio_on_open_parent_v6 : Prop :=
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
    (∀ b, (L b).i = A.lab (A.slot (r b)) ∧ (L b).a = A.N (A.slot (r b)) ∧
      (L b).valid O Z f h p ∧ IsOpen (V b) ∧ V b ⊆ (L b).St) →
    (∀ b, μ ∈ (L b).Ω) →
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
    (∀ i j q, W.rootTrans i j μ.2 (W.modPatch i).1 (W.modPatch i).2 q =
      h4P1RootTrans (W.modPatch i) (W.modPatch j)
        (p1p1Coord (W.modPatch i) (W.modPatch i) q)) →
    (∀ i (q : ℂ × ℂ) (V : Set H3ModQ), IsOpen V → IsPreconnected V →
        (![q.1,q.2] : H3ModQ) ∈ V → IsCompact (closure V) →
        (∀ z ∈ closure V, ((z 0,z 1),(1 : ℂ)) ∈ W.modDom μ.2 i) →
          ∃ r θ φ st, H1ChosenStraighteningV1 W μ.2 i q V r θ φ st id id) →
    ∀ {α : Type} (d : α → Fin n) (Z₀ : α → Set F1QuadricPt),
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
      let ρ := fun i => W.modPatch (label i)
      let Λ := fun (i j : α) z => h4P1RootTrans (ρ i) (ρ j) (w i z 0,w i z 1)
      let tilt := fun (ν : D × MPt) (i j : α) z =>
        (l j).gain ν (q j z) * A.symbol O (a i) (a j) ν (q i z) / (l i).gain ν (q i z)
      let c := fun i j z => Λ i j z / tilt μ i j z
      let window := fun i (F : H3FibreWindowV5) (b : ℂ) =>
        H3FibreWindowFitsV5 Y μ (label i) (l i).b F ∧ b ≠ 0 ∧
        ∀ X, IsOpen X → X ⊆ F.V → ∀ v, opModIsAnalytic 0 (h1SymbolCone X) v →
          ∀ h ∈ h1SymbolCone X, opModPrincipal 0 (F.read v) h.1 h.2 = b * opModPrincipal 0 v h.1 h.2
      (∀ i, ContinuousOn (q i) (U i) ∧ ∀ z ∈ U i, (μ,q i z) ∈ A.core (u i) ∧ q i z ∈ V (d i)) →
      (∀ i j, ∀ z ∈ U i ∩ U j,
        P1P1Same (σ i).1 (σ i).2 (q i z 0,q i z 1) (σ j).1 (σ j).2 (q j z 0,q j z 1) ∧
        (let v := p1p1Coord (σ i) (σ j) (q i z 0,q i z 1)
         (![v.1,v.2] : H3ModQ)) = q j z) →
      (∀ i, ∀ z ∈ U i, AnalyticAt ℂ (fun ν => (l i).χ ν (q i z)) μ ∧
        ∃ F b, window i F b ∧ w i z ∈ F.V) ∧
      (∀ i j, ∀ z ∈ U i ∩ U j, AnalyticAt ℂ (fun ν => tilt ν i j z) μ ∧
        Λ i j z ≠ 0 ∧ tilt μ i j z ≠ 0 ∧
        p1p1Coord (ρ i) (ρ j) (w i z 0,w i z 1) = (w j z 0,w j z 1) ∧
        (∀ᶠ y in 𝓝[U i ∩ U j] z, c i j y = c i j z)) ∧
      (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
        tilt μ i j z * tilt μ j k z = tilt μ i k z) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j,
        (∃ e, old i j z e) ∧ (∃ T, mixed i j z T) ∧
        ∀ I B g h, window i I g → window j B h → w i z ∈ I.V → w j z ∈ B.V →
        ∀ e T, old i j z e → mixed i j z T →
          let Q := transported i j e T
          H3FibreGermRatioV5 W μ.2 (label i) (label j) I B (w i z) Q (J i j) ∧
          J i j (w i z) = tilt μ i j z ∧
          c i j z = h3FibreRatioV5 W μ.2 (label i) (label j) I B (J i j) (w i z) * h / g ∧
          ∀ m n : ℂ, m * c i j z = n →
          ∀ X V : Set H3ModQ, IsOpen X → w i z ∈ X → IsOpen V → w j z ∈ V →
            ∃ P N : Set H3ModQ, IsOpen P ∧ w i z ∈ P ∧ P ⊆ X ∩ I.V ∧
              IsOpen N ∧ w j z ∈ N ∧ N ⊆ V ∩ B.V ∧
              let Wi := h1SymbolCone P
              let Wj := h1SymbolCone N
              OpModOvPair W μ.2 (label i) (label j) Wj Wi ∧
              OpModOvPair W μ.2 (label j) (label i) Wi Wj ∧
              (∀ k v, opModIsAnalytic k Wj v → opModIsAnalytic k Wi (Q v)) ∧
              ∀ k v, opModIsAnalytic k Wj v →
                opModEqOn Wi (opModSmul (m / g) (I.read (W.tauMod μ.2 (label i) (label j) (B.back v))))
                  (Q (opModSmul (n / h) v))

end ProjectiveTwistorEinsteinGerms.Cards
end
