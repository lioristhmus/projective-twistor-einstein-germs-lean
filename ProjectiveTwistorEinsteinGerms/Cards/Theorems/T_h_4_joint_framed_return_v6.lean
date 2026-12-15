module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Fix one conic cover on an open neighbourhood of each retained
parameter and its marked point. Transport the actual framed section
using the generated relative root and the same native tile. The
corrected readings of the actual module transitions work in every order
and fix the entire vector for an analytic framed family. On one common W, transport of each joint input
represents the actual physical transition in every normalized reading.
The square holds in mixed jets on these same smaller products. -/
def T_h_4_joint_framed_return_v6 : Prop :=
  ∀ {k : ℕ} {κ V E U C α β : Type}
    [Fintype κ] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {Dg : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {Y : GenerationParam k → ℂ → IndependentOperatorTuple κ}
    {sites : Set (H1PassivePointV1 k)}
    (H : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R Dg L Y sites)
    {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (π : D → H1PassiveParameterV1 k) (O : D → IndependentOperatorTuple ι)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) {β₀ E₀ : Type} (A : H3OriginAtlasV6 D ι β₀ E₀)
    (R₀ : ∀ b, H3GeometricRootV4 (O b)) (G : Set (D × MPt)) (B : Set D) (s η t : ℝ)
    (Ω : Set D) (back : D → ι → ι → F1ZSym → F1ZSym) (Λ : D → ℂ),
    let Z := fun b => Y (π b).1 (π b).2
    let S := fun b => opToCalibratedAffine (O b)
    let T := fun b => opToCalibratedAffine (Z b)
    A.valid O R₀ G B s η t → (∀ e, A.liveEdge O e) → A.liveTriangles O →
    p ∈ B → IsOpen G → (∀ μ ∈ G, (O μ.1).coneFrame μ.2 ≠ 0) →
    p ∈ Ω → H3PassiveInvertibleEdgesV5 Ω O back →
    (∀ q ∈ Ω, H3OriginAlgebraV4 (Λ q) (O q)) → AnalyticAt ℂ π p →
    (∀ i, ∀ᶠ q in 𝓝 p, (O q).modPatch i = (O p).modPatch i) →
    f (p,0) = 0 → AnalyticAt ℂ f (p,0) →
    (∀ᶠ q in 𝓝 p, q ∈ Ω ∧ IsCalibratedAffineComparison (S q) (T q) (h q) ∧
       IsCalibratedAffineObject (Λ q) (S q) ∧ IsIndependentOperatorObjectV2 (Λ q) (Z q)) →
    (∀ᶠ μ : D × MPt in 𝓝 (p,0), (π μ.1,f μ) ∈ H.skyParent ∧
      let b := μ.1
      OpIsLocallyStandardModuleAtV2 (Z b) (f μ) ∧
      ((∀ i j q, (Z b).rootTrans i j (f μ) ((Z b).modPatch i).1 ((Z b).modPatch i).2 q =
                h4P1RootTrans ((Z b).modPatch i) ((Z b).modPatch j)
                  (p1p1Coord ((Z b).modPatch i) ((Z b).modPatch i) q)) ∧
              (Z b).coneFrame (f μ) = 1 ∧
              (∀ i (q : ℂ × ℂ) (V : Set H3ModQ), IsOpen V → IsPreconnected V →
                (![q.1,q.2] : H3ModQ) ∈ V → IsCompact (closure V) →
                (∀ z ∈ closure V, ((z 0,z 1),(1 : ℂ)) ∈ (Z b).modDom (f μ) i) →
                  ∃ r θ φ st, H1ChosenStraighteningV1 (Z b) (f μ) i q V r θ φ st id id)) ∧
      (∀ i j, (Z b).OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Z b).OY i j}) ∧
      (∀ i j l, (Z b).O3Op i j l = {q ∈ f1ConicSector |
        f1PhaseToContact q ∈ (Z b).OY i j ∧
        (Z b).phiY i j (f1PhaseToContact q) ∈ (Z b).OY j l ∧ f1PhaseToContact q ∈ (Z b).OY i l})) →
    (∀ (l : Fin A.M) (v : H3ModQ), ((p,(0 : MPt)),v) ∈ A.core l →
      let i := A.lab (A.slot l)
      let φ := (O p).modPatch i
      ∃ (c : α) (w : H3ModQ) (m : H3JointVertexV5 (D × MPt)),
        let j := H.base.rootAtlas.index c
        let ψ := (Z p).modPatch j
        let ct := fun y => A.g (A.slot l) y v
        let cs := fun y : D × MPt => (H.base.rootAtlas.line c).frame.line ((π y.1,f y),w) 1
        ((π p,0),w) ∈ H.base.rootCore c ∧
        AtlasMapsTo (O p).OY (O p).phiY (Z p).OY (Z p).phiY (h p).Vsrc (h p).f
          ((O p).Q 0 φ.1 φ.2 (v 0,v 1)) ((Z p).Q 0 ψ.1 ψ.2 (w 0,w 1)) ∧
        m.V ⊆ H.base.rootAtlas.V c ∧ (∀ y ∈ m.W, (π y.1,f y) ∈ H.base.rootAtlas.X c ∩ H.skyParent) ∧
        H4MovingReturnAtV6 O Z f h i j (A.N (A.slot l)) m p v w ct cs) →
    let allow := fun (i : Fin A.M) (l : H4NativeLinkV6 D ι κ) (c : α) =>
      ((p,(0 : MPt)),l.v) ∈ A.core i ∧
      l.ct = (fun y => A.g (A.slot i) y l.v) ∧
      l.cs = (fun y : D × MPt => (H.base.rootAtlas.line c).frame.line ((π y.1,f y),l.u) 1) ∧
      l.b.V ⊆ H.base.rootAtlas.V c ∧
      (∀ y ∈ l.b.W, (π y.1,f y) ∈ H.base.rootAtlas.X c ∩ H.skyParent) ∧
      let φ := (O p).modPatch l.i
      let ψ := (Z p).modPatch l.j
      AtlasMapsTo (O p).OY (O p).phiY (Z p).OY (Z p).phiY (h p).Vsrc (h p).f
        ((O p).Q 0 φ.1 φ.2 (l.v 0,l.v 1)) ((Z p).Q 0 ψ.1 ψ.2 (l.u 0,l.u 1))
    let sel := fun (i : Fin A.M) (l : H4NativeLinkV6 D ι κ) (c : α) =>
      l.i = A.lab (A.slot i) ∧ l.a = A.N (A.slot i) ∧ (O p).modPatch l.i = A.angle i ∧
      l.valid O Z f h p ∧ l.j = H.base.rootAtlas.index c ∧
      ((π p,f (p,0)),l.u) ∈ H.base.rootCore c ∧ allow i l c

    ∃ (n : ℕ) (r : Fin n → Fin A.M) (L : Fin n → H4NativeLinkV6 D ι κ)
        (c : Fin n → α) (V : Fin n → Set H3ModQ),
      (∀ b, sel (r b) (L b) (c b) ∧ IsOpen (V b) ∧ V b ⊆ (L b).St) ∧
      (∀ᶠ μ : D × MPt in 𝓝 (p,0),
        (∀ b, μ ∈ (L b).Ω) ∧
        (∀ i x, (μ,x) ∈ A.core i → ∃ b, r b = i ∧ x ∈ V b) ∧
        (∀ b d, ∀ u ∈ V b, ∀ v ∈ V d,
          let σ := A.angle (r b)
          let τ := A.angle (r d)
          P1P1Same σ.1 σ.2 (u 0,u 1) τ.1 τ.2 (v 0,v 1) →
          ∃ Δ P M N S U, μ.1 ∈ Δ ∧ (L b).a.f μ (h1ChosenStraighteningAxisV1 u 1) ∈ P ∧
            (L b).square (L d) O Z Δ P M N S U) ∧
        (μ ∈ B ×ˢ closedBall (0 : MPt) s →
        let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
        let W := Y μ.1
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
                      (Q' (opModSmul (b j) v)))) ∧
      ∃ (S₀ : Set (D × MPt)) (δ₀ : Type) (_ : Fintype δ₀)
        (d : δ₀ → Fin n) (Z₀ : δ₀ → Set F1QuadricPt),
        let l := L ∘ d
        let u := r ∘ d
        let σ := A.angle ∘ u
        let U := fun i => f1SkyConeSet ∩ Z₀ i
        let q := fun i z => (h1FrameConePointV1 (σ i,false) z).1
        let a := A.slot ∘ u
        let label := fun i => (l i).j
        let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
        let w := fun μ i z => (l i).χ μ (q i z)
        let ρ := fun (μ : D × MPt) i => (Z μ.1).modPatch (label i)
        let tilt := fun (μ : D × MPt) (i j : δ₀) z =>
          (l j).gain μ (q j z) * A.symbol O (a i) (a j) μ (q i z) / (l i).gain μ (q i z)
        let ratio := fun μ i j z =>
          h4P1RootTrans (ρ μ i) (ρ μ j) (w μ i z 0,w μ i z 1) / tilt μ i j z
        let window := fun μ i (I : H3FibreWindowV5) (g : ℂ) =>
          H3FibreWindowFitsV5 Y μ (label i) (l i).b I ∧ g ≠ 0 ∧
          ∀ X, IsOpen X → X ⊆ I.V → ∀ v, opModIsAnalytic 0 (h1SymbolCone X) v →
            ∀ h ∈ h1SymbolCone X, opModPrincipal 0 (I.read v) h.1 h.2 = g * opModPrincipal 0 v h.1 h.2
        let root := fun (μ : D × MPt) i z => (H.base.rootAtlas.line (c (d i))).frame.line
          ((π μ.1,f μ),w μ i z) 1
        let native := fun (μ : D × MPt) i z => A.g (a i) μ (q i z)
        let vector := fun (μ : D × MPt) => (O μ.1).coneFrame μ.2
        let solves := fun μ (b : δ₀ → ℂ) =>
          ∀ i j, ∀ z ∈ U i ∩ U j, b i * ratio μ i j z = b j
        IsOpen S₀ ∧ (p,(0 : MPt)) ∈ S₀ ∧ S₀ ⊆ G ∧
        (∀ i, IsOpen (Z₀ i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
          ContinuousOn (q i) (U i) ∧
          ∀ z ∈ U i, z ∈ f1SkyConeChartDom (σ i) ∧ q i z ∈ V (d i) ∧
            AnalyticOnNhd ℂ (fun μ => w μ i z) S₀ ∧
            AnalyticOnNhd ℂ (fun μ => root μ i z) S₀ ∧
            AnalyticOnNhd ℂ (fun μ => native μ i z) S₀ ∧
            AnalyticOnNhd ℂ (fun μ => (l i).gain μ (q i z)) S₀ ∧
            ∀ μ ∈ S₀, μ ∈ (l i).Ω ∧ (μ,q i z) ∈ A.core (u i) ∧
              w μ i z ∈ (l i).R ∧ root μ i z ≠ 0 ∧ native μ i z ≠ 0 ∧
              (l i).gain μ (q i z) ≠ 0 ∧
              ∃ I g, window μ i I g ∧ w μ i z ∈ I.V) ∧
        (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
        (∀ i j, ∀ z ∈ U i ∩ U j,
          AnalyticOnNhd ℂ (fun μ => ratio μ i j z) S₀ ∧
          AnalyticOnNhd ℂ (fun μ => tilt μ i j z) S₀ ∧
          ∀ μ ∈ S₀, ratio μ i j z ≠ 0 ∧
            p1p1Coord (ρ μ i) (ρ μ j) (w μ i z 0,w μ i z 1) = (w μ j z 0,w μ j z 1) ∧
            h3FibreMoveV5 (O μ.1) (l i).i (l j).i (q i z) = q j z ∧
            ∀ᶠ y in 𝓝[U i ∩ U j] z, ratio μ i j y = ratio μ i j z) ∧
        (∀ μ ∈ S₀, ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k,
          ratio μ i j z * ratio μ j k z = ratio μ i k z) ∧
        (∀ μ ∈ S₀, vector μ ≠ 0 ∧ (Z μ.1).coneFrame (f μ) = 1) ∧
        (AnalyticOnNhd ℂ vector S₀ →
          ∀ o, ∀ z₀ ∈ U o, ∃ b : D × MPt → δ₀ → ℂ,
            (∀ i, AnalyticOnNhd ℂ (fun μ => b μ i) S₀) ∧
            (∀ μ ∈ S₀,
              let W := Y μ.1
              let old := fun i j z e => A.left e = a i ∧ A.right e = a j ∧
                μ ∈ (A.tile e).W ∧ q i z ∈ (A.tile e).X
              let mixed := fun i j z T => ∃ Δ P M N R,
                μ.1 ∈ Δ ∧ (l i).a.f μ (h1ChosenStraighteningAxisV1 (q i z) 1) ∈ P ∧
                  (l i).square (l j) O Z Δ P M N R T
              let transported := fun i j e (T : D → F1ZSym) v =>
                (l i).G μ (h3OriginActionV6 (l i).a μ (T μ.1) ((A.tile e).send μ ((l j).F μ v)))
              (∀ i, b μ i ≠ 0) ∧ solves μ (b μ) ∧
              b μ o * (l o).gain μ (q o z₀) * root μ o z₀ = native μ o z₀ * vector μ ∧
              (∀ b', solves μ b' →
                b' o * (l o).gain μ (q o z₀) * root μ o z₀ = native μ o z₀ * vector μ →
                ∀ i, b' i = b μ i) ∧
              (∀ I g, window μ o I g →
                ∀ X, IsOpen X → w μ o z₀ ∈ X → X ⊆ I.V → X ⊆ (l o).R →
                ∀ v, opModIsAnalytic 0 (h1SymbolCone X) v →
                opModPrincipal 0 v (w μ o z₀ 0,w μ o z₀ 1) 1 = root μ o z₀ →
                opModPrincipal 0 (opModSmul (b μ o / g) ((l o).F μ (I.read v)))
                  (q o z₀ 0,q o z₀ 1) 1 = native μ o z₀ * vector μ) ∧
              ∀ i j, ∀ z ∈ U i ∩ U j,
                (∃ e, old i j z e) ∧ (∃ T, mixed i j z T) ∧
                ∀ I J g h, window μ i I g → window μ j J h → w μ i z ∈ I.V → w μ j z ∈ J.V →
                ∀ e T, old i j z e → mixed i j z T →
                  let Q := transported i j e T
                  ∀ X V : Set H3ModQ, IsOpen X → w μ i z ∈ X → IsOpen V → w μ j z ∈ V →
                    ∃ P N : Set H3ModQ, IsOpen P ∧ w μ i z ∈ P ∧ P ⊆ X ∩ I.V ∧
                      IsOpen N ∧ w μ j z ∈ N ∧ N ⊆ V ∩ J.V ∧
                      let Wi := h1SymbolCone P
                      let Wj := h1SymbolCone N
                      OpModOvPair W μ.2 (label i) (label j) Wj Wi ∧
                      OpModOvPair W μ.2 (label j) (label i) Wi Wj ∧
                      (∀ k v, opModIsAnalytic k Wj v → opModIsAnalytic k Wi (Q v)) ∧
                      ∀ k v, opModIsAnalytic k Wj v →
                        opModEqOn Wi
                          (opModSmul (b μ i / g) (I.read (W.tauMod μ.2 (label i) (label j) (J.back v))))
                          (Q (opModSmul (b μ j / h) v))) ∧
            ∀ μ ∈ S₀, ∀ i j, ∀ z ∈ U i ∩ U j,
              ∃ (e : E₀) (T : D → F1ZSym) (Δ : Set D) (P M N R : Set F1PhasePt),
                let A₀ := fun ν v => h3OriginActionV6 (l i).a ν (T ν.1)
                  ((A.tile e).send ν ((l j).F ν v))
                let Q := fun ν v => (l i).G ν (A₀ ν v)
                A.left e = a i ∧ A.right e = a j ∧ q i z ∈ (A.tile e).X ∧
                (l i).square (l j) O Z Δ P M N R T ∧
                ∀ X K V : Set H3ModQ, IsOpen X → w μ j z ∈ X → X ⊆ (l j).R →
                  IsOpen K → w μ i z ∈ K → IsOpen V → q i z ∈ V →
                  ∃ (W : Set (D × MPt)) (L' V' : Set H3ModQ),
                    IsOpen W ∧ μ ∈ W ∧ W ⊆ S₀ ∧
                    IsOpen L' ∧ w μ i z ∈ L' ∧ L' ⊆ K ∩ (l i).R ∧
                    IsOpen V' ∧ q i z ∈ V' ∧ V' ⊆ V ∩ (l i).St ∧
                    (∀ ν ∈ W, ν.1 ∈ Δ ∧ ν ∈ (A.tile e).W ∧
                      (l i).a.f ν (h1ChosenStraighteningAxisV1 (q i z) 1) ∈ P ∧
                      w ν i z ∈ L' ∧ w ν j z ∈ X) ∧
                    ∀ W', IsOpen W' → W' ⊆ W → ∀ k v, h4JointModuleFamilyV1 W' X k v →
                      h4JointModuleFamilyV1 W' L' k (fun ν => Q ν (v ν)) ∧
                      H4OriginModuleEquationV6 W' V' k
                        (fun ν => (l i).F ν (Q ν (v ν))) (fun ν => A₀ ν (v ν)) ∧
                      ∀ ν ∈ W', ∀ I J g h, window ν i I g → window ν j J h →
                        w ν i z ∈ I.V → w ν j z ∈ J.V →
                        ∃ X' Y', IsOpen X' ∧ w ν i z ∈ X' ∧ X' ⊆ L' ∩ I.V ∧
                          IsOpen Y' ∧ w ν j z ∈ Y' ∧ Y' ⊆ X ∩ J.V ∧
                          let Z' := Y ν.1
                          let WI := h1SymbolCone X'
                          let WJ := h1SymbolCone Y'
                          OpModOvPair Z' ν.2 (label i) (label j) WJ WI ∧
                          OpModOvPair Z' ν.2 (label j) (label i) WI WJ ∧
                          opModEqOn WI (opModSmul (b ν i / g)
                            (I.read (Z'.tauMod ν.2 (label i) (label j)
                              (J.back (opModSmul (h / b ν j) (v ν)))))) (Q ν (v ν)))

end ProjectiveTwistorEinsteinGerms.Cards
end
