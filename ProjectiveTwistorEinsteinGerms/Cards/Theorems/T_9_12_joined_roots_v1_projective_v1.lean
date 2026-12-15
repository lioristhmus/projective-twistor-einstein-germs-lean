module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology Matrix

/-- H.4 and J.6. For the tagged hit windows on the original sky, read the
same old coordinates on every sheet at a star center. On the whole star
keep the actual reversed operator edges and the endpoint root frames.
Only the center needs to belong to all the indicated compact root cores.
Extra neighborhoods for every ordered tuple of at most four active tags
can be chosen before taking a single finite refinement. -/
def T_9_12_joined_roots_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β Tag : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β] [Fintype Tag]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D Λ O sites),
    let B := H1PassiveParameterV1 k
    let Q := fun s : B => O s.1 s.2
    let J := F.base.rootAtlas
    let X := B × SkySpinPoint
    let Sky : Set X := (a.retained ×ˢ closedBall (0 : ℂ) Rrad) ×ˢ univ
    let Reading := (B × P9Pt) × H3ModQ
    ∀ (label : Tag → α) (L : Tag → Set Reading) (ctr : Tag → Reading)
      (r w : Tag → ℝ) (hit : Tag → B × P9Pt → ι × P9Pt)
      (angle : Tag → B × H3ModQ → H3ModQ)
      (Γ Δ : Tag → Set B) (Y : Tag → Set H3ModQ)
      (S T V' W : Tag → Set F1PhasePt)
      (G H : Tag → B → F1PhasePt → F1PhasePt)
      (A K : Tag → B → F1ZSym → F1ZSym),
    let idx := fun t => J.index (label t)
    let patch := fun t s => (Q s).modPatch (idx t)
    let u := fun z : P9Pt => (![z 2,z 4] : H3ModQ)
    let model := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let old := fun t s (q : H3ModQ) =>
      (s,skySpinChart (patch t s).1 (patch t s).2 (q 0,q 1))
    let e := fun t (y : Reading) => old t y.1.1 y.2
    let core := fun t => e t '' L t
    let ray := fun t s (q : H3ModQ) => h912LegCoordV1 (Q s) (idx t) (q 0,q 1)
    let edge := fun t => h912InverseEdgeV1 (Δ t) (S t) (T t) (V' t) (W t) (G t) (H t) (A t) (K t)
    (∀ t, r t < w t ∧ ∀ y ∈ L t,
      y ∈ closedBall (ctr t) (r t) ∧ CompactModelSky y.1.2 ∧
      ((y.1.1,0),y.2) ∈ F.base.rootCore (label t) ∧
      let s := y.1.1
      let σ := patch t s
      AtlasSame (Q s).OY (Q s).phiY (hit t y.1) ((Q s).Q 0 σ.1 σ.2 (y.2 0,y.2 1))) →
    (∀ t,
      let s₀ := (ctr t).1.1
      let z₀ := (ctr t).1.2
      let σ := patch t s₀
      IsOpen (Γ t) ∧ IsOpen (Y t) ∧ Γ t ⊆ Δ t ∧ edge t ∧
      (∀ s ∈ Γ t, ∀ q ∈ Y t, ∀ d : ℂ, d ≠ 0 →
        let p := f1ContactToPhase (ray t s q) d
        p ∈ W t ∧ G t s p ∈ V' t ∧ H t s (G t s p) = p) ∧
      ∀ s ∈ ball s₀ (w t), ∀ z ∈ ball z₀ (w t),
        let q := angle t (s,u z)
        s ∈ Γ t ∧ q ∈ Y t ∧ (s,0) ∈ J.X (label t) ∧ q ∈ J.V (label t) ∧ patch t s = σ ∧
        ∀ b d v, AtlasSame (Q s).OY (Q s).phiY (hit t (s,model (u z))) ((Q s).Q 0 b d v) ↔
          P1P1Same b d v σ.1 σ.2 (q 0,q 1)) →
    (∀ (U₀ : ↥Sky → Set X) (V₀ : ↥Sky → Tag → Set X) (Z : ↥Sky → Tag → Set Reading),
      (∀ x, U₀ x ∈ 𝓝 x.val) →
      (∀ x t, x.val ∈ core t → V₀ x t ∈ 𝓝 x.val) →
      (∀ x t, ∀ y ∈ L t, e t y = x.val → Z x t ∈ 𝓝 y) →
      ∃ (l : ℕ) (W₀ : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W₀ b ∧
        ∀ b, IsOpen (W₀ b) ∧ (pt b).val ∈ W₀ b ∩ core (tag b) ∧
          IsCompact (h4ClosedStar W₀ b) ∧ h4ClosedStar W₀ b ⊆ U₀ (center b) ∧
          (∀ t, (h4ClosedStar W₀ b ∩ core t).Nonempty → (center b).val ∈ core t) ∧
          (∀ t, (center b).val ∈ core t → h4ClosedStar W₀ b ⊆ V₀ (center b) t) ∧
          (∀ t, ∀ y ∈ L t, e t y ∈ h4ClosedStar W₀ b → y ∈ Z (center b) t) ∧
          ∀ d, (closure (W₀ b) ∩ closure (W₀ d)).Nonempty →
            (center b).val ∈ core (tag d) ∧ closure (W₀ d) ⊆ h4ClosedStar W₀ b) →
    let valid := fun t (x : X) (q : H3ModQ) =>
      let s := x.1
      let c := label t
      old t s q = x ∧ (s,0) ∈ J.X c ∧ q ∈ J.V c ∧
      patch t s = patch t (ctr t).1.1 ∧ s ∈ Γ t ∧ q ∈ Y t ∧
      edge t ∧ s ∈ Δ t ∧ f1ContactToPhase (ray t s q) 1 ∈ W t ∧
      (∀ d : ℂ, d ≠ 0 →
        let p := f1ContactToPhase (ray t s q) d
        ((q 0,q 1),d) ∈ (Q s).modDom 0 (idx t) ∧
        p ∈ (Q s).UOp (idx t) ∧ p ∈ W t ∧ G t s p ∈ V' t ∧ H t s (G t s p) = p) ∧
      ∀ R : H4OriginalRootAtEndpointV1 (α := α) (Q s) 0,
        h4EndpointKeepsRootAtlasV1 J (s,0) R →
        R.atlas.index c = idx t ∧ 0 ∈ R.atlas.X c ∧ q ∈ R.atlas.V c ∧
        R.atlas.standard c 0 = J.standard c (s,0) ∧
        (R.atlas.line c).frame.line (0,q) = (J.line c).frame.line ((s,0),q) ∧
        (R.atlas.line c).frame.relativeSquare (0,q) = (J.line c).frame.relativeSquare ((s,0),q) ∧
        (R.atlas.line c).frame.baseFrame 0 = (J.line c).frame.baseFrame (s,0) ∧
        f1ContactToPhase (h912LegCoordV1 (Q s) (R.atlas.index c) (q 0,q 1)) 1 ∈ W t
    let centerRead := fun t (x : X) =>
      ∃ z q, ((x.1,z),q) ∈ L t ∧ ((x.1,0),q) ∈ F.base.rootCore (label t) ∧
        angle t (x.1,u z) = q ∧ valid t x q
    (∀ (x : X) t t' q q', valid t x q → valid t' x q' →
      old t x.1 q = old t' x.1 q' ∧
      P1P1Same (patch t x.1).1 (patch t x.1).2 (q 0,q 1)
        (patch t' x.1).1 (patch t' x.1).2 (q' 0,q' 1)) ∧
    (∀ t x, x ∈ core t → centerRead t x) ∧
    ∃ parent : Tag → Set X,
      (∀ t, IsOpen (parent t) ∧ core t ⊆ parent t ∧ ∀ x ∈ parent t, ∃ q, valid t x q) ∧
      ∀ (reserve : ↥Sky → (n : Fin 5) → (Fin n.val → Tag) → Set X),
      (∀ (x : ↥Sky) (n : Fin 5) (ts : Fin n.val → Tag), (∀ j, x.val ∈ core (ts j)) → reserve x n ts ∈ 𝓝 x.val) →
      ∃ (l : ℕ) (W₀ : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W₀ b ∧
        ∀ b,
          let x := center b
          let star := h4ClosedStar W₀ b
          IsOpen (W₀ b) ∧ (pt b).val ∈ W₀ b ∩ core (tag b) ∧ IsCompact star ∧
          (∀ t, (star ∩ core t).Nonempty → x.val ∈ core t) ∧
          (∀ d, (closure (W₀ b) ∩ closure (W₀ d)).Nonempty →
            x.val ∈ core (tag d) ∧ closure (W₀ d) ⊆ star) ∧
          (∀ t, x.val ∈ core t → centerRead t x.val ∧ star ⊆ parent t) ∧
          ∀ (n : Fin 5) (ts : Fin n.val → Tag), (∀ j, x.val ∈ core (ts j)) → star ⊆ reserve x n ts

end ProjectiveTwistorEinsteinGerms.Cards
end
