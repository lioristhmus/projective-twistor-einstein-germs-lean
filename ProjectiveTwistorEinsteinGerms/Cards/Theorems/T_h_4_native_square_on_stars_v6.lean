module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- On one open angular star for each admitted vertical lift over
the prescribed affine map, every incident pair of stars admits a
joint square for the same chosen vertical lifts. -/
def T_h_4_native_square_on_stars_v6 : Prop :=
  ∀ {k : ℕ} {κ V E U C α β : Type}
    [Fintype κ] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {Dg : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {Y : GenerationParam k → ℂ → IndependentOperatorTuple κ}
    {sites : Set (H1PassivePointV1 k)}
    (H : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R Dg L Y sites)
    {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (π : D → H1PassiveParameterV1 k) (O : D → IndependentOperatorTuple ι)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D)
    (Ω : Set D) (back : D → ι → ι → F1ZSym → F1ZSym) (Λ : D → ℂ),
    let Z := fun b => Y (π b).1 (π b).2
    let S := fun b => opToCalibratedAffine (O b)
    let T := fun b => opToCalibratedAffine (Z b)
    p ∈ Ω → H3PassiveInvertibleEdgesV5 Ω O back →
    (∀ q ∈ Ω, H3OriginAlgebraV4 (Λ q) (O q)) → AnalyticAt ℂ π p →
    IsSkyEmbedding (Z p).OY (Z p).phiY ((Z p).Q (f (p,0))) →
    (∀ᶠ q in 𝓝 p, IsCalibratedAffineComparison (S q) (T q) (h q) ∧
      IsSkyIncidence (S q).U (S q).O (S q).phi (S q).alpha (S q).c (S q).Q ∧
      IsSkyIncidence (T q).U (T q).O (T q).phi (T q).alpha (T q).c (T q).Q ∧
      h4IsDarbouxCalibratedAffine (S q) ∧ h4IsDarbouxCalibratedAffine (T q)) →
    let adm := fun (l : H4NativeLinkV6 D ι κ) (c : α) =>
      l.valid O Z f h p ∧ l.j = H.base.rootAtlas.index c ∧
      ((π p,f (p,0)),l.u) ∈ H.base.rootCore c ∧
      ∀ᶠ q in 𝓝 p, (O q).modPatch l.i = (O p).modPatch l.i
    ∃ V : H4NativeLinkV6 D ι κ → α → Set H3ModQ,
      (∀ l c, adm l c → IsOpen (V l c) ∧ l.v ∈ V l c ∧ V l c ⊆ l.St) ∧
      ∀ l m c d, adm l c → adm m d →
      ∀ u ∈ V l c, ∀ v ∈ V m d,
        let σ := (O p).modPatch l.i
        let τ := (O p).modPatch m.i
        P1P1Same σ.1 σ.2 (u 0,u 1) τ.1 τ.2 (v 0,v 1) →
        ∃ Δ A M N S U, p ∈ Δ ∧ l.a.f (p,0) (h1ChosenStraighteningAxisV1 u 1) ∈ A ∧
          l.square m O Z Δ A M N S U

end ProjectiveTwistorEinsteinGerms.Cards
end
