module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_atlas_v6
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

/-- Choose a finite family of vertical links once. Every incidence
among their open angular cells has a mixed square on an actual phase
neighbourhood for every nearby moving point, jointly in the parameters. -/
def T_h_4_native_finite_cells_v6 : Prop :=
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
    (allow : Fin A.M → H4NativeLinkV6 D ι κ → α → Prop)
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
    let sel := fun (i : Fin A.M) (l : H4NativeLinkV6 D ι κ) (c : α) =>
      l.i = A.lab (A.slot i) ∧ l.a = A.N (A.slot i) ∧ (O p).modPatch l.i = A.angle i ∧
      l.valid O Z f h p ∧ l.j = H.base.rootAtlas.index c ∧
      ((π p,f (p,0)),l.u) ∈ H.base.rootCore c ∧ allow i l c
    (∀ i, IsCompact (A.core i)) → (∀ i, ∀ᶠ q in 𝓝 p, (O q).modPatch i = (O p).modPatch i) →
    (∀ i x, ((p,(0 : MPt)),x) ∈ A.core i → ∃ l c, sel i l c ∧ l.v = x) →
    ∃ (n : ℕ) (r : Fin n → Fin A.M) (L : Fin n → H4NativeLinkV6 D ι κ)
        (c : Fin n → α) (V : Fin n → Set H3ModQ),
      (∀ b, sel (r b) (L b) (c b) ∧ IsOpen (V b) ∧ V b ⊆ (L b).St) ∧
      ∀ᶠ μ : D × MPt in 𝓝 (p,0),
        (∀ b, μ ∈ (L b).Ω) ∧
        (∀ i x, (μ,x) ∈ A.core i → ∃ b, r b = i ∧ x ∈ V b) ∧
        ∀ b d, ∀ u ∈ V b, ∀ v ∈ V d,
          let σ := A.angle (r b)
          let τ := A.angle (r d)
          P1P1Same σ.1 σ.2 (u 0,u 1) τ.1 τ.2 (v 0,v 1) →
          ∃ Δ P M N S U, μ.1 ∈ Δ ∧ (L b).a.f μ (h1ChosenStraighteningAxisV1 u 1) ∈ P ∧
            (L b).square (L d) O Z Δ P M N S U

end ProjectiveTwistorEinsteinGerms.Cards
end
