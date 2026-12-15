module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_moving_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- A bridge from pointwise original affine comparisons to moving
bidirectional action comparisons. The source and target are the same
charts picked by the retained axes. The particular affine maps need
no jointly chosen domains. -/
def T_h_4_native_to_return_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (a b : H3JointVertexV5 (D × MPt))
    (p₀ : D) (v u : H3ModQ) (ct cs : (D × MPt) → ℂ)
    {U V : Set D} {P Q : Set (D × MPt)}
    {X : H1SkyHomogeneousPtV1 D → ι × (Fin 5 → ℂ)}
    {Y : H1SkyHomogeneousPtV1 D → κ × (Fin 5 → ℂ)},
    let p := (p₀,(0 : MPt))
    let O' := fun t => h4ReindexPointV1 (Z t) (fun x => f (t,x))
    let S := fun q => opToCalibratedAffine (O q)
    let T := fun q => opToCalibratedAffine (Z q)
    let A := (O p₀).modPatch i
    let B := (Z p₀).modPatch j
    H1RelativeContactSkyCoordinatesV1 U P S X →
    H1RelativeContactSkyCoordinatesV1 V Q T Y →
    p ∈ P → p ∈ Q → AnalyticAt ℂ f p →
    (∀ᶠ q in 𝓝 p₀, IsCalibratedAffineComparison (S q) (T q) (h q) ∧
      (h q).base =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
      IsSkyIncidence (S q).U (S q).O (S q).phi (S q).alpha (S q).c (S q).Q ∧
      IsSkyIncidence (T q).U (T q).O (T q).phi (T q).alpha (T q).c (T q).Q ∧
      IsCalibratedAffineSkyLift (S q).O (S q).phi (S q).c (S q).Q (S q).a (S q).tau ∧
      h4IsDarbouxCalibratedAffine (S q) ∧ h4IsDarbouxCalibratedAffine (T q)) →
    (∀ᶠ q in 𝓝 p₀, (O q).modPatch i = A ∧ (Z q).modPatch j = B) →
    H3VertexRealizesV5 O i a → H3VertexRealizesV5 O' j b →
    p ∈ a.W → p ∈ b.W → v ∈ a.V → u ∈ b.V →
    AnalyticAt ℂ ct p → AnalyticAt ℂ cs p → ct p ≠ 0 → cs p ≠ 0 →
    AtlasMapsTo (O p₀).OY (O p₀).phiY (Z p₀).OY (Z p₀).phiY (h p₀).Vsrc (h p₀).f
      ((O p₀).Q 0 A.1 A.2 (v 0,v 1)) ((Z p₀).Q 0 B.1 B.2 (u 0,u 1)) →
    H4MovingReturnAtV6 O Z f h i j a b p₀ v u ct cs

end ProjectiveTwistorEinsteinGerms.Cards

end
