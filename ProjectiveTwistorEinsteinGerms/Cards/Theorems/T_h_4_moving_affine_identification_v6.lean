module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Each actual moving vertical agrees on its whole angular chart with
the affine comparison, as a germ in the two passive and moving bases.
No assertion of uniform chart domains of an arbitrarily chosen
representative of the affine germ is required. The first identity,
with its analytic representative, is valid on the entire link. -/
def T_h_4_moving_affine_identification_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (l : H4NativeLinkV6 D ι κ),
    let S := fun t => opToCalibratedAffine (O t)
    let T := fun t => opToCalibratedAffine (Z t)
    let src := fun (μ : D × MPt) (q : H3ModQ) =>
      let X := O μ.1
      let σ := X.modPatch l.i
      X.Q μ.2 σ.1 σ.2 (q 0,q 1)
    let dst := fun (μ : D × MPt) (q : H3ModQ) =>
      let X := Z μ.1
      let σ := X.modPatch l.j
      let u := l.χ μ q
      X.Q (f μ) σ.1 σ.2 (u 0,u 1)
    let y := fun (μ : D × MPt) q => atlasCoord (O μ.1).phiY (src μ q) l.i
    let w := fun (μ : D × MPt) q => atlasCoord (Z μ.1).phiY (dst μ q) l.j
    l.valid O Z f h p →
    (∀ μ ∈ l.Ω, ∀ q ∈ l.St,
      AtlasInChart (O μ.1).OY (src μ q) l.i ∧ AtlasInChart (Z μ.1).OY (dst μ q) l.j ∧
      AnalyticAt ℂ (fun t : D × P9Pt => l.Φ t.1 t.2) (μ.1,y μ q) ∧
      l.Φ μ.1 (y μ q) = w μ q ∧ l.c μ.1 (y μ q) ≠ 0 ∧
      l.Ψ μ.1 (w μ q) = y μ q) ∧
    ((∀ᶠ t in 𝓝 p, IsCalibratedAffineComparison (S t) (T t) (h t) ∧
      IsHoloAtlas 5 (O t).UY (O t).OY (O t).phiY ∧ IsHoloAtlas 5 (Z t).UY (Z t).OY (Z t).phiY) →
      ∀ᶠ t in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), (t,x) ∈ l.Ω ∧
        ∀ q ∈ l.St,
          AtlasMapsTo (O t).OY (O t).phiY (Z t).OY (Z t).phiY (h t).Vsrc (h t).f
            (src (t,x) q) (dst (t,x) q) ∧
          AtlasMapsTo (Z t).OY (Z t).phiY (O t).OY (O t).phiY (h t).Vtgt (h t).fInv
            (dst (t,x) q) (src (t,x) q) ∧
          ∀ᶠ z in 𝓝 (y (t,x) q), AtlasMapsTo (O t).OY (O t).phiY (Z t).OY (Z t).phiY
            (h t).Vsrc (h t).f (l.i,z) (l.j,l.Φ t z))

end ProjectiveTwistorEinsteinGerms.Cards
end
