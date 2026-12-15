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

/-- At a fixed base point keep the same two operators on an open
neighbourhood of angles. Local contact representatives of the affine
germ need only agree near the marked angle in each passive fibre. -/
def T_h_4_angular_affine_germ_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (l : H4NativeLinkV6 D ι κ),
    let S := fun t => opToCalibratedAffine (O t)
    let T := fun t => opToCalibratedAffine (Z t)
    let good := fun (l : H4NativeLinkV6 D ι κ) (a : H3ModQ) =>
      let y := fun t =>
        let Q := O t
        let σ := Q.modPatch l.i
        atlasCoord Q.phiY (Q.Q 0 σ.1 σ.2 (a 0,a 1)) l.i
      let z := l.χ (p,0) a
      let s := (Z p).modPatch l.j
      let P := (Z p).Q (f (p,0)) s.1 s.2 (z 0,z 1)
      let w := atlasCoord (Z p).phiY P l.j
      let r := fun t => l.a.f (t,(0 : MPt)) (h1ChosenStraighteningAxisV1 a 1)
      H3ConicPairV5 l.Δ l.A l.B l.g l.s l.k l.back ∧
      p ∈ l.Δ ∧ r p ∈ l.A ∧ l.g p (r p) ∈ l.B ∧ ContinuousAt r p ∧
      (∃ u : ℂ, u ≠ 0 ∧ l.g p (r p) = f1ContactToPhase w u) ∧
      AtlasInChart (Z p).OY P l.j ∧ l.Φ p (y p) = w ∧
      ∀ᶠ t in 𝓝 p, AtlasInChart (O t).OY
        ((O t).Q 0 ((O t).modPatch l.i).1 ((O t).modPatch l.i).2 (a 0,a 1)) l.i ∧
        (∃ u : ℂ, u ≠ 0 ∧ r t = f1ContactToPhase (y t) u) ∧
        ∀ᶠ x in 𝓝 (y t),
          AtlasMapsTo (O t).OY (O t).phiY (Z t).OY (Z t).phiY (h t).Vsrc (h t).f
            (l.i,x) (l.j,l.Φ t x) ∧ l.c t x ≠ 0 ∧
          ∀ v, p81ContactForm (l.Φ t x) (fderiv ℂ (l.Φ t) x v) = l.c t x * p81ContactForm x v
    l.valid O Z f h p →
    (∀ᶠ t in 𝓝 p, IsCalibratedAffineComparison (S t) (T t) (h t) ∧
      IsHoloAtlas 5 (O t).UY (O t).OY (O t).phiY ∧ IsHoloAtlas 5 (Z t).UY (Z t).OY (Z t).phiY) →
    ContinuousAt (l.χ (p,0)) l.v ∧ l.χ (p,0) l.v = l.u ∧
    ∀ᶠ q in 𝓝 l.v, q ∈ l.St ∧ good l q

end ProjectiveTwistorEinsteinGerms.Cards
end
