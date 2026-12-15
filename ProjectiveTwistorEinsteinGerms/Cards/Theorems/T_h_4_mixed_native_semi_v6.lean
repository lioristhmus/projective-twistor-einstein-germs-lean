module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Three physical sides and the uniform square on their common
restriction produce a test on the fourth side, even when its two
endpoint tubes are not onto each other. The operator used there is
the specified original transition of Z. -/
def T_h_4_mixed_native_semi_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (l m : H4NativeLinkV6 D ι κ)
    (Δ : Set D) (P M N S : Set F1PhasePt) (U : D → F1ZSym),
    l.valid O Z f h p → m.valid O Z f h p → l.square m O Z Δ P M N S U →
    ∀ (μ : D × MPt) (A B C R : Set H3ModQ) (r s t u v w x y : ℝ)
      (L : OpModSec → OpModSec),
    let Y := l.b.f μ '' h3Tube A r s
    let X := l.a.f μ '' h3Tube B t u
    let W := m.b.f μ '' h3Tube R x y
    let act := h3OriginActionV6 l.a μ
    let Q := fun z => l.G μ (act (U μ.1) (L (m.F μ z)))
    let Ξ := f1ContactSymplect ((O μ.1).phiY l.i m.i) ((O μ.1).cY l.i m.i)
    let Ψ := f1ContactSymplect ((Z μ.1).phiY l.j m.j) ((Z μ.1).cY l.j m.j)
    let π := (Z μ.1).phiOp l.j m.j
    μ.1 ∈ Δ → μ ∈ l.b.W → μ ∈ l.a.W → μ ∈ m.a.W → μ ∈ m.b.W →
    IsOpen A → IsOpen B → IsOpen C → IsOpen R →
    0 < r → 0 < s → 0 < t → 0 < u → 0 < v → 0 < w → 0 < x → 0 < y →
    h3Tube A r s ⊆ h3Tube l.b.V l.b.z l.b.θ → h3Tube B t u ⊆ h3Tube l.a.V l.a.z l.a.θ →
    h3Tube C v w ⊆ h3Tube m.a.V m.a.z m.a.θ → h3Tube R x y ⊆ h3Tube m.b.V m.b.z m.b.θ →
    H3OriginSemilinearV6 l.b μ l.a μ A B r s t u (l.s μ.1) (l.back μ.1) (l.G μ) →
    H3OriginSemilinearV6 l.a μ m.a μ B C t u v w Ξ ((O μ.1).phiOp l.i m.i) L →
    H3OriginSemilinearV6 m.a μ m.b μ C R v w x y (m.g μ.1) (m.k μ.1) (m.F μ) →
    X ⊆ P → Y ⊆ M → W ⊆ S →
    MapsTo Ψ Y W ∧
    h4IsOpModSemiOn W (h1SymbolCone R) (h1SymbolCone A)
      (h3OriginActionV6 m.b μ) (h3OriginActionV6 l.b μ) π Q ∧
    h4IsOpModSemiOn (h3Tube R x y) (h1SymbolCone R) (h1SymbolCone A)
      h4GermStdModAct h4GermStdModAct (fun T => l.b.up μ (π (m.b.down μ T))) Q ∧
    (∀ e z, opModIsAnalytic e (h1SymbolCone R) z →
      opModIsAnalytic e (h1SymbolCone C) (m.F μ z) ∧
      opModIsAnalytic e (h1SymbolCone B) (L (m.F μ z)) ∧
      opModIsAnalytic e (h1SymbolCone B) (act (U μ.1) (L (m.F μ z)))) ∧
    ∀ z, opModIsAnalytic 0 (h1SymbolCone R) z → ∀ q ∈ h1SymbolCone B,
      opModPrincipal 0 (act (U μ.1) (L (m.F μ z))) q.1 q.2 =
      opModPrincipal 0 (L (m.F μ z)) q.1 q.2

end ProjectiveTwistorEinsteinGerms.Cards
end
