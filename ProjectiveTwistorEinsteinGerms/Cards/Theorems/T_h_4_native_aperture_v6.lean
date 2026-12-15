module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- An actual horizontal original edge sandwiched between two vertical
returns. The last angular test is arbitrary. Both the transport law
and the symbol are obtained on the very same small open image. -/
def T_h_4_native_aperture_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (l m : H4NativeLinkV6 D ι κ)
    (Δ : Set D) (P M N S : Set F1PhasePt) (U : D → F1ZSym),
    l.valid O Z f h p → m.valid O Z f h p → l.square m O Z Δ P M N S U →
    ∀ (μ : D × MPt) (T V : Set H3ModQ) (z t u v : ℝ)
      (L : OpModSec → OpModSec) (J : H3ModQ → ℂ),
    let Ξ := f1ContactSymplect ((O μ.1).phiY l.i m.i) ((O μ.1).cY l.i m.i)
    let Ψ := f1ContactSymplect ((Z μ.1).phiY l.j m.j) ((Z μ.1).cY l.j m.j)
    let χ := h3FibreMoveV5 (O μ.1) l.i m.i
    let Φ := fun w => m.a.r μ (Ξ (l.a.f μ w))
    let Q := fun w => l.G μ (h3OriginActionV6 l.a μ (U μ.1) (L (m.F μ w)))
    let K := fun q => (l.gain μ q)⁻¹
    let π := fun w => l.b.up μ ((Z μ.1).phiOp l.j m.j (m.b.down μ w))
    μ.1 ∈ Δ → μ ∈ l.Ω → μ ∈ m.Ω →
    IsOpen T → IsOpen V → 0 < z → 0 < t → 0 < u → 0 < v →
    h3Tube T z t ⊆ h3Tube l.a.V l.a.z l.a.θ →
    h3Tube V u v ⊆ h3Tube m.a.V m.a.z m.a.θ →
    (∀ y ∈ h1SymbolCone T, opModPrincipal 0 (L opModGen0) y.1 y.2 = J ![y.1.1,y.1.2]) →
    (∀ q ∈ T, J q ≠ 0) →
    (∀ w ∈ h3Tube T z t, Ξ (l.a.f μ w) = m.a.f μ (Φ w)) →
    (∀ q ∈ T, ∃ c : ℂ, c ≠ 0 ∧ ∀ d : ℂ, d ≠ 0 →
      Φ (h1ChosenStraighteningAxisV1 q d) = h1ChosenStraighteningAxisV1 (χ q) (c*d)) →
    (∀ X Y r s, IsOpen X → X ⊆ T → IsOpen Y → Y ⊆ V → 0 < r → r ≤ z → r ≤ t →
      0 < s → s ≤ u → s ≤ v → MapsTo χ X Y → MapsTo Φ (h3Tube X r r) (h3Tube Y s s) →
      H3OriginSemilinearV6 l.a μ m.a μ X Y r r s s Ξ ((O μ.1).phiOp l.i m.i) L) →
    ∀ (q : H3ModQ) (R : Set H3ModQ) (x : ℝ),
    q ∈ l.St → q ∈ T → χ q ∈ V → χ q ∈ m.St →
    l.a.f μ (h1ChosenStraighteningAxisV1 q 1) ∈ P →
    IsOpen R → m.χ μ (χ q) ∈ R → R ⊆ m.R → 0 < x → x ≤ m.r →
    m.b.f μ '' h3Tube R x x ⊆ S →
    ∃ A r, IsOpen A ∧ l.χ μ q ∈ A ∧ A ⊆ l.χ μ '' l.St ∧ 0 < r ∧
      h3Tube A r r ⊆ h3Tube l.b.V l.b.z l.b.θ ∧
      IsOpen (l.b.f μ '' h3Tube A r r) ∧ f1IsConic (l.b.f μ '' h3Tube A r r) ∧
      l.b.f μ '' h3Tube A r r ⊆ (Z μ.1).OOp l.j m.j ∧
      MapsTo Ψ (l.b.f μ '' h3Tube A r r) (m.b.f μ '' h3Tube R x x) ∧
      h4IsOpModSemiOn (h3Tube R x x) (h1SymbolCone R) (h1SymbolCone A)
        h4GermStdModAct h4GermStdModAct π Q ∧
      ∀ y ∈ A,
                let a := l.χInv μ y
                let b := χ a
                a ∈ l.St ∩ T ∧ b ∈ m.St ∩ V ∧ l.χ μ a = y ∧ m.χ μ b ∈ R ∧
                l.a.f μ (h1ChosenStraighteningAxisV1 a 1) ∈ P ∧
                m.gain μ b * J a * K a ≠ 0 ∧ ∀ h : ℂ, h ≠ 0 →
                  opModPrincipal 0 (Q opModGen0) (y 0,y 1) h = m.gain μ b * J a * K a ∧
                  ∀ sectionValue, opModIsAnalytic 0 (h1SymbolCone R) sectionValue →
                    opModPrincipal 0 (Q sectionValue) (y 0,y 1) h =
                    opModPrincipal 0 sectionValue (m.χ μ b 0,m.χ μ b 1) 1 * (m.gain μ b * J a * K a)

end ProjectiveTwistorEinsteinGerms.Cards
end
