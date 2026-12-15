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

/-- A normalized reading of the actual regenerated module carries the
prescribed vector with exactly the analytic multiplier of the native
link.  This holds in *any* admissible reading, on all smaller windows
and for arbitrary sections of order zero. -/
def T_h_4_native_vector_readout_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (l : H4NativeLinkV6 D ι κ) (μ : D × MPt) (q : H3ModQ),
    let Y := fun b => h4ReindexPointV1 (Z b) (fun x => f (b,x))
    OpIsLocallyStandardModuleAtV2 (Y μ.1) μ.2 → l.valid O Z f h p → μ ∈ l.Ω → q ∈ l.St →
    AnalyticAt ℂ (fun ν => l.gain ν q) μ ∧ l.gain μ q ≠ 0 ∧ l.χ μ q ∈ l.R ∧
    ∀ (I : H3FibreWindowV5) (g w : ℂ),
      H3FibreWindowFitsV5 Y μ l.j l.b I →
      g ≠ 0 →
      (∀ S : Set H3ModQ, IsOpen S → S ⊆ I.V →
        ∀ v, opModIsAnalytic 0 (h1SymbolCone S) v → ∀ p ∈ h1SymbolCone S,
          opModPrincipal 0 (I.read v) p.1 p.2 = g * opModPrincipal 0 v p.1 p.2) →
      ∀ X, IsOpen X → l.χ μ q ∈ X → X ⊆ I.V → X ⊆ l.R →
      ∀ v, opModIsAnalytic 0 (h1SymbolCone X) v →
      opModPrincipal 0 (opModSmul (w / g) (l.F μ (I.read v))) (q 0,q 1) 1 =
        w * l.gain μ q * opModPrincipal 0 v (l.χ μ q 0,l.χ μ q 1) 1

end ProjectiveTwistorEinsteinGerms.Cards
end
