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

/-- Fix actual comparison data before asking for a horizontal overlap.
On arbitrary original and return neighbourhoods expose all the maps
of the same return, including a two-sided cofinal module test. -/
def T_h_4_named_native_link_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (a b : H3JointVertexV5 (D × MPt))
    (p₀ : D) (v u : H3ModQ) (ct cs : (D × MPt) → ℂ),
    let named := fun l : H4NativeLinkV6 D ι κ => l.i = i ∧ l.j = j ∧ l.a = a ∧ l.b = b ∧
      l.v = v ∧ l.u = u ∧ l.ct = ct ∧ l.cs = cs ∧ l.valid O Z f h p₀
    (H4MovingReturnAtV6 O Z f h i j a b p₀ v u ct cs →
      ∀ L M : Set ((D × MPt) × H3ModQ), L ∈ 𝓝 ((p₀,(0 : MPt)),v) →
      M ∈ 𝓝 ((p₀,(0 : MPt)),u) →
      ∃ l : H4NativeLinkV6 D ι κ, named l ∧ l.Ω ×ˢ l.St ⊆ L ∧ l.Ω ×ˢ l.R ⊆ M) ∧
    ∀ box, H4MovingReturnBoxV6 O Z f h i j a b p₀ v u ct cs box →
      ∃ l : H4NativeLinkV6 D ι κ, named l ∧ box = l.Ω ×ˢ l.St ∧
        ∀ L M : Set ((D × MPt) × H3ModQ), L ∈ 𝓝 ((p₀,(0 : MPt)),v) →
        M ∈ 𝓝 ((p₀,(0 : MPt)),u) →
        ∃ t : H4NativeLinkV6 D ι κ, named t ∧ t.Ω ×ˢ t.St ⊆ L ∧ t.Ω ×ˢ t.R ⊆ M ∧
          t.χ = l.χ ∧ t.χInv = l.χInv ∧ t.Φ = l.Φ ∧ t.Ψ = l.Ψ ∧ t.c = l.c ∧
          t.J = l.J ∧ t.k = l.k ∧ t.back = l.back

end ProjectiveTwistorEinsteinGerms.Cards
end
