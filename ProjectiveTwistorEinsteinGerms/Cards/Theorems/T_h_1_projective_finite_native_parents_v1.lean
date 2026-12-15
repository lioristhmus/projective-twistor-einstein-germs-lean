module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric
open scoped Topology Matrix

/-- Select a single finite system of the original two-way operator charts.
The local witnesses need only contain the two actual lifts in their open domains.
Nonintersecting chart origins are never queried. The enlargement leaves the
sheaf actions, corrected inverse, diagram edge and parameter windows unchanged. -/
def T_h_1_projective_finite_native_parents_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C : Type} [Fintype ι]
    {Ω : Set (H1PassiveParameterV1 k)} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (K : ι → Set (H1PassivePointV1 k × H3ModQ))
    (σ : ι → P1P1Chart),
    (∀ i, IsCompact (K i)) →
    (∀ i p, p ∈ K i → (O p.1.1.1 p.1.1.2).modPatch i = σ i) →
    (∀ i, ContinuousOn (fun p : H1PassivePointV1 k × H3ModQ =>
      h1SymbolSkyLift (O p.1.1.1 p.1.1.2) p.1.2 i ((p.2 0,p.2 1),1)) (K i)) →
    (∀ i j s q r, (s,q) ∈ K i → (s,r) ∈ K j →
      P1P1Same (σ i).1 (σ i).2 (q 0,q 1) (σ j).1 (σ j).2 (r 0,r 1) →
      ∃ B : H1BufferedOriginalOverlapV1 Ω D O,
        B.i = i ∧ B.j = j ∧ s.1 ∈ B.param ∧
        h1SymbolSkyLift (O s.1.1 s.1.2) s.2 i ((q 0,q 1),1) ∈ B.U_i ∧
        h1SymbolSkyLift (O s.1.1 s.1.2) s.2 j ((r 0,r 1),1) ∈ B.U_j) →
    ∃ (n : ℕ) (P : Fin n → H1BufferedOriginalOverlapV1 Ω D O),
      ∀ i j (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ K i →
      let Q := O s.1.1 s.1.2
      let w := p1p1Coord (Q.modPatch i) (Q.modPatch j) (q 0,q 1)
      (s,(![w.1,w.2] : H3ModQ)) ∈ K j →
      ((Q.modPatch i).1 ≠ (Q.modPatch j).1 → q 0 ≠ 0) →
      ((Q.modPatch i).2 ≠ (Q.modPatch j).2 → q 1 ≠ 0) →
      ∃ b, (P b).i = i ∧ (P b).j = j ∧ s.1 ∈ (P b).param ∧
        h1SymbolSkyLift Q s.2 i ((q 0,q 1),1) ∈ (P b).core_i ∧
        h1SymbolSkyLift Q s.2 j (w,1) ∈ (P b).core_j

end ProjectiveTwistorEinsteinGerms.Cards
end
