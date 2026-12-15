module
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

/-- On a specified triple of windows, open chart maps with coincident
composition on the old side. The crossing of two original sectors uses
the full phase-space compatibility on the third intersection. -/
def T_h_3_original_chart_triangle_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (μ : D × MPt)
    (ia jb kc : ι) (a b c : H3JointVertexV5 (D × MPt))
    (Di Dj Dk : Set F1PhasePt) (xi xj xk : F1PhasePt) (F G H : F1PhasePt → F1PhasePt),
    let Y := O μ.1
    let R := fun s t => f1ContactSymplect (Y.phiY s t) (Y.cY s t)
    let T := fun v : H3JointVertexV5 (D × MPt) => h3Tube v.V v.z v.θ
    (∀ i j, Y.OOp i j ⊆ Y.UOp i) →
    (∀ i, Y.UOp i ⊆ f1ConicSector) →
    (∀ i j, MapsTo f1PhaseToContact (Y.OOp i j) (Y.OY i j)) →
    IsHoloAtlas 5 Y.UY Y.OY Y.phiY →
    (∀ p : ι × P9Pt, ∀ t : ℂ, t ≠ 0 → AtlasInChart Y.OY p ia →
      AtlasInChart Y.OY p jb → AtlasInChart Y.OY p kc →
      f1ContactToPhase (atlasCoord Y.phiY p ia) t ∈ Y.O3Op ia jb kc) →
    H3VertexRealizesV5 O ia a → H3VertexRealizesV5 O jb b → H3VertexRealizesV5 O kc c →
    μ ∈ a.W → μ ∈ b.W → μ ∈ c.W →
    xi ∈ Di → xj ∈ Dj → xk ∈ Dk → Di ⊆ T a → Dj ⊆ T b → Dk ⊆ T c →
    (∀ z ∈ Di, a.f μ z ∈ Y.OOp ia jb ∧ R ia jb (a.f μ z) = b.f μ (F z)) →
    (∀ z ∈ Dj, b.f μ z ∈ Y.OOp jb kc ∧ R jb kc (b.f μ z) = c.f μ (G z)) →
    (∀ z ∈ Di, a.f μ z ∈ Y.OOp ia kc ∧ R ia kc (a.f μ z) = c.f μ (H z)) →
      ∃ (pa pb pc : OpenPartialHomeomorph F1PhasePt F1PhasePt),
        let chart := fun (p : OpenPartialHomeomorph F1PhasePt F1PhasePt) D M =>
          D ⊆ p.source ∧ MapsTo p D M ∧
          ∀ x ∈ D, ∀ c : ℂ, c ≠ 0 → p (x.1, c • x.2) = ((p x).1, c • (p x).2)
        let R := fun s t => f1ContactSymplect (Y.phiY s t) (Y.cY s t)
        chart pa Di (Y.O3Op ia jb kc) ∧
        chart pb Dj (Y.OOp jb kc) ∧ chart pc Dk (Y.UOp kc) ∧
        (∀ x ∈ Di, F x ∈ Dj → R ia jb (pa x) = pb (F x)) ∧
        (∀ x ∈ Dj, G x ∈ Dk → R jb kc (pb x) = pc (G x)) ∧
        (∀ x ∈ Di, H x ∈ Dk → R ia kc (pa x) = pc (H x)) ∧
        f1IsSheafLocalOpMap pa.target Di (a.up μ) pa ∧
        f1IsSheafLocalOpMap Dj pb.target (b.down μ) pb.symm ∧
        f1IsSheafLocalOpMap pb.target Dj (b.up μ) pb ∧
        f1IsSheafLocalOpMap Dk pc.target (c.down μ) pc.symm ∧
        (∀ B U, IsOpen B → f1IsConic B → B ⊆ pb.target →
          IsOpen U → f1IsConic U → U ⊆ Dj → MapsTo pb U B → MapsTo pb.symm B U →
          ∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((b.down μ) ((b.up μ) Q)) Q)

end ProjectiveTwistorEinsteinGerms.Cards
end
