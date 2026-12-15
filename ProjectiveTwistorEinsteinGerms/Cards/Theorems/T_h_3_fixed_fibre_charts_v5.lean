module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

open Metric

/-- Before looking at even one edge choose finitely many physical
standardizations at a fixed parameter. Only the supplied angular cores
are used; the retained patches cover the full projective sky. -/
def T_h_3_fixed_fibre_charts_v5 : Prop :=
  ∀ {D ι I : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Fintype I]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt)
    (lab : I → ι) (N : I → H3JointVertexV5 (D × MPt))
    (core : I → Set ((D × MPt) × H3ModQ)) (η : ℝ),
    let Y := O p.1
    let angle := fun i => Y.modPatch (lab i)
    let same := fun (γ : P1P1Chart) (w : ℂ × ℂ) i (q : H3ModQ) =>
      P1P1Same γ.1 γ.2 w (angle i).1 (angle i).2 (q 0,q 1)
    (∀ i, Y.UOp i ⊆ f1ConicSector) →
    OpIsLocallyStandardModuleAtV2 Y p.2 →
    (∀ i, H3VertexRealizesV5 O (lab i) (N i)) →
    (∀ i, IsCompact (core i) ∧ ∀ q, (p,q) ∈ core i → p ∈ (N i).W ∧ q ∈ (N i).V) →
    0 < η →
    (∀ γ w, ∃ i, ∃ q, same γ w i q ∧ closedBall (p,q) η ⊆ core i) →
    ∃ (α : Type) (_ : Fintype α) (slot : α → I) (A : α → H3FibreWindowV5)
      (V : α → Set H3ModQ),
      (∀ i, H3FibreWindowFitsV5 O p (lab (slot i)) (N (slot i)) (A i) ∧
        IsOpen (V i) ∧ IsPreconnected (V i) ∧ (V i).Nonempty ∧ V i ⊆ (A i).V ∧
        ∀ q ∈ V i, (p,q) ∈ core (slot i)) ∧
      ∀ γ w, ∃ i, ∃ q ∈ V i, same γ w (slot i) q

end ProjectiveTwistorEinsteinGerms.Cards
end
