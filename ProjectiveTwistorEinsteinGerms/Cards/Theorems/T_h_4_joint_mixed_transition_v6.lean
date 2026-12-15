module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_mixed_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- The transported transition in the recovered frames works jointly in the
parameter and point on a common open product, and the original moving
transition is recovered by the specified vertical (full mixed jets).
The input angular test and the original output neighbourhood are arbitrary.
This uses the same links, operator square and original tile as the
all-order comparison with the actual regenerated sheaf. -/
def T_h_4_joint_mixed_transition_v6 : Prop :=
  ∀ {D ι κ β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (f : D × MPt → MPt) (h : D → CalibratedAffineHom ι κ)
    (p : D) (l m : H4NativeLinkV6 D ι κ)
    (Δ : Set D) (P M N S : Set F1PhasePt) (U : D → F1ZSym),
    l.valid O Z f h p → m.valid O Z f h p → l.square m O Z Δ P M N S U →
    ∀ (A : H3OriginAtlasV6 D ι β E) (R : ∀ b, H3GeometricRootV4 (O b))
      (G : Set (D × MPt)) (B : Set D) (s η t : ℝ),
    A.valid O R G B s η t → A.liveTriangles O →
    ∀ (j : Fin A.M) (e : E), l.i = A.lab (A.left e) → m.i = A.lab (A.right e) →
    l.a = A.N (A.left e) → m.a = A.N (A.right e) → A.right e = A.slot j →
    ∀ μ ∈ l.Ω ∩ m.Ω, μ.1 ∈ Δ → μ ∈ (A.tile e).W →
    ∀ q ∈ l.St,
      let y := h3FibreMoveV5 (O μ.1) l.i m.i q
      q ∈ (A.tile e).X → y ∈ m.St → (μ,y) ∈ A.core j →
      l.a.f μ (h1ChosenStraighteningAxisV1 q 1) ∈ P →
      ∀ X K Y : Set H3ModQ, IsOpen X → m.χ μ y ∈ X → X ⊆ m.R →
        IsOpen K → l.χ μ q ∈ K → IsOpen Y → q ∈ Y →
        ∃ (W : Set (D × MPt)) (L V : Set H3ModQ),
          let T := fun ν v => h3OriginActionV6 l.a ν (U ν.1) ((A.tile e).send ν (m.F ν v))
          let Q := fun ν v => l.G ν (T ν v)
          IsOpen W ∧ μ ∈ W ∧ W ⊆ l.Ω ∩ m.Ω ∩ (A.tile e).W ∧
          IsOpen L ∧ l.χ μ q ∈ L ∧ L ⊆ K ∩ l.R ∧
          IsOpen V ∧ q ∈ V ∧ V ⊆ Y ∩ l.St ∧
          (∀ ν ∈ W, ν.1 ∈ Δ ∧ MapsTo (l.χ ν) V L ∧
            MapsTo (fun z => m.χ ν (h3FibreMoveV5 (O ν.1) l.i m.i z)) V X) ∧
          ∀ W', IsOpen W' → W' ⊆ W → ∀ d v, h4JointModuleFamilyV1 W' X d v →
            h4JointModuleFamilyV1 W' L d (fun ν => Q ν (v ν)) ∧
            H4OriginModuleEquationV6 W' V d
              (fun ν => l.F ν (Q ν (v ν))) (fun ν => T ν (v ν))

end ProjectiveTwistorEinsteinGerms.Cards
end
