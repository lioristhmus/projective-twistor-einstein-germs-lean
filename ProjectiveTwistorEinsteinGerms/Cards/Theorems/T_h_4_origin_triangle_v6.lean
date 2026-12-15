module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_triangle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- H.4. For any fixed choices of the three independent quantizers,
put a single comparison on the actual marked triple. The hypotheses
on the old associator concern the original operator parents alone. -/
def T_h_4_origin_triangle_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (Λ : D → ℂ) (Ω : Set D) (i j k : ι)
    (B₁ B₂ B₃ : Set D) (W₁ S₁ W₂ S₂ W₃ S₃ : Set F1PhasePt)
    (a b c : D → F1ZSym → F1ZSym) (U V R : D → F1ZSym),
    let f := fun p => f1ContactSymplect ((O p).phiY i j) ((O p).cY i j)
    let g := fun p => f1ContactSymplect ((O p).phiY j k) ((O p).cY j k)
    let h := fun p => f1ContactSymplect ((O p).phiY i k) ((O p).cY i k)
    (∀ p ∈ Ω, H3OriginAlgebraV4 (Λ p) (O p)) →
    H4OriginGaugeV6 B₁ S₁ W₁ f (fun p => (O p).phiOp i j) a U →
    H4OriginGaugeV6 B₂ S₂ W₂ g (fun p => (O p).phiOp j k) b V →
    H4OriginGaugeV6 B₃ S₃ W₃ h (fun p => (O p).phiOp i k) c R →
    (∀ p ∈ B₃, S₃ ⊆ (O p).OOp k i) →
    ∀ (B : Set D) (P : Set F1PhasePt), B ⊆ Ω →
      (∀ p ∈ B, P ⊆ (O p).O3Op i j k) →
      f4FamilyIsAnalytic 0 B P (fun p => (O p).COp i j k) →
      ∀ p ∈ B, p ∈ B₁ → p ∈ B₂ → p ∈ B₃ →
      ∀ z ∈ P, z ∈ W₁ → z ∈ W₃ → f p z ∈ W₂ →
      ∃ Δ W I L Ct, p ∈ Δ ∧ z ∈ W ∧ f p z ∈ I ∧ h p z ∈ L ∧
        Δ ⊆ Ω ∩ B₁ ∩ B₂ ∩ B₃ ∧ W ⊆ W₁ ∩ W₃ ∧ I ⊆ S₁ ∩ W₂ ∧ L ⊆ S₂ ∩ S₃ ∧
        H4OriginTriangleV6 O i j k Δ W I L a b c U V R Ct

end ProjectiveTwistorEinsteinGerms.Cards

end
