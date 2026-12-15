module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.3–H.4. Pull a realized vertex back by a jointly holomorphic change
of the marked point. The same tube and both original operator maps work
on the entire inverse image in the given parent. Tests may vary in all
new variables. The jets are taken after composition in the marked point,
even when the change is not invertible. -/
def T_h_4_joint_reindex_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (i : ι) (b : H3JointVertexV5 (D × MPt))
    (U : Set (D × MPt)) (F : D × MPt → MPt),
    let σ := fun μ : D × MPt => (μ.1, F μ)
    let R := fun p => h4ReindexPointV1 (O p) (fun x => F (p,x))
    H3VertexRealizesV5 O i b → IsOpen U → AnalyticOnNhd ℂ F U →
    ∃ b' : H3JointVertexV5 (D × MPt),
      b' = ⟨U ∩ σ ⁻¹' b.W, b.V, b.z, b.θ, b.old, b.f ∘ σ, b.r ∘ σ, b.up ∘ σ, b.down ∘ σ⟩ ∧
      H3VertexRealizesV5 R i b' ∧ H3OriginActionLawsV6 b' ∧
      h3OriginActionV6 b' = (h3OriginActionV6 b) ∘ σ ∧
      ∀ (V : Set H3ModQ) (z t : ℝ) (X : Set F1PhasePt) (B : Set (D × MPt)),
        let T := h3Tube V z t
        IsOpen V → 0 < z → 0 < t → T ⊆ h3Tube b.V b.z b.θ →
        IsOpen X → f1IsConic X → X ⊆ b.old →
        IsOpen B → B ⊆ U ∩ σ ⁻¹' b.W → (∀ μ ∈ B, MapsTo (b.f (σ μ)) T X) →
        ∀ (m d : ℤ) (P : D × MPt → F1ZSym) (v : D × MPt → OpModSec),
          h2FamilyIsAnalytic m B X P → h4JointModuleFamilyV1 B V d v →
          h2FamilyIsAnalytic m B T (fun μ => b.up (σ μ) (P μ)) ∧
          h4JointModuleFamilyV1 B V (m + d)
            (fun μ => h3OriginActionV6 b (σ μ) (P μ) (v μ)) ∧
          ∀ (l : ℤ) (n : ℕ) (x : (D × MPt) × H3ModPt), x ∈ B ×ˢ h3ConeDom V →
            h5JetEq n x
              (fun y => h3OriginActionV6 b' y.1 (P y.1) (v y.1) l (y.2.1 0,y.2.1 1) y.2.2)
              (fun y => h3OriginActionV6 b (σ y.1) (P y.1) (v y.1) l (y.2.1 0,y.2.1 1) y.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
