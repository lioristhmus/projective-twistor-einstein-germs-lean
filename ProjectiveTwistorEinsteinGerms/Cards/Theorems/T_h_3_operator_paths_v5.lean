module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

/-- The same two vertex maps and the passive algebra edge determine
the two moving operator paths. Both the phase differential and the
two algebra composites are checked on the prescribed windows. -/
def T_h_3_operator_paths_v5 : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (a b : H3JointVertexV5 (D × MPt)) (Δ : Set D) (A B : Set F1PhasePt)
    (g s : D → F1PhasePt → F1PhasePt) (old back : D → F1ZSym → F1ZSym),
    let T := fun x : H3JointVertexV5 (D × MPt) => h3Tube x.V x.z x.θ
    let Φ := fun (p : D × MPt) z => b.r p (g p.1 (a.f p z))
    let Ψ := fun (p : D × MPt) z => a.r p (s p.1 (b.f p z))
    let send := fun (p : D × MPt) P => a.up p (old p.1 (b.down p P))
    let rev := fun (p : D × MPt) P => b.up p (back p.1 (a.down p P))
    H3ConicPairV5 a.W (T a) a.old a.f a.r a.up a.down →
    H3ConicPairV5 b.W (T b) b.old b.f b.r b.up b.down →
    H3ConicPairV5 Δ A B g s old back →
    ∀ (Ω : Set (D × MPt)) (U S : Set F1PhasePt),
      (∀ μ ∈ Ω, μ ∈ a.W ∧ μ ∈ b.W ∧ μ.1 ∈ Δ) →
      U ⊆ T a → S ⊆ T b →
      (∀ μ ∈ Ω, ∀ z ∈ U, a.f μ z ∈ A ∩ a.old ∧ g μ.1 (a.f μ z) ∈ B ∩ b.old ∧ Φ μ z ∈ S) →
      (∀ μ ∈ Ω, ∀ z ∈ S, b.f μ z ∈ B ∩ b.old ∧ s μ.1 (b.f μ z) ∈ A ∩ a.old) →
      AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => Φ p.1 p.2) (Ω ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => Ψ p.1 p.2) (Ω ×ˢ S) ∧
      (∀ μ ∈ Ω,
        MapsTo (Φ μ) U S ∧ (∀ z ∈ U, Ψ μ (Φ μ z) = z) ∧
        (∀ z ∈ U, ∀ c : ℂ, c ≠ 0 → Φ μ (z.1,c • z.2) = ((Φ μ z).1,c • (Φ μ z).2)) ∧
        ∀ z ∈ U, ∀ v : F1PhasePt, ∑ a : Fin 3, (Φ μ z).2 a * (fderiv ℂ (Φ μ) z v).1 a =
          ∑ a : Fin 3, z.2 a * v.1 a) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (send μ) (Φ μ)) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap U S (rev μ) (Ψ μ)) ∧
      (∀ μ ∈ Ω, ∀ V₁ V₂, IsOpen V₁ → f1IsConic V₁ → V₁ ⊆ S →
        IsOpen V₂ → f1IsConic V₂ → V₂ ⊆ U →
        MapsTo (Φ μ) V₂ V₁ → MapsTo (Ψ μ) V₁ V₂ →
        (∀ m P, f1ZIsAnalytic m V₁ P → f1ZEqOn V₁ (rev μ (send μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V₂ Q → f1ZEqOn V₂ (send μ (rev μ Q)) Q)) ∧
      (∀ μ ∈ Ω, ∀ z ∈ U, Φ μ z ∈ S →
        ∃ y x, H3LocalOperatorGermV5 μ z y a.up ∧
          H3LocalOperatorGermV5 μ.1 y x old ∧ H3LocalOperatorGermV5 μ x (Φ μ z) b.down) ∧
      (∀ μ ∈ Ω, ∀ z ∈ S, Ψ μ z ∈ U →
        ∃ y x, H3LocalOperatorGermV5 μ z y b.up ∧
          H3LocalOperatorGermV5 μ.1 y x back ∧ H3LocalOperatorGermV5 μ x (Ψ μ z) a.down)

end ProjectiveTwistorEinsteinGerms.Cards
end
