module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Realize the actual oriented F.6 edges on the same parent overlap atlas
as sheaf-local maps with their original reference and classical endpoint. -/
def T_9_7_stored_oriented_sheaf_edges_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : ℝ) (Ω : Set E) (isFwd : K5Chart → K5Chart → Bool) (U : K5Chart → Set F1PhasePt)
    (O_big O_src_big O_src O_mid O_tgt O_par O : K5Chart → K5Chart → Set F1PhasePt)
    (O3_par O3 : K5Chart → K5Chart → K5Chart → Set F1PhasePt)
    (O4 : K5Chart → K5Chart → K5Chart → K5Chart → Set F1PhasePt)
    (H : K5Chart → K5Chart → ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : K5Chart → K5Chart → ℂ → E → F1PhasePt → F1PhasePt)
    (A : K5Chart → K5Chart → E → F1PhasePt → F1PhasePt),
    let A0 := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let phi0 := h5K5RefOp
    let E0 := fun i j f q => f (A0 i j q)
    let B := fun i j s μ => f1OfDrop 1 (f1SkewLift (H i j s μ))
    let phi := fun i j μ m => f4OrientedOverlapMap isFwd phi0 (fun u v s => B u v s μ)
      (fun u v s => Φ u v s μ) (fun u v s => Ψ u v s μ) i j 1 m
    f4IsBoundedContactOverlapFamily R Ω isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 phi0 E0 H Φ Ψ →
    (∀ i j, ∀ μ ∈ Ω, ∀ q ∈ O_par i j, ∀ f : F1PhasePt → ℂ,
      f4OrientedClassicalAction isFwd E0 (fun u v s => Φ u v s μ) (fun u v s => Ψ u v s μ) i j 1 f q =
        f (A i j μ q)) →
    ∃ op : K5Chart → K5Chart → E → F1ZSym → F1ZSym,
      (∀ i μ, op i i μ = id) ∧
      (∀ i j, ∀ μ ∈ Ω, f1IsSheafLocalOpMap (U j) (O_par i j) (op i j μ) (A i j μ)) ∧
      (∀ i j, ∀ μ ∈ Ω, ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ O_par i j →
        MapsTo (A i j μ) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (op i j μ P) (phi i j μ m P))

end ProjectiveTwistorEinsteinGerms.Cards

end
