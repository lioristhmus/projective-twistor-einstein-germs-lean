module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The chosen sheaf representatives of the F.6 transport use its very same
triple and quadruple units, including the triple law on local input symbols. -/
def T_9_7_stored_sheaf_triples_v1 : Prop :=
  ∀ (ι E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (Ω : Set E) (U : ι → Set F1PhasePt)
    (O_par O : ι → ι → Set F1PhasePt)
    (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (phi0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (phi : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym) (B : ι → ι → ℂ → E → F1ZSym)
    (C : ι → ι → ι → ℂ → E → F1ZSym) (Ecl : ι → ι → ℂ → E → (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (A : ι → ι → E → F1PhasePt → F1PhasePt) (op : ι → ι → E → F1ZSym → F1ZSym),
    f4IsAnalyticRelativeDescent R Ω U O_par O O3_par O3 O4 phi0 phi B C Ecl →
    f1IsRefHalfDensityAtlas U O O3 O4 phi0 E0 →
    (∀ i, U i ⊆ f1ConicSector) →
    (∀ i j, O i j ⊆ O_par i j) →
    (∀ i j, ∀ μ ∈ Ω,
      MapsTo (A i j μ) (O i j) (U j) ∧ ContinuousOn (A i j μ) (O i j) ∧
      ∀ q ∈ O i j, ∀ c : ℂ, c ≠ 0 → A i j μ (q.1, c • q.2) = ((A i j μ q).1, c • (A i j μ q).2)) →
    (∀ i j k, ∀ μ ∈ Ω, MapsTo (A i j μ) (O3 i j k) (O j k) ∧
      ∀ q ∈ O3 i j k, A j k μ (A i j μ q) = A i k μ q) →
    (∀ i j k l, ∀ μ ∈ Ω, MapsTo (A i j μ) (O4 i j k l) (O3 j k l)) →
    (∀ i j, ∀ μ ∈ Ω, f1IsSheafLocalOpMap (U j) (O_par i j) (op i j μ) (A i j μ)) →
    (∀ i j, ∀ μ ∈ Ω, ∀ (Vs Vt : Set F1PhasePt),
      IsOpen Vs → f1IsConic Vs → Vs ⊆ U j → IsOpen Vt → f1IsConic Vt → Vt ⊆ O_par i j →
      MapsTo (A i j μ) Vt Vs → ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vt (op i j μ P) (phi i j 1 μ m P)) →
    ∀ μ ∈ Ω,
    f1IsStructuredQuantization U O O3 O4 (fun i j => op i j μ) (fun i j k => C i j k 1 μ)
      (fun i j f q => f (A i j μ q)) ∧
    ∀ i j k Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ U k →
      IsOpen Vt → f1IsConic Vt → Vt ⊆ O3 i j k → MapsTo (A i k μ) Vt Vs →
      ∀ m P, f1ZIsAnalytic m Vs P →
      f1ZEqOn Vt (op i j μ (op j k μ P))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k 1 μ) (op i k μ P)) (f1ZAdjoint 0 (C i j k 1 μ)))

end ProjectiveTwistorEinsteinGerms.Cards

end
