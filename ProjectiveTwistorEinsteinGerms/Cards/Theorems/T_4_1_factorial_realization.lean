module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Proposition 4.1, first two sentences, in the input language of Theorem 3.1: independent
complete lists `U⁺, U⁻` with the factorial bound and a numerical `Λ` determine a marked
holomorphic Einstein germ with `Ric = Λ g`, in marked normal coordinates on a positive ball,
with `∂g(0) = 0`, whose entire free record is `(U⁺, U⁻)`. -/
def T_4_1_factorial_realization : Prop :=
  ∀ (Up : (r : ℕ) → Spinor.FreePlus ℂ r) (Um : (r : ℕ) → Spinor.FreeMinus ℂ r) (Λ : ℂ),
    ResidueFactorialPlus Up → ResidueFactorialMinus Um →
      ∃ g : MetricField, ∃ ρ : ℝ,
        IsMarkedEinsteinGerm Λ g ∧ IsMarkedNormalEinsteinOn Λ g ρ ∧
        (∀ b c : Index, fderiv ℂ (fun y => g y b c) 0 = 0) ∧
        germPlusRecord Λ g = Up ∧ germMinusRecord Λ g = Um

end ProjectiveTwistorEinsteinGerms.Cards
