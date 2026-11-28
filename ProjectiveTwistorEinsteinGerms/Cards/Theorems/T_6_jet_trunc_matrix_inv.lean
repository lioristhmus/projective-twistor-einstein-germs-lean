module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- An entrywise jointly holomorphic square matrix family on an open parameter domain has
an entrywise jointly holomorphic inverse on its open invertible locus. At any spatial point
whose amplitude-zero matrix lies in that locus, the entrywise inverse jet is the two-sided
inverse over the same A_N. The coefficients of that finite inverse are the retained Taylor
coefficients of the analytic inverse. -/
def T_6_jet_trunc_matrix_inv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d : ℕ) (V : Set (ℂ × E)) (F : ℂ × E → Matrix (Fin d) (Fin d) ℂ),
    IsOpen V →
    (∀ i j, AnalyticOnNhd ℂ (fun p => F p i j) V) →
    let W := V ∩ {p | (F p).det ≠ 0}
    IsOpen W ∧ (∀ i j, AnalyticOnNhd ℂ (fun p => (F p)⁻¹ i j) W) ∧
      ∀ (x : E), (0, x) ∈ W → ∀ N : ℕ,
        let A : Matrix (Fin d) (Fin d) (JetAlgebra N) :=
          fun i j => jetTrunc N (fun ε => F (ε, x) i j)
        let B : Matrix (Fin d) (Fin d) (JetAlgebra N) :=
          fun i j => jetTrunc N (fun ε => (F (ε, x))⁻¹ i j)
        A * B = 1 ∧ B * A = 1 ∧ B = A⁻¹ ∧
          ∀ i j k, jetCoeff N (A⁻¹ i j) k =
            if k ≤ N then ampTaylorCoeff (fun ε => (F (ε, x))⁻¹ i j) k else 0

end ProjectiveTwistorEinsteinGerms.Cards
