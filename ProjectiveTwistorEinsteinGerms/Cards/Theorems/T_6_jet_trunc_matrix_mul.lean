module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Entrywise amplitude truncation of analytic matrix families preserves the matrix product
over the same finite coefficient algebra. -/
def T_6_jet_trunc_matrix_mul : Prop :=
  ∀ (N d : ℕ) (F G : ℂ → Matrix (Fin d) (Fin d) ℂ),
    (∀ i j, AnalyticAt ℂ (fun ε => F ε i j) 0) →
    (∀ i j, AnalyticAt ℂ (fun ε => G ε i j) 0) →
    (fun i j => jetTrunc N (fun ε => (F ε * G ε) i j)) =
      (show Matrix (Fin d) (Fin d) (JetAlgebra N) from
        fun i j => jetTrunc N (fun ε => F ε i j)) *
      (show Matrix (Fin d) (Fin d) (JetAlgebra N) from
        fun i j => jetTrunc N (fun ε => G ε i j))

end ProjectiveTwistorEinsteinGerms.Cards
