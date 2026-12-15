module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- A finite negative directional exponential on holomorphic scalar germs is actual
substitution by its five coordinates in the finite amplitude algebra. -/
def T_h_5_directional_germ_substitution_v1 : Prop :=
  ∀ (M : ℕ) (V : ℕ → P9Pt → P9Pt) (y : P9Pt) (A : Fin 5 → JetAlgebra M),
    (∀ r < M, AnalyticAt ℂ (V r) y) →
    (∀ d, residue M (A d) = y d) →
    (∀ d, finiteDirectionalExp M V (fun x => algebraMap ℂ (JetAlgebra M) (x d)) y = A d) →
    ∀ f : P9Pt → ℂ, AnalyticAt ℂ f y →
      finiteDirectionalExp M V (fun x => algebraMap ℂ (JetAlgebra M) (f x)) y =
        jetTrunc M (fun ε => f (fun d => jetLift M (A d) ε))

end ProjectiveTwistorEinsteinGerms.Cards

end
