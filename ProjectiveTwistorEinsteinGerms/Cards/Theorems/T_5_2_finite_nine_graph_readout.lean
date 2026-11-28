module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Amplitude

/-- Internal auxiliary card (§5, nine-direction metric over `A_N`): if the residue of the
nine-direction system of `v` is invertible and the density `σ` has nonzero residue, then two
symmetric inverse forms `H`, `K` over `A_N` with the trace normalization, null on the nine
covectors, and inverse to `σ² g`, `σ² h`, are equal, and `g = h`. -/
def T_5_2_finite_nine_graph_readout : Prop :=
  ∀ {N : ℕ} (v : Fin 9 → Fin 4 → JetAlgebra N),
    (nineDirectionSystem (fun j k => residue N (v j k))).det ≠ 0 →
    ∀ (σ : JetAlgebra N), residue N σ ≠ 0 →
    ∀ (H K g h : Matrix (Fin 4) (Fin 4) (JetAlgebra N)),
    H.IsSymm → K.IsSymm →
    2*(H 0 3-H 1 2)=4 → 2*(K 0 3-K 1 2)=4 →
    (∀ j, dotProduct (v j) (H.mulVec (v j)) = 0) →
    (∀ j, dotProduct (v j) (K.mulVec (v j)) = 0) →
    H * (σ^2 • g) = 1 → K * (σ^2 • h) = 1 →
    H = K ∧ g = h

end ProjectiveTwistorEinsteinGerms.Cards
