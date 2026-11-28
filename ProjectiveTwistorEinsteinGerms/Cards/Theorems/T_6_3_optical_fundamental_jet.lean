module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- For the actual optical equation in a common marked time coordinate, two
normalized finite fundamental matrices with the same potential in `A_N`
agree on their common connected open time domain. The differential equations
are interpreted on every complex coefficient of each column. -/
def T_6_3_optical_fundamental_jet : Prop :=
  ∀ (N : ℕ) (D : Set ℂ) (K : ℂ → JetAlgebra N)
    (F G : ℂ → Matrix (Fin 2) (Fin 2) (JetAlgebra N)),
    IsOpen D → IsPreconnected D → 0 ∈ D → F 0 = 1 → G 0 = F 0 →
    (∀ (H : ℂ → Matrix (Fin 2) (Fin 2) (JetAlgebra N)), H = F ∨ H = G →
      ∀ t ∈ D, ∀ (j : Fin 2) (k : ℕ), k ≤ N →
        HasDerivAt (fun s => jetCoeff N (H s 0 j) k) (jetCoeff N (H t 1 j) k) t ∧
        HasDerivAt (fun s => jetCoeff N (H s 1 j) k) (-(jetCoeff N (K t * H t 0 j) k)) t) →
    Set.EqOn F G D

end ProjectiveTwistorEinsteinGerms.Cards
