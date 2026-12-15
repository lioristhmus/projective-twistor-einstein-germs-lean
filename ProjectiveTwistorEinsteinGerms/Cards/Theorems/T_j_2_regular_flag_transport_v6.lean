module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_raywise_local_twistor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_1_normal_spin_and_lorentz_duality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Along a null ray the non-Einstein Schouten block affects neither
the flag nor the determinant. The two null factors need not be fixed
by the terminal normalization: their multipliers have product s. -/
def T_j_2_regular_flag_transport_v6 : Prop :=
  (∀ (P U V θ : Matrix (Fin 2) (Fin 2) ℂ),
    SpinConnectionAlgebra.TraceFree U → SpinConnectionAlgebra.TraceFree V →
    (j1FullSpinConn U V P θ).trace = 0) ∧
  ∀ {D : Set ℂ} {s τ : ℂ} {P U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {κ π : ℂ → Fin 2 → ℂ} {κ₀ π₀ κ₁ π₁ : Fin 2 → ℂ}
    {G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (_hopen : IsOpen D) (_hconv : Convex ℝ D) (_hτD : τ ∈ D)
    (_hspin : J2IsSpinorParallelOn D U_s V_s κ π)
    (_hκ0 : κ 0 = κ₀) (_hπ0 : π 0 = π₀) (_hs : s ≠ 0) (_hκ1 : κ₁ ≠ 0) (_hπ1 : π₁ ≠ 0)
    (_hsol : j2NullSolder (κ τ) (π τ) = s • j2NullSolder κ₁ π₁)
    (_hode : J2IsRayMatrixODEOn D
      (fun t => j1FullSpinConn (U_s t) (V_s t) (P t) (j2NullSolder (κ t) (π t))) G),
    let M := G τ
    (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧
      M.mulVec (j2FlagVec π₀) = β • j2FlagVec π₁ ∧
      Matrix.vecMul (j2FlagCovec κ₀) M⁻¹ = α • j2FlagCovec κ₁) ∧
    (Matrix.toLin' M '' (j2FlagLine π₀ : Set (Fin 4 → ℂ)) = (j2FlagLine π₁ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' M '' (j2FlagHyperplane κ₀ : Set (Fin 4 → ℂ)) =
      (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' (M⁻¹).transpose '' (j2FlagAnnLine κ₀ : Set (Fin 4 → ℂ)) =
      (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ))) ∧
    ∀ v : MPt,
      j2FlagLinePairing (M.mulVec (j2FlagVec π₀)) (Matrix.vecMul (j2FlagCovec κ₀) M⁻¹) v =
        s * rayKodModel κ₁ π₁ v

end ProjectiveTwistorEinsteinGerms.Cards

end
