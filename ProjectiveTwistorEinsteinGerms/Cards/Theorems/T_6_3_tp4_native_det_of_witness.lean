module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-- **Regularity of the native graph.** If a symmetric `T`, differentiable at `0`, spans near
`u = 0` the tangent planes of a witness graph `S` (in the native frame), and the chart form is
the flat form near `z`, then `det T'(0) ≠ 0`. -/
def T_6_3_tp4_native_det_of_witness : Prop :=
  ∀ {ι : Type}, ∀ {O : ι → ι → Set (Fin 5 → ℂ)}, ∀ {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}, ∀ {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}, ∀ {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}, ∀ {i : ι}, ∀ {z : P9Pt}, ∀ {a : Bool}, ∀ {b : Bool}, ∀ {x : ℂ → MPt}, ∀ {w : ℂ → ℂ × ℂ}, ∀ {e : Fin 2 → P9Pt}, ∀ {f : Fin 2 → P9Pt}, ∀ {U : Set ℂ}, ∀ {S : ℂ → Fin 2 → Fin 2 → ℂ}, ∀ {T : ℂ → Fin 2 → Fin 2 → ℂ}, (α i =ᶠ[𝓝 z] k5AlphaCLM) → (IsTangentSkyGraph O φ α Q i z a b x w e f U S) → ((0 : ℂ) ∈ U) → (DifferentiableAt ℂ T 0) → (∀ᶠ u in 𝓝 (0 : ℂ), (∀ k l, T u k l = T u l k) ∧ ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)) → (matDeriv 1 T 0).det ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
