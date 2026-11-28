module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-- **(P2), core form.** A witness graph `S` in a frame `(e, f)` of the contact plane and a
graph `T` in the native Darboux frame along the same ray are related on the common domain by a
constant frame change `T (A + B S) = C + D S` with `A + B S` invertible. On the native side
only the symmetry of `T` and the span clause of the tangent-sky graph are used. -/
def T_6_3_tp_tangent_graph_native_frame_change_core : Prop :=
  ∀ {ι : Type}, ∀ {O : ι → ι → Set (Fin 5 → ℂ)}, ∀ {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}, ∀ {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}, ∀ {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}, ∀ {i : ι}, ∀ {z : P9Pt}, ∀ {a : Bool}, ∀ {b : Bool}, ∀ {x : ℂ → MPt}, ∀ {w : ℂ → ℂ × ℂ}, ∀ {e : Fin 2 → P9Pt}, ∀ {f : Fin 2 → P9Pt}, ∀ {U : Set ℂ}, ∀ {V : Set ℂ}, ∀ {S : ℂ → Fin 2 → Fin 2 → ℂ}, ∀ {T : ℂ → Fin 2 → Fin 2 → ℂ}, (α i z = k5AlphaCLM z) → (IsTangentSkyGraph O φ α Q i z a b x w e f U S) → (∀ u ∈ V, ∀ k l, T u k l = T u l k) → (∀ u ∈ V, ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)) → ∃ A B C D : Matrix (Fin 2) (Fin 2) ℂ, ∀ u ∈ U ∩ V,
      IsUnit (A + B * Matrix.of (S u)).det ∧
        Matrix.of (T u) * (A + B * Matrix.of (S u)) = C + D * Matrix.of (S u)

end ProjectiveTwistorEinsteinGerms.Cards
