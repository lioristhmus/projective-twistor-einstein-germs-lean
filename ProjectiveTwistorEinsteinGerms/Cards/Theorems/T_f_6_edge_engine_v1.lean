module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Oriented Edge Transport Engine & Two-Sided Inverse Helper (`T_f_6_edge_engine_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
the unified oriented edge transport engine (`f4OrientedOverlapMap`, `f4OrientedGen`,
`f4OrientedClassicalAction`, exported as `f4IsEdgeTransportMap`) and two-sided inverse laws
(`φ_{ij} ∘ φ_{ji} = id`) for Stage-1 modularity of Theorem F.6.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Stage-1 helper statement for Theorem F.6: unified oriented edge engine (`f4IsEdgeTransportMap`)
and two-sided inverse laws on both `O_big` (forward edges) and `U_i` (all edges). -/
def T_f_6_edge_engine_v1 : Prop :=
  -- (1) Unified oriented edge engine on any compatible source/target pair `(V_src, W_tgt)`:
  (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
      (U : ι → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : ι → ι → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
      (i j : ι) (V_src W_tgt : Set F1PhasePt),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ →
      IsOpen V_src → f1IsConic V_src → IsOpen W_tgt → f1IsConic W_tgt →
      f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j V_src W_tgt →
      let B_fwd : ι → ι → ℂ → E → F1ZSym := fun u v a μ => f1OfDrop 1 (f1SkewLift (H u v a μ))
      let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun u v a μ =>
        f4OrientedOverlapMap isFwd φ0 (fun x y τ => B_fwd x y τ μ)
          (fun x y τ => Φ x y τ μ) (fun x y τ => Ψ x y τ μ) u v a
      let B_act : ι → ι → ℂ → E → F1ZSym := fun u v a μ =>
        f4OrientedGen isFwd φ0 (fun x y τ => B_fwd x y τ μ)
          (fun x y τ => Φ x y τ μ) (fun x y τ => Ψ x y τ μ) u v a
      let E_cl : ι → ι → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun u v a μ =>
        f4OrientedClassicalAction isFwd E0 (fun x y τ => Φ x y τ μ) (fun x y τ => Ψ x y τ μ) u v a
      f4IsEdgeTransportMap R_a Ω_μ V_src W_tgt (φ0 i j) (φ i j) (B_act i j) (E_cl i j)) ∧
  -- (2) Forward-edge inverse law on `O_big i j`:
  (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
      (U : ι → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : ι → ι → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
      (i j : ι) (m : ℤ) (a : ℂ) (μ : E) (P : F1ZSym),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ →
      i ≠ j → isFwd i j = true →
      a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (O_big i j) P →
      let B_fwd : ι → ι → ℂ → E → F1ZSym := fun u v τ μ' => f1OfDrop 1 (f1SkewLift (H u v τ μ'))
      let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun u v τ μ' =>
        f4OrientedOverlapMap isFwd φ0 (fun x y s => B_fwd x y s μ')
          (fun x y s => Φ x y s μ') (fun x y s => Ψ x y s μ') u v τ
      f1ZEqOn (O i j) (φ i j a μ m (φ j i a μ m P)) P) ∧
  -- (3) Universal two-sided inverse law on `U i` for all `(i, j)`:
  (∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
      (U : ι → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : ι → ι → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
      (i j : ι) (m : ℤ) (a : ℂ) (μ : E) (P : F1ZSym),
      f4IsBoundedContactOverlapFamily R_a Ω_μ isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
        O3_par O3 O4 φ0 E0 H Φ Ψ →
      a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (U i) P →
      let B_fwd : ι → ι → ℂ → E → F1ZSym := fun u v τ μ' => f1OfDrop 1 (f1SkewLift (H u v τ μ'))
      let φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym := fun u v τ μ' =>
        f4OrientedOverlapMap isFwd φ0 (fun x y s => B_fwd x y s μ')
          (fun x y s => Φ x y s μ') (fun x y s => Ψ x y s μ') u v τ
      f1ZEqOn (O i j) (φ i j a μ m (φ j i a μ m P)) P)

end ProjectiveTwistorEinsteinGerms.Cards
