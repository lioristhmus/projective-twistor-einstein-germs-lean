module

public import ProjectiveTwistorEinsteinGerms.Curvature.NativeCompletion

/-!
# Public v1.0 Lemma A.2: the highest compatibility kernel

The tangent/spin bases, numerical Lambda and averaged projections are the
source conventions. Compatibility consists of direct whole-vector tensor
equations, not an image definition. The given finite base appears only when
expressing the kernel as actual differences of finite completions. This does
not prove the nonlinear existence or analytic witness assertions of A.3.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Paper

open Spinor HighestCurvature TensorCurvature

def averagedProjection {r : ℕ} (f : Form r) : FreePlus ℂ r × FreeMinus ℂ r :=
  (plusInput (components f), minusInput (components f))

/-- The full linear classification, original projection identity, and the
fixed-lower finite-completion difference formulation of Lemma A.2. -/
theorem lemmaA2 (r : ℕ) :
    ∃ E : (FreePlus ℂ r × FreeMinus ℂ r) ≃ₗ[ℂ] nativeSubmodule r,
      (∀ U, (E U).val = tensor (ofInputs U.1 U.2)) ∧
      (∀ f : nativeSubmodule r, E.symm f = averagedProjection f.val) ∧
      (∀ U, averagedProjection (E U).val = U) ∧
      ∀ (Λ : ℂ) (Φ : Family), NativeFiniteCompletion r Λ Φ →
        ∀ f : Form r,
          (∃ Ψ : Family, NativeFiniteCompletion r Λ Ψ ∧
            (∀ k, k < r → Ψ k = Φ k) ∧ Ψ r - Φ r = f) ↔ NativeCompatible f := by
  refine ⟨freeNativeLinearEquiv r, freeNativeLinearEquiv_apply r,
    freeNativeLinearEquiv_symm_apply r, ?_, ?_⟩
  · intro U
    calc
      _ = (freeNativeLinearEquiv r).symm (freeNativeLinearEquiv r U) :=
        (freeNativeLinearEquiv_symm_apply r _).symm
      _ = U := LinearEquiv.symm_apply_apply _ U
  · intro Λ Φ hΦ f
    exact native_attainable_difference_iff hΦ f

end ProjectiveTwistorEinsteinGerms.Paper
