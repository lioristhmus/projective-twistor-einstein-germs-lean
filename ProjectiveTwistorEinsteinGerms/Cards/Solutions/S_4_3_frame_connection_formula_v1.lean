module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_connection_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_bundle_form_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_3_frame_connection_formula_v1.bf_split (H B : Matrix (Fin 6) (Fin 6) ℂ)
    (u z du dz : Fin 6 → ℂ) :
    bundleForm (B.transpose * H + H * B) u z + bundleForm H du z + bundleForm H u dz =
      bundleForm H (du + B.mulVec u) z + bundleForm H u (dz + B.mulVec z) := by
  simp only [bundleForm, Matrix.add_mulVec, dotProduct_add, add_dotProduct, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec u B.transpose, Matrix.vecMul_transpose]
  ring

theorem S_4_3_frame_connection_formula_v1 (h₁ : T_4_bundle_form_fderiv) :
    T_4_3_frame_connection_formula := by
  intro Λ A ιI ξ Hm x hHd hId hξd hθd hDH hDI horth v w
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 6) (Fin 6) ℂ, B = Matrix.of fun l k => A x l k v :=
    ⟨_, rfl⟩
  have hBv : ∀ z : Fin 6 → ℂ, B.mulVec z = fun l => ∑ k, A x l k v * z k := by
    intro z
    funext l
    simp [hB, Matrix.mulVec, dotProduct]
  have hN : (Matrix.of fun i j => fderiv ℂ (fun y => Hm y i j) x v) =
      B.transpose * Hm x + Hm x * B := by
    ext i j
    simp only [hB, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hDH, Finset.sum_add_distrib]
  have hθv : rayTheta A ξ x v = fderiv ℂ ξ x v + B.mulVec (ξ x) := by
    funext l
    simp only [rayTheta, Pi.add_apply, hBv]
  have hDI' : fderiv ℂ ιI x v + B.mulVec (ιI x) = 0 := by
    rw [hBv]
    funext l
    exact hDI v l
  have key : ∀ z : MPt → (Fin 6 → ℂ), DifferentiableAt ℂ z x →
      (∀ᶠ y in 𝓝 x, bundleForm (Hm y) (z y) (rayTheta A ξ y w) = 0) →
      bundleForm (Hm x) (fderiv ℂ z x v + B.mulVec (z x)) (rayTheta A ξ x w) +
        bundleForm (Hm x) (z x)
          (fderiv ℂ (fun y => rayTheta A ξ y w) x v + B.mulVec (rayTheta A ξ x w)) = 0 := by
    intro z hz hev
    obtain ⟨-, hd⟩ := h₁ MPt Hm z (fun y => rayTheta A ξ y w) x hHd hz (hθd w)
    have hev' : (fun y => bundleForm (Hm y) (z y) (rayTheta A ξ y w)) =ᶠ[𝓝 x]
        fun _ => (0 : ℂ) := hev
    have h0 : fderiv ℂ (fun y => bundleForm (Hm y) (z y) (rayTheta A ξ y w)) x v = 0 := by
      rw [hev'.fderiv_eq]
      simp
    rw [hd v, hN, S_4_3_frame_connection_formula_v1.bf_split] at h0
    exact h0
  have hX := key ξ hξd (horth.mono fun y hy => (hy w).2)
  have hI := key ιI hId (horth.mono fun y hy => (hy w).1)
  rw [← hθv] at hX
  have hb0 : ∀ z : Fin 6 → ℂ, bundleForm (Hm x) 0 z = 0 := by
    intro z
    simp [bundleForm]
  rw [hDI', hb0, zero_add] at hI
  have hlam : (fun l => ∑ k, A x l k v * rayTheta A ξ x w k) = B.mulVec (rayTheta A ξ x w) :=
    (hBv _).symm
  rw [hlam]
  have e1 : bundleForm (Hm x) (ξ x)
      (fderiv ℂ (fun y => rayTheta A ξ y w) x v + B.mulVec (rayTheta A ξ x w)) =
      -bundleForm (Hm x) (rayTheta A ξ x v) (rayTheta A ξ x w) := by
    linear_combination hX
  unfold rayProj
  rw [e1, hI]
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
