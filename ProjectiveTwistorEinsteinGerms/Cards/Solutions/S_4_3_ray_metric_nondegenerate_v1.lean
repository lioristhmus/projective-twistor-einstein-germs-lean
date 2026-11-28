module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_metric_nondegenerate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_screen_decomposition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_ray_metric_nondegenerate_v1.bf_symm (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hH : H.transpose = H) (u v : Fin 6 → ℂ) : bundleForm H u v = bundleForm H v u := by
  unfold bundleForm
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH, dotProduct_comm]

theorem S_4_3_ray_metric_nondegenerate_v1.bf_add (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v w : Fin 6 → ℂ) : bundleForm H u (v + w) = bundleForm H u v + bundleForm H u w := by
  simp [bundleForm, Matrix.mulVec_add, dotProduct_add]

theorem S_4_3_ray_metric_nondegenerate_v1.bf_add_left (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v w : Fin 6 → ℂ) : bundleForm H (v + w) u = bundleForm H v u + bundleForm H w u := by
  simp [bundleForm, add_dotProduct]

theorem S_4_3_ray_metric_nondegenerate_v1.bf_smul_left (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) (c : ℂ) : bundleForm H (c • v) u = c * bundleForm H v u := by
  simp [bundleForm, smul_dotProduct]

theorem S_4_3_ray_metric_nondegenerate_v1.bf_sum (H : Matrix (Fin 6) (Fin 6) ℂ)
    (u : Fin 6 → ℂ) (c : FixedTangent.Index → ℂ) (w : FixedTangent.Index → (Fin 6 → ℂ)) :
    bundleForm H u (∑ b, c b • w b) = ∑ b, c b * bundleForm H u (w b) := by
  simp [bundleForm, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul]

theorem S_4_3_ray_metric_nondegenerate_v1.theta_sum
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ)) (x v : MPt) :
    rayTheta A ξ x v = ∑ b, v b • rayTheta A ξ x (Pi.single b 1) := by
  funext l
  have hv : v = ∑ b, v b • (Pi.single b 1 : MPt) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [rayTheta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem S_4_3_ray_metric_nondegenerate_v1 (h₁ : T_4_3_screen_decomposition) :
    T_4_3_ray_metric_nondegenerate := by
  intro Λ A ιI ξ Hm x hT hdet hII hXX hIX hXI hinj horth
  have hsymm := S_4_3_ray_metric_nondegenerate_v1.bf_symm (Hm x) hT
  refine ⟨fun a b => by simp only [rayMetric, Matrix.of_apply]; exact hsymm _ _, ?_⟩
  intro hzero
  obtain ⟨v, hv0, hgv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hzero
  have hrow : ∀ a, bundleForm (Hm x) (rayTheta A ξ x (Pi.single a 1)) (rayTheta A ξ x v) = 0 := by
    intro a
    have h := congrFun hgv a
    rw [S_4_3_ray_metric_nondegenerate_v1.theta_sum A ξ x v,
      S_4_3_ray_metric_nondegenerate_v1.bf_sum]
    simpa [Matrix.mulVec, dotProduct, rayMetric, mul_comm] using h
  have hθ : ∀ w, bundleForm (Hm x) (rayTheta A ξ x w) (rayTheta A ξ x v) = 0 := by
    intro w
    rw [S_4_3_ray_metric_nondegenerate_v1.theta_sum A ξ x w]
    rw [hsymm, S_4_3_ray_metric_nondegenerate_v1.bf_sum]
    exact Finset.sum_eq_zero (fun a _ => by rw [hsymm, hrow a, mul_zero])
  have hall : ∀ u, bundleForm (Hm x) u (rayTheta A ξ x v) = 0 := by
    intro u
    obtain ⟨-, -, w, hw⟩ := h₁ Λ A ιI ξ Hm x hII hXX hIX hXI hinj horth u
    have hu : u = rayProj Λ (Hm x) (ιI x) (ξ x) u + bundleForm (Hm x) (ξ x) u • ιI x +
        (bundleForm (Hm x) (ιI x) u + Λ / 3 * bundleForm (Hm x) (ξ x) u) • ξ x := by
      unfold rayProj
      abel
    rw [hu, hw, S_4_3_ray_metric_nondegenerate_v1.bf_add_left,
      S_4_3_ray_metric_nondegenerate_v1.bf_add_left,
      S_4_3_ray_metric_nondegenerate_v1.bf_smul_left,
      S_4_3_ray_metric_nondegenerate_v1.bf_smul_left, hθ w, (horth v).1, (horth v).2]
    ring
  have hHθ : (Hm x).mulVec (rayTheta A ξ x v) = 0 := by
    funext i
    have h := hall (Pi.single i 1)
    simpa [bundleForm] using h
  have hθ0 : rayTheta A ξ x v = 0 := by
    by_contra hne
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨_, hne, hHθ⟩)
  have hθzero : rayTheta A ξ x 0 = 0 := by
    funext l
    simp [rayTheta]
  exact hv0 (hinj (hθ0.trans hθzero.symm))

end ProjectiveTwistorEinsteinGerms.Cards
