module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_screen_decomposition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_screen_decomposition_v1.bf_add (H : Matrix (Fin 6) (Fin 6) ℂ) (u v w : Fin 6 → ℂ) :
    bundleForm H u (v + w) = bundleForm H u v + bundleForm H u w := by
  simp [bundleForm, Matrix.mulVec_add, dotProduct_add]

theorem S_4_3_screen_decomposition_v1.bf_sub (H : Matrix (Fin 6) (Fin 6) ℂ) (u v w : Fin 6 → ℂ) :
    bundleForm H u (v - w) = bundleForm H u v - bundleForm H u w := by
  simp [bundleForm, Matrix.mulVec_sub, dotProduct_sub]

theorem S_4_3_screen_decomposition_v1.bf_smul (H : Matrix (Fin 6) (Fin 6) ℂ) (u v : Fin 6 → ℂ)
    (c : ℂ) : bundleForm H u (c • v) = c * bundleForm H u v := by
  simp [bundleForm, Matrix.mulVec_smul, dotProduct_smul]

/-- The form against a fixed vector, as a linear functional. -/
def S_4_3_screen_decomposition_v1.form (H : Matrix (Fin 6) (Fin 6) ℂ) (z : Fin 6 → ℂ) :
    (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun u := bundleForm H z u
  map_add' a b := S_4_3_screen_decomposition_v1.bf_add H z a b
  map_smul' c a := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact S_4_3_screen_decomposition_v1.bf_smul H z a c

/-- `θ = rayTheta A ξ x` as a linear map. -/
def S_4_3_screen_decomposition_v1.thetaL (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ξ : MPt → (Fin 6 → ℂ)) (x : MPt) : MPt →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := rayTheta A ξ x
  map_add' v w := by
    funext l
    simp only [rayTheta, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext l
    simp only [rayTheta, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)

theorem S_4_3_screen_decomposition_v1 : T_4_3_screen_decomposition := by
  intro Λ A ιI ξ Hm x hII hXX hIX hXI hinj horth u
  have hadd := S_4_3_screen_decomposition_v1.bf_add
  have hsub := S_4_3_screen_decomposition_v1.bf_sub
  have hsm := S_4_3_screen_decomposition_v1.bf_smul
  have p1 : bundleForm (Hm x) (ιI x) (rayProj Λ (Hm x) (ιI x) (ξ x) u) = 0 := by
    unfold rayProj
    rw [hsub, hsub, hsm, hsm, hII, hIX]
    ring
  have p2 : bundleForm (Hm x) (ξ x) (rayProj Λ (Hm x) (ιI x) (ξ x) u) = 0 := by
    unfold rayProj
    rw [hsub, hsub, hsm, hsm, hXI, hXX]
    ring
  refine ⟨p1, p2, ?_⟩
  set θL := S_4_3_screen_decomposition_v1.thetaL A ξ x
  set φ := (S_4_3_screen_decomposition_v1.form (Hm x) (ιI x)).prod
    (S_4_3_screen_decomposition_v1.form (Hm x) (ξ x))
  have hφapp : ∀ w, φ w = (bundleForm (Hm x) (ιI x) w, bundleForm (Hm x) (ξ x) w) := by
    intro w
    rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨p, q⟩
    refine ⟨q • ιI x + (p + q * (Λ / 3)) • ξ x, ?_⟩
    rw [hφapp, hadd, hadd, hsm, hsm, hsm, hsm, hII, hIX, hXI, hXX, Prod.mk.injEq]
    constructor <;> ring
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top] at hrk
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hrk
  have hker : Module.finrank ℂ (LinearMap.ker φ) = 4 := by omega
  have hθrk : Module.finrank ℂ (LinearMap.range θL) = 4 := by
    rw [LinearMap.finrank_range_of_inj (f := θL) hinj, Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_prod]
  have hle : LinearMap.range θL ≤ LinearMap.ker φ := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, hφapp]
    exact Prod.ext (horth v).1 (horth v).2
  have heq := Submodule.eq_of_le_of_finrank_eq hle (hθrk.trans hker.symm)
  have hmem : rayProj Λ (Hm x) (ιI x) (ξ x) u ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, hφapp]
    exact Prod.ext p1 p2
  rw [← heq] at hmem
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, hv.symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
