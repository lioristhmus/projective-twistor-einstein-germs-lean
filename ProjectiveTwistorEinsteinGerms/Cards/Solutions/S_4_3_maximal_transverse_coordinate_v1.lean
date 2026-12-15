module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_maximal_transverse_coordinate
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

theorem S_4_3_maximal_transverse_coordinate_v1 : T_4_3_maximal_transverse_coordinate := by
  intro L ⟨p,hp⟩
  classical
  have hdim : Module.finrank ℂ (Fin 5 → ℂ) < Module.finrank ℂ (MPt × (ℂ × ℂ)) := by
    simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  obtain ⟨u,hu,hun⟩ := Submodule.ne_bot_iff _ |>.1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L.toLinearMap) hdim)
  have hLu : L u = 0 := LinearMap.mem_ker.1 hu
  have hpu : u.1 p ≠ 0 := fun h => hun (hp u hLu h)
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun q : Index => ‖u.1 q‖) Finset.univ_nonempty
  have hmu : u.1 m ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hpu).trans_le (hm p (Finset.mem_univ _)))
  have hrep (v : MPt × (ℂ × ℂ)) (hv : L v = 0) : ∃ a : ℂ, v = a • u := by
    let a := v.1 p / u.1 p
    have hz : v - a • u = 0 := by
      apply hp
      · simp [map_sub,map_smul,hv,hLu]
      · change v.1 p - a * u.1 p = 0
        simp [a,div_mul_cancel₀ _ hpu]
    exact ⟨a,sub_eq_zero.mp hz⟩
  refine ⟨m,?_,?_⟩
  · intro v hv hz
    obtain ⟨a,rfl⟩ := hrep v hv
    change a * u.1 m = 0 at hz
    simp [(mul_eq_zero.mp hz).resolve_right hmu]
  · intro v hv q
    obtain ⟨a,rfl⟩ := hrep v hv
    change ‖a * u.1 q‖ ≤ ‖a * u.1 m‖
    simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hm q (Finset.mem_univ _)) (norm_nonneg a)

end ProjectiveTwistorEinsteinGerms.Cards
