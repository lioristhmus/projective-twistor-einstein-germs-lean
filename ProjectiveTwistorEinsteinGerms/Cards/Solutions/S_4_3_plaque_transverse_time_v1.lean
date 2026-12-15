module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_transverse_time
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter FiniteDimensional Module
open scoped Topology

theorem S_4_3_plaque_transverse_time_v1 : T_4_3_plaque_transverse_time := by
  intro y₀ H hH hne
  let l := fderiv ℂ H (y₀,0)
  let M := (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) ℂ).prod l
  have hd := hH.differentiableAt (by decide)
  have htime := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    ((hasFDerivAt_prodMk_right (𝕜 := ℂ) y₀ (0 : ℂ)).hasDerivAt)
  have hk : l (0,1) ≠ 0 := htime.deriv ▸ hne
  have hz (s : ℂ) (hs : l (0,s) = 0) : s = 0 := by
    have he : (0,s) = s • ((0,1) : (Fin 5 → ℂ) × ℂ) := by simp
    rw [he,map_smul,smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_right hk
  have hinj : Function.Injective M := by
    intro u v huv
    have hzero : M (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have ha : (u-v).1 = 0 := congrArg Prod.fst hzero
    have hb : l (0,(u-v).2) = 0 := by
      rw [← ha]
      exact congrArg Prod.snd hzero
    exact sub_eq_zero.mp (Prod.ext ha (hz _ hb))
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.toLinearMap) rfl).mp hinj
  let el := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  let f := fun u : (Fin 5 → ℂ) × ℂ => (u.1,H u)
  have hf : ContDiffAt ℂ 1 f (y₀,0) :=
    (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) ℂ).contDiff.contDiffAt.prodMk hH
  have hdf : HasFDerivAt f (el : _ →L[ℂ] _) (y₀,0) := by
    rw [show (el : _ →L[ℂ] _) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hasFDerivAt_fst.prodMk hd.hasFDerivAt
  have ht := hf.hasStrictFDerivAt' hdf (by decide)
  let e := ht.toOpenPartialHomeomorph f
  have hs : (y₀,0) ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  refine ⟨e,hs,fun _ => rfl,?_,?_⟩
  · change ContDiffAt ℂ 1 e.symm (e (y₀,0))
    apply e.contDiffAt_symm (f₀' := el) (e.map_source hs) <;> rw [e.left_inv hs]
    · exact hdf
    · exact hf
  · have hn : ∀ᶠ w in 𝓝 (e (y₀,0)), w ∈ e.target := e.open_target.mem_nhds (e.map_source hs)
    filter_upwards [hn] with w hw
    have he := e.right_inv hw
    change ((e.symm w).1,H (e.symm w)) = w at he
    have hpair := Prod.ext_iff.mp he
    exact ⟨hpair.1,by rw [← hpair.1]; exact hpair.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

