module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_transverse_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_smooth
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Module
open scoped Topology

private abbrev Dom := MPt × (ℂ × ℂ)
private abbrev Img := Fin 5 → ℂ

private theorem chooseTrans (L : Dom →L[ℂ] Img) (hs : Function.Surjective L)
    (hv : ∀ w : ℂ × ℂ, L (0,w) = 0 → w = 0) :
    ∃ p : FixedTangent.Index, ∀ v : Dom, L v = 0 → v.1 p = 0 → v = 0 := by
  let K := LinearMap.ker L.toLinearMap
  have hdim : finrank ℂ K = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h
    simp only [Fintype.card_fin, Fintype.card_prod] at h
    change finrank ℂ (LinearMap.ker L.toLinearMap) = 1
    omega
  obtain ⟨k, hk⟩ : ∃ k : K, k ≠ 0 := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank ℂ K)
  have hkbase : (k : Dom).1 ≠ 0 := by
    intro he
    have he2 : (k : Dom).2 = 0 := hv _ (by rw [← he]; exact k.property)
    exact hk (Subtype.ext (Prod.ext he he2))
  obtain ⟨p,hp⟩ : ∃ p, (k : Dom).1 p ≠ 0 := by
    by_contra! h
    exact hkbase (funext h)
  refine ⟨p, fun v hL hp' => ?_⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hk (⟨v,hL⟩ : K)
  have h := congrArg (fun t : K => (t : Dom).1 p) hc
  change c * (k : Dom).1 p = v.1 p at h
  have hc0 := (mul_eq_zero.mp (h.trans hp')).resolve_right hp
  simpa [hc0] using (congrArg (fun t : K => (t : Dom)) hc).symm

/-- The embedded sky rules out a vertical kernel vector. Rank–nullity then selects a
nonzero marked component on the one-dimensional kernel. The augmented incidence map
has a bijective derivative and the complex inverse function theorem applies. -/
theorem S_4_3_incidence_transverse_chart_v1 (hC : T_4_3_sky_coord_smooth) :
    T_4_3_incidence_transverse_chart := by
  intro ι U O φ α c Q hinc
  filter_upwards [hC ι U O φ α c Q hinc, hinc.2.2.2] with x hs hsky
  intro a b z
  obtain ⟨j,hj,hjC⟩ := hs a b z
  let q : Dom → Img := fun s => atlasCoord φ (Q s.1 a b s.2) j
  let L := fderiv ℂ q (x,z)
  have hder : HasFDerivAt q L (x,z) := (hjC.differentiableAt (by decide)).hasFDerivAt
  have hres := hder.comp z (hasFDerivAt_prodMk_right x z)
  have hvert : ∀ w : ℂ × ℂ, L (0,w) = 0 → w = 0 := by
    intro w hw
    apply hsky.2.1.2 a b z j hj.self_of_nhds
    rw [map_zero]
    change fderiv ℂ (q ∘ (fun t : ℂ × ℂ => (x,t))) z w = 0
    rw [hres.fderiv]
    exact hw
  have hsur := hsky.2.2.2.2.2.2 a b z j hj.self_of_nhds
  refine ⟨j,hj,chooseTrans L hsur hvert,?_⟩
  intro p htrans
  let pr : Dom →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FixedTangent.Index => ℂ) p).comp
    (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))
  let M := L.prod pr
  have hinj : Function.Injective M := by
    intro v w h
    apply sub_eq_zero.mp
    apply htrans (v-w)
    · change L (v-w) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.fst h
    · change pr (v-w) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.snd h
  have heq : finrank ℂ Dom = finrank ℂ (Img × ℂ) := by
    simp [Dom, Img, MPt, FixedTangent.Index, Module.finrank_prod]
  have hsurM : Function.Surjective M := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.toLinearMap) heq).mp hinj
  let el := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurM)
  let f := fun s : Dom => (q s, s.1 p)
  have hf : ContDiffAt ℂ 2 f (x,z) := hjC.prodMk pr.contDiff.contDiffAt
  have hf' : HasFDerivAt f (el : Dom →L[ℂ] (Img × ℂ)) (x,z) := by
    rw [show (el : Dom →L[ℂ] (Img × ℂ)) = M from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hder.prodMk pr.hasFDerivAt
  have ht := hf.hasStrictFDerivAt' hf' (by decide)
  let e := ht.toOpenPartialHomeomorph f
  have hsrc : (x,z) ∈ e.source := ht.mem_toOpenPartialHomeomorph_source
  refine ⟨e, hsrc, fun _ => rfl, hf, ?_⟩
  have hback : e.symm (e (x,z)) = (x,z) := e.left_inv hsrc
  apply e.contDiffAt_symm (f₀' := el) (e.map_source hsrc)
  · rw [hback]
    exact hf'
  · rw [hback]
    exact hf

end ProjectiveTwistorEinsteinGerms.Cards
