module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_completeness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_contact_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_section
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

private theorem normal_sub_section {ι : Type} {O φ} {σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {s t} (hs : IsSkyNormalSection O φ σ s) (ht : IsSkyNormalSection O φ σ t) :
    IsSkyNormalSection O φ σ (fun a b z A => s a b z A - t a b z A) := by
  let K := skyTangentRange φ σ
  constructor
  · intro a b z A hA
    obtain ⟨u,hu⟩ := hs.1 _ _ _ _ hA
    obtain ⟨w,hw⟩ := ht.1 _ _ _ _ hA
    refine ⟨fun y => u y - w y,?_⟩
    filter_upwards [hu,hw] with y h j
    exact ⟨h.1.sub j.1,h.2.1,by rw [map_sub,h.2.2,j.2.2]⟩
  · intro a b z a' b' z' A B spin hA hB u hu
    obtain ⟨w,hw⟩ := (K a b z A).mkQ_surjective (t a b z A)
    have huw : (K a b z A).mkQ (u+w) = s a b z A := by rw [map_add,hu,hw]; exact sub_add_cancel _ _
    have H := hs.2 _ _ _ _ _ _ _ _ spin hA hB (u+w) huw
    have G := ht.2 _ _ _ _ _ _ _ _ spin hA hB w hw
    rw [map_add,map_add,G] at H
    exact eq_sub_of_add_eq H

theorem S_4_2_sky_normal_completeness_v1 (variation : T_4_2_sky_normal_variation)
    (line : T_4_2_sky_normal_contact_section) (zero : T_4_2_sky_kernel_section) :
    T_4_2_sky_normal_completeness := by
  intro ι U O φ α c S x atlas contact family joint
  let sky := family.self_of_nhds
  have hol a b z A (hA : AtlasInChart O (S x a b z) A) : IsAtlasHolAt O φ (S x a b) z A := by
    have h := (joint a b z A hA).self_of_nhds
    have incl : ContinuousAt (fun y : ℂ × ℂ => (x,y)) z := continuousAt_const.prodMk continuousAt_id
    exact ⟨incl.tendsto.eventually h.1,h.2.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩
  let K := skyTangentRange φ (S x)
  let V (a b : Bool) (z : ℂ × ℂ) (A : ι) := fderiv ℂ (fun y => atlasCoord φ (S y a b z) A) x
  let N (v : MPt) a b z A := (K a b z A).mkQ (V a b z A v)
  have var (v : MPt) : IsSkyNormalSection O φ (S x) (N v) :=
    variation _ _ _ _ _ _ S x atlas contact family joint v
  refine ⟨var,?_⟩
  intro s reg
  obtain ⟨l,hl,eval⟩ := line _ _ _ _ _ _ S x atlas contact sky hol s reg
  obtain ⟨v,hv⟩ := sky.2.2.2.2.2.1 l hl
  refine ⟨v,?_,?_⟩
  · have sub := normal_sub_section reg (var v)
    have killed a b z A (hA : AtlasInChart O (S x a b z) A) u
        (hu : (K a b z A).mkQ u = s a b z A - N v a b z A) :
        α A (atlasCoord φ (S x a b z) A) u = 0 := by
      have sum : (K a b z A).mkQ (u + V a b z A v) = s a b z A := by rw [map_add,hu]; change _ - _ + _ = _; exact sub_add_cancel _ _
      have H := eval a b z A hA _ sum
      rw [map_add,hv a b z A hA] at H
      change _ = _ + _ at H
      exact (add_eq_right.mp H.symm)
    have z := zero _ _ _ _ _ _ S x atlas contact sky hol _ sub killed
    intro a b p A hA
    exact sub_eq_zero.mp (z a b p A hA)
  · intro w hw
    apply sub_eq_zero.mp
    apply sky.2.2.2.2.1
    intro a b z A hA
    have h := eval a b z A hA (V a b z A w) (hw _ _ _ _ hA).symm
    rw [hv a b z A hA] at h
    unfold skyKod at h ⊢
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr h.symm
end ProjectiveTwistorEinsteinGerms.Cards
