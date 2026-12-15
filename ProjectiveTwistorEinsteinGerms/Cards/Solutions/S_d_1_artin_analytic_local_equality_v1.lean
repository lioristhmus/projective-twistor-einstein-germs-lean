module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_local_equality
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_tensor_coordinates
import Mathlib.Order.Filter.Finite

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology TensorProduct BigOperators

set_option maxHeartbeats 35000 in
private theorem d1_artinRepresentative_zeroNear
    {X E ι A : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] (H : D1AnalyticAtlas X E ι)
    {U : Set X} (hU : IsOpen U) (x : U) (v : H.ArtinRepresentatives A U)
    (hv : H.artinRepresentativeGerm A x v = 0) :
    ∃ (W : Set X) (_ : IsOpen W) (hWU : W ⊆ U) (_ : x.1 ∈ W),
      ∀ y : W, H.artinRepresentativeGerm A (⟨y, hWU y.property⟩ : U) v = 0 := by
  classical
  let κ := Module.Basis.ofVectorSpaceIndex ℂ A
  let b : Module.Basis κ ℂ A := Module.Basis.ofVectorSpace ℂ A
  let c (k : κ) := d1_tensorCoordinate b k (H.Representatives U) v
  have hc (k : κ) (y : U) : H.representativeGerm y (c k) =
      d1_tensorCoordinate b k (H.Stalk y.1) (H.artinRepresentativeGerm A y v) :=
    (d1_tensorCoordinate_map b k (H.representativeGerm y) v).symm
  have hvanish (k : κ) : ∀ᶠ y in 𝓝 x.1, (c k).val y = 0 := by
    apply (H.germ_eq ((c k).property x.1 x.property) (fun _ _ => analyticAt_const)).mp
    change H.representativeGerm x (c k) = 0
    rw [hc k x, hv, map_zero]
  obtain ⟨V, hV, hVopen, hxV⟩ := eventually_nhds_iff.mp (Filter.eventually_all.mpr hvanish)
  refine ⟨V ∩ U, hVopen.inter hU, Set.inter_subset_right, ⟨hxV, x.property⟩, ?_⟩
  intro y
  let yU : U := ⟨y, y.property.2⟩
  let w := H.artinRepresentativeGerm A yU v
  have hz (k : κ) : d1_tensorCoordinate b k (H.Stalk y.1) w = 0 := by
    rw [← hc k yU]
    apply (H.germ_eq ((c k).property y.1 y.property.2) (fun _ _ => analyticAt_const)).mpr
    exact (hVopen.eventually_mem y.property.1).mono fun t ht => hV t ht k
  change w = 0
  calc
    w = ∑ k, b k ⊗ₜ[ℂ] d1_tensorCoordinate b k (H.Stalk y.1) w :=
      (d1_tensorCoordinate_sum b w).symm
    _ = 0 := by simp only [hz, TensorProduct.tmul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 35000 in
theorem S_d_1_artin_analytic_local_equality_v1 : T_d_1_artin_analytic_local_equality := by
  intro X E ι A _ _ _ _ _ _ H U hU x s t heq
  let r := s - t
  have hr : H.artinSectionGerm A hU x r = 0 := by
    change H.artinSectionGerm A hU x (s - t) = 0
    rw [map_sub, heq, sub_self]
  obtain ⟨V, hV, hVU, hxV, v, hv⟩ := r.property x
  have hvx : H.artinRepresentativeGerm A (⟨x.1, hxV⟩ : V) v = 0 :=
    (hv ⟨x.1, hxV⟩).symm.trans hr
  obtain ⟨W, hW, hWV, hxW, hz⟩ := d1_artinRepresentative_zeroNear H hV ⟨x.1, hxV⟩ v hvx
  refine ⟨W, hW, hWV.trans hVU, hxW, ?_⟩
  apply Subtype.ext
  funext y
  apply sub_eq_zero.mp
  change r.val (⟨y, hVU (hWV y.property)⟩ : U) = 0
  exact (hv ⟨y, hWV y.property⟩).trans (hz y)

end ProjectiveTwistorEinsteinGerms.Cards
