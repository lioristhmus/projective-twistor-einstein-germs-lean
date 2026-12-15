module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_projective_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_polar_covector
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent
open scoped BigOperators

theorem S_4_3_sky_projective_frame_v1 (hsky : T_4_3_sky_segre_frame)
    (hmetric : T_4_3_metric_polar_covector) : T_4_3_sky_projective_frame := by
  intro ι O φ α c Q x m hs hm hdet
  classical
  obtain ⟨L,s,_,hn,he⟩ := hsky ι O φ α c Q x hs
  obtain ⟨M,hM,_,hnd⟩ := hmetric m hm hdet
  let E := fun i : Index => (Pi.single i 1 : MPt)
  let A : MPt →ₗ[ℂ] MPt :=
    { toFun := fun v i => M v (L (E i))
      map_add' := fun u v => by funext i; simp
      map_smul' := fun t u => by funext i; simp }
  have decomp (u : MPt) : ∑ i, u i • E i = u := by
    funext j
    simp [E,Finset.sum_apply,Pi.single_apply,mul_ite]
  have hpair (v u : MPt) : (∑ i, u i * A v i) = M v (L u) := by
    calc
      _ = M v (L (∑ i, u i • E i)) := by simp [A,map_sum]
      _ = _ := by rw [decomp]
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    apply hnd v hne
    apply ContinuousLinearMap.ext
    intro t
    obtain ⟨u,rfl⟩ := L.surjective t
    have h := hpair v u
    rw [hv] at h
    simpa using h.symm
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) rfl).mp hinj
  refine ⟨LinearEquiv.ofBijective A ⟨hinj,hsur⟩,?_⟩
  intro a b z j hj v h
  obtain ⟨ν,hν,hv⟩ := h
  refine ⟨ν * s a b z j,mul_ne_zero hν (hn a b z j hj),?_⟩
  funext i
  change M v (L (E i)) = (ν*s a b z j) * nullDir (a,b) z i
  rw [hM,hv,he (E i) a b z j hj]
  have hsumm : (∑ p, nullDir (a,b) z p * E i p) = nullDir (a,b) z i := by
    change dotProduct (nullDir (a,b) z) (Pi.single i 1) = _
    rw [dotProduct_single,mul_one]
  rw [hsumm,mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards
