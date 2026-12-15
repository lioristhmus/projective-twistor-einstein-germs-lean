module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_sky_sections
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent
open scoped BigOperators

private theorem segre_corner (a b : Bool) (u : MPt) :
    (∑ p, nullDir (a,b) (0,0) p * u p) = u (p1Hat a,p1Hat b) := by
  cases a <;> cases b <;> simp [nullDir,p1Spinor,p1Hat,Fintype.sum_prod_type]

theorem S_4_3_sky_segre_frame_v1 (hsec : T_4_3_segre_sky_sections) :
    T_4_3_sky_segre_frame := by
  intro ι O φ α c Q x hsky
  classical
  obtain ⟨s,hs,hn⟩ := hsky.2.2.2.1
  have he (p : Index) := hsky.2.2.2.2.2.1 _ (hsec ι O φ c (Q x) s hs p)
  choose V hV using he
  let L : MPt →ₗ[ℂ] MPt :=
    { toFun := fun u => ∑ p, u p • V p
      map_add' := fun u v => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun t u => by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum] }
  have heval (u : MPt) (a b : Bool) (z : ℂ × ℂ) (j : ι) (hj : AtlasInChart O (Q x a b z) j) :
      skyKod φ α Q x (L u) a b z j = s a b z j * ∑ p, nullDir (a,b) z p * u p := by
    have linear (p : Index) : skyKod φ α Q x (V p) a b z j = s a b z j * nullDir (a,b) z p :=
      (hV p a b z j hj).symm
    change skyKod φ α Q x (∑ p, u p • V p) a b z j = _
    simp only [skyKod,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change u p * skyKod φ α Q x (V p) a b z j = _
    rw [linear p]
    ring
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hc (a b : Bool) : u (p1Hat a,p1Hat b) = 0 := by
      let z : ℂ × ℂ := (0,0)
      let j := (Q x a b z).1
      have hj : AtlasInChart O (Q x a b z) j := (hsky.1 a b z a b z
        ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
      have h := heval u a b z j hj
      rw [hu] at h
      have hz : skyKod φ α Q x 0 a b z j = 0 := by simp [skyKod]
      rw [hz,segre_corner] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (hn a b z j hj)
    funext p
    obtain ⟨m,n⟩ := p
    fin_cases m <;> fin_cases n
    · exact hc false false
    · exact hc false true
    · exact hc true false
    · exact hc true true
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) rfl).mp hinj
  exact ⟨LinearEquiv.ofBijective L ⟨hinj,hsur⟩,s,hs,hn,heval⟩

end ProjectiveTwistorEinsteinGerms.Cards
