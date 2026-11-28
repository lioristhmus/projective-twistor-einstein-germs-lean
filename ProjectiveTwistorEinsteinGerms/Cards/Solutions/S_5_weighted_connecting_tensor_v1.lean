module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_connecting_tensor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_tensor_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_ray_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

private theorem deriv_apply (k : Index → ℂ) (p : D5Poly) : wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem holD {R : ℝ} {U : WChart0}
    (hu : ∀ e : Index →₀ ℕ, IsP1P1Cochain0 R (fun s z => (U s z).coeff e)) :
    ∀ e : Index →₀ ℕ, IsP1P1Cochain0 R (fun s z => (wRayD (wNullFrame s z) (U s z)).coeff e) := by
  intro e s
  have spin (b : Bool) (i : Fin 2) (g : ℂ × ℂ → ℂ) (hg : Differentiable ℂ g) :
      Differentiable ℂ (fun z => wSpin b (g z) i) := by
    unfold wSpin
    split <;> first | exact differentiable_const _ | exact hg
  have hk (i : Index) : Differentiable ℂ (fun z : ℂ × ℂ => wNullFrame s z i) :=
    (spin s.1 i.1 Prod.fst differentiable_fst).mul (spin s.2 i.2 Prod.snd differentiable_snd)
  simp only [deriv_apply, coeff_sum, coeff_smul, coeff_pderiv, smul_eq_mul]
  apply DifferentiableOn.fun_sum
  intro i _
  exact (hk i).differentiableOn.fun_mul ((hu (e + Finsupp.single i 1) s).fun_mul (differentiableOn_const _))

private theorem homogD (hpd : T_5_poly_pderiv_hom) (k : Index → ℂ) {n : ℕ} {p : D5Poly}
    (hp : p ∈ d5Hom (n+1)) : wRayD k p ∈ d5Hom n := by
  rw [deriv_apply]
  apply (d5Hom n).sum_mem
  intro i _
  apply (d5Hom n).smul_mem
  change d5PD i p ∈ d5Hom n
  simpa using (hpd (n+1) i p hp).1

theorem S_5_weighted_connecting_tensor_v1 (hsect : T_5_weighted_tensor_section)
    (htr : T_5_weighted_ray_transition) (ha : T_5_weighted_overlap)
    (hpd : T_5_poly_pderiv_hom) : T_5_weighted_connecting_tensor := by
  intro R n r u hR hr hu hd
  let F : WChart0 := fun s z => wRayD (wNullFrame s z) (wRayD (wNullFrame s z) (u s z))
  have hF (s z) (hz : z ∈ p1p1ChartDomain R) : F s z ∈ d5Hom n :=
    homogD hpd _ (homogD hpd _ (hu.2 s z hz))
  have co (e : Index →₀ ℕ) : IsP1P1Cocycle0 2 2 R (fun s z => (F s z).coeff e) := by
    intro s t z hz
    obtain ⟨_,_,hx,hy,_⟩ := ha R s t z hR hz
    have hv := (hr.2 s t z hz).2
    rw [← hd s t z hz] at hv
    simp only [wDelta, map_sub] at hv
    have h := (htr.2 s t z hx hy (u t (p1p1Coord s t z))).symm.trans (sub_eq_zero.mp hv)
    simpa [p1p1CechDelta0,p1p1Read,F,coeff_smul] using
      sub_eq_zero.mpr (congrArg (fun p : D5Poly => p.coeff e) h)
  obtain ⟨A,hA,he⟩ := hsect R n F hR hF (fun e => ⟨holD (holD hu.1) e, co e⟩)
  exact ⟨A,hA,hu,hd,he⟩

end ProjectiveTwistorEinsteinGerms.Cards
