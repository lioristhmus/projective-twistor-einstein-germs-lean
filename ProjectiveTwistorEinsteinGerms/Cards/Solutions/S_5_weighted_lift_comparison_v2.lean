module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_lift_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_hessian_eval
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_hessian_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_tensor_injective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent MvPolynomial

private theorem constCo {m : ℕ} {R : ℝ} {f : D5Poly} (hf : f ∈ d5Hom m) :
    WScalar0 R m (fun _ _ => f) :=
  ⟨fun _ _ => differentiableOn_const _, fun _ _ _ => hf⟩

private theorem subCo {R : ℝ} {m : ℕ} {u v : WChart0}
    (hu : WScalar0 R m u) (hv : WScalar0 R m v) : WScalar0 R m (u-v) := by
  constructor
  · intro e s
    simpa using (hu.1 e s).fun_sub (hv.1 e s)
  · exact fun s z hz => (d5Hom m).sub_mem (hu.2 s z hz) (hv.2 s z hz)

private theorem vsub (A B : D5Tensor) (k : Index → ℂ) :
    wTensorValue (A-B) k = wTensorValue A k - wTensorValue B k := by
  simp [wTensorValue, smul_sub, Finset.sum_sub_distrib]

private theorem nullH (he : T_5_weighted_hessian_eval) (f : D5Poly) (s z) :
    wRayD (wNullFrame s z) (wRayD (wNullFrame s z) f) =
      wTensorValue (d5Hess0 f) (wNullFrame s z) := he _ _ _

private theorem sameLift (hH : T_p1p1_cech_H0) {R : ℝ} (hR : 1 < R)
    {m : ℕ} {g : WChart0} (hg : WScalar0 R m g) (hz : WLifts R g 0) :
    ∃ f ∈ d5Hom m, ∀ s, ∀ z ∈ p1p1ChartDomain R, g s z = f := by
  have h0 : (0,0) ∈ p1p1ChartDomain R := by
    simp [p1p1ChartDomain, p1p1Domain, lt_trans zero_lt_one hR]
  refine ⟨g (false,false) (0,0), hg.2 _ _ h0, ?_⟩
  intro s z hs
  apply MvPolynomial.ext
  intro e
  have hc : IsP1P1Cocycle0 0 0 R (fun s z => (g s z).coeff e) := by
    intro s t z h
    have hn := congrArg (fun p : D5Poly => p.coeff e) (hz s t z h)
    simpa [wDelta, p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult] using hn
  obtain ⟨c,hc'⟩ := hH 0 0 R _ hR (hg.1 e) hc
  have ha := hc' s z hs
  have hb := hc' (false,false) (0,0) h0
  simp [p1p1PolyChart] at ha hb
  exact ha.trans hb.symm

theorem S_5_weighted_lift_comparison_v2 (he : T_5_weighted_hessian_eval) (hom : T_5_weighted_hessian_hom)
    (hinj : T_5_weighted_tensor_injective) (hH : T_p1p1_cech_H0) : T_5_weighted_lift_comparison := by
  intro R n r r' u u' A B hR hu hu'
  have quotient_eq : ((Submodule.Quotient.mk B : D5Q (n+2)) = Submodule.Quotient.mk A) ↔
      ∃ f ∈ d5Hom (n+2), d5Hess0 f = (B : D5Tensor) - A := by
    rw [Submodule.Quotient.eq]
    rfl
  rw [quotient_eq]
  constructor
  · rintro ⟨v,hv,hdv,hzv⟩
    let g : WChart0 := (u' - u) - v
    have hg : WScalar0 R (n+2) g := subCo (subCo hu'.1 hu.1) hv
    have hdg : WLifts R g 0 := by
      intro s t z h
      have h1 := hu.2.1 s t z h
      have h2 := hu'.2.1 s t z h
      have h3 := hdv s t z h
      simp only [wDelta, Pi.sub_apply] at h1 h2 h3
      change (u' t _ - u t _ - v t _) - (u' s z - u s z - v s z) = 0
      linear_combination h2 - h1 - h3
    obtain ⟨f,hf,hfg⟩ := sameLift hH hR hg hdg
    refine ⟨f,hf,?_⟩
    apply sub_eq_zero.mp
    apply hinj R n _ hR ((d5SymTF n).sub_mem (hom _ _ hf) ((d5SymTF n).sub_mem B.property A.property))
    intro s z h
    rw [vsub,vsub, ← nullH he, ← hfg s z h]
    change wRayD _ (wRayD _ ((u' s z - u s z) - v s z)) - _ = 0
    simp only [map_sub, hu'.2.2 s z h, hu.2.2 s z h, hzv s z h, sub_zero, sub_self]
  · rintro ⟨f,hf,hAB⟩
    let v : WChart0 := (u' - u) - fun _ _ => f
    refine ⟨v, subCo (subCo hu'.1 hu.1) (constCo hf), ?_, ?_⟩
    · intro s t z h
      have h1 := hu.2.1 s t z h
      have h2 := hu'.2.1 s t z h
      change (u' t _ - u t _ - f) - (u' s z - u s z - f) = r' s t z - r s t z
      unfold wDelta at h1 h2
      linear_combination h2 - h1
    · intro s z h
      change wRayD _ (wRayD _ ((u' s z - u s z) - f)) = 0
      simp only [map_sub, hu'.2.2 s z h, hu.2.2 s z h, nullH he f, hAB, vsub, sub_self]

end ProjectiveTwistorEinsteinGerms.Cards
