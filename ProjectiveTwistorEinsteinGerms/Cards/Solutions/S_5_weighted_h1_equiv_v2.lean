module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_h1_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_lift_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_connecting_tensor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_realize_tensor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_full_radius_lift
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

private theorem zeroConnect (R : ℝ) (m : ℕ) : WConnects R m 0 0 0 := by
  refine ⟨⟨fun e s => ?_,fun s z hz => (d5Hom m).zero_mem⟩,fun s t z hz => ?_,fun s z hz => ?_⟩
  · simp
  · simp [wDelta]
  · simp [wTensorValue]

private theorem reflClass (R : ℝ) (m : ℕ) (r : WChart1) : WSameClass R m r r := by
  obtain ⟨h,h',_⟩ := zeroConnect R m
  exact ⟨0,h,by simpa using h',fun s z _ => by simp⟩

private theorem addConnect {R m r r' A B u v}
    (h : WConnects R m r A u) (h' : WConnects R m r' B v) :
    WConnects R m (r+r') (A+B) (u+v) := by
  refine ⟨⟨fun e s => ?_,fun s z hz => (d5Hom m).add_mem (h.1.2 s z hz) (h'.1.2 s z hz)⟩,
    fun s t z hz => ?_,fun s z hz => ?_⟩
  · simpa using (h.1.1 e s).fun_add (h'.1.1 e s)
  · have ha := h.2.1 s t z hz
    have hb := h'.2.1 s t z hz
    simp only [wDelta,Pi.add_apply] at *
    linear_combination ha + hb
  · simp only [Pi.add_apply,map_add,h.2.2 s z hz,h'.2.2 s z hz]
    simp [wTensorValue,smul_add,Finset.sum_add_distrib]

private theorem scaleConnect {R m r A u} (c : ℂ) (h : WConnects R m r A u) :
    WConnects R m (c • r) (c • A) (c • u) := by
  refine ⟨⟨fun e s => ?_,fun s z hz => (d5Hom m).smul_mem c (h.1.2 s z hz)⟩,
    fun s t z hz => ?_,fun s z hz => ?_⟩
  · simpa using (differentiableOn_const c).fun_mul (h.1.1 e s)
  · simpa only [wDelta,Pi.smul_apply,smul_sub] using congrArg (c • ·) (h.2.1 s t z hz)
  · simp only [Pi.smul_apply,Derivation.map_smul,h.2.2 s z hz]
    simp [wTensorValue,Finset.smul_sum,smul_comm c]

theorem S_5_weighted_h1_equiv_v2 (hl : T_5_weighted_full_radius_lift)
    (ht : T_5_weighted_connecting_tensor) (hc : T_5_weighted_lift_comparison)
    (hi : T_5_weighted_realize_tensor) : T_5_weighted_h1_equiv := by
  classical
  intro R n hR
  let Z := wKernelCocycles R (n+2)
  let B := wKernelBoundaries R (n+2)
  let Q := (d5HessImage (n+2)).comap (d5SymTF n).subtype
  have ex (r : Z) : ∃ A : d5SymTF n, ∃ u, WConnects R (n+2) r A u := by
    obtain ⟨u,hu,hd⟩ := hl R (n+2) r hR r.property
    obtain ⟨A,hA,h⟩ := ht R n r u hR r.property hu hd
    exact ⟨⟨A,hA⟩,u,h⟩
  choose a u h using ex
  have val (r : Z) (A : d5SymTF n) (v : WChart0) (hv : WConnects R (n+2) r A v) :
      Q.mkQ (a r) = Q.mkQ A :=
    (hc R n r r v (u r) A (a r) hR hv (h r)).mp (reflClass R _ r)
  let F : Z →ₗ[ℂ] D5Q (n+2) := {
    toFun := fun r => Q.mkQ (a r)
    map_add' := by
      intro x y
      exact (val (x+y) (a x+a y) (u x+u y) (addConnect (h x) (h y))).trans (Q.mkQ.map_add _ _)
    map_smul' := by
      intro c x
      exact (val (c • x) (c • a x) (c • u x) (scaleConnect c (h x))).trans (Q.mkQ.map_smul _ _) }
  have hker : B = LinearMap.ker F := by
    ext r
    change WSameClass R (n+2) 0 r ↔ Q.mkQ (a r) = 0
    exact hc R n 0 r 0 (u r) 0 (a r) hR (zeroConnect R _) (h r)
  have surj : Function.Surjective F := by
    intro x
    obtain ⟨A,rfl⟩ := Q.mkQ_surjective x
    obtain ⟨hz,hu⟩ := hi R n A hR A.property
    exact ⟨⟨_,hz⟩,val ⟨_,hz⟩ A _ hu⟩
  let E := (Submodule.quotEquivOfEq B _ hker).trans (F.quotKerEquivOfSurjective surj)
  have eval (r : Z) (A : d5SymTF n) (v : WChart0) (hv : WConnects R (n+2) r A v) :
      E (Submodule.Quotient.mk r) = Submodule.Quotient.mk A := by
    simp only [E,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact val r A v hv
  refine ⟨E,eval,?_⟩
  intro A
  obtain ⟨hz,hu⟩ := hi R n A hR A.property
  refine ⟨hz,?_⟩
  apply E.injective
  rw [E.apply_symm_apply,eval _ A _ hu]

end ProjectiveTwistorEinsteinGerms.Cards
