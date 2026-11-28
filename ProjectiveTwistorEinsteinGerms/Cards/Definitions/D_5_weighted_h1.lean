module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- Optical polynomial cocycles on the actual product cover. -/
def wKernelCocycles (R : ℝ) (m : ℕ) : Submodule ℂ WChart1 where
  carrier := {r | WKernelZ1 R m r}
  zero_mem' := by
    refine ⟨fun e => ⟨fun s t => ?_,fun s t v z hz => ?_⟩,fun s t z hz => ?_⟩
    · simp
    · simp [p1p1CechDelta1,p1p1Read]
    · simp
  add_mem' := by
    intro f g hf hg
    refine ⟨fun e => ⟨fun s t => ?_,fun s t v z hz => ?_⟩,fun s t z hz => ?_⟩
    · simpa using ((hf.1 e).1 s t).fun_add ((hg.1 e).1 s t)
    · have h := (hf.1 e).2 s t v z hz
      have h' := (hg.1 e).2 s t v z hz
      simp [p1p1CechDelta1,p1p1Read] at h h' ⊢
      linear_combination h + h'
    · exact ⟨(d5Hom m).add_mem (hf.2 s t z hz).1 (hg.2 s t z hz).1,
        by simp only [Pi.add_apply,map_add,(hf.2 s t z hz).2,(hg.2 s t z hz).2,add_zero]⟩
  smul_mem' := by
    intro c f hf
    refine ⟨fun e => ⟨fun s t => ?_,fun s t v z hz => ?_⟩,fun s t z hz => ?_⟩
    · simpa using (differentiableOn_const c).fun_mul ((hf.1 e).1 s t)
    · have h := (hf.1 e).2 s t v z hz
      simp only [p1p1CechDelta1,p1p1Read,Pi.smul_apply,coeff_smul,smul_eq_mul] at *
      linear_combination c * h
    · exact ⟨(d5Hom m).smul_mem c (hf.2 s t z hz).1,
        by simp only [Pi.smul_apply,Derivation.map_smul,(hf.2 s t z hz).2,smul_zero]⟩

/-- The coboundaries of actual degree-m kernel-valued holomorphic zero-cochains. -/
def wKernelBoundaries (R : ℝ) (m : ℕ) : Submodule ℂ (wKernelCocycles R m) where
  carrier := {r | WSameClass R m 0 r.val}
  zero_mem' := by
    refine ⟨0,⟨fun e s => ?_,fun s z hz => ?_⟩,fun s t z hz => ?_,fun s z hz => ?_⟩
    · simp
    · exact (d5Hom m).zero_mem
    · simp [wDelta]
    · simp
  add_mem' := by
    intro f g hf hg
    obtain ⟨u,hu,hd,hk⟩ := hf
    obtain ⟨v,hv,hd',hk'⟩ := hg
    refine ⟨u+v,⟨fun e s => ?_,fun s z hz => (d5Hom m).add_mem (hu.2 s z hz) (hv.2 s z hz)⟩,
      fun s t z hz => ?_,fun s z hz => ?_⟩
    · simpa using (hu.1 e s).fun_add (hv.1 e s)
    · have h := hd s t z hz
      have h' := hd' s t z hz
      simp only [wDelta,sub_zero,Submodule.coe_add,Pi.add_apply] at *
      rw [← h,← h']
      abel
    · simp only [Pi.add_apply,map_add,hk s z hz,hk' s z hz,add_zero]
  smul_mem' := by
    intro c f hf
    obtain ⟨u,hu,hd,hk⟩ := hf
    refine ⟨c • u,⟨fun e s => ?_,fun s z hz => (d5Hom m).smul_mem c (hu.2 s z hz)⟩,
      fun s t z hz => ?_,fun s z hz => ?_⟩
    · simpa using (differentiableOn_const c).fun_mul (hu.1 e s)
    · have h := hd s t z hz
      simpa only [wDelta,sub_zero,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_sub] using congrArg (c • ·) h
    · simp only [Pi.smul_apply,Derivation.map_smul,hk s z hz,smul_zero]

/-- First Čech cohomology on the four product charts. Values of raw functions
outside their overlap domains are discarded by the coboundary relation. -/
abbrev WWeightedH1 (R : ℝ) (m : ℕ) := ↥(wKernelCocycles R m) ⧸ wKernelBoundaries R m

end ProjectiveTwistorEinsteinGerms.Cards
