module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_realize_tensor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_primitive_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_double_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_ray_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_weighted_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta_delta
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent MvPolynomial

private theorem w_change (s t : Bool) (z : ℂ) (h : s ≠ t → z ≠ 0) (i : Fin 2) :
    wSpin s z i = p1FactorMult 1 s t z * wSpin t (p1FactorCoord s t z) i := by
  cases s <;> cases t <;> by_cases hi : i = 0 <;>
    simp_all [wSpin,p1FactorMult,p1FactorCoord]

private theorem valTrans (s t : P1P1Chart) (z : ℂ × ℂ) (hx : s.1 ≠ t.1 → z.1 ≠ 0)
    (hy : s.2 ≠ t.2 → z.2 ≠ 0) (A : D5Tensor) :
    wTensorValue A (wNullFrame s z) = p1p1Mult 2 2 s t z • wTensorValue A (wNullFrame t (p1p1Coord s t z)) := by
  let c := p1p1Mult 1 1 s t z
  have hk (i : Index) : wNullFrame s z i = c * wNullFrame t (p1p1Coord s t z) i := by
    change wSpin s.1 z.1 i.1 * wSpin s.2 z.2 i.2 = _
    rw [w_change _ _ _ hx, w_change _ _ _ hy]
    dsimp [c,p1p1Mult,wNullFrame,p1p1Coord]
    ring
  have h2 : c*c = p1p1Mult 2 2 s t z := by
    unfold c p1p1Mult p1FactorMult
    split <;> split <;> simp <;> ring
  simp only [wTensorValue, Finset.smul_sum, smul_smul, hk, ← h2]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (fun c : ℂ => c • A i j) (by ring)

theorem S_5_weighted_realize_tensor_v2 (hH : T_5_weighted_primitive_holomorphic)
    (hI : T_5_double_primitive) (htr : T_5_weighted_ray_transition)
    (ho : T_5_weighted_overlap) (hδ : T_p1p1_cech_delta_delta) : T_5_weighted_realize_tensor := by
  classical
  intro R n A hR hA
  let u : WChart0 := fun s z => wRayI2 (wPivot s) (wNullFrame s z) (wTensorValue A (wNullFrame s z))
  have hom (i j : Index) : A i j ∈ d5Hom n := by
    have hh := (Submodule.mem_inf.mp (Submodule.mem_inf.mp hA).1).1
    exact Submodule.mem_comap.mp (Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp hh i) j)
  have hq (k : Index → ℂ) : wTensorValue A k ∈ d5Hom n :=
    (d5Hom n).sum_mem (fun i _ => (d5Hom n).sum_mem (fun j _ => (d5Hom n).smul_mem _ (hom i j)))
  have prim (s z) := (hI n (wPivot s) (wNullFrame s z) (htr.1 s z )).1 (wTensorValue A (wNullFrame s z)) (hq (wNullFrame s z))
  have hu : WScalar0 R (n+2) u := ⟨fun e s => (hH A s e).differentiableOn, fun s z _ => (prim s z).1⟩
  refine ⟨⟨fun e => ⟨?_,?_⟩,?_⟩, hu, fun _ _ _ _ => rfl, fun s z _ => (prim s z).2⟩
  · intro s t
    have fac (a b : Bool) (g : ℂ × ℂ → ℂ) (hg : Differentiable ℂ g)
        (hn : ∀ z ∈ p1p1Overlap R s t, a ≠ b → g z ≠ 0) :
        DifferentiableOn ℂ (fun z => p1FactorCoord a b (g z)) (p1p1Overlap R s t) := by
      by_cases heq : a = b
      · simpa [p1FactorCoord,heq] using hg.differentiableOn
      · simpa [p1FactorCoord,heq,Pi.inv_def] using hg.differentiableOn.inv (fun z hz => hn z hz heq)
    have hcoord : DifferentiableOn ℂ (p1p1Coord s t) (p1p1Overlap R s t) :=
      (fac s.1 t.1 Prod.fst differentiable_fst (fun z hz => (ho R s t z hR hz).2.2.1)).prodMk
      (fac s.2 t.2 Prod.snd differentiable_snd (fun z hz => (ho R s t z hR hz).2.2.2.1))
    change DifferentiableOn ℂ (fun z => (u t (p1p1Coord s t z) - u s z).coeff e) _
    simpa [u,Function.comp_def] using
      ((hH A t e).differentiableOn.comp hcoord (Set.mapsTo_univ _ _)).fun_sub ((hH A s e).differentiableOn)
  · intro s t v z hz
    change p1p1CechDelta1 0 0 (fun s t z => (wDelta u s t z).coeff e) s t v z = 0
    simpa [p1p1CechDelta1,p1p1CechDelta0,p1p1Read,p1p1Mult,p1FactorMult,wDelta] using hδ 0 0 R (fun s z => (u s z).coeff e) s t v z hz
  · intro s t z hz
    obtain ⟨h₁,h₂,hx,hy,_⟩ := ho R s t z hR hz
    refine ⟨(d5Hom _).sub_mem (hu.2 t _ h₂) (hu.2 s _ h₁),?_⟩
    change wRayD _ (wRayD _ (u t (p1p1Coord s t z) - u s z)) = 0
    rw [map_sub,map_sub,(prim s z).2,htr.2 s t z hx hy,(prim t _).2,← valTrans s t z hx hy,sub_self]

end ProjectiveTwistorEinsteinGerms.Cards
