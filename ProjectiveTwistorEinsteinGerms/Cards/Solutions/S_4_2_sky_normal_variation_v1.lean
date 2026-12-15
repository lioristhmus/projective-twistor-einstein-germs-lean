module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_transitions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_sky_normal_variation_v1 (transitions : T_4_2_sky_normal_transitions)
    (smooth : T_4_2_holo_map_smooth_germ) : T_4_2_sky_normal_variation := by
  intro ι U O φ α c S x atlas contact skies joint v
  let Q (a b : Bool) (A : ι) (p : MPt × (ℂ × ℂ)) := atlasCoord φ (S p.1 a b p.2) A
  let V (a b : Bool) (A : ι) (z : ℂ × ℂ) := fderiv ℂ (fun y => atlasCoord φ (S y a b z) A) x v
  let W (a b : Bool) (A : ι) (z : ℂ × ℂ) := fderiv ℂ (Q a b A) (x,z) (v,0)
  have injZ (z : ℂ × ℂ) : ContinuousAt (fun y : ℂ × ℂ => (x,y)) z :=
    continuousAt_const.prodMk continuousAt_id
  have partialX (a b z A) (hd : DifferentiableAt ℂ (Q a b A) (x,z)) :
      V a b A z = W a b A z := by
    have embed : HasFDerivAt (fun y : MPt => (y,z))
        ((ContinuousLinearMap.id ℂ MPt).prod 0) x :=
      hasFDerivAt_id x |>.prodMk (hasFDerivAt_const z x)
    exact congrArg (fun L : MPt →L[ℂ] (Fin 5 → ℂ) => L v) (hd.hasFDerivAt.comp x embed).fderiv
  have slice a b z A (ha : AtlasInChart O (S x a b z) A) :
      IsAtlasHolAt O φ (S x a b) z A := by
    have h := (joint a b z A ha).self_of_nhds
    exact ⟨(injZ z).tendsto.eventually h.1,h.2.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩
  constructor
  · intro a b z A hA
    refine ⟨W a b A,?_⟩
    have J := joint a b z A hA
    have more := J.eventually_nhds
    filter_upwards [(injZ z).tendsto.eventually more] with y hy
    have C2 := smooth _ _ (Q a b A) (x,y) (hy.mono fun u hu => hu.2) 2
    have D := (C2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have DW := (D.clm_apply (differentiableAt_const (v,(0 : ℂ × ℂ)))).comp y ((differentiableAt_const x).prodMk differentiableAt_id)
    refine ⟨DW,hy.self_of_nhds.1.self_of_nhds,?_⟩
    rw [← partialX a b y A hy.self_of_nhds.2]
  · intro a b z a' b' z' A B hs hA hB u hu
    have tr := transitions _ _ _ _ _ _ S x atlas contact skies.self_of_nhds slice
      _ _ _ _ _ _ _ _ hs hA hB
    let p := Q a b A (x,z)
    let ψ := φ A B
    have fixed (a b z A) (hA : AtlasInChart O (S x a b z) A) :
        ∀ᶠ y in 𝓝 x, AtlasInChart O (S y a b z) A :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        (joint a b z A hA).self_of_nhds.1
    have along : (fun y => ψ (Q a b A (y,z))) =ᶠ[𝓝 x] fun y => Q a' b' B (y,z') := by
      filter_upwards [skies,fixed a b z A hA,fixed a' b' z' B hB] with y family i j
      have same := family.1 _ _ _ _ _ _ hs
      let q := S y a b z
      let q' := S y a' b' z'
      have comp := atlas.2.2.2.2.2.2.1 q.1 q'.1 B q.2 same.1 (by rw [same.2]; exact j)
      have back := atlas.2.2.2.2.2.1 q.1 A q.2 i
      have mem := atlas.2.2.2.2.1 q.1 A i
      have move := atlas.2.2.2.2.2.2.1 A q.1 B (φ q.1 A q.2) mem (by rw [back]; exact comp.1)
      rw [back] at move
      rw [same.2] at comp
      exact move.2.symm.trans comp.2.symm
    have inc : DifferentiableAt ℂ (fun y : MPt => (y,z)) x :=
      differentiableAt_id.prodMk (differentiableAt_const z)
    have jointD : DifferentiableAt ℂ (Q a b A) (x,z) := (joint a b z A hA).self_of_nhds.2
    have dp : DifferentiableAt ℂ (fun y => Q a b A (y,z)) x :=
      DifferentiableAt.comp (f := fun y : MPt => (y,z)) (g := Q a b A) x jointD inc
    have dψ : DifferentiableAt ℂ ψ p := (atlas.2.2.2.1 A B).differentiableAt ((atlas.2.1 A B).1.mem_nhds tr.2.1)
    have d : fderiv ℂ ψ p (V a b A z) = V a' b' B z' := by
      have H := along.fderiv_eq (𝕜 := ℂ)
      change fderiv ℂ (ψ ∘ (fun y => Q a b A (y,z))) x = _ at H
      rw [fderiv_comp x dψ dp] at H
      exact congrArg (fun L : MPt →L[ℂ] (Fin 5 → ℂ) => L v) H
    let K := skyTangentRange φ (S x)
    have diff : u - V a b A z ∈ K a b z A := by
      change (K a b z A).mkQ u = (K a b z A).mkQ (V a b A z) at hu
      exact (Submodule.Quotient.eq _).mp hu
    obtain ⟨t,ht⟩ := diff
    change (K a' b' z' B).mkQ (fderiv ℂ ψ p u) = (K a' b' z' B).mkQ (V a' b' B z')
    apply (Submodule.Quotient.eq _).mpr
    let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
    refine ⟨fderiv ℂ h z t, ?_⟩
    rw [← d,← map_sub,← ht]
    exact tr.2.2.2.1 t
end ProjectiveTwistorEinsteinGerms.Cards
