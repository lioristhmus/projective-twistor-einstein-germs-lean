module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_hilbert_polar
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_velocity_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_polar_covector
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_null_polar
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_jet
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_incidence_hilbert_polar_v1 (hcoords : T_4_3_fiber_velocity_inverse)
    (hb : T_4_3_metric_polar_covector) (hpolar : T_4_3_kodaira_null_polar)
    (hjet : T_4_3_kodaira_jet) : T_4_3_incidence_hilbert_polar := by
  intro ι U O φ α c Q hsky
  have hatlas := hsky.1
  have hcont := hsky.2.1
  filter_upwards [hcoords ι U O φ α c Q hsky,hsky.2.2.2.eventually_nhds] with x hco hsx
  intro a b z i
  dsimp only
  intro hin hC m V p hsym hdet dV hregular
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
  let K := fun w : ℂ × ℂ => (α i (q (x,w))).comp
    ((fderiv ℂ q (x,w)).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)))
  have hdq : ∀ᶠ u in 𝓝 (x,z), DifferentiableAt ℂ q u :=
    (hC.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have hsrc := (continuousAt_fst (p := (x,z)) : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x)).eventually hsx
  have hleg : ∀ᶠ u in 𝓝 (x,z), ∀ w : ℂ × ℂ, α i (q u) (fderiv ℂ q u (0,w)) = 0 := by
    filter_upwards [hin,hdq,hsrc] with u hmem hd hsky'
    intro w
    have hz : HasFDerivAt (fun t : ℂ × ℂ => q (u.1,t))
        ((fderiv ℂ q u).comp (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) u.2 :=
      HasFDerivAt.comp (g := q) (f := fun t : ℂ × ℂ => (u.1,t)) u.2
        (show HasFDerivAt q (fderiv ℂ q u) (u.1,u.2) from hd.hasFDerivAt)
        (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2)
    have hl := hsky'.2.2.1 a b u.2 i hmem w
    change α i (q u) (fderiv ℂ (fun j => q (u.1,j)) u.2 w) = 0 at hl
    rw [hz.fderiv] at hl
    exact hl
  have hU : q (x,z) ∈ U i := (hatlas.2.1 i (Q x a b z).1).2
    (hatlas.2.2.2.2.1 (Q x a b z).1 i hin.self_of_nhds)
  have hα : DifferentiableAt ℂ (α i) (q (x,z)) :=
    (hcont.2.1 i).differentiableAt ((hatlas.1 i).mem_nhds hU)
  have hs := (hasFDerivAt_prodMk_right (𝕜 := ℂ) x z).differentiableAt
  have ht : Tendsto (fun w : ℂ × ℂ => (x,w)) (𝓝 z) (𝓝 (x,z)) := hs.continuousAt.tendsto
  have hKs : DifferentiableAt ℂ K z := by
    have hd := (show ContDiffAt ℂ 2 q (x,z) from hC).fderiv_right (m := 1) (by decide)
    have hd' := (hd.differentiableAt (by decide)).comp z hs
    have hA := hα.comp z (hdq.self_of_nhds.comp z hs)
    exact hA.clm_comp (hd'.clm_comp (differentiableAt_const _))
  have split (w : ℂ × ℂ) (hl : ∀ v : ℂ × ℂ, α i (q (x,w)) (fderiv ℂ q (x,w) (0,v)) = 0)
      (u : MPt × (ℂ × ℂ)) : α i (q (x,w)) (fderiv ℂ q (x,w) u) = K w u.1 := by
    have he : u = (u.1,0) + (0,u.2) := by ext <;> simp
    conv_lhs => rw [he,map_add,map_add,hl,add_zero]
    rfl
  obtain ⟨Φ,_,hΦ⟩ := hco a b
  let R := fun v : MPt => (-(Φ v 2) / Φ v 3, -(Φ v 1) / Φ v 3)
  have hloc : ∀ᶠ w in 𝓝 z, Φ (V w) 3 ≠ 0 ∧ R (V w) = w ∧ V w p = 1 ∧
      K w (V w) = 0 ∧ metricPair m (V w) (V w) = 0 := by
    filter_upwards [ht.eventually hin.eventually_nhds,ht.eventually (hC.eventually (by decide)),
      ht.eventually hleg,hregular] with w hmem hcd hl hreg
    obtain ⟨hvp,hnul,δ,hk⟩ := hreg
    have hvne : V w ≠ 0 := fun hn => one_ne_zero (hvp.symm.trans (congrFun hn p))
    obtain ⟨hden,h₁,h₂⟩ := hΦ w i hmem hcd (V w) δ hvne hk
    have hv : K w (V w) = 0 := by
      rw [← split w hl (V w,δ),hk,map_zero]
    exact ⟨hden,Prod.ext h₁.symm h₂.symm,hvp,hv,hnul⟩
  let Φc := LinearMap.toContinuousLinearMap Φ
  have dφ (i : Fin 4) : DifferentiableAt ℂ (fun v : MPt => Φ v i) (V z) :=
    differentiableAt_pi.mp Φc.differentiableAt i
  have hd (i : Fin 4) : DifferentiableAt ℂ (fun v : MPt => -(Φ v i) / Φ v 3) (V z) :=
    ((dφ i).neg.fun_mul ((dφ 3).fun_inv hloc.self_of_nhds.1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have dr : DifferentiableAt ℂ R (V z) := (hd 2).prodMk (hd 1)
  obtain ⟨M,hM,hMs,hMn⟩ := hb m hsym hdet
  obtain ⟨δ,hker⟩ := hregular.self_of_nhds.2.2
  have hj := (hjet q (α i) x z (V z) δ hC hα hleg hker).2
  have hκ : (fun w => K w (V z)) =ᶠ[𝓝 z] fun w => skyKod φ α Q x (V z) a b w i := by
    filter_upwards [ht.eventually hdq] with w hw
    have hx : HasFDerivAt (fun t : MPt => q (t,w))
        ((fderiv ℂ q (x,w)).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) x :=
      HasFDerivAt.comp (g := q) (f := fun t : MPt => (t,w)) x
        (show HasFDerivAt q (fderiv ℂ q (x,w)) (x,w) from hw.hasFDerivAt)
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) x w)
    unfold skyKod
    change K w (V z) = α i (q (x,w)) (fderiv ℂ (fun x' => q (x',w)) x (V z))
    rw [hx.fderiv]
    rfl
  have hJ (v : ℂ × ℂ) : fderiv ℂ (fun w => K w (V z)) z v = 0 := by
    rw [hκ.fderiv_eq]
    exact hj v
  have hKne : K z ≠ 0 := by
    intro hz
    apply hcont.2.2.1 i (q (x,z)) hU
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (hsx.self_of_nhds.2.2.2.2.2.2 a b z i hin.self_of_nhds) v
    rw [split z hleg.self_of_nhds u,hz]
    rfl
  have hv : V z ≠ 0 := fun hn => one_ne_zero (hregular.self_of_nhds.1.symm.trans (congrFun hn p))
  obtain ⟨μ,hμ,hp⟩ := hpolar M K V R z p hMs hKs dV dr
    (hloc.mono fun w h => ⟨h.2.1,h.2.2.1,h.2.2.2.1,(hM _ _).trans h.2.2.2.2⟩) hJ hKne (hMn _ hv)
  refine ⟨μ,hμ,?_⟩
  intro u
  rw [split z hleg.self_of_nhds u,← hM]
  exact hp u.1

end ProjectiveTwistorEinsteinGerms.Cards
