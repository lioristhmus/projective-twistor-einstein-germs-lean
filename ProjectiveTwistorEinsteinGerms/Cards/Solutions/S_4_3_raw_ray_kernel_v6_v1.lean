module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_kernel_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_jet
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology BigOperators

set_option maxHeartbeats 1500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

private abbrev Ang := ℂ × ℂ
private abbrev Space := MPt × Ang
private abbrev Target := Fin 5 → ℂ

private theorem jetCoeff (A B C D : ℂ) (s K : Ang → ℂ) (z : Ang)
    (hs : DifferentiableAt ℂ s z) (hn : s z ≠ 0)
    (he : ∀ᶠ p in 𝓝 z, K p = s p * (A + B * p.1 + C * p.2 + D * (p.1 * p.2)))
    (hk : K z = 0) (hd : ∀ w, fderiv ℂ K z w = 0) :
    A = D * (z.1 * z.2) ∧ B = -(D * z.2) ∧ C = -(D * z.1) := by
  have h0 : A + B * z.1 + C * z.2 + D * (z.1 * z.2) = 0 :=
    (mul_eq_zero.mp (he.self_of_nhds.symm.trans hk)).resolve_left hn
  have hf := hasFDerivAt_fst (𝕜 := ℂ) (p := z)
  have hg := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
  have hpoly := (((hasFDerivAt_const (𝕜 := ℂ) A z).fun_add (hf.const_mul B)).fun_add
    (hg.const_mul C)).fun_add ((hf.mul hg).const_mul D)
  have hp := (hs.hasFDerivAt.mul hpoly).congr_of_eventuallyEq he
  have h1 := hd (1,0)
  have h2 := hd (0,1)
  rw [hp.fderiv] at h1 h2
  simp [h0] at h1 h2
  rw [← mul_add] at h1 h2
  have h1 := (mul_eq_zero.mp h1).resolve_left hn
  have h2 := (mul_eq_zero.mp h2).resolve_left hn
  refine ⟨?_,?_,?_⟩
  · linear_combination h0 - z.1 * h1 - z.2 * h2
  · linear_combination h1
  · linear_combination h2

private theorem segreJet (u : MPt) (a b : Bool) (s K : Ang → ℂ) (z : Ang)
    (hs : DifferentiableAt ℂ s z) (hn : s z ≠ 0)
    (he : ∀ᶠ p in 𝓝 z, K p = s p * ∑ i, nullDir (a,b) p i * u i)
    (hk : K z = 0) (hd : ∀ w, fderiv ℂ K z w = 0) :
    ∃ t : ℂ, u = t • metric.mulVec (nullDir (a,b) z) := by
  have poly (p : Ang) : (∑ i, nullDir (a,b) p i * u i) =
      u (p1Hat a,p1Hat b) + u (p1Other a,p1Hat b) * p.1 +
        u (p1Hat a,p1Other b) * p.2 + u (p1Other a,p1Other b) * (p.1 * p.2) := by
    cases a <;> cases b <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,nullDir,p1Spinor,p1Hat,p1Other] <;> ring
  obtain ⟨h0,h1,h2⟩ := jetCoeff (u (p1Hat a,p1Hat b)) (u (p1Other a,p1Hat b))
    (u (p1Hat a,p1Other b)) (u (p1Other a,p1Other b)) s K z hs hn
    (he.mono fun p hp => by rw [hp,poly]) hk hd
  refine ⟨if a = b then u (p1Other a,p1Other b) else -u (p1Other a,p1Other b), ?_⟩
  funext ⟨i,j⟩
  cases a <;> cases b <;> simp only [p1Hat,p1Other,Bool.false_eq_true,↓reduceIte] at h0 h1 h2 ⊢ <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [metric,epsilonLower,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
      nullDir,p1Spinor,p1Hat,h0,h1,h2]

private theorem segreDiff (c : Bool × Bool) : Differentiable ℂ (nullDir c) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  intro z
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 z.1).comp z differentiableAt_fst).mul
    ((hs c.2 p.2 z.2).comp z differentiableAt_snd)

/-- Local left inverses of the vertical derivative make the uniquely
specified angular components holomorphic. -/
private theorem liftDiff (M : Ang → Space →L[ℂ] Target) (v : Ang → MPt)
    (w : Ang → Ang) (z : Ang) (dm : DifferentiableAt ℂ M z)
    (dv : DifferentiableAt ℂ v z) (hi : Function.Injective (fun a : Ang => M z (0,a)))
    (hw : ∀ᶠ p in 𝓝 z, M p (v p,w p) = 0) : DifferentiableAt ℂ w z := by
  let D (p : Ang) := (M p).comp (ContinuousLinearMap.inr ℂ MPt Ang)
  obtain ⟨L,hL⟩ := (D z).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let R := L.toContinuousLinearMap
  let F (p : Ang) := R.comp (D p)
  have e : F z = 1 := ContinuousLinearMap.ext (fun y => LinearMap.congr_fun hL y)
  have df : DifferentiableAt ℂ F z := (differentiableAt_const R).clm_comp
    (dm.clm_comp (differentiableAt_const _))
  have unit : ∀ᶠ p in 𝓝 z, IsUnit (F p) :=
    df.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [e]; exact isUnit_one))
  have dinv : AnalyticAt ℂ Ring.inverse (F z) := analyticAt_inverse unit.self_of_nhds.unit
  have d : DifferentiableAt ℂ (fun p => Ring.inverse (F p) (R (M p (-v p,0)))) z :=
    (dinv.differentiableAt.comp z df).clm_apply
      (R.differentiableAt.comp z (dm.clm_apply (dv.neg.prodMk (differentiableAt_const _))))
  apply d.congr_of_eventuallyEq
  filter_upwards [unit,hw] with p hp h
  have aux : M p (-v p,0) = M p (0,w p) := by
    have eh : M p ((-v p,0) + (v p,w p)) = M p (-v p,0) := by rw [map_add,h,add_zero]
    simpa using eh.symm
  rw [aux]
  exact (congrArg (fun T : Ang →L[ℂ] Ang => T (w p)) (Ring.inverse_mul_cancel (F p) hp)).symm

private theorem kernelLift (M : Ang → Space →L[ℂ] Target) (v : Ang → MPt)
    (U : Set Ang) (ho : ∀ z ∈ U, U ∈ 𝓝 z)
    (dm : ∀ z ∈ U, DifferentiableAt ℂ M z)
    (dv : Differentiable ℂ v) (hi : ∀ z ∈ U, Function.Injective (fun a : Ang => M z (0,a)))
    (hp : ∀ z ∈ U, ∀ u w, M z (u,w) = 0 → ∃ t : ℂ, u = t • v z) :
    ∃ W : Ang → Ang, ∀ z ∈ U, DifferentiableAt ℂ W z ∧
      ∀ u w, M z (u,w) = 0 ↔ ∃ t : ℂ, u = t • v z ∧ w = t • W z := by
  classical
  have existsW : ∀ z, ∃ w : Ang, z ∈ U → M z (v z,w) = 0 := by
    intro z
    by_cases hz : z ∈ U
    · have hdim : Module.finrank ℂ Target < Module.finrank ℂ Space := by
        simp [Target,Space,Ang,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
      obtain ⟨⟨a,b⟩,hk,hn⟩ := (Submodule.ne_bot_iff _).1
        (LinearMap.ker_ne_bot_of_finrank_lt (f := (M z).toLinearMap) hdim)
      have h : M z (a,b) = 0 := LinearMap.mem_ker.mp hk
      obtain ⟨t,ht⟩ := hp z hz a b h
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0,zero_smul] at ht
        rw [ht] at h
        have hb : b = 0 := hi z hz (show M z (0,b) = M z (0,0) by rw [h,Prod.mk_zero_zero,map_zero])
        exact hn (by rw [ht,hb,Prod.mk_zero_zero])
      refine ⟨t⁻¹ • b,fun _ => ?_⟩
      have hs : M z (t⁻¹ • (a,b)) = 0 := by rw [map_smul,h,smul_zero]
      simpa [ht,inv_smul_smul₀ ht0] using hs
    · exact ⟨0,fun h => (hz h).elim⟩
  choose W hw using existsW
  refine ⟨W,fun z hz => ⟨liftDiff M v W z (dm z hz) (dv z) (hi z hz)
    (Filter.eventually_of_mem (ho z hz) fun p h => hw p h),?_⟩⟩
  have scaled (t : ℂ) : M z (t • v z,t • W z) = 0 := by
    change M z (t • (v z,W z)) = 0
    rw [map_smul,hw z hz,smul_zero]
  intro u w
  constructor
  · intro hk
    obtain ⟨t,ht⟩ := hp z hz u w hk
    refine ⟨t,ht,hi z hz ?_⟩
    have h : M z ((u,w) - (t • v z,t • W z)) = 0 := by rw [map_sub,hk,scaled,sub_zero]
    have h' : M z ((0,w) - (0,t • W z)) = 0 := by simpa [ht] using h
    exact sub_eq_zero.mp ((map_sub (M z) _ _).symm.trans h')
  · rintro ⟨t,rfl,rfl⟩
    exact scaled t

/-- Express every Kodaira jet in the same Segre frame, polarize with
the fixed spin pairing, and lift by injectivity on the sky tangent. -/
theorem S_4_3_raw_ray_kernel_v6_v1 (hcoord : T_4_3_sky_coord_chart)
    (hsegre : T_4_3_sky_segre_frame) (hjet : T_4_3_kodaira_jet) :
    T_4_3_raw_ray_kernel_v6 := by
  intro ι U O φ α c Q hinc
  have hatlas := hinc.1
  have hcont := hinc.2.1
  filter_upwards [hcoord ι U O φ α c Q hinc,hinc.2.2.2,hinc.2.2.2.eventually_nhds]
    with x hc hsky hsx
  obtain ⟨L,s,hs,hn,hL⟩ := hsegre ι O φ α c Q x hsky
  let J : MPt ≃ₗ[ℂ] MPt := Matrix.toLin'OfInv metric_mul_self metric_mul_self
  let B := J.trans L
  refine ⟨B,?_⟩
  intro a b i
  let q (u : Space) := atlasCoord φ (Q u.1 a b u.2) i
  let V := {z : Ang | AtlasInChart O (Q x a b z) i}
  have d (z : Ang) := (hasFDerivAt_prodMk_right (𝕜 := ℂ) x z).differentiableAt
  have ho (z : Ang) (hz : z ∈ V) : V ∈ 𝓝 z :=
    (d z).continuousAt.eventually (hc a b z i hz).1
  apply kernelLift (fun z => fderiv ℂ q (x,z)) (fun z => B (nullDir (a,b) z)) V ho
  · intro z hz
    have hC : ContDiffAt ℂ 2 q (x,z) := (hc a b z i hz).2
    exact ((hC.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).comp z (d z)
  · exact B.toLinearMap.toContinuousLinearMap.differentiable.comp (segreDiff (a,b))
  · intro z hz
    have hd : DifferentiableAt ℂ q (x,z) := (hc a b z i hz).2.differentiableAt (by decide)
    have h : HasFDerivAt (fun t => q (x,t))
        ((fderiv ℂ q (x,z)).comp (ContinuousLinearMap.inr ℂ MPt Ang)) z :=
      hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
    have hinj := hsky.2.1.2 a b z i hz
    change Function.Injective (fderiv ℂ (fun t => q (x,t)) z) at hinj
    rw [h.fderiv] at hinj
    exact hinj
  · intro z hz v w hk
    obtain ⟨hin,hC⟩ := hc a b z i hz
    have hdq : ∀ᶠ u in 𝓝 (x,z), DifferentiableAt ℂ q u :=
      (hC.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
    have hsrc := (continuousAt_fst (p := (x,z)) : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x)).eventually hsx
    have hleg : ∀ᶠ u in 𝓝 (x,z), ∀ w' : Ang, α i (q u) (fderiv ℂ q u (0,w')) = 0 := by
      filter_upwards [hin,hdq,hsrc] with u hmem hd hsky'
      intro w'
      have ht : HasFDerivAt (fun t : Ang => q (u.1,t))
          ((fderiv ℂ q u).comp (ContinuousLinearMap.inr ℂ MPt Ang)) u.2 :=
        HasFDerivAt.comp (g := q) (f := fun t : Ang => (u.1,t)) u.2
          (show HasFDerivAt q (fderiv ℂ q u) (u.1,u.2) from hd.hasFDerivAt)
          (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2)
      have hl := hsky'.2.2.1 a b u.2 i hmem w'
      change α i (q u) (fderiv ℂ (fun j => q (u.1,j)) u.2 w') = 0 at hl
      rw [ht.fderiv] at hl
      exact hl
    have hU : q (x,z) ∈ U i := (hatlas.2.1 i (Q x a b z).1).2
      (hatlas.2.2.2.2.1 (Q x a b z).1 i hz)
    have hα : DifferentiableAt ℂ (α i) (q (x,z)) :=
      (hcont.2.1 i).differentiableAt ((hatlas.1 i).mem_nhds hU)
    obtain ⟨hk0,hk1⟩ := hjet q (α i) x z v w hC hα hleg hk
    obtain ⟨t,ht⟩ := segreJet (L.symm v) a b (fun p => s a b p i)
      (fun p => skyKod φ α Q x v a b p i) z ((hs.1 a b i).differentiableAt (ho z hz))
      (hn a b z i hz) (Filter.eventually_of_mem (ho z hz) fun p hp => by
        simpa only [L.apply_symm_apply] using hL (L.symm v) a b p i hp) hk0 hk1
    refine ⟨t,?_⟩
    have ht' := congrArg L ht
    rw [L.apply_symm_apply,map_smul] at ht'
    exact ht'

end ProjectiveTwistorEinsteinGerms.Cards
