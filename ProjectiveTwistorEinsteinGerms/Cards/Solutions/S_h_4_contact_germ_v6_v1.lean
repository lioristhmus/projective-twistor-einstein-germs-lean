module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_contact_germ_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_atlas_hol_at_same_original_label_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Metric
open scoped Topology

variable {ι κ : Type}

-- Work through a representative in V. Every other lift of the same source
-- yields the same target coordinate, including lifts used by the inverse.
private theorem cgRead (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1)
    {S : CalibratedAffineTuple ι} {T : CalibratedAffineTuple κ}
    {i : ι} {j : κ} {u w : P9Pt} {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hs : IsHoloAtlas 5 S.U S.O S.phi) (ht : IsHoloAtlas 5 T.U T.O T.phi)
    (hv : ∀ a, IsOpen (V a) ∧ V a ⊆ S.U a)
    (hf : IsAtlasMapOn S.O S.phi T.O T.phi V f)
    (huw : AtlasMapsTo S.O S.phi T.O T.phi V f (i,u) (j,w)) :
    ∃ k : ι,
      let a := S.phi i k
      let b := fun z : P9Pt => atlasCoord T.phi (f (k,z)) j
      u ∈ S.O i k ∧ a u ∈ V k ∧ AtlasInChart T.O (f (k,a u)) j ∧
      DifferentiableAt ℂ a u ∧ DifferentiableAt ℂ b (a u) ∧
      ∀ᶠ z in 𝓝 u, ∀ t, AtlasMapsTo S.O S.phi T.O T.phi V f (i,z) (j,t) → b (a z) = t := by
  obtain ⟨⟨k,z⟩,⟨ho,he⟩,hz,hw⟩ := huw
  change S.phi i k u = z at he
  subst z
  let a := S.phi i k
  have ha : DifferentiableAt ℂ a u :=
    (hs.2.2.2.1 i k).differentiableAt ((hs.2.1 i k).1.mem_nhds ho)
  obtain ⟨l,hl⟩ := hf.2 (k,a u) hz
  have hb := changeLabel T.U T.O T.phi (fun z => f (k,z)) (a u) l j ht hl hw.1
  refine ⟨k,ho,hz,hw.1,ha,hb.2,?_⟩
  filter_upwards [(hs.2.1 i k).1.mem_nhds ho, ha.continuousAt.preimage_mem_nhds
    ((hv k).1.mem_nhds hz)] with x hx hvx
  intro y hy
  obtain ⟨v,hxv,hv',hvy⟩ := hy
  have hax : AtlasSame S.O S.phi (i,x) (k,a x) := ⟨hx,rfl⟩
  exact (tr ht (hf.1 (k,a x) v hvx hv' (tr hs (sym hs hax) hxv)) hvy).2

-- The effective multiplier is the product of the comparison unit
-- and the source transition factor at the chosen representative.
private theorem cgFibre (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1)
    {S : CalibratedAffineTuple ι} {T : CalibratedAffineTuple κ}
    {i : ι} {j : κ} {u : P9Pt} {h : CalibratedAffineHom ι κ} {F : P9Pt → P9Pt}
    (hh : IsCalibratedAffineComparison S T h)
    (hs : IsSkyIncidence S.U S.O S.phi S.alpha S.c S.Q)
    (ht : IsSkyIncidence T.U T.O T.phi T.alpha T.c T.Q)
    (sd : h4IsDarbouxCalibratedAffine S) (td : h4IsDarbouxCalibratedAffine T)
    (graph : ∀ᶠ x in 𝓝 u, AtlasMapsTo S.O S.phi T.O T.phi h.Vsrc h.f (i,x) (j,F x)) :
    (∃ d : ℂ, d ≠ 0 ∧ ∀ v, p81ContactForm (F u) (fderiv ℂ F u v) = d * p81ContactForm u v) ∧
    ∃ G : P9Pt → P9Pt, DifferentiableAt ℂ G (F u) ∧ ∀ᶠ z in 𝓝 u, G (F z) = z := by
  obtain ⟨_,_,_,vs,vt,m,n,rev,_,_,law,_⟩ := hh
  obtain ⟨k,ho,hk,hj,ha,hb,read⟩ := cgRead sym tr changeLabel (S := S) (T := T)
    hs.1 ht.1 vs.1 m graph.self_of_nhds
  let a := S.phi i k
  let b := fun z : P9Pt => atlasCoord T.phi (h.f (k,z)) j
  have he : F =ᶠ[𝓝 u] b ∘ a := (graph.and read).mono fun _ hx => (hx.2 _ hx.1).symm
  have hu : u ∈ S.U i := (hs.1.2.1 i k).2 ho
  have hw : b (a u) ∈ T.U j :=
    (ht.1.2.1 j _).2 (ht.1.2.2.2.2.1 _ j hj)
  constructor
  · obtain ⟨hn,heq⟩ := law k (a u) j hk hj
    have hc : S.c i k u ≠ 0 := by
      intro h0
      have H := hs.2.1.1.2.2 i k i u ho (hs.1.2.2.2.2.1 i k ho)
      rw [h0,mul_zero,hs.2.1.1.2.1 i u hu] at H
      exact zero_ne_one H
    refine ⟨h.unit k j (a u) * S.c i k u,mul_ne_zero hn hc,?_⟩
    intro v
    have hd := congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v)
      ((hb.hasFDerivAt.comp u ha.hasFDerivAt).congr_of_eventuallyEq he).fderiv
    change fderiv ℂ F u v = fderiv ℂ b (a u) (fderiv ℂ a u v) at hd
    have h0 : F u = b (a u) := he.self_of_nhds
    rw [hd,h0,← td j _ hw,← sd i _ hu,mul_assoc]
    exact (heq (fderiv ℂ a u v)).trans (congrArg (fun z => h.unit k j (a u) * z)
      (hs.2.1.2.2.2.2 i k u ho v))
  obtain ⟨l,_,_,_,hd,he',hr⟩ := cgRead sym tr changeLabel (S := T) (T := S)
    ht.1 hs.1 vt.1 n (rev _ _ graph.self_of_nhds)
  have hc : ContinuousAt F u := (hb.continuousAt.comp ha.continuousAt).congr he.symm
  refine ⟨(fun z => atlasCoord S.phi (h.fInv (l,z)) i) ∘ T.phi j l,he'.comp (F u) hd,?_⟩
  filter_upwards [graph,hc.eventually hr] with z hz hrz
  exact hrz _ (rev _ _ hz)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The left inverse is needed only on the central fibre. It detects the
-- kernel of the derivative of the full parameter-preserving map.
private theorem cgInverse [FiniteDimensional ℂ E] {p : E} {u : P9Pt}
    {F : E → P9Pt → P9Pt} {G : P9Pt → P9Pt}
    (ha : AnalyticAt ℂ (fun x : E × P9Pt => F x.1 x.2) (p,u))
    (hg : DifferentiableAt ℂ G (F p u)) (hl : ∀ᶠ z in 𝓝 u, G (F p z) = z) :
    ∃ Ψ : E → P9Pt → P9Pt,
      AnalyticAt ℂ (fun x : E × P9Pt => Ψ x.1 x.2) (p,F p u) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,u), Ψ x.1 (F x.1 x.2) = x.2) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,F p u), F x.1 (Ψ x.1 x.2) = x.2) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let f := fun x : E × P9Pt => F x.1 x.2
  let A := fun x : E × P9Pt => (x.1,f x)
  let o := (p,u)
  let L := fderiv ℂ A o
  have hA : AnalyticAt ℂ A o := analyticAt_fst.prod ha
  have hD : L = (ContinuousLinearMap.fst ℂ E P9Pt).prod (fderiv ℂ f o) :=
    (hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt).fderiv
  have hcomp := (hg.hasFDerivAt.comp o ha.differentiableAt.hasFDerivAt).comp u
    (hasFDerivAt_prodMk_right p u)
  have hI : HasFDerivAt (fun z => G (F p z)) (ContinuousLinearMap.id ℂ P9Pt) u :=
    (hasFDerivAt_id u).congr_of_eventuallyEq hl
  have inj : Function.Injective L := by
    intro x y h
    let z := x - y
    have hz : L z = 0 := by rw [show z = x - y from rfl,map_sub,h,sub_self]
    rw [hD] at hz
    have hf : z.1 = 0 := congrArg Prod.fst hz
    have hs : fderiv ℂ f o z = 0 := congrArg Prod.snd hz
    have hv : (0,z.2) = z := Prod.ext hf.symm rfl
    have he := congrArg (fun M : P9Pt →L[ℂ] P9Pt => M z.2) (hcomp.unique hI)
    change fderiv ℂ G (F p u) (fderiv ℂ f o (0,z.2)) = z.2 at he
    rw [hv,hs,map_zero] at he
    exact sub_eq_zero.mp (Prod.ext hf he.symm)
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp inj
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have ed : HasFDerivAt A e.toContinuousLinearMap o := hA.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt A e.toContinuousLinearMap o := ed.fderiv ▸ hA.hasStrictFDerivAt
  let g := sd.toOpenPartialHomeomorph A
  have h0 : o ∈ g.source := sd.mem_toOpenPartialHomeomorph_source
  have hginv : AnalyticAt ℂ g.symm (A o) := g.analyticAt_symm' h0 hA ed.fderiv
  refine ⟨fun q z => (g.symm (q,z)).2,analyticAt_snd.comp hginv,?_,?_⟩
  · filter_upwards [g.open_source.mem_nhds h0] with x hx
    exact congrArg Prod.snd (g.left_inv hx)
  filter_upwards [g.open_target.mem_nhds (g.map_source h0)] with x hx
  have he : A (g.symm x) = x := g.right_inv hx
  have he₁ := congrArg Prod.fst he
  change (g.symm x).1 = x.1 at he₁
  have he₂ : F (g.symm x).1 (g.symm x).2 = x.2 := congrArg Prod.snd he
  rw [he₁] at he₂
  exact he₂

private theorem cgForm {x : E} {f g : E → P9Pt}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => p81ContactForm (f z) (g z)) x := by
  have a (k : Fin 5) : AnalyticAt ℂ (fun z => f z k) x :=
    ((ContinuousLinearMap.proj k : P9Pt →L[ℂ] ℂ).analyticAt _).comp hf
  have b (k : Fin 5) : AnalyticAt ℂ (fun z => g z k) x :=
    ((ContinuousLinearMap.proj k : P9Pt →L[ℂ] ℂ).analyticAt _).comp hg
  exact ((b 0).add ((a 2).mul (b 1))).add ((a 3).mul (b 4))

private def cgPull (F : E → P9Pt → P9Pt) (v : P9Pt) (x : E × P9Pt) : ℂ :=
  p81ContactForm (F x.1 x.2) (fderiv ℂ (F x.1) x.2 v)

private theorem cgPullAn {F : E → P9Pt → P9Pt} {x : E × P9Pt}
    (h : AnalyticAt ℂ (fun z : E × P9Pt => F z.1 z.2) x) (v : P9Pt) :
    AnalyticAt ℂ (cgPull F v) x := by
  apply cgForm h (g := fun z => fderiv ℂ (F z.1) z.2 v)
  have a := ((ContinuousLinearMap.apply ℂ P9Pt ((0 : E),v)).analyticAt _).comp h.fderiv
  apply a.congr
  filter_upwards [h.eventually_analyticAt] with z hz
  exact congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v)
    (hz.differentiableAt.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv.symm

-- No uniform size is assumed for the neighbourhoods witnessing the
-- atlas graph. Continue the equation on fixed connected fibre balls.
private theorem cgExtend {p : E} {y : E → P9Pt} {F : E → P9Pt → P9Pt}
    (hy : AnalyticAt ℂ y p)
    (ha : AnalyticAt ℂ (fun z : E × P9Pt => F z.1 z.2) (p,y p))
    (e : P9Pt)
    (hh : ∀ᶠ q in 𝓝 p, ∀ᶠ u in 𝓝 (y q), ∀ v,
      cgPull F v (q,u) = cgPull F e (q,u) * p81ContactForm u v) :
    ∀ᶠ z in 𝓝 (p,y p), ∀ v, cgPull F v z = cgPull F e z * p81ContactForm z.2 v := by
  obtain ⟨A,hA,U,hU,hAU⟩ := mem_nhds_prod_iff.mp ha.eventually_analyticAt
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  let B := ball (y p) r
  have hB : B ∈ 𝓝 (y p) := ball_mem_nhds _ hr
  have hq : ∀ᶠ q in 𝓝 p, q ∈ A ∧ y q ∈ B ∧
      ∀ᶠ u in 𝓝 (y q), ∀ v, cgPull F v (q,u) = cgPull F e (q,u) * p81ContactForm u v :=
    (eventually_mem_set.mpr hA).and ((hy.continuousAt.eventually (eventually_mem_set.mpr hB)).and hh)
  filter_upwards [prod_mem_nhds hq hB] with z hz
  have hn (v : P9Pt) : AnalyticOnNhd ℂ (fun u => cgPull F v (z.1,u)) B := by
    intro u hu
    have a : AnalyticAt ℂ (fun t : E × P9Pt => F t.1 t.2) (z.1,u) :=
      hAU (show (z.1,u) ∈ A ×ˢ U from ⟨hz.1.1,hrU hu⟩)
    exact (cgPullAn a v).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  intro v
  have hn' : AnalyticOnNhd ℂ (fun u => cgPull F e (z.1,u) * p81ContactForm u v) B :=
    fun u hu => (hn e u hu).mul (cgForm analyticAt_id (analyticAt_const (v := v)))
  exact (hn v).eqOn_of_preconnected_of_eventuallyEq hn' (convex_ball _ _).isPreconnected hz.1.2.1
    (hz.1.2.2.mono fun _ h => h v) hz.2

/-- Recover the factor by evaluation on the zeroth coordinate vector,
extend fibrewise and use the full inverse function theorem at the mark. -/
theorem S_h_4_contact_germ_v6_v1 (sym : T_holo_atlas_same_symm) (tr : T_holo_atlas_same_trans)
    (changeLabel : T_j_6e_h3d_atlas_hol_at_same_original_label_v1) :
    T_h_4_contact_germ_v6 := by
  intro E ι κ _ _ _ S T i j p h Φ y hy ha H
  let e : P9Pt := Pi.single 0 1
  have he (z : P9Pt) : p81ContactForm z e = 1 := by
    simp [p81ContactForm,e]
  obtain ⟨hh,hs,ht,sd,td,graph⟩ := H.self_of_nhds
  obtain ⟨⟨d,hd,heq⟩,G,hg,hl⟩ := cgFibre sym tr changeLabel hh hs ht sd td graph
  obtain ⟨Ψ,hΨ,hl',hr'⟩ := cgInverse (F := Φ) ha hg hl
  refine ⟨Ψ,fun q z => cgPull Φ e (q,z),hΨ,cgPullAn ha e,?_,?_,hl',hr'⟩
  · have h0 : cgPull Φ e (p,y p) = d := (heq e).trans (by rw [he,mul_one])
    exact fun hn => hd (h0.symm.trans hn)
  apply cgExtend hy ha e
  filter_upwards [H] with q hq
  obtain ⟨hhq,hsq,htq,sdq,tdq,graphq⟩ := hq
  filter_upwards [eventually_eventually_nhds.mpr graphq] with u hu
  obtain ⟨a,_,h0⟩ := (cgFibre sym tr changeLabel hhq hsq htq sdq tdq hu).1
  have h1 : cgPull Φ e (q,u) = a := (h0 e).trans (by rw [he,mul_one])
  intro v
  rw [h1]
  exact h0 v

end ProjectiveTwistorEinsteinGerms.Cards
end
