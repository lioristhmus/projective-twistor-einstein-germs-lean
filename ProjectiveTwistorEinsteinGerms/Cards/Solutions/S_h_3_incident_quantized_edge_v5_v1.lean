module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_incident_quantized_edge_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_quantized_paths_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_mutual_angular_positions_v5
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

private lemma foldPair {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y,g y)) x := by
  have heq : (fun y => (f y,g y)) =
      fun y => ContinuousLinearMap.inl ℂ F G (f y) + ContinuousLinearMap.inr ℂ F G (g y) :=
    funext fun y => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)


private lemma fact {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    (a ≠ b → z ≠ 0) ∧ p1FactorCoord a b z = w ∧ P1Same b w a z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨h,hz,rfl⟩
  · exact ⟨fun f => (f rfl).elim,by simp [p1FactorCoord],.inl ⟨rfl,rfl⟩⟩
  exact ⟨fun _ => hz,by simp [p1FactorCoord,h],.inr ⟨Ne.symm h,inv_ne_zero hz,(inv_inv z).symm⟩⟩

private lemma factEv {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    ∀ᶠ x in 𝓝 z, P1Same a x b (p1FactorCoord a b x) := by
  by_cases e : a = b
  · exact Eventually.of_forall fun _ => .inl ⟨e,by simp [p1FactorCoord,e]⟩
  filter_upwards [eventually_ne_nhds ((fact h).1 e)] with x hx
  exact .inr ⟨e,hx,by simp [p1FactorCoord,e]⟩

private lemma foldComp {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    AnalyticAt ℂ (fun u => g (f u)) x := hg.comp hf

private def angular {E : Type} (α β : E → P1P1Chart) (p : E × H3ModQ) : H3ModQ :=
  ![p1FactorCoord (α p.1).1 (β p.1).1 (p.2 0),p1FactorCoord (α p.1).2 (β p.1).2 (p.2 1)]

private lemma angleRead {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α β : E → P1P1Chart) (p : E) (v w : H3ModQ)
    (lg : ∀ᶠ s in 𝓝 p, α s = α p) (lt : ∀ᶠ s in 𝓝 p, β s = β p)
    (h : P1P1Same (α p).1 (α p).2 (v 0,v 1) (β p).1 (β p).2 (w 0,w 1)) :
    angular α β (p,v) = w ∧ AnalyticAt ℂ (angular α β) (p,v) ∧
    (∀ᶠ x : E × H3ModQ in 𝓝 (p,v),
      P1P1Same (α x.1).1 (α x.1).2 (x.2 0,x.2 1) (β x.1).1 (β x.1).2
        (angular α β x 0,angular α β x 1)) := by
  have π (i : Fin 2) : AnalyticAt ℂ (fun x : E × H3ModQ => x.2 i) (p,v) :=
    foldComp (f := Prod.snd) (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i)
      analyticAt_snd ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt v)
  have ev : ∀ᶠ x : E × H3ModQ in 𝓝 (p,v), α x.1 = α p ∧ β x.1 = β p :=
    (continuousAt_fst (p := (p,v))).eventually (lg.and lt)
  refine ⟨?_,?_,?_⟩
  · funext i
    fin_cases i
    · exact (fact h.1).2.1
    · exact (fact h.2).2.1
  · have f {a b : Bool} {z : ℂ} (i : Fin 2) (hz : P1Same a (v i) b z) :
        AnalyticAt ℂ (fun x : E × H3ModQ => p1FactorCoord a b (x.2 i)) (p,v) := by
      by_cases e : a = b
      · simp only [p1FactorCoord,e,ite_true]
        exact π i
      simp [p1FactorCoord,e]
      exact (π i).inv ((fact hz).1 e)
    have hconst : AnalyticAt ℂ (angular (fun _ : E => α p) (fun _ => β p)) (p,v) := by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact f 0 h.1
      · exact f 1 h.2
    refine hconst.congr ?_
    filter_upwards [ev] with x hx
    simp only [angular,hx.1,hx.2]
  · filter_upwards [ev,(π 0).continuousAt.eventually (factEv h.1),
      (π 1).continuousAt.eventually (factEv h.2)] with x hx h0 h1
    simp only [angular,hx.1,hx.2]
    exact ⟨h0,h1⟩

private def unitAxis (q : H3ModQ) : F1PhasePt := (![0,q 0,q 1], ![1,0,0])

private lemma scaleRead {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : E → F1PhasePt → F1PhasePt) (p : E) (v : H3ModQ)
    (h : AnalyticAt ℂ (fun x : E × F1PhasePt => Φ x.1 x.2) (p,unitAxis v)) :
    AnalyticAt ℂ (fun x : E × H3ModQ => (Φ x.1 (unitAxis x.2)).2 0) (p,v) := by
  have f : AnalyticAt ℂ (fun q : H3ModQ => (![0,q 0,q 1] : Fin 3 → ℂ)) v := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt v
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt v
  have ax : AnalyticAt ℂ unitAxis v := foldPair f analyticAt_const
  have g : AnalyticAt ℂ (fun x : E × H3ModQ => Φ x.1 (unitAxis x.2)) (p,v) :=
    foldComp (x := (p,v)) (f := fun x : E × H3ModQ => (x.1,unitAxis x.2))
      (g := fun x : E × F1PhasePt => Φ x.1 x.2)
      (foldPair analyticAt_fst (foldComp (x := (p,v)) (f := Prod.snd) (g := unitAxis)
        analyticAt_snd ax)) h
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).analyticAt _).comp
    (analyticAt_snd.comp g)

private lemma compAxis {f : F1PhasePt → F1PhasePt} {q w : H3ModQ}
    {a : ℂ} (h : f (unitAxis q) = ((unitAxis w).1,a • (unitAxis w).2))
    (k : ∀ c : ℂ, c ≠ 0 → f ((unitAxis q).1,c • (unitAxis q).2) =
      ((f (unitAxis q)).1,c • (f (unitAxis q)).2)) (t : ℂ) (ht : t ≠ 0) :
    f (![0,q 0,q 1], ![t,0,0]) = (![0,w 0,w 1], ![a * t,0,0]) := by
  have e : ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) = ((unitAxis q).1,t • (unitAxis q).2) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp [unitAxis]
  rw [e,k t ht,h]
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [unitAxis,mul_comm]

theorem S_h_3_incident_quantized_edge_v5_v1
    (axes : T_h_3_mutual_angular_positions_v5)
    (paths : T_h_3_local_quantized_paths_v5) :
    T_h_3_incident_quantized_edge_v5 := by
  classical
  intro D ι _ _ _ O back D₀ P i j a b Ui Uj p v w move χInv edge Φ ΦInv scale send rev site
    old use geom sa sb hv hw hint
  let α := fun x : D × MPt => (O x.1).modPatch i
  let β := fun x : D × MPt => (O x.1).modPatch j
  let meets (x : D × MPt) (q z : H3ModQ) := P1P1Same (α x).1 (α x).2 (q 0,q 1)
    (β x).1 (β x).2 (z 0,z 1)
  have rd : ∀ (x : D × MPt) (q z : H3ModQ), (x,q) ∈ Ui → (x,z) ∈ Uj → meets x q z →
      move x q = z ∧ AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => move y.1 y.2) (x,q) ∧
      χInv x z = q ∧ AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χInv y.1 y.2) (x,z) ∧
      (∀ᶠ y : (D × MPt) × H3ModQ in 𝓝 (x,q), meets y.1 y.2 (move y.1 y.2)) := by
    intro x q z mq _m h
    have xd := (geom x (sa.2.2 _ mq).1).1
    have l : ∀ᶠ r in 𝓝 x, α r = α x := continuousAt_fst.eventually (use i _ xd)
    have t : ∀ᶠ r in 𝓝 x, β r = β x := continuousAt_fst.eventually (use j _ xd)
    have k := angleRead α β x q z l t h
    have m := angleRead β α x z q t l ⟨(fact h.1).2.2,(fact h.2).2.2⟩
    exact ⟨k.1,k.2.1,m.1,m.2.1,k.2.2⟩
  let f := fun d => f1ContactSymplect ((O d).phiY i j) ((O d).cY i j)
  let r := fun d => f1ContactSymplect ((O d).phiY j i) ((O d).cY j i)
  let atAxis (x : D × MPt) (q z : H3ModQ) (ma : (x,q) ∈ Ui) (mb : (x,z) ∈ Uj)
      (h : meets x q z) :=
    let d := sa.2.2 _ ma
    let e := sb.2.2 _ mb
    let g := geom x d.1
    axes O i j a b x q z g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      sa.1 sb.1 d.2.1 e.2.1 d.2.2.1 e.2.2.1 d.2.2.2 e.2.2.2 h
  obtain ⟨_,mve,mwe,mx,my,l0,e1,gx,re⟩ := atAxis p v w hv hw hint
  let l := scale p v
  let u := a.f p (unitAxis v)
  let t := b.f p (unitAxis w)
  have pv := sa.2.2 _ hv
  have pw := sb.2.2 _ hw
  obtain ⟨Δ,A,B,pΔ,_,ua,fu,oldSub,h⟩ := old _ (geom _ pv.1).1 i j u mx.1
  have su : r p.1 (f p.1 u) = u := (h.regular _ pΔ _ ua fu).1
  have ht : ((f p.1 u).1,l⁻¹ • (f p.1 u).2) = t := by
    have e : f p.1 u = (t.1,l • t.2) := e1
    rw [e]
    exact Prod.ext rfl (inv_smul_smul₀ l0 _)
  have tb : t ∈ B := ht ▸ h.cone' _ fu _ (inv_ne_zero l0)
  have rt : r p.1 t ∈ A ∩ a.old := by
    have e := h.scales' _ pΔ (f p.1 u) fu l⁻¹ (inv_ne_zero l0)
    change r p.1 _ = ((r p.1 _).1,_ • (r p.1 _).2) at e
    rw [ht,su] at e
    rw [e]
    exact ⟨h.cone _ ua _ (inv_ne_zero l0),sa.1.pair.cone' _ mx.2 _ (inv_ne_zero l0)⟩
  let Y := fun x q => (x,q) ∈ Ui ∧ (x,move x q) ∈ Uj ∧
    meets x q (move x q) ∧ AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => move y.1 y.2) (x,q)
  let Z := fun (x : D × MPt) q =>
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χInv y.1 y.2) (x,q)
  have m := rd p v w hv hw hint
  have yy : ∀ᶠ z : (D × MPt) × H3ModQ in 𝓝 (p,v), Y z.1 z.2 := by
    have ct : ContinuousAt (fun x : (D × MPt) × H3ModQ => (x.1,move x.1 x.2)) (p,v) :=
      continuousAt_fst.prodMk m.2.1.continuousAt
    have me : (p,move p v) ∈ Uj := by rw [m.1]; exact hw
    filter_upwards [sa.2.1.mem_nhds hv,ct (sb.2.1.mem_nhds me),
      m.2.2.2.2,m.2.1.eventually_analyticAt] with x h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  have zz : ∀ᶠ z : (D × MPt) × H3ModQ in 𝓝 (p,w), Z z.1 z.2 :=
    m.2.2.2.1.eventually_analyticAt
  obtain ⟨E,R,r₀,oE,pE,hR,hr,_dom,_t₀,_t₁,_legs,_legs',hY,hZ,aF,aG,map,sL,rL,inv,up,dn⟩ :=
    paths a b Δ A B f r (fun d => (O d).phiOp i j) (fun d => back d i j)
      sa.1.pair sb.1.pair h p v w Y Z move l pv.2.1 pw.2.1 pΔ mve mwe ⟨ua,mx.2⟩
      ⟨fu,gx⟩ ⟨tb,my⟩ rt l0 re m.2.1.continuousAt m.1 yy zz
  let rr (μ) (hμ : μ ∈ E) (q) (hq : q ∈ ball v r₀) :=
    let k := (hY μ hμ q hq).1
    atAxis μ q (move μ q) k.1 k.2.1 k.2.2.1
  have unit (q : H3ModQ) (hq : q ∈ ball v r₀) :
      unitAxis q ∈ h3Tube (ball v r₀) r₀ r₀ := by
    have ee : (![q 0,q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
    refine ⟨one_ne_zero,?_,by simpa [unitAxis] using hr,by simpa [unitAxis] using hr,
      by simpa [unitAxis] using hr⟩
    change (![q 0,q 1] : H3ModQ) ∈ ball v r₀
    rwa [ee]
  have ev (μ) (hμ : μ ∈ E) : μ ∈ P :=
    (sa.2.2 _ (hY μ hμ v (mem_ball_self hr)).1.1).1
  refine ⟨E,ball w R,ball v r₀,R,R,r₀,r₀,⟨pE,mem_ball_self hr⟩,fun _ hμ => ev _ hμ,⟨oE,
    isOpen_ball,(convex_ball _ _).isPreconnected,isOpen_ball,(convex_ball _ _).isPreconnected,
    hR,hR,hr,hr,aF,aG,fun z mz => (hY _ mz.1 _ mz.2).1.2.2.2,
    fun z mz => hZ _ mz.1 _ mz.2,?_,fun _ mz => (hY _ mz.1 _ mz.2).1.1,
    fun _ mz => (hY _ mz.1 _ mz.2).1.2.1,fun _ mz => (rr _ mz.1 _ mz.2).1,?_,?_,sL,rL,inv,up,dn⟩,_t₀,_t₁,?_⟩
  · intro z hz
    exact scaleRead Φ z.1 z.2 (aF _ ⟨hz.1,unit z.2 hz.2⟩)
  · intro μ hμ q hq
    have k := hY μ hμ q hq
    exact ⟨k.2,(rd μ q _ k.1.1 k.1.2.1 k.1.2.2.1).2.2.1,
      (rr μ hμ q hq).2.2.2.2.2.1⟩
  · intro μ hμ
    have k := map μ hμ
    refine ⟨k.1,k.2.1,k.2.2.1,k.2.2.2,?_⟩
    intro q hq t ht
    exact compAxis (f := Φ μ) (q := q) (w := move μ q) (a := scale μ q)
      (rr μ hμ q hq).2.2.2.2.2.2.2.2 (k.2.2.1 _ (unit q hq)) t ht
  · intro μ hμ
    refine ⟨(_dom μ hμ).1,(_dom μ hμ).2.1,?_⟩
    intro z hz
    refine ⟨(oldSub _ (_dom μ hμ).2.2).1 (_legs μ hμ z hz).1.1,?_⟩
    have eo := (_legs μ hμ z hz).2.2
    exact (sb.1.pair.regular' μ (_dom μ hμ).2.1 _ eo (_t₁ ((map μ hμ).1 hz))).1.symm

end ProjectiveTwistorEinsteinGerms.Cards
end
