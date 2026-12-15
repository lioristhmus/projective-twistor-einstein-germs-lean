module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_axis_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_quantized_paths_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_position_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_family_edge_v5
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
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


private lemma foldComp {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    AnalyticAt ℂ (fun u => g (f u)) x := hg.comp hf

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

private lemma axis {V : Set H3ModQ} {z t : ℝ} {v : H3ModQ}
    (hv : v ∈ V) (hz : 0 < z) (ht : 0 < t) :
    ((![0,v 0,v 1], ![1,0,0]) : F1PhasePt) ∈ h3Tube V z t := by
  have he : (![v 0,v 1] : H3ModQ) = v := by funext i; fin_cases i <;> rfl
  refine ⟨one_ne_zero,?_,by simpa using hz,by simpa using ht,by simpa using ht⟩
  change (![v 0,v 1] : H3ModQ) ∈ V
  rwa [he]

private lemma scaling (z : P9Pt) (u t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase z u = ((f1ContactToPhase z t).1, (u / t) • (f1ContactToPhase z t).2) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,
    ← mul_assoc,div_mul_cancel₀ _ ht]

private lemma constantSymbol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma identityLocal (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector id id := by
  intro U V _ _ _ ov cv _ sub
  exact ⟨fun _ _ h d z hz => h d z (sub hz), fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun m P hP => ⟨base.2.2.2.2.2.2.2.2.2.2.1 m U V P ov cv sub hP, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private lemma identityLift (z : F1PhasePt) (hz : z ∈ f1ConicSector) :
    f1ContactSymplect id (fun _ => 1) z = z := by
  change z.2 0 ≠ 0 at hz
  exact Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;>
      simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hz])

/-- The middle map is the actual identity on both symbols and phase.
Use the contact identity only on the sector where the projection is defined. -/
private lemma identityPair {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    H3ConicPairV5 (univ : Set D) f1ConicSector f1ConicSector
      (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id) := by
  have o : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have c : f1IsConic f1ConicSector := fun _ h _ ht => mul_ne_zero ht h
  have loc := identityLocal base
  have germ (p : D) (z : F1PhasePt) (hz : z ∈ f1ConicSector) :
      H3LocalOperatorGermV5 p z z (fun _ => id) := by
    refine ⟨univ,f1ConicSector,f1ConicSector,fun _ => id,fun _ => id,fun _ _ => 1,
      isOpen_univ,mem_univ _,o,c,Subset.rfl,o,c,Subset.rfl,hz,identityLift z hz,
      ?_,?_,?_,?_⟩
    · intro _ _ x hx
      change f1ContactSymplect id (fun _ => 1) x ∈ f1ConicSector
      rwa [identityLift x hx]
    · intro _ _ U V ou cu su ov cv sv h
      have map : MapsTo id V U := fun x hx => identityLift x (sv hx) ▸ h hx
      obtain ⟨eq,one,add,smul,an,prod,adj⟩ := loc U V ou cu su ov cv sv map
      refine ⟨eq,one,add,smul,?_,prod,adj⟩
      intro m P hp
      refine ⟨(an m P hp).1,?_⟩
      intro x hx
      exact congrArg (f1Principal m P) (identityLift x (sv hx)).symm
    · exact fun l => constantSymbol isOpen_univ
        ((base.2.2.2.2.2.2.2.2.2.2.2.2.1 f1ConicSector o c).2.1 l)
    · intro μ _ q _
      refine ⟨univ,1,isOpen_univ,mem_univ _,Subset.rfl,one_pos,
        fun _ _ => analyticAt_snd,fun _ _ => analyticAt_snd,analyticOnNhd_const,
        one_ne_zero,?_,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩
      intro _ _ _ _ _
      simp [fderiv_id]
  have d (z v : F1PhasePt) :
      ∑ j : Fin 3, z.2 j * (fderiv ℂ id z v).1 j =
        ∑ j : Fin 3, z.2 j * v.1 j := by simp [fderiv_id]
  exact ⟨isOpen_univ,o,o,c,c,fun _ _ => analyticAt_snd,fun _ _ => analyticAt_snd,
    fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
    fun p _ z hz _ => ⟨rfl,germ p z hz,d z⟩,fun p _ z hz _ => ⟨rfl,germ p z hz,d z⟩,
    fun _ _ => loc,fun _ _ => loc,fun _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩

/-- The common old contact coordinate determines the ratio of the two
nonzero momenta. In particular each phase belongs to both old windows. -/
private lemma sameAxis {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {i : ι} {a b : H3JointVertexV5 (D × MPt)}
    (ha : H3VertexRealizesV5 O i a) (hb : H3VertexRealizesV5 O i b)
    (p : D × MPt) (q : H3ModQ) (ma : p ∈ a.W) (mb : p ∈ b.W)
    (va : q ∈ a.V) (vb : q ∈ b.V) :
    let x := a.f p (unitAxis q)
    let y := b.f p (unitAxis q)
    let l := (b.r p x).2 0
    x ∈ f1ConicSector ∩ a.old ∧ x ∈ f1ConicSector ∩ b.old ∧
    y ∈ f1ConicSector ∩ b.old ∧ y ∈ f1ConicSector ∩ a.old ∧
    l ≠ 0 ∧ b.r p x = ((unitAxis q).1,l • (unitAxis q).2) := by
  intro x y l
  have ea := axis va ha.pos ha.slope
  have eb := axis vb hb.pos hb.slope
  have mx : x ∈ a.old := ha.maps p ma ea
  have my : y ∈ b.old := hb.maps p mb eb
  obtain ⟨_,u,hu,hx⟩ := ha.axis p ma q va 1 one_ne_zero
  obtain ⟨_,t,ht,hy⟩ := hb.axis p mb q vb 1 one_ne_zero
  have xs : x ∈ f1ConicSector := by unfold x unitAxis; rw [hx]; exact hu
  have ys : y ∈ f1ConicSector := by unfold y unitAxis; rw [hy]; exact ht
  have xy : x = (y.1,(u/t) • y.2) := by
    unfold x y unitAxis
    rw [hx,hy]
    exact scaling _ _ _ ht
  have yx : y = (x.1,(t/u) • x.2) := by
    unfold x y unitAxis
    rw [hx,hy]
    exact scaling _ _ _ hu
  have le : b.r p x = ((unitAxis q).1,(u/t) • (unitAxis q).2) := by
    rw [xy,hb.pair.scales' p mb y my _ (div_ne_zero hu ht)]
    have ey : b.r p y = unitAxis q := (hb.pair.regular p mb _ eb my).1
    rw [ey]
  have hl : l = u / t := by
    unfold l
    rw [le]
    exact mul_one _
  rw [hl]
  exact ⟨⟨xs,mx⟩,⟨xs,xy.symm ▸ hb.pair.cone' _ my _ (div_ne_zero hu ht)⟩,
    ⟨ys,my⟩,⟨ys,yx.symm ▸ ha.pair.cone' _ mx _ (div_ne_zero ht hu)⟩,
    div_ne_zero hu ht,le⟩

private lemma identityJacobian (q : H3ModQ) :
    (1 : ℂ) ^ 2 =
      (fderiv ℂ (fun w : H3ModQ => w 0) q ![1,0] *
       fderiv ℂ (fun w : H3ModQ => w 1) q ![0,1] -
       fderiv ℂ (fun w : H3ModQ => w 0) q ![0,1] *
       fderiv ℂ (fun w : H3ModQ => w 1) q ![1,0]) := by
  have ev (i : Fin 2) (w : H3ModQ) : fderiv ℂ (fun z : H3ModQ => z i) q w = w i :=
    congrArg (fun L : H3ModQ →L[ℂ] ℂ => L w)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt (x := q)).fderiv
  simp [ev]

/-- Factor the change of normalization through the identity operator
on the old chart. Transport the three local symbol families in both
directions before applying the moving module comparison theorem. -/
theorem S_h_3_joint_axis_comparison_v5_v1
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (paths : T_h_3_local_quantized_paths_v5)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (edge : T_h_3_local_family_edge_v5) :
    T_h_3_joint_axis_comparison_v5 := by
  intro D ι _ _ _ O i a b p q ha hb pa pb qa qb Φ ΦInv ψ ψInv lam
  obtain ⟨xa,xb,yb,ya,ln,le⟩ := sameAxis ha hb p q pa pb qa qb
  let Y := fun (_ : D × MPt) (v : H3ModQ) => v ∈ a.V ∧ v ∈ b.V
  have near : ∀ᶠ z : (D × MPt) × H3ModQ in 𝓝 (p,q), Y z.1 z.2 :=
    continuousAt_snd ((ha.angles.inter hb.angles).mem_nhds ⟨qa,qb⟩)
  obtain ⟨Ω,R,r,oΩ,pΩ,hR,hr,dom,subU,subS,legs,legs',ang,_,an,an',phase,loc,loc',inv,up,dn⟩ :=
    paths a b univ f1ConicSector f1ConicSector (fun _ => id) (fun _ => id)
      (fun _ => id) (fun _ => id) ha.pair hb.pair (identityPair base)
      p q q Y Y (fun _ => id) (lam p q) pa pb (mem_univ _)
      (axis qa ha.pos ha.slope) (axis qb hb.pos hb.slope)
      xa xb yb ya ln le continuousAt_snd rfl near near
  let U := h3Tube (ball q r) r r
  let S := h3Tube (ball q R) R R
  have ann : AnalyticOnNhd ℂ (fun x : (D × MPt) × H3ModQ => lam x.1 x.2)
      (Ω ×ˢ ball q r) :=
    fun x hx => scaleRead Φ x.1 x.2 (an _ ⟨hx.1,axis hx.2 hr hr⟩)
  have readAxis (μ) (hμ : μ ∈ Ω) (v) (hv : v ∈ ball q r) :
      v ∈ ball q R ∧ lam μ v ≠ 0 ∧
      Φ μ (unitAxis v) = ((unitAxis v).1,lam μ v • (unitAxis v).2) := by
    obtain ⟨⟨va,vb⟩,sub⟩ := ang μ hμ v hv
    exact ⟨sub,(sameAxis ha hb μ v (dom μ hμ).1 (dom μ hμ).2.1 va vb).2.2.2.2⟩
  have hPhase : ∀ μ ∈ Ω,
      MapsTo (Φ μ) U S ∧ (∀ z ∈ U, ΦInv μ (Φ μ z) = z) ∧
      (∀ z ∈ U, ∀ c : ℂ, c ≠ 0 → Φ μ (z.1,c • z.2) = ((Φ μ z).1,c • (Φ μ z).2)) ∧
      (∀ z ∈ U, ∀ v : F1PhasePt, ∑ j : Fin 3, (Φ μ z).2 j * (fderiv ℂ (Φ μ) z v).1 j =
        ∑ j : Fin 3, z.2 j * v.1 j) ∧
      (∀ v ∈ ball q r, ∀ t : ℂ, t ≠ 0 →
        Φ μ (![0,v 0,v 1], ![t,0,0]) = (![0,v 0,v 1], ![lam μ v * t,0,0])) := by
    intro μ hμ
    obtain ⟨map,rev,sc,liou⟩ := phase μ hμ
    refine ⟨map,rev,sc,liou,?_⟩
    intro v hv
    exact compAxis (f := Φ μ) (q := v) (w := v) (a := lam μ v)
      (readAxis μ hμ v hv).2.2 (sc _ (axis hv hr hr))
  have proj : AnalyticOnNhd ℂ (Prod.fst : D × MPt → D) Ω := fun _ _ => analyticAt_fst
  have fwd := transport Prod.fst Ω S U Φ b.down (fun _ => id) a.up proj up
  have rev := transport Prod.fst Ω U S ΦInv a.down (fun _ => id) b.up proj dn
  have hf : ∀ B, IsOpen B → B ⊆ Ω → ∀ (X W : Set F1PhasePt) (m : ℤ) (P : D × MPt → F1ZSym),
      IsOpen X → f1IsConic X → X ⊆ S → IsOpen W → f1IsConic W → W ⊆ U →
      (∀ μ ∈ B, MapsTo (Φ μ) W X) →
      h2FamilyIsAnalytic m B X P → h2FamilyIsAnalytic m B W (fun μ => ψ μ (P μ)) :=
    fun B ob sb X W m P ox cx sx ow cw sw map =>
      chain (D × MPt) B X W m P b.down (fun _ => id) a.up ow cw
        (fwd B ob sb X W m ox cx sx ow cw sw map)
  have hi : ∀ B, IsOpen B → B ⊆ Ω → ∀ (X W : Set F1PhasePt) (m : ℤ) (P : D × MPt → F1ZSym),
      IsOpen X → f1IsConic X → X ⊆ S → IsOpen W → f1IsConic W → W ⊆ U →
      (∀ μ ∈ B, MapsTo (ΦInv μ) X W) →
      h2FamilyIsAnalytic m B W P → h2FamilyIsAnalytic m B X (fun μ => ψInv μ (P μ)) :=
    fun B ob sb X W m P ox cx sx ow cw sw map =>
      chain (D × MPt) B W X m P a.down (fun _ => id) b.up ox cx
        (rev B ob sb W X m ow cw sw ox cx sx map)
  have modules := edge (D × MPt) Ω p (ball q R) (ball q r) q R R r r Φ ΦInv
    (fun _ => id) (fun _ => id) lam (fun _ _ => 1) ψ ψInv oΩ pΩ
    isOpen_ball (convex_ball _ _).isPreconnected isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self hr) hR hR hr hr an an' (fun _ _ => analyticAt_snd)
    (fun _ _ => analyticAt_snd) ann analyticOnNhd_const
    (fun μ hμ v hv => ⟨(readAxis μ hμ v hv).1,rfl,(readAxis μ hμ v hv).2.1,
      one_ne_zero,identityJacobian v⟩) hPhase loc loc' inv hf hi
  refine ⟨Ω,R,r,oΩ,pΩ,hR,hr,fun _ h => ⟨(dom _ h).1,(dom _ h).2.1⟩,subU,subS,
    ?_,?_,an,an',ann,fun μ hμ v hv => ⟨(readAxis μ hμ v hv).1,(readAxis μ hμ v hv).2.1⟩,
    hPhase,loc,loc',inv,hf,hi,?_⟩
  · intro μ hμ z hz
    exact (hb.pair.regular' μ (dom μ hμ).2.1 _ (legs μ hμ z hz).2.2
      (subS ((hPhase μ hμ).1 hz))).1.symm
  · intro μ hμ z hz hret
    exact (ha.pair.regular' μ (dom μ hμ).1 _ (legs' μ hμ z hz).2.2 (subU hret)).1.symm
  · obtain ⟨A,T,V,N,Z,Θ,s,t,ρ,τ,σ,
      a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,
      a20,a21,a22,a23,a24,a25,a26,hw,hm,hfwd,hrev⟩ := modules
    exact ⟨A,T,V,N,Z,Θ,s,t,ρ,τ,σ,
      a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,
      a20,a21,a22,a23,a24,a25,a26,fun μ hμ =>
        ⟨(hw μ hμ).1,(hw μ hμ).2.2⟩,hm,hfwd,hrev⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
