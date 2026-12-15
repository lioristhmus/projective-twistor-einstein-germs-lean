module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_original_edge_gauge_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_position_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_return_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_edge_v1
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

-- As for joint axis comparison, the identity vertices test the actual
-- operator between them. Their phase identity holds on the sector.
private lemma gauge6Constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma gauge6Local (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector id id := by
  intro U V _ _ _ ov cv _ sub
  exact ⟨fun _ _ h d z hz => h d z (sub hz), fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun m P hP => ⟨base.2.2.2.2.2.2.2.2.2.2.1 m U V P ov cv sub hP, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private lemma gauge6Lift (z : F1PhasePt) (hz : z ∈ f1ConicSector) :
    f1ContactSymplect id (fun _ => 1) z = z := by
  change z.2 0 ≠ 0 at hz
  exact Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;>
      simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hz])

private lemma gauge6Identity {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) (t : D) (w : F1PhasePt) (hw : w ∈ f1ConicSector) :
    H3LocalOperatorGermV5 t w w (fun _ => id) := by
  have o : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have c : f1IsConic f1ConicSector := fun _ h _ ht => mul_ne_zero ht h
  have loc := gauge6Local base
  have germ (p : D) (z : F1PhasePt) (hz : z ∈ f1ConicSector) :
      H3LocalOperatorGermV5 p z z (fun _ => id) := by
    refine ⟨univ,f1ConicSector,f1ConicSector,fun _ => id,fun _ => id,fun _ _ => 1,
      isOpen_univ,mem_univ _,o,c,Subset.rfl,o,c,Subset.rfl,hz,gauge6Lift z hz,
      ?_,?_,?_,?_⟩
    · intro _ _ x hx
      change f1ContactSymplect id (fun _ => 1) x ∈ f1ConicSector
      rwa [gauge6Lift x hx]
    · intro _ _ U V ou cu su ov cv sv h
      have map : MapsTo id V U := fun x hx => gauge6Lift x (sv hx) ▸ h hx
      obtain ⟨eq,one,add,smul,an,prod,adj⟩ := loc U V ou cu su ov cv sv map
      refine ⟨eq,one,add,smul,?_,prod,adj⟩
      intro m P hp
      refine ⟨(an m P hp).1,?_⟩
      intro x hx
      exact congrArg (f1Principal m P) (gauge6Lift x (sv hx)).symm
    · exact fun l => gauge6Constant isOpen_univ
        ((base.2.2.2.2.2.2.2.2.2.2.2.2.1 f1ConicSector o c).2.1 l)
    · intro μ _ q _
      refine ⟨univ,1,isOpen_univ,mem_univ _,Subset.rfl,one_pos,
        fun _ _ => analyticAt_snd,fun _ _ => analyticAt_snd,analyticOnNhd_const,
        one_ne_zero,?_,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩
      intro _ _ _ _ _
      simp [fderiv_id]
  exact germ t w hw

-- Joint family equality, including jets, as in the quantization rechoice.
private lemma gauge6Piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

private lemma gauge6Eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (gauge6Piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

private lemma gauge6Chart (pointed : T_9_12_pointed_return_windows_v1)
    (jets : T_h_5_finite_analytic_jets_v1)
    {L : Set D} {B G : Set F1PhasePt} {f : D → F1PhasePt → F1PhasePt}
    {φ : D → F1ZSym → F1ZSym} (a : h912ForwardEdgeV1 L B G f φ)
    (an : AnalyticOnNhd ℂ (fun u : D × F1PhasePt => f u.1 u.2) (L ×ˢ G)) :
    h912RechartedEdgeV1 L B B G G B (fun _ => id) f (fun _ => id) (fun _ => id)
      (fun _ => id) φ (fun _ => id) (fun _ => id) := by
  have i := (pointed.1 L G a.paramOpen a.tgtOpen a.tgtConic).fwd
  have j := (pointed.1 L B a.paramOpen a.srcOpen a.srcConic).fwd
  refine ⟨Subset.rfl,a,i,j,j,a,an,fun _ _ _ _ => rfl,a,a,?_,?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  · intro Δ X Y hd hs hx hxc hxu hy hyc hyv hm m R hR
    have ht := a.transport Δ X Y hd hs hx hxc hxu hy hyc hyv hm m R hR
    exact gauge6Eq jets ht ht (fun _ _ _ _ _ => rfl)

private lemma gauge6Restrict {L Ω : Set D} {B G S U : Set F1PhasePt}
    {f : D → F1PhasePt → F1PhasePt} {φ : D → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 Ω S U f φ)
    (ol : IsOpen L) (sl : L ⊆ Ω) (ob : IsOpen B) (cb : f1IsConic B) (sb : B ⊆ S)
    (og : IsOpen G) (cg : f1IsConic G) (sg : G ⊆ U) (mg : ∀ t ∈ L, MapsTo (f t) G B) :
    h912ForwardEdgeV1 L B G f φ := by
  refine ⟨ol,ob,cb,og,cg,a.cont.mono (Set.prod_mono sl sg),
    fun t ht z hz => a.homog t (sl ht) z (sg hz),mg,?_,?_⟩
  · intro t ht X Y ox cx sx oy cy sy
    exact a.sheaf t (sl ht) X Y ox cx (sx.trans sb) oy cy (sy.trans sg)
  · intro M X Y om sm ox cx sx oy cy sy
    exact a.transport M X Y om (sm.trans sl) ox cx (sx.trans sb) oy cy (sy.trans sg)

-- A germ records three position symbols. Applying the H.3 transport
-- theorem with identities on either side turns precisely this input into
-- hereditary family estimates for the given old edge.
private lemma gauge6Old [FiniteDimensional ℂ D]
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    {L Δ : Set D} {A B G : Set F1PhasePt} {f s : D → F1PhasePt → F1PhasePt}
    {φ back : D → F1ZSym → F1ZSym} (o : H3ConicPairV5 Δ A B f s φ back)
    (ol : IsOpen L) (sl : L ⊆ Δ) (og : IsOpen G) (cg : f1IsConic G)
    (sg : G ⊆ A) (mg : ∀ t ∈ L, MapsTo (f t) G B)
    (sec : G ⊆ f1ConicSector) (sec' : ∀ t ∈ L, MapsTo (f t) G f1ConicSector) :
    h912ForwardEdgeV1 L B G f φ := by
  refine ⟨ol,o.second,o.cone',og,cg,o.analytic.continuousOn.mono (Set.prod_mono sl sg),
    fun t ht q hq => o.scales t (sl ht) q (sg hq),mg,?_,?_⟩
  · intro t ht X Y ox cx sx oy cy sy
    exact o.localize t (sl ht) X Y ox cx sx oy cy (sy.trans sg)
  · have tr := transport (id : D → D) L B G f (fun _ => id) φ (fun _ => id)
      (fun _ _ => analyticAt_id) (fun t ht z hz iz =>
        ⟨z,f t z,gauge6Identity base t z (sec hz),
          (o.regular t (sl ht) z (sg hz) iz).2.1,gauge6Identity base t _ (sec' t ht hz)⟩)
    intro M X Y om sm ox cx sx oy cy sy map m P hP
    exact chain D M X Y m P (fun _ => id) φ (fun _ => id) oy cy
      (tr M om sm X Y m ox cx sx oy cy sy map) hP

/-- Shrink the given forward phase only once, then apply the H.4
operator square with identity charts. Its F.8 unit is unique on each
smaller window, independently of the original inverse representative. -/
theorem S_h_4_original_edge_gauge_v6_v1
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (pointed : T_9_12_pointed_return_windows_v1)
    (jets : T_h_5_finite_analytic_jets_v1)
    (gauge : T_9_12_gauged_edge_v1) : T_h_4_original_edge_gauge_v6 := by
  intro D _ _ _ Ω S U V W f g k j hS hU a Δ A B s φ back o
  have op := a.fwd.paramOpen.inter o.base
  have os := a.innerOpen.inter o.first
  have cs : f1IsConic (W ∩ A) :=
    fun z hz t ht => ⟨a.innerConic z hz.1 t ht,o.cone z hz.2 t ht⟩
  constructor
  · exact rect (Ω ∩ Δ) (W ∩ A) B f op os cs o.second o.cone'
      (o.analytic.continuousOn.mono (Set.prod_mono inter_subset_right inter_subset_right))
      (fun t ht z hz => o.scales t ht.2 z hz.2)
  intro L G ol sl og cg sg mg
  have l1 := sl.trans inter_subset_left
  have l2 := sl.trans inter_subset_right
  have g1 := sg.trans inter_subset_left
  have g2 := sg.trans inter_subset_right
  have gu := g1.trans a.innerSub
  have sec := gu.trans hU
  have mf : ∀ t ∈ L, MapsTo (f t) G S := fun t ht _ hz => a.fwd.maps t (l1 ht) (gu hz)
  have old := gauge6Old base transport chain o ol l2 og cg g2 mg sec
    (fun t ht _ hz => hS (mf t ht hz))
  have ob := o.second.inter a.fwd.srcOpen
  have cb : f1IsConic (B ∩ S) :=
    fun z hz t ht => ⟨o.cone' z hz.1 t ht,a.fwd.srcConic z hz.2 t ht⟩
  have mb : ∀ t ∈ L, MapsTo (f t) G (B ∩ S) :=
    fun t ht _ hz => ⟨mg t ht hz,mf t ht hz⟩
  refine ⟨gauge6Restrict old ol Subset.rfl ob cb inter_subset_left og cg Subset.rfl mb,
    gauge6Restrict a.fwd ol l1 ob cb inter_subset_right og cg gu mb,?_⟩
  have chart := gauge6Chart pointed jets old (o.analytic.mono (Set.prod_mono l2 g2))
  obtain ⟨P,hg,_,_,transfer⟩ :=
    (gauge chart a).2 L G ol Subset.rfl l1 og cg Subset.rfl g1 sec (fun _ _ _ _ => rfl)
  exact ⟨P,hg.symbol,hg.adjoint,hg.normalized,hg.left,hg.right,hg.inner,hg.unique,transfer⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
