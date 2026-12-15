module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_standard_action_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private lemma tubeOpen {V : Set H3ModQ} (hV : IsOpen V) (z t : ℝ) :
    IsOpen (h3Tube V z t) := by
  have h1 : IsOpen {p : F1PhasePt | p.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {p : F1PhasePt | h3BaseQ p ∈ V} :=
    hV.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {p : F1PhasePt | ‖p.1 0‖ < z} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hr (a : Fin 3) : IsOpen {p : F1PhasePt | p.2 0 ≠ 0 ∧ ‖p.2 a / p.2 0‖ < t} :=
    ((((continuous_apply a).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V z t = ({p | p.2 0 ≠ 0} ∩ {p | h3BaseQ p ∈ V}) ∩
      ({p | ‖p.1 0‖ < z} ∩ ({p | p.2 0 ≠ 0 ∧ ‖p.2 1 / p.2 0‖ < t} ∩
        {p | p.2 0 ≠ 0 ∧ ‖p.2 2 / p.2 0‖ < t})) := by
    ext p; simp [h3Tube]; tauto
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter ((hr 1).inter (hr 2)))

private lemma tubeConic (V : Set H3ModQ) (z t : ℝ) : f1IsConic (h3Tube V z t) :=
  fun _ hp c hc =>
    ⟨mul_ne_zero hc hp.1, hp.2.1, hp.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.2⟩


private lemma openConePull {A B : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (oA : IsOpen A) (cA : f1IsConic A) (cf : ContinuousOn f A)
    (sc : ∀ z ∈ A, ∀ c : ℂ, c ≠ 0 → f (z.1,c • z.2) = ((f z).1,c • (f z).2))
    (oB : IsOpen B) (cB : f1IsConic B) :
    IsOpen (A ∩ f ⁻¹' B) ∧ f1IsConic (A ∩ f ⁻¹' B) := by
  refine ⟨cf.isOpen_inter_preimage oA oB, ?_⟩
  intro z hz c hc
  refine ⟨cA z hz.1 c hc, ?_⟩
  change f (z.1, c • z.2) ∈ B
  rw [sc z hz.1 c hc]
  exact cB _ hz.2 c hc

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]


private lemma oldAction (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    {A X : Set F1PhasePt} {V : Set H3ModQ} {z t : ℝ} {W : Set ((ℂ × ℂ) × ℂ)}
    {Ui Uk : Set F1PhasePt} {φ L M N : F1ZSym → F1ZSym}
    {a b c u : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)} {τ : OpModSec → OpModSec}
    (hV : IsOpen V) (hz : 0 < z) (ht : 0 < t)
    (hi : Ui = h3Tube V z t)
    (p : f1IsLocalOpMap X A φ u) (l : f1IsLocalOpMap A Ui L a)
    (s : f1IsLocalOpMap X Uk M b) (r : f1IsLocalOpMap Uk X N c)
    (hs : ∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (N (M Q)) Q)
    (tr : h4IsOpModSemiOn Uk W (h1SymbolCone V) h4GermStdModAct h4GermStdModAct
      (fun P => L (φ (N P))) τ) :
    h4IsOpModSemiOn X W (h1SymbolCone V)
      (fun P => h4GermStdModAct (M P)) (fun P => h4GermStdModAct (L P)) φ τ := by
  subst Ui
  obtain ⟨cong,add,smul,an,act⟩ := tr
  refine ⟨cong,add,smul,an,?_⟩
  intro m d P v hP hv
  have ms := (s.2.2.2.2.1 m P hP).1
  have ns := (r.2.2.2.2.1 m _ ms).1
  have img := (l.2.2.2.2.1 m _ (p.2.2.2.2.1 m P hP).1).1
  have img' := (l.2.2.2.2.1 m _ (p.2.2.2.2.1 m _ ns).1).1
  have eq := l.1 _ _ (p.1 _ _ (hs m P hP))
  have he := (base.2.2.1 _ _ img.2.1 img.2.2.1
    (coneOpen hV) (coneStable V) (coneLift hz ht)).1 m d _ _ _ _ img' img
    (an d v hv) (an d v hv) eq (fun _ _ _ => rfl)
  exact fun k q hq => (act m d _ v ms hv k q hq).trans (he k q hq)

private theorem h3pos_hom (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) (t : ℂ) (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) =
      ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hp : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i
    fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hp]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hp, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem h3pos_cont {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ)
    (p : F) (q : F1PhasePt) (hq : q ∈ f1ConicSector)
    (hΦ : AnalyticAt ℂ (fun z : F × P9Pt => Φ z.1 z.2) (p, f1PhaseToContact q))
    (hc : AnalyticAt ℂ (fun z : F × P9Pt => c z.1 z.2) (p, f1PhaseToContact q))
    (hn : c p (f1PhaseToContact q) ≠ 0) :
    ContinuousAt (fun z : F × F1PhasePt => f1ContactSymplect (Φ z.1) (c z.1) z.2) (p, q) := by
  have hpc : ContinuousAt f1PhaseToContact q := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_fst).continuousAt
    · exact ((continuous_apply 1).comp continuous_fst).continuousAt
    · exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hq
    · exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hq
    · exact ((continuous_apply 2).comp continuous_fst).continuousAt
  have hg : ContinuousAt (fun z : F × F1PhasePt => (z.1, f1PhaseToContact z.2)) (p,q) :=
    continuousAt_fst.prodMk (hpc.comp (f := fun z : F × F1PhasePt => z.2) (x := (p,q)) continuousAt_snd)
  have ht : Continuous (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) :=
    Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
      (continuous_pi fun i => by fin_cases i <;> fun_prop)
  exact ht.continuousAt.comp ((hΦ.continuousAt.comp_of_eq hg rfl).prodMk
    (((hc.continuousAt.comp_of_eq hg rfl).inv₀ hn).mul
      ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).continuousAt))

private theorem h3pos_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {A : Set E} {U W : Set F1PhasePt} {Q : E → F1ZSym}
    (ho : IsOpen W) (hc : f1IsConic W) (hs : W ⊆ U)
    (h : h2FamilyIsAnalytic m A U Q) : h2FamilyIsAnalytic m A W Q :=
  ⟨⟨h.1.1, ho, hc, fun p hp d hd q hq => h.1.2.2.2.1 p hp d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono Subset.rfl hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p hp q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc hS hKc (hK.trans hs)⟩

private theorem oneStep
    (coord : T_9_12_coordinate_to_family_transport_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (σ : E → F) (K : F → F1ZSym → F1ZSym)
      (B : Set E) (U V : Set F1PhasePt) (p : E) (q q' : F1PhasePt),
      IsOpen B → p ∈ B → AnalyticOnNhd ℂ σ B →
      IsOpen U → f1IsConic U → q' ∈ U →
      IsOpen V → f1IsConic V → q ∈ V →
      H3LocalOperatorGermV5 (σ p) q q' K →
      ∃ (C : Set E) (W : Set F1PhasePt),
        IsOpen C ∧ p ∈ C ∧ C ⊆ B ∧ IsOpen W ∧ f1IsConic W ∧ q ∈ W ∧ W ⊆ V ∧
        ∀ A, IsOpen A → A ⊆ C → ∀ m Q, h2FamilyIsAnalytic m A U Q →
          h2FamilyIsAnalytic m A W (fun s => K (σ s) (Q s)) := by
    intro F _ _ σ K B U V p q q' hB hp hσ hU hUc hq' hV hVc hq H
    obtain ⟨Δ, S, T, Φ, Ψ, c, hΔ, hpΔ, hS, hSc, hSs, hT, hTc, hTs, hqT,
      heq, hmap, hsheaf, hcoord, hcontact⟩ := H
    let f := fun ν => f1ContactSymplect (Φ ν) (c ν)
    change f (σ p) q = q' at heq
    have hf : ContinuousOn (fun z : F × F1PhasePt => f z.1 z.2) (Δ ×ˢ T) := by
      intro z hz
      obtain ⟨G, r, _, hg, _, hr, hΦ, _, hc, hn, _⟩ := hcontact z.1 hz.1 z.2 hz.2
      exact (h3pos_cont Φ c z.1 z.2 (hTs hz.2)
        (hΦ _ ⟨hg, Metric.mem_ball_self hr⟩) (hc _ ⟨hg, Metric.mem_ball_self hr⟩)
        hn).continuousWithinAt
    let B₀ := B ∩ σ ⁻¹' Δ
    have hB₀ : IsOpen B₀ := hσ.continuousOn.isOpen_inter_preimage hB hΔ
    have hσ₀ : AnalyticOnNhd ℂ σ B₀ := hσ.mono inter_subset_left
    have hf₀ : ContinuousOn (fun z : E × F1PhasePt => f (σ z.1) z.2) (B₀ ×ˢ (V ∩ T)) :=
      hf.comp (f := fun z : E × F1PhasePt => (σ z.1, z.2))
        ((hσ₀.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd)
        (fun _ h => ⟨h.1.2, h.2.2⟩)
    have hX : IsOpen (U ∩ S) := hU.inter hS
    have hXc : f1IsConic (U ∩ S) :=
      fun z hz t ht => ⟨hUc z hz.1 t ht, hSc z hz.2 t ht⟩
    obtain ⟨C,W,hC,hpC,hCB,hW,hWc,hqW,hWV,hCW⟩ :=
      rect B₀ (V ∩ T) (U ∩ S) (fun s => f (σ s)) hB₀ (hV.inter hT)
        (fun z hz t ht => ⟨hVc z hz.1 t ht, hTc z hz.2 t ht⟩) hX hXc hf₀
        (fun _ _ z _ => h3pos_hom _ _ z) p ⟨hp,hpΔ⟩ q ⟨hq,hqT⟩
        ⟨heq.symm ▸ hq', hmap _ hpΔ hqT⟩
    refine ⟨C,W,hC,hpC,hCB.trans inter_subset_left,hW,hWc,hqW,
      hWV.trans inter_subset_left, ?_⟩
    intro A hA hAC m Q hQ
    -- The coordinate comparison is stated in the passive model
    -- (Fin n → ℂ) × ℂ. Project from it and use its zero section at the end.
    let n := Module.finrank ℂ E
    let e : E ≃L[ℂ] (Fin n → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
    let b := fun t : H1PassiveParameterV1 n => e.symm t.1
    let j := fun u : E => ((e u, (0 : ℂ)) : H1PassiveParameterV1 n)
    have hb : AnalyticOnNhd ℂ b Set.univ := fun _ _ =>
      (e.symm.analyticAt _).comp analyticAt_fst
    have hj : AnalyticOnNhd ℂ j A := fun u _ => (e.analyticAt u).prod analyticAt_const
    have hbj (u : E) : b (j u) = u := e.symm_apply_apply u
    let A' := b ⁻¹' A
    have hA' : IsOpen A' := hA.preimage (e.symm.continuous.comp continuous_fst)
    have hm : MapsTo j A A' := fun u hu => show b (j u) ∈ A by rwa [hbj]
    let a := fun t => σ (b t)
    have ha : AnalyticOnNhd ℂ a A' := fun t ht =>
      (hσ₀ _ (hCB (hAC ht))).comp (hb t (mem_univ t))
    have ham : MapsTo a A' Δ := fun _ ht => (hCB (hAC ht)).2
    have hEdge : h912ForwardEdgeV1 A' S T (fun t => f (a t)) (fun t => K (a t)) := by
      refine coord.2.1 A' S T (fun t => Φ (a t)) (fun t => Ψ (a t))
        (fun t => c (a t)) (fun t => K (a t)) hA' hS hSc hSs hT hTc hTs ?_ ?_
        (fun _ _ z _ => h3pos_hom _ _ z) (fun _ ht => hmap _ (ham ht))
        (fun _ ht => hsheaf _ (ham ht)) (fun l => coord.1 a A' Δ T 0
          (fun ν => K ν (f1ZCoordY l)) hA' ha ham (hcoord l))
      · intro t ht z hz
        obtain ⟨G, r, hG, hg, _, hr, hΦ, hΨ, hc, hn, hform, hl, hr'⟩ :=
          hcontact (a t) (ham ht) z hz
        let g := fun x : H1PassiveParameterV1 n × P9Pt => (a x.1, x.2)
        have hg' (x : H1PassiveParameterV1 n × P9Pt) (hx : x.1 ∈ A') :
            AnalyticAt ℂ g x := ((ha x.1 hx).comp analyticAt_fst).prod analyticAt_snd
        exact ⟨A' ∩ a ⁻¹' G, r, ha.continuousOn.isOpen_inter_preimage hA' hG,
          ⟨ht,hg⟩, inter_subset_left, hr,
          fun x hx => (hΦ (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (hg' x hx.1.1),
          fun x hx => (hΨ (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (hg' x hx.1.1),
          fun x hx => (hc (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (hg' x hx.1.1), hn,
          fun u hu => hform (a u) hu.2,
          (hg' (t,f1PhaseToContact z) ht).continuousAt.tendsto.eventually hl,
          (hg' (t,Φ (a t) (f1PhaseToContact z)) ht).continuousAt.tendsto.eventually hr'⟩
      · exact hf.comp (f := fun z : H1PassiveParameterV1 n × F1PhasePt => (a z.1, z.2))
          ((ha.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd)
          (fun _ h => ⟨ham h.1,h.2⟩)
    have hQ' := coord.1 b A' A (U ∩ S) m Q hA' (hb.mono (subset_univ _))
      (fun _ ht => ht) (h3pos_restrict hX hXc inter_subset_left hQ)
    have hK := hEdge.transport A' (U ∩ S) W hA' Subset.rfl hX hXc inter_subset_right
      hW hWc (hWV.trans inter_subset_right) (fun t ht => hCW (b t) (hAC ht)) m _ hQ'
    have hz := coord.1 j A A' W m (fun t => K (a t) (Q (b t))) hA hj hm hK
    simp only [a, hbj] at hz
    exact hz

/-- The image of the particular sub-tube is the inverse image of that
tube inside the old parent. This identity also supplies the two maps
needed for cancellation on this very pair. -/
private lemma phase_image {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {i : ι} {a : H3JointVertexV5 (D × MPt)}
    (h : H3VertexRealizesV5 O i a) {p : D × MPt} (hp : p ∈ a.W)
    {U : Set F1PhasePt} (o : IsOpen U) (c : f1IsConic U) (s : U ⊆ h3Tube a.V a.z a.θ) :
    let A := a.f p '' U
    IsOpen A ∧ f1IsConic A ∧ A ⊆ a.old ∧ MapsTo (a.r p) A U ∧
    f1IsLocalOpMap A U (a.up p) (fun f q => f (a.f p q)) ∧
    f1IsLocalOpMap U A (a.down p) (fun f q => f (a.r p q)) ∧
    ∀ m Q, f1ZIsAnalytic m A Q → f1ZEqOn A (a.down p (a.up p Q)) Q := by
  let A := a.f p '' U
  have f : MapsTo (a.f p) U a.old := fun _ hz => h.maps p hp (s hz)
  have back : MapsTo (a.r p) A U := by
    rintro _ ⟨z,hz,rfl⟩
    rw [(h.pair.regular p hp _ (s hz) (f hz)).1]
    exact hz
  have sub : A ⊆ a.old := f.image_subset
  have eq : A = a.old ∩ a.r p ⁻¹' U := by
    refine Subset.antisymm (fun _ hz => ⟨sub hz,back hz⟩) ?_
    intro y hy
    exact ⟨a.r p y,hy.2,(h.pair.regular' p hp y hy.1 (s hy.2)).1⟩
  have an : AnalyticOnNhd ℂ (a.r p) a.old := fun y hy =>
    (h.pair.analytic' (p,y) ⟨hp,hy⟩).comp (f := fun z : F1PhasePt => (p,z))
      (analyticAt_const.prod analyticAt_id)
  have op : IsOpen A ∧ f1IsConic A := by
    rw [eq]
    exact openConePull h.pair.second h.pair.cone' an.continuousOn (h.pair.scales' p hp) o c
  have fw : MapsTo (a.f p) U A := fun _ hx => mem_image_of_mem _ hx
  exact ⟨op.1,op.2,sub,back,h.pair.localize p hp A U op.1 op.2 sub o c s fw,
    h.pair.localize' p hp U A o c s op.1 op.2 sub back,
    (h.pair.cancel p hp A U op.1 op.2 sub o c s fw back).1⟩

/-- Patch one local chart using the physical image of each point. -/
private lemma joint_up
    (coord : T_9_12_coordinate_to_family_transport_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (patch : T_h_3_algebroid_atlas_analytic_v5)
    {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {O : D → IndependentOperatorTuple ι} {i : ι} {a : H3JointVertexV5 (D × MPt)}
    (h : H3VertexRealizesV5 O i a) {B : Set (D × MPt)} {U X : Set F1PhasePt}
    (o : IsOpen U) (c : f1IsConic U) (s : U ⊆ h3Tube a.V a.z a.θ)
    (ox : IsOpen X) (cx : f1IsConic X) (sx : X ⊆ a.old)
    (ob : IsOpen B) (sb : B ⊆ a.W) (f : ∀ p ∈ B, MapsTo (a.f p) U X)
    (m : ℤ) (P : (D × MPt) → F1ZSym) (hP : h2FamilyIsAnalytic m B X P) :
    h2FamilyIsAnalytic m B U (fun p => a.up p (P p)) := by
  refine patch _ B X U m P (fun _ => id) (fun _ => id) a.up o c ?_ hP
  intro p hp z hz
  obtain ⟨C,W,hC,hpC,hCB,_,_,hqW,hWV,hRX⟩ :=
    oneStep coord rect id a.up B X U p z (a.f p z) ob hp (fun _ _ => analyticAt_id)
      ox cx (f p hp hz) o c hz (h.pair.regular p (sb hp) z (s hz) (sx (f p hp hz))).2.1
  exact ⟨C,X,X,W,hC,hpC,hCB,hqW,hWV,fun _ hq => hq,fun _ hq => hq,hRX C hC Subset.rfl m⟩

/-- Transport the complete local algebra laws by the actual chart
homomorphism. Read the moving symbols before applying the standard
joint action. On a physical edge cancel the source chart on its image. -/
theorem S_h_3_origin_action_v6_v1
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (model : T_f_1_local_model_v1)
    (coord : T_9_12_coordinate_to_family_transport_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (patch : T_h_3_algebroid_atlas_analytic_v5)
    (joint : T_9_12_joint_standard_action_v1) :
    T_h_3_origin_action_v6 := by
  intro D ι _ _ _ O i a ha
  constructor
  · intro V z t X U W act ov pz pt sub ox cx sx
    have ou := tubeOpen ov z t
    have cu := tubeConic V z t
    constructor
    · intro p hp maps
      obtain ⟨cong,one,add,smul,an,mul,_⟩ :=
        ha.pair.localize p hp X U ox cx sx ou cu sub maps
      obtain ⟨eq,regular,unit,prod,plus,scal,vplus,vscal,read⟩ :=
        base.2.2.1 U W ou cu (coneOpen ov) (coneStable V) (coneLift pz pt)
      obtain ⟨_,_,_,_,_,_,_,_,_,_,clos,_⟩ := model
      obtain ⟨_,h1,_,hadd,hsmul,_,_,hmul,_⟩ := clos
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro m d P Q v w hP hQ hv hw e he
        exact eq m d _ _ _ _ (an _ _ hP).1 (an _ _ hQ).1 hv hw (cong _ _ e) he
      · intro m d P v hP hv
        exact regular m d _ _ (an _ _ hP).1 hv
      · intro d v hv k q hq
        exact (eq 0 d _ _ _ _ (an _ _ (h1 X ox cx)).1 (h1 U ou cu) hv hv
          one (fun _ _ _ => rfl) k q hq).trans (unit d v hv k q hq)
      · intro m n d P Q v hP hQ hv k q hq
        have l := (an _ _ hP).1
        have r := (an _ _ hQ).1
        exact (eq (m+n) d _ _ _ _ (an _ _ (hmul X m n _ _ hP hQ)).1
          (hmul U m n _ _ l r) hv hv (mul _ _ _ _ hP hQ) (fun _ _ _ => rfl) k q hq).trans
          (prod m n d _ _ v l r hv k q hq)
      · intro m d P Q v hP hQ hv k q hq
        have l := (an _ _ hP).1
        have r := (an _ _ hQ).1
        exact (eq m d _ _ _ _ (an _ _ (hadd X m _ _ hP hQ)).1
          (hadd U m _ _ l r) hv hv (add _ _) (fun _ _ _ => rfl) k q hq).trans
          (plus m d _ _ v l r hv k q hq)
      · intro m d b P v hP hv k q hq
        have l := (an _ _ hP).1
        exact (eq m d _ _ _ _ (an _ _ (hsmul X m b _ hP)).1
          (hsmul U m b _ l) hv hv (smul _ _) (fun _ _ _ => rfl) k q hq).trans
          (scal m d b _ v l hv k q hq)
      · intro m d P v w hP hv hw
        exact vplus m d _ _ _ (an _ _ hP).1 hv hw
      · intro m d b P v hP hv
        exact vscal m d b _ _ (an _ _ hP).1 hv
      · intro P v hP hv q hq
        exact (read _ v (an _ _ hP).1 hv q hq).trans
          (congrArg (fun c => c * opModPrincipal 0 v q.1 q.2)
            ((an _ _ hP).2 _ (coneLift pz pt q hq)))
    · intro B ob sb f m d P v hP hv
      have lift := joint_up coord rect patch ha ou cu sub ox cx sx ob sb f m P hP
      exact ⟨lift,(joint B V z t m d (fun p => a.up p (P p)) v ov pz pt lift hv).2.2.1⟩
  · intro D' κ _ _ O' j b hb p hp q hq Vi Vj zi ti zj tj Y Z Ξ φ T Ui Uj
      oi pzi pti si oj pzj ptj sj fi fj g loc tr
    obtain ⟨oa,ca,sa,_,la,_⟩ := phase_image ha hp (tubeOpen oi zi ti) (tubeConic Vi zi ti) si
    obtain ⟨ox,cx,sx,_,lb,rb,cancel⟩ :=
      phase_image hb hq (tubeOpen oj zj tj) (tubeConic Vj zj tj) sj
    have ψ := loc _ _ ox cx fj.image_subset oa ca fi.image_subset g
    exact ⟨oa,ca,sa,ox,cx,sx,g,ψ,oldAction base oi pzi pti rfl ψ la lb rb cancel tr⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
