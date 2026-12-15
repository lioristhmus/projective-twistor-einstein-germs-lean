module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_aperture_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_native_semi_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_action_principal_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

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

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem chosen_small_tube {D : Set F1PhasePt} {V : Set H3ModQ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) {q : H3ModQ}
    (hVq : q ∈ V) (hq : h1ChosenStraighteningAxisV1 q 1 ∈ D) :
    ∃ r > 0, Metric.ball q r ⊆ V ∧ h3Tube (Metric.ball q r) r r ⊆ D := by
  obtain ⟨rD, hrD, hD⟩ := Metric.isOpen_iff.mp hDo _ hq
  obtain ⟨rV, hrV, hV⟩ := Metric.isOpen_iff.mp hVo _ hVq
  let r := min rD rV
  have hr : 0 < r := lt_min hrD hrV
  refine ⟨r, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hV, ?_⟩
  intro p hp
  have hdist : dist (p.1, (p.2 0)⁻¹ • p.2) (h1ChosenStraighteningAxisV1 q 1) < rD := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simpa [h1ChosenStraighteningAxisV1] using hp.2.2.1.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 0).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 1).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simp [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.1, hrD]
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.1.trans_le (min_le_left _ _)
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.2.trans_le (min_le_left _ _)
  have hnorm := hD hdist
  have hscaled := hDc _ hnorm (p.2 0) hp.1
  change (p.1, p.2 0 • ((p.2 0)⁻¹ • p.2)) ∈ D at hscaled
  rwa [smul_smul, mul_inv_cancel₀ hp.1, one_smul] at hscaled

private theorem monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩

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

variable {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {O : D → IndependentOperatorTuple ι} {Z : D → IndependentOperatorTuple κ}
  {i : ι} {j : κ} {a b : H3JointVertexV5 (D × MPt)} {μ : D × MPt}

private lemma in_tube {u : H3ModQ} {t : ℂ} {A : Set H3ModQ} {r s : ℝ}
    (h : h1ChosenStraighteningAxisV1 u t ∈ h3Tube A r s) : u ∈ A := by
  have hh : (![u 0,u 1] : H3ModQ) = u := funext fun i => by fin_cases i <;> rfl
  have he : (![u 0,u 1] : H3ModQ) ∈ A := h.2.1
  exact hh ▸ he

private lemma within (va : H3VertexRealizesV5 O i a) (pa : μ ∈ a.W)
    {X : Set F1PhasePt} (o : IsOpen X) (c : f1IsConic X)
    {A : Set H3ModQ} {q : H3ModQ} {r t : ℝ} (oA : IsOpen A) (hq : q ∈ A)
    (hr : 0 < r) (ht : 0 < t) (sub : h3Tube A r t ⊆ h3Tube a.V a.z a.θ)
    (h : a.f μ (h1ChosenStraighteningAxisV1 q 1) ∈ X) :
    ∃ V z, IsOpen V ∧ q ∈ V ∧ V ⊆ A ∧ 0 < z ∧ z ≤ r ∧ z ≤ t ∧
      a.f μ '' h3Tube V z z ⊆ X := by
  have cf : AnalyticOnNhd ℂ (a.f μ) (h3Tube a.V a.z a.θ) := fun y hy =>
    (va.pair.analytic (μ,y) ⟨pa,hy⟩).comp (f := fun z : F1PhasePt => (μ,z))
      (analyticAt_const.prod analyticAt_id)
  obtain ⟨op,co⟩ := openConePull (tubeOpen oA r t) (tubeConic A r t)
    (cf.continuousOn.mono sub) (fun p hp => va.pair.scales μ pa p (sub hp)) o c
  obtain ⟨s,hs,sA,bh⟩ := chosen_small_tube op co oA hq
    ⟨(chosen_axis_mem hq hr ht one_ne_zero).1,h⟩
  let z := min s (min r t)
  exact ⟨ball q s,z,isOpen_ball,mem_ball_self hs,sA,lt_min hs (lt_min hr ht),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
    image_subset_iff.mpr fun _ hp =>
      (bh (monoTube Subset.rfl (min_le_left _ _) (min_le_left _ _) hp)).2⟩

private lemma edgeSub (va : H3VertexRealizesV5 O i a) (vb : H3VertexRealizesV5 Z j b)
    (pa : μ ∈ a.W) (pb : μ ∈ b.W) {X : Set F1PhasePt} {Ξ : F1PhasePt → F1PhasePt}
    (o : IsOpen X) (c : f1IsConic X) (f : ContinuousOn Ξ X)
    (sc : ∀ x ∈ X, ∀ t : ℂ, t ≠ 0 → Ξ (x.1,t • x.2) = ((Ξ x).1,t • (Ξ x).2))
    {A B : Set H3ModQ} {r t s d : ℝ} {q : H3ModQ} {χ : H3ModQ → H3ModQ}
    (oA : IsOpen A) (oB : IsOpen B) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) (hd : 0 < d)
    (sa : h3Tube A r t ⊆ h3Tube a.V a.z a.θ) (sb : h3Tube B s d ⊆ h3Tube b.V b.z b.θ)
    (hq : q ∈ A) (hw : χ q ∈ B)
    (hz : a.f μ (h1ChosenStraighteningAxisV1 q 1) ∈ X)
    (hy : Ξ (a.f μ (h1ChosenStraighteningAxisV1 q 1)) ∈ b.old)
    (ax : ∀ u ∈ A, ∃ l : ℂ, l ≠ 0 ∧ b.r μ (Ξ (a.f μ (h1ChosenStraighteningAxisV1 u 1))) =
      h1ChosenStraighteningAxisV1 (χ u) l) :
    ∃ V z, IsOpen V ∧ q ∈ V ∧ V ⊆ A ∧ 0 < z ∧ z ≤ r ∧ z ≤ t ∧
      a.f μ '' h3Tube V z z ⊆ X ∧ MapsTo χ V B ∧
      MapsTo (fun x => b.r μ (Ξ (a.f μ x))) (h3Tube V z z) (h3Tube B s d) := by
  obtain ⟨oW,cW,_,back,_⟩ := phase_image vb pb (tubeOpen oB s d) (tubeConic B s d) sb
  obtain ⟨oP,cP⟩ := openConePull o c f sc oW cW
  obtain ⟨l,hl,eq⟩ := ax q hq
  have hp : Ξ (a.f μ (h1ChosenStraighteningAxisV1 q 1)) ∈ b.f μ '' h3Tube B s d := by
    have has : b.r μ (Ξ (a.f μ (h1ChosenStraighteningAxisV1 q 1))) ∈ h3Tube B s d :=
      eq.symm ▸ (chosen_axis_mem hw hs hd hl).1
    exact ⟨_,has,(vb.pair.regular' μ pb _ hy (sb has)).1⟩
  obtain ⟨V,z,ov,qv,sV,hz',le,le',tr⟩ := within va pa oP cP oA hq hr ht sa ⟨hz,hp⟩
  have mp : MapsTo (fun x => b.r μ (Ξ (a.f μ x))) (h3Tube V z z) (h3Tube B s d) :=
    fun _ hx => back (tr (mem_image_of_mem _ hx)).2
  refine ⟨V,z,ov,qv,sV,hz',le,le',tr.trans inter_subset_left,?_,mp⟩
  intro u hu
  obtain ⟨l,_,ql⟩ := ax u (sV hu)
  have hh := mp (chosen_axis_mem hu hz' hz' one_ne_zero).1
  change b.r μ (Ξ (a.f μ _)) ∈ h3Tube B s d at hh
  rw [ql] at hh
  exact in_tube hh

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma moduleGen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (coneOpen hV) (coneStable V)

private lemma vecEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl

private lemma coneCoord {q : H3ModQ} {A : Set H3ModQ} {u : ℂ} (hq : q ∈ A) (hu : u ≠ 0) :
    ((q 0,q 1),u) ∈ h1SymbolCone A :=
  ⟨show (![q 0,q 1] : H3ModQ) ∈ A from (vecEta q).symm ▸ hq,hu⟩

private lemma axisScale (q : H3ModQ) (t : ℂ) :
    let z := h1ChosenStraighteningAxisV1 q 1
    (z.1,t • z.2) = h1ChosenStraighteningAxisV1 q t := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [h1ChosenStraighteningAxisV1,Pi.smul_apply])

private lemma edgeCt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Δ : Set E} {X Y : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {k : E → F1ZSym → F1ZSym} (e : h912ForwardEdgeV1 Δ X Y f k) {p : E} (hp : p ∈ Δ) :
    ContinuousOn (f p) Y :=
  e.cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hp,hy⟩

theorem S_h_4_native_aperture_v6_v1
    (triangular : T_h_4_mixed_native_semi_v6)
    (princ : T_h_4_action_principal_v6)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4_native_aperture_v6 := by
  intro D ι κ _ _ _ O Z f h p l m Δ P M N S U hl hm sq μ T V z t u v L J
    Ξ Ψ χ Φ Q K π hp pl pm oT oV hz ht hu hv sT sV leading nz induced axis semi
    q R x ql qt qw qm zP oR qR Rm hx xr wS
  have given := triangular O Z f h p l m Δ P M N S U hl hm sq
  obtain ⟨la,lb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ledge,_,_,
    _,_,lOpen,_,_,lR,_,_,_,lz,lt,lr,lU,lS,_,_,_,_,_,_,_,_,_,_,lvalid⟩ := hl
  obtain ⟨lA,lB,lΔ,_,_,lI,_,_,_,lsub,_,
    lreg,lrev,_,_,_,_,_,_,_,_,_,laxis,ltests,_⟩ := lvalid μ pl
  obtain ⟨ma,mb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,mOpen,_,_,_,_,_,_,mz,mt,mr,mU,mS,_,_,_,_,_,_,_,_,_,_,mvalid⟩ := hm
  obtain ⟨mA,mB,_,_,_,_,_,_,_,_,_,
    mreg,_,_,_,_,_,_,_,_,_,_,maxis,mtests,_⟩ := mvalid μ pm
  obtain ⟨_,_,mL,_,_,sites,gi,ze,oe,gj,_⟩ := sq
  have subR := (monoTube Rm xr xr).trans mS
  have qC : l.a.f μ (h1ChosenStraighteningAxisV1 q 1) ∈ P := zP
  obtain ⟨d,hd,hd'⟩ := axis q qt
  have dq := hd' 1 one_ne_zero
  have qXi : Ξ (l.a.f μ (h1ChosenStraighteningAxisV1 q 1)) =
      m.a.f μ (h1ChosenStraighteningAxisV1 (χ q) (d*1)) :=
    (induced _ (chosen_axis_mem qt hz ht one_ne_zero).1).trans (congrArg _ dq)
  have qN := oe.maps _ hp zP
  change Ξ _ ∈ N at qN
  rw [qXi, ← axisScale] at qN
  rw [ma.pair.scales _ mA _ (mU (chosen_axis_mem qm mz mt one_ne_zero).1) _ (mul_ne_zero hd one_ne_zero)] at qN
  have axisN : m.a.f μ (h1ChosenStraighteningAxisV1 (χ q) 1) ∈ N := by
    have h' := gj.tgtConic _ qN (d*1)⁻¹ (inv_ne_zero (mul_ne_zero hd one_ne_zero))
    simpa only [smul_smul,inv_mul_cancel₀ (mul_ne_zero hd one_ne_zero),one_smul,Prod.mk.eta] using h'
  let j := fun w => m.b.r μ (m.g μ.1 (m.a.f μ w))
  have fj : ∀ w ∈ m.St, ∃ c : ℂ, c ≠ 0 ∧ j (h1ChosenStraighteningAxisV1 w 1) =
      h1ChosenStraighteningAxisV1 (m.χ μ w) c := by
    intro w hw
    obtain ⟨hc,_,_,_,_,_,zz⟩ := maxis w hw
    refine ⟨_,mul_ne_zero hc one_ne_zero,(zz 1 one_ne_zero).1⟩
  have yj : m.g μ.1 (m.a.f μ (h1ChosenStraighteningAxisV1 (χ q) 1)) ∈ m.b.old := by
    have eqm : m.g μ.1 (m.a.f μ (h1ChosenStraighteningAxisV1 (χ q) 1)) =
        m.b.f μ (j (h1ChosenStraighteningAxisV1 (χ q) 1)) :=
      (mreg _ (chosen_axis_mem qm mz mt one_ne_zero).1).2
    rw [eqm]
    obtain ⟨c,hc,hj⟩ := fj _ qm
    apply mb.maps _ mB
    apply subR
    rw [hj]
    exact (chosen_axis_mem qR hx hx hc).1
  obtain ⟨C,w,oC,qC',Cm,hw,wm,wm',_,mc,mpc⟩ :=
    edgeSub ma mb mA mB gj.tgtOpen gj.tgtConic (edgeCt gj hp) (gj.homog _ hp)
      (mOpen.inter oV) oR (lt_min mz hu) (lt_min mt hv) hx hx
      ((monoTube inter_subset_left (min_le_left _ _) (min_le_left _ _)).trans mU) subR
      ⟨qm,qw⟩ qR axisN yj (fun w hw => fj w hw.1)
  have Cm' := Cm.trans inter_subset_left
  have Cv := Cm.trans inter_subset_right
  have wc := wm.trans (min_le_left _ _)
  have wc' := wm'.trans (min_le_left _ _)
  have rC := (monoTube Cm' wc wc').trans mU
  have sc := ((mtests R C oR Rm oC Cm').2 w w x x hw wc hw wc' hx xr hx xr).1 mc
  have semC := sc.2 mpc
  have axO : ∀ a ∈ T, ∃ c : ℂ, c ≠ 0 ∧ Φ (h1ChosenStraighteningAxisV1 a 1) =
      h1ChosenStraighteningAxisV1 (χ a) c := by
    intro a ha
    obtain ⟨c,hc,hb⟩ := axis a ha
    exact ⟨_,mul_ne_zero hc one_ne_zero,hb 1 one_ne_zero⟩
  have yO : Ξ (l.a.f μ (h1ChosenStraighteningAxisV1 q 1)) ∈ m.a.old := by
    rw [qXi]
    exact ma.maps _ mA (rC (chosen_axis_mem qC' hw hw (mul_ne_zero hd one_ne_zero)).1)
  obtain ⟨B,y,oB,qB,Bt,hy,yl,yl',sP,mb',mpb⟩ :=
    edgeSub la ma lA mA oe.tgtOpen oe.tgtConic (edgeCt oe hp) (oe.homog _ hp)
      (oT.inter lOpen) oC (lt_min hz lz) (lt_min ht lt) hw hw
      ((monoTube inter_subset_left (min_le_left _ _) (min_le_left _ _)).trans sT) rC
      ⟨qt,ql⟩ qC' qC yO (fun w hw => axO w hw.1)
  have BT := Bt.trans inter_subset_left
  have Bl := Bt.trans inter_subset_right
  have rB := (monoTube Bl (yl.trans (min_le_right _ _)) (yl'.trans (min_le_right _ _))).trans lU
  have semB := semi B C y w oB BT oC Cv hy (yl.trans (min_le_left _ _))
    (yl'.trans (min_le_left _ _)) hw (wm.trans (min_le_right _ _)) (wm'.trans (min_le_right _ _)) mb' mpb
  let I := l.χ μ '' l.St
  have subI := (monoTube lsub le_rfl le_rfl).trans lS
  let ii := fun w => l.a.r μ (l.s μ.1 (l.b.f μ w))
  have fi : ∀ a ∈ I, ∃ c : ℂ, c ≠ 0 ∧ ii (h1ChosenStraighteningAxisV1 a 1) =
      h1ChosenStraighteningAxisV1 (l.χInv μ a) c := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨hc,inv,_,_,_,_,z'⟩ := laxis a ha
    refine ⟨_,inv_ne_zero hc,?_⟩
    rw [inv]
    have e := (z' _ (inv_ne_zero hc)).2.1
    rw [mul_inv_cancel₀ hc] at e
    exact e
  have qi : l.χ μ q ∈ I := mem_image_of_mem _ ql
  have zi : l.b.f μ (h1ChosenStraighteningAxisV1 (l.χ μ q) 1) ∈ M := by
    have m' := gi.maps _ hp zP
    change l.g μ.1 _ ∈ M at m'
    obtain ⟨hc,_,_,_,_,_,zz⟩ := laxis q ql
    let c := (l.b.r μ (l.g μ.1 (l.a.f μ (h1ChosenStraighteningAxisV1 q 1)))).2 0
    have cp : c ≠ 0 := hc
    have eql : l.g μ.1 (l.a.f μ (h1ChosenStraighteningAxisV1 q 1)) =
        l.b.f μ (h1ChosenStraighteningAxisV1 (l.χ μ q) (c * 1)) :=
      ((lreg _ (chosen_axis_mem ql lz lt one_ne_zero).1).2).trans
        (congrArg (l.b.f μ) (zz 1 one_ne_zero).1)
    rw [eql, ← axisScale (l.χ μ q) (c*1), lb.pair.scales _ lB _
      (subI (chosen_axis_mem qi lr lr one_ne_zero).1) _ (mul_ne_zero cp one_ne_zero)] at m'
    have h' := ze.tgtConic _ m' _ (inv_ne_zero (mul_ne_zero cp one_ne_zero))
    simpa only [smul_smul,inv_mul_cancel₀ (mul_ne_zero cp one_ne_zero),one_smul,Prod.mk.eta] using h'
  have qi' : l.χInv μ (l.χ μ q) ∈ B := (laxis q ql).2.1.symm ▸ qB
  have yi : l.s μ.1 (l.b.f μ (h1ChosenStraighteningAxisV1 (l.χ μ q) 1)) ∈ l.a.old := by
    obtain ⟨t,ht,he⟩ := fi _ qi
    have bi : ii (h1ChosenStraighteningAxisV1 (l.χ μ q) 1) ∈ h3Tube B y y := by
      rw [he]; exact (chosen_axis_mem qi' hy hy ht).1
    have ez := (lrev _ (chosen_axis_mem (lsub qi) lr lr one_ne_zero).1).2
      (monoTube Bl (yl.trans (min_le_right _ _)) (yl'.trans (min_le_right _ _)) bi)
    exact (congrArg (fun r => r ∈ l.a.old) ez).mpr (la.maps _ lA (rB bi))
  have bct : AnalyticOnNhd ℂ (l.s μ.1) l.B := fun a ha =>
    (ledge.analytic' (μ.1,a) ⟨lΔ,ha⟩).comp (f := fun z : F1PhasePt => (μ.1,z))
      (analyticAt_const.prod analyticAt_id)
  obtain ⟨A,r,oA,qA,Ai,hr,rl,rl',sM,mi,mpi⟩ :=
    edgeSub lb la lB lA ze.tgtOpen ze.tgtConic (bct.continuousOn.mono mL)
      (fun a ha => ledge.scales' _ lΔ a (mL ha)) lI oB lr lr hy hy subI rB qi qi' zi yi fi
  have ass : A ⊆ l.χ μ '' B := by
    intro a ha
    obtain ⟨w,hw,ww⟩ := Ai ha
    exact ⟨_,mi ha,by rw [← ww,(laxis w hw).2.1]⟩
  have ar := Ai.trans lsub
  have rA := (monoTube ar rl rl').trans lS
  have semA := (((ltests A B oA ar oB Bl).2 y y r r hy (yl.trans (min_le_right _ _))
    hy (yl'.trans (min_le_right _ _)) hr rl hr rl').2 ass).2 mpi
  obtain ⟨maps,_,standard,intermediate,unitEq⟩ :=
    given μ A B C R r r y y w w x x L hp lB lA mA mB oA oB oC oR hr hr hy hy hw hw hx hx
      rA rB rC subR semA semB semC sP sM wS
  refine ⟨A,r,oA,qA,Ai,hr,rA,semA.1,semA.2.1,sM.trans (sites _ hp).2.1,maps,standard,?_⟩
  intro a ha aa bb
  have hab : aa ∈ B := mi ha
  have hbc : bb ∈ C := mb' hab
  have inv : l.χ μ aa = a := by
    obtain ⟨d,hd,hd'⟩ := Ai ha
    unfold aa
    rw [← hd',(laxis d hd).2.1]
  obtain ⟨_,_,_,_,da,_,xea⟩ := laxis aa (Bl hab)
  obtain ⟨_,_,_,_,db,_,xeb⟩ := maxis bb (Cm' hbc)
  refine ⟨⟨Bl hab,BT hab⟩,Cm hbc,inv,mc hbc,
    sP (mem_image_of_mem _ (chosen_axis_mem hab hy hy one_ne_zero).1),
    mul_ne_zero (mul_ne_zero db (nz _ (BT hab))) (inv_ne_zero da),?_⟩
  intro b hb
  suffices all : ∀ w, opModIsAnalytic 0 (h1SymbolCone R) w →
      opModPrincipal 0 (Q w) (a 0,a 1) b =
      opModPrincipal 0 w (m.χ μ bb 0,m.χ μ bb 1) 1 * (m.gain μ bb * J aa * K aa) from
    ⟨by simpa only [show opModPrincipal 0 opModGen0 (m.χ μ bb 0,m.χ μ bb 1) (1 : ℂ) = 1 from rfl,one_mul] using
        all opModGen0 (moduleGen base oR),all⟩
  intro input gen
  obtain ⟨fn,_,un⟩ := intermediate 0 _ gen
  have p1 := princ (fun p => h4ReindexPointV1 (Z p) (fun x => f (p,x))) O μ l.j l.i
    l.b l.a A B r r y y _ _ _ (l.χInv μ) lb la lB lA oA oB hr hr hy hy rA rB semA mi
    (fun q hq => let ⟨c,_,e⟩ := fi q (Ai hq); ⟨c,e⟩) _ un a ha b hb
  have p2 := princ O O μ l.i m.i l.a m.a B C y y w w _ _ _ χ la ma lA mA oB oC hy hy hw hw rB rC
    semB mb' (fun q hq => let ⟨c,_,e⟩ := axO q (BT hq); ⟨c,e⟩) _ fn aa hab 1 one_ne_zero
  have p3 := princ O (fun p => h4ReindexPointV1 (Z p) (fun x => f (p,x))) μ m.i m.j
    m.a m.b C R w w x x _ _ _ (m.χ μ) ma mb mA mB oC oR hw hw hx hx rC subR semC mc
    (fun q hq => let ⟨c,_,e⟩ := fj q (Cm' hq); ⟨c,e⟩) input gen bb hbc 1 one_ne_zero
  have gh := (xea b hb).2.2.2.1
  have fh := (xeb 1 one_ne_zero).2.2.1
  change opModPrincipal 0 (l.G μ opModGen0) _ b = (l.gain μ aa)⁻¹ at gh
  change opModPrincipal 0 (m.F μ opModGen0) _ 1 = m.gain μ bb at fh
  rw [inv] at gh
  have pL := leading _ (coneCoord (BT hab) one_ne_zero)
  change opModPrincipal 0 (L opModGen0) (aa 0,aa 1) 1 = J ![aa 0,aa 1] at pL
  rw [vecEta] at pL
  refine (p1.trans (congrArg₂ (· * ·)
    ((unitEq _ gen _ (coneCoord hab one_ne_zero)).trans (p2.trans (congrArg₂ (· * ·) (p3.trans (congrArg (opModPrincipal 0 input (m.χ μ bb 0,m.χ μ bb 1) 1 * ·) fh)) pL))) gh)).trans ?_
  simp only [K,mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards
end
