module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_module_hit_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_aperture_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_overlap_ratio_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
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

private def nlSky (O : IndependentOperatorTuple ι) (i : ι) (q : H3ModQ) (x : MPt) :=
  O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)

private theorem nlProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma chartSame (tr : T_holo_atlas_same_trans) (sym : T_holo_atlas_same_symm)
    {Y : D → IndependentOperatorTuple ι} {x : D × MPt} {a b : H3JointVertexV5 (D × MPt)}
    {i j : ι} {q w : H3ModQ} {t s : ℂ}
    (va : H3VertexRealizesV5 Y i a) (vb : H3VertexRealizesV5 Y j b)
    (pa : x ∈ a.W) (pb : x ∈ b.W) (qa : q ∈ a.V) (wb : w ∈ b.V) (ht : t ≠ 0) (hs : s ≠ 0)
    (atY : IsHoloAtlas 5 (Y x.1).UY (Y x.1).OY (Y x.1).phiY)
    (emb : IsSkyEmbedding (Y x.1).OY (Y x.1).phiY ((Y x.1).Q x.2))
    (hd : H3AngularDomainsAtV4 (Y x.1) x.2)
    (sites : ∀ i j (d : ι × P9Pt) (r : ℂ), r ≠ 0 → AtlasInChart (Y x.1).OY d i →
      AtlasInChart (Y x.1).OY d j → f1ContactToPhase (atlasCoord (Y x.1).phiY d i) r ∈ (Y x.1).OOp i j)
    (toY : MapsTo f1PhaseToContact ((Y x.1).OOp i j) ((Y x.1).OY i j))
    (hij : a.f x (h1ChosenStraighteningAxisV1 q t) ∈ (Y x.1).OOp i j)
    (eq : f1ContactSymplect ((Y x.1).phiY i j) ((Y x.1).cY i j)
      (a.f x (h1ChosenStraighteningAxisV1 q t)) = b.f x (h1ChosenStraighteningAxisV1 w s)) :
    h3FibreMoveV5 (Y x.1) i j q = w ∧ ((q 0,q 1),1) ∈ opModDomOv (Y x.1) x.2 i j := by
  let W := Y x.1
  let d := nlSky W i q x.2
  let d' := nlSky W j w x.2
  let y := atlasCoord W.phiY d i
  let y' := atlasCoord W.phiY d' j
  obtain ⟨hi,u,hu,ea⟩ := va.axis x pa q qa t ht
  obtain ⟨hj,v,hv,eb⟩ := vb.axis x pb w wb s hs
  change a.f x (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase y u at ea
  change b.f x (h1ChosenStraighteningAxisV1 w s) = f1ContactToPhase y' v at eb
  have xy := toY hij
  rw [ea,nlProject _ hu] at xy
  rw [ea,eb] at eq
  unfold f1ContactSymplect at eq
  rw [nlProject _ hu] at eq
  have nu : ((Y x.1).cY i j y)⁻¹ * (f1ContactToPhase y u).2 0 ≠ 0 := by
    have e := congrArg (fun a : F1PhasePt => a.2 0) eq
    exact ne_of_eq_of_ne e hv
  have yy : W.phiY i j y = y' := by
    simpa only [nlProject _ nu,nlProject _ hv] using congrArg f1PhaseToContact eq
  have si : AtlasSame W.OY W.phiY d (i,y) := ⟨hi,rfl⟩
  have sj : AtlasSame W.OY W.phiY d' (j,y') := ⟨hj,rfl⟩
  have sj' : AtlasSame W.OY W.phiY d (j,y') := tr atY si ⟨xy,yy⟩
  have same := emb.1 _ _ _ _ _ _ (tr atY sj' (sym atY sj))
  have part {a b : Bool} {x y : ℂ} (e : P1Same a x b y) :
      p1FactorCoord a b x = y ∧ (a ≠ b → x ≠ 0) := by
    rcases e with ⟨rfl,rfl⟩|⟨hn,hx,rfl⟩
    · exact ⟨ite_eq_left rfl,fun f => (f rfl).elim⟩
    · exact ⟨ite_eq_right hn,fun _ => hx⟩
  have ai := part same.1
  have aj := part same.2
  have changeQ : p1p1Coord (W.modPatch i) (W.modPatch j) (q 0,q 1) = (w 0,w 1) :=
    Prod.ext ai.1 aj.1
  refine ⟨?_,(hd _ _ _).2 ⟨one_ne_zero,hi⟩,ai.2,aj.2,hi,sj'.1,
    sites i j d 1 one_ne_zero hi sj'.1,?_⟩
  · unfold h3FibreMoveV5
    dsimp only
    rw [changeQ]
    exact funext fun j => by fin_cases j <;> rfl
  · rw [changeQ]
    exact (hd _ _ _).2 ⟨one_ne_zero,hj⟩

private lemma axisScale (q : H3ModQ) (t : ℂ) :
    let z := h1ChosenStraighteningAxisV1 q 1
    (z.1,t • z.2) = h1ChosenStraighteningAxisV1 q t := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [h1ChosenStraighteningAxisV1,Pi.smul_apply])


private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem initial_cone_hom (V : Set H3ModQ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem h4c2_opModIsAnalytic_mono {d : ℤ} {B : Set H3ModQ} {W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    (hsub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} ⊆ W2)
    (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} v := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0}
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩



private theorem mono {V W : Set H3ModQ} (h : V ⊆ W) : h1SymbolCone V ⊆ h1SymbolCone W :=
  fun _ hp => ⟨h hp.1,hp.2⟩

theorem S_h_4_native_module_hit_v6_v1
    (test : T_h_4_native_aperture_v6)
    (ratio : T_h_4_native_overlap_ratio_v6)
    (tr : T_holo_atlas_same_trans)
    (symmAt : T_holo_atlas_same_symm) :
    T_h_4_native_module_hit_v6 := by
  intro D ι κ _ _ _ O Z f h p l m Δ P M N S U hl hm sq μ T V z t u v L J
    Ξ Ψ χ Φ Q K hp pl pm oT oV hz ht hu hv sT sV leading nz induced axis semi
    Y W atY compat embed hd sites toY std sh q A B ql qt qw qm zP fit fit' qA qB J'
  have get := test O Z f h p l m Δ P M N S U hl hm sq μ T V z t u v L J hp pl pm oT oV
    hz ht hu hv sT sV leading nz induced axis semi
  obtain ⟨_,lb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,lz,lt,lr,_,lS,_,_,_,_,_,_,_,_,_,_,lvalid⟩ := hl
  obtain ⟨_,lB,lΔ,_,_,_,_,_,_,lsub,_,
    lreg,_,_,_,_,_,_,_,_,_,_,laxis,_,_⟩ := lvalid μ pl
  obtain ⟨_,mb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,mR,_,_,_,mz,mt,mr,_,mS,_,_,_,_,_,_,_,_,_,_,mvalid⟩ := hm
  obtain ⟨_,mB,mΔ,_,_,_,_,_,_,msub,_,
    mreg,_,_,_,_,_,_,_,_,_,_,maxis,_,_⟩ := mvalid μ pm
  obtain ⟨_,_,_,_,_,whereOn,gi,_,oe,gj,square,_⟩ := sq
  have angle (a : H3ModQ) (a₁ : a ∈ l.St) (a₂ : a ∈ T) (a₃ : χ a ∈ m.St)
      (a₄ : l.a.f μ (h1ChosenStraighteningAxisV1 a 1) ∈ P) :
      h3FibreMoveV5 W l.j m.j (l.χ μ a) = m.χ μ (χ a) ∧
        (((l.χ μ a 0,l.χ μ a 1),1) ∈ opModDomOv W μ.2 l.j m.j) ∧
        m.b.f μ (h1ChosenStraighteningAxisV1 (m.χ μ (χ a)) 1) ∈ S := by
    obtain ⟨c,hc,ec⟩ := axis a a₂
    have d := mul_ne_zero hc one_ne_zero
    obtain ⟨hi,_,_,_,_,_,eqi⟩ := laxis a a₁
    obtain ⟨hj,_,_,_,_,_,eqj⟩ := maxis (χ a) a₃
    have nz₁ := mul_ne_zero hi one_ne_zero
    have nz₂ := mul_ne_zero hj d
    have si := chosen_axis_mem (lsub (mem_image_of_mem _ a₁)) lr lr nz₁
    have sj := chosen_axis_mem (msub (mem_image_of_mem _ a₃)) mr mr nz₂
    have vi := in_tube (lS si.1)
    have vj := in_tube (mS sj.1)
    have inM := gi.maps μ.1 hp a₄
    have inN := oe.maps μ.1 hp a₄
    have inS := gj.maps μ.1 hp inN
    have comm := square μ.1 hp _ a₄
    have eqi' := (lreg _ (chosen_axis_mem a₁ lz lt one_ne_zero).1).2.trans
      (congrArg (l.b.f μ) (eqi 1 one_ne_zero).1)
    have eqj' := (congrArg (m.g μ.1) ((induced _ (chosen_axis_mem a₂ hz ht one_ne_zero).1).trans
      (congrArg _ (ec 1 one_ne_zero)))).trans
      ((mreg _ (chosen_axis_mem a₃ mz mt d).1).2.trans (congrArg (m.b.f μ) (eqj _ d).1))
    change l.g μ.1 _ = l.b.f μ (h1ChosenStraighteningAxisV1 (l.χ μ a) _) at eqi'
    change m.g μ.1 _ = m.b.f μ (h1ChosenStraighteningAxisV1 (m.χ μ (χ a)) _) at eqj'
    change Ψ (l.g μ.1 _) = m.g μ.1 _ at comm
    rw [eqi',eqj'] at comm
    change l.g μ.1 _ ∈ M at inM
    change m.g μ.1 _ ∈ S at inS
    rw [eqi'] at inM
    rw [eqj'] at inS
    obtain ⟨fi,fj⟩ := chartSame tr symmAt lb mb lB mB vi vj nz₁ nz₂ atY embed hd sites toY
      ((whereOn μ.1 hp).2.1 inM) comm
    refine ⟨fi,fj,?_⟩
    rw [← axisScale,mb.pair.scales _ mB _ (mS (chosen_axis_mem (msub (mem_image_of_mem _ a₃))
      mr mr one_ne_zero).1) _ nz₂] at inS
    have ht' := gj.srcConic _ inS _ (inv_ne_zero nz₂)
    simpa only [smul_smul,inv_mul_cancel₀ nz₂,one_smul,Prod.mk.eta] using ht'
  obtain ⟨qmove,_,hit⟩ := angle q ql qt qm zP
  refine ⟨qmove,?_,?_⟩
  · unfold J'
    dsimp only
    rw [(laxis _ ql).2.1,div_eq_mul_inv]
  obtain ⟨R,x,oR,qR,Rm,hx,xr,_,wS⟩ := within mb mB gj.srcOpen gj.srcConic mR
    (msub (mem_image_of_mem _ qm)) mr mr mS hit
  obtain ⟨C,y,oC,qC,_,_,_,_,_,_,_,_,prin⟩ := get q R x ql qt qw qm zP oR qR Rm hx xr wS
  constructor
  case right =>
    intro E oE ey arg harg
    obtain ⟨A',_,_,ha,_,_,_,_,_,_,_,_,pp⟩ := get q (E ∩ R) x ql qt qw qm zP (oE.inter oR)
      ⟨ey,qR⟩ (inter_subset_right.trans Rm) hx xr
      ((image_mono (monoTube inter_subset_right le_rfl le_rfl)).trans wS)
    have hv := ((pp _ ha).2.2.2.2.2.2 1 one_ne_zero).2 arg
      (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone (oE.inter oR)) (mono inter_subset_left) harg)
    unfold J'
    dsimp only
    simp only [(laxis _ ql).2.1] at hv ⊢
    exact hv
  apply ratio Y μ l.j m.j l.b m.b A B (l.χ μ q) Q J' atY compat hd sites std sh fit fit'
    qA (qmove.symm ▸ qB) C R x oC qC oR (qmove.symm ▸ qR) hx
  · intro y hy
    obtain ⟨a,b,r,s,hP,n,_⟩ := prin _ hy
    have ha := (angle _ a.1 a.2 b.1 hP).2.1
    rw [r] at ha
    exact ⟨ha,n⟩
  · intro e he
    exact ((prin ![e.1.1,e.1.2] he.1).2.2.2.2.2.2 e.2 he.2).1
  · intro y hy E oE ey er w hw wx
    obtain ⟨a,b,r,s,hP,_⟩ := prin _ hy
    have eq := (angle _ a.1 a.2 b.1 hP).1
    rw [r] at eq
    rw [eq] at ey
    obtain ⟨X,j,ox,hQ,_,hj,_,oW,cW,sW,map,σ,_⟩ :=
      get _ E w a.1 a.2 b.2 b.1 hP oE ey (er.trans Rm) hw (wx.trans xr)
        ((image_mono (monoTube er wx wx)).trans wS)
    rw [r] at hQ
    exact ⟨⟨_,oW,cW,sW,mem_image_of_mem _ (chosen_axis_mem hQ hj hj one_ne_zero).1,map⟩,X,ox,hQ,σ⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
