module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_hom_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_quantized_paths_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_position_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_standard_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_paired_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1c1_local_tau_reduced_same_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7900000
set_option maxRecDepth 10000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology Matrix BigOperators

/- Basic tube and axis calculations in the coordinates of H.3. -/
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

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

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

private lemma vecEta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun j => by fin_cases j <;> rfl

private lemma moduleGen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (coneOpen hV) (coneStable V)

private lemma tube_mono {V1 V2 : Set H3ModQ} {rZ1 rZ2 rTh1 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 :=
  fun _ h => ⟨h.1, hV h.2.1, h.2.2.1.trans_le hZ, h.2.2.2.1.trans_le hTh, h.2.2.2.2.trans_le hTh⟩


private lemma pointOnCone {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by rwa [vecEta],ht⟩

private lemma arbitraryHeight {V : Set H3ModQ} {u : OpModSec}
    (hu : opModIsAnalytic 0 (h1SymbolCone V) u)
    {q : H3ModQ} (hq : q ∈ V) {h : ℂ} (hh : h ≠ 0) :
    opModPrincipal 0 u (q 0,q 1) h = opModPrincipal 0 u (q 0,q 1) 1 := by
  have m : (q,(1 : ℂ)) ∈ opModToH3Set (h1SymbolCone V) := pointOnCone hq one_ne_zero
  have e := (hu.2.2.2.2.1 0).2 (q,1) m h hh
  simpa only [opModPrincipal,h3ModPiece,opModToH3Form,Nat.cast_zero,sub_zero,zpow_zero,
    one_mul,mul_one] using e

private lemma readScale {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {j : ι} {b : H3JointVertexV5 (D × MPt)}
    (hb : H3VertexRealizesV5 O j b) {p : D × MPt} (pb : p ∈ b.W)
    {w : H3ModQ} (wb : w ∈ b.V) {x : F1PhasePt}
    (e : ∃ l : ℂ, l ≠ 0 ∧ x = ((b.f p (unitAxis w)).1,l • (b.f p (unitAxis w)).2)) :
    let l := (b.r p x).2 0
    x ∈ b.old ∧ l ≠ 0 ∧ x = ((b.f p (unitAxis w)).1,l • (b.f p (unitAxis w)).2) ∧
      b.r p x = ((unitAxis w).1,l • (unitAxis w).2) := by
  obtain ⟨l,hl,rfl⟩ := e
  have m : unitAxis w ∈ h3Tube b.V b.z b.θ := axis wb hb.pos hb.slope
  have n := hb.maps p pb m
  have e' := hb.pair.scales' p pb _ n l hl
  rw [(hb.pair.regular p pb _ m n).1] at e'
  have r : (b.r p ((b.f p (unitAxis w)).1,l • (b.f p (unitAxis w)).2)).2 0 = l := by
    rw [e']
    simp [Pi.smul_apply,unitAxis]
  dsimp only
  rw [r]
  exact ⟨hb.pair.cone' _ n l hl,hl,rfl,e'⟩

/-- Shrink in the parameter as well as the angle. The extra angular
test Y can require that the angular map is a local inverse. -/
private lemma shrinkHit (parents : T_h_3_paired_quantization_parents_v5)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V W : Set H3ModQ} {z t r d : ℝ} {p : E} {v w : H3ModQ}
    (f : E → F1PhasePt → F1PhasePt) (u : E → H3ModQ → H3ModQ) (Y : E → H3ModQ → Prop)
    (o : IsOpen Ω) (m : p ∈ Ω) (ov : IsOpen V) (mv : v ∈ V) (ow : IsOpen W) (mw : w ∈ W)
    (hz : 0 < z) (ht : 0 < t) (hr : 0 < r) (hd : 0 < d)
    (an : ContinuousAt (fun x : E × F1PhasePt => f x.1 x.2) (p,unitAxis v))
    (sc : ∀ μ ∈ Ω, ∀ x ∈ h3Tube V z t, ∀ c : ℂ, c ≠ 0 →
      f μ (x.1,c • x.2) = ((f μ x).1,c • (f μ x).2))
    {l : ℂ} (hl : l ≠ 0) (ef : f p (unitAxis v) = ((unitAxis w).1,l • (unitAxis w).2))
    (au : ContinuousAt (fun x : E × H3ModQ => u x.1 x.2) (p,v)) (eu : u p v = w)
    (hy : ∀ᶠ x : E × H3ModQ in 𝓝 (p,v), Y x.1 x.2) :
    ∃ (C : Set E) (N : Set H3ModQ) (a : ℝ),
      IsOpen C ∧ p ∈ C ∧ C ⊆ Ω ∧ IsOpen N ∧ v ∈ N ∧ N ⊆ V ∧ 0 < a ∧ a ≤ z ∧ a ≤ t ∧
      ∀ μ ∈ C, MapsTo (u μ) N W ∧ (∀ q ∈ N, Y μ q) ∧
        MapsTo (f μ) (h3Tube N a a) (h3Tube W r d) := by
  let X := fun μ x => μ ∈ Ω ∧ x ∈ h3Tube V z t
  let B := fun (_ : E) x => x ∈ h3Tube W r d
  have hX : ∀ᶠ x : E × F1PhasePt in 𝓝 (p,unitAxis v), X x.1 x.2 :=
    (o.prod (tubeOpen ov z t)).mem_nhds ⟨m,axis mv hz ht⟩
  have hB : ∀ᶠ x : E × F1PhasePt in 𝓝 (p,unitAxis w), B x.1 x.2 :=
    continuousAt_snd ((tubeOpen ow r d).mem_nhds (axis mw hr hd))
  have hV : ∀ᶠ x : E × H3ModQ in 𝓝 (p,v), x.2 ∈ V :=
    continuousAt_snd (ov.mem_nhds mv)
  have hW : ∀ᶠ x : E × H3ModQ in 𝓝 (p,w), x.2 ∈ W :=
    continuousAt_snd (ow.mem_nhds mw)
  obtain ⟨C,s,b,oC,mC,_,hb,hit⟩ := parents p v w X B (fun μ q => q ∈ V ∧ Y μ q)
    (fun _ q => q ∈ W) f u l hX hB (hV.and hy) hW
    (fun _ x hx c hc => ⟨hx.1,tubeConic _ _ _ x hx.2 c hc⟩)
    (fun _ x hx c hc => tubeConic _ _ _ x hx c hc) an
    (fun μ x hx => sc μ hx.1 x hx.2) hl ef au eu
  let a := min b (min z t)
  have la : a ≤ b := min_le_left _ _
  have a' : a ≤ min z t := min_le_right _ _
  have sm : C ⊆ Ω := fun μ hμ =>
    ((hit μ hμ).2.2.1 _ (axis (mem_ball_self hb) hb hb)).1.1
  refine ⟨C,ball v b,a,oC,mC,sm,isOpen_ball,mem_ball_self hb,
    fun q hq => ((hit p mC).2.2.2 q hq).1.1,lt_min hb (lt_min hz ht),
    a'.trans (min_le_left _ _),a'.trans (min_le_right _ _),?_⟩
  intro μ hμ
  have h := hit μ hμ
  exact ⟨fun q hq => h.2.1 _ (h.2.2.2 q hq).2,fun q hq => (h.2.2.2 q hq).1.2,
    fun x hx => h.1 _ (h.2.2.1 _ (tube_mono (Subset.refl _) la la hx)).2⟩

private lemma reverseAngle (right : T_6_3_analytic_local_right_of_left)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (χ η : E → H3ModQ → H3ModQ) {p : E} {q : H3ModQ}
    (hf : AnalyticAt ℂ (fun y : E × H3ModQ => χ y.1 y.2) (p,q))
    (hg : AnalyticAt ℂ (fun y : E × H3ModQ => η y.1 y.2) (p,χ p q))
    (inv : ∀ᶠ y : E × H3ModQ in 𝓝 (p,q), η y.1 (χ y.1 y.2) = y.2) :
    ∀ᶠ y : E × H3ModQ in 𝓝 (p,χ p q), χ y.1 (η y.1 y.2) = y.2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let f := fun y : E × H3ModQ => (y.1,χ y.1 y.2)
  let g := fun y : E × H3ModQ => (y.1,η y.1 y.2)
  have h := right f g (p,q) (analyticAt_fst.prod hf) (analyticAt_fst.prod hg)
    (inv.mono fun _ e => Prod.ext rfl e)
  exact h.mono fun _ e => congrArg Prod.snd e

/-- Quantize on both sides of the given physical edge. Once the
standard intertwiner is fixed, shrink around any specified angle for
the two physical actions. The direct symbol formula and cancellation
on the actual image determine the inverse symbol, including its frame. -/
theorem S_h_4_mixed_origin_hom_v6_v1
    (paths : T_h_3_local_quantized_paths_v5)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (mixed : T_9_12_mixed_standard_hom_v1)
    (act : T_h_3_origin_action_v6)
    (parents : T_h_3_paired_quantization_parents_v5)
    (inverse : T_6_3_analytic_local_right_of_left)
    (principal : T_h_4c1c1_local_tau_reduced_same_atlas_v1)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4_mixed_origin_hom_v6 := by
  classical
  intro D ι κ _ _ _ O O' i j a b Δ A B g s k back p v χ χInv J ct cs L M
    ax w Φ Ψ K H lam gain read std ha hb pair pa pb pd va wb ua gu
    ach ach' aj at' as' nt ns hl hm germ
  let x := a.f p (ax v)
  let y := b.f p (ax w)
  let l := lam p v
  have iv := axis va ha.pos ha.slope
  have jw := axis wb hb.pos hb.slope
  have oldx : x ∈ a.old := ha.maps _ pa iv
  have oldy : y ∈ b.old := hb.maps _ pb jw
  obtain ⟨oldg,nl,eq,atw⟩ := readScale hb pb wb germ.self_of_nhds.2.2.2
  have sl : s p.1 (g p.1 x) = x := (pair.regular _ pd _ ua gu).1
  have recY : ((g p.1 x).1,l⁻¹ • (g p.1 x).2) = y := by
    have e : g p.1 x = (y.1,l • y.2) := eq
    rw [e]
    exact Prod.ext rfl (inv_smul_smul₀ nl _)
  have my : y ∈ B := recY ▸ pair.cone' _ gu _ (inv_ne_zero nl)
  have sy : s p.1 y ∈ A ∩ a.old := by
    have e := pair.scales' _ pd (g p.1 x) gu l⁻¹ (inv_ne_zero nl)
    change s p.1 _ = ((s p.1 _).1,_ • (s p.1 _).2) at e
    rw [recY,sl] at e
    rw [e]
    exact ⟨pair.cone _ ua _ (inv_ne_zero nl),ha.pair.cone' _ oldx _ (inv_ne_zero nl)⟩
  let Z := fun (μ : D × MPt) q =>
    (μ,q) ∈ M ∧ q ∈ b.V ∧
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χInv y.1 y.2) (μ,q)
  let Y := fun (μ : D × MPt) q =>
    (μ,q) ∈ L ∧ AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => χ y.1 y.2) (μ,q) ∧
    AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => J y.1 y.2) (μ,q) ∧
    (AnalyticAt ℂ ct μ ∧ AnalyticAt ℂ cs μ ∧ ct μ ≠ 0 ∧ cs μ ≠ 0) ∧
    χInv μ (χ μ q) = q ∧ J μ q ≠ 0 ∧
    J μ q ^ 2 =
      (fderiv ℂ (fun u => χ μ u 0) q ![1,0] * fderiv ℂ (fun u => χ μ u 1) q ![0,1] -
       fderiv ℂ (fun u => χ μ u 0) q ![0,1] * fderiv ℂ (fun u => χ μ u 1) q ![1,0]) ∧
    ∃ l : ℂ, l ≠ 0 ∧ g μ.1 (a.f μ (ax q)) =
      ((b.f μ (ax (χ μ q))).1,l • (b.f μ (ax (χ μ q))).2)
  have nearZ : ∀ᶠ z : (D × MPt) × H3ModQ in 𝓝 (p,w), Z z.1 z.2 := by
    have m : ∀ᶠ z : (D × MPt) × H3ModQ in 𝓝 (p,w), z.2 ∈ b.V :=
      continuousAt_snd (hb.angles.mem_nhds wb)
    filter_upwards [hm,m,ach'.eventually_analyticAt] with _ h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have nearY : ∀ᶠ z : (D × MPt) × H3ModQ in 𝓝 (p,v), Y z.1 z.2 := by
    have m₀ : ∀ᶠ y in 𝓝 p, AnalyticAt ℂ ct y ∧ AnalyticAt ℂ cs y ∧ ct y ≠ 0 ∧ cs y ≠ 0 :=
      at'.eventually_analyticAt.and (as'.eventually_analyticAt.and
        ((at'.continuousAt.eventually_ne nt).and (as'.continuousAt.eventually_ne ns)))
    have m := (show ContinuousAt (Prod.fst : (D × MPt) × H3ModQ → D × MPt) (p,v)
      from continuousAt_fst).eventually m₀
    filter_upwards [hl,ach.eventually_analyticAt,aj.eventually_analyticAt,m,germ] with _ h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨E,r,ρ,oE,pE,hr,hρ,dom,subT,subR,leg,leg',ang,ang',an,an',phase,loc,loc',inv,up,dn⟩ :=
    paths a b Δ A B g s k back ha.pair hb.pair pair p v w Y Z χ l pa pb pd iv jw
      ⟨ua,oldx⟩ ⟨gu,oldg⟩ ⟨my,oldy⟩ sy nl atw ach.continuousAt rfl nearY nearZ
  let U₀ := h3Tube (ball v ρ) ρ ρ
  let S₀ := h3Tube (ball w r) r r
  have ch : AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => χ y.1 y.2) (E ×ˢ ball v ρ) :=
    fun y hy => (ang _ hy.1 _ hy.2).1.2.1
  have ci : AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => χInv y.1 y.2) (E ×ˢ ball w r) :=
    fun y hy => (ang' _ hy.1 _ hy.2).2.2
  have jn : AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => J y.1 y.2) (E ×ˢ ball v ρ) :=
    fun y hy => (ang _ hy.1 _ hy.2).1.2.2.1
  have la : AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => lam y.1 y.2) (E ×ˢ ball v ρ) :=
    fun y hy => scaleRead Φ y.1 y.2 (an _ ⟨hy.1,axis hy.2 hρ hρ⟩)
  have frames := fun μ (e : μ ∈ E) => (ang μ e v (mem_ball_self hρ)).1.2.2.2.1
  have mark : AnalyticOnNhd ℂ (fun μ => ct μ / cs μ) E :=
    fun μ e => (frames μ e).1.div (frames μ e).2.1 (frames μ e).2.2.2
  have nz := fun μ (e : μ ∈ E) => div_ne_zero (frames μ e).2.2.1 (frames μ e).2.2.2
  have axisData := fun μ (e : μ ∈ E) q (hq : q ∈ ball v ρ) =>
    (ang μ e q hq).1.2.2.2.2
  have scale := fun μ (e : μ ∈ E) q (hq : q ∈ ball v ρ) =>
    readScale hb (dom μ e).2.1 (ang' μ e _ (ang μ e q hq).2).2.1 (axisData μ e q hq).2.2.2
  have coord (μ) (e : μ ∈ E) (q) (hq : q ∈ ball v ρ) :
      Φ μ (unitAxis q) = ((unitAxis (χ μ q)).1,lam μ q • (unitAxis (χ μ q)).2) :=
    (scale μ e q hq).2.2.2
  have physical (μ) (e : μ ∈ E) (q) (hq : q ∈ ball v ρ) (h : ℂ) (hh : h ≠ 0) :
      Φ μ (![0,q 0,q 1], ![h,0,0]) = (![0,χ μ q 0,χ μ q 1], ![lam μ q * h,0,0]) :=
    compAxis (f := Φ μ) (q := q) (w := χ μ q) (a := lam μ q) (coord μ e q hq)
      ((phase μ e).2.2.1 _ (axis hq hρ hρ)) h hh
  have proj : AnalyticOnNhd ℂ (Prod.fst : D × MPt → D) E := fun _ _ => analyticAt_fst
  have fw := transport Prod.fst E S₀ U₀ Φ b.down k a.up proj up
  have rv := transport Prod.fst E U₀ S₀ Ψ a.down back b.up proj dn
  have fwd : ∀ (C : Set (D × MPt)) (X Y : Set F1PhasePt) (m : ℤ) (P : D × MPt → F1ZSym),
      IsOpen C → C ⊆ E → IsOpen X → f1IsConic X → X ⊆ S₀ → IsOpen Y → f1IsConic Y → Y ⊆ U₀ →
      (∀ μ ∈ C, MapsTo (Φ μ) Y X) →
      h2FamilyIsAnalytic m C X P → h2FamilyIsAnalytic m C Y (fun μ => K μ (P μ)) :=
    fun C X Y m P oc sc ox cx sx oy cy sy map =>
      chain (D × MPt) C X Y m P b.down (fun μ => k μ.1) a.up oy cy
        (fw C oc sc X Y m ox cx sx oy cy sy map)
  have rev : ∀ (C : Set (D × MPt)) (X Y : Set F1PhasePt) (m : ℤ) (P : D × MPt → F1ZSym),
      IsOpen C → C ⊆ E → IsOpen X → f1IsConic X → X ⊆ S₀ → IsOpen Y → f1IsConic Y → Y ⊆ U₀ →
      (∀ μ ∈ C, MapsTo (Ψ μ) X Y) →
      h2FamilyIsAnalytic m C Y P → h2FamilyIsAnalytic m C X (fun μ => H μ (P μ)) :=
    fun C X Y m P oc sc ox cx sx oy cy sy map =>
      chain (D × MPt) C Y X m P a.down (fun μ => back μ.1) b.up ox cx
        (rv C oc sc Y X m oy cy sy ox cx sx map)
  obtain ⟨Ω,St,R,Ss,z,t,F,G,oΩ,pΩ,se,ot,ct',vt,st,or',cr,rs,os,ws,hz,lz,ht,lt',
    data,jF,jG,_,tests,shrink⟩ :=
    mixed (D × MPt) E p (ball w r) (ball v ρ) v r r ρ ρ Φ Ψ χ χInv lam J K H
      (fun μ => ct μ / cs μ) oE pE isOpen_ball (convex_ball _ _).isPreconnected
      isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hρ) hr hr hρ hρ an an' ch ci la jn
      (fun μ e q hq => ⟨(ang μ e q hq).2,(axisData μ e q hq).1,(scale μ e q hq).2.1,
        (axisData μ e q hq).2.1,(axisData μ e q hq).2.2.1⟩)
      (fun μ e => ⟨(phase μ e).1,(phase μ e).2.1,(phase μ e).2.2.1,(phase μ e).2.2.2,
        physical μ e⟩) loc loc' inv fwd rev mark nz
  let U := h3Tube St z t
  let S := h3Tube R r r
  have us : U ⊆ U₀ := tube_mono st lz lt'
  have ss : S ⊆ S₀ := tube_mono rs le_rfl le_rfl
  have fg (μ) (m : μ ∈ Ω) (x) (hx : x ∈ U) :
      a.f μ x ∈ A ∧ g μ.1 (a.f μ x) = b.f μ (Φ μ x) := by
    have h := leg μ (se m) x (us hx)
    exact ⟨h.1.1,(hb.pair.regular' μ (dom μ (se m)).2.1 _ h.2.2
      (subR ((phase μ (se m)).1 (us hx)))).1.symm⟩
  have rf (μ) (m : μ ∈ Ω) (x) (hx : x ∈ S) :
      b.f μ x ∈ B ∧ (Ψ μ x ∈ U → s μ.1 (b.f μ x) = a.f μ (Ψ μ x)) := by
    have h := leg' μ (se m) x (ss hx)
    exact ⟨h.1.1,fun h' => (ha.pair.regular' μ (dom μ (se m)).1 _ h.2.2
      (subT (us h'))).1.symm⟩
  have scaleBack (μ) (m : μ ∈ Ω) (x) (hx : x ∈ S) (c : ℂ) (hc : c ≠ 0) :
      Ψ μ (x.1,c • x.2) = ((Ψ μ x).1,c • (Ψ μ x).2) := by
    have h := leg' μ (se m) x (ss hx)
    have d := dom μ (se m)
    dsimp only [Ψ]
    rw [hb.pair.scales μ d.2.1 _ (subR (ss hx)) c hc,pair.scales' _ d.2.2 _ h.1.1 c hc,
      ha.pair.scales' μ d.1 _ h.2.2 c hc]
  -- The two restrictions on the original algebras use the same K, H, F, G.
  have forward (μ) (m : μ ∈ Ω) (X Y : Set H3ModQ) (h l d e : ℝ)
      (ox : IsOpen X) (sx : X ⊆ R) (oy : IsOpen Y) (sy : Y ⊆ St)
      (ph : 0 < h) (lh : h ≤ z) (pl : 0 < l) (ll : l ≤ t)
      (pd' : 0 < d) (ld : d ≤ r) (pe : 0 < e) (le : e ≤ r) (mv : MapsTo (χ μ) Y X) :
      std X Y d e (K μ) (F μ) ∧
      (MapsTo (Φ μ) (h3Tube Y h l) (h3Tube X d e) →
        H3OriginSemilinearV6 a μ b μ Y X h l d e (g μ.1) (k μ.1) (F μ)) := by
    have semi := (shrink μ m X Y ox sx oy sy).1 mv d e pd' ld pe le
    refine ⟨semi,?_⟩
    intro maps
    obtain ⟨ma,mb,md⟩ := dom μ (se m)
    have u := tube_mono sy lh ll
    have v' := tube_mono sx ld le
    refine (act O i a ha).2 O' j b hb μ ma μ mb Y X h l d e A B _ _ _
      oy ph pl (u.trans (us.trans subT)) ox pd' pe (v'.trans (ss.trans subR))
      (fun x hx => (fg μ m x (u hx)).1) (fun x hx => (rf μ m x (v' hx)).1)
      ?_ (pair.localize _ md) semi
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,maps hx,(fg μ m x (u hx)).2.symm⟩
  have reverse (μ) (m : μ ∈ Ω) (X Y : Set H3ModQ) (h l d e : ℝ)
      (ox : IsOpen X) (sx : X ⊆ R) (oy : IsOpen Y) (sy : Y ⊆ St)
      (ph : 0 < h) (lh : h ≤ z) (pl : 0 < l) (ll : l ≤ t)
      (pd' : 0 < d) (ld : d ≤ r) (pe : 0 < e) (le : e ≤ r) (mv : X ⊆ χ μ '' Y) :
      std Y X h l (H μ) (G μ) ∧
      (MapsTo (Ψ μ) (h3Tube X d e) (h3Tube Y h l) →
        H3OriginSemilinearV6 b μ a μ X Y d e h l (s μ.1) (back μ.1) (G μ)) := by
    have semi := (shrink μ m X Y ox sx oy sy).2.1 mv h l ph lh pl ll
    refine ⟨semi,?_⟩
    intro maps
    obtain ⟨ma,mb,md⟩ := dom μ (se m)
    have u := tube_mono sy lh ll
    have v' := tube_mono sx ld le
    refine (act O' j b hb).2 O i a ha μ mb μ ma X Y d e h l B A _ _ _
      ox pd' pe (v'.trans (ss.trans subR)) oy ph pl (u.trans (us.trans subT))
      (fun x hx => (rf μ m x (v' hx)).1) (fun x hx => (fg μ m x (u hx)).1)
      ?_ (pair.localize' _ md) semi
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,maps hx,((rf μ m x (v' hx)).2 (u (maps hx))).symm⟩
  have nearF (μ) (m : μ ∈ Ω) (q) (mq : q ∈ St) (X Y : Set H3ModQ)
      (ox : IsOpen X) (mx : χ μ q ∈ X) (oy : IsOpen Y) (my : q ∈ Y) (sy : Y ⊆ St) :=
    shrinkHit parents Φ χ (fun _ _ => True) oΩ m oy my ox mx hz ht hr hr
      (an _ ⟨se m,us (axis mq hz ht)⟩).continuousAt
      (fun ν n _ hx => (phase ν (se n)).2.2.1 _ (us (tube_mono sy le_rfl le_rfl hx)))
      (show lam μ q ≠ 0 from (scale μ (se m) q (st mq)).2.1)
      (coord μ (se m) q (st mq)) (ch _ ⟨se m,st mq⟩).continuousAt rfl
      (Eventually.of_forall fun _ => trivial)
  have sym (μ) (m : μ ∈ Ω) (q) (mq : q ∈ St) :
      ∀ h : ℂ, h ≠ 0 → read (F μ opModGen0) q h = gain μ q := by
    intro h hh
    have e := (data μ m).2.2.2.2.2.2.2.1 _ (pointOnCone mq hh)
    change read (F μ opModGen0) q h = (ct μ / cs μ / J μ v) * J μ ![q 0,q 1] at e
    rw [vecEta] at e
    exact e
  have gn (μ) (m : μ ∈ Ω) (q) (mq : q ∈ St) : gain μ q ≠ 0 :=
    mul_ne_zero (div_ne_zero (nz μ (se m)) (axisData μ (se m) v (st vt)).2.1)
      (axisData μ (se m) q (st mq)).2.1
  have anGain : AnalyticOnNhd ℂ (fun y : (D × MPt) × H3ModQ => gain y.1 y.2) (Ω ×ˢ St) := by
    rintro ⟨μ,q⟩ ⟨m,mq⟩
    have jv : AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => J y.1 v) (μ,q) :=
      foldComp (x := (μ,q)) (f := fun y : (D × MPt) × H3ModQ => (y.1,v))
        (g := fun y => J y.1 y.2) (analyticAt_fst.prod analyticAt_const) (jn (μ,v) ⟨se m,st vt⟩)
    exact (((mark μ (se m)).comp analyticAt_fst).div jv (axisData μ (se m) v (st vt)).2.1).mul
      (jn _ ⟨se m,st mq⟩)
  refine ⟨Ω,St,R,Ss,z,t,r,F,G,oΩ,pΩ,ot,ct',vt,or',cr,os,ws,
    fun _ m => (ang _ (se m.1) _ (st m.2)).1.1,fun _ m => (ang' _ (se m.1) _ (rs m.2)).1,
    hz,ht,hr,us.trans subT,ss.trans subR,an.mono (Set.prod_mono se us),
    an'.mono (Set.prod_mono se ss),ch.mono (Set.prod_mono se st),ci.mono (Set.prod_mono se rs),
    la.mono (Set.prod_mono se st),jn.mono (Set.prod_mono se st),anGain,jF,jG,?_,?_⟩
  · intro C oc sc
    refine ⟨fun X Y => tests C X Y oc sc,?_⟩
    intro X Y ox cx sx oy cy sy
    exact ⟨fun map m P => fwd C X Y m P oc (sc.trans se) ox cx (sx.trans ss) oy cy (sy.trans us) map,
      fun map m P => rev C X Y m P oc (sc.trans se) ox cx (sx.trans ss) oy cy (sy.trans us) map⟩
  intro μ m I
  have em := se m
  obtain ⟨ma,mb,md⟩ := dom μ em
  obtain ⟨oi,pi,sm,si,ir,im,anchor,_,sF,sG,gf,fg'⟩ := data μ m
  have inI : MapsTo (χ μ) St I := fun _ h => mem_image_of_mem _ h
  have ct0 := (frames μ em).2.2.1
  have cs0 := (frames μ em).2.2.2
  have readF (q) (mq : q ∈ St) (h : ℂ) (hh : h ≠ 0) (u) (hu : opModIsAnalytic 0 (h1SymbolCone I) u) :
      read (F μ u) q h = read u (χ μ q) 1 * gain μ q := by
    obtain ⟨_,N,d,_,mC,_,on',qn,sn,hd,ld,ld',hit⟩ :=
      nearF μ m q mq I St oi (inI mq) ot mq (Subset.refl _)
    have maps := (hit μ mC).2.2
    have pr := principal.2.2.1 I N r r d d (Φ μ) (χ μ) (lam μ) (K μ) (F μ)
      oi on' hr hr hd hd (hit μ mC).1 maps
      (fun x hx => by simpa only [mul_one] using physical μ em x (st (sn hx)) 1 one_ne_zero)
      (loc μ em _ _ (tubeOpen oi _ _) (tubeConic _ _ _) (tube_mono (ir.trans rs) le_rfl le_rfl)
        (tubeOpen on' _ _) (tubeConic _ _ _) ((tube_mono sn ld ld').trans us) maps)
      ((shrink μ m I N oi ir on' sn).1 (hit μ mC).1 r r hr le_rfl hr le_rfl)
      u hu _ (pointOnCone qn hh)
    change read (F μ u) q h = read u (χ μ ![q 0,q 1]) 1 * read (F μ opModGen0) q h at pr
    rw [vecEta,sym μ m q mq h hh] at pr
    exact pr
  have readG (q) (mq : q ∈ St) (h : ℂ) (hh : h ≠ 0) (u) (hu : opModIsAnalytic 0 (h1SymbolCone St) u) :
      read (G μ u) (χ μ q) h = read u q 1 / gain μ q := by
    have ag := sG.2.2.2.1 0 u hu
    have e : read (F μ (G μ u)) q 1 = read u q 1 := fg' 0 u hu 0 _ (pointOnCone mq one_ne_zero)
    refine (arbitraryHeight ag (inI mq) hh).trans ((eq_div_iff (gn μ m q mq)).mpr ?_)
    exact (readF q mq 1 one_ne_zero _ ag).symm.trans e
  have principalG (q) (mq : q ∈ St) (h : ℂ) (hh : h ≠ 0) :
      read (G μ opModGen0) (χ μ q) h = (gain μ q)⁻¹ := by
    rw [readG q mq h hh _ (moduleGen base ot)]
    simp [read,opModPrincipal,opModGen0]
  refine ⟨ma,mb,md,ct0,cs0,oi,pi,sm,si,ir,im,fg μ m,rf μ m,
    fun X Y ox cx sx oy cy sy => loc μ em X Y ox cx (sx.trans ss) oy cy (sy.trans us),
    fun X Y ox cx sx oy cy sy => loc' μ em X Y ox cx (sx.trans us) oy cy (sy.trans ss),
    fun X Y ox cx sx oy cy sy => inv μ em X Y ox cx (sx.trans ss) oy cy (sy.trans us),
    sF,sG,gf,fg',?_,?_,?_,?_,?_⟩
  · have e := sF.2.2.1 0 (cs μ) _ (moduleGen base oi) 0 _ (pointOnCone vt one_ne_zero)
    exact e.trans (show cs μ * read (F μ opModGen0) v 1 = ct μ by
      change read (F μ opModGen0) v 1 = ct μ / cs μ at anchor
      rw [anchor,mul_div_cancel₀ _ cs0])
  · have e := sG.2.2.1 0 (ct μ) _ (moduleGen base ot) 0 _ (pointOnCone (inI vt) one_ne_zero)
    have h : gain μ v = ct μ / cs μ := (sym μ m v vt 1 one_ne_zero).symm.trans anchor
    exact e.trans (show ct μ * read (G μ opModGen0) (χ μ v) 1 = cs μ by
      rw [principalG v vt 1 one_ne_zero,h,inv_div,mul_div_cancel₀ _ ct0])
  · intro q mq d
    obtain ⟨invq,jq,jac,_⟩ := axisData μ em q (st mq)
    refine ⟨(scale μ em q (st mq)).2.1,invq,jq,jac,gn μ m q mq,?_,?_⟩
    · intro c h
      have jv := (axisData μ em v (st vt)).2.1
      change ct μ / cs μ / J μ v * J μ q = _
      rw [h,mul_div_assoc, mul_div_cancel_left₀ _ jv,mul_comm]
    intro h hh
    have a' := physical μ em q (st mq) h hh
    refine ⟨a',?_,sym μ m q mq h hh,principalG q mq h hh,readF q mq h hh,readG q mq h hh⟩
    rw [← a']
    have hq : ((![0,q 0,q 1], ![h,0,0]) : F1PhasePt) ∈ U₀ := by
      refine ⟨hh,?_,by simpa using hρ,by simpa using hρ,by simpa using hρ⟩
      change (![q 0,q 1] : H3ModQ) ∈ ball v ρ
      rw [vecEta]
      exact st mq
    exact (phase μ em).2.1 _ hq
  · intro X Y ox sx oy sy
    refine ⟨(shrink μ m X Y ox sx oy sy).2.2,?_⟩
    intro h l d e ph lh pl ll pd' ld pe le
    exact ⟨forward μ m X Y h l d e ox sx oy sy ph lh pl ll pd' ld pe le,
      reverse μ m X Y h l d e ox sx oy sy ph lh pl ll pd' ld pe le⟩
  intro q mq X Y ox mx sx oy my sy
  obtain ⟨C,N,u,oc,mc,sc,on',mn,sn,hu,lu,lu',hit⟩ := nearF μ m q mq X Y ox mx oy my sy
  have aq := ch (μ,q) ⟨em,st mq⟩
  have iq := ci (μ,χ μ q) ⟨em,rs (sx mx)⟩
  have right := reverseAngle inverse χ χInv aq iq (by
    filter_upwards [(oΩ.prod ot).mem_nhds (show (μ,q) ∈ Ω ×ˢ St from ⟨m,mq⟩)] with y hy
    exact (axisData _ (se hy.1) _ (st hy.2)).1)
  have nl' : lam μ q ≠ 0 := (scale μ em q (st mq)).2.1
  have eq' : Ψ μ (unitAxis (χ μ q)) = ((unitAxis q).1,(lam μ q)⁻¹ • (unitAxis q).2) := by
    have f := coord μ em q (st mq)
    have e : ((Φ μ (unitAxis q)).1,(lam μ q)⁻¹ • (Φ μ (unitAxis q)).2) =
        unitAxis (χ μ q) := by rw [f]; exact Prod.ext rfl (inv_smul_smul₀ nl' _)
    have hφ : Φ μ (unitAxis q) ∈ S := by
      rw [f]
      exact tubeConic _ _ _ _ (axis (sx mx) hr hr) _ nl'
    have res := scaleBack μ m _ hφ _ (inv_ne_zero nl')
    have rx : Ψ μ (Φ μ (unitAxis q)) = unitAxis q := (phase μ em).2.1 _ (axis (st mq) hρ hρ)
    rw [e,rx] at res
    exact res
  obtain ⟨C',P,d,oc',mc',_,op,mp,sp,hd,ld,_,ret⟩ :=
    shrinkHit parents Ψ χInv (fun ν x => χ ν (χInv ν x) = x) oΩ m ox mx oy my hr hr hz ht
      (an' _ ⟨em,axis (rs (sx mx)) hr hr⟩).continuousAt
      (fun ν n _ hx => scaleBack ν n _ (tube_mono sx le_rfl le_rfl hx))
      (inv_ne_zero nl') eq' iq.continuousAt (axisData μ em q (st mq)).1 right
  have cq : ContinuousAt (fun ν => χ ν q) μ :=
    aq.continuousAt.comp (f := fun ν => (ν,q)) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨C₀,sub,o₀,m₀⟩ := _root_.mem_nhds_iff.mp (inter_mem
    ((oc.inter oc').mem_nhds (show μ ∈ C ∩ C' from ⟨mc,mc'⟩)) (cq (op.mem_nhds mp)))
  refine ⟨C₀,N,P,u,d,o₀,m₀,fun _ h => sc (sub h).1.1,on',mn,sn,op,mp,sp,hu,lu,lu',hd,ld,?_⟩
  intro ν hν
  have νΩ := sc (sub hν).1.1
  have h₁ := hit ν (sub hν).1.1
  have h₂ := ret ν (sub hν).1.2
  have image : P ⊆ χ ν '' Y := fun x hx => ⟨_,h₂.1 hx,h₂.2.1 x hx⟩
  exact ⟨(sub hν).2,h₁.1,image,h₁.2.2,h₂.2.2,
    (forward ν νΩ X N u u r r ox sx on' (sn.trans sy)
      hu lu hu lu' hr le_rfl hr le_rfl h₁.1).2 h₁.2.2,
    (reverse ν νΩ P Y z t d d op (sp.trans sx) oy sy
      hz le_rfl ht le_rfl hd ld hd ld image).2 h₂.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
