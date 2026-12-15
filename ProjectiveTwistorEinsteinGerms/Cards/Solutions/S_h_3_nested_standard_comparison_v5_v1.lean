module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_nested_standard_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_refined_root_descent_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology Matrix

/- The filtered scalar action and joint estimates below use the local
standard-action argument of the relative cone framing proof. -/
private theorem local_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]
        ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem joint_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v : E → OpModSec} {c : E → ℂ}
    (hc : AnalyticOnNhd ℂ c Ω) (hv : h4JointModuleFamilyV1 Ω V d v) :
    h4JointModuleFamilyV1 Ω V d (fun μ => opModSmul (c μ) (v μ)) := by
  refine ⟨fun μ hμ => local_smul (c μ) (hv.1 μ hμ),?_,?_⟩
  · intro r x hx
    exact ((hc x.1 hx.1).comp analyticAt_fst).mul (hv.2.1 r x hx)
  · intro K W hKc hK hWc hW
    obtain ⟨L,hL⟩ := hKc.exists_bound_of_continuousOn (hc.continuousOn.mono hK)
    obtain ⟨M,A,hM,hA,hvbd⟩ := hv.2.2 K W hKc hK hWc hW
    let L' := max L 0
    have hL' : 0 ≤ L' := le_max_right _ _
    have hLM := mul_nonneg hL' hM
    refine ⟨L' * M,A,hLM,hA,fun μ hμ => ⟨hLM,hA,?_⟩⟩
    intro r z hz
    have hb := (hvbd μ hμ).2.2 r z hz
    change ‖c μ * opModToH3Form d (v μ) r z.1 z.2‖ ≤ L' * M * A ^ r * (r.factorial : ℝ)
    rw [norm_mul]
    calc
      _ ≤ L' * (M * A ^ r * (r.factorial : ℝ)) :=
        mul_le_mul ((hL μ hμ).trans (le_max_left _ _)) hb (norm_nonneg _) hL'
      _ = _ := by ring

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩


private lemma stable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma liftPt {V : Set H3ModQ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0,p.1.1,p.1.2], ![p.2,0,0]) : F1PhasePt) ∈ h3Tube V r t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hr,ht]

private lemma gen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (h4c2_isOpen_opCone hV) (stable V)

private lemma actScalar (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {r t : ℝ} {P : F1ZSym} {w w' : OpModSec} {l d : ℤ} (c : ℂ)
    (ho : IsOpen V) (hr : 0 < r) (ht : 0 < t) (hP : f1ZIsAnalytic l (h3Tube V r t) P)
    (hw : opModIsAnalytic d (h1SymbolCone V) w) (hw' : opModIsAnalytic d (h1SymbolCone V) w')
    (he : opModEqOn (h1SymbolCone V) w' (opModSmul c w)) :
    opModEqOn (h1SymbolCone V) (h4GermStdModAct P w') (opModSmul c (h4GermStdModAct P w)) := by
  obtain ⟨hc,_,_,_,_,_,_,hs,_⟩ := hB.2.2.1 _ _ (h4c2_isOpen_h3Tube ho r t)
    (h4c2_isConic_h3Tube V r t) (h4c2_isOpen_opCone ho) (stable V) (liftPt hr ht)
  have e := hc l d P P _ _ hP hP hw' (local_smul c hw) (fun _ _ _ => rfl) he
  exact fun k p hp => (e k p hp).trans (hs l d c P w hP hw k p hp)

private lemma scaledSemi (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V X : Set H3ModQ} {r t a b : ℝ} {ψ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec}
    (ho : IsOpen V) (hr : 0 < r) (ht : 0 < t)
    (hψ : ∀ l P, f1ZIsAnalytic l (h3Tube X a b) P → f1ZIsAnalytic l (h3Tube V r t) (ψ P))
    (hF : h4IsOpModSemiOn (h3Tube X a b) (h1SymbolCone X) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct ψ F) (c : ℂ) :
    h4IsOpModSemiOn (h3Tube X a b) (h1SymbolCone X) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct ψ (fun w => opModSmul c (F w)) := by
  obtain ⟨hc,ha,hs,hv,hm⟩ := hF
  refine ⟨fun d w w' hw hw' h k p hp => congrArg (c * ·) (hc d w w' hw hw' h k p hp),
    ?_,?_,fun d w hw => local_smul c (hv d w hw),?_⟩
  · intro d w w' hw hw' k p hp
    exact (congrArg (c * ·) (ha d w w' hw hw' k p hp)).trans (mul_add _ _ _)
  · intro d b w hw k p hp
    exact (congrArg (c * ·) (hs d b w hw k p hp)).trans (mul_left_comm c b _)
  · intro l d P w hP hw k p hp
    have hFw := hv d w hw
    have e := actScalar hB c ho hr ht (hψ l P hP) hFw (local_smul c hFw) (fun _ _ _ => rfl)
    exact (congrArg (c * ·) (hm l d P w hP hw k p hp)).trans (e k p hp).symm


private lemma readDegreeZero {Y : Set H3ModQ} {v : OpModSec}
    (hv : opModIsAnalytic 0 (h1SymbolCone Y) v) {p : (ℂ × ℂ) × ℂ}
    (h : p ∈ h1SymbolCone Y) :
    opModPrincipal 0 v p.1 1 = opModPrincipal 0 v p.1 p.2 := by
  have hm : ((![p.1.1,p.1.2] : H3ModQ), (1 : ℂ)) ∈ opModToH3Set (h1SymbolCone Y) :=
    ⟨h.1,one_ne_zero⟩
  have e := (hv.2.2.2.2.1 0).2 _ hm p.2 h.2
  rw [mul_one,Nat.cast_zero,sub_self,zpow_zero,one_mul] at e
  exact e.symm

private theorem semiId {V : Set H3ModQ} (r t : ℝ) :
    h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct id id :=
  ⟨fun _ _ _ _ _ e => e,fun _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ => rfl,
    fun _ _ h => h,fun _ _ _ _ _ _ _ _ _ => rfl⟩

private theorem scaleSemi (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (a : ℂ) :
    h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct id (opModSmul a) :=
  scaledSemi hB hV hr ht (fun _ _ h => h) (semiId r t) a

private theorem endScalar (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF : T_h_4c2b1_faithfulness_and_biholo_v1)
    {V : Set H3ModQ} (ho : IsOpen V) (hc : IsPreconnected V)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {D : OpModSec → OpModSec} (hD : h4IsOpModSemiOn (h3Tube V r t)
      (h1SymbolCone V) (h1SymbolCone V) h4GermStdModAct h4GermStdModAct id D)
    {p} (hp : p ∈ h1SymbolCone V) :
    ∀ d w, opModIsAnalytic d (h1SymbolCone V) w →
      opModEqOn (h1SymbolCone V) (D w) (opModSmul (opModPrincipal 0 (D opModGen0) p.1 p.2) w) := by
  obtain ⟨a,ha⟩ := hF.1.2.1 V V r t id id D id ho hc ⟨_,hp.1⟩ ho hr ht (semiId r t) hD
    (fun _ _ _ _ _ _ => rfl) (fun _ _ h => ⟨h,fun _ _ _ => rfl⟩)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => rfl)
    ⟨p,hp,show (1 : ℂ) ≠ 0 from one_ne_zero⟩
  have eq : opModPrincipal 0 (D opModGen0) p.1 p.2 = a * 1 := ha 0 _ (gen hB ho) 0 _ hp
  rw [eq,mul_one]
  exact ha

private lemma moving_presented_joint_of_eqOn
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (han : ∀ μ ∈ Ω, opModIsAnalytic d (h1SymbolCone V) (v μ))
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (v μ) (w μ))
    (hw : h4JointModuleFamilyV1 Ω V d w) :
    h4JointModuleFamilyV1 Ω V d v := by
  have hDom : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hCoeff (μ : E) (hμ : μ ∈ Ω) (p : H3ModPt) (hp : p ∈ h3ConeDom V) (r : ℕ) :
      opModToH3Form d (v μ) r p.1 p.2 = opModToH3Form d (w μ) r p.1 p.2 := by
    have hp' : ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V := by
      change (![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0
      have heq : (![p.1 0,p.1 1] : H3ModQ) = p.1 := by
        funext i
        fin_cases i <;> rfl
      rwa [heq]
    exact he μ hμ (d - (r : ℤ)) _ hp'
  refine ⟨han, ?_, ?_⟩
  · intro r p hp
    exact (hw.2.1 r p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ h3ConeDom V, (hΩ.prod hDom).mem_nhds hp, fun y hy => (hCoeff y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K W hK hKs hW hWs
    obtain ⟨M,A,hM,hA,hb⟩ := hw.2.2 K W hK hKs hW hWs
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,fun r p hp => ?_⟩⟩
    change ‖opModToH3Form d (v μ) r p.1 p.2‖ ≤ _
    rw [hCoeff μ (hKs hμ) p (hWs hp) r]
    exact (hb μ hμ).2.2 r p hp

private lemma parent_jets (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (v μ) (w μ)) :
    ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom V, h5JetEq n y
      (fun x : E × H3ModPt => opModToH3Form d (v x.1) r x.2.1 x.2.2)
      (fun x => opModToH3Form d (w x.1) r x.2.1 x.2.2) := by
  have ho : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  intro r n y hy
  apply (jets (E × H3ModPt) ℂ ℂ).2.1 n y _ _ (hv.2.1 r y hy)
  filter_upwards [(hΩ.prod ho).mem_nhds hy] with z hz
  have hp : ((z.2.1 0,z.2.1 1),z.2.2) ∈ h1SymbolCone V := by
    change (![z.2.1 0,z.2.1 1] : H3ModQ) ∈ V ∧ z.2.2 ≠ 0
    rw [show (![z.2.1 0,z.2.1 1] : H3ModQ) = z.2.1 by ext j; fin_cases j <;> rfl]
    exact hz.2
  exact he _ hz.1 (d - (r : ℤ)) _ hp

private theorem rootSq {e u v r J : ℂ} (hv : v ≠ 0) (he : e * v = r * u)
    (hs : r ^ 2 * u ^ 2 = J * v ^ 2) : e ^ 2 = J := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hv)
  rw [← mul_pow,he,mul_pow,hs]

private theorem rootComp {e f g u v w r t z : ℂ} (hw : w ≠ 0)
    (he : e * v = r * u) (hf : f * w = t * v) (hg : g * w = z * u) (hh : r * t = z) :
    e * f = g := by
  apply mul_right_cancel₀ hw
  rw [mul_assoc,hf,hg,← hh,mul_left_comm e t,he,mul_left_comm t r, mul_assoc r t]

private theorem rawEdge {a b e f r q u v w z : ℂ}
    (hv : v ≠ 0) (hz : z ≠ 0) (he : e * w = r * u) (hf : f * z = q * v)
    (h : a * e = f * b) : a * u / v * r = q * (b * w / z) := by
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  apply (div_eq_div_iff hv hz).mpr
  calc
    _ = a * (r * u) * z := by ring
    _ = (a * e) * w * z := by rw [← he,mul_assoc a e w]
    _ = b * w * (f * z) := by rw [h]; ring
    _ = _ := by rw [hf]; ring

private theorem scalarMark {a b e f x y x' y' : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0)
    (he : a * e = f * b) (h : x = e * x') (h' : y = f * y') :
    y / (a * x) = y' / (b * x') := by
  apply (div_eq_div_iff (mul_ne_zero ha hx) (mul_ne_zero hb hx')).mpr
  rw [h,h',← mul_assoc a e,he]
  ring

/-- Use the actual ratio of leading symbols on connected subcharts
to construct the geometric comparison. On every paired overlap rigidity
of the standard module then gives the full equality in all orders. -/
theorem S_h_3_nested_standard_comparison_v5_v1
    (hRoot : T_h_3_refined_root_descent_v5)
    (hFaith : T_h_4c2b1_faithfulness_and_biholo_v1)
    (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hJets : T_h_5_finite_analytic_jets_v1) :
    T_h_3_nested_standard_comparison_v5 := by
  classical
  intro E α _ _ S Z o I V anchor A B τ υ R Q J u v σ x y
    U W p read lead e f semi localHom glue carries framed roots eqMap
    hS hcov hfull hσ hσm hx hy hu hv hpair
  have hpt i z (hz : z ∈ U i) := ((hcov i).2.2.2.2.2 z hz).2
  have hanc i := (hcov i).2.1
  have ho i := (hcov i).2.2.2.1
  have hc i := (hcov i).2.2.2.2.1
  have hg i := gen hB (ho i)
  have hru s (hs : s ∈ S) i j z (hz : z ∈ U i ∩ U j) := (hu.2.1 s hs i j).2.1 z hz
  have hrv s (hs : s ∈ S) i j z (hz : z ∈ U i ∩ U j) := (hv.2.1 s hs i j).2.1 z hz
  let c := fun s i j z => e s i j z / f s i j z
  obtain ⟨b,hba,hb⟩ := hRoot S Z o c hS
    (fun i => ⟨(hcov i).1,⟨_,hanc i⟩,(hcov i).2.2.1⟩) hfull (by
      intro s hs i j
      refine ⟨(hu.2.1 s hs i j).1.div (hv.2.1 s hs i j).1
        (fun z hz => (hrv s hs i j z hz).1),?_,?_⟩
      · intro z hz
        obtain ⟨_,he,heq⟩ := hru s hs i j z hz
        obtain ⟨hn,hf,hfq⟩ := hrv s hs i j z hz
        have he' := rootSq (hu.1 s hs j z hz.2).1 he heq
        have hf' := rootSq (hv.1 s hs j z hz.2).1 hf hfq
        dsimp only [c]
        rw [div_pow,he',← hf',div_self (pow_ne_zero 2 hn)]
      · intro l z hz
        have hil : z ∈ U i ∩ U l := ⟨hz.1.1,hz.2⟩
        have hjl : z ∈ U j ∩ U l := ⟨hz.1.2,hz.2⟩
        dsimp only [c]
        rw [div_mul_div_comm,
          rootComp (hu.1 s hs l z hz.2).1 (hru s hs i j z hz.1).2.1
            (hru s hs j l z hjl).2.1 (hru s hs i l z hil).2.1 ((hu.2.1 s hs i j).2.2 l z hz),
          rootComp (hv.1 s hs l z hz.2).1 (hrv s hs i j z hz.1).2.1
            (hrv s hs j l z hjl).2.1 (hrv s hs i l z hil).2.1 ((hv.2.1 s hs i j).2.2 l z hz)])
    (fun i j z hz => (hu.2.2 i j z hz).div (hv.2.2 i j z hz)
      (fun s hs => (hrv s hs i j z hz).1))
  have hbn s (hs : s ∈ S) i : b s i ≠ 0 := by
    intro he
    have h := (hb s hs).2.1 i
    simp [he] at h
  have hed s (hs : s ∈ S) i j z (hz : z ∈ U i ∩ U j) :
      b s i * e s i j z = f s i j z * b s j := by
    have h : b s i * (e s i j z / f s i j z) = b s j := (hb s hs).2.2.1 i j z hz
    rw [← mul_div_assoc] at h
    exact ((div_eq_iff (hrv s hs i j z hz).1).mp h).trans (mul_comm _ _)
  let ratio := fun i s => y s i / (b s i * x s i)
  have rat s (hs : s ∈ S) i j (hz : σ s ∈ U i ∩ U j) : ratio i s = ratio j s :=
    scalarMark (hbn s hs i) (hbn s hs j) (hx.1 s hs i hz.1).1
      (hx.1 s hs j hz.2).1 (hed s hs i j _ hz) (hx.2 s hs i j hz) (hy.2 s hs i j hz)
  let m := fun s => if h : s ∈ S then (hfull _ (hσm h)).choose else o
  have hm s (hs : s ∈ S) : σ s ∈ U (m s) := by
    simpa only [m,dite_eq_left hs] using (hfull _ (hσm hs)).choose_spec
  let k := fun s => ratio (m s) s
  have hkn s (hs : s ∈ S) : k s ≠ 0 :=
    div_ne_zero (hy.1 s hs _ (hm s hs)).1
      (mul_ne_zero (hbn s hs _) (hx.1 s hs _ (hm s hs)).1)
  have hka : AnalyticOnNhd ℂ k S := by
    intro s hs
    let i := m s
    have hz : σ s ∈ U i := hm s hs
    have hr : AnalyticAt ℂ (ratio i) s := (hy.1 s hs i hz).2.div
      (((hba i).1 s hs).mul (hx.1 s hs i hz).2)
      (mul_ne_zero (hbn s hs i) (hx.1 s hs i hz).1)
    apply hr.congr
    filter_upwards [hS.mem_nhds hs,(hσ s hs).continuousAt.eventually
      ((hcov i).1.eventually_mem hz.2)] with t ht ht'
    exact rat t ht i _ ⟨⟨hσm ht,ht'⟩,hm t ht⟩
  let scale := fun s i => k s * b s i
  let G := fun s i => opModSmul (b s i)
  let N := fun s i => opModSmul (scale s i)
  let M := fun s i => opModSmul (scale s i)⁻¹
  have hsa i : AnalyticOnNhd ℂ (fun s => scale s i) S :=
    fun s hs => (hka s hs).mul ((hba i).1 s hs)
  have hsn s (hs : s ∈ S) i : scale s i ≠ 0 := mul_ne_zero (hkn s hs) (hbn s hs i)
  have hmark s (hs : s ∈ S) i (hi : σ s ∈ U i) : scale s i * x s i = y s i := by
    have h : k s = ratio i s := rat s hs _ i ⟨hm s hs,hi⟩
    dsimp only [scale]
    rw [h,mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (hbn s hs i) (hx.1 s hs i hi).1)
  have hinv s (hs : s ∈ S) i w : M s i (N s i w) = w ∧ N s i (M s i w) = w := by
    constructor
    · funext l q t
      exact inv_mul_cancel_left₀ (hsn s hs i) _
    · funext l q t
      exact mul_inv_cancel_left₀ (hsn s hs i) _
  have baseHom (l : α → ℂ) : localHom (fun i => opModSmul (l i)) :=
    fun _ _ h _ _ => ⟨1,1,one_pos,one_pos,scaleSemi hB h one_pos one_pos _⟩
  have plumb s (hs : s ∈ S) i j z (hz : z ∈ U i ∩ U j) :
      ∃ l : ℂ, b s i = b s j * l ∧
        ∀ d w, opModIsAnalytic d (W (A s i j z)) w →
          opModEqOn (W (B s i j z)) (υ s i j z w) (opModSmul l (τ s i j z w)) := by
    obtain ⟨hao,hac,_,hpj,hbo,_,_,hpi,r,t,φ,hr,ht,hτ,hυ,pair⟩ := hpair s hs i j z hz
    rcases pair with ⟨b₁,c₁,ψ,K,_,_,hK,hL,hR⟩ | ⟨Y',b₁,c₁,ho',sub,hb₁,hc₁,app,wide,uniq⟩
    · obtain ⟨l,hl⟩ := hFaith.1.2.1 _ _ r t φ _ _ K hao hac ⟨_,hpj.1⟩ hbo hr ht hτ hυ
        hL (fun d w hw => ⟨hK.2.2.2.1 d w hw,hR d w hw⟩) hK.1 hK.2.2.1
        ⟨_,hpi,(hru s hs i j z hz).1⟩
      refine ⟨l,?_,hl⟩
      have he : f s i j z = l * e s i j z := hl 0 _ (gen hB hao) 0 _ hpi
      apply mul_right_cancel₀ (hru s hs i j z hz).1
      rw [hed s hs i j z hz,he]
      ring
    · let l := b s j / b s i
      have he : l * f s i j z = e s i j z := by
        dsimp only [l]
        rw [div_mul_eq_mul_div, mul_comm (b s j), ← hed s hs i j z hz,
          mul_comm (b s i), mul_div_cancel_right₀ _ (hbn s hs i)]
      have n : l ≠ 0 := div_ne_zero (hbn s hs j) (hbn s hs i)
      have uniq' := uniq _ (scaledSemi hB ho' hb₁ hc₁ app wide l) (by
        change l * opModPrincipal 0 (υ s i j z opModGen0) (p i z).1 1 = _
        rw [readDegreeZero (hυ.2.2.2.1 0 _ (gen hB hao)) hpi]
        exact he)
      refine ⟨l⁻¹,?_,?_⟩
      · simp only [l,inv_div]
        exact (mul_div_cancel₀ _ (hbn s hs j)).symm
      intro d w hw k' q hq
      change υ s i j z w k' q.1 q.2 = l⁻¹ * τ s i j z w k' q.1 q.2
      have eq : l * υ s i j z w k' q.1 q.2 = τ s i j z w k' q.1 q.2 :=
        uniq' d w hw k' q hq
      rw [← eq,inv_mul_cancel_left₀ n]
  have glued s (hs : s ∈ S) (a : ℂ) : glue τ υ s (fun i => opModSmul (a * b s i)) := by
    intro i j z hz d w hw
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hυ,_⟩ := hpair s hs i j z hz
    obtain ⟨l,he,hl⟩ := plumb s hs i j z hz
    intro r q hq
    apply Eq.trans _ (hυ.2.2.1 d (a * b s j) w hw r q hq).symm
    change a * b s i * _ = a * b s j * υ s i j z w r q.1 q.2
    have e' : υ s i j z w r q.1 q.2 = l * τ s i j z w r q.1 q.2 := hl d w hw r q hq
    rw [he,e']
    ring
  have hreverse s (hs : s ∈ S) : glue υ τ s (M s) := by
    intro i j z hz d w hw
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hτ,_⟩ := hpair s hs i j z hz
    obtain ⟨l,he,hl⟩ := plumb s hs i j z hz
    have eq : scale s i = scale s j * l := by dsimp [scale]; rw [he,mul_assoc]
    intro r q hq
    apply Eq.trans _ (hτ.2.2.1 d (scale s j)⁻¹ w hw r q hq).symm
    change (scale s i)⁻¹ * υ s i j z w r q.1 q.2 = (scale s j)⁻¹ * τ s i j z w r q.1 q.2
    have e' : υ s i j z w r q.1 q.2 = l * τ s i j z w r q.1 q.2 := hl d w hw r q hq
    have el : l ≠ 0 := right_ne_zero_of_mul (eq ▸ hsn s hs i : scale s j * l ≠ 0)
    rw [eq,e',mul_inv_rev, mul_assoc, mul_left_comm l⁻¹, inv_mul_cancel_left₀ el]
  let coef := fun (D : α → OpModSec → OpModSec) i => read i (anchor i) (D i opModGen0)
  have hDread D (hD : localHom D) : eqMap D (fun i => opModSmul (coef D i)) := by
    intro i X hX hXc hsub d w hw
    obtain ⟨r,t,hr,ht,he⟩ := hD i _ (ho i) (hc i) Subset.rfl
    have hv' := endScalar hB hFaith (ho i) (hc i) hr ht he (hpt i _ (hanc i))
    obtain ⟨r',t',hr',ht',he'⟩ := hD i X hX hXc hsub
    intro l q hq
    have hp : q ∈ W (V i) := ⟨hsub hq.1,hq.2⟩
    have eq : opModPrincipal 0 (D i opModGen0) q.1 q.2 = coef D i * 1 :=
      hv' 0 _ (hg i) 0 q hp
    have hq' := endScalar hB hFaith hX hXc hr' ht' he' hq d w hw l q hq
    rw [eq,mul_one] at hq'
    exact hq'
  have hclass s (hs : s ∈ S) D (hD : localHom D) (hd : glue τ υ s D) :
      ∀ i, coef D i = coef D o * b s i := by
    apply ((hb s hs).2.2.2 (coef D) ?_).1
    intro i j z hz
    obtain ⟨hao,hac,ha,_,hbo,hbc,hb',hpi,_,_,_,_,_,hτ,hυ,_⟩ := hpair s hs i j z hz
    have hgen := gen hB hao
    have hτg := hτ.2.2.2.1 0 _ hgen
    obtain ⟨r,t,_,_,hmj⟩ := hD j _ hao hac ha
    have h₁ := hDread D hD i _ hbo hbc hb' 0 _ hτg 0 _ hpi
    have h₂ := hDread D hD j _ hao hac ha 0 _ hgen
    have h₃ := hυ.1 0 _ _ (hmj.2.2.2.1 0 _ hgen) (local_smul (coef D j) hgen) h₂ 0 _ hpi
    have h₄ := hυ.2.2.1 0 (coef D j) _ hgen 0 _ hpi
    have h₅ : coef D i * e s i j z = coef D j * f s i j z :=
      h₁.symm.trans ((hd i j z hz 0 _ hgen 0 _ hpi).trans (h₃.trans h₄))
    change coef D i * (e s i j z / f s i j z) = coef D j
    rw [← mul_div_assoc,h₅,mul_div_cancel_right₀ _ (hrv s hs i j z hz).1]
  have hline s (hs : s ∈ S) D (hD : localHom D) (hd : glue τ υ s D) :
      eqMap D (fun i w => opModSmul (coef D o / k s) (N s i w)) := by
    intro i X hX hXc hsub d w hw l q hq
    apply (hDread D hD i X hX hXc hsub d w hw l q hq).trans
    change coef D i * w l q.1 q.2 = coef D o / k s * (k s * b s i * w l q.1 q.2)
    rw [hclass s hs D hD hd i, ← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (hkn s hs)]
  have unique s (hs : s ∈ S) D (hD : localHom D) (hd : glue τ υ s D) (hcar : carries s D) :
      eqMap D (N s) := by
    let i := m s
    have hi : σ s ∈ U i := hm s hs
    have eq := hDread D hD i _ (ho i) (hc i) Subset.rfl 0 _
      (local_smul (x s i) (hg i)) 0 _ (hpt i _ hi)
    have he : coef D i * (x s i * 1) = y s i := eq.symm.trans (hcar i hi)
    rw [mul_one,← hmark s hs i hi,hclass s hs D hD hd i] at he
    have he' : coef D o = k s := mul_right_cancel₀ (hbn s hs i)
      (mul_right_cancel₀ (hx.1 s hs i hi).1 he)
    intro j X hX hXc hsub d w hw l q hq
    apply (hDread D hD j X hX hXc hsub d w hw l q hq).trans
    change coef D j * w l q.1 q.2 = scale s j * w l q.1 q.2
    rw [hclass s hs D hD hd j,he']
  refine ⟨b,k,?_,hka,?_,?_,?_⟩
  · intro i
    refine ⟨(hba i).1,hsa i,?_⟩
    intro z hz s hs
    exact (((hba i).1 s hs).mul (hu.1 s hs i z hz).2).div
      (hv.1 s hs i z hz).2 (hv.1 s hs i z hz).1
  · intro s hs
    have hgg : glue τ υ s (G s) := by
      simpa only [G,one_mul] using glued s hs 1
    refine ⟨(hb s hs).1,hkn s hs,?_,baseHom _,hgg,baseHom _,baseHom _,glued s hs (k s),
      hreverse s hs,?_,hinv s hs,?_,unique s hs⟩
    · intro i
      refine ⟨(hb s hs).2.1 i,hsn s hs i,?_,?_,?_⟩
      · intro z hz
        change (b s i * u s i z / v s i z) ^ 2 * v s i z ^ 2 = u s i z ^ 2
        rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 (hv.1 s hs i z hz).1),
          mul_pow,(hb s hs).2.1 i,one_mul]
      · intro z hz j hj
        exact rawEdge (hv.1 s hs i z hz).1 (hv.1 s hs j z hj).1
          (hru s hs i j z ⟨hz,hj⟩).2.1 (hrv s hs i j z ⟨hz,hj⟩).2.1 (hed s hs i j z ⟨hz,hj⟩)
      · intro hz
        refine ⟨hmark s hs i hz,?_⟩
        change scale s i ^ 2 = 1 ↔ y s i ^ 2 = x s i ^ 2
        rw [← hmark s hs i hz,mul_pow (scale s i) (x s i) 2]
        exact ⟨fun h => by rw [h,one_mul],
          fun h => mul_right_cancel₀ (pow_ne_zero 2 (hx.1 s hs i hz).1) (h.trans (one_mul _).symm)⟩
    · intro i hi
      change scale s i * (x s i * 1) = y s i
      rw [mul_one,hmark s hs i hi]
    · intro D hD hd
      refine ⟨coef D o / k s,hline s hs D hD hd,?_⟩
      intro l hl
      have he : coef D o = l * (scale s o * 1) :=
        hl o _ (ho o) (hc o) Subset.rfl 0 _ (hg o) 0 _ (hpt o _ (hanc o))
      dsimp only [scale] at he
      rw [(hb s hs).1,mul_one,mul_one] at he
      exact ((div_eq_iff (hkn s hs)).mpr he).symm
  · intro D hD ha
    exact ⟨fun s => coef (D s) o / k s,fun s hs => (ha s hs).div (hka s hs) (hkn s hs),
      fun s hs => hline s hs _ (hD s hs).1 (hD s hs).2⟩
  intro i X hX hXc hsub d w hw
  have hN : h4JointModuleFamilyV1 S X d (fun s => N s i (w s)) := joint_smul (hsa i) hw
  have hM : h4JointModuleFamilyV1 S X d (fun s => M s i (w s)) :=
    joint_smul (c := fun s => (scale s i)⁻¹) (fun s hs => (hsa i s hs).inv (hsn s hs i)) hw
  refine ⟨hN,hM,?_⟩
  intro D F hD
  have hDloc s (hs : s ∈ S) := (hD s hs).1 i X hX hXc hsub
  have hFloc s (hs : s ∈ S) := (hD s hs).2.2.2.1 i X hX hXc hsub
  have hDa s (hs : s ∈ S) d' w' (hw' : opModIsAnalytic d' (W X) w') :
      opModIsAnalytic d' (W X) (D s i w') := by
    obtain ⟨_,_,_,_,he⟩ := hDloc s hs
    exact he.2.2.2.1 _ _ hw'
  have eq s (hs : s ∈ S) := unique s hs _ (hD s hs).1 (hD s hs).2.1
    (hD s hs).2.2.1 i X hX hXc hsub
  have eqD s (hs : s ∈ S) := eq s hs d _ (hw.1 s hs)
  have eqF s (hs : s ∈ S) : opModEqOn (W X) (F s i (w s)) (M s i (w s)) := by
    obtain ⟨_,_,_,_,hf⟩ := hFloc s hs
    have hm' := hM.1 s hs
    have hdm : opModEqOn (W X) (D s i (M s i (w s))) (w s) := by
      have h := eq s hs d _ hm'
      rw [(hinv s hs i (w s)).2] at h
      exact h
    have h₁ := hf.1 d _ _ (hDa s hs d _ hm') (hw.1 s hs) hdm
    have h₂ := (hD s hs).2.2.2.2 d _ hm'
    exact fun l q hq => (h₁ l q hq).symm.trans (h₂ l q hq)
  have hDj := moving_presented_joint_of_eqOn hS hX
    (fun s hs => hDa s hs d _ (hw.1 s hs)) eqD hN
  have hFj : h4JointModuleFamilyV1 S X d (fun s => F s i (w s)) := by
    refine moving_presented_joint_of_eqOn hS hX ?_ eqF hM
    intro s hs
    obtain ⟨_,_,_,_,hf⟩ := hFloc s hs
    exact hf.2.2.2.1 d _ (hw.1 s hs)
  exact ⟨hDj,hFj,fun r n z hz =>
    ⟨parent_jets hJets hS hX hDj eqD r n z hz,parent_jets hJets hS hX hFj eqF r n z hz⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
