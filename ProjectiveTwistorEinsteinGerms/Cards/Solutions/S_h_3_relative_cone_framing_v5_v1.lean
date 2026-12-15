module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_cone_framing_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_bridge_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology Matrix

/- The local estimates below use the same scalar multiplication, product
domains and coefficient bounds as the standard Hom normalization in H.4. -/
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

private lemma restrictSec {V B : Set H3ModQ} {d : ℤ} {w : OpModSec}
    (ho : IsOpen B) (h : B ⊆ V) (hw : opModIsAnalytic d (h1SymbolCone V) w) :
    opModIsAnalytic d (h1SymbolCone B) w := by
  have he : opModToH3Set (h1SymbolCone B) = h3ConeDom B := by
    ext p
    have hh : (![p.1 0,p.1 1] : H3ModQ) = p.1 := by ext i; fin_cases i <;> rfl
    change ((![p.1 0,p.1 1] : H3ModQ) ∈ B ∧ p.2 ≠ 0) ↔ (p.1 ∈ B ∧ p.2 ≠ 0)
    rw [hh]
  have hsub : opModToH3Set (h1SymbolCone B) ⊆ opModToH3Set (h1SymbolCone V) :=
    fun _ hp => ⟨h hp.1, hp.2⟩
  exact ⟨fun k hk p hp => hw.1 k hk p ⟨h hp.1,hp.2⟩, by rw [he]; exact ho.prod isOpen_ne,
    fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(hw.2.2.2.2.1 r).1.mono hsub, fun p hp => (hw.2.2.2.2.1 r).2 p (hsub hp)⟩,
    fun K hK hKB => hw.2.2.2.2.2 K hK (hKB.trans hsub)⟩

private lemma principalOne (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {r t : ℝ} {P : F1ZSym} {w : OpModSec}
    (ho : IsOpen V) (hr : 0 < r) (ht : 0 < t)
    (hP : f1ZIsAnalytic 0 (h3Tube V r t) P) (hu : f1FirstUnitClass (h3Tube V r t) P)
    (hw : opModIsAnalytic 0 (h1SymbolCone V) w) {p} (hp : p ∈ h1SymbolCone V) :
    opModPrincipal 0 (h4GermStdModAct P w) p.1 p.2 = opModPrincipal 0 w p.1 p.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,hs⟩ := hB.2.2.1 _ _ (h4c2_isOpen_h3Tube ho r t)
    (h4c2_isConic_h3Tube V r t) (h4c2_isOpen_opCone ho) (stable V) (liftPt hr ht)
  rw [hs P w hP hw p hp]
  exact (congrArg (· * opModPrincipal 0 w p.1 p.2) (hu.2 _ (liftPt hr ht p hp))).trans (one_mul _)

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
    {V : Set H3ModQ} {r t : ℝ} {ψ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec}
    (ho : IsOpen V) (hr : 0 < r) (ht : 0 < t)
    (hψ : ∀ l P, f1ZIsAnalytic l (h3Tube V r t) P → f1ZIsAnalytic l (h3Tube V r t) (ψ P))
    (hF : h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct ψ F) (c : ℂ) :
    h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone V)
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

private lemma anchorAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {V : Set H3ModQ} {w : E → OpModSec} (hw : h4JointModuleFamilyV1 S V 0 w)
    {p} (hp : p ∈ h1SymbolCone V) :
    AnalyticOnNhd ℂ (fun s => opModPrincipal 0 (w s) p.1 p.2) S := by
  let q : H3ModPt := (![p.1.1,p.1.2],p.2)
  intro s hs
  have hh := hw.2.1 0 (s,q) ⟨hs,⟨hp.1,hp.2⟩⟩
  have hf : AnalyticAt ℂ (fun a : E => (a,q)) s := analyticAt_id.prod analyticAt_const
  change AnalyticAt ℂ (fun t : E × H3ModPt => opModToH3Form 0 (w t.1) 0 t.2.1 t.2.2) (s,q) at hh
  simpa only [Function.comp_def,q,opModToH3Form,opModPrincipal,Nat.cast_zero,sub_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Prod.mk.eta] using
    AnalyticAt.comp (f := fun a : E => (a,q)) hh hf

/-- Relative trivialization in the same eight charts as the actual cone
frames. No transition coefficient of a module comparison occurs here. -/
private lemma flatCoordinates (hBridge : T_h_4c2b_hom_bridge_family_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {g : E → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hg : g4IsRelConeLocalSystem S g) :
    ∃ b : E → F1ConeCoverIdx → ℂ, (∀ I, AnalyticOnNhd ℂ (fun s => b s I) S) ∧
      (∀ s ∈ S, ∀ I, b s I ≠ 0) ∧
      ∀ s ∈ S, ∀ I J, ∀ z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
        b s I * g s I J z = b s J := by
  let J : F1ConeCoverIdx := ((false,false),false)
  let z : F1QuadricPt := (Complex.I,Complex.I,Complex.I,Complex.I)
  have hCone : z ∈ f1SkyConeSet := ⟨fun h => Complex.I_ne_zero (congrArg Prod.fst h),rfl⟩
  have hz : ∀ I, z ∈ f1SkyConeSlitDom I := by
    rintro ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;>
      simp [z,f1SkyConeSlitDom,hCone,f1SkyConeSlot,f1SlitPlane]
  obtain ⟨ha,_,_,hn,hc,_⟩ := hBridge E S g J (fun _ => 1) (fun _ => 1)
    hg.2.1 (fun I => hg.2.2 I J z ⟨hz I,hz J⟩) analyticOnNhd_const analyticOnNhd_const
    (fun _ _ => one_ne_zero) (fun _ _ => one_ne_zero)
  exact ⟨fun s I => (g s I J z)⁻¹, ha, fun s hs I => (hn s hs I).1,
    fun s hs I K w hw => (hc s hs I K w hw).1⟩

/-- A single factor at the moving section, after trivializing the two
systems separately. Only the slit label has to be locally fixed. -/
private lemma markedCoordinates (hBridge : T_h_4c2b_hom_bridge_family_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {g h : E → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {J : E → F1ConeCoverIdx} {σ : E → F1QuadricPt} {x y : E → ℂ}
    (hg : g4IsRelConeLocalSystem S g) (hh : g4IsRelConeLocalSystem S h)
    (hJ : ∀ s ∈ S, ∀ᶠ s' in 𝓝 s, J s' = J s)
    (hx : g4IsWholeParamFrame S J σ x) (hy : g4IsWholeParamFrame S J σ y) :
    ∃ (b : E → F1ConeCoverIdx → ℂ) (k : E → ℂ),
      (∀ I, AnalyticOnNhd ℂ (fun s => b s I) S) ∧ (∀ s ∈ S, ∀ I, b s I ≠ 0) ∧
      g4IsRelConeLocalSystemIso S h g (fun s I _ => b s I) ∧
      AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
      g4PreservesWholeFrame S J σ y x (fun s I _ => k s * b s I) := by
  obtain ⟨a,ha,han,hag⟩ := flatCoordinates hBridge hg
  obtain ⟨d,hd,hdn,hdh⟩ := flatCoordinates hBridge hh
  let b := fun s I => a s I / d s I
  have hb (I) : AnalyticOnNhd ℂ (fun s => b s I) S :=
    fun s hs => (ha I s hs).div (hd I s hs) (hdn s hs I)
  have hbn (s) (hs : s ∈ S) (I) : b s I ≠ 0 := div_ne_zero (han s hs I) (hdn s hs I)
  have hbm : AnalyticOnNhd ℂ (fun s => b s (J s)) S := by
    intro s hs
    apply (hb (J s) s hs).congr
    exact (hJ s hs).mono fun t ht => congrArg (b t) ht.symm
  let k := fun s => y s / (b s (J s) * x s)
  have hden (s) (hs : s ∈ S) := mul_ne_zero (hbn s hs (J s)) (hx.2.1 s hs)
  refine ⟨b,k,hb,hbn,⟨?_,fun I _ _ => hb I⟩,
    fun s hs => (hy.2.2 s hs).div ((hbm s hs).mul (hx.2.2 s hs)) (hden s hs),
    fun s hs => div_ne_zero (hy.2.1 s hs) (hden s hs),?_⟩
  · intro s hs
    refine ⟨fun _ _ _ => ⟨1,one_pos,fun _ _ _ => rfl⟩,fun I _ _ => hbn s hs I,?_⟩
    intro I K z hz
    change a s I / d s I * g s I K z = h s I K z * (a s K / d s K)
    rw [div_mul_eq_mul_div, hag s hs I K z hz, ← mul_div_assoc]
    apply (div_eq_div_iff (hdn s hs I) (hdn s hs K)).mpr
    rw [← hdh s hs I K z hz]
    ring
  · intro s hs
    change k s * b s (J s) * x s = y s
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (hden s hs)

/-- The finite refinement can have many windows in a single slit. A scalar
constant on each of them with equal readings on intersections descends by
path connectedness of the actual punctured cone. -/
private lemma sameOnCover (hF : T_f_3_fixed_quantization_and_sky_points_v1)
    {α : Type} (Z : α → Set F1QuadricPt) (a : α → F1QuadricPt) (d : α → ℂ)
    (ho : ∀ i, IsOpen (Z i)) (ha : ∀ i, a i ∈ f1SkyConeSet ∩ Z i)
    (hc : ∀ z ∈ f1SkyConeSet, ∃ i, z ∈ f1SkyConeSet ∩ Z i)
    (he : ∀ i j, ∀ z ∈ (f1SkyConeSet ∩ Z i) ∩ (f1SkyConeSet ∩ Z j), d i = d j)
    (i j : α) : d i = d j := by
  classical
  obtain ⟨γ,hγ,h0,h1,hg⟩ := hF.2.2.2.2.2.2.1.2.2.1 _ (ha i).1 _ (ha j).1
  let A := ⋃ k : α, ⋃ (_ : d k = d i), Z k
  let B := ⋃ k : α, ⋃ (_ : d k ≠ d i), Z k
  have oA : IsOpen A := isOpen_iUnion fun k => isOpen_iUnion fun _ => ho k
  have oB : IsOpen B := isOpen_iUnion fun k => isOpen_iUnion fun _ => ho k
  have sub : γ '' Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨k,_,hk⟩ := hc _ (hg t ht)
    by_cases e : d k = d i
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,e,hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,e,hk⟩)
  by_contra hne
  obtain ⟨z,hz,hA,hB⟩ := (isPreconnected_Icc.image γ hγ.continuousOn) A B oA oB sub
    ⟨a i,⟨0,left_mem_Icc.mpr zero_le_one,h0⟩,mem_iUnion₂.mpr ⟨i,rfl,(ha i).2⟩⟩
    ⟨a j,⟨1,right_mem_Icc.mpr zero_le_one,h1⟩,mem_iUnion₂.mpr ⟨j,Ne.symm hne,(ha j).2⟩⟩
  obtain ⟨k,hk,hzk⟩ := mem_iUnion₂.mp hA
  obtain ⟨l,hl,hzl⟩ := mem_iUnion₂.mp hB
  obtain ⟨t,ht,rfl⟩ := hz
  exact hl ((he l k _ ⟨⟨hg t ht,hzl⟩,⟨hg t ht,hzk⟩⟩).trans hk)

private lemma matchAtRoot {e e' v v' u u' r g h k b b' c c' L R : ℂ}
    (hv : v ≠ 0) (hi : c * e * v = k * b * u) (hj : c' * e' * v' = k * b' * u')
    (hr : r * u = g * u') (hb : b * g = h * b') (hl : L = e * r) (ht : R * v = h * (e' * v')) :
    c * L = c' * R := by
  apply mul_right_cancel₀ hv
  calc
    c * L * v = c * e * v * r := by rw [hl]; ring
    _ = k * (b * (r * u)) := by rw [hi]; ring
    _ = k * (b * g) * u' := by rw [hr]; ring
    _ = h * (c' * e' * v') := by rw [hb,hj]; ring
    _ = c' * R * v := by rw [mul_assoc c' R,ht]; ring

private lemma compareReadings {x y x' y' v v' r h l l' : ℂ}
    (hx : x ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0)
    (he : x * r * v = h * (y * v')) (he' : x' * r * v = h * (y' * v'))
    (hl : x' = l * x) (hl' : y' = l' * y) : l = l' := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hx hr) hv)
  calc
    l * (x * r * v) = x' * r * v := by rw [hl]; ring
    _ = h * (l' * y * v') := by rw [he',hl']
    _ = l' * (x * r * v) := by rw [he]; ring

/-- First solve the scalar cocycle of the two flat lines. Divide out the
local raw root factors, and use the old common semilinearity on a pair
to upgrade that symbol identity to the full module square. The scalar
of any competing Hom is then forced on the connected cone. -/
theorem S_h_3_relative_cone_framing_v5_v1
    (hBridge : T_h_4c2b_hom_bridge_family_v1)
    (hFaith : T_h_4c2b1_faithfulness_and_biholo_v1)
    (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF : T_f_3_fixed_quantization_and_sky_points_v1) :
    T_h_3_relative_cone_framing_v5 := by
  intro E α _ _ _ S I Z V r t anchor g h u v ψ F G τ υ P X Y σ m x y
    U W p read a T semi inv glue localHom carries hg hh hcover hc _hσ hm hJ hx hy hj hf hp
  obtain ⟨b,k,hb,hbn,hiso,hk,hkn,hmark⟩ :=
    markedCoordinates hBridge (J := fun s => I (m s)) hg hh hJ hx hy
  let scale := fun s i => k s * b s (I i) / a s i
  let N := fun s i w => opModSmul (scale s i) (F s i w)
  let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
  have hanc i := (hcover i).2.1
  have ho i := (hcover i).2.2.1
  have hpt i z (hz : z ∈ U i) := (hcover i).2.2.2.2.2.2 z hz
  have hgen i := gen hB (ho i)
  have hfr s (hs : s ∈ S) i z (hz : z ∈ U i) := (hf s hs i).2.2.2 z hz
  have hen s (hs : s ∈ S) i z (hz : z ∈ U i) := (hfr s hs i z hz).2.2.1
  have han s (hs : s ∈ S) i : a s i ≠ 0 := by
    obtain ⟨hu,hv,he,_⟩ := hfr s hs i _ (hanc i)
    exact div_ne_zero (mul_ne_zero he hv) hu
  have ha i : AnalyticOnNhd ℂ (fun s => a s i) S := by
    have h0 := anchorAnalytic (hj i).2.2.1 (hpt i _ (hanc i)).2
    exact fun s hs => ((h0 s hs).mul ((hj i).2.1 s hs)).div ((hj i).1 s hs)
      (hfr s hs i _ (hanc i)).1
  have hsc i : AnalyticOnNhd ℂ (fun s => scale s i) S :=
    fun s hs => ((hk s hs).mul (hb (I i) s hs)).div (ha i s hs) (han s hs i)
  have hsn s (hs : s ∈ S) i : scale s i ≠ 0 :=
    div_ne_zero (mul_ne_zero (hkn s hs) (hbn s hs (I i))) (han s hs i)
  have hNne s (hs : s ∈ S) i z (hz : z ∈ U i) :
      read i z (N s i opModGen0) ≠ 0 := mul_ne_zero (hsn s hs i) (hen s hs i z hz)
  have hNroot s (hs : s ∈ S) i z (hz : z ∈ U i) :
      read i z (N s i opModGen0) * v s i z = k s * b s (I i) * u s i z := by
    change scale s i * read i z (F s i opModGen0) * v s i z = _
    rw [mul_assoc,(hfr s hs i z hz).2.2.2,← mul_assoc,show scale s i * a s i = _ from
      div_mul_cancel₀ (k s * b s (I i)) (han s hs i)]
  have hNsemi s (hs : s ∈ S) i : semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) :=
    scaledSemi hB (ho i) (hcover i).2.2.2.2.1 (hcover i).2.2.2.2.2.1
      (hf s hs i).2.2.1 (hf s hs i).1 (scale s i)
  have hNinv s (hs : s ∈ S) i : inv (V i) (V i) (N s i) (M s i) := by
    obtain ⟨hsemi,⟨hl,hr,he,hscl⟩,_⟩ := hf s hs i
    have hne := hsn s hs i
    refine ⟨?_,?_,?_,?_⟩
    · intro d w hw l z hz
      have hlin := hscl d (scale s i) _ (hsemi.2.2.2.1 d w hw) l z hz
      change (scale s i)⁻¹ * G s i (opModSmul (scale s i) (F s i w)) l z.1 z.2 = _
      rw [hlin]
      change (scale s i)⁻¹ * (scale s i * G s i (F s i w) l z.1 z.2) = _
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, hl d w hw l z hz]
    · intro d w hw
      obtain ⟨hgw,hfg⟩ := hr d w hw
      refine ⟨local_smul _ hgw,?_⟩
      intro l z hz
      have hlin := hsemi.2.2.1 d (scale s i)⁻¹ _ hgw l z hz
      change scale s i * F s i (opModSmul (scale s i)⁻¹ (G s i w)) l z.1 z.2 = _
      rw [hlin]
      change scale s i * ((scale s i)⁻¹ * F s i (G s i w) l z.1 z.2) = _
      rw [← mul_assoc,mul_inv_cancel₀ hne,one_mul,hfg l z hz]
    · intro d w w' hw hw' e l z hz
      exact congrArg ((scale s i)⁻¹ * ·) (he d w w' hw hw' e l z hz)
    · intro d c w hw l z hz
      exact (congrArg ((scale s i)⁻¹ * ·) (hscl d c w hw l z hz)).trans
        (mul_left_comm (scale s i)⁻¹ c _)
  have hNlocal s (hs : s ∈ S) : localHom s (N s) := by
    refine ⟨hNsemi s hs,?_⟩
    intro i j z hz
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := hp s hs i j z hz
    exact (congrArg (scale s i * ·) hl).trans (mul_assoc _ _ _).symm
  have hNcarry s (hs : s ∈ S) : carries s (N s) := by
    let i := m s
    let z := σ s
    have hz : z ∈ U i := hm s hs
    have hd := hfr s hs i z hz
    have hlin := (hNsemi s hs i).2.2.1 0 (x s / u s i z) _ (hgen i) 0 _ (hpt i z hz).2
    change read i z (N s i (opModSmul (x s / u s i z) opModGen0)) = y s / v s i z
    apply (eq_div_iff hd.2.1).mpr
    calc
      _ = (x s / u s i z) * (read i z (N s i opModGen0) * v s i z) :=
        (congrArg (· * v s i z) hlin).trans (mul_assoc _ _ _)
      _ = k s * b s (I i) * ((x s / u s i z) * u s i z) := by
        rw [hNroot s hs i z hz,mul_left_comm]
      _ = y s := by rw [div_mul_cancel₀ _ hd.1]; exact hmark s hs
  have hτne s (hs : s ∈ S) i j z (hz : z ∈ U i ∩ U j) :
      read i z (τ s i j opModGen0) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he,_,_⟩ := hp s hs i j z hz
    have hgz := (hg.2.1 s hs).2.1 (I i) (I j) z
      ⟨(hpt i z hz.1).1,(hpt j z hz.2).1⟩
    intro he0
    exact mul_ne_zero hgz (hfr s hs j z hz.2).1 (he.symm.trans (by rw [he0,zero_mul]))
  have hNglue s (hs : s ∈ S) : glue s (N s) := by
    intro i j z hz
    let A := X s i j z
    let B := Y s i j z
    let L := F s i ∘ τ s i j
    let R := T s i j ∘ F s j
    obtain ⟨hA,hAc,_,hpj,hBo,_,hpi,r₀,t₀,e,f,φ,K,hr₀,ht₀,he,hf',hL,hR,
      ⟨hKl,hKr,hKe,hKs⟩,hP,hunit,hFj,hυ,_,hυs,hτ,hl,htr⟩ := hp s hs i j z hz
    have hln : read i z (L opModGen0) ≠ 0 :=
      hl.symm ▸ mul_ne_zero (hen s hs i z hz.1) (hτne s hs i j z hz)
    obtain ⟨c,hc'⟩ := hFaith.1.2.1 A B r₀ t₀ φ L R K hA hAc ⟨_,hpj.1⟩ hBo hr₀ ht₀
      hL hR hKl hKr hKe hKs ⟨_,hpi,hln⟩
    have hg₀ := gen hB hA
    have hRlead : read i z (R opModGen0) * v s i z =
        h s (I i) (I j) z * (read j z (F s j opModGen0) * v s j z) := by
      have h₀ := principalOne hB hBo he hf' hP hunit (hυ 0 _ (hFj 0 _ hg₀)) hpi
      exact (congrArg (· * v s i z) h₀).trans
        (htr _ ((hf s hs j).1.2.2.2.1 0 _ (hgen j)))
    have hlead : scale s i * read i z (L opModGen0) = scale s j * read i z (R opModGen0) :=
      matchAtRoot (hfr s hs i z hz.1).2.1 (hNroot s hs i z hz.1) (hNroot s hs j z hz.2)
        hτ ((hiso.1 s hs).2.2 (I i) (I j) z ⟨(hpt i z hz.1).1,(hpt j z hz.2).1⟩) hl hRlead
    have hfactor : scale s i = scale s j * c := by
      apply mul_right_cancel₀ hln
      have h₀ : read i z (R opModGen0) = c * read i z (L opModGen0) := hc' 0 _ hg₀ 0 _ hpi
      rw [hlead,h₀,mul_assoc]
    intro d w hw
    have hFw := hFj d w hw
    have htgt := actScalar hB (scale s j) hBo he hf' hP
      (hυ d _ hFw) (hυ d _ (local_smul (scale s j) hFw)) (hυs d _ _ hFw)
    intro l q hq
    apply Eq.trans _ (htgt l q hq).symm
    change scale s i * L w l q.1 q.2 = scale s j * R w l q.1 q.2
    have eq : R w l q.1 q.2 = c * L w l q.1 q.2 := hc' d w hw l q hq
    rw [hfactor,eq,mul_assoc]
  have hRead s (hs : s ∈ S) D (hD : localHom s D) (hd : glue s D)
      i j z (hz : z ∈ U i ∩ U j) :
      read i z (D i opModGen0) * read i z (τ s i j opModGen0) * v s i z =
        h s (I i) (I j) z * (read j z (D j opModGen0) * v s j z) := by
    obtain ⟨hA,_,hAj,_,hBo,_,hpi,_,_,_,_,_,_,_,_,he,hf',_,_,_,hP,hunit,_,hυ,_,_,_,_,htr⟩ :=
      hp s hs i j z hz
    have hDj := (hD.1 j).2.2.2.1 0 _ (hgen j)
    have h₀ := principalOne hB hBo he hf' hP hunit (hυ 0 _ (restrictSec hA hAj hDj)) hpi
    have eq : read i z (D i (τ s i j opModGen0)) = read i z (υ s i j (D j opModGen0)) :=
      (hd i j z hz 0 _ (gen hB hA) 0 _ hpi).trans h₀
    rw [← hD.2 i j z hz,eq,htr _ hDj]
  have hex s (hs : s ∈ S) D (hD : localHom s D) (hd : glue s D) :
      ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
        opModEqOn (W (V i)) (D i w) (opModSmul l (N s i w)) := by
    have hl (i : α) : ∃ l : ℂ, ∀ d w, opModIsAnalytic d (W (V i)) w →
        opModEqOn (W (V i)) (D i w) (opModSmul l (N s i w)) := by
      obtain ⟨_,_,_,hconn,hr,ht,_⟩ := hcover i
      have hq := (hpt i _ (hanc i)).2
      obtain ⟨h1,h2,h3,h4⟩ := hNinv s hs i
      exact hFaith.1.2.1 (V i) (V i) (r i) (t i) (ψ s i) (N s i) (D i) (M s i)
        (ho i) hconn ⟨_,hq.1⟩ (ho i) hr ht (hNsemi s hs i) (hD.1 i) h1 h2 h3 h4
        ⟨_,hq,hNne s hs i _ (hanc i)⟩
    choose l hl using hl
    have he i z (hz : z ∈ U i) :
        read i z (D i opModGen0) = l i * read i z (N s i opModGen0) :=
      hl i 0 _ (hgen i) 0 _ (hpt i z hz).2
    have hcst i j z (hz : z ∈ U i ∩ U j) : l i = l j :=
      compareReadings (hNne s hs i z hz.1) (hτne s hs i j z hz) (hfr s hs i z hz.1).2.1
        (hRead s hs _ (hNlocal s hs) (hNglue s hs) i j z hz)
        (hRead s hs D hD hd i j z hz) (he i z hz.1) (he j z hz.2)
    refine ⟨l (m s),?_,?_⟩
    · intro i d w hw
      rw [sameOnCover hF Z anchor l (fun i => (hcover i).1) hanc hc hcst (m s) i]
      exact hl i d w hw
    · intro l' hl'
      apply mul_right_cancel₀ (hNne s hs (m s) _ (hm s hs))
      exact (hl' (m s) 0 _ (hgen _) 0 _ (hpt _ _ (hm s hs)).2).symm.trans
        (he _ _ (hm s hs))
  refine ⟨b,k,hiso,hk,hkn,hmark,?_,?_,hex,?_,?_,?_⟩
  · intro i
    refine ⟨ha i,hsc i,?_⟩
    intro d w hw
    obtain ⟨hFw,hGw⟩ := (hj i).2.2.2 d w hw
    exact ⟨joint_smul (hsc i) hFw,joint_smul (c := fun s => (scale s i)⁻¹)
      (fun s hs => (hsc i s hs).inv (hsn s hs i)) hGw⟩
  · intro s hs
    exact ⟨fun i => ⟨hsn s hs i,hNsemi s hs i,hNinv s hs i,hNroot s hs i⟩,
      hNlocal s hs,hNglue s hs,hNcarry s hs⟩
  · intro s hs D hD hd hcar
    obtain ⟨l,hl,_⟩ := hex s hs D hD hd
    let i := m s
    let z := σ s
    let w := opModSmul (x s / u s i z) opModGen0
    have hz : z ∈ U i := hm s hs
    have e : read i z (D i w) = l * read i z (N s i w) :=
      hl i 0 _ (local_smul _ (hgen i)) 0 _ (hpt i z hz).2
    have e₁ : read i z (D i w) = y s / v s i z := hcar
    have e₂ : read i z (N s i w) = y s / v s i z := hNcarry s hs
    have el : l = 1 := by
      apply mul_right_cancel₀ (div_ne_zero (hy.2.1 s hs) (hfr s hs i z hz).2.1)
      rw [one_mul,← e₂,← e,e₁,e₂]
    intro j d w' hw' l' q hq
    exact (hl j d w' hw' l' q hq).trans
      ((congrArg (· * N s j w' l' q.1 q.2) el).trans (one_mul _))
  · intro D hD hanD
    have hc₀ : f1CalibratedConePt ∈ f1SkyConeSet := hF.2.2.2.2.2.2.2.1.2.1.1
    obtain ⟨i,_⟩ := hc _ hc₀
    let l := fun s => read i (anchor i) (D s i opModGen0) / read i (anchor i) (N s i opModGen0)
    have hden : AnalyticOnNhd ℂ (fun s => read i (anchor i) (N s i opModGen0)) S :=
      (hsc i).mul (anchorAnalytic (hj i).2.2.1 (hpt i _ (hanc i)).2)
    refine ⟨l,fun s hs => (hanD i s hs).div (hden s hs) (hNne s hs i _ (hanc i)),?_⟩
    intro s hs
    obtain ⟨c,hc',_⟩ := hex s hs _ (hD s hs).1 (hD s hs).2
    have e : l s = c := (div_eq_iff (hNne s hs i _ (hanc i))).mpr
      (hc' i 0 _ (hgen i) 0 _ (hpt i _ (hanc i)).2)
    rw [e]
    exact hc'
  · intro l hl s hs
    apply mul_right_cancel₀ (hbn s hs (I (m s)))
    apply mul_right_cancel₀ (hx.2.1 s hs)
    exact (hl s hs).trans (hmark s hs).symm

end ProjectiveTwistorEinsteinGerms.Cards
end
