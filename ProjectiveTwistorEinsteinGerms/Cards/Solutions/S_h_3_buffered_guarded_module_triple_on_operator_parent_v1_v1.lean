module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_buffered_guarded_module_triple_on_operator_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped BigOperators Topology

private lemma sg3Fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private def sg3CoordYCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def sg3CoordPCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private lemma sg3Tube_isOpen {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    IsOpen (g1Tube V rZ rTheta) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage (sg3CoordPCLM 0).continuous
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := by
    have hc : Continuous g1BaseQ := continuous_pi fun i => by
      rcases sg3Fin2_cases i with rfl | rfl
      · exact (sg3CoordYCLM 1).continuous
      · exact (sg3CoordYCLM 2).continuous
    exact hV.preimage hc
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt (sg3CoordYCLM 0).continuous.norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((sg3CoordPCLM 1).continuous.continuousOn.div (sg3CoordPCLM 0).continuous.continuousOn
        (fun _ h => h)).norm
    simpa [Set.inter_def] using hcont.isOpen_inter_preimage h1 (isOpen_Iio (a := rTheta))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((sg3CoordPCLM 2).continuous.continuousOn.div (sg3CoordPCLM 0).continuous.continuousOn
        (fun _ h => h)).norm
    simpa [Set.inter_def] using hcont.isOpen_inter_preimage h1 (isOpen_Iio (a := rTheta))
  have heq : g1Tube V rZ rTheta =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | g1BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩
        ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} ∩
         {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta})) := by
    ext pt; constructor
    · rintro ⟨ht, hq, hz, h1', h2'⟩; exact ⟨⟨ht, hq⟩, ⟨hz, ⟨ht, h1'⟩, ⟨ht, h2'⟩⟩⟩
    · rintro ⟨⟨ht, hq⟩, ⟨hz, ⟨_, h1'⟩, ⟨_, h2'⟩⟩⟩; exact ⟨ht, hq, hz, h1', h2'⟩
  rw [heq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma sg3Tube_isConic {V : Set G1Q} {rZ rTheta : ℝ} :
    f1IsConic (g1Tube V rZ rTheta) := by
  intro pt hpt c hc
  rcases hpt with ⟨ht, hq, hz, h1, h2⟩
  refine ⟨mul_ne_zero hc ht, hq, hz, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2

private lemma sg3ConeDom_isOpen {V : Set G1Q} (hV : IsOpen V) :
    IsOpen (g1ConeDom V) :=
  hV.prod isOpen_ne

private lemma sg3Embed_mem_tube {V : Set G1Q} {rZ rTheta : ℝ} (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {q : G1Q} (hq : q ∈ V) :
    ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ g1Tube V rZ rTheta := by
  refine ⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩
  have heq : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; rcases sg3Fin2_cases i with rfl | rfl <;> rfl
  rwa [heq]

private lemma sg3Act_deg0_r0 (C : F1ZSym) (f : G1ModForm) (qt : G1ModPt) :
    g1Act 0 C f 0 qt.1 qt.2 = C 0 ![0, qt.1 0, qt.1 1] ![1, 0, 0] * f 0 qt.1 qt.2 := by
  unfold g1Act g1SymTaylorCoeff f1ZPiece g1ModIterQ g1ModPiece
  simp

private lemma sg3ZZero_analytic (d : ℤ) {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic d (g1Tube V rZ rTheta) f1ZZero :=
  ⟨fun _ _ _ _ => rfl, sg3Tube_isOpen hV, sg3Tube_isConic,
    fun r => by
      have h0 : f1Piece (f1ToDrop d f1ZZero) r = fun _ => 0 := rfl
      rw [h0]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma sg3FormToSym (hG1 : T_g_1_local_model_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (d : ℤ) {f : G1ModForm} (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    f1ZIsAnalytic d (g1Tube V rZ rTheta) (g1FormToSym d f) ∧
    g1ModEqOn (g1ConeDom V) (g1Act d (g1FormToSym d f) g1ModGen) f :=
  (hG1.2.2.1 V rZ rTheta d f1ZZero hV hrZ hrTheta (sg3ZZero_analytic d hV)).2.2.2.2.2.2.1 f hf

private lemma sg3Tube_mono {V0 V : Set G1Q} {rZ0 rT0 rZ rT : ℝ}
    (hV : V0 ⊆ V) (hrZ : rZ0 ≤ rZ) (hrT : rT0 ≤ rT) :
    g1Tube V0 rZ0 rT0 ⊆ g1Tube V rZ rT := fun _ ⟨ht, hq, hz, h1, h2⟩ =>
  ⟨ht, hV hq, lt_of_lt_of_le hz hrZ, lt_of_lt_of_le h1 hrT, lt_of_lt_of_le h2 hrT⟩

private lemma sg3ConeDom_mono {V0 V : Set G1Q} (hV : V0 ⊆ V) :
    g1ConeDom V0 ⊆ g1ConeDom V := fun _ ⟨hq, ht⟩ => ⟨hV hq, ht⟩

private lemma sg3ZAnalytic_mono {m : ℤ} {U0 U : Set F1PhasePt}
    (hU0 : IsOpen U0) (hU0c : f1IsConic U0) (hsub : U0 ⊆ U)
    {P : F1ZSym} (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U0 P :=
  ⟨fun deg hd pt hpt => hP.1 deg hd pt (hsub hpt), hU0, hU0c,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun pt hpt c hc => (hP.2.2.2.1 r).2 pt (hsub hpt) c hc⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private lemma sg3ModAnalytic_mono {d : ℤ} {V0 V : Set G1Q}
    (hV0 : IsOpen V0) (hsub : V0 ⊆ V)
    {f : G1ModForm} (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModIsAnalytic d (g1ConeDom V0) f :=
  ⟨sg3ConeDom_isOpen hV0, fun _ h _ hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
    fun r => ⟨(hf.2.2.2.1 r).1.mono (sg3ConeDom_mono hsub),
      fun qt hqt c hc => (hf.2.2.2.1 r).2 qt (sg3ConeDom_mono hsub hqt) c hc⟩,
    fun K hK hKW => hf.2.2.2.2 K hK (hKW.trans (sg3ConeDom_mono hsub))⟩

private lemma sg3ModZero_analytic {V : Set G1Q} (hV : IsOpen V) (d : ℤ) :
    g1ModIsAnalytic d (g1ConeDom V) g1ModZero :=
  ⟨sg3ConeDom_isOpen hV, fun _ h c hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
    fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [g1ModPiece, g1ModZero]⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [g1ModZero]⟩⟩

private lemma sg3OpP0_analytic (hG1 : T_g_1_local_model_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic 1 (g1Tube V rZ rTheta) g1OpP0 :=
  sg3ZAnalytic_mono (sg3Tube_isOpen hV) sg3Tube_isConic (fun _ h => h.1) hG1.1.2.2.1

private lemma sg3OpDq_analytic (hG1 : T_g_1_local_model_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (i : Fin 2) :
    f1ZIsAnalytic 1 (g1Tube V rZ rTheta) (g1OpDq i) :=
  sg3ZAnalytic_mono (sg3Tube_isOpen hV) sg3Tube_isConic (fun _ h => h.1) (hG1.1.2.2.2.1 i)

private lemma sg3SmulAnalytic {W : Set G1ModPt} {d : ℤ} {f : G1ModForm} (α : ℂ)
    (hf : g1ModIsAnalytic d W f) : g1ModIsAnalytic d W (g1ModSmul α f) :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨fun qt hqt => analyticAt_const.mul ((hf.2.2.2.1 r).1 qt hqt),
    fun qt hqt c hc => by
      unfold g1ModPiece g1ModSmul
      have hh := (hf.2.2.2.1 r).2 qt hqt c hc; unfold g1ModPiece at hh; rw [hh]; ring⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hf.2.2.2.2 K hK hKW
      refine ⟨‖α‖ * M, A, by positivity, hA, fun r qt hqt => ?_⟩
      unfold g1ModSmul
      calc ‖α * f r qt.1 qt.2‖ = ‖α‖ * ‖f r qt.1 qt.2‖ := norm_mul _ _
        _ ≤ ‖α‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg α)
        _ = ‖α‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

theorem S_h_3_buffered_guarded_module_triple_on_operator_parent_v1_v1
    (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1) (hG3 : T_g_3_moving_modules_and_framing_v1) :
    T_h_3_buffered_guarded_module_triple_on_operator_parent_v1 := by
  intro V_i0 V_i V_j V_k0 V_k rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j rTheta_j rZ_k0 rTheta_k0 rZ_k rTheta_k
    φij φjk φik φikInv Eij Ejk Eik EikInv Cijk N_i τij τjk τik τikInv pt₀ q_j s_ij s_jk s_ik
    hVi0 hVi hVi0i hVj hVk0 hVk0_conn hVk0_ne hVk hVk0k
    hrZi0 hrTi0 hrZi_le hrTi_le hrZj hrTj hrZk0 hrTk0 hrZk_le hrTk_le hpt0 _hqj
    U_i U_j U_k0 U_k W_i0 W_i W_j W_k0 W_k _Guard
    hUiN hφij hφjk hφik _hφikInv hφik_inv hCAN hCunit hCstarCN hCCstarN hCohN
    hτij hτjk hτik hτik_loc hτikInv hτik_R hLeadij hsij hsjk hsik _hLij hLjk hLik
  let U_i0 := g1Tube V_i0 rZ_i0 rTheta_i0
  have hrZi : 0 < rZ_i := lt_of_lt_of_le hrZi0 hrZi_le
  have hrTi : 0 < rTheta_i := lt_of_lt_of_le hrTi0 hrTi_le
  have hrZk : 0 < rZ_k := lt_of_lt_of_le hrZk0 hrZk_le
  have hrTk : 0 < rTheta_k := lt_of_lt_of_le hrTk0 hrTk_le
  have hUi_open : IsOpen U_i := sg3Tube_isOpen hVi
  have hCA := sg3ZAnalytic_mono hUi_open sg3Tube_isConic hUiN hCAN
  have hCstarC : f1ZEqOn U_i _ _ := fun deg p hp => hCstarCN deg p (hUiN hp)
  have hCCstar : f1ZEqOn U_i _ _ := fun deg p hp => hCCstarN deg p (hUiN hp)
  have hCoh (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m U_k P) :
      f1ZEqOn U_i _ _ := fun deg p hp => hCohN m P hP deg p (hUiN hp)
  have hUi0_sub : U_i0 ⊆ U_i := sg3Tube_mono hVi0i hrZi_le hrTi_le
  have hUk0_sub : U_k0 ⊆ U_k := sg3Tube_mono hVk0k hrZk_le hrTk_le
  have hF1_cl := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_alg := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hCstarA : f1ZIsAnalytic 0 U_i (f1ZAdjoint 0 Cijk) := hF1_cl.2.2.2.2.2.2.2.2.1 U_i 0 Cijk hCA
  have hCA0 : f1ZIsAnalytic 0 U_i0 Cijk := sg3ZAnalytic_mono (sg3Tube_isOpen hVi0) sg3Tube_isConic hUi0_sub hCA
  have hCstarA0 : f1ZIsAnalytic 0 U_i0 (f1ZAdjoint 0 Cijk) :=
    sg3ZAnalytic_mono (sg3Tube_isOpen hVi0) sg3Tube_isConic hUi0_sub hCstarA
  have hCCstar0 : f1ZEqOn U_i0 (f1ZProd 0 0 Cijk (f1ZAdjoint 0 Cijk)) f1ZOne :=
    fun deg x hx => hCCstar deg x (hUi0_sub hx)
  have hG1_i0 := hG1.2.2.2.1 V_i0 rZ_i0 rTheta_i0 hVi0 hrZi0 hrTi0
  have hG1_i := hG1.2.2.2.1 V_i rZ_i rTheta_i hVi hrZi hrTi
  have hG1_k0 := hG1.2.2.2.1 V_k0 rZ_k0 rTheta_k0 hVk0 hrZk0 hrTk0
  have hGen_k : g1ModIsAnalytic 0 W_k g1ModGen := (hG1.1.2.1 V_k hVk).1
  have hGen_k0 : g1ModIsAnalytic 0 W_k0 g1ModGen := (hG1.1.2.1 V_k0 hVk0).1
  let L := fun (d : ℤ) f => τij d (τjk d f)
  let R := fun (d : ℤ) f => g3ActDeg0 Cijk (τik d f)
  let RInv := fun (d : ℤ) g => τikInv d (g3ActDeg0 (f1ZAdjoint 0 Cijk) g)
  have hLA : ∀ d f, g1ModIsAnalytic d W_k f → g1ModIsAnalytic d W_i (L d f) :=
    fun d f hf => hτij.2.1 d _ (hτjk.2.1 d f hf)
  have hRInvA : ∀ d g, g1ModIsAnalytic d W_i g → g1ModIsAnalytic d W_k0 (RInv d g) := fun d g hg => by
    have h1 : g1ModIsAnalytic (0 + d) W_i (g3ActDeg0 (f1ZAdjoint 0 Cijk) g) := hG1_i.1 0 d _ g hCstarA hg
    rw [zero_add] at h1
    exact hτikInv.2.1 d _ h1
  have hG1_j := hG1.2.2.2.1 V_j rZ_j rTheta_j hVj hrZj hrTj
  have hG1_k := hG1.2.2.2.1 V_k rZ_k rTheta_k hVk hrZk hrTk
  have hCsAct d f (hf : g1ModIsAnalytic d W_i f) :
      g1ModIsAnalytic d W_i (g3ActDeg0 (f1ZAdjoint 0 Cijk) f) := by
    simpa only [g3ActDeg0,zero_add] using hG1_i.1 0 d _ f hCstarA hf
  have hRRInv : ∀ d g, g1ModIsAnalytic d W_i g → g1ModEqOn W_i0 (R d (RInv d g)) g := by
    intro d g hg
    have hg0 : g1ModIsAnalytic d W_i0 g := sg3ModAnalytic_mono hVi0 hVi0i hg
    have h1 : g1ModIsAnalytic d W_i (g3ActDeg0 (f1ZAdjoint 0 Cijk) g) := by
      unfold g3ActDeg0; simpa using hG1_i.1 0 d _ g hCstarA hg
    have h2 := hτik_R d _ h1
    have h3 : g1ModEqOn W_i0 (R d (RInv d g)) (g1Act 0 Cijk (g1Act 0 (f1ZAdjoint 0 Cijk) g)) :=
      hG1_i0.2.1 0 Cijk Cijk _ _ (fun _ _ _ => rfl) h2
    have h4 := hG1_i0.2.2.2.2.2.2.2.1 0 0 d Cijk (f1ZAdjoint 0 Cijk) g hCA0 hCstarA0 hg0
    rw [zero_add] at h4
    have h5 := hG1_i0.2.1 0 _ f1ZOne g g hCCstar0 (fun _ _ _ => rfl)
    have h6 := hG1_i0.2.2.1 d g hg0
    intro r qt hqt
    rw [h3 r qt hqt, ← h4 r qt hqt, h5 r qt hqt, h6 r qt hqt]
  have hComm : ∀ m d P f, f1ZIsAnalytic m U_k P → g1ModIsAnalytic d W_k f →
      g1ModEqOn W_k0 (RInv (m+d) (L (m+d) (g1Act m P f))) (g1Act m P (RInv d (L d f))) := by
    intro m d P f hP hf
    have hL1 : g1ModEqOn W_i (L (m+d) (g1Act m P f)) (g1Act m (φij (φjk P)) (L d f)) := by
      have h1 := hτij.1 (m+d) _ _
        (hτjk.2.1 _ _ (hG1_k.1 m d P f hP hf))
        (hG1_j.1 m d _ _ (hφjk.2.2.2.2.1 m P hP).1 (hτjk.2.1 d f hf))
        (hτjk.2.2.2.2 m d P f hP hf)
      have h2 := hτij.2.2.2.2 m d (φjk P) (τjk d f) (hφjk.2.2.2.2.1 m P hP).1 (hτjk.2.1 d f hf)
      exact fun r qt hqt => (h1 r qt hqt).trans (h2 r qt hqt)
    have hφikPN : f1ZIsAnalytic m N_i (φik P) := (hφik.2.2.2.2.1 m P hP).1
    have hφikP : f1ZIsAnalytic m U_i (φik P) := sg3ZAnalytic_mono hUi_open sg3Tube_isConic hUiN hφikPN
    have hCφ : f1ZIsAnalytic m U_i (f1ZProd 0 m Cijk (φik P)) := by
      simpa using hF1_cl.2.2.2.2.2.2.2.1 U_i 0 m Cijk (φik P) hCA hφikP
    have hConj : f1ZEqOn U_i (f1ZProd 0 m (f1ZAdjoint 0 Cijk) (φij (φjk P)))
        (f1ZProd m 0 (φik P) (f1ZAdjoint 0 Cijk)) := by
      intro deg x hx
      rw [hF1_alg.1 U_i hUi_open 0 m _ _ _ _ (fun _ _ _ => rfl) (hCoh m P hP) deg x hx]
      have ha1 := hF1_alg.2.2.1 U_i 0 m 0 (f1ZAdjoint 0 Cijk) (f1ZProd 0 m Cijk (φik P)) (f1ZAdjoint 0 Cijk)
        hCstarA hCφ hCstarA deg x hx
      rw [zero_add, add_zero] at ha1
      rw [← ha1]
      have ha2 := hF1_alg.2.2.1 U_i 0 0 m (f1ZAdjoint 0 Cijk) Cijk (φik P) hCstarA hCA hφikP
      rw [zero_add, zero_add] at ha2
      have ha3 : f1ZEqOn U_i (f1ZProd 0 m (f1ZAdjoint 0 Cijk) (f1ZProd 0 m Cijk (φik P))) (φik P) :=
        fun d' y hy => by
          rw [← ha2 d' y hy, hF1_alg.1 U_i hUi_open 0 m _ _ _ _ hCstarC (fun _ _ _ => rfl) d' y hy,
              hF1_alg.2.2.2.1 U_i m (φik P) hφikP d' y hy]
      exact hF1_alg.1 U_i hUi_open m 0 _ _ _ _ ha3 (fun _ _ _ => rfl) deg x hx
    have hL2 : g1ModEqOn W_i (g3ActDeg0 (f1ZAdjoint 0 Cijk) (L (m+d) (g1Act m P f)))
        (g1Act m (φik P) (g3ActDeg0 (f1ZAdjoint 0 Cijk) (L d f))) := by
      have ha := hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl) hL1
      have hφijjkP : f1ZIsAnalytic m U_i (φij (φjk P)) :=
        sg3ZAnalytic_mono hUi_open sg3Tube_isConic hUiN
          (hφij.2.2.2.2.1 m _ (hφjk.2.2.2.2.1 m P hP).1).1
      have hb := hG1_i.2.2.2.2.2.2.2.1 0 m d (f1ZAdjoint 0 Cijk) (φij (φjk P)) (L d f) hCstarA hφijjkP (hLA d f hf)
      have hc := hG1_i.2.1 m _ _ (L d f) (L d f) hConj (fun _ _ _ => rfl)
      have hd := hG1_i.2.2.2.2.2.2.2.1 m 0 d (φik P) (f1ZAdjoint 0 Cijk) (L d f) hφikP hCstarA (hLA d f hf)
      rw [zero_add] at hb; rw [add_zero] at hd
      intro r qt hqt
      unfold g3ActDeg0
      rw [ha r qt hqt, ← hb r qt hqt, hc r qt hqt, hd r qt hqt]
    have hL3 := hτikInv.1 (m+d) _ _
      (hCsAct _ _ (hLA (m+d) _ (hG1_k.1 m d P f hP hf)))
      (hG1_i.1 m d _ _ hφikP (hCsAct d _ (hLA d f hf))) hL2
    have hL4 := hτikInv.2.2.2.2 m d (φik P) (g3ActDeg0 (f1ZAdjoint 0 Cijk) (L d f)) hφikPN
      (by unfold g3ActDeg0; simpa using hG1_i.1 0 d _ _ hCstarA (hLA d f hf))
    have hL5 := hG1_k0.2.1 m (φikInv (φik P)) P (RInv d (L d f)) (RInv d (L d f)) (hφik_inv m P hP) (fun _ _ _ => rfl)
    exact fun r qt hqt => ((hL3 r qt hqt).trans (hL4 r qt hqt)).trans (hL5 r qt hqt)
  -- Kill h0 := RInv 0 (L 0 g1ModGen) by P_0 and D_{q^i} on W_k0, hence h0 = c • u_0 on W_k0!
  let h0 : G1ModForm := RInv 0 (L 0 g1ModGen)
  have hh0A : g1ModIsAnalytic 0 W_k0 h0 := hRInvA 0 _ (hLA 0 _ hGen_k)
  have hZero_kill (d : ℤ) : g1ModEqOn W_k0 (RInv d (L d g1ModZero)) g1ModZero := by
    have h0k := sg3ModZero_analytic hVk d
    have h0j := sg3ModZero_analytic hVj d
    have h0i := sg3ModZero_analytic hVi d
    have hsm (f : G1ModForm) : g1ModSmul 0 f = g1ModZero := by
      funext r q t
      simp [g1ModSmul,g1ModZero]
    have h1 := hτjk.2.2.2.1 d 0 g1ModZero h0k
    simp only [hsm] at h1
    have h2 := hτij.1 d _ _ (hτjk.2.1 d _ h0k) h0j h1
    have h3 := hτij.2.2.2.1 d 0 g1ModZero h0j
    simp only [hsm] at h3
    have h4 := hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl)
      (fun r qt hqt => (h2 r qt hqt).trans (h3 r qt hqt))
    have h5 := hG1_i.2.2.2.2.2.2.1 0 d 0 (f1ZAdjoint 0 Cijk) g1ModZero hCstarA h0i
    simp only [hsm] at h5
    have h6 := hτikInv.1 d _ _ (hCsAct d _ (hLA d _ h0k)) h0i
      (fun r qt hqt => (h4 r qt hqt).trans (h5 r qt hqt))
    have h7 := hτikInv.2.2.2.1 d 0 g1ModZero h0i
    simp only [hsm] at h7
    exact fun r qt hqt => (h6 r qt hqt).trans (h7 r qt hqt)
  have hKill (P : F1ZSym) (hP : f1ZIsAnalytic 1 U_k P)
      (hAnn : g1ModEqOn W_k (g1Act 1 P g1ModGen) g1ModZero) :
      g1ModEqOn W_k0 (g1Act 1 P h0) g1ModZero := by
    have hPGen := hG1_k.1 1 0 P g1ModGen hP hGen_k
    have hZero := sg3ModZero_analytic hVk 1
    have hAtj := hτjk.1 1 _ _ hPGen hZero hAnn
    have hAti := hτij.1 1 _ _ (hτjk.2.1 1 _ hPGen) (hτjk.2.1 1 _ hZero) hAtj
    have hAfter := hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _
      (fun _ _ _ => rfl) hAti
    have hInv := hτikInv.1 1 _ _ (hCsAct 1 _ (hLA 1 _ hPGen))
      (hCsAct 1 _ (hLA 1 _ hZero)) hAfter
    intro r qt hqt
    change g1Act 1 P (RInv 0 (L 0 g1ModGen)) r qt.1 qt.2 = g1ModZero r qt.1 qt.2
    rw [← hComm 1 0 P g1ModGen hP hGen_k r qt hqt]
    exact (hInv r qt hqt).trans (hZero_kill 1 r qt hqt)
  have hP0_kill := hKill g1OpP0 (sg3OpP0_analytic hG1 hVk) (hG1.1.2.1 V_k hVk).2.1
  have hDq_kill (i : Fin 2) :=
    hKill (g1OpDq i) (sg3OpDq_analytic hG1 hVk i) ((hG1.1.2.1 V_k hVk).2.2.1 i)
  obtain ⟨c,hc⟩ := hG3.2.2.1.2.2.2.1 V_k0 h0 hVk0 hVk0_conn hVk0_ne hh0A hP0_kill hDq_kill
  -- Deduce L f = c • R f on W_i0 for all analytic f on W_k!
  have hLR_c : ∀ d f, g1ModIsAnalytic d W_k f → g1ModEqOn W_i0 (L d f) (g1ModSmul c (R d f)) := by
    intro d f hf
    obtain ⟨hSymA, hSymEq⟩ := sg3FormToSym hG1 hVk hrZk hrTk d hf
    have hSymA0 : f1ZIsAnalytic d U_k0 (g1FormToSym d f) :=
      sg3ZAnalytic_mono (sg3Tube_isOpen hVk0) sg3Tube_isConic hUk0_sub hSymA
    have h1 : g1ModEqOn W_k0 (RInv d (L d f)) (g1ModSmul c f) := by
      have hAct := hG1_k.1 d 0 (g1FormToSym d f) g1ModGen hSymA hGen_k
      rw [add_zero] at hAct
      have hToJ := hτjk.1 d _ _ hf hAct (fun r qt hqt => (hSymEq r qt hqt).symm)
      have hToI := hτij.1 d _ _ (hτjk.2.1 d _ hf) (hτjk.2.1 d _ hAct) hToJ
      have ha := hτikInv.1 d _ _ (hCsAct d _ (hLA d f hf)) (hCsAct d _ (hLA d _ hAct))
        (hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl) hToI)
      have hb := hComm d 0 (g1FormToSym d f) g1ModGen hSymA hGen_k
      rw [add_zero] at hb
      have hd := hG1_k0.2.1 d (g1FormToSym d f) (g1FormToSym d f) h0 (g1ModSmul c g1ModGen) (fun _ _ _ => rfl) hc
      have he := hG1_k0.2.2.2.2.2.2.1 d 0 c (g1FormToSym d f) g1ModGen hSymA0 hGen_k0
      intro r qt hqt
      exact (ha r qt hqt).trans ((hb r qt hqt).trans ((hd r qt hqt).trans (by
        rw [he r qt hqt]; unfold g1ModSmul; rw [hSymEq r qt (sg3ConeDom_mono hVk0k hqt)])))
    have h2 : g1ModEqOn W_i0 (R d (RInv d (L d f))) (g1ModSmul c (R d f)) := by
      have ha := hG1_i0.2.1 0 Cijk Cijk _ _ (fun _ _ _ => rfl) (hτik_loc d _ _ (hRInvA d _ (hLA d f hf))
        (sg3SmulAnalytic c (sg3ModAnalytic_mono hVk0 hVk0k hf)) h1)
      have hb := hG1_i0.2.1 0 Cijk Cijk _ _ (fun _ _ _ => rfl)
        (fun r qt hqt => hτik.2.2.2.1 d c f hf r qt (sg3ConeDom_mono hVi0i hqt))
      have hc' := hG1_i0.2.2.2.2.2.2.1 0 d c Cijk (τik d f) hCA0
        (sg3ModAnalytic_mono hVi0 hVi0i (hτik.2.1 d f hf))
      exact fun r qt hqt => ((ha r qt hqt).trans (hb r qt hqt)).trans (hc' r qt hqt)
    have h3 := hRRInv d (L d f) (hLA d f hf)
    exact fun r qt hqt => (h3 r qt hqt).symm.trans (h2 r qt hqt)

  have hGr0_C (f : G1ModForm) : g3Gr0EqOn W_i0 (g3ActDeg0 Cijk f) f := by
    intro qt hqt
    unfold g3ActDeg0
    rw [sg3Act_deg0_r0]
    have h1 : Cijk 0 ![0, qt.1 0, qt.1 1] ![1, 0, 0] = 1 :=
      hCunit.2 (![0, qt.1 0, qt.1 1], ![1, 0, 0]) (hUiN (sg3Embed_mem_tube hrZi hrTi (hVi0i hqt.1)))
    rw [h1,one_mul]
  have hc1 : c = 1 := by
    have hev := hLR_c 0 g1ModGen hGen_k 0 pt₀ hpt0
    unfold g1ModSmul at hev
    have hR0 : R 0 g1ModGen 0 pt₀.1 pt₀.2 = s_ik := by
      dsimp only [R]
      exact (hGr0_C (τik 0 g1ModGen) pt₀ hpt0).trans hLik
    have hL0 : L 0 g1ModGen 0 pt₀.1 pt₀.2 = s_ik := by
      dsimp only [L]
      rw [hLeadij (τjk 0 g1ModGen) (hτjk.2.1 0 _ hGen_k)]
      rw [show τjk 0 g1ModGen 0 q_j 1 = s_jk from hLjk,hsik]
    rw [hL0,hR0] at hev
    have hsik_ne : s_ik ≠ 0 := by rw [← hsik]; exact mul_ne_zero hsij hsjk
    exact (mul_right_cancel₀ hsik_ne ((one_mul s_ik).trans hev)).symm
  intro d f hf r qt hqt
  have h := hLR_c d f hf r qt hqt
  rw [hc1] at h
  simpa [g1ModSmul] using h

end ProjectiveTwistorEinsteinGerms.Cards
