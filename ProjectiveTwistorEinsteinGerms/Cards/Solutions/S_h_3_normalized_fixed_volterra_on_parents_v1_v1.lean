module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_normalized_fixed_volterra_on_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_buffered_guarded_module_triple_on_operator_parent_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

private def h3Guard (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
    (φ : F1ZSym → F1ZSym) (τ : ℤ → G1ModForm → G1ModForm) : Prop :=
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ d f) (τ d g)) ∧
  (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ d f)) ∧
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_tgt (τ d (g1ModAdd f g)) (g1ModAdd (τ d f) (τ d g))) ∧
  (∀ d c f, g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f))) ∧
  (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (m + d) (g1Act m P f)) (g1Act m (φ P) (τ d f)))

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private def coordYCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def coordPCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private lemma tube_isOpen {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    IsOpen (g1Tube V rZ rTheta) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage (coordPCLM 0).continuous
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := by
    have hc : Continuous g1BaseQ := continuous_pi fun i => by
      rcases fin2_cases i with rfl | rfl
      · exact (coordYCLM 1).continuous
      · exact (coordYCLM 2).continuous
    exact hV.preimage hc
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt (coordYCLM 0).continuous.norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTheta} := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((coordPCLM 1).continuous.continuousOn.div (coordPCLM 0).continuous.continuousOn
        (fun _ h => h)).norm
    simpa [Set.inter_def] using hcont.isOpen_inter_preimage h1 (isOpen_Iio (a := rTheta))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTheta} := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((coordPCLM 2).continuous.continuousOn.div (coordPCLM 0).continuous.continuousOn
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

private lemma tube_isConic {V : Set G1Q} {rZ rTheta : ℝ} :
    f1IsConic (g1Tube V rZ rTheta) := by
  intro pt hpt c hc
  rcases hpt with ⟨ht, hq, hz, h1, h2⟩
  refine ⟨mul_ne_zero hc ht, hq, hz, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2

private lemma embed_mem_tube {V : Set G1Q} {rZ rTheta : ℝ} (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    {q : G1Q} (hq : q ∈ V) :
    ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ g1Tube V rZ rTheta := by
  refine ⟨one_ne_zero, ?_, by simpa using hrZ, by simpa using hrTheta, by simpa using hrTheta⟩
  have heq : g1BaseQ (![0, q 0, q 1], ![1, 0, 0]) = q := by
    ext i; rcases fin2_cases i with rfl | rfl <;> rfl
  rwa [heq]

private lemma act_deg0_r0 (C : F1ZSym) (f : G1ModForm) (qt : G1ModPt) :
    g1Act 0 C f 0 qt.1 qt.2 = C 0 ![0, qt.1 0, qt.1 1] ![1, 0, 0] * f 0 qt.1 qt.2 := by
  unfold g1Act g1SymTaylorCoeff f1ZPiece g1ModIterQ g1ModPiece
  simp

private lemma zZero_analytic (d : ℤ) {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic d (g1Tube V rZ rTheta) f1ZZero :=
  ⟨fun _ _ _ _ => rfl, tube_isOpen hV, tube_isConic,
    fun r => by
      have h0 : f1Piece (f1ToDrop d f1ZZero) r = fun _ => 0 := rfl
      rw [h0]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma formToSym (hG1 : T_g_1_local_model_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (d : ℤ) {f : G1ModForm} (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    f1ZIsAnalytic d (g1Tube V rZ rTheta) (g1FormToSym d f) ∧
    g1ModEqOn (g1ConeDom V) (g1Act d (g1FormToSym d f) g1ModGen) f :=
  (hG1.2.2.1 V rZ rTheta d f1ZZero hV hrZ hrTheta (zZero_analytic d hV)).2.2.2.2.2.2.1 f hf

private lemma form_add_analytic {d : ℤ} (W : Set G1ModPt) {f₁ f₂ : G1ModForm}
    (hf₁ : g1ModIsAnalytic d W f₁) (hf₂ : g1ModIsAnalytic d W f₂) :
    g1ModIsAnalytic d W (g1ModAdd f₁ f₂) :=
  ⟨hf₁.1, hf₁.2.1, hf₁.2.2.1,
    fun r => ⟨fun qt hqt => ((hf₁.2.2.2.1 r).1 qt hqt).add ((hf₂.2.2.2.1 r).1 qt hqt),
      fun qt hqt u hu => by
        change f₁ r qt.1 (u * qt.2) + f₂ r qt.1 (u * qt.2) =
          u ^ (d - (r : ℤ)) * (f₁ r qt.1 qt.2 + f₂ r qt.1 qt.2)
        have h1 := (hf₁.2.2.2.1 r).2 qt hqt u hu
        have h2 := (hf₂.2.2.2.1 r).2 qt hqt u hu
        unfold g1ModPiece at h1 h2; dsimp only at h1 h2
        rw [h1, h2]; ring⟩,
    fun K hK hKW => by
      obtain ⟨M1, A1, hM1, hA1, h1⟩ := hf₁.2.2.2.2 K hK hKW
      obtain ⟨M2, A2, hM2, hA2, h2⟩ := hf₂.2.2.2.2 K hK hKW
      refine ⟨M1 + M2, max A1 A2, by positivity, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
      unfold g1ModAdd
      calc ‖f₁ r qt.1 qt.2 + f₂ r qt.1 qt.2‖ ≤ ‖f₁ r qt.1 qt.2‖ + ‖f₂ r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
              add_le_add (h1 r qt hqt) (h2 r qt hqt)
        _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
              have hA1m := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r
              have hA2m := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r
              gcongr
        _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private lemma form_smul_analytic {d : ℤ} {W : Set G1ModPt} (α : ℂ) {f : G1ModForm}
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
        _ ≤ ‖α‖ * (M * A ^ r * (r.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg α)
        _ = ‖α‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma restrict_section {d : ℤ} {V' V : Set G1Q} {f : G1ModForm}
    (hV' : IsOpen V') (hV : V' ⊆ V) (h : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModIsAnalytic d (g1ConeDom V') f := by
  have hSub : g1ConeDom V' ⊆ g1ConeDom V := fun _ p => ⟨hV p.1, p.2⟩
  exact ⟨hV'.prod isOpen_ne, fun _ hp _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(h.2.2.2.1 r).1.mono hSub, fun p hp => (h.2.2.2.1 r).2 p (hSub hp)⟩,
    fun K hK hKV => h.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma restrict_symbol {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V ∧ f1IsConic V ∧ V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd p hp => hP.1 d hd p (hV.2.2 hp), hV.1, hV.2.1,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hV.2.2, fun p hp => (hP.2.2.2.1 r).2 p (hV.2.2 hp)⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hV.2.2)⟩

private lemma local_map_output_mono {U V V' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap U V φ E) (hV' : IsOpen V' ∧ f1IsConic V' ∧ V' ⊆ V) :
    f1IsLocalOpMap U V' φ E :=
  ⟨fun P Q hPQ n p hp => h.1 P Q hPQ n p (hV'.2.2 hp),
    fun n p hp => h.2.1 n p (hV'.2.2 hp),
    fun P Q n p hp => h.2.2.1 P Q n p (hV'.2.2 hp),
    fun c P n p hp => h.2.2.2.1 c P n p (hV'.2.2 hp),
    fun m P hP => ⟨restrict_symbol hV' (h.2.2.2.2.1 m P hP).1,
      fun p hp => (h.2.2.2.2.1 m P hP).2 p (hV'.2.2 hp)⟩,
    fun m n P Q hP hQ d p hp => h.2.2.2.2.2.1 m n P Q hP hQ d p (hV'.2.2 hp),
    fun m P hP n p hp => h.2.2.2.2.2.2 m P hP n p (hV'.2.2 hp)⟩

private lemma normalize_round_trip
    {Vsrc Vtgt : Set G1ModPt}
    {τ ρ : ℤ → G1ModForm → G1ModForm}
    {d : ℤ} {f : G1ModForm} {α : ℂ} (hα : α ≠ 0)
    (hτ : ∀ d c f, g1ModIsAnalytic d Vsrc f →
      g1ModEqOn Vtgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f)))
    (hρ : g1ModIsAnalytic d Vsrc (ρ d f))
    (hRound : g1ModEqOn Vtgt (τ d (ρ d f)) f) :
    g1ModEqOn Vtgt (g1ModSmul α (τ d (g1ModSmul α⁻¹ (ρ d f)))) f := by
  intro n p hp
  have h := hτ d α⁻¹ (ρ d f) hρ n p hp
  change α * τ d (g1ModSmul α⁻¹ (ρ d f)) n p.1 p.2 = f n p.1 p.2
  rw [h]
  simp only [g1ModSmul, hRound n p hp, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]

private lemma actual_marked_module_read
    (hG1 : T_g_1_local_model_v1)
    {Vi Vj : Set G1Q} {ri si rj sj : ℝ} {q : G1Q} {pt : G1ModPt} {k : ℂ}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    {τ : ℤ → G1ModForm → G1ModForm}
    (hj : IsOpen Vj)
    (hri : 0 < ri) (hsi : 0 < si) (hrj : 0 < rj) (hsj : 0 < sj)
    (hp : pt ∈ g1ConeDom Vi) (hq : q ∈ Vj) (hk : k ≠ 0)
    (hφ : f1IsLocalOpMap (g1Tube Vj rj sj) (g1Tube Vi ri si) φ (fun F p => F (Φ p)))
    (hτ : h3Guard (g1Tube Vj rj sj) (g1ConeDom Vj) (g1ConeDom Vi) φ τ)
    (hMark : Φ (![0, pt.1 0, pt.1 1], ![1, 0, 0]) = (![0, q 0, q 1], ![k, 0, 0])) :
    ∀ f, g1ModIsAnalytic 0 (g1ConeDom Vj) f →
      τ 0 f 0 pt.1 pt.2 = g3LeadingCoeff (τ 0) pt * f 0 q 1 := by
  intro f hf
  let P := g1FormToSym 0 f
  have hgen := (hG1.1.2.1 Vj hj).1
  obtain ⟨hP, hLift⟩ := formToSym hG1 hj hrj hsj 0 hf
  have hAct := (hG1.2.2.2.1 Vj rj sj hj hrj hsj).1 0 0 P g1ModGen hP hgen
  have hAct0 : g1ModIsAnalytic 0 (g1ConeDom Vj) (g1Act 0 P g1ModGen) := by
    simpa only [zero_add] using hAct
  have hLoc := hτ.1 0 (g1Act 0 P g1ModGen) f hAct0 hf hLift 0 pt hp
  have hSemi := hτ.2.2.2.2 0 0 P g1ModGen hP hgen 0 pt hp
  simp only [zero_add] at hSemi
  have hRead := (hφ.2.2.2.2.1 0 P hP).2 _ (embed_mem_tube hri hsi hp.1)
  dsimp only at hRead
  rw [hMark] at hRead
  have hRead' :
      φ P 0 ![0, pt.1 0, pt.1 1] ![1, 0, 0] = f 0 q k := by
    have heq : (![q 0, q 1] : G1Q) = q := by
      funext i
      fin_cases i <;> rfl
    simpa [f1Principal, P, g1FormToSym, f1OfDrop, heq] using hRead
  have hHom := (hf.2.2.2.1 0).2 (q, 1) ⟨hq, one_ne_zero⟩ k hk
  simp only [g1ModPiece, Nat.cast_zero, sub_zero, zpow_zero, one_mul, mul_one] at hHom
  rw [← hLoc, hSemi, act_deg0_r0, hRead', hHom]
  exact mul_comm _ _

private lemma rescale_guarded_module
    (hG1 : T_g_1_local_model_v1) {Vi : Set G1Q} {Ui Uj : Set F1PhasePt}
    {Wi Wj : Set G1ModPt} {r s : ℝ}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {τ : ℤ → G1ModForm → G1ModForm}
    (hi : IsOpen Vi) (hr : 0 < r) (hs : 0 < s)
    (hUi : Ui = g1Tube Vi r s) (hWi : Wi = g1ConeDom Vi)
    (hφ : f1IsLocalOpMap Uj Ui φ E)
    (hτ : h3Guard Uj Wj Wi φ τ) (α : ℂ) :
    h3Guard Uj Wj Wi φ (fun d f => g1ModSmul α (τ d f)) := by
  subst Ui
  subst Wi
  refine ⟨?_, fun d f hf => form_smul_analytic α (hτ.2.1 d f hf), ?_, ?_, ?_⟩
  · intro d f g hf hg hfg n p hp
    simp only [g1ModSmul, hτ.1 d f g hf hg hfg n p hp]
  · intro d f g hf hg n p hp
    simp only [hτ.2.2.1 d f g hf hg n p hp, g1ModSmul, g1ModAdd, mul_add]
  · intro d c f hf n p hp
    simp only [hτ.2.2.2.1 d c f hf n p hp, g1ModSmul]
    ring
  · intro m d P f hP hf n p hp
    have hAct := (hG1.2.2.2.1 Vi r s hi hr hs).2.2.2.2.2.2.1 m d α (φ P) (τ d f)
      (hφ.2.2.2.2.1 m P hP).1 (hτ.2.1 d f hf) n p hp
    change α * τ (m + d) (g1Act m P f) n p.1 p.2 =
      g1Act m (φ P) (g1ModSmul α (τ d f)) n p.1 p.2
    rw [hAct]
    simp only [g1ModSmul, hτ.2.2.2.2 m d P f hP hf n p hp]

private lemma normalized_buffered_core
    (hG1 : T_g_1_local_model_v1)
    (hTriple : T_h_3_buffered_guarded_module_triple_on_operator_parent_v1)
    (V₀' V₀ V₁ V₂' V₂ : Set G1Q)
    (r₀' s₀' r₀ s₀ r₁ s₁ r₂' s₂' r₂ s₂ : ℝ)
    (N₀ : Set F1PhasePt) (φ₀₁ φ₁₂ φ₀₂ φInv : F1ZSym → F1ZSym)
    (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : F1PhasePt → F1PhasePt)
    (C : F1ZSym) (T₀₁ T₁₂ T₀₂ R₀₂ : ℤ → G1ModForm → G1ModForm)
    (p : G1ModPt) (q : G1Q) (k s₀₁ s₁₂ s₀₂ : ℂ)
    (hV₀' : IsOpen V₀') (hV₀ : IsOpen V₀) (hV₀'₀ : V₀' ⊆ V₀) (hV₁ : IsOpen V₁)
    (hV₂' : IsOpen V₂') (hV₂'c : IsPreconnected V₂') (hV₂'ne : V₂'.Nonempty)
    (hV₂ : IsOpen V₂) (hV₂'₂ : V₂' ⊆ V₂)
    (hr₀' : 0 < r₀') (hs₀' : 0 < s₀') (hr₀'₀ : r₀' ≤ r₀) (hs₀'₀ : s₀' ≤ s₀)
    (hr₁ : 0 < r₁) (hs₁ : 0 < s₁)
    (hr₂' : 0 < r₂') (hs₂' : 0 < s₂') (hr₂'₂ : r₂' ≤ r₂) (hs₂'₂ : s₂' ≤ s₂)
    (hp : p ∈ g1ConeDom V₀') (hq : q ∈ V₁) (hk : k ≠ 0)
    (hMark : Φ₀₁ (![0, p.1 0, p.1 1], ![1, 0, 0]) = (![0, q 0, q 1], ![k, 0, 0]))
    (hs01 : s₀₁ ≠ 0) (hs12 : s₁₂ ≠ 0) (hs02 : s₀₁ * s₁₂ = s₀₂) :
    let U₀ := g1Tube V₀ r₀ s₀
    let U₁ := g1Tube V₁ r₁ s₁
    let U₂' := g1Tube V₂' r₂' s₂'
    let U₂ := g1Tube V₂ r₂ s₂
    let W₀' := g1ConeDom V₀'
    let W₀ := g1ConeDom V₀
    let W₁ := g1ConeDom V₁
    let W₂' := g1ConeDom V₂'
    let W₂ := g1ConeDom V₂
    (IsOpen U₀ ∧ f1IsConic U₀ ∧ U₀ ⊆ N₀) →
    f1IsLocalOpMap U₁ N₀ φ₀₁ (fun F p => F (Φ₀₁ p)) →
    f1IsLocalOpMap U₂ U₁ φ₁₂ (fun F p => F (Φ₁₂ p)) →
    f1IsLocalOpMap U₂ N₀ φ₀₂ (fun F p => F (Φ₀₂ p)) →
    f1IsLocalOpMap N₀ U₂' φInv (fun F p => F (ΦInv p)) →
    (∀ m P, f1ZIsAnalytic m U₂ P → f1ZEqOn U₂' (φInv (φ₀₂ P)) P) →
    f1ZIsAnalytic 0 N₀ C → f1FirstUnitClass N₀ C →
    f1ZEqOn N₀ (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne →
    f1ZEqOn N₀ (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne →
    (∀ m P, f1ZIsAnalytic m U₂ P →
      f1ZEqOn N₀ (φ₀₁ (φ₁₂ P))
        (f1ZProd m 0 (f1ZProd 0 m C (φ₀₂ P)) (f1ZAdjoint 0 C))) →
    h3Guard U₁ W₁ W₀ φ₀₁ T₀₁ →
    h3Guard U₂ W₂ W₁ φ₁₂ T₁₂ →
    h3Guard U₂ W₂ W₀ φ₀₂ T₀₂ →
    (∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
      g1ModEqOn W₂' f g → g1ModEqOn W₀' (T₀₂ d f) (T₀₂ d g)) →
    (∀ d c f, g1ModIsAnalytic d W₂' f →
      g1ModEqOn W₀' (T₀₂ d (g1ModSmul c f)) (g1ModSmul c (T₀₂ d f))) →
    h3Guard N₀ W₀ W₂' φInv R₀₂ →
    (∀ d f, g1ModIsAnalytic d W₀ f → g1ModEqOn W₀' (T₀₂ d (R₀₂ d f)) f) →
    let e₀₁ := g3LeadingCoeff (T₀₁ 0) p
    let e₁₂ := g3LeadingCoeff (T₁₂ 0) (q, 1)
    let e₀₂ := g3LeadingCoeff (T₀₂ 0) p
    e₀₁ ≠ 0 → e₁₂ ≠ 0 → e₀₂ ≠ 0 →
    let τ₀₁ := fun d f => g1ModSmul (s₀₁ / e₀₁) (T₀₁ d f)
    let τ₁₂ := fun d f => g1ModSmul (s₁₂ / e₁₂) (T₁₂ d f)
    let τ₀₂ := fun d f => g1ModSmul (s₀₂ / e₀₂) (T₀₂ d f)
    ∀ d f, g1ModIsAnalytic d W₂ f →
      g1ModEqOn W₀' (τ₀₁ d (τ₁₂ d f)) (g3ActDeg0 C (τ₀₂ d f)) := by
  intro _U₀ _U₁ _U₂' _U₂ W₀' W₀ _W₁ W₂' _W₂
    hU0 hφ01 hφ12 hφ02 hφInv hLeft hC hUnit hUnLeft hUnRight hAssoc
    hT01 hT12 hT02 hT02local hT02linear hR02 hRight e₀₁ e₁₂ e₀₂ he01 he12 he02 τ₀₁ τ₁₂ τ₀₂
  have hr₀ := hr₀'.trans_le hr₀'₀
  have hs₀ := hs₀'.trans_le hs₀'₀
  have hφ01Small := local_map_output_mono hφ01 hU0
  have hφ02Small := local_map_output_mono hφ02 hU0
  have hτ01 := rescale_guarded_module hG1 hV₀ hr₀ hs₀ rfl rfl hφ01Small hT01 (s₀₁ / e₀₁)
  have hτ12 := rescale_guarded_module hG1 hV₁ hr₁ hs₁ rfl rfl hφ12 hT12 (s₁₂ / e₁₂)
  have hτ02 := rescale_guarded_module hG1 hV₀ hr₀ hs₀ rfl rfl hφ02Small hT02 (s₀₂ / e₀₂)
  let α := s₀₂ / e₀₂
  let ρ := fun d f => g1ModSmul α⁻¹ (R₀₂ d f)
  have hρ := rescale_guarded_module hG1 hV₂' hr₂' hs₂' rfl rfl hφInv hR02 α⁻¹
  have hα : α ≠ 0 := div_ne_zero (hs02 ▸ mul_ne_zero hs01 hs12) he02
  have hLoc : ∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
      g1ModEqOn W₂' f g → g1ModEqOn W₀' (τ₀₂ d f) (τ₀₂ d g) := by
    intro d f g hf hg he n r hr
    change α * T₀₂ d f n r.1 r.2 = α * T₀₂ d g n r.1 r.2
    rw [hT02local d f g hf hg he n r hr]
  have hρR (d : ℤ) (f : G1ModForm) (hf : g1ModIsAnalytic d W₀ f) :
      g1ModEqOn W₀' (τ₀₂ d (ρ d f)) f :=
    normalize_round_trip hα hT02linear (hR02.2.1 d f hf) (hRight d f hf)
  have hM01 : g3LeadingCoeff (τ₀₁ 0) p = s₀₁ := div_mul_cancel₀ _ he01
  have hM12 : g3LeadingCoeff (τ₁₂ 0) (q, 1) = s₁₂ := div_mul_cancel₀ _ he12
  have hM02 : g3LeadingCoeff (τ₀₂ 0) p = s₀₂ := div_mul_cancel₀ _ he02
  have hRead := actual_marked_module_read hG1 hV₁ hr₀ hs₀ hr₁ hs₁
    ⟨hV₀'₀ hp.1, hp.2⟩ hq hk hφ01Small hτ01 hMark
  exact hTriple V₀' V₀ V₁ V₂' V₂ r₀' s₀' r₀ s₀ r₁ s₁ r₂' s₂' r₂ s₂
    φ₀₁ φ₁₂ φ₀₂ φInv (fun F p => F (Φ₀₁ p)) (fun F p => F (Φ₁₂ p))
    (fun F p => F (Φ₀₂ p)) (fun F p => F (ΦInv p)) C N₀ τ₀₁ τ₁₂ τ₀₂ ρ p q s₀₁ s₁₂ s₀₂
    hV₀' hV₀ hV₀'₀ hV₁ hV₂' hV₂'c hV₂'ne hV₂ hV₂'₂
    hr₀' hs₀' hr₀'₀ hs₀'₀ hr₁ hs₁ hr₂' hs₂' hr₂'₂ hs₂'₂ hp hq
    hU0.2.2 hφ01 hφ12 hφ02 hφInv hLeft hC hUnit hUnLeft hUnRight hAssoc
    hτ01 hτ12 hτ02 hLoc hρ hρR (fun f hf => (hRead f hf).trans (by rw [hM01]))
    hs01 hs12 hs02 hM01 hM12 hM02

private lemma buffered_reverse_semilinearity
    (hG1 : T_g_1_local_model_v1)
    {N_s N_tBig : Set F1PhasePt} {V_s V_s0 V_t V_tBig : Set G1Q}
    {r_s s_s r_t s_t r_tBig s_tBig : ℝ}
    {φ φInv : F1ZSym → F1ZSym}
    {τ ρ : ℤ → G1ModForm → G1ModForm}
    (h_s : IsOpen V_s) (h_t : IsOpen V_t) (h_tBig : IsOpen V_tBig) (ht : V_t ⊆ V_tBig)
    (hrs : 0 < r_s) (hss : 0 < s_s) (hrt : 0 < r_t) (hst : 0 < s_t)
    (hrtBig : 0 < r_tBig) (hstBig : 0 < s_tBig) :
    let U_s := g1Tube V_s r_s s_s
    let U_t := g1Tube V_t r_t s_t
    let U_tBig := g1Tube V_tBig r_tBig s_tBig
    let W_s := g1ConeDom V_s
    let W_s0 := g1ConeDom V_s0
    let W_t := g1ConeDom V_t
    let W_tBig := g1ConeDom V_tBig
    (IsOpen U_s ∧ f1IsConic U_s ∧ U_s ⊆ N_s) →
    (IsOpen U_tBig ∧ f1IsConic U_tBig ∧ U_tBig ⊆ N_tBig) →
    h3Guard N_s W_s W_t φ τ →
    (∀ m Q, f1ZIsAnalytic m N_tBig Q → f1ZIsAnalytic m N_s (φInv Q) ∧
      f1ZEqOn U_t (φ (φInv Q)) Q) →
    (∀ d f, g1ModIsAnalytic d W_tBig f → g1ModIsAnalytic d W_s (ρ d f)) →
    (∀ d f g, g1ModIsAnalytic d W_t f → g1ModIsAnalytic d W_t g →
      g1ModEqOn W_t f g → g1ModEqOn W_s0 (ρ d f) (ρ d g)) →
    (∀ d f, g1ModIsAnalytic d W_s f → g1ModEqOn W_s0 (ρ d (τ d f)) f) →
    (∀ d f, g1ModIsAnalytic d W_tBig f → g1ModEqOn W_t (τ d (ρ d f)) f) →
    ∀ m d Q w, f1ZIsAnalytic m N_tBig Q → g1ModIsAnalytic d W_tBig w →
      g1ModEqOn W_s0 (ρ (m + d) (g1Act m Q w)) (g1Act m (φInv Q) (ρ d w)) := by
  intro _U_s _U_t _U_tBig _W_s _W_s0 W_t _W_tBig hUs hUtBig hτ hInv hρ hLocal hLeft hRight m d Q w hQ hw
  obtain ⟨hIQ, hRound⟩ := hInv m Q hQ
  have hw' := hρ d w hw
  have hAct := (hG1.2.2.2.1 V_s r_s s_s h_s hrs hss).1 m d (φInv Q) (ρ d w) (restrict_symbol hUs hIQ) hw'
  have hBig := (hG1.2.2.2.1 V_tBig r_tBig s_tBig h_tBig hrtBig hstBig).1 m d Q w (restrict_symbol hUtBig hQ) hw
  have hOn := hτ.2.2.2.2 m d (φInv Q) (ρ d w) hIQ hw'
  have hComp := (hG1.2.2.2.1 V_t r_t s_t h_t hrt hst).2.1
    m (φ (φInv Q)) Q (τ d (ρ d w)) w hRound (hRight d w hw)
  have hEq : g1ModEqOn W_t (τ (m + d) (g1Act m (φInv Q) (ρ d w))) (g1Act m Q w) :=
    fun n p hp => (hOn n p hp).trans (hComp n p hp)
  have hR := hLocal (m + d) _ _ (hτ.2.1 (m + d) _ hAct) (restrict_section h_t ht hBig) hEq
  exact fun n p hp => (hR n p hp).symm.trans (hLeft (m + d) _ hAct n p hp)

private lemma buffered_reverse_guard
    (hG1 : T_g_1_local_model_v1)
    {N_s N_tBig : Set F1PhasePt} {V_s V_s0 V_t V_tBig : Set G1Q}
    {r_s s_s r_t s_t r_tBig s_tBig : ℝ}
    {φ φInv : F1ZSym → F1ZSym} {τ ρ : ℤ → G1ModForm → G1ModForm}
    (h_s : IsOpen V_s) (h_s0 : IsOpen V_s0) (hssub : V_s0 ⊆ V_s)
    (h_t : IsOpen V_t) (h_tBig : IsOpen V_tBig) (ht : V_t ⊆ V_tBig)
    (hrs : 0 < r_s) (hss : 0 < s_s) (hrt : 0 < r_t) (hst : 0 < s_t)
    (hrtBig : 0 < r_tBig) (hstBig : 0 < s_tBig) :
    let U_s := g1Tube V_s r_s s_s
    let U_t := g1Tube V_t r_t s_t
    let U_tBig := g1Tube V_tBig r_tBig s_tBig
    let W_s := g1ConeDom V_s
    let W_s0 := g1ConeDom V_s0
    let W_t := g1ConeDom V_t
    let W_tBig := g1ConeDom V_tBig
    (IsOpen U_s ∧ f1IsConic U_s ∧ U_s ⊆ N_s) →
    (IsOpen U_tBig ∧ f1IsConic U_tBig ∧ U_tBig ⊆ N_tBig) →
    h3Guard N_s W_s W_t φ τ →
    (∀ m Q, f1ZIsAnalytic m N_tBig Q → f1ZIsAnalytic m N_s (φInv Q) ∧
      f1ZEqOn U_t (φ (φInv Q)) Q) →
    (∀ d f, g1ModIsAnalytic d W_tBig f → g1ModIsAnalytic d W_s (ρ d f)) →
    (∀ d f g, g1ModIsAnalytic d W_t f → g1ModIsAnalytic d W_t g →
      g1ModEqOn W_t f g → g1ModEqOn W_s0 (ρ d f) (ρ d g)) →
    (∀ d f, g1ModIsAnalytic d W_s f → g1ModEqOn W_s0 (ρ d (τ d f)) f) →
    (∀ d f, g1ModIsAnalytic d W_tBig f → g1ModEqOn W_t (τ d (ρ d f)) f) →
    h3Guard N_tBig W_tBig W_s0 φInv ρ := by
  intro _U_s _U_t _U_tBig W_s W_s0 W_t W_tBig hUs hUtBig hτ hInv hρ hLocal hLeft hRight
  have htCone : W_t ⊆ W_tBig := fun _ hp => ⟨ht hp.1, hp.2⟩
  have hSemi : ∀ m d Q f, f1ZIsAnalytic m N_tBig Q → g1ModIsAnalytic d W_tBig f →
      g1ModEqOn W_s0 (ρ (m + d) (g1Act m Q f)) (g1Act m (φInv Q) (ρ d f)) :=
    buffered_reverse_semilinearity hG1 h_s h_t h_tBig ht hrs hss hrt hst hrtBig hstBig
      hUs hUtBig hτ hInv hρ hLocal hLeft hRight
  refine ⟨?_, fun d f hf => restrict_section h_s0 hssub (hρ d f hf), ?_, ?_, hSemi⟩
  · intro d f g hf hg he
    exact hLocal d f g (restrict_section h_t ht hf) (restrict_section h_t ht hg)
      (fun r p hp => he r p (htCone hp))
  · intro d f g hf hg
    let a := g1ModAdd (ρ d f) (ρ d g)
    have ha : g1ModIsAnalytic d W_s a := form_add_analytic W_s (hρ d f hf) (hρ d g hg)
    have hEq : g1ModEqOn W_t (τ d a) (g1ModAdd f g) := by
      intro r p hp
      have h := hτ.2.2.1 d _ _ (hρ d f hf) (hρ d g hg) r p hp
      simpa only [g1ModAdd, hRight d f hf r p hp, hRight d g hg r p hp] using h
    have h := hLocal d _ _ (hτ.2.1 d _ ha) (restrict_section h_t ht (form_add_analytic W_tBig hf hg)) hEq
    exact fun r p hp => (h r p hp).symm.trans (hLeft d a ha r p hp)
  · intro d c f hf
    let a := g1ModSmul c (ρ d f)
    have ha : g1ModIsAnalytic d W_s a := form_smul_analytic c (hρ d f hf)
    have hEq : g1ModEqOn W_t (τ d a) (g1ModSmul c f) := by
      intro r p hp
      have h := hτ.2.2.2.1 d c _ (hρ d f hf) r p hp
      simpa only [g1ModSmul, hRight d f hf r p hp] using h
    have h := hLocal d _ _ (hτ.2.1 d _ ha) (restrict_section h_t ht (form_smul_analytic c hf)) hEq
    exact fun r p hp => (h r p hp).symm.trans (hLeft d a ha r p hp)

private lemma evolved_module_roundtrips
    {W_s W_s0 W_t W_tBig : Set G1ModPt}
    {M MI : ℤ → G1ModForm → G1ModForm}
    {S SI : G1ModForm → G1ModForm}
    (hM : ∀ d f, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_s (M d f))
    (hMI : ∀ d f, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_s (MI d f))
    (hLeft : ∀ d f, g1ModIsAnalytic d W_s f → g1ModEqOn W_s0 (MI d (M d f)) f)
    (hRight : ∀ d f, g1ModIsAnalytic d W_s f → g1ModEqOn W_s (M d (MI d f)) f)
    (hMILoc : ∀ d f g, g1ModIsAnalytic d W_s0 f → g1ModIsAnalytic d W_s0 g →
      g1ModEqOn W_s0 f g → g1ModEqOn W_s0 (MI d f) (MI d g))
    (hRestrict : ∀ d f, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_s0 f)
    (hSLoc : ∀ d f g, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_s g →
      g1ModEqOn W_s f g → g1ModEqOn W_t (S f) (S g))
    (hSI : ∀ d f, g1ModIsAnalytic d W_tBig f → g1ModIsAnalytic d W_s (SI f))
    (hSLeft : ∀ d f, g1ModIsAnalytic d W_s f →
      g1ModIsAnalytic d W_s0 (SI (S f)) ∧ g1ModEqOn W_s0 (SI (S f)) f)
    (hSRight : ∀ d f, g1ModIsAnalytic d W_tBig f → g1ModEqOn W_t (S (SI f)) f) :
    let τ := fun d f => S (M d f)
    let ρ := fun d f => MI d (SI f)
    (∀ d f, g1ModIsAnalytic d W_s f → g1ModEqOn W_s0 (ρ d (τ d f)) f) ∧
    (∀ d f, g1ModIsAnalytic d W_tBig f → g1ModEqOn W_t (τ d (ρ d f)) f) := by
  intro _τ _ρ
  constructor
  · intro d f hf n p hp
    have hMf := hM d f hf
    obtain ⟨hA, hEq⟩ := hSLeft d _ hMf
    have h := hMILoc d _ _ hA (hRestrict d _ hMf) hEq n p hp
    exact h.trans (hLeft d f hf n p hp)
  · intro d f hf n p hp
    have h := hSI d f hf
    have hEq := hSLoc d _ _ (hM d _ (hMI d _ h)) h (hRight d _ h) n p hp
    exact hEq.trans (hSRight d f hf n p hp)

theorem S_h_3_normalized_fixed_volterra_on_parents_v1_v1
    (hG1 : T_g_1_local_model_v1)
    (hTriple : T_h_3_buffered_guarded_module_triple_on_operator_parent_v1) :
    T_h_3_normalized_fixed_volterra_on_parents_v1 := by
  intro V₀' Vₘ V₀ V₁ V₂' Vₛ V₂ r₀' s₀' rₘ sₘ r₀ s₀ r₁ s₁ r₂' s₂' rₛ sₛ r₂ s₂
    N₀ Nₛ φ₀₁ φ₁₂ φ₀₂ φInv Φ₀₁ Φ₁₂ Φ₀₂ ΦInv C T₀₁ T₁₂ M MI S SI p q k s₀₁ s₁₂ s₀₂
    hV₀' hVₘ hV₀ hV₀'ₘ hVₘ₀ hV₁ hV₂' hV₂'c hV₂'ne hVₛ hV₂'S hVS₂ hV₂
    hr₀' hs₀' hr₀'₀ hs₀'₀ hrₘ hsₘ hr₁ hs₁ hr₂' hs₂' hr₂'₂ hs₂'₂ hrₛ hsₛ
    hp hq hk hMark₀₁ hs01 hs12 hs02
    _U₀ _Uₘ _U₁ _U₂' _Uₛ _U₂ W₀' W₀ Wₘ _W₁ W₂' Wₛ _W₂ _Guard T₀₂ R₀₂
    hU0 hUs hφ01 hφ12 hφ02 hφInv hOpLeft hOpRight hC hUnit hUnLeft hUnRight hAssoc
    hT01 hT12 hT02 hMAnSmall hMLocSmall hMLinSmall hSLocSmall hSLinSmall hT02middle
    hMMI hMILoc hSLoc hSI hSLeft hSRight hRLoc
    _e₀₁ _e₁₂ _e₀₂ he01 he12 he02
  have hV₀'₀ := hV₀'ₘ.trans hVₘ₀
  have hV₂'₂ := hV₂'S.trans hVS₂
  have hr₀ := hr₀'.trans_le hr₀'₀
  have hs₀ := hs₀'.trans_le hs₀'₀
  obtain ⟨hMLeft, hMRight⟩ := evolved_module_roundtrips
    (W_s := Wₛ) (W_s0 := W₂') (W_t := Wₘ) (W_tBig := W₀) (M := M) (MI := MI) (S := S) (SI := SI)
    (fun d f hf => (hMMI d f hf).1) (fun d f hf => (hMMI d f hf).2.1)
    (fun d f hf n pt hpt => (hMMI d f hf).2.2.1 n pt ⟨hV₂'S hpt.1, hpt.2⟩)
    (fun d f hf => (hMMI d f hf).2.2.2) hMILoc
    (fun d f hf => restrict_section hV₂' hV₂'S hf) hSLoc hSI hSLeft hSRight
  have hRAn (d : ℤ) (f : G1ModForm) (hf : g1ModIsAnalytic d W₀ f) :
      g1ModIsAnalytic d Wₛ (R₀₂ d f) := (hMMI d _ (hSI d f hf)).2.1
  have hR := buffered_reverse_guard hG1 hVₛ hV₂' hV₂'S hVₘ hV₀ hVₘ₀
    hrₛ hsₛ hrₘ hsₘ hr₀ hs₀ hUs hU0
    hT02middle hOpRight hRAn hRLoc hMLeft hMRight
  have hRight (d : ℤ) (f : G1ModForm) (hf : g1ModIsAnalytic d W₀ f) :
      g1ModEqOn W₀' (T₀₂ d (R₀₂ d f)) f :=
    fun n pt hp' => hMRight d f hf n pt ⟨hV₀'ₘ hp'.1, hp'.2⟩
  have hT02local (d : ℤ) (f g : G1ModForm) (hf : g1ModIsAnalytic d W₂' f)
      (hg : g1ModIsAnalytic d W₂' g) (he : g1ModEqOn W₂' f g) :
      g1ModEqOn W₀' (T₀₂ d f) (T₀₂ d g) :=
    hSLocSmall _ _ (hMLocSmall d f g hf hg he)
  have hT02linear (d : ℤ) (c : ℂ) (f : G1ModForm) (hf : g1ModIsAnalytic d W₂' f) :
      g1ModEqOn W₀' (T₀₂ d (g1ModSmul c f)) (g1ModSmul c (T₀₂ d f)) := by
    have hEq := hSLocSmall _ _ (hMLinSmall d c f hf)
    have hLin := hSLinSmall d c _ (hMAnSmall d f hf)
    exact fun n pt hp' => (hEq n pt hp').trans (hLin n pt hp')
  exact normalized_buffered_core hG1 hTriple V₀' V₀ V₁ V₂' V₂
    r₀' s₀' r₀ s₀ r₁ s₁ r₂' s₂' r₂ s₂
    N₀ φ₀₁ φ₁₂ φ₀₂ φInv Φ₀₁ Φ₁₂ Φ₀₂ ΦInv C T₀₁ T₁₂ T₀₂ R₀₂ p q k s₀₁ s₁₂ s₀₂
    hV₀' hV₀ hV₀'₀ hV₁ hV₂' hV₂'c hV₂'ne hV₂ hV₂'₂
    hr₀' hs₀' hr₀'₀ hs₀'₀ hr₁ hs₁ hr₂' hs₂' hr₂'₂ hs₂'₂ hp hq hk hMark₀₁
    hs01 hs12 hs02 hU0 hφ01 hφ12 hφ02 hφInv hOpLeft hC hUnit hUnLeft hUnRight hAssoc
    hT01 hT12 hT02 hT02local hT02linear hR hRight he01 he12 he02

end ProjectiveTwistorEinsteinGerms.Cards
