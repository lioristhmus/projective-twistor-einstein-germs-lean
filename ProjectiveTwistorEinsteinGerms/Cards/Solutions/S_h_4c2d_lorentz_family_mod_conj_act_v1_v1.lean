module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_conj_act_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part A: Generic Schwarz Reflection, `fderiv` Conjugation, and Basic Helpers -/

private def s33b2a2b_swapM : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

private def s33b2a2b_swapA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

private def s33b2a2b_conjAng (q : H3ModQ) : H3ModQ :=
  ![star (q 1), star (q 0)]

private lemma s33b2a2b_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun i => by fin_cases i <;> rfl

private lemma s33b2a2b_h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) : IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma s33b2a2b_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) : IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma s33b2a2b_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma s33b2a2b_h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q := funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private lemma s33b2a2b_schwarz_hasFDerivAt
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (σ : E →L[ℝ] F) (hσ : ∀ (c : ℂ) (v : E), σ (c • v) = star c • σ v)
    {g : F → ℂ} {x : E} (hg : DifferentiableAt ℂ g (σ x)) :
    let L' : E →L[ℂ] ℂ :=
      { toLinearMap :=
          { toFun := fun v => star (fderiv ℂ g (σ x) (σ v))
            map_add' := fun u v => by simp [map_add]
            map_smul' := fun c v => by simp [hσ, map_smul, mul_comm] }
        cont := Complex.continuous_conj.comp ((fderiv ℂ g (σ x)).continuous.comp σ.continuous) }
    HasFDerivAt (fun y : E => star (g (σ y))) L' x := by
  intro L'
  have hComp : HasFDerivAt (fun y : E => star (g (σ y)))
      (Complex.conjCLE.toContinuousLinearMap.comp (((fderiv ℂ g (σ x)).restrictScalars ℝ).comp σ)) x :=
    (Complex.conjCLE.hasFDerivAt (x := g (σ x))).comp x
      ((hg.hasFDerivAt.restrictScalars ℝ).comp x σ.hasFDerivAt)
  have hL : L'.restrictScalars ℝ =
      Complex.conjCLE.toContinuousLinearMap.comp (((fderiv ℂ g (σ x)).restrictScalars ℝ).comp σ) := by
    ext v; rfl
  rw [← hL] at hComp
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr (hasFDerivAt_iff_isLittleO_nhds_zero.mp hComp)

private lemma s33b2a2b_schwarz_fderiv
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (σ : E →L[ℝ] F) (hσ : ∀ (c : ℂ) (v : E), σ (c • v) = star c • σ v)
    {g : F → ℂ} {x : E} (hg : DifferentiableAt ℂ g (σ x)) (v : E) :
    fderiv ℂ (fun y : E => star (g (σ y))) x v = star (fderiv ℂ g (σ x) (σ v)) :=
  congrArg (fun A : E →L[ℂ] ℂ => A v) (s33b2a2b_schwarz_hasFDerivAt σ hσ hg).fderiv

private lemma s33b2a2b_schwarz_analyticAt (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (σ : E →L[ℝ] F) (hσ : ∀ (c : ℂ) (v : E), σ (c • v) = star c • σ v)
    {g : F → ℂ} {x : E} (hg : AnalyticAt ℂ g (σ x)) :
    AnalyticAt ℂ (fun y : E => star (g (σ y))) x := by
  obtain ⟨U, hUsub, hUo, hσxU⟩ := _root_.mem_nhds_iff.mp hg.eventually_analyticAt
  have hPreO : IsOpen (σ ⁻¹' U) := hUo.preimage σ.continuous
  exact hC2a.1.1 E (σ ⁻¹' U) (fun y : E => star (g (σ y))) hPreO (fun y hy =>
    (s33b2a2b_schwarz_hasFDerivAt σ hσ (hUsub hy).differentiableAt).differentiableAt.differentiableWithinAt)
    x hσxU

private def s33b2a2b_conjVecCLM (m : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j)

private def s33b2a2b_conjPhaseCLM : F1PhasePt →L[ℝ] F1PhasePt :=
  ((s33b2a2b_conjVecCLM 3).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℂ) (Fin 3 → ℂ))).prod
    ((s33b2a2b_conjVecCLM 3).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℂ) (Fin 3 → ℂ)))

private def s33b2a2b_conjModPtCLM : H3ModPt →L[ℝ] H3ModPt :=
  ((s33b2a2b_conjVecCLM 2).comp (ContinuousLinearMap.fst ℝ H3ModQ ℂ)).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ H3ModQ ℂ))

private def s33b2a2b_conjAngCLM : H3ModQ →L[ℝ] H3ModQ :=
  ContinuousLinearMap.pi fun j : Fin 2 =>
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) (match j with | 0 => 1 | 1 => 0))

/-! ### Part B: `opModSecConj` Analyticity and `h4GermStdModAct` Conjugation Law (Clause 1) -/

private lemma s33b2a2b_plainConj_iter_phase {U : Set F1PhasePt} (hUo : IsOpen U)
    (v : F1PhasePt) (hv : s33b2a2b_conjPhaseCLM v = v) :
    ∀ (n : ℕ) (f : F1PhasePt → ℂ), AnalyticOnNhd ℂ f U →
      ∀ q ∈ f1ConjPhaseSet U,
        ((fun g : F1PhasePt → ℂ => fun w => fderiv ℂ g w v)^[n]
          (fun w => star (f (s33b2a2b_conjPhaseCLM w)))) q =
        star (((fun g : F1PhasePt → ℂ => fun w => fderiv ℂ g w v)^[n] f) (s33b2a2b_conjPhaseCLM q)) := by
  intro n
  induction n with
  | zero => intro f _ q _; rfl
  | succ n ih =>
    intro f hf q hq
    have hD_an : AnalyticOnNhd ℂ (fun w => fderiv ℂ f w v) U := fun w hw =>
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf w hw).fderiv
    have hEqOn : Set.EqOn (fun w => fderiv ℂ (fun z => star (f (s33b2a2b_conjPhaseCLM z))) w v)
        (fun w => star (fderiv ℂ f (s33b2a2b_conjPhaseCLM w) v)) (f1ConjPhaseSet U) := fun w hw => by
      have hσ : ∀ (c : ℂ) (u : F1PhasePt), s33b2a2b_conjPhaseCLM (c • u) = star c • s33b2a2b_conjPhaseCLM u :=
        fun c u => Prod.ext (funext fun j => by simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
          (funext fun j => by simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
      dsimp only
      rw [s33b2a2b_schwarz_fderiv s33b2a2b_conjPhaseCLM hσ (hf _ hw).differentiableAt v, hv]
    have hPreO : IsOpen (f1ConjPhaseSet U) := hUo.preimage s33b2a2b_conjPhaseCLM.continuous
    have hStep : ∀ (m : ℕ) (g1 g2 : F1PhasePt → ℂ), Set.EqOn g1 g2 (f1ConjPhaseSet U) →
        ∀ w ∈ f1ConjPhaseSet U,
          ((fun g : F1PhasePt → ℂ => fun z => fderiv ℂ g z v)^[m] g1) w =
          ((fun g : F1PhasePt → ℂ => fun z => fderiv ℂ g z v)^[m] g2) w := by
      intro m; induction m with
      | zero => intro g1 g2 hEq w hw; exact hEq hw
      | succ m ihm =>
        intro g1 g2 hEq w hw
        simp only [Function.iterate_succ_apply]
        refine ihm _ _ (fun z hz => ?_) w hw
        have hEv : g1 =ᶠ[𝓝 z] g2 := Filter.eventually_of_mem (hPreO.mem_nhds hz) hEq
        exact congrArg (fun A : F1PhasePt →L[ℂ] ℂ => A v) hEv.fderiv_eq
    simp only [Function.iterate_succ_apply]
    exact (hStep n _ _ hEqOn q hq).trans (ih (fun w => fderiv ℂ f w v) hD_an q hq)

private lemma s33b2a2b_plainConj_iter_mod {W : Set H3ModPt} (hWo : IsOpen W)
    (v : H3ModPt) (hv : s33b2a2b_conjModPtCLM v = v) :
    ∀ (n : ℕ) (f : H3ModPt → ℂ), AnalyticOnNhd ℂ f W →
      ∀ qt ∈ s33b2a2b_conjModPtCLM ⁻¹' W,
        ((fun g : H3ModPt → ℂ => fun w => fderiv ℂ g w v)^[n]
          (fun w => star (f (s33b2a2b_conjModPtCLM w)))) qt =
        star (((fun g : H3ModPt → ℂ => fun w => fderiv ℂ g w v)^[n] f) (s33b2a2b_conjModPtCLM qt)) := by
  intro n
  induction n with
  | zero => intro f _ qt _; rfl
  | succ n ih =>
    intro f hf qt hqt
    have hD_an : AnalyticOnNhd ℂ (fun w => fderiv ℂ f w v) W := fun w hw =>
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf w hw).fderiv
    have hσ : ∀ (c : ℂ) (u : H3ModPt), s33b2a2b_conjModPtCLM (c • u) = star c • s33b2a2b_conjModPtCLM u :=
      fun c u => Prod.ext (funext fun j => by simp [s33b2a2b_conjModPtCLM, s33b2a2b_conjVecCLM])
        (by simp [s33b2a2b_conjModPtCLM])
    have hEqOn : Set.EqOn (fun w => fderiv ℂ (fun z => star (f (s33b2a2b_conjModPtCLM z))) w v)
        (fun w => star (fderiv ℂ f (s33b2a2b_conjModPtCLM w) v)) (s33b2a2b_conjModPtCLM ⁻¹' W) := fun w hw => by
      dsimp only
      rw [s33b2a2b_schwarz_fderiv s33b2a2b_conjModPtCLM hσ (hf _ hw).differentiableAt v, hv]
    have hPreO : IsOpen (s33b2a2b_conjModPtCLM ⁻¹' W) := hWo.preimage s33b2a2b_conjModPtCLM.continuous
    have hStep : ∀ (m : ℕ) (g1 g2 : H3ModPt → ℂ), Set.EqOn g1 g2 (s33b2a2b_conjModPtCLM ⁻¹' W) →
        ∀ w ∈ s33b2a2b_conjModPtCLM ⁻¹' W,
          ((fun g : H3ModPt → ℂ => fun z => fderiv ℂ g z v)^[m] g1) w =
          ((fun g : H3ModPt → ℂ => fun z => fderiv ℂ g z v)^[m] g2) w := by
      intro m; induction m with
      | zero => intro g1 g2 hEq w hw; exact hEq hw
      | succ m ihm =>
        intro g1 g2 hEq w hw
        simp only [Function.iterate_succ_apply]
        refine ihm _ _ (fun z hz => ?_) w hw
        have hEv : g1 =ᶠ[𝓝 z] g2 := Filter.eventually_of_mem (hPreO.mem_nhds hz) hEq
        exact congrArg (fun A : H3ModPt →L[ℂ] ℂ => A v) hEv.fderiv_eq
    simp only [Function.iterate_succ_apply]
    exact (hStep n _ _ hEqOn qt hqt).trans (ih (fun w => fderiv ℂ f w v) hD_an qt hqt)

private lemma s33b2a2b_plainConj_weylZ {W : Set H3ModPt} (hWo : IsOpen W)
    (hWnz : ∀ qt ∈ W, qt.2 ≠ 0) :
    ∀ (h : ℕ) (f : H3ModPt → ℂ), AnalyticOnNhd ℂ f W →
      ∀ qt ∈ s33b2a2b_conjModPtCLM ⁻¹' W,
        (h3WeylZ^[h] (fun w => star (f (s33b2a2b_conjModPtCLM w)))) qt =
        star ((h3WeylZ^[h] f) (s33b2a2b_conjModPtCLM qt)) := by
  intro h
  induction h with
  | zero => intro f _ qt _; rfl
  | succ h ih =>
    intro f hf qt hqt
    have hσ : ∀ (c : ℂ) (u : H3ModPt), s33b2a2b_conjModPtCLM (c • u) = star c • s33b2a2b_conjModPtCLM u :=
      fun c u => Prod.ext (funext fun j => by simp [s33b2a2b_conjModPtCLM, s33b2a2b_conjVecCLM])
        (by simp [s33b2a2b_conjModPtCLM])
    have hv : s33b2a2b_conjModPtCLM ((0 : H3ModQ), (1 : ℂ)) = ((0 : H3ModQ), (1 : ℂ)) :=
      Prod.ext (funext fun j => by simp [s33b2a2b_conjModPtCLM, s33b2a2b_conjVecCLM]) (by simp [s33b2a2b_conjModPtCLM])
    have hWAn : AnalyticOnNhd ℂ (h3WeylZ f) W := fun w hw => by
      have hDt : AnalyticAt ℂ (h3ModDt f) w :=
        ((ContinuousLinearMap.apply ℂ ℂ ((0 : H3ModQ), (1 : ℂ))).analyticAt _).comp (hf w hw).fderiv
      exact hDt.neg.add ((analyticAt_const.div (analyticAt_const.mul analyticAt_snd)
        (mul_ne_zero two_ne_zero (hWnz w hw))).mul (hf w hw))
    have hEqOn : Set.EqOn (h3WeylZ (fun w => star (f (s33b2a2b_conjModPtCLM w))))
        (fun w => star (h3WeylZ f (s33b2a2b_conjModPtCLM w))) (s33b2a2b_conjModPtCLM ⁻¹' W) := fun w hw => by
      simp only [h3WeylZ, h3ModDt]
      rw [s33b2a2b_schwarz_fderiv s33b2a2b_conjModPtCLM hσ (hf _ hw).differentiableAt ((0 : H3ModQ), (1 : ℂ)), hv]
      simp [s33b2a2b_conjModPtCLM]
    have hPreO : IsOpen (s33b2a2b_conjModPtCLM ⁻¹' W) := hWo.preimage s33b2a2b_conjModPtCLM.continuous
    have hStep : ∀ (m : ℕ) (g1 g2 : H3ModPt → ℂ), Set.EqOn g1 g2 (s33b2a2b_conjModPtCLM ⁻¹' W) →
        ∀ w ∈ s33b2a2b_conjModPtCLM ⁻¹' W, (h3WeylZ^[m] g1) w = (h3WeylZ^[m] g2) w := by
      intro m; induction m with
      | zero => intro g1 g2 hEq w hw; exact hEq hw
      | succ m ihm =>
        intro g1 g2 hEq w hw
        simp only [Function.iterate_succ_apply]
        refine ihm _ _ (fun z hz => ?_) w hw
        have hEv : g1 =ᶠ[𝓝 z] g2 := Filter.eventually_of_mem (hPreO.mem_nhds hz) hEq
        have hD : h3ModDt g1 z = h3ModDt g2 z :=
          congrArg (fun A : H3ModPt →L[ℂ] ℂ => A ((0 : H3ModQ), (1 : ℂ))) hEv.fderiv_eq
        simp only [h3WeylZ, hD, hEq hz]
    simp only [Function.iterate_succ_apply]
    exact (hStep h _ _ hEqOn qt hqt).trans (ih (h3WeylZ f) hWAn qt hqt)

private lemma s33b2a2b_clause1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (V : Set H3ModQ) (rZ rTh : ℝ) (m d : ℤ) (P : F1ZSym) (v : OpModSec)
    (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModIsAnalytic d (h1SymbolCone (s33b2a2b_conjAng ⁻¹' V)) (opModSecConj v) ∧
    (f1ZIsAnalytic m (h3Tube V rZ rTh) P →
      opModEqOn (h1SymbolCone (s33b2a2b_conjAng ⁻¹' V))
        (opModSecConj (h4GermStdModAct P v))
        (h4GermStdModAct (h4LinearBaseOp s33b2a2b_swapM (f1ZConj P)) (opModSecConj v))) := by
  let V_c : Set H3ModQ := conjVec ⁻¹' V
  let V_s : Set H3ModQ := s33b2a2b_conjAng ⁻¹' V
  have hVco : IsOpen V_c := by
    convert hVo.preimage (s33b2a2b_conjVecCLM 2).continuous using 1
    ext q; rfl
  have hVso : IsOpen V_s := by
    convert hVo.preimage s33b2a2b_conjAngCLM.continuous using 1
    ext q; simp [V_s, Set.mem_preimage]
    have hEq : s33b2a2b_conjAng q = s33b2a2b_conjAngCLM q :=
      funext fun j => by fin_cases j <;> simp [s33b2a2b_conjAng, s33b2a2b_conjAngCLM]
    rw [hEq]
  let f : H3ModForm := opModToH3Form d v
  let plainF : H3ModForm := fun r q t => star (f r (conjVec q) (star t))
  have hσM : ∀ (c : ℂ) (u : H3ModPt), s33b2a2b_conjModPtCLM (c • u) = star c • s33b2a2b_conjModPtCLM u :=
    fun c u => Prod.ext (funext fun j => by simp [s33b2a2b_conjModPtCLM, s33b2a2b_conjVecCLM])
      (by simp [s33b2a2b_conjModPtCLM])
  have hSetEq : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
    ext qt; simp [opModToH3Set, h1SymbolCone, h3ConeDom, s33b2a2b_vec2_eta]
  have hfAn : h3ModIsAnalytic d (h3ConeDom V) f := hSetEq ▸ hv.2
  have hConePre : s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V = h3ConeDom V_c := by
    ext qt; simp [h3ConeDom, V_c, s33b2a2b_conjModPtCLM, s33b2a2b_conjVecCLM]; intro _; rfl
  have hPlainAn : h3ModIsAnalytic d (h3ConeDom V_c) plainF := by
    refine ⟨(hVco.preimage continuous_fst).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd),
      fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun qt hqt => hqt.2, fun r => ⟨?_, ?_⟩, ?_⟩
    · intro qt hqt
      have hqt' : s33b2a2b_conjModPtCLM qt ∈ h3ConeDom V := by rwa [← Set.mem_preimage, hConePre]
      exact s33b2a2b_schwarz_analyticAt hC2a s33b2a2b_conjModPtCLM hσM ((hfAn.2.2.2.1 r).1 _ hqt')
    · intro qt hqt c hc
      have hqt' : s33b2a2b_conjModPtCLM qt ∈ h3ConeDom V := by rwa [← Set.mem_preimage, hConePre]
      have hEqPt : s33b2a2b_conjModPtCLM qt = (conjVec qt.1, star qt.2) := Prod.ext rfl rfl
      have hH := (hfAn.2.2.2.1 r).2 _ hqt' (star c) (star_ne_zero.mpr hc)
      simp only [h3ModPiece, hEqPt] at hH
      change star (f r (conjVec qt.1) (star (c * qt.2))) = c ^ (d - (r : ℤ)) * star (f r (conjVec qt.1) (star qt.2))
      rw [star_mul', hH, star_mul', star_zpow₀, star_star]
    · intro K hKc hK
      let K' : Set H3ModPt := s33b2a2b_conjModPtCLM '' K
      have hK'sub : K' ⊆ h3ConeDom V := by rintro _ ⟨qt, hqt, rfl⟩; rw [← Set.mem_preimage, hConePre]; exact hK hqt
      obtain ⟨M, A, hM, hA, hG⟩ := hfAn.2.2.2.2 K' (hKc.image s33b2a2b_conjModPtCLM.continuous) hK'sub
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      have hEqPt : s33b2a2b_conjModPtCLM qt = (conjVec qt.1, star qt.2) := Prod.ext rfl rfl
      simpa [plainF, norm_star, hEqPt] using hG r (s33b2a2b_conjModPtCLM qt) ⟨qt, hqt, rfl⟩
  have hSwapDet : s33b2a2b_swapA.det ≠ 0 := by simp [s33b2a2b_swapA, Matrix.det_fin_two]
  have hSwapMEq : Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, s33b2a2b_swapA 0 0, s33b2a2b_swapA 0 1],
      ![0, s33b2a2b_swapA 1 0, s33b2a2b_swapA 1 1]] = s33b2a2b_swapM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a2b_swapA, s33b2a2b_swapM]
  have hSwapMInv : s33b2a2b_swapM⁻¹.transpose = s33b2a2b_swapM := by
    have hMul : s33b2a2b_swapM * s33b2a2b_swapM = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a2b_swapM, Matrix.mul_apply, Fin.sum_univ_three]
    have hInv : s33b2a2b_swapM⁻¹ = s33b2a2b_swapM := Matrix.inv_eq_right_inv hMul
    rw [hInv]; ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a2b_swapM]
  have hMapA : Set.MapsTo (fun q : H3ModQ => s33b2a2b_swapA.mulVec q) V_s V_c := fun q hq => by
    have hEq : conjVec (s33b2a2b_swapA.mulVec q) = s33b2a2b_conjAng q :=
      funext fun j => by fin_cases j <;> simp [s33b2a2b_swapA, s33b2a2b_conjAng, conjVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change s33b2a2b_conjAng q ∈ V at hq
    simpa [V_c, Set.mem_preimage, hEq] using hq
  have hMapPhase : Set.MapsTo (h4LinearBasePhase s33b2a2b_swapM) (h3Tube V_s rZ rTh) (h3Tube V_c rZ rTh) := fun pt hpt => by
    have hBase : h3BaseQ (h4LinearBasePhase s33b2a2b_swapM pt) = s33b2a2b_swapA.mulVec (h3BaseQ pt) :=
      funext fun j => by fin_cases j <;> simp [h4LinearBasePhase, h3BaseQ, s33b2a2b_swapM, s33b2a2b_swapA, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    have h0 : (h4LinearBasePhase s33b2a2b_swapM pt).1 0 = pt.1 0 := by
      simp [h4LinearBasePhase, s33b2a2b_swapM, dotProduct, Fin.sum_univ_three]
    have hp0 : (h4LinearBasePhase s33b2a2b_swapM pt).2 0 = pt.2 0 := by
      simp only [h4LinearBasePhase, hSwapMInv]
      simp [s33b2a2b_swapM, dotProduct, Fin.sum_univ_three]
    have hp1 : (h4LinearBasePhase s33b2a2b_swapM pt).2 1 = pt.2 2 := by
      simp only [h4LinearBasePhase, hSwapMInv]
      simp [s33b2a2b_swapM, dotProduct, Fin.sum_univ_three]
    have hp2 : (h4LinearBasePhase s33b2a2b_swapM pt).2 2 = pt.2 1 := by
      simp only [h4LinearBasePhase, hSwapMInv]
      simp [s33b2a2b_swapM, dotProduct, Fin.sum_univ_three]
    exact ⟨by rw [hp0]; exact hpt.1, by rw [hBase]; exact hMapA hpt.2.1,
      by rw [h0]; exact hpt.2.2.1, by rw [hp1, hp0]; exact hpt.2.2.2.2, by rw [hp2, hp0]; exact hpt.2.2.2.1⟩
  have hLin := (hB2a.1.1 s33b2a2b_swapA 1 1 hSwapDet one_ne_zero one_ne_zero).2 V_c V_s rZ rTh rZ rTh
    hVco hVso hrZ hrTh hrZ hrTh hMapA (by rwa [hSwapMEq])
  have hFormEq : opModToH3Form d (opModSecConj v) = h4LinearModPull s33b2a2b_swapA 1 1 plainF := by
    funext r q t
    have h1 : conjVec (s33b2a2b_swapA.mulVec q) = s33b2a2b_conjAng q :=
      funext fun j => by fin_cases j <;> simp [s33b2a2b_swapA, s33b2a2b_conjAng, conjVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [opModToH3Form, opModSecConj, h4LinearModPull, plainF, f, h1, s33b2a2b_conjAng, conjAngular]
  have hSetEqS : opModToH3Set (h1SymbolCone V_s) = h3ConeDom V_s := by
    ext qt; simp [opModToH3Set, h1SymbolCone, h3ConeDom, s33b2a2b_vec2_eta]
  have hConjAn : opModIsAnalytic d (h1SymbolCone V_s) (opModSecConj v) := by
    refine ⟨fun k hk pt hpt => ?_, ?_⟩
    · have hMem : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V := ⟨hpt.1, star_ne_zero.mpr hpt.2⟩
      simpa [opModSecConj] using congrArg star (hv.1 k hk _ hMem)
    · rw [hSetEqS, hFormEq]; exact hLin.1 d plainF hPlainAn
  refine ⟨hConjAn, fun hP => ?_⟩
  -- Prove `plainConj (h3Act m P f) = h3Act m (f1ZConj P) plainF` on `h3ConeDom V_c`
  have hTubePre : f1ConjPhaseSet (h3Tube V rZ rTh) = h3Tube V_c rZ rTh := by
    ext pt
    have hB : h3BaseQ (conjVec pt.1, conjVec pt.2) = conjVec (h3BaseQ pt) :=
      funext fun j => by fin_cases j <;> simp [h3BaseQ, conjVec]
    simp [f1ConjPhaseSet, h3Tube, V_c, hB, conjVec]
  have hPconjAn : f1ZIsAnalytic m (h3Tube V_c rZ rTh) (f1ZConj P) := by
    rw [← hTubePre]; exact hB2a.2.2.2.2.2.2.2.1 m (h3Tube V rZ rTh) P hP
  have hPlainAct : h3ModEqOn (h3ConeDom V_c)
      (fun r q t => star (h3Act m P f r (conjVec q) (star t)))
      (h3Act m (f1ZConj P) plainF) := by
    intro r qt hqt
    simp only [h3Act, Complex.star_def, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
    set b1 : ℕ := r - r0 - l - h - b0
    set β : Fin 2 → ℕ := ![b0, b1]
    set s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
    congr 1
    · -- `star (h3SymTaylorCoeff m P l h β (conjVec qt.1)) = h3SymTaylorCoeff m (f1ZConj P) l h β qt.1`
      simp only [h3SymTaylorCoeff, map_mul, map_inv₀, map_natCast]
      congr 1
      have hPieceAn : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (h3Tube V rZ rTh) :=
        (hP.2.2.2.1 l).1
      have hPtMem : ((![0, qt.1 0, qt.1 1], ![1, 0, 0]) : F1PhasePt) ∈ f1ConjPhaseSet (h3Tube V rZ rTh) := by
        rw [hTubePre]; exact s33b2a2b_h3Tube_lam0_mem hqt.1 hrZ hrTh one_ne_zero
      have hPtConj : s33b2a2b_conjPhaseCLM (![0, qt.1 0, qt.1 1], ![1, 0, 0]) =
          (![0, conjVec qt.1 0, conjVec qt.1 1], ![1, 0, 0]) :=
        Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM, conjVec])
          (funext fun j => by fin_cases j <;> simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
      have hvP2 : s33b2a2b_conjPhaseCLM ((0 : Fin 3 → ℂ), Pi.single 2 1) = (0, Pi.single 2 1) :=
        Prod.ext (funext fun j => by simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
          (funext fun j => by fin_cases j <;> simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
      have hvP1 : s33b2a2b_conjPhaseCLM ((0 : Fin 3 → ℂ), Pi.single 1 1) = (0, Pi.single 1 1) :=
        Prod.ext (funext fun j => by simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
          (funext fun j => by fin_cases j <;> simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
      have hvY0 : s33b2a2b_conjPhaseCLM (Pi.single 0 1, (0 : Fin 3 → ℂ)) = (Pi.single 0 1, 0) :=
        Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
          (funext fun j => by simp [s33b2a2b_conjPhaseCLM, s33b2a2b_conjVecCLM])
      have hIterAn : ∀ (v : F1PhasePt) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (h3Tube V rZ rTh) →
          AnalyticOnNhd ℂ ((fun g' : F1PhasePt → ℂ => fun w => fderiv ℂ g' w v)^[n] g) (h3Tube V rZ rTh) := by
        intro v n; induction n with
        | zero => intro g hg; exact hg
        | succ n ihn =>
          intro g hg; simp only [Function.iterate_succ_apply]
          exact ihn _ (fun w hw => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hg w hw).fderiv)
      have hF1 : ∀ w ∈ f1ConjPhaseSet (h3Tube V rZ rTh),
          ((f1DP 2)^[β 1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) w =
          star (((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ)))) (s33b2a2b_conjPhaseCLM w)) := fun w hw =>
        s33b2a2b_plainConj_iter_phase (s33b2a2b_h3Tube_open hVo rZ rTh) (0, Pi.single 2 1) hvP2 (β 1)
          (f1ZPiece P (m - (l : ℤ))) hPieceAn w hw
      have hAn1 := hIterAn (0, Pi.single 2 1) (β 1) (f1ZPiece P (m - (l : ℤ))) hPieceAn
      have hStepP : ∀ (v : F1PhasePt) (n : ℕ) (g1 g2 : F1PhasePt → ℂ),
          Set.EqOn g1 g2 (f1ConjPhaseSet (h3Tube V rZ rTh)) →
          ∀ w ∈ f1ConjPhaseSet (h3Tube V rZ rTh),
            ((fun g' : F1PhasePt → ℂ => fun z => fderiv ℂ g' z v)^[n] g1) w =
            ((fun g' : F1PhasePt → ℂ => fun z => fderiv ℂ g' z v)^[n] g2) w := by
        intro v n; induction n with
        | zero => intro g1 g2 hEq w hw; exact hEq hw
        | succ n ihn =>
          intro g1 g2 hEq w hw; simp only [Function.iterate_succ_apply]
          refine ihn _ _ (fun z hz => ?_) w hw
          have hEv : g1 =ᶠ[𝓝 z] g2 := Filter.eventually_of_mem (((s33b2a2b_h3Tube_open hVo rZ rTh).preimage
            s33b2a2b_conjPhaseCLM.continuous).mem_nhds hz) hEq
          exact congrArg (fun A : F1PhasePt →L[ℂ] ℂ => A v) hEv.fderiv_eq
      have hF2 : ∀ w ∈ f1ConjPhaseSet (h3Tube V rZ rTh),
          ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) w =
          star (((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))) (s33b2a2b_conjPhaseCLM w)) := fun w hw =>
        (hStepP (0, Pi.single 1 1) (β 0) _ _ hF1 w hw).trans
          (s33b2a2b_plainConj_iter_phase (s33b2a2b_h3Tube_open hVo rZ rTh) (0, Pi.single 1 1) hvP1 (β 0) _ hAn1 w hw)
      have hAn2 := hIterAn (0, Pi.single 1 1) (β 0) _ hAn1
      have hF3 := (hStepP (Pi.single 0 1, 0) h _ _ hF2 _ hPtMem).trans
        (s33b2a2b_plainConj_iter_phase (s33b2a2b_h3Tube_open hVo rZ rTh) (Pi.single 0 1, 0) hvY0 h _ hAn2 _ hPtMem)
      rw [hPtConj] at hF3; exact hF3.symm
    · -- `star ((h3WeylZ^[h] ...) (conjVec qt.1, star qt.2)) = (h3WeylZ^[h] ...) qt`
      have hConeO : IsOpen (h3ConeDom V) := (hVo.preimage continuous_fst).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)
      have hConeNz : ∀ w ∈ h3ConeDom V, w.2 ≠ 0 := fun _ hw => hw.2
      have hv0 : s33b2a2b_conjModPtCLM (Pi.single 0 1, (0 : ℂ)) = (Pi.single 0 1, 0) :=
        Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a2b_conjModPtCLM, s33b2a2b_conjVecCLM]) (by simp [s33b2a2b_conjModPtCLM])
      have hv1 : s33b2a2b_conjModPtCLM (Pi.single 1 1, (0 : ℂ)) = (Pi.single 1 1, 0) :=
        Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a2b_conjModPtCLM, s33b2a2b_conjVecCLM]) (by simp [s33b2a2b_conjModPtCLM])
      have hIterMAn : ∀ (v : H3ModPt) (n : ℕ) (g : H3ModPt → ℂ), AnalyticOnNhd ℂ g (h3ConeDom V) →
          AnalyticOnNhd ℂ ((fun g' : H3ModPt → ℂ => fun w => fderiv ℂ g' w v)^[n] g) (h3ConeDom V) := by
        intro v n; induction n with
        | zero => intro g hg; exact hg
        | succ n ihn =>
          intro g hg; simp only [Function.iterate_succ_apply]
          exact ihn _ (fun w hw => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hg w hw).fderiv)
      have hM1 : ∀ w ∈ s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V,
          ((h3ModDq 0)^[β 0] (h3ModPiece plainF r0)) w =
          star (((h3ModDq 0)^[β 0] (h3ModPiece f r0)) (s33b2a2b_conjModPtCLM w)) := fun w hw =>
        s33b2a2b_plainConj_iter_mod hConeO (Pi.single 0 1, 0) hv0 (β 0) (h3ModPiece f r0) (hfAn.2.2.2.1 r0).1 w hw
      have hAnM1 := hIterMAn (Pi.single 0 1, 0) (β 0) (h3ModPiece f r0) (hfAn.2.2.2.1 r0).1
      have hStepM : ∀ (v : H3ModPt) (n : ℕ) (g1 g2 : H3ModPt → ℂ),
          Set.EqOn g1 g2 (s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V) →
          ∀ w ∈ s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V,
            ((fun g' : H3ModPt → ℂ => fun z => fderiv ℂ g' z v)^[n] g1) w =
            ((fun g' : H3ModPt → ℂ => fun z => fderiv ℂ g' z v)^[n] g2) w := by
        intro v n; induction n with
        | zero => intro g1 g2 hEq w hw; exact hEq hw
        | succ n ihn =>
          intro g1 g2 hEq w hw; simp only [Function.iterate_succ_apply]
          refine ihn _ _ (fun z hz => ?_) w hw
          have hEv : g1 =ᶠ[𝓝 z] g2 := Filter.eventually_of_mem ((hConeO.preimage s33b2a2b_conjModPtCLM.continuous).mem_nhds hz) hEq
          exact congrArg (fun A : H3ModPt →L[ℂ] ℂ => A v) hEv.fderiv_eq
      have hM2 : ∀ w ∈ s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V,
          h3ModIterQ β (h3ModPiece plainF r0) w =
          star (h3ModIterQ β (h3ModPiece f r0) (s33b2a2b_conjModPtCLM w)) := fun w hw =>
        (hStepM (Pi.single 1 1, 0) (β 1) _ _ hM1 w hw).trans
          (s33b2a2b_plainConj_iter_mod hConeO (Pi.single 1 1, 0) hv1 (β 1) _ hAnM1 w hw)
      have hAnM2 := hIterMAn (Pi.single 1 1, 0) (β 1) _ hAnM1
      have hInnerAn : AnalyticOnNhd ℂ (fun w : H3ModPt => w.2 ^ s * h3ModIterQ β (h3ModPiece f r0) w) (h3ConeDom V) :=
        fun w hw => (analyticAt_snd.zpow (hConeNz w hw)).mul (hAnM2 w hw)
      have hInnerEq : Set.EqOn (fun w : H3ModPt => w.2 ^ s * h3ModIterQ β (h3ModPiece plainF r0) w)
          (fun w : H3ModPt => star ((s33b2a2b_conjModPtCLM w).2 ^ s * h3ModIterQ β (h3ModPiece f r0) (s33b2a2b_conjModPtCLM w)))
          (s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V) := fun w hw => by
        dsimp only
        rw [hM2 w hw, star_mul', star_zpow₀]; simp [s33b2a2b_conjModPtCLM]
      have hStepW : ∀ (n : ℕ) (g1 g2 : H3ModPt → ℂ),
          Set.EqOn g1 g2 (s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V) →
          ∀ w ∈ s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V, (h3WeylZ^[n] g1) w = (h3WeylZ^[n] g2) w := by
        intro n; induction n with
        | zero => intro g1 g2 hEq w hw; exact hEq hw
        | succ n ihn =>
          intro g1 g2 hEq w hw; simp only [Function.iterate_succ_apply]
          refine ihn _ _ (fun z hz => ?_) w hw
          have hEv : g1 =ᶠ[𝓝 z] g2 := Filter.eventually_of_mem ((hConeO.preimage s33b2a2b_conjModPtCLM.continuous).mem_nhds hz) hEq
          have hD : h3ModDt g1 z = h3ModDt g2 z :=
            congrArg (fun A : H3ModPt →L[ℂ] ℂ => A ((0 : H3ModQ), (1 : ℂ))) hEv.fderiv_eq
          simp only [h3WeylZ, hD, hEq hz]
      have hqtPre : qt ∈ s33b2a2b_conjModPtCLM ⁻¹' h3ConeDom V := by rwa [hConePre]
      exact ((hStepW h _ _ hInnerEq qt hqtPre).trans (s33b2a2b_plainConj_weylZ hConeO hConeNz h _ hInnerAn qt hqtPre)).symm
  -- Compose with `hLin.2` (`h4LinearModPull s33b2a2b_swapA 1 1`) and convert `h3Act` ↔ `h4GermStdModAct`!
  have hSwapOpAn : f1ZIsAnalytic m (h3Tube V_s rZ rTh) (h4LinearBaseOp s33b2a2b_swapM (f1ZConj P)) := by
    have hSh := (hB2a.1.1 s33b2a2b_swapA 1 1 hSwapDet one_ne_zero one_ne_zero).1
    rw [hSwapMEq] at hSh
    have hTubeSub : ∀ (W : Set H3ModQ), h3Tube W rZ rTh ⊆ f1ConicSector := fun _ _ h => h.1
    exact ((hSh (h3Tube V_c rZ rTh) (h3Tube V_s rZ rTh) (s33b2a2b_h3Tube_open hVco rZ rTh)
      (s33b2a2b_h3Tube_conic V_c rZ rTh) (hTubeSub V_c) (s33b2a2b_h3Tube_open hVso rZ rTh)
      (s33b2a2b_h3Tube_conic V_s rZ rTh) (hTubeSub V_s) hMapPhase).2.2.2.2.1 m (f1ZConj P) hPconjAn).1
  have hG1 := hB2a.1.2.2 V rZ rTh (h1SymbolCone V) m d P v hVo hrZ hrTh
    (s33b2a2b_h1SymbolCone_open hVo) (fun pt hpt => ⟨hpt.2, hpt.1⟩) hP hv
  have hG2 := hB2a.1.2.2 V_s rZ rTh (h1SymbolCone V_s) m d (h4LinearBaseOp s33b2a2b_swapM (f1ZConj P))
    (opModSecConj v) hVso hrZ hrTh (s33b2a2b_h1SymbolCone_open hVso) (fun pt hpt => ⟨hpt.2, hpt.1⟩)
    hSwapOpAn hConjAn
  have hLinAct := hLin.2 m d (f1ZConj P) plainF hPconjAn hPlainAn
  rw [hSwapMEq] at hLinAct
  intro k pt hpt
  have hptV : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V := ⟨hpt.1, star_ne_zero.mpr hpt.2⟩
  have hL1 : opModSecConj (h4GermStdModAct P v) k pt.1 pt.2 = star (opStdModAct m d P v k (conjAngular pt.1) (star pt.2)) := by
    simp only [opModSecConj, hG1 k _ hptV]
  rw [hL1, hG2 k pt hpt]
  by_cases hk : k ≤ m + d
  · set r : ℕ := (m + d - k).toNat
    have hqtS : (![pt.1.1, pt.1.2], pt.2) ∈ h3ConeDom V_s := ⟨hpt.1, hpt.2⟩
    have hqtC : (s33b2a2b_swapA.mulVec ![pt.1.1, pt.1.2], pt.2) ∈ h3ConeDom V_c := ⟨hMapA hpt.1, hpt.2⟩
    have h1 := hPlainAct r (s33b2a2b_swapA.mulVec ![pt.1.1, pt.1.2], pt.2) hqtC
    have h2 := hLinAct r (![pt.1.1, pt.1.2], pt.2) hqtS
    have hSwPt : conjVec (s33b2a2b_swapA.mulVec ![pt.1.1, pt.1.2]) = ![star pt.1.2, star pt.1.1] :=
      funext fun j => by fin_cases j <;> simp [s33b2a2b_swapA, conjVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [opStdModAct, opModOfH3Form, h4LinearModPull, one_mul, hk, ↓reduceIte] at h1 h2 ⊢
    rw [hFormEq]
    simpa [hSwPt, conjAngular, r, f] using h1.trans h2
  · simp [opStdModAct, opModOfH3Form, hk]


/-- Proof theorem for S3 Helper S3.3b2a2b0. -/
theorem S_h_4c2d_lorentz_family_mod_conj_act_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_mod_conj_act_v1 :=
  fun V rZ rTh m d P v hVo hrZ hrTh hv =>
    s33b2a2b_clause1 hC2a hB2a V rZ rTh m d P v hVo hrZ hrTh hv

end ProjectiveTwistorEinsteinGerms.Cards

end
