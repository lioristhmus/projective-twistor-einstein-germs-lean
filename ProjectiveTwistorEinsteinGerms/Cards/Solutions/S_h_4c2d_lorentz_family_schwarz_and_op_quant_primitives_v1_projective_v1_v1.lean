module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Solution Card for S3 Helper S3.2a (`S_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1_v1`)

Builds on `T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1` (S3.2a1) to prove all 5 clauses of
`T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1`, upgrading shifted contact
quantization (1d) and `F.base.opParent b` transition-operator preservation & local 4-tube
inverses (1e) to arbitrary open subcharts `Ω''`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Elementary `f4FamilyIsAnalytic` & Contact Phase Helpers -/

private lemma s32a_f4_mono {k : ℕ} {m : ℤ} {Ω Ω' : Set (H1PassiveParameterV1 k)}
    {U U' : Set F1PhasePt} {A : H1PassiveParameterV1 k → F1ZSym}
    (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hUsub : U' ⊆ U)
    (hA : f4FamilyIsAnalytic m Ω U A) : f4FamilyIsAnalytic m Ω' U' A :=
  ⟨⟨hΩ', hU'o, hU'c, fun p hp d hd q hq => hA.1.2.2.2.1 p (hΩsub hp) d hd q (hUsub hq),
    fun r => ⟨(hA.1.2.2.2.2 r).1.mono (Set.prod_mono hΩsub hUsub),
      fun p hp q hq c hc => (hA.1.2.2.2.2 r).2 p (hΩsub hp) q (hUsub hq) c hc⟩⟩,
   fun S K hSc hS hKc hK => hA.2 S K hSc (hS.trans hΩsub) hKc (hK.trans hUsub)⟩

private lemma s32a_f4_congr {k : ℕ} {m : ℤ} {Ω : Set (H1PassiveParameterV1 k)}
    {U : Set F1PhasePt} {A B : H1PassiveParameterV1 k → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) (hEq : ∀ p ∈ Ω, f1ZEqOn U (A p) (B p)) :
    f4FamilyIsAnalytic m Ω U B := by
  rcases hA with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩

private lemma s32a_f4_sub {k : ℕ} {m : ℤ} {Ω : Set (H1PassiveParameterV1 k)}
    {U : Set F1PhasePt} {A B : H1PassiveParameterV1 k → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) (hB : f4FamilyIsAnalytic m Ω U B) :
    f4FamilyIsAnalytic m Ω U (fun p => f1ZSub (A p) (B p)) := by
  refine ⟨⟨hA.1.1, hA.1.2.1, hA.1.2.2.1,
    fun p hp d hd q hq => by simp [f1ZSub, hA.1.2.2.2.1 p hp d hd q hq, hB.1.2.2.2.1 p hp d hd q hq],
    fun r => ⟨fun x hx => ((hA.1.2.2.2.2 r).1 x hx).sub ((hB.1.2.2.2.2 r).1 x hx),
      fun p hp q hq c hc => by
        have h1 := (hA.1.2.2.2.2 r).2 p hp q hq c hc
        have h2 := (hB.1.2.2.2.2 r).2 p hp q hq c hc
        simp only [f1ZPiece] at h1 h2 ⊢
        simp only [f1ZSub]; rw [h1, h2, mul_sub]⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M1, A1, hM1, hA1, hB1⟩ := hA.2 S K hSc hS hKc hK
      obtain ⟨M2, A2, hM2, hA2, hB2⟩ := hB.2 S K hSc hS hKc hK
      have hM : 0 ≤ M1 + M2 := add_nonneg hM1 hM2
      have hA_p : 0 < max A1 A2 := lt_of_lt_of_le hA1 (le_max_left _ _)
      refine ⟨M1 + M2, max A1 A2, hM, hA_p, fun p hp => ⟨hM, hA_p, fun r q hq => ?_⟩⟩
      have h1 := (hB1 p hp).2.2 r q hq; have h2 := (hB2 p hp).2.2 r q hq
      have hle1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
        gcongr; exact le_max_left _ _
      have hle2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
        gcongr; exact le_max_right _ _
      calc ‖f1ToDrop m (f1ZSub (A p) (B p)) r q.1 q.2‖
          ≤ ‖f1ToDrop m (A p) r q.1 q.2‖ + ‖f1ToDrop m (B p) r q.1 q.2‖ := norm_sub_le _ _
        _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
            add_le_add (h1.trans hle1) (h2.trans hle2)
        _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private lemma s32a_f4_coordY {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {U : Set F1PhasePt}
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY l) := by
  refine ⟨⟨hΩ, hUo, hUc, fun _ _ d hd _ _ => by simp [f1ZCoordY, f1OfDrop, hd], fun r => ⟨?_, ?_⟩⟩, ?_⟩
  · cases r with
    | zero =>
      intro x _
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt))).analyticAt x
    | succ r => intro _ _; exact analyticAt_const
  · intro _ _ q _ c _
    cases r with
    | zero => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ r => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
  · intro S K _ _ hKc _
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : F1PhasePt)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun _ _ => ⟨le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      have hqM : ‖q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hq
      have h1 : ‖q.1 l‖ ≤ ‖q‖ := (norm_le_pi_norm q.1 l).trans (le_max_left ‖q.1‖ ‖q.2‖)
      have hle : ‖q.1 l‖ ≤ max M 0 := h1.trans (hqM.trans (le_max_left M 0))
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero, le_refl, ↓reduceIte,
        pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact hle
    | succ r => simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]; positivity

private lemma s32a_f4_at_param {k : ℕ} {m : ℤ} {Ω : Set (H1PassiveParameterV1 k)}
    {U : Set F1PhasePt} {A : H1PassiveParameterV1 k → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : H1PassiveParameterV1 k} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma s32a_p9ToH2_cle :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt, (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := p9ToH2Pt, invFun := h2ToP9Pt,
      left_inv := fun y => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)) },
   fun _ => rfl, fun _ => rfl⟩

private lemma s32a_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]; simp only [max_assoc]; congr 1; ac_rfl

private lemma s32a_dist_eq_h2Norm (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  obtain ⟨L, hL, _⟩ := s32a_p9ToH2_cle
  rw [dist_eq_norm, ← s32a_norm_p9ToH2, ← hL, map_sub, hL, hL]

private lemma s32a_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s32a_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s32a_scale_contactToPhase {q : F1PhasePt} {t : ℂ} (hq : q.2 0 ≠ 0) (ht : t ≠ 0) :
    ((f1ContactToPhase (f1PhaseToContact q) t).1,
      (q.2 0 / t) • (f1ContactToPhase (f1PhaseToContact q) t).2) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by
      fin_cases i <;> simp only [f1ContactToPhase, f1PhaseToContact, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      · exact div_mul_cancel₀ _ ht
      · calc (q.2 0 / t) * (t * (q.2 1 / q.2 0)) = ((q.2 0 / t) * t) * (q.2 1 / q.2 0) := by ring
          _ = q.2 0 * (q.2 1 / q.2 0) := by rw [div_mul_cancel₀ _ ht]
          _ = q.2 1 := mul_div_cancel₀ _ hq
      · calc (q.2 0 / t) * (t * (q.2 2 / q.2 0)) = ((q.2 0 / t) * t) * (q.2 2 / q.2 0) := by ring
          _ = q.2 0 * (q.2 2 / q.2 0) := by rw [div_mul_cancel₀ _ ht]
          _ = q.2 2 := mul_div_cancel₀ _ hq)

private lemma s32a_f1ContactToPhase_cont :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) :=
  Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private lemma s32a_f1PhaseToContact_contOn : ContinuousOn f1PhaseToContact f1ConicSector := fun q hq =>
  continuousWithinAt_pi.mpr fun i => by
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_fst).continuousWithinAt

private lemma s32a_mem_conic_open_tube {V : Set F1PhasePt} {q₀ : F1PhasePt}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVs : V ⊆ f1ConicSector) (hq₀ : q₀ ∈ V) :
    ∃ r : ℝ, 0 < r ∧ h2ConicTube (p9ToH2Pt (f1PhaseToContact q₀)) r ⊆ V := by
  have hq0 : q₀.2 0 ≠ 0 := hVs hq₀
  have hcont : Continuous (fun y : P9Pt => f1ContactToPhase y (q₀.2 0)) :=
    s32a_f1ContactToPhase_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp (hVo.preimage hcont) (f1PhaseToContact q₀)
    (by rwa [Set.mem_preimage, s32a_contactToPhase_phaseToContact hq0])
  refine ⟨r, hr, fun q ⟨hq, hqR⟩ => ?_⟩
  have hy : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q₀) r := by
    rw [Metric.mem_ball, s32a_dist_eq_h2Norm]; exact hqR
  have hSc := hVc _ (hBr hy) (q.2 0 / q₀.2 0) (div_ne_zero hq hq0)
  rwa [s32a_scale_contactToPhase hq hq0] at hSc

private lemma s32a_f1ContactSymplect_homog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma s32a_localOpMap_comp {V1 V2 V3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 Φ12 : F1PhasePt → F1PhasePt}
    (hMap2 : Set.MapsTo Φ2 V3 V2) (hComp : ∀ q ∈ V3, Φ1 (Φ2 q) = Φ12 q)
    (h1 : f1IsLocalOpMap V1 V2 φ1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap V2 V3 φ2 (fun f q => f (Φ2 q))) :
    f1IsLocalOpMap V1 V3 (fun P => φ2 (φ1 P)) (fun f q => f (Φ12 q)) :=
  ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
   fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
   fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
   fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
   fun m P hP =>
     let a1 := h1.2.2.2.2.1 m P hP
     let a2 := h2.2.2.2.2.1 m _ a1.1
     ⟨a2.1, fun q hq => by dsimp only; rw [a2.2 q hq]; dsimp only; rw [a1.2 _ (hMap2 hq)]; dsimp only; rw [hComp q hq]⟩,
   fun m n P Q hP hQ d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
       (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
   fun m P hP d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
       (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma s32a_f1ZAdjoint_invol (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) : f1ZEqOn U (f1ZAdjoint 0 (f1ZAdjoint 0 P)) P := by
  have h2 := hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2
  intro d q hq
  by_cases hd : 0 < d
  · simp [f1ZAdjoint, f1OfDrop, hd, hP.1 d hd q hq]
  · push Not at hd
    have hto : f1ToDrop 0 (f1ZAdjoint 0 P) = f1DropAdjoint (f1ToDrop 0 P) := by
      funext r y p; simp [f1ToDrop, f1ZAdjoint, f1OfDrop]
    have hsub : (0 : ℤ) - ↑((0 - d).toNat) = d := by omega
    change f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 (f1ZAdjoint 0 P))) d q.1 q.2 = P d q.1 q.2
    rw [hto]; unfold f1OfDrop; simp only [hd, ↓reduceIte]
    have hres := h2.2.2.1 (0 - d).toNat q hq
    simpa only [f1ToDrop, hsub] using hres

private lemma s32a_unitary_adjoint (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) {U : Set F1PhasePt} {Q : F1ZSym}
    (hUo : IsOpen U) (hQ : g5IsNormalizedUnitary U Q) :
    g5IsNormalizedUnitary U (f1ZAdjoint 0 Q) := by
  have hAdjAn := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 U Q hQ.1
  have hProdC := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInv := s32a_f1ZAdjoint_invol hF1 hQ.1
  have h2 := hF1.2.2.1 U 0 0 (f1ToDrop 0 Q) (f1ToDrop 0 Q) hQ.1.2 hQ.1.2
  refine ⟨hAdjAn,
    ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, hd],
     fun q hq => by simpa [f1ZAdjoint, f1OfDrop, f1ToDrop, hQ.2.1.2 q hq] using h2.2.2.2.2.1 q hq⟩,
    fun d q hq => (hProdC U 0 0 _ _ _ _ hUo hInv (fun _ _ _ => rfl) d q hq).trans (hQ.2.2.2 d q hq),
    fun d q hq => (hProdC U 0 0 _ _ _ _ hUo (fun _ _ _ => rfl) hInv d q hq).trans (hQ.2.2.1 d q hq)⟩

/-! ### Universal Subset-Upgrade Engine & Part (1d) -/

private lemma s32a_coord_f4_implies_all_f4
    (hRaw : T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1)
    (hA1 : T_h_4a_closed_star_and_contracts_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {k : ℕ} (Ω_μ : Set (H1PassiveParameterV1 k)) (U_src U_tgt : Set F1PhasePt)
    (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (φ : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (_hΩ : IsOpen Ω_μ) (_hUso : IsOpen U_src) (_hUsc : f1IsConic U_src) (hUss : U_src ⊆ f1ConicSector)
    (_hUto : IsOpen U_tgt) (_hUtc : f1IsConic U_tgt) (hUts : U_tgt ⊆ f1ConicSector)
    (hDarb : ∀ μ ∈ Ω_μ, ∀ q ∈ U_tgt,
      let y := f1PhaseToContact q
      ∃ (Ω_q : Set (H1PassiveParameterV1 k)) (r_q : ℝ),
        IsOpen Ω_q ∧ μ ∈ Ω_q ∧ Ω_q ⊆ Ω_μ ∧ 0 < r_q ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2) (Ω_q ×ˢ Metric.ball y r_q) ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => ΦInv p.1 p.2) (Ω_q ×ˢ Metric.ball (Φ μ y) r_q) ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2) (Ω_q ×ˢ Metric.ball y r_q) ∧
        c μ y ≠ 0 ∧
        (∀ μ' ∈ Ω_q, ∀ y' ∈ Metric.ball y r_q, ∀ v : P9Pt,
          p81ContactForm (Φ μ' y') (fderiv ℂ (Φ μ') y' v) = c μ' y' * p81ContactForm y' v) ∧
        (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ, y), ΦInv p.1 (Φ p.1 p.2) = p.2) ∧
        (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ, Φ μ y), Φ p.1 (ΦInv p.1 p.2) = p.2))
    (hSh : ∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_src U_tgt (φ μ) (f1ContactSymplect (Φ μ) (c μ)))
    (hCoord : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω_μ U_tgt (fun μ => φ μ (f1ZCoordY l))) :
    ∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt)
      (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_μ →
      IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
      (∀ μ ∈ Ω'', Set.MapsTo (f1ContactSymplect (Φ μ) (c μ)) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω'' V_src P →
      f4FamilyIsAnalytic m Ω'' V_tgt (fun μ => φ μ (P μ)) := by
  let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun μ => f1ContactSymplect (Φ μ) (c μ)
  intro Ω'' V_src V_tgt m P hΩ'' hΩ''sub hVso hVsc hVs hVto hVtc hVt hMv hP
  refine hRaw.2.1 m Ω'' V_tgt (fun μ => φ μ (P μ)) hΩ'' hVto hVtc fun μ₁ hμ₁ q₁ hq₁ => ?_
  let y₁ := f1PhaseToContact q₁
  obtain ⟨Ω_q, r_q, hΩqo, hμ₁q, hΩqsub, hr_q, hΦ_q, hΦInv_q, hc_q, hc₁, hC_q, hIL_q, hIR_q⟩ :=
    hDarb μ₁ (hΩ''sub hμ₁) q₁ (hVt hq₁)
  obtain ⟨r_vt, hr_vt, hB_vt⟩ := s32a_mem_conic_open_tube hVto hVtc (hVt.trans hUts) hq₁
  have hq1_src : Φ_sym μ₁ q₁ ∈ V_src := hMv μ₁ hμ₁ hq₁
  have hpc_src : f1PhaseToContact (Φ_sym μ₁ q₁) = Φ μ₁ y₁ :=
    s32a_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc₁) (hUts (hVt hq₁)))
  obtain ⟨r_vs, hr_vs, hB_vs⟩ := s32a_mem_conic_open_tube hVso hVsc (hVs.trans hUss) hq1_src
  rw [hpc_src] at hB_vs
  let r₀ : ℝ := min r_q (min r_vt r_vs)
  have hr₀ : 0 < r₀ := lt_min hr_q (lt_min hr_vt hr_vs)
  obtain ⟨Ω_loc, r_in, _, W_src, W_tgt, W_rev, W_inv, k_new, kInv_new,
    hΩlo, hμ₁l, hΩlsub, hr_in, _, _, _,
    hWso, hWsc, hWssub, hWto, hWtc, hWtsub, hWro, hWrc, _, hWrWs, hWio, hWic, hWiIn, hWiWt,
    hMts, hMrt, hMir, _, hIRs, hSh_k, hSh_kInv, _, hInv_R, hAn_k, hAn_kInv⟩ :=
    hRaw.2.2.2 (Ω'' ∩ Ω_q) μ₁ y₁ r₀ Φ ΦInv c (hΩ''.inter hΩqo) ⟨hμ₁, hμ₁q⟩ hr₀
      (hΦ_q.mono (Set.prod_mono (fun _ h => h.2) (Metric.ball_subset_ball (min_le_left _ _))))
      (hΦInv_q.mono (Set.prod_mono (fun _ h => h.2) (Metric.ball_subset_ball (min_le_left _ _))))
      (hc_q.mono (Set.prod_mono (fun _ h => h.2) (Metric.ball_subset_ball (min_le_left _ _))))
      hc₁ (fun μ hμ y hy v => hC_q μ hμ.2 y (Metric.ball_subset_ball (min_le_left _ _) hy) v) hIL_q hIR_q
  have hWs_Vs : W_src ⊆ V_src := hWssub.trans fun q ⟨hq0, hqR⟩ =>
    hB_vs ⟨hq0, lt_of_lt_of_le hqR ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hWt_Vt : W_tgt ⊆ V_tgt := hWtsub.trans fun q ⟨hq0, hqR⟩ =>
    hB_vt ⟨hq0, lt_of_lt_of_le hqR ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hΩl_Ω'' : Ω_loc ⊆ Ω'' := fun _ h => (hΩlsub h).1
  have hΩl_Ω : Ω_loc ⊆ Ω_μ := hΩl_Ω''.trans hΩ''sub
  have hq₁_Wi : q₁ ∈ W_inv := hWiIn ⟨hUts (hVt hq₁), by simp [y₁, hr_in]⟩
  have hΦ_cont : ∀ μ ∈ Ω_loc, ContinuousOn (Φ_sym μ) W_tgt := fun μ hμ q hq => by
    have hSec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hq0 : q.2 0 ≠ 0 := hUts (hVt (hWt_Vt hq))
    have hpc : ContinuousAt f1PhaseToContact q := (s32a_f1PhaseToContact_contOn q hq0).continuousAt (hSec.mem_nhds hq0)
    have hyB : f1PhaseToContact q ∈ Metric.ball y₁ r_q := by
      rw [Metric.mem_ball, s32a_dist_eq_h2Norm]
      exact lt_of_lt_of_le (hWtsub hq).2 (min_le_left _ _)
    have h1 := ((hΦ_q (μ, f1PhaseToContact q) ⟨(hΩlsub hμ).2, hyB⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
    have h2 := ((hc_q (μ, f1PhaseToContact q) ⟨(hΩlsub hμ).2, hyB⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
    have hcne : c μ (f1PhaseToContact q) ≠ 0 := fun h0 => by
      have hm := hUss (hVs (hWs_Vs (hMts μ hμ hq)))
      simp [f1ContactSymplect, f1ContactToPhase, h0] at hm
      exact hm rfl
    exact (s32a_f1ContactToPhase_cont.continuousAt.comp
      ((h1.comp hpc).prodMk (((h2.comp hpc).inv₀ hcne).mul
        ((continuous_apply 0).comp continuous_snd).continuousAt))).continuousWithinAt
  let ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun μ A => kInv_new μ (φ μ A)
  have hψ_loc : ∀ μ ∈ Ω_loc, ∀ V : Set F1PhasePt, V ⊆ W_rev → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (ψ μ) id := fun μ hμ V hV hVo hVc => by
    let V' : Set F1PhasePt := {q ∈ W_tgt | Φ_sym μ q ∈ V}
    have hV'o : IsOpen V' := (hΦ_cont μ hμ).isOpen_inter_preimage hWto hVo
    have hV'c : f1IsConic V' := fun q ⟨hq1, hq2⟩ cc hcc =>
      ⟨hWtc q hq1 cc hcc, by
        change f1ContactSymplect (Φ μ) (c μ) (q.1, cc • q.2) ∈ V
        rw [s32a_f1ContactSymplect_homog _ _ _ hcc]; exact hVc _ hq2 cc hcc⟩
    have hM2 : Set.MapsTo (f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)) V V' := fun z hz =>
      ⟨hMrt μ hμ (hV hz), by
        have hIr := hIRs μ hμ z (hWrWs (hV hz)); dsimp only at hIr
        change f1ContactSymplect (Φ μ) (c μ) (f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹) z) ∈ V
        rw [hIr]; exact hz⟩
    exact s32a_localOpMap_comp hM2 (fun z hz => hIRs μ hμ z (hWrWs (hV hz)))
      (hSh μ (hΩl_Ω hμ) V V' hVo hVc (hV.trans (hWrWs.trans (hWs_Vs.trans hVs)))
        hV'o hV'c (fun _ h => hVt (hWt_Vt h.1)) (fun _ h => h.2))
      (hSh_kInv μ hμ V' V hV'o hV'c (fun _ h => h.1) hVo hVc hV hM2)
  have hΔ_an : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω_loc W_rev (fun μ => f4CoordDiff ψ μ l) := fun l =>
    s32a_f4_sub
      (hAn_kInv W_tgt W_rev 0 (fun μ => φ μ (f1ZCoordY l)) hWto hWtc Set.Subset.rfl hWro hWrc Set.Subset.rfl
        hMrt (s32a_f4_mono hΩlo hΩl_Ω hWto hWtc (hWt_Vt.trans hVt) (hCoord l)))
      (s32a_f4_coordY hΩlo hWro hWrc l)
  have hF8Res := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω_loc W_rev ψ hΩlo hWro hWrc
    (hWrWs.trans (hWs_Vs.trans (hVs.trans hUss))) hψ_loc hΔ_an
  let Q : H1PassiveParameterV1 k → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ)
  let P_u : H1PassiveParameterV1 k → F1ZSym := fun μ => k_new μ (Q μ)
  have hPu_an : f4FamilyIsAnalytic 0 Ω_loc W_inv P_u :=
    hAn_k W_rev W_inv 0 Q hWro hWrc hWrWs hWio hWic hWiWt hMir hF8Res.1
  have hPu_adj_an : f4FamilyIsAnalytic 0 Ω_loc W_inv (fun μ => f1ZAdjoint 0 (P_u μ)) :=
    s32a_f4_congr (hAn_k W_rev W_inv 0 (fun μ => f1ZAdjoint 0 (Q μ)) hWro hWrc hWrWs hWio hWic hWiWt hMir hF8Res.2.1)
      fun μ hμ => (hSh_k μ hμ W_rev W_inv hWro hWrc hWrWs hWio hWic hWiWt (hMir μ hμ)).2.2.2.2.2.2 0 (Q μ)
        (s32a_f4_at_param hF8Res.1 hμ)
  have hPu_u : ∀ μ ∈ Ω_loc, g5IsNormalizedUnitary W_inv (P_u μ) := fun μ hμ => by
    have hL := hSh_k μ hμ W_rev W_inv hWro hWrc hWrWs hWio hWic hWiWt (hMir μ hμ)
    have hQu := hF8Res.2.2.1 μ hμ
    have hQa := s32a_f4_at_param hF8Res.1 hμ
    have hQadja := s32a_f4_at_param hF8Res.2.1 hμ
    have hPuAn := (hL.2.2.2.2.1 0 (Q μ) hQa).1
    have hAdjEq := hL.2.2.2.2.2.2 0 (Q μ) hQa
    have hProdC := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨hPuAn, ⟨hPuAn.1, fun q hq => by
      have h0 := (hL.2.2.2.2.1 0 (Q μ) hQa).2 q hq
      dsimp only [f1Principal, P_u] at h0 ⊢
      exact h0.trans (hQu.1.2 _ (hMir μ hμ hq))⟩,
      fun d q hq => ((hProdC W_inv 0 0 _ _ _ _ hWio (fun d' z hz => (hAdjEq d' z hz).symm)
        (fun _ _ _ => rfl) d q hq).trans ((hL.2.2.2.2.2.1 0 0 _ _ hQadja hQa d q hq).symm)).trans
          ((hL.1 _ _ hQu.2.1 d q hq).trans (hL.2.1 d q hq)),
      fun d q hq => ((hProdC W_inv 0 0 _ _ _ _ hWio (fun _ _ _ => rfl)
        (fun d' z hz => (hAdjEq d' z hz).symm) d q hq).trans
          ((hL.2.2.2.2.2.1 0 0 _ _ hQa hQadja d q hq).symm)).trans
            ((hL.1 _ _ hQu.2.2.1 d q hq).trans (hL.2.1 d q hq))⟩
  have hKP_an : f4FamilyIsAnalytic m Ω_loc W_inv (fun μ => k_new μ (P μ)) :=
    hAn_k W_rev W_inv m P hWro hWrc hWrWs hWio hWic hWiWt hMir
      (s32a_f4_mono hΩlo hΩl_Ω'' hWro hWrc (hWrWs.trans hWs_Vs) hP)
  have hAd_an : f4FamilyIsAnalytic m Ω_loc W_inv (fun μ => h4AdUnit W_inv (P_u μ) (k_new μ (P μ))) :=
    hRaw.2.2.1 Ω_loc W_inv P_u hΩlo hWio hWic
      (hWiWt.trans (hWt_Vt.trans (hVt.trans hUts))) hPu_an hPu_adj_an hPu_u m _ hKP_an
  refine ⟨Ω_loc, W_inv, hΩlo, hμ₁l, hΩl_Ω'', hWio, hWic, hq₁_Wi, hWiWt.trans hWt_Vt,
    s32a_f4_congr hAd_an fun μ hμ => ?_⟩
  have hPm_s : f1ZIsAnalytic m W_src (P μ) :=
    hB2a.2.2.2.2.2.2.2.2.2.2.1 m V_src W_src (P μ) hWso hWsc hWs_Vs (s32a_f4_at_param hP (hΩl_Ω'' hμ))
  have hPm_r : f1ZIsAnalytic m W_rev (P μ) :=
    hB2a.2.2.2.2.2.2.2.2.2.2.1 m W_src W_rev (P μ) hWro hWrc hWrWs hPm_s
  have hφP_t : f1ZIsAnalytic m W_tgt (φ μ (P μ)) :=
    ((hSh μ (hΩl_Ω hμ) W_src W_tgt hWso hWsc (hWs_Vs.trans hVs) hWto hWtc (hWt_Vt.trans hVt)
      (hMts μ hμ)).2.2.2.2.1 m (P μ) hPm_s).1
  have hEq_kInv : f1ZEqOn W_inv (k_new μ (ψ μ (P μ))) (φ μ (P μ)) :=
    hInv_R μ hμ W_tgt W_rev W_inv hWto hWtc Set.Subset.rfl hWro hWrc Set.Subset.rfl
      hWio hWic Set.Subset.rfl hWiWt (hMrt μ hμ) (hMir μ hμ) m _ hφP_t
  have hEq_ψ := (hF8Res.2.2.1 μ hμ).2.2.2.2.1 m (P μ) hPm_r
  have hLk := hSh_k μ hμ W_rev W_inv hWro hWrc hWrWs hWio hWic hWiWt (hMir μ hμ)
  have hQa := s32a_f4_at_param hF8Res.1 hμ
  have hQadja := s32a_f4_at_param hF8Res.2.1 hμ
  have hProdAn := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProdC := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAdjEq := hLk.2.2.2.2.2.2 0 (Q μ) hQa
  have hAdEq := ((hA1.2.2.1 W_inv (P_u μ) hWio hWic (hWiWt.trans (hWt_Vt.trans (hVt.trans hUts)))
    (hPu_u μ hμ).1 (hPu_u μ hμ).2.1 (hPu_u μ hμ).2.2.1 (hPu_u μ hμ).2.2.2).2 W_inv m
      (k_new μ (P μ)) hWio hWic Set.Subset.rfl (hLk.2.2.2.2.1 m (P μ) hPm_r).1).1
  intro d q hq
  have h1 := hAdEq d q hq
  have h2 := hProdC W_inv m 0 (f1ZProd 0 m (P_u μ) (k_new μ (P μ))) (f1ZProd 0 m (P_u μ) (k_new μ (P μ)))
    _ _ hWio (fun _ _ _ => rfl) (fun d' z hz => (hAdjEq d' z hz).symm) d q hq
  have h3 := (hLk.2.2.2.2.2.1 m 0 _ _ (zero_add m ▸ hProdAn 0 m W_rev (Q μ) (P μ) hQa hPm_r) hQadja d q hq).symm
  have h4 := hProdC W_inv m 0 _ _ (k_new μ (f1ZAdjoint 0 (Q μ))) (k_new μ (f1ZAdjoint 0 (Q μ)))
    hWio (fun d' z hz => (hLk.2.2.2.2.2.1 0 m (Q μ) (P μ) hQa hPm_r d' z hz).symm)
    (fun _ _ _ => rfl) d q hq
  rw [h1, h2, h4, h3, (hLk.1 _ _ hEq_ψ d q hq).symm, hEq_kInv d q hq]

private lemma s32a_shifted_quant
    (hRaw : T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1)
    (hA1 : T_h_4a_closed_star_and_contracts_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {k : ℕ} (Ω_μ : Set (H1PassiveParameterV1 k)) (μ₀ : H1PassiveParameterV1 k)
    (y₀' : P9Pt) (r₀ : ℝ)
    (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (hΩ : IsOpen Ω_μ) (hμ₀ : μ₀ ∈ Ω_μ) (hr₀ : 0 < r₀)
    (hΦ : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hΦInv : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => ΦInv p.1 p.2)
      (Ω_μ ×ˢ Metric.ball (Φ μ₀ y₀') r₀))
    (hc : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hc₀ : c μ₀ y₀' ≠ 0)
    (hContact : ∀ μ ∈ Ω_μ, ∀ y ∈ Metric.ball y₀' r₀, ∀ v : P9Pt,
      p81ContactForm (Φ μ y) (fderiv ℂ (Φ μ) y v) = c μ y * p81ContactForm y v)
    (hInvL : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), ΦInv p.1 (Φ p.1 p.2) = p.2)
    (hInvR : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'), Φ p.1 (ΦInv p.1 p.2) = p.2) :
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (r_in r_src_in : ℝ)
      (U_src U_tgt U_rev U_inv : Set F1PhasePt) (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
      let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun μ => f1ContactSymplect (Φ μ) (c μ)
      let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun μ => f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      0 < r_in ∧ r_in ≤ r₀ ∧ 0 < r_src_in ∧ r_src_in ≤ r₀ ∧
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r₀ ∧
      IsOpen U_tgt ∧ f1IsConic U_tgt ∧ U_tgt ⊆ h2ConicTube (p9ToH2Pt y₀') r₀ ∧
      IsOpen U_rev ∧ f1IsConic U_rev ∧ h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r_src_in ⊆ U_rev ∧ U_rev ⊆ U_src ∧
      IsOpen U_inv ∧ f1IsConic U_inv ∧ h2ConicTube (p9ToH2Pt y₀') r_in ⊆ U_inv ∧ U_inv ⊆ U_tgt ∧
      (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
      (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
      (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
      (∀ μ ∈ Ω', ∀ q ∈ U_tgt, ΦInv_sym μ (Φ_sym μ q) = q) ∧
      (∀ μ ∈ Ω', ∀ z ∈ U_rev, Φ_sym μ (ΦInv_sym μ z) = z) ∧
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (kQ μ) (Φ_sym μ)) ∧
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ)) ∧
      (∀ μ ∈ Ω', ∀ V_src V_tgt V_rev : Set F1PhasePt,
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
        Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv μ (kQ μ P)) P) ∧
      (∀ μ ∈ Ω', ∀ V_tgt V_rev V_inv : Set F1PhasePt,
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
        Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ μ (kInv μ P)) P) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt)
          (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        (∀ μ ∈ Ω'', Set.MapsTo (Φ_sym μ) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun μ => kQ μ (P μ))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt)
          (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ μ ∈ Ω'', Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun μ => kInv μ (P μ))) := by
  obtain ⟨Ω', r_in, r_src_in, U_src, U_tgt, U_rev, U_inv, kQ, kInv,
    hΩ'o, hμ₀', hΩ'sub, hr_in, hr_in_le, hr_src_in, hr_src_in_le,
    hUso, hUsc, hUssub, hUto, hUtc, hUtsub, hUro, hUrc, hUrIn, hUrUs, hUio, hUic, hUiIn, hUiUt,
    hMts, hMrt, hMir, hILs, hIRs, hSh_k, hSh_kInv, hInvL_op, hInvR_op, hAn_k, hAn_kInv⟩ :=
    hRaw.2.2.2 Ω_μ μ₀ y₀' r₀ Φ ΦInv c hΩ hμ₀ hr₀ hΦ hΦInv hc hc₀ hContact hInvL hInvR
  have hBall_t : ∀ q ∈ U_tgt, f1PhaseToContact q ∈ Metric.ball y₀' r₀ := fun q hq => by
    rw [Metric.mem_ball, s32a_dist_eq_h2Norm]; exact (hUtsub hq).2
  have hBall_s : ∀ z ∈ U_src, f1PhaseToContact z ∈ Metric.ball (Φ μ₀ y₀') r₀ := fun z hz => by
    rw [Metric.mem_ball, s32a_dist_eq_h2Norm]; exact (hUssub hz).2
  have hc_ne_t : ∀ μ ∈ Ω', ∀ q ∈ U_tgt, c μ (f1PhaseToContact q) ≠ 0 := fun μ hμ q hq h0 => by
    have hm := (hUssub (hMts μ hμ hq)).1
    simp [f1ContactSymplect, f1ContactToPhase, h0] at hm
    exact hm rfl
  have hΦ_inv_t : ∀ μ ∈ Ω', ∀ q ∈ U_tgt, ΦInv μ (Φ μ (f1PhaseToContact q)) = f1PhaseToContact q :=
    fun μ hμ q hq => by
      have h1 := congrArg f1PhaseToContact (hILs μ hμ q hq)
      have hne : (c μ (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
        mul_ne_zero (inv_ne_zero (hc_ne_t μ hμ q hq)) (hUtsub hq).1
      have hΦq : f1PhaseToContact (f1ContactSymplect (Φ μ) (c μ) q) = Φ μ (f1PhaseToContact q) :=
        s32a_phaseToContact_contactToPhase _ hne
      have hne2 : (c μ (ΦInv μ (Φ μ (f1PhaseToContact q))))⁻¹⁻¹ * ((c μ (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 := by
        have hm := (hUtsub (hILs μ hμ q hq ▸ hq)).1
        change ((c μ (ΦInv μ (f1PhaseToContact (f1ContactSymplect (Φ μ) (c μ) q))))⁻¹⁻¹ *
          (f1ContactSymplect (Φ μ) (c μ) q).2 0) ≠ 0 at hm
        rw [hΦq] at hm
        exact hm
      have h1' : f1PhaseToContact (f1ContactToPhase
          (ΦInv μ (f1PhaseToContact (f1ContactSymplect (Φ μ) (c μ) q)))
          ((c μ (ΦInv μ (f1PhaseToContact (f1ContactSymplect (Φ μ) (c μ) q))))⁻¹⁻¹ *
            (f1ContactSymplect (Φ μ) (c μ) q).2 0)) = f1PhaseToContact q := h1
      rw [hΦq] at h1'
      exact (s32a_phaseToContact_contactToPhase _ hne2).symm.trans h1'
  have hΦ_inv_s : ∀ μ ∈ Ω', ∀ z ∈ U_src, Φ μ (ΦInv μ (f1PhaseToContact z)) = f1PhaseToContact z ∧
      c μ (ΦInv μ (f1PhaseToContact z)) ≠ 0 := fun μ hμ z hz => by
    have hz0 : z.2 0 ≠ 0 := (hUssub hz).1
    have hcz : c μ (ΦInv μ (f1PhaseToContact z)) ≠ 0 := fun h0 => by
      have hm := (hUssub (hIRs μ hμ z hz ▸ hz)).1
      simp [f1ContactSymplect, f1ContactToPhase, h0] at hm
      exact hm rfl
    have hne : (c μ (ΦInv μ (f1PhaseToContact z)))⁻¹⁻¹ * z.2 0 ≠ 0 := by
      rw [inv_inv]; exact mul_ne_zero hcz hz0
    have hΦIz : f1PhaseToContact (f1ContactSymplect (ΦInv μ) (fun w => (c μ (ΦInv μ w))⁻¹) z) =
        ΦInv μ (f1PhaseToContact z) := s32a_phaseToContact_contactToPhase _ hne
    have h1 := congrArg f1PhaseToContact (hIRs μ hμ z hz)
    have hne2 : (c μ (ΦInv μ (f1PhaseToContact z)))⁻¹ * ((c μ (ΦInv μ (f1PhaseToContact z)))⁻¹⁻¹ * z.2 0) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hcz) hne
    refine ⟨?_, hcz⟩
    have h1' : f1PhaseToContact (f1ContactToPhase
        (Φ μ (f1PhaseToContact (f1ContactSymplect (ΦInv μ) (fun w => (c μ (ΦInv μ w))⁻¹) z)))
        ((c μ (f1PhaseToContact (f1ContactSymplect (ΦInv μ) (fun w => (c μ (ΦInv μ w))⁻¹) z)))⁻¹ *
          (f1ContactSymplect (ΦInv μ) (fun w => (c μ (ΦInv μ w))⁻¹) z).2 0)) = f1PhaseToContact z := h1
    rw [hΦIz] at h1'
    exact (s32a_phaseToContact_contactToPhase _ hne2).symm.trans h1'
  refine ⟨Ω', r_in, r_src_in, U_src, U_tgt, U_rev, U_inv, kQ, kInv,
    hΩ'o, hμ₀', hΩ'sub, hr_in, hr_in_le, hr_src_in, hr_src_in_le,
    hUso, hUsc, hUssub, hUto, hUtc, hUtsub, hUro, hUrc, hUrIn, hUrUs, hUio, hUic, hUiIn, hUiUt,
    hMts, hMrt, hMir, hILs, fun μ hμ z hz => hIRs μ hμ z (hUrUs hz),
    hSh_k, hSh_kInv, hInvL_op, hInvR_op, ?_, ?_⟩
  · -- Upgrade `kQ` to `∀ Ω'' ⊆ Ω'`.
    refine s32a_coord_f4_implies_all_f4 hRaw hA1 hB2a hF8 Ω' U_src U_tgt Φ ΦInv c kQ
      hΩ'o hUso hUsc (fun _ h => (hUssub h).1) hUto hUtc (fun _ h => (hUtsub h).1) ?_ hSh_k
      (fun l => hAn_k U_src U_tgt 0 (fun _ => f1ZCoordY l) hUso hUsc Set.Subset.rfl hUto hUtc Set.Subset.rfl
        hMts (s32a_f4_coordY hΩ'o hUso hUsc l))
    intro μ hμ q hq
    let y := f1PhaseToContact q
    have hyB : y ∈ Metric.ball y₀' r₀ := hBall_t q hq
    have hm := hMts μ hμ hq
    have hpc_m : f1PhaseToContact (f1ContactSymplect (Φ μ) (c μ) q) = Φ μ y :=
      s32a_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero (hc_ne_t μ hμ q hq)) (hUtsub hq).1)
    have hΦyB : Φ μ y ∈ Metric.ball (Φ μ₀ y₀') r₀ := by rw [← hpc_m]; exact hBall_s _ hm
    obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
    obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (Φ μ y) hΦyB
    obtain ⟨r3, hr3, hB3⟩ := s32a_mem_conic_open_tube hUto hUtc (fun _ h => (hUtsub h).1) hq
    obtain ⟨r4, hr4, hB4⟩ := s32a_mem_conic_open_tube hUso hUsc (fun _ h => (hUssub h).1) hm
    rw [hpc_m] at hB4
    let r_q := min r1 (min r2 (min r3 r4))
    have hr_q : 0 < r_q := lt_min hr1 (lt_min hr2 (lt_min hr3 hr4))
    refine ⟨Ω', r_q, hΩ'o, hμ, Set.Subset.rfl, hr_q,
      hΦ.mono (Set.prod_mono hΩ'sub ((Metric.ball_subset_ball (min_le_left _ _)).trans hB1)),
      hΦInv.mono (Set.prod_mono hΩ'sub ((Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hB2)),
      hc.mono (Set.prod_mono hΩ'sub ((Metric.ball_subset_ball (min_le_left _ _)).trans hB1)),
      hc_ne_t μ hμ q hq,
      fun μ' hμ' y' hy' v => hContact μ' (hΩ'sub hμ') y' (hB1 (Metric.ball_subset_ball (min_le_left _ _) hy')) v, ?_, ?_⟩
    · filter_upwards [(hΩ'o.prod Metric.isOpen_ball).mem_nhds ⟨hμ, Metric.mem_ball_self hr3⟩] with p hp
      have hq' : f1ContactToPhase p.2 1 ∈ U_tgt := hB3 ⟨one_ne_zero, by
        rw [s32a_phaseToContact_contactToPhase _ one_ne_zero, ← s32a_dist_eq_h2Norm]
        exact Metric.mem_ball.mp hp.2⟩
      have hRes := hΦ_inv_t p.1 hp.1 _ hq'
      rwa [s32a_phaseToContact_contactToPhase _ one_ne_zero] at hRes
    · filter_upwards [(hΩ'o.prod Metric.isOpen_ball).mem_nhds ⟨hμ, Metric.mem_ball_self hr4⟩] with p hp
      have hz' : f1ContactToPhase p.2 1 ∈ U_src := hB4 ⟨one_ne_zero, by
        rw [s32a_phaseToContact_contactToPhase _ one_ne_zero, ← s32a_dist_eq_h2Norm]
        exact Metric.mem_ball.mp hp.2⟩
      have hRes := (hΦ_inv_s p.1 hp.1 _ hz').1
      rwa [s32a_phaseToContact_contactToPhase _ one_ne_zero] at hRes
  · -- Upgrade `kInv` to `∀ Ω'' ⊆ Ω'`.
    let cInv : H1PassiveParameterV1 k → P9Pt → ℂ := fun μ z => (c μ (ΦInv μ z))⁻¹
    refine s32a_coord_f4_implies_all_f4 hRaw hA1 hB2a hF8 Ω' U_tgt U_rev ΦInv Φ cInv kInv
      hΩ'o hUto hUtc (fun _ h => (hUtsub h).1) hUro hUrc (fun _ h => (hUssub (hUrUs h)).1) ?_ hSh_kInv
      (fun l => hAn_kInv U_tgt U_rev 0 (fun _ => f1ZCoordY l) hUto hUtc Set.Subset.rfl hUro hUrc Set.Subset.rfl
        hMrt (s32a_f4_coordY hΩ'o hUto hUtc l))
    intro μ hμ z hz
    let w := f1PhaseToContact z
    have hwB : w ∈ Metric.ball (Φ μ₀ y₀') r₀ := hBall_s z (hUrUs hz)
    have hq_t := hMrt μ hμ hz
    have hpc_t : f1PhaseToContact (f1ContactSymplect (ΦInv μ) (fun z' => (c μ (ΦInv μ z'))⁻¹) z) = ΦInv μ w := by
      have hne : (c μ (ΦInv μ w))⁻¹⁻¹ * z.2 0 ≠ 0 := by
        rw [inv_inv]; exact mul_ne_zero (hΦ_inv_s μ hμ z (hUrUs hz)).2 (hUssub (hUrUs hz)).1
      exact s32a_phaseToContact_contactToPhase _ hne
    have hΦInv_w : ΦInv μ w ∈ Metric.ball y₀' r₀ := by rw [← hpc_t]; exact hBall_t _ hq_t
    obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hwB
    obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (ΦInv μ w) hΦInv_w
    obtain ⟨r3, hr3, hB3⟩ := s32a_mem_conic_open_tube hUro hUrc (fun _ h => (hUssub (hUrUs h)).1) hz
    obtain ⟨r5, hr5, hB5⟩ := s32a_mem_conic_open_tube hUto hUtc (fun _ h => (hUtsub h).1) hq_t
    rw [hpc_t] at hB5
    have hEv_in : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ, w),
        ΦInv p.1 p.2 ∈ Metric.ball (ΦInv μ w) r2 :=
      (hΦInv (μ, w) ⟨hΩ'sub hμ, hwB⟩).continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2))
    have hEv_in' : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 μ ×ˢ 𝓝 w,
        ΦInv p.1 p.2 ∈ Metric.ball (ΦInv μ w) r2 := by rwa [← nhds_prod_eq]
    obtain ⟨P1, hP1, Q1, hQ1, hPQ1⟩ := Filter.eventually_prod_iff.mp hEv_in'
    obtain ⟨r4, hr4, hB4⟩ := Metric.mem_nhds_iff.mp hQ1
    let Ω_q := Ω' ∩ interior {μ' | P1 μ'}
    let r_q := min r1 (min r2 (min r3 r4))
    have hr_q : 0 < r_q := lt_min hr1 (lt_min hr2 (lt_min hr3 hr4))
    have hΩqo : IsOpen Ω_q := hΩ'o.inter isOpen_interior
    have hμq : μ ∈ Ω_q := ⟨hμ, mem_interior_iff_mem_nhds.mpr hP1⟩
    have hInR : ∀ μ' ∈ Ω_q, ∀ w' ∈ Metric.ball w r_q,
        Φ μ' (ΦInv μ' w') = w' ∧ c μ' (ΦInv μ' w') ≠ 0 ∧ ΦInv μ' w' ∈ Metric.ball y₀' r₀ := fun μ' hμ' w' hw' => by
      have hz' : f1ContactToPhase w' 1 ∈ U_rev := hB3 ⟨one_ne_zero, by
        rw [s32a_phaseToContact_contactToPhase _ one_ne_zero, ← s32a_dist_eq_h2Norm]
        exact Metric.mem_ball.mp (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hw')⟩
      have hr := hΦ_inv_s μ' hμ'.1 _ (hUrUs hz')
      rw [s32a_phaseToContact_contactToPhase _ one_ne_zero] at hr
      have hw4 := Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hw'
      exact ⟨hr.1, hr.2, hB2 (hPQ1 (interior_subset hμ'.2) (hB4 hw4))⟩
    refine ⟨Ω_q, r_q, hΩqo, hμq, fun _ h => h.1, hr_q,
      hΦInv.mono (Set.prod_mono (fun _ h => hΩ'sub h.1) ((Metric.ball_subset_ball (min_le_left _ _)).trans hB1)),
      hΦ.mono (Set.prod_mono (fun _ h => hΩ'sub h.1) ((Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hB2)),
      fun p hp => ((hc (p.1, ΦInv p.1 p.2) ⟨hΩ'sub hp.1.1, (hInR p.1 hp.1 p.2 hp.2).2.2⟩).comp
        (f := fun x : H1PassiveParameterV1 k × P9Pt => (x.1, ΦInv x.1 x.2))
        (analyticAt_fst.prod (hΦInv p ⟨hΩ'sub hp.1.1, hB1 (Metric.ball_subset_ball (min_le_left _ _) hp.2)⟩))).inv
          (hInR p.1 hp.1 p.2 hp.2).2.1,
      inv_ne_zero (hΦ_inv_s μ hμ z (hUrUs hz)).2, ?_, ?_, ?_⟩
    · intro μ' hμ' w' hw' v
      have hInfo := hInR μ' hμ' w' hw'
      have hCompId : (Φ μ' ∘ ΦInv μ') =ᶠ[𝓝 w'] id :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw') fun w'' hw'' => (hInR μ' hμ' w'' hw'').1
      have hdΦ : DifferentiableAt ℂ (Φ μ') (ΦInv μ' w') :=
        ((hΦ (μ', ΦInv μ' w') ⟨hΩ'sub hμ'.1, hInfo.2.2⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hdInv : DifferentiableAt ℂ (ΦInv μ') w' :=
        ((hΦInv (μ', w') ⟨hΩ'sub hμ'.1, hB1 (Metric.ball_subset_ball (min_le_left _ _) hw')⟩).comp
          (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hChain : fderiv ℂ (Φ μ') (ΦInv μ' w') (fderiv ℂ (ΦInv μ') w' v) = v := by
        have h1 : fderiv ℂ (Φ μ' ∘ ΦInv μ') w' v = v := by rw [hCompId.fderiv_eq, fderiv_id]; rfl
        rwa [fderiv_comp w' hdΦ hdInv] at h1
      have hC := hContact μ' (hΩ'sub hμ'.1) (ΦInv μ' w') hInfo.2.2 (fderiv ℂ (ΦInv μ') w' v)
      rw [hInfo.1, hChain] at hC
      simpa [cInv, hInfo.2.1, mul_left_comm, mul_assoc] using congrArg (fun t => (c μ' (ΦInv μ' w'))⁻¹ * t) hC.symm
    · filter_upwards [(hΩqo.prod Metric.isOpen_ball).mem_nhds ⟨hμq, Metric.mem_ball_self hr_q⟩] with p hp
      exact (hInR p.1 hp.1 p.2 hp.2).1
    · filter_upwards [(hΩ'o.prod Metric.isOpen_ball).mem_nhds ⟨hμ, Metric.mem_ball_self hr5⟩] with p hp
      have hq' : f1ContactToPhase p.2 1 ∈ U_tgt := hB5 ⟨one_ne_zero, by
        rw [s32a_phaseToContact_contactToPhase _ one_ne_zero, ← s32a_dist_eq_h2Norm]
        exact Metric.mem_ball.mp hp.2⟩
      have hRes := hΦ_inv_t p.1 hp.1 _ hq'
      rwa [s32a_phaseToContact_contactToPhase _ one_ne_zero] at hRes

/-! ### Part 1e: `F.base.opParent b` Transition-Operator `f4FamilyIsAnalytic` Preservation & Local Inverse -/

private lemma s32a_op_atlas_contact {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY ∧ IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY ∧
    (∀ i, ∀ y ∈ O.UY i, ∀ w : P9Pt, O.alphaY i y w = p81ContactForm y w) :=
  ⟨hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1, hO.2.2.2.1⟩

private lemma s32a_op_cY_inv {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) {y : P9Pt} (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 ∧ O.cY j i (O.phiY i j y) = (O.cY i j y)⁻¹ ∧
    O.phiY i j y ∈ O.OY j i ∧ O.phiY j i (O.phiY i j y) = y ∧
    (∀ v : P9Pt, p81ContactForm (O.phiY i j y) (fderiv ℂ (O.phiY i j) y v) = O.cY i j y * p81ContactForm y v) := by
  obtain ⟨hAt, hCt, hAl⟩ := s32a_op_atlas_contact hO
  have hMap : O.phiY i j y ∈ O.OY j i := hAt.2.2.2.2.1 i j hy
  have hInv : O.phiY j i (O.phiY i j y) = y := hAt.2.2.2.2.2.1 i j y hy
  have hMul := hCt.1.2.2 i j i y hy hMap
  rw [hCt.1.2.1 i y ((hAt.2.1 i j).2 hy)] at hMul
  refine ⟨right_ne_zero_of_mul_eq_one hMul, eq_inv_of_mul_eq_one_left hMul, hMap, hInv, fun v => ?_⟩
  have h1 := hCt.2.2.2.2 i j y hy v
  rw [hAl i y ((hAt.2.1 i j).2 hy) v, hAl j (O.phiY i j y) ((hAt.2.1 j i).2 hMap)] at h1
  exact h1

private lemma s32a_opParent_phiOp_f4
    (hRaw : T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1)
    (hA1 : T_h_4a_closed_star_and_contracts_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_v1) (hF8 : T_f_8_relative_normalized_inner_v1)
    (hBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (b : β) (p₁ : H1PassiveParameterV1 k) (q₁ : F1PhasePt)
    (hp₁_op : p₁ ∈ (F.base.opParent b).param) (hp₁_F : p₁ ∈ F.param)
    (hq₁_op : q₁ ∈ (F.base.opParent b).U_i) :
    let op := F.base.opParent b
    ∃ (Ω₁ : Set (H1PassiveParameterV1 k)) (U_src U_tgt U_rev U_inv : Set F1PhasePt)
      (phiInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
      let Φ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p => f1ContactSymplect ((O p.1 p.2).phiY op.i op.j) ((O p.1 p.2).cY op.i op.j)
      let ΦInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p => f1ContactSymplect ((O p.1 p.2).phiY op.j op.i) ((O p.1 p.2).cY op.j op.i)
      IsOpen Ω₁ ∧ p₁ ∈ Ω₁ ∧ Ω₁ ⊆ op.param ∧ Ω₁ ⊆ F.param ∧
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ f1ConicSector ∧
      IsOpen U_tgt ∧ f1IsConic U_tgt ∧ U_tgt ⊆ f1ConicSector ∧ U_tgt ⊆ op.U_i ∧
      IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧
      IsOpen U_inv ∧ f1IsConic U_inv ∧ U_inv ⊆ U_tgt ∧ q₁ ∈ U_inv ∧
      (∀ p ∈ Ω₁,
        U_src ⊆ (O p.1 p.2).UOp op.j ∧
        Set.MapsTo (Φ p) U_tgt U_src ∧
        Set.MapsTo (ΦInv p) U_rev U_tgt ∧
        Set.MapsTo (Φ p) U_inv U_rev ∧
        (∀ q ∈ U_tgt, ΦInv p (Φ p q) = q) ∧
        (∀ z ∈ U_rev, Φ p (ΦInv p z) = z) ∧
        f1IsSheafLocalOpMap U_tgt U_rev (phiInv p) (ΦInv p) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
          Set.MapsTo (Φ p) V_tgt V_src → Set.MapsTo (ΦInv p) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (phiInv p ((O p.1 p.2).phiOp op.i op.j P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv p) V_rev V_tgt → Set.MapsTo (Φ p) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv ((O p.1 p.2).phiOp op.i op.j (phiInv p P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt)
          (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω₁ →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        (∀ p ∈ Ω'', Set.MapsTo (Φ p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun p => (O p.1 p.2).phiOp op.i op.j (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt)
          (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω₁ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ p ∈ Ω'', Set.MapsTo (ΦInv p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun p => phiInv p (P p))) := by
  let op := F.base.opParent b
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun s => opToCalibratedAffine (O s.1 s.2)
  obtain ⟨_, _, _, _, hRel, _⟩ := hBridge a Tin Rrad D L O sites F
  have hFib : ∀ p ∈ F.param, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) :=
    fun p hp => F.base.fibre p (F.param_subset hp)
  have hF1_p := hFib p₁ hp₁_F
  have hq₁_OOp : q₁ ∈ (O p₁.1 p₁.2).OOp op.i op.j := (op.actual p₁ hp₁_op).1 hq₁_op
  have hq₁_sec : q₁ ∈ f1ConicSector := (hF1_p.2.2.2.2.1 op.i).1 ((hF1_p.1.2.1 op.i op.j).2.2 hq₁_OOp)
  let y₁ : P9Pt := f1PhaseToContact q₁
  have hy₁_OY : y₁ ∈ (O p₁.1 p₁.2).OY op.i op.j := (hF1_p.2.2.2.2.2.1 op.i op.j).1 hq₁_OOp
  let z₁ : P9Pt := (O p₁.1 p₁.2).phiY op.i op.j y₁
  have hz₁_OY : z₁ ∈ (O p₁.1 p₁.2).OY op.j op.i := (s32a_op_cY_inv hF1_p op.i op.j hy₁_OY).2.2.1
  obtain ⟨t_cov, ht_cov, htp_mem⟩ := F.torsorParent_covers op.j op.i (p₁, z₁) ⟨hp₁_F, hz₁_OY⟩
  obtain ⟨Ω_tp, B_tp, hΩ_tp_o, hB_tp_o, hp₁_tp, hq_tp, htp_sub⟩ :=
    isOpen_prod_iff.mp (F.torsorParent_open op.j op.i) p₁ (f1ContactToPhase z₁ t_cov) htp_mem
  obtain ⟨r_tp, hr_tp, hB_r_tp⟩ := Metric.isOpen_iff.mp
    (hB_tp_o.preimage (s32a_f1ContactToPhase_cont.comp (continuous_id.prodMk continuous_const))) z₁ hq_tp
  have hTube_UOp : ∀ p ∈ Ω_tp, h2ConicTube (p9ToH2Pt z₁) r_tp ⊆ (O p.1 p.2).UOp op.j := fun p hp w ⟨hw0, hwR⟩ => by
    have hy : f1PhaseToContact w ∈ Metric.ball z₁ r_tp := by
      rw [Metric.mem_ball, s32a_dist_eq_h2Norm]; exact hwR
    have h2 : (p, ((f1ContactToPhase (f1PhaseToContact w) t_cov).1,
        (w.2 0 / t_cov) • (f1ContactToPhase (f1PhaseToContact w) t_cov).2)) ∈ F.torsorParent op.j op.i :=
      F.torsorParent_conic op.j op.i p _ (htp_sub ⟨hp, hB_r_tp hy⟩) (w.2 0 / t_cov) (div_ne_zero hw0 ht_cov)
    rw [s32a_scale_contactToPhase hw0 ht_cov] at h2
    have hact := F.torsorParent_actual op.j op.i (p, w) h2
    exact ((hFib p hact.1).1.2.1 op.j op.i).2.2 hact.2
  obtain ⟨Ω_ij, B_ij, hΩ_ij_o, hB_ij_o, hp₁_ij, hy₁_ij, hOv_ij⟩ :=
    isOpen_prod_iff.mp (hRel.overlap_open op.i op.j) p₁ y₁ ⟨hp₁_F, hy₁_OY⟩
  obtain ⟨Ω_ji, B_ji, hΩ_ji_o, hB_ji_o, hp₁_ji, hz₁_ji, hOv_ji⟩ :=
    isOpen_prod_iff.mp (hRel.overlap_open op.j op.i) p₁ z₁ ⟨hp₁_F, hz₁_OY⟩
  obtain ⟨r_ij, hr_ij, hB_rij⟩ := Metric.isOpen_iff.mp hB_ij_o y₁ hy₁_ij
  obtain ⟨r_ji, hr_ji, hB_rji⟩ := Metric.isOpen_iff.mp hB_ji_o z₁ hz₁_ji
  have hop_sec : op.U_i ⊆ f1ConicSector := fun q hq =>
    (hF1_p.2.2.2.2.1 op.i).1 ((hF1_p.1.2.1 op.i op.j).2.2 ((op.actual p₁ hp₁_op).1 hq))
  obtain ⟨r_op, hr_op, hB_rop⟩ := s32a_mem_conic_open_tube op.U_i_open op.U_i_conic hop_sec hq₁_op
  let Ω_0 : Set (H1PassiveParameterV1 k) := op.param ∩ F.param ∩ Ω_tp ∩ Ω_ij ∩ Ω_ji
  have hΩ0_o : IsOpen Ω_0 := (((op.param_open.inter F.param_open).inter hΩ_tp_o).inter hΩ_ij_o).inter hΩ_ji_o
  have hp₁_0 : p₁ ∈ Ω_0 := ⟨⟨⟨⟨hp₁_op, hp₁_F⟩, hp₁_tp⟩, hp₁_ij⟩, hp₁_ji⟩
  let r₀ : ℝ := min r_tp (min r_ij (min r_ji r_op))
  have hr₀ : 0 < r₀ := lt_min hr_tp (lt_min hr_ij (lt_min hr_ji hr_op))
  have hSub_ij : Ω_0 ×ˢ Metric.ball y₁ r₀ ⊆ h1RelativeContactOverlapV1 F.param Cf op.i op.j := fun p hp =>
    hOv_ij ⟨hp.1.1.2, hB_rij (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp.2)⟩
  have hSub_ji : Ω_0 ×ˢ Metric.ball z₁ r₀ ⊆ h1RelativeContactOverlapV1 F.param Cf op.j op.i := fun p hp =>
    hOv_ji ⟨hp.1.2, hB_rji (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp.2)⟩
  have hcY_an : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (O p.1.1 p.1.2).cY op.i op.j p.2)
      (Ω_0 ×ˢ Metric.ball y₁ r₀) := fun x hx => by
    have hIn : (x.1, f1ContactToPhase x.2 1) ∈ op.param ×ˢ op.U_i :=
      ⟨hx.1.1.1.1.1, hB_rop ⟨one_ne_zero, by
        rw [s32a_phaseToContact_contactToPhase _ one_ne_zero, ← s32a_dist_eq_h2Norm]
        exact lt_of_lt_of_le (Metric.mem_ball.mp hx.2)
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩
    have hyi : ∀ (j : Fin 5), AnalyticAt ℂ (fun p : H1PassiveParameterV1 k × P9Pt => p.2 j) x := fun j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).comp
        (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) P9Pt)).analyticAt x
    have hMapAn : AnalyticAt ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (p.1, f1ContactToPhase p.2 1)) x := by
      refine analyticAt_fst.prod (AnalyticAt.prod (AnalyticAt.pi fun i => ?_) (AnalyticAt.pi fun i => ?_))
      · fin_cases i
        · exact hyi 0
        · exact hyi 1
        · exact hyi 4
      · fin_cases i
        · exact analyticAt_const
        · exact analyticAt_const.mul (hyi 2)
        · exact analyticAt_const.mul (hyi 3)
    have hProj0 : AnalyticAt ℂ (fun q : F1PhasePt => q.2 0)
        (f1ContactSymplect ((O x.1.1 x.1.2).phiY op.i op.j) ((O x.1.1 x.1.2).cY op.i op.j)
          (f1ContactToPhase x.2 1)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _
    have hSlotAn : AnalyticAt ℂ (fun p : H1PassiveParameterV1 k × P9Pt =>
        (f1ContactSymplect ((O p.1.1 p.1.2).phiY op.i op.j) ((O p.1.1 p.1.2).cY op.i op.j)
          (f1ContactToPhase p.2 1)).2 0) x :=
      hProj0.comp
        (f := fun p : H1PassiveParameterV1 k × P9Pt =>
          f1ContactSymplect ((O p.1.1 p.1.2).phiY op.i op.j) ((O p.1.1 p.1.2).cY op.i op.j)
            (f1ContactToPhase p.2 1))
        ((op.forward_phase_an (x.1, f1ContactToPhase x.2 1) hIn).comp
          (f := fun p : H1PassiveParameterV1 k × P9Pt => (p.1, f1ContactToPhase p.2 1)) hMapAn)
    have hne : ((O x.1.1 x.1.2).cY op.i op.j x.2)⁻¹ ≠ 0 :=
      inv_ne_zero (s32a_op_cY_inv (hFib x.1 hx.1.1.1.1.2) op.i op.j (hSub_ij hx).2).1
    have hSlotEq : ∀ p : H1PassiveParameterV1 k × P9Pt,
        (f1ContactSymplect ((O p.1.1 p.1.2).phiY op.i op.j) ((O p.1.1 p.1.2).cY op.i op.j)
          (f1ContactToPhase p.2 1)).2 0 = ((O p.1.1 p.1.2).cY op.i op.j p.2)⁻¹ := fun p => by
      dsimp only [f1ContactSymplect]
      rw [s32a_phaseToContact_contactToPhase _ one_ne_zero]
      simp [f1ContactToPhase]
    have hInvAn := hSlotAn.inv (by rw [hSlotEq x]; exact hne)
    exact hInvAn.congr (Filter.Eventually.of_forall fun p => by
      change ((f1ContactSymplect ((O p.1.1 p.1.2).phiY op.i op.j) ((O p.1.1 p.1.2).cY op.i op.j)
        (f1ContactToPhase p.2 1)).2 0)⁻¹ = _
      rw [hSlotEq p, inv_inv])
  obtain ⟨Ω₁, r_in, _, U_src, U_tgt, U_rev, U_inv, kQ, kInv,
    hΩ₁o, hp₁₁, hΩ₁sub, hr_in, _, _, _,
    hUso, hUsc, hUssub, hUto, hUtc, hUtsub, hUro, hUrc, _, hUrUs, hUio, hUic, hUiIn, hUiUt,
    hMts, hMrt, hMir, hILs, hIRs, hSh_k, hSh_kInv, _, hInvR_k, _, hAn_kInv⟩ :=
    s32a_shifted_quant hRaw hA1 hB2a hF8 Ω_0 p₁ y₁ r₀
      (fun p => (O p.1 p.2).phiY op.i op.j) (fun p => (O p.1 p.2).phiY op.j op.i)
      (fun p => (O p.1 p.2).cY op.i op.j) hΩ0_o hp₁_0 hr₀
      ((F.transition_an op.i op.j).mono hSub_ij) ((F.transition_an op.j op.i).mono hSub_ji)
      hcY_an (s32a_op_cY_inv hF1_p op.i op.j hy₁_OY).1
      (fun p hp y hy v => (s32a_op_cY_inv (hFib p hp.1.1.1.2) op.i op.j (hSub_ij (⟨hp, hy⟩ : (p, y) ∈ Ω_0 ×ˢ Metric.ball y₁ r₀)).2).2.2.2.2 v)
      (Filter.eventually_of_mem ((hΩ0_o.prod Metric.isOpen_ball).mem_nhds ⟨hp₁_0, Metric.mem_ball_self hr₀⟩)
        fun p hp => (s32a_op_cY_inv (hFib p.1 hp.1.1.1.1.2) op.i op.j (hSub_ij hp).2).2.2.2.1)
      (Filter.eventually_of_mem ((hΩ0_o.prod Metric.isOpen_ball).mem_nhds ⟨hp₁_0, Metric.mem_ball_self hr₀⟩)
        fun p hp => (s32a_op_cY_inv (hFib p.1 hp.1.1.1.1.2) op.j op.i (hSub_ji hp).2).2.2.2.1)
  let Φ : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p => f1ContactSymplect ((O p.1 p.2).phiY op.i op.j) ((O p.1 p.2).cY op.i op.j)
  let ΦInv_c : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p => f1ContactSymplect ((O p.1 p.2).phiY op.j op.i)
      (fun z => ((O p.1 p.2).cY op.i op.j ((O p.1 p.2).phiY op.j op.i z))⁻¹)
  let ΦInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p => f1ContactSymplect ((O p.1 p.2).phiY op.j op.i) ((O p.1 p.2).cY op.j op.i)
  have hΦInv_eq_src : ∀ p ∈ Ω₁, ∀ z ∈ U_src, ΦInv p z = ΦInv_c p z := fun p hp z hz => by
    have hzB : f1PhaseToContact z ∈ Metric.ball z₁ r₀ := by
      rw [Metric.mem_ball, s32a_dist_eq_h2Norm]; exact (hUssub hz).2
    have hInfo := s32a_op_cY_inv (hFib p (hΩ₁sub hp).1.1.1.2) op.j op.i
      (hSub_ji (⟨hΩ₁sub hp, hzB⟩ : (p, f1PhaseToContact z) ∈ Ω_0 ×ˢ Metric.ball z₁ r₀)).2
    have hcEq := (s32a_op_cY_inv (hFib p (hΩ₁sub hp).1.1.1.2) op.i op.j hInfo.2.2.1).2.1
    rw [hInfo.2.2.2.1] at hcEq
    simp only [ΦInv, ΦInv_c, f1ContactSymplect, hcEq]
  have hUs_UOp : ∀ p ∈ Ω₁, U_src ⊆ (O p.1 p.2).UOp op.j := fun p hp q hq =>
    hTube_UOp p (hΩ₁sub hp).1.1.2 ⟨(hUssub hq).1, lt_of_lt_of_le (hUssub hq).2 (min_le_left _ _)⟩
  have hUt_op : U_tgt ⊆ op.U_i := fun q hq => hB_rop ⟨(hUtsub hq).1,
    lt_of_lt_of_le (hUtsub hq).2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hSh_phiOp : ∀ p ∈ Ω₁, f1IsSheafLocalOpMap U_src U_tgt ((O p.1 p.2).phiOp op.i op.j) (Φ p) :=
    fun p hp Vs Vt hVso hVsc hVs hVto hVtc hVt hMv =>
      (hFib p (hΩ₁sub hp).1.1.1.2).2.1 op.i op.j Vs Vt hVso hVsc (hVs.trans (hUs_UOp p hp))
        hVto hVtc (hVt.trans (hUt_op.trans (op.actual p (hΩ₁sub hp).1.1.1.1).1)) hMv
  have hΦ_cont : ∀ p ∈ Ω₁, ContinuousOn (Φ p) U_tgt := fun p hp =>
    (op.forward_phase_an).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun q hq => ⟨(hΩ₁sub hp).1.1.1.1, hUt_op hq⟩
  have hΦInv_cont : ∀ p ∈ Ω₁, ContinuousOn (ΦInv p) U_rev := fun p hp q hq => by
    have hSec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hq0 : q.2 0 ≠ 0 := (hUssub (hUrUs hq)).1
    have hpc : ContinuousAt f1PhaseToContact q := (s32a_f1PhaseToContact_contOn q hq0).continuousAt (hSec.mem_nhds hq0)
    have hqB : f1PhaseToContact q ∈ Metric.ball z₁ r₀ := by
      rw [Metric.mem_ball, s32a_dist_eq_h2Norm]; exact (hUssub (hUrUs hq)).2
    have h1 := (((F.transition_an op.j op.i) _ (hSub_ji (⟨hΩ₁sub hp, hqB⟩ : (p, f1PhaseToContact q) ∈ Ω_0 ×ˢ Metric.ball z₁ r₀))).comp
      (analyticAt_const.prod analyticAt_id)).continuousAt
    have hm := hMrt p hp hq
    have hne : ((O p.1 p.2).cY op.i op.j ((O p.1 p.2).phiY op.j op.i (f1PhaseToContact q)))⁻¹⁻¹ * q.2 0 ≠ 0 :=
      (hUtsub hm).1
    have hcz : (O p.1 p.2).cY op.i op.j ((O p.1 p.2).phiY op.j op.i (f1PhaseToContact q)) ≠ 0 :=
      fun h0 => hne (by simp [h0])
    have hyB : (O p.1 p.2).phiY op.j op.i (f1PhaseToContact q) ∈ Metric.ball y₁ r₀ := by
      rw [Metric.mem_ball, s32a_dist_eq_h2Norm]
      have h2 := (hUtsub hm).2
      dsimp only [f1ContactSymplect] at h2
      rwa [s32a_phaseToContact_contactToPhase _ hne] at h2
    have h2 := (((hcY_an _ (⟨hΩ₁sub hp, hyB⟩ : (p, _) ∈ Ω_0 ×ˢ Metric.ball y₁ r₀)).comp
      (analyticAt_const.prod analyticAt_id)).continuousAt.comp h1).inv₀ hcz
    have hC_c : ContinuousWithinAt (ΦInv_c p) U_rev q :=
      (s32a_f1ContactToPhase_cont.continuousAt.comp ((h1.comp hpc).prodMk
        (((h2.comp hpc).inv₀ (inv_ne_zero hcz)).mul
          ((continuous_apply 0).comp continuous_snd).continuousAt))).continuousWithinAt
    exact hC_c.congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => hΦInv_eq_src p hp z (hUrUs hz))
      (hΦInv_eq_src p hp q (hUrUs hq))
  let ψ : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p A => kInv p ((O p.1 p.2).phiOp op.i op.j A)
  have hψ_loc : ∀ p ∈ Ω₁, ∀ V : Set F1PhasePt, V ⊆ U_rev → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (ψ p) id := fun p hp V hV hVo hVc => by
    let V' : Set F1PhasePt := {q ∈ U_tgt | Φ p q ∈ V}
    have hV'o : IsOpen V' := (hΦ_cont p hp).isOpen_inter_preimage hUto hVo
    have hV'c : f1IsConic V' := fun q ⟨hq1, hq2⟩ cc hcc =>
      ⟨hUtc q hq1 cc hcc, by
        change f1ContactSymplect ((O p.1 p.2).phiY op.i op.j) ((O p.1 p.2).cY op.i op.j) (q.1, cc • q.2) ∈ V
        rw [s32a_f1ContactSymplect_homog _ _ _ hcc]; exact hVc _ hq2 cc hcc⟩
    have hM2 : Set.MapsTo (ΦInv_c p) V V' := fun z hz =>
      ⟨hMrt p hp (hV hz), by
        have hIr := hIRs p hp z (hV hz); dsimp only at hIr
        change f1ContactSymplect ((O p.1 p.2).phiY op.i op.j) ((O p.1 p.2).cY op.i op.j) (ΦInv_c p z) ∈ V
        rw [hIr]; exact hz⟩
    exact s32a_localOpMap_comp hM2 (fun z hz => hIRs p hp z (hV hz))
      (hSh_phiOp p hp V V' hVo hVc (hV.trans hUrUs) hV'o hV'c (fun _ h => h.1) (fun _ h => h.2))
      (hSh_kInv p hp V' V hV'o hV'c (fun _ h => h.1) hVo hVc hV hM2)
  have hCoord_op : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω₁ U_tgt (fun p => (O p.1 p.2).phiOp op.i op.j (f1ZCoordY l)) :=
    fun l => s32a_f4_mono hΩ₁o (fun _ h => (hΩ₁sub h).1.1.1.1) hUto hUtc hUt_op (op.forward_coordinates.1 l)
  have hΔ_an : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω₁ U_rev (fun p => f4CoordDiff ψ p l) := fun l =>
    s32a_f4_sub
      (hAn_kInv Ω₁ U_tgt U_rev 0 (fun p => (O p.1 p.2).phiOp op.i op.j (f1ZCoordY l))
        hΩ₁o Set.Subset.rfl hUto hUtc Set.Subset.rfl hUro hUrc Set.Subset.rfl hMrt (hCoord_op l))
      (s32a_f4_coordY hΩ₁o hUro hUrc l)
  have hF8Res := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω₁ U_rev ψ hΩ₁o hUro hUrc
    (hUrUs.trans fun _ h => (hUssub h).1) hψ_loc hΔ_an
  let Q : H1PassiveParameterV1 k → F1ZSym := fun p => f1EulerInnerUnit (f4CoordDiff ψ p)
  let phiInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun p P => h4AdUnit U_rev (f1ZAdjoint 0 (Q p)) (kInv p P)
  have hQ_u : ∀ p ∈ Ω₁, g5IsNormalizedUnitary U_rev (Q p) := fun p hp =>
    ⟨s32a_f4_at_param hF8Res.1 hp, (hF8Res.2.2.1 p hp).1, (hF8Res.2.2.1 p hp).2.1, (hF8Res.2.2.1 p hp).2.2.1⟩
  have hQadj_u : ∀ p ∈ Ω₁, g5IsNormalizedUnitary U_rev (f1ZAdjoint 0 (Q p)) := fun p hp =>
    s32a_unitary_adjoint hF1 hB2a hUro (hQ_u p hp)
  have hSh_phiInv : ∀ p ∈ Ω₁, f1IsSheafLocalOpMap U_tgt U_rev (phiInv p) (ΦInv p) := fun p hp => by
    intro Vt Vr hVto hVtc hVt hVro hVrc hVr hMv
    have hAdSh := (hA1.2.2.1 U_rev (f1ZAdjoint 0 (Q p)) hUro hUrc (hUrUs.trans fun _ h => (hUssub h).1)
      (hQadj_u p hp).1 (hQadj_u p hp).2.1 (hQadj_u p hp).2.2.1 (hQadj_u p hp).2.2.2).1
    have hMv' : Set.MapsTo (ΦInv_c p) Vr Vt := fun z hz => by rw [← hΦInv_eq_src p hp z (hUrUs (hVr hz))]; exact hMv hz
    exact s32a_localOpMap_comp (fun _ h => h) (fun z hz => (hΦInv_eq_src p hp z (hUrUs (hVr hz))).symm)
      (hSh_kInv p hp Vt Vr hVto hVtc hVt hVro hVrc hVr hMv')
      (hAdSh Vr Vr hVro hVrc hVr hVro hVrc hVr (fun _ h => h))
  refine ⟨Ω₁, U_src, U_tgt, U_rev, U_inv, phiInv,
    hΩ₁o, hp₁₁, fun _ h => (hΩ₁sub h).1.1.1.1, fun _ h => (hΩ₁sub h).1.1.1.2,
    hUso, hUsc, fun _ h => (hUssub h).1, hUto, hUtc, fun _ h => (hUtsub h).1, hUt_op,
    hUro, hUrc, hUrUs, hUio, hUic, hUiUt, hUiIn ⟨hq₁_sec, by simp [y₁, hr_in]⟩, ?_, ?_, ?_⟩
  · intro p hp
    have hMrt' : Set.MapsTo (ΦInv p) U_rev U_tgt := fun z hz => by rw [hΦInv_eq_src p hp z (hUrUs hz)]; exact hMrt p hp hz
    have hIL' : ∀ q ∈ U_tgt, ΦInv p (Φ p q) = q := fun q hq => by
      rw [hΦInv_eq_src p hp _ (hMts p hp hq)]; exact hILs p hp q hq
    have hIR' : ∀ z ∈ U_rev, Φ p (ΦInv p z) = z := fun z hz => by
      rw [hΦInv_eq_src p hp z (hUrUs hz)]; exact hIRs p hp z hz
    have hAdInv := (hA1.2.2.1 U_rev (Q p) hUro hUrc (hUrUs.trans fun _ h => (hUssub h).1)
      (hQ_u p hp).1 (hQ_u p hp).2.1 (hQ_u p hp).2.2.1 (hQ_u p hp).2.2.2).2
    have hAdSh := (hA1.2.2.1 U_rev (f1ZAdjoint 0 (Q p)) hUro hUrc (hUrUs.trans fun _ h => (hUssub h).1)
      (hQadj_u p hp).1 (hQadj_u p hp).2.1 (hQadj_u p hp).2.2.1 (hQadj_u p hp).2.2.2).1
    refine ⟨hUs_UOp p hp, hMts p hp, hMrt', hMir p hp, hIL', hIR', hSh_phiInv p hp, ?_, ?_⟩
    · intro Vs Vt Vr hVso hVsc hVs hVto hVtc hVt hVro hVrc hVr hVrVs hM1 hM2 m P hP
      have hShL : f1IsSheafLocalOpMap Vr Vr (fun A => phiInv p ((O p.1 p.2).phiOp op.i op.j A)) id := by
        intro W1 W2 hW1o hW1c hW1 hW2o hW2c hW2 hW21
        let Wmid : Set F1PhasePt := {q ∈ Vt | Φ p q ∈ W1}
        have hWmo : IsOpen Wmid := ((hΦ_cont p hp).mono hVt).isOpen_inter_preimage hVto hW1o
        have hWmc : f1IsConic Wmid := fun q ⟨hq1, hq2⟩ cc hcc =>
          ⟨hVtc q hq1 cc hcc, by
            change f1ContactSymplect ((O p.1 p.2).phiY op.i op.j) ((O p.1 p.2).cY op.i op.j) (q.1, cc • q.2) ∈ W1
            rw [s32a_f1ContactSymplect_homog _ _ _ hcc]; exact hW1c _ hq2 cc hcc⟩
        have hM2' : Set.MapsTo (ΦInv p) W2 Wmid := fun z hz =>
          ⟨hM2 (hW2 hz), by rw [hIR' z (hVr (hW2 hz))]; exact hW21 hz⟩
        exact s32a_localOpMap_comp hM2' (fun z hz => hIR' z (hVr (hW2 hz)))
          (hSh_phiOp p hp W1 Wmid hW1o hW1c (hW1.trans (hVr.trans hUrUs)) hWmo hWmc (fun _ h => hVt h.1) (fun _ h => h.2))
          (hSh_phiInv p hp Wmid W2 hWmo hWmc (fun _ h => hVt h.1) hW2o hW2c (hW2.trans hVr) hM2')
      have hFix : ∀ l : Fin 3, f1ZEqOn Vr (phiInv p ((O p.1 p.2).phiOp op.i op.j (f1ZCoordY l))) (f1ZCoordY l) :=
        fun l d z hz => by
          have hYAn := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_rev hUro hUrc).2.1 l
          have h1 := (hF8Res.2.2.1 p hp).2.2.2.2.1 0 (f1ZCoordY l) hYAn
          have h2 := (hAdSh U_rev U_rev hUro hUrc Set.Subset.rfl hUro hUrc Set.Subset.rfl (fun _ h => h)).1
            _ _ (fun d' w hw => (h1 d' w hw).trans ((hAdInv U_rev 0 (f1ZCoordY l) hUro hUrc Set.Subset.rfl hYAn).1 d' w hw).symm)
          exact (h2 d z (hVr hz)).trans ((hAdInv U_rev 0 (f1ZCoordY l) hUro hUrc Set.Subset.rfl hYAn).2.1 d z (hVr hz))
      exact hB2a.2.2.2.2.2.1 Vr _ hVro hVrc (hVr.trans (hUrUs.trans fun _ h => (hUssub h).1))
        hShL hFix m P (hB2a.2.2.2.2.2.2.2.2.2.2.1 m Vs Vr P hVro hVrc hVrVs hP)
    · intro Vt Vr Vi hVto hVtc hVt hVro hVrc hVr hVio hVic hVi hViVt hM1 hM2 m P hP
      have hShR : f1IsSheafLocalOpMap Vi Vi (fun A => (O p.1 p.2).phiOp op.i op.j (phiInv p A)) id := by
        intro W1 W2 hW1o hW1c hW1 hW2o hW2c hW2 hW21
        let Wmid : Set F1PhasePt := {z ∈ Vr | ΦInv p z ∈ W1}
        have hWmo : IsOpen Wmid := ((hΦInv_cont p hp).mono hVr).isOpen_inter_preimage hVro hW1o
        have hWmc : f1IsConic Wmid := fun z ⟨hz1, hz2⟩ cc hcc =>
          ⟨hVrc z hz1 cc hcc, by
            change f1ContactSymplect ((O p.1 p.2).phiY op.j op.i) ((O p.1 p.2).cY op.j op.i) (z.1, cc • z.2) ∈ W1
            rw [s32a_f1ContactSymplect_homog _ _ _ hcc]; exact hW1c _ hz2 cc hcc⟩
        have hM2' : Set.MapsTo (Φ p) W2 Wmid := fun q hq =>
          ⟨hM2 (hW2 hq), by rw [hIL' q (hVt (hViVt (hW2 hq)))]; exact hW21 hq⟩
        exact s32a_localOpMap_comp hM2' (fun q hq => hIL' q (hVt (hViVt (hW2 hq))))
          (hSh_phiInv p hp W1 Wmid hW1o hW1c (hW1.trans (hVi.trans hUiUt)) hWmo hWmc (fun _ h => hVr h.1) (fun _ h => h.2))
          (hSh_phiOp p hp Wmid W2 hWmo hWmc (fun _ h => hUrUs (hVr h.1)) hW2o hW2c (hW2.trans (hVi.trans hUiUt)) hM2')
      have hFix : ∀ l : Fin 3, f1ZEqOn Vi ((O p.1 p.2).phiOp op.i op.j (phiInv p (f1ZCoordY l))) (f1ZCoordY l) := by
        intro l
        have hY_t := (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_tgt hUto hUtc).2.1 l
        have hBl_r : f1ZIsAnalytic 0 U_rev (phiInv p (f1ZCoordY l)) :=
          ((hSh_phiInv p hp U_tgt U_rev hUto hUtc Set.Subset.rfl hUro hUrc Set.Subset.rfl hMrt').2.2.2.2.1 0 _ hY_t).1
        have hEq_kInv : f1ZEqOn U_rev (kInv p ((O p.1 p.2).phiOp op.i op.j (phiInv p (f1ZCoordY l))))
            (kInv p (f1ZCoordY l)) := fun d z hz => by
          have h1 := (hF8Res.2.2.1 p hp).2.2.2.2.1 0 (phiInv p (f1ZCoordY l)) hBl_r d z hz
          have h2 := (hAdInv U_rev 0 (phiInv p (f1ZCoordY l)) hUro hUrc Set.Subset.rfl hBl_r).1 d z hz
          have hkY_r := ((hSh_kInv p hp U_tgt U_rev hUto hUtc Set.Subset.rfl hUro hUrc Set.Subset.rfl (hMrt p hp)).2.2.2.2.1 0 _ hY_t).1
          have h3 := (hAdInv U_rev 0 (kInv p (f1ZCoordY l)) hUro hUrc Set.Subset.rfl hkY_r).2.2 d z hz
          exact (h1.trans h2.symm).trans h3
        let Ur_i : Set F1PhasePt := {z ∈ U_rev | ΦInv p z ∈ U_inv}
        have hUri_o : IsOpen Ur_i := (hΦInv_cont p hp).isOpen_inter_preimage hUro hUio
        have hUri_c : f1IsConic Ur_i := fun z ⟨hz1, hz2⟩ cc hcc =>
          ⟨hUrc z hz1 cc hcc, by
            change f1ContactSymplect ((O p.1 p.2).phiY op.j op.i) ((O p.1 p.2).cY op.j op.i) (z.1, cc • z.2) ∈ U_inv
            rw [s32a_f1ContactSymplect_homog _ _ _ hcc]; exact hUic _ hz2 cc hcc⟩
        have hM1' : Set.MapsTo (ΦInv_c p) Ur_i U_inv := fun z hz => by rw [← hΦInv_eq_src p hp z (hUrUs hz.1)]; exact hz.2
        have hM2' : Set.MapsTo (Φ p) U_inv Ur_i := fun q hq =>
          ⟨hMir p hp hq, by rw [hIL' q (hUiUt hq)]; exact hq⟩
        have hOBl_i : f1ZIsAnalytic 0 U_inv ((O p.1 p.2).phiOp op.i op.j (phiInv p (f1ZCoordY l))) :=
          ((hSh_phiOp p hp U_rev U_inv hUro hUrc hUrUs hUio hUic hUiUt (hMir p hp)).2.2.2.2.1 0 _ hBl_r).1
        have hL1 := hInvR_k p hp U_inv Ur_i U_inv hUio hUic hUiUt hUri_o hUri_c (fun _ h => h.1)
          hUio hUic Set.Subset.rfl Set.Subset.rfl hM1' hM2' 0 _ hOBl_i
        have hL2 := hInvR_k p hp U_inv Ur_i U_inv hUio hUic hUiUt hUri_o hUri_c (fun _ h => h.1)
          hUio hUic Set.Subset.rfl Set.Subset.rfl hM1' hM2' 0 _
          ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 U_inv hUio hUic).2.1 l)
        have hL3 := (hSh_k p hp Ur_i U_inv hUri_o hUri_c (fun _ h => hUrUs h.1) hUio hUic hUiUt hM2').1
          _ _ (fun d z hz => hEq_kInv d z hz.1)
        exact fun d q hq => ((hL1 d q (hVi hq)).symm.trans (hL3 d q (hVi hq))).trans (hL2 d q (hVi hq))
      exact hB2a.2.2.2.2.2.1 Vi _ hVio hVic (hVi.trans (hUiUt.trans fun _ h => (hUtsub h).1))
        hShR hFix m P (hB2a.2.2.2.2.2.2.2.2.2.2.1 m Vt Vi P hVio hVic hViVt hP)
  · refine s32a_coord_f4_implies_all_f4 hRaw hA1 hB2a hF8 Ω₁ U_src U_tgt
      (fun p => (O p.1 p.2).phiY op.i op.j) (fun p => (O p.1 p.2).phiY op.j op.i)
      (fun p => (O p.1 p.2).cY op.i op.j) (fun p => (O p.1 p.2).phiOp op.i op.j)
      hΩ₁o hUso hUsc (fun _ h => (hUssub h).1) hUto hUtc (fun _ h => (hUtsub h).1)
      ?_ hSh_phiOp hCoord_op
    intro p hp q hq
    let y := f1PhaseToContact q
    have hyB : y ∈ Metric.ball y₁ r₀ := by
      rw [Metric.mem_ball, s32a_dist_eq_h2Norm]; exact (hUtsub hq).2
    have hc_ne : (O p.1 p.2).cY op.i op.j y ≠ 0 :=
      (s32a_op_cY_inv (hFib p (hΩ₁sub hp).1.1.1.2) op.i op.j
        (hSub_ij (⟨hΩ₁sub hp, hyB⟩ : (p, y) ∈ Ω_0 ×ˢ Metric.ball y₁ r₀)).2).1
    have hΦyB : (O p.1 p.2).phiY op.i op.j y ∈ Metric.ball z₁ r₀ := by
      have hm := hMts p hp hq
      have hne : ((O p.1 p.2).cY op.i op.j y)⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc_ne) (hUtsub hq).1
      rw [Metric.mem_ball, s32a_dist_eq_h2Norm]
      have h2 := (hUssub hm).2
      dsimp only [f1ContactSymplect] at h2
      rwa [s32a_phaseToContact_contactToPhase _ hne] at h2
    obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
    obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ((O p.1 p.2).phiY op.i op.j y) hΦyB
    let r_q := min r1 r2
    refine ⟨Ω₁, r_q, hΩ₁o, hp, Set.Subset.rfl, lt_min hr1 hr2,
      (F.transition_an op.i op.j).mono (fun x hx => hSub_ij ⟨hΩ₁sub hx.1, hB1 (Metric.ball_subset_ball (min_le_left _ _) hx.2)⟩),
      (F.transition_an op.j op.i).mono (fun x hx => hSub_ji ⟨hΩ₁sub hx.1, hB2 (Metric.ball_subset_ball (min_le_right _ _) hx.2)⟩),
      hcY_an.mono (Set.prod_mono hΩ₁sub ((Metric.ball_subset_ball (min_le_left _ _)).trans hB1)),
      hc_ne,
      fun p' hp' y' hy' v =>
        (s32a_op_cY_inv (hFib p' (hΩ₁sub hp').1.1.1.2) op.i op.j
          (hSub_ij (⟨hΩ₁sub hp', hB1 (Metric.ball_subset_ball (min_le_left _ _) hy')⟩ : (p', y') ∈ Ω_0 ×ˢ Metric.ball y₁ r₀)).2).2.2.2.2 v,
      Filter.eventually_of_mem ((hΩ₁o.prod Metric.isOpen_ball).mem_nhds ⟨hp, Metric.mem_ball_self hr1⟩)
        fun x hx => (s32a_op_cY_inv (hFib x.1 (hΩ₁sub hx.1).1.1.1.2) op.i op.j
          (hSub_ij (⟨hΩ₁sub hx.1, hB1 hx.2⟩ : (x.1, x.2) ∈ Ω_0 ×ˢ Metric.ball y₁ r₀)).2).2.2.2.1,
      Filter.eventually_of_mem ((hΩ₁o.prod Metric.isOpen_ball).mem_nhds ⟨hp, Metric.mem_ball_self hr2⟩)
        fun x hx => (s32a_op_cY_inv (hFib x.1 (hΩ₁sub hx.1).1.1.1.2) op.j op.i
          (hSub_ji (⟨hΩ₁sub hx.1, hB2 hx.2⟩ : (x.1, x.2) ∈ Ω_0 ×ˢ Metric.ball z₁ r₀)).2).2.2.2.1⟩
  · intro Ω'' Vt Vr m P hΩ'' hΩ''sub hVto hVtc hVt hVro hVrc hVr hMv hP
    have hMv' : ∀ p ∈ Ω'', Set.MapsTo (ΦInv_c p) Vr Vt := fun p hp z hz => by
      rw [← hΦInv_eq_src p (hΩ''sub hp) z (hUrUs (hVr hz))]; exact hMv p hp hz
    have hkP : f4FamilyIsAnalytic m Ω'' Vr (fun p => kInv p (P p)) :=
      hAn_kInv Ω'' Vt Vr m P hΩ'' hΩ''sub hVto hVtc hVt hVro hVrc hVr hMv' hP
    have hQadj_an : f4FamilyIsAnalytic 0 Ω'' Vr (fun p => f1ZAdjoint 0 (Q p)) :=
      s32a_f4_mono hΩ'' hΩ''sub hVro hVrc hVr hF8Res.2.1
    have hQadj2_an : f4FamilyIsAnalytic 0 Ω'' Vr (fun p => f1ZAdjoint 0 (f1ZAdjoint 0 (Q p))) :=
      s32a_f4_congr (s32a_f4_mono hΩ'' hΩ''sub hVro hVrc hVr hF8Res.1)
        fun p hp => fun d z hz => (s32a_f1ZAdjoint_invol hF1 (hQ_u p (hΩ''sub hp)).1 d z (hVr hz)).symm
    have hQadj_u_Vr : ∀ p ∈ Ω'', g5IsNormalizedUnitary Vr (f1ZAdjoint 0 (Q p)) := fun p hp => by
      have hu := hQadj_u p (hΩ''sub hp)
      exact ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U_rev Vr _ hVro hVrc hVr hu.1,
        ⟨fun d hd z hz => hu.2.1.1 d hd z (hVr hz), fun z hz => hu.2.1.2 z (hVr hz)⟩,
        fun d z hz => hu.2.2.1 d z (hVr hz), fun d z hz => hu.2.2.2 d z (hVr hz)⟩
    have hAdVr := hRaw.2.2.1 Ω'' Vr (fun p => f1ZAdjoint 0 (Q p))
      hΩ'' hVro hVrc (hVr.trans (hUrUs.trans fun _ h => (hUssub h).1)) hQadj_an hQadj2_an hQadj_u_Vr m _ hkP
    exact s32a_f4_congr hAdVr fun p hp => by
      have hkAn := s32a_f4_at_param hkP hp
      have h1 := ((hA1.2.2.1 Vr (f1ZAdjoint 0 (Q p)) hVro hVrc (hVr.trans (hUrUs.trans fun _ h => (hUssub h).1))
        (hQadj_u_Vr p hp).1 (hQadj_u_Vr p hp).2.1 (hQadj_u_Vr p hp).2.2.1 (hQadj_u_Vr p hp).2.2.2).2 Vr m
          (kInv p (P p)) hVro hVrc Set.Subset.rfl hkAn).1
      have h2 := ((hA1.2.2.1 U_rev (f1ZAdjoint 0 (Q p)) hUro hUrc (hUrUs.trans fun _ h => (hUssub h).1)
        (hQadj_u p (hΩ''sub hp)).1 (hQadj_u p (hΩ''sub hp)).2.1 (hQadj_u p (hΩ''sub hp)).2.2.1
          (hQadj_u p (hΩ''sub hp)).2.2.2).2 Vr m (kInv p (P p)) hVro hVrc hVr hkAn).1
      exact fun d z hz => (h1 d z hz).trans (h2 d z hz).symm

/-- Final solution theorem for S3 Helper S3.2a. -/
theorem S_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1_v1
    (hRaw : T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1)
    (hF1 : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hA1 : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1 :=
  ⟨hRaw.1, hRaw.2.1, hRaw.2.2.1,
   fun Ω_μ μ₀ y₀' r₀ Φ ΦInv c hΩ hμ₀ hr₀ hΦ hΦInv hc hc₀ hC hIL hIR =>
     s32a_shifted_quant hRaw hA1 hB2a hF8 Ω_μ μ₀ y₀' r₀ Φ ΦInv c
       hΩ hμ₀ hr₀ hΦ hΦInv hc hc₀ hC hIL hIR,
   fun F b p₁ q₁ hp₁_op hp₁_F hq₁_op =>
     s32a_opParent_phiOp_f4 hRaw hA1 hB2a hF1 hF8 hBridge F b p₁ q₁ hp₁_op hp₁_F hq₁_op⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
