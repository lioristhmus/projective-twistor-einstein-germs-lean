module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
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


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

-- The compact bound is taken on the image in the old parameter space.
private theorem pull912_symbol {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (π : E → B) (Δ : Set E) (Ω : Set B) (U : Set F1PhasePt) (m : ℤ) (P : B → F1ZSym)
    (hΔ : IsOpen Δ) (hπ : AnalyticOnNhd ℂ π Δ) (hm : MapsTo π Δ Ω)
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m Δ U (fun μ => P (π μ)) := by
  refine ⟨⟨hΔ, hP.1.2.1, hP.1.2.2.1, fun μ hμ => hP.1.2.2.2.1 (π μ) (hm hμ),
    fun r => ⟨fun x hx => ?_, fun μ hμ => (hP.1.2.2.2.2 r).2 (π μ) (hm hμ)⟩⟩, ?_⟩
  · exact ((hP.1.2.2.2.2 r).1 (π x.1, x.2) ⟨hm hx.1, hx.2⟩).comp
      (f := fun z : E × F1PhasePt => (π z.1, z.2))
      (((hπ x.1 hx.1).comp analyticAt_fst).prod analyticAt_snd)
  · intro S K hSc hS hKc hK
    obtain ⟨M, A, hM, hA, hBd⟩ := hP.2 (π '' S) K
      (hSc.image_of_continuousOn (hπ.continuousOn.mono hS))
      (Set.image_subset_iff.mpr (fun _ h => hm (hS h))) hKc hK
    exact ⟨M, A, hM, hA, fun μ hμ => hBd (π μ) ⟨μ, hμ, rfl⟩⟩

-- Local comparison with a shifted H.2 quantizer, using the coordinate
-- difference and F.8 as in the proof on the original double parent.
private theorem pull912_f4_mono {k : ℕ} {m : ℤ} {Ω Ω' : Set (H1PassiveParameterV1 k)}
    {U U' : Set F1PhasePt} {A : H1PassiveParameterV1 k → F1ZSym}
    (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hUsub : U' ⊆ U)
    (hA : f4FamilyIsAnalytic m Ω U A) : f4FamilyIsAnalytic m Ω' U' A :=
  ⟨⟨hΩ', hU'o, hU'c, fun p hp d hd q hq => hA.1.2.2.2.1 p (hΩsub hp) d hd q (hUsub hq),
    fun r => ⟨(hA.1.2.2.2.2 r).1.mono (Set.prod_mono hΩsub hUsub),
      fun p hp q hq c hc => (hA.1.2.2.2.2 r).2 p (hΩsub hp) q (hUsub hq) c hc⟩⟩,
   fun S K hSc hS hKc hK => hA.2 S K hSc (hS.trans hΩsub) hKc (hK.trans hUsub)⟩

private theorem pull912_f4_congr {k : ℕ} {m : ℤ} {Ω : Set (H1PassiveParameterV1 k)}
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

private theorem pull912_f4_sub {k : ℕ} {m : ℤ} {Ω : Set (H1PassiveParameterV1 k)}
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

private theorem pull912_f4_coordY {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {U : Set F1PhasePt}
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

private theorem pull912_f4_at_param {k : ℕ} {m : ℤ} {Ω : Set (H1PassiveParameterV1 k)}
    {U : Set F1PhasePt} {A : H1PassiveParameterV1 k → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : H1PassiveParameterV1 k} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private theorem pull912_p9ToH2_cle :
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

private theorem pull912_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]; simp only [max_assoc]; congr 1; ac_rfl

private theorem pull912_dist_eq_h2Norm (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  obtain ⟨L, hL, _⟩ := pull912_p9ToH2_cle
  rw [dist_eq_norm, ← pull912_norm_p9ToH2, ← hL, map_sub, hL, hL]

private theorem pull912_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem pull912_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem pull912_scale_contactToPhase {q : F1PhasePt} {t : ℂ} (hq : q.2 0 ≠ 0) (ht : t ≠ 0) :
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

private theorem pull912_f1ContactToPhase_cont :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) :=
  Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private theorem pull912_f1PhaseToContact_contOn : ContinuousOn f1PhaseToContact f1ConicSector := fun q hq =>
  continuousWithinAt_pi.mpr fun i => by
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_fst).continuousWithinAt
    · exact ((continuous_apply 1).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_snd).continuousWithinAt.div
        ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
    · exact ((continuous_apply 2).comp continuous_fst).continuousWithinAt

private theorem pull912_mem_conic_open_tube {V : Set F1PhasePt} {q₀ : F1PhasePt}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVs : V ⊆ f1ConicSector) (hq₀ : q₀ ∈ V) :
    ∃ r : ℝ, 0 < r ∧ h2ConicTube (p9ToH2Pt (f1PhaseToContact q₀)) r ⊆ V := by
  have hq0 : q₀.2 0 ≠ 0 := hVs hq₀
  have hcont : Continuous (fun y : P9Pt => f1ContactToPhase y (q₀.2 0)) :=
    pull912_f1ContactToPhase_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp (hVo.preimage hcont) (f1PhaseToContact q₀)
    (by rwa [Set.mem_preimage, pull912_contactToPhase_phaseToContact hq0])
  refine ⟨r, hr, fun q ⟨hq, hqR⟩ => ?_⟩
  have hy : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q₀) r := by
    rw [Metric.mem_ball, pull912_dist_eq_h2Norm]; exact hqR
  have hSc := hVc _ (hBr hy) (q.2 0 / q₀.2 0) (div_ne_zero hq hq0)
  rwa [pull912_scale_contactToPhase hq hq0] at hSc

private theorem pull912_f1ContactSymplect_homog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem pull912_localOpMap_comp {V1 V2 V3 : Set F1PhasePt}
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

private theorem pull912_coord_f4_implies_all_f4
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
  obtain ⟨r_vt, hr_vt, hB_vt⟩ := pull912_mem_conic_open_tube hVto hVtc (hVt.trans hUts) hq₁
  have hq1_src : Φ_sym μ₁ q₁ ∈ V_src := hMv μ₁ hμ₁ hq₁
  have hpc_src : f1PhaseToContact (Φ_sym μ₁ q₁) = Φ μ₁ y₁ :=
    pull912_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc₁) (hUts (hVt hq₁)))
  obtain ⟨r_vs, hr_vs, hB_vs⟩ := pull912_mem_conic_open_tube hVso hVsc (hVs.trans hUss) hq1_src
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
    have hpc : ContinuousAt f1PhaseToContact q := (pull912_f1PhaseToContact_contOn q hq0).continuousAt (hSec.mem_nhds hq0)
    have hyB : f1PhaseToContact q ∈ Metric.ball y₁ r_q := by
      rw [Metric.mem_ball, pull912_dist_eq_h2Norm]
      exact lt_of_lt_of_le (hWtsub hq).2 (min_le_left _ _)
    have h1 := ((hΦ_q (μ, f1PhaseToContact q) ⟨(hΩlsub hμ).2, hyB⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
    have h2 := ((hc_q (μ, f1PhaseToContact q) ⟨(hΩlsub hμ).2, hyB⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
    have hcne : c μ (f1PhaseToContact q) ≠ 0 := fun h0 => by
      have hm := hUss (hVs (hWs_Vs (hMts μ hμ hq)))
      simp [f1ContactSymplect, f1ContactToPhase, h0] at hm
      exact hm rfl
    exact (pull912_f1ContactToPhase_cont.continuousAt.comp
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
        rw [pull912_f1ContactSymplect_homog _ _ _ hcc]; exact hVc _ hq2 cc hcc⟩
    have hM2 : Set.MapsTo (f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)) V V' := fun z hz =>
      ⟨hMrt μ hμ (hV hz), by
        have hIr := hIRs μ hμ z (hWrWs (hV hz)); dsimp only at hIr
        change f1ContactSymplect (Φ μ) (c μ) (f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹) z) ∈ V
        rw [hIr]; exact hz⟩
    exact pull912_localOpMap_comp hM2 (fun z hz => hIRs μ hμ z (hWrWs (hV hz)))
      (hSh μ (hΩl_Ω hμ) V V' hVo hVc (hV.trans (hWrWs.trans (hWs_Vs.trans hVs)))
        hV'o hV'c (fun _ h => hVt (hWt_Vt h.1)) (fun _ h => h.2))
      (hSh_kInv μ hμ V' V hV'o hV'c (fun _ h => h.1) hVo hVc hV hM2)
  have hΔ_an : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω_loc W_rev (fun μ => f4CoordDiff ψ μ l) := fun l =>
    pull912_f4_sub
      (hAn_kInv W_tgt W_rev 0 (fun μ => φ μ (f1ZCoordY l)) hWto hWtc Set.Subset.rfl hWro hWrc Set.Subset.rfl
        hMrt (pull912_f4_mono hΩlo hΩl_Ω hWto hWtc (hWt_Vt.trans hVt) (hCoord l)))
      (pull912_f4_coordY hΩlo hWro hWrc l)
  have hF8Res := hF8.2.2.2.2.2.2 (H1PassiveParameterV1 k) Ω_loc W_rev ψ hΩlo hWro hWrc
    (hWrWs.trans (hWs_Vs.trans (hVs.trans hUss))) hψ_loc hΔ_an
  let Q : H1PassiveParameterV1 k → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ)
  let P_u : H1PassiveParameterV1 k → F1ZSym := fun μ => k_new μ (Q μ)
  have hPu_an : f4FamilyIsAnalytic 0 Ω_loc W_inv P_u :=
    hAn_k W_rev W_inv 0 Q hWro hWrc hWrWs hWio hWic hWiWt hMir hF8Res.1
  have hPu_adj_an : f4FamilyIsAnalytic 0 Ω_loc W_inv (fun μ => f1ZAdjoint 0 (P_u μ)) :=
    pull912_f4_congr (hAn_k W_rev W_inv 0 (fun μ => f1ZAdjoint 0 (Q μ)) hWro hWrc hWrWs hWio hWic hWiWt hMir hF8Res.2.1)
      fun μ hμ => (hSh_k μ hμ W_rev W_inv hWro hWrc hWrWs hWio hWic hWiWt (hMir μ hμ)).2.2.2.2.2.2 0 (Q μ)
        (pull912_f4_at_param hF8Res.1 hμ)
  have hPu_u : ∀ μ ∈ Ω_loc, g5IsNormalizedUnitary W_inv (P_u μ) := fun μ hμ => by
    have hL := hSh_k μ hμ W_rev W_inv hWro hWrc hWrWs hWio hWic hWiWt (hMir μ hμ)
    have hQu := hF8Res.2.2.1 μ hμ
    have hQa := pull912_f4_at_param hF8Res.1 hμ
    have hQadja := pull912_f4_at_param hF8Res.2.1 hμ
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
      (pull912_f4_mono hΩlo hΩl_Ω'' hWro hWrc (hWrWs.trans hWs_Vs) hP)
  have hAd_an : f4FamilyIsAnalytic m Ω_loc W_inv (fun μ => h4AdUnit W_inv (P_u μ) (k_new μ (P μ))) :=
    hRaw.2.2.1 Ω_loc W_inv P_u hΩlo hWio hWic
      (hWiWt.trans (hWt_Vt.trans (hVt.trans hUts))) hPu_an hPu_adj_an hPu_u m _ hKP_an
  refine ⟨Ω_loc, W_inv, hΩlo, hμ₁l, hΩl_Ω'', hWio, hWic, hq₁_Wi, hWiWt.trans hWt_Vt,
    pull912_f4_congr hAd_an fun μ hμ => ?_⟩
  have hPm_s : f1ZIsAnalytic m W_src (P μ) :=
    hB2a.2.2.2.2.2.2.2.2.2.2.1 m V_src W_src (P μ) hWso hWsc hWs_Vs (pull912_f4_at_param hP (hΩl_Ω'' hμ))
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
  have hQa := pull912_f4_at_param hF8Res.1 hμ
  have hQadja := pull912_f4_at_param hF8Res.2.1 hμ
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

theorem S_9_12_coordinate_to_family_transport_v1_v1
    (hRaw : T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hA1 : T_h_4a_closed_star_and_contracts_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_9_12_coordinate_to_family_transport_v1 := by
  refine ⟨@pull912_symbol, ?_, ?_⟩
  · intro k Ω S U Φ Ψ c A f hΩ hSo hSc hSs hUo hUc hUs hG hc hh hm hs hy
    refine ⟨hΩ, hSo, hSc, hUo, hUc, hc, hh, hm, hs, ?_⟩
    intro B X Y ho hb hxo hxc hx hyo hyc hys hmap m P hP
    exact pull912_coord_f4_implies_all_f4 hRaw hA1 hB2a hF8 Ω S U Φ Ψ c A
      hΩ hSo hSc hSs hUo hUc hUs hG hs hy B X Y m P ho hb hxo hxc hx hyo hyc hys hmap hP
  · intro k ℓ Ω S U Φ Ψ c A π Δ f hSs hUs hG H hΔ hπ hm
    have hs := fun μ (hμ : μ ∈ Δ) => H.sheaf (π μ) (hm hμ)
    refine ⟨hΔ, H.srcOpen, H.srcConic, H.tgtOpen, H.tgtConic, ?_,
      fun μ hμ => H.homog _ (hm hμ), fun μ hμ => H.maps _ (hm hμ), hs, ?_⟩
    · exact H.cont.comp (f := fun x : H1PassiveParameterV1 ℓ × F1PhasePt => (π x.1, x.2))
        ((hπ.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd)
        (fun _ h => ⟨hm h.1, h.2⟩)
    intro B X Y ho hb hxo hxc hx hyo hyc hys hmap m P hP
    refine pull912_coord_f4_implies_all_f4 hRaw hA1 hB2a hF8 Δ S U
      (fun μ => Φ (π μ)) (fun μ => Ψ (π μ)) (fun μ => c (π μ)) (fun μ => A (π μ))
      hΔ H.srcOpen H.srcConic hSs H.tgtOpen H.tgtConic hUs ?_ hs ?_
      B X Y m P ho hb hxo hxc hx hyo hyc hys hmap hP
    · intro μ hμ q hq
      obtain ⟨D, r, hDo, hpD, _, hr, hΦ, hΨ, hC, hn, hform, hL, hR⟩ := hG (π μ) (hm hμ) q hq
      let g := fun z : H1PassiveParameterV1 ℓ × P9Pt => (π z.1, z.2)
      have hg (z : H1PassiveParameterV1 ℓ × P9Pt) (hz : z.1 ∈ Δ) :
          AnalyticAt ℂ g z := ((hπ z.1 hz).comp analyticAt_fst).prod analyticAt_snd
      refine ⟨Δ ∩ π ⁻¹' D, r, hπ.continuousOn.isOpen_inter_preimage hΔ hDo,
        ⟨hμ, hpD⟩, inter_subset_left, hr,
        fun z hz => (hΦ (g z) ⟨hz.1.2, hz.2⟩).comp (f := g) (hg z hz.1.1),
        fun z hz => (hΨ (g z) ⟨hz.1.2, hz.2⟩).comp (f := g) (hg z hz.1.1),
        fun z hz => (hC (g z) ⟨hz.1.2, hz.2⟩).comp (f := g) (hg z hz.1.1), hn,
        fun ν hν => hform (π ν) hν.2, ?_, ?_⟩
      · exact (hg (μ, f1PhaseToContact q) hμ).continuousAt.tendsto.eventually hL
      · exact (hg (μ, Φ (π μ) (f1PhaseToContact q)) hμ).continuousAt.tendsto.eventually hR
    · intro l
      have hy := H.transport Ω S U H.paramOpen Subset.rfl H.srcOpen H.srcConic Subset.rfl
        H.tgtOpen H.tgtConic Subset.rfl H.maps 0 (fun _ => f1ZCoordY l)
        (pull912_f4_coordY H.paramOpen H.srcOpen H.srcConic l)
      exact pull912_symbol π Δ Ω U 0 (fun p => A p (f1ZCoordY l)) hΔ hπ hm hy

end ProjectiveTwistorEinsteinGerms.Cards
end
