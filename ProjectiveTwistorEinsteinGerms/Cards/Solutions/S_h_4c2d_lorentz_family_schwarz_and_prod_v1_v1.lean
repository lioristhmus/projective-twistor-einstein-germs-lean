module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### Part 1: Antilinear Involutions, Derivatives, and Schwarz Reflection -/

private def s33b2a0_swapA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
private def s33b2a0_swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
private def s33b2a0_conjQ (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]
private def s33b2a0_conjNoSwapPt (qt : H3ModPt) : H3ModPt := (![star (qt.1 0), star (qt.1 1)], star qt.2)
private def s33b2a0_conjNoSwapForm (f : H3ModForm) : H3ModForm :=
  fun r q t => star (f r ![star (q 0), star (q 1)] (star t))
private def s33b2a0_conjSwapPt (qt : H3ModPt) : H3ModPt := (s33b2a0_conjQ qt.1, star qt.2)
private def s33b2a0_swapConjPhase (q : F1PhasePt) : F1PhasePt :=
  (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])

private lemma s33b2a0_swapA_det : s33b2a0_swapA.det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp [s33b2a0_swapA]

private lemma s33b2a0_swapM_mul : s33b2a0_swapM * s33b2a0_swapM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a0_swapM, Matrix.mul_apply, Fin.sum_univ_three]

private lemma s33b2a0_swapM_inv : s33b2a0_swapM⁻¹ = s33b2a0_swapM :=
  Matrix.inv_eq_right_inv s33b2a0_swapM_mul

private lemma s33b2a0_swapM_trans : s33b2a0_swapM.transpose = s33b2a0_swapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a0_swapM]

private lemma s33b2a0_swapM_block :
    (Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, s33b2a0_swapA 0 0, s33b2a0_swapA 0 1],
      ![0, s33b2a0_swapA 1 0, s33b2a0_swapA 1 1]]) = s33b2a0_swapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a0_swapA, s33b2a0_swapM]

private lemma s33b2a0_swapPhase_apply (q : F1PhasePt) :
    h4LinearBasePhase s33b2a0_swapM q = (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) := by
  rw [h4LinearBasePhase, s33b2a0_swapM_inv, s33b2a0_swapM_trans]
  refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;>
    simp [s33b2a0_swapM, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

private lemma s33b2a0_swapConjOp_apply (P : F1ZSym) (d : ℤ) (y p : Fin 3 → ℂ) :
    h4LinearBaseOp s33b2a0_swapM (f1ZConj P) d y p =
      star (P d (s33b2a0_swapConjPhase (y, p)).1 (s33b2a0_swapConjPhase (y, p)).2) := by
  have h1 : conjVec (s33b2a0_swapM.mulVec y) = (s33b2a0_swapConjPhase (y, p)).1 := by
    funext k; fin_cases k <;>
      simp [s33b2a0_swapConjPhase, s33b2a0_swapM, conjVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : conjVec (s33b2a0_swapM⁻¹.transpose.mulVec p) = (s33b2a0_swapConjPhase (y, p)).2 := by
    rw [s33b2a0_swapM_inv, s33b2a0_swapM_trans]
    funext k; fin_cases k <;>
      simp [s33b2a0_swapConjPhase, s33b2a0_swapM, conjVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [h4LinearBaseOp, f1ZConj, h1, h2]

private lemma s33b2a0_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma s33b2a0_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s33b2a0_conjVec_invol p.1) (star_star p.2)

private lemma s33b2a0_conjParam_lin {k : ℕ} :
    (∀ x y : H1PassiveParameterV1 k, h4ConjParamV1 (x + y) = h4ConjParamV1 x + h4ConjParamV1 y) ∧
    (∀ (c : ℂ) (x : H1PassiveParameterV1 k), h4ConjParamV1 (c • x) = star c • h4ConjParamV1 x) ∧
    (∀ x : H1PassiveParameterV1 k, ‖h4ConjParamV1 x‖ = ‖x‖) ∧
    Continuous (h4ConjParamV1 (k := k)) :=
  ⟨fun _ _ => Prod.ext (funext fun _ => by simp [h4ConjParamV1, conjVec]) (star_add _ _),
   fun _ _ => Prod.ext (funext fun _ => by simp [h4ConjParamV1, conjVec, Pi.smul_apply, smul_eq_mul])
     (by simp [h4ConjParamV1, smul_eq_mul]),
   fun _ => by simp [h4ConjParamV1, Prod.norm_def, Pi.norm_def, conjVec],
   (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
     (Complex.continuous_conj.comp continuous_snd)⟩

private lemma s33b2a0_conjPhase_lin :
    (∀ x y : F1PhasePt, g5ConjPhasePt (x + y) = g5ConjPhasePt x + g5ConjPhasePt y) ∧
    (∀ (c : ℂ) (x : F1PhasePt), g5ConjPhasePt (c • x) = star c • g5ConjPhasePt x) ∧
    (∀ x : F1PhasePt, ‖g5ConjPhasePt x‖ = ‖x‖) ∧
    Continuous g5ConjPhasePt :=
  ⟨fun _ _ => Prod.ext (funext fun _ => by simp [g5ConjPhasePt, conjVec])
     (funext fun _ => by simp [g5ConjPhasePt, conjVec]),
   fun _ _ => Prod.ext (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
     (funext fun _ => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul]),
   fun _ => by simp [g5ConjPhasePt, Prod.norm_def, Pi.norm_def, conjVec],
   (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
     (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd))⟩

private lemma s33b2a0_swapConjPhase_lin :
    (∀ x y : F1PhasePt, s33b2a0_swapConjPhase (x + y) = s33b2a0_swapConjPhase x + s33b2a0_swapConjPhase y) ∧
    (∀ (c : ℂ) (x : F1PhasePt), s33b2a0_swapConjPhase (c • x) = star c • s33b2a0_swapConjPhase x) ∧
    (∀ x : F1PhasePt, ‖s33b2a0_swapConjPhase x‖ = ‖x‖) ∧
    Continuous s33b2a0_swapConjPhase :=
  ⟨fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> simp [s33b2a0_swapConjPhase])
     (funext fun i => by fin_cases i <;> simp [s33b2a0_swapConjPhase]),
   fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> simp [s33b2a0_swapConjPhase, Pi.smul_apply, smul_eq_mul])
     (funext fun i => by fin_cases i <;> simp [s33b2a0_swapConjPhase, Pi.smul_apply, smul_eq_mul]),
   fun x => by
     have h3 : ∀ v : Fin 3 → ℂ, ‖(![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ)‖ = ‖v‖ := fun v =>
       le_antisymm
         ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => by
           fin_cases i <;> simp [norm_le_pi_norm])
         ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
           fin_cases i
           · simpa using norm_le_pi_norm (![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ) 0
           · simpa using norm_le_pi_norm (![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ) 2
           · simpa using norm_le_pi_norm (![star (v 0), star (v 2), star (v 1)] : Fin 3 → ℂ) 1)
     change max ‖(![star (x.1 0), star (x.1 2), star (x.1 1)] : Fin 3 → ℂ)‖
       ‖(![star (x.2 0), star (x.2 2), star (x.2 1)] : Fin 3 → ℂ)‖ = max ‖x.1‖ ‖x.2‖
     rw [h3 x.1, h3 x.2],
   (continuous_pi fun i : Fin 3 => by
     fin_cases i <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_fst)).prodMk
     (continuous_pi fun i : Fin 3 => by
       fin_cases i <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd))⟩

private lemma s33b2a0_conjSwapPt_lin :
    (∀ x y : H3ModPt, s33b2a0_conjSwapPt (x + y) = s33b2a0_conjSwapPt x + s33b2a0_conjSwapPt y) ∧
    (∀ (c : ℂ) (x : H3ModPt), s33b2a0_conjSwapPt (c • x) = star c • s33b2a0_conjSwapPt x) ∧
    (∀ x : H3ModPt, ‖s33b2a0_conjSwapPt x‖ = ‖x‖) ∧
    Continuous s33b2a0_conjSwapPt :=
  ⟨fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> simp [s33b2a0_conjSwapPt, s33b2a0_conjQ]) (star_add _ _),
   fun _ _ => Prod.ext (funext fun i => by
     fin_cases i <;> simp [s33b2a0_conjSwapPt, s33b2a0_conjQ, Pi.smul_apply, smul_eq_mul])
     (by simp [s33b2a0_conjSwapPt, smul_eq_mul]),
   fun x => by
     have h2 : ‖s33b2a0_conjQ x.1‖ = ‖x.1‖ :=
       le_antisymm
         ((pi_norm_le_iff_of_nonneg (norm_nonneg x.1)).mpr fun i => by
           fin_cases i <;> simp [s33b2a0_conjQ, norm_le_pi_norm])
         ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
           fin_cases i
           · simpa [s33b2a0_conjQ] using norm_le_pi_norm (s33b2a0_conjQ x.1) 1
           · simpa [s33b2a0_conjQ] using norm_le_pi_norm (s33b2a0_conjQ x.1) 0)
     simp [s33b2a0_conjSwapPt, Prod.norm_def, h2],
   (continuous_pi fun i : Fin 2 => by
     fin_cases i <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_fst)).prodMk
     (Complex.continuous_conj.comp continuous_snd)⟩

private lemma s33b2a0_antilin_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y)
    (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x) (hA_norm : ∀ x, ‖A x‖ = ‖x‖)
    (B : F → F) (hB_add : ∀ x y, B (x + y) = B x + B y)
    (hB_sm : ∀ (c : ℂ) x, B (c • x) = star c • B x) (hB_norm : ∀ x, ‖B x‖ = ‖x‖)
    {f : E → F} {x : E} (hf : DifferentiableAt ℂ f (A x)) :
    ∃ L : E →L[ℂ] F, (∀ v, L v = B (fderiv ℂ f (A x) (A v))) ∧
      HasFDerivAt (fun z => B (f (A z))) L x := by
  have hB_sub : ∀ u v, B (u - v) = B u - B v := fun u v => by
    rw [sub_eq_add_neg, hB_add, ← neg_one_smul ℂ v, hB_sm]; simp [sub_eq_add_neg]
  let Llin : E →ₗ[ℂ] F :=
    { toFun := fun v => B (fderiv ℂ f (A x) (A v))
      map_add' := fun u v => by rw [hA_add, map_add, hB_add]
      map_smul' := fun c v => by rw [hA_sm, map_smul, hB_sm, star_star]; rfl }
  let L : E →L[ℂ] F := Llin.mkContinuous ‖fderiv ℂ f (A x)‖ fun v => by
    change ‖B (fderiv ℂ f (A x) (A v))‖ ≤ _
    rw [hB_norm]; simpa [hA_norm] using (fderiv ℂ f (A x)).le_opNorm (A v)
  refine ⟨L, fun _ => rfl, hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt)) hc)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  have heq : B (f (A (x + y))) - B (f (A x)) - L y =
      B (f (A x + A y) - f (A x) - fderiv ℂ f (A x) (A y)) := by
    rw [hB_sub, hB_sub, hA_add]; rfl
  rw [heq, hB_norm]
  simpa [hA_norm] using hball (by simpa [dist_zero_right, hA_norm] using hy : dist (A y) 0 < δ)

private lemma s33b2a0_antilin_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y)
    (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x) (hA_norm : ∀ x, ‖A x‖ = ‖x‖)
    (B : F → F) (hB_add : ∀ x y, B (x + y) = B x + B y)
    (hB_sm : ∀ (c : ℂ) x, B (c • x) = star c • B x) (hB_norm : ∀ x, ‖B x‖ = ‖x‖)
    {f : E → F} {x : E} (hf : DifferentiableAt ℂ f (A x)) (v : E) :
    fderiv ℂ (fun z => B (f (A z))) x v = B (fderiv ℂ f (A x) (A v)) := by
  obtain ⟨L, hL, hfd⟩ := s33b2a0_antilin_hasFDerivAt A hA_add hA_sm hA_norm B hB_add hB_sm hB_norm hf
  rw [hfd.fderiv, hL]

private lemma s33b2a0_schwarz_an_C (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y)
    (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x) (hA_norm : ∀ x, ‖A x‖ = ‖x‖)
    (hA_cont : Continuous A) {U : Set E} (hUo : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z => star (f (A z))) (A ⁻¹' U) :=
  hC2a.1.1 E (A ⁻¹' U) (fun z => star (f (A z))) (hUo.preimage hA_cont) fun x hx =>
    let ⟨_, _, hfd⟩ := s33b2a0_antilin_hasFDerivAt A hA_add hA_sm hA_norm star star_add
      (fun _ _ => by simp [smul_eq_mul, star_mul']) norm_star (hf (A x) hx).differentiableAt
    hfd.differentiableAt.differentiableWithinAt

private lemma s33b2a0_dirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hOU : IsOpen U) (v : E) :
    ∀ (k : ℕ) {f g : E → ℂ}, Set.EqOn f g U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) ((fun h z => fderiv ℂ h z v)^[k] g) U
  | 0, _, _, h => h
  | k + 1, _, _, h => fun z hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun L : E →L[ℂ] ℂ => L v)
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOU.mem_nhds hz)
          (s33b2a0_dirD_iter_congr hOU v k h)))

private lemma s33b2a0_dirD_iter_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (v : E) :
    ∀ (k : ℕ) {f : E → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] f) U
  | 0, _, hf => hf
  | k + 1, _, hf => by
      rw [Function.iterate_succ']
      exact fun z hz => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
        (s33b2a0_dirD_iter_ana v k hf z hz).fderiv

private lemma s33b2a0_antilin_dirD_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → E) (hA_add : ∀ x y, A (x + y) = A x + A y)
    (hA_sm : ∀ (c : ℂ) x, A (c • x) = star c • A x) (hA_norm : ∀ x, ‖A x‖ = ‖x‖)
    {U V : Set E} (hOU : IsOpen U) (hMap : Set.MapsTo A U V) (v : E) :
    ∀ (k : ℕ) {f : E → ℂ}, AnalyticOnNhd ℂ f V →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (f (A z))))
        (fun z => star (((fun h z => fderiv ℂ h z (A v))^[k] f) (A z))) U
  | 0, _, _ => fun _ _ => rfl
  | k + 1, _, hf => fun z hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (congrArg (fun L : E →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (hOU.mem_nhds hz)
          (s33b2a0_antilin_dirD_iter A hA_add hA_sm hA_norm hOU hMap v k hf)))).trans
        (s33b2a0_antilin_fderiv A hA_add hA_sm hA_norm star star_add
          (fun _ _ => by simp [smul_eq_mul, star_mul']) norm_star
          (s33b2a0_dirD_iter_ana (A v) k hf (A z) (hMap hz)).differentiableAt v)

/-! ### Part 2: Schwarz Reflection for `f4FamilyIsAnalytic` & `h4JointModuleFamilyV1` -/

private lemma s33b2a0_schwarz_f4 (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {k : ℕ} (d : ℤ) (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
    (A : H1PassiveParameterV1 k → F1ZSym)
    (hΩo : IsOpen Ω) (hA : f4FamilyIsAnalytic d (h4ConjParamV1 ⁻¹' Ω) U A) :
    f4FamilyIsAnalytic d Ω (f1ConjPhaseSet U)
      (fun p : H1PassiveParameterV1 k => f1ZConj (A (h4ConjParamV1 p))) := by
  have hP := s33b2a0_conjParam_lin (k := k)
  have hQ := s33b2a0_conjPhase_lin
  have hUo : IsOpen (f1ConjPhaseSet U) := hA.1.2.1.preimage hQ.2.2.2
  have hUc : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
    have hEq : conjVec (c • q.2) = star c • conjVec q.2 := funext fun j => by
      simp [conjVec, Pi.smul_apply, smul_eq_mul]
    simpa [f1ConjPhaseSet, hEq] using hA.1.2.2.1 _ hq (star c) (star_ne_zero.mpr hc)
  refine ⟨⟨hΩo, hUo, hUc, fun p hp m hm q hq => by
      simp [f1ZConj, hA.1.2.2.2.1 (h4ConjParamV1 p) (by simpa [s33b2a0_conjParam_invol] using hp) m hm _ hq],
    fun r => ⟨?_, fun p hp q hq c hc => by
      have hEq : conjVec (c • q.2) = star c • conjVec q.2 := funext fun j => by
        simp [conjVec, Pi.smul_apply, smul_eq_mul]
      have hH := (hA.1.2.2.2.2 r).2 (h4ConjParamV1 p) (by simpa [s33b2a0_conjParam_invol] using hp)
        (g5ConjPhasePt q) hq (star c) (star_ne_zero.mpr hc)
      simpa [f1ZPiece, f1ZConj, g5ConjPhasePt, hEq, star_mul', star_zpow₀] using congrArg star hH⟩⟩, ?_⟩
  · let Φ : H1PassiveParameterV1 k × F1PhasePt → H1PassiveParameterV1 k × F1PhasePt :=
      fun x => (h4ConjParamV1 x.1, g5ConjPhasePt x.2)
    have hPre : Φ ⁻¹' ((h4ConjParamV1 ⁻¹' Ω) ×ˢ U) = Ω ×ˢ f1ConjPhaseSet U := by
      ext ⟨p, q⟩; simp [Φ, f1ConjPhaseSet, g5ConjPhasePt, s33b2a0_conjParam_invol]
    have hAn := s33b2a0_schwarz_an_C hC2a Φ
      (fun x y => Prod.ext (hP.1 x.1 y.1) (hQ.1 x.2 y.2))
      (fun c x => Prod.ext (hP.2.1 c x.1) (hQ.2.1 c x.2))
      (fun x => by simp [Φ, Prod.norm_def, hP.2.2.1, hQ.2.2.1])
      ((hP.2.2.2.comp continuous_fst).prodMk (hQ.2.2.2.comp continuous_snd))
      (hA.1.1.prod hA.1.2.1) (hA.1.2.2.2.2 r).1
    rwa [hPre] at hAn
  · intro S K hS hSΩ hK hKU
    obtain ⟨M, C, hM, hC, hG⟩ := hA.2 (h4ConjParamV1 '' S) (g5ConjPhasePt '' K)
      (hS.image hP.2.2.2) (Set.image_subset_iff.mpr fun p hp => by
        simpa [s33b2a0_conjParam_invol] using hSΩ hp)
      (hK.image hQ.2.2.2) (Set.image_subset_iff.mpr fun q hq => hKU hq)
    refine ⟨M, C, hM, hC, fun p hp => ⟨hM, hC, fun r q hq => ?_⟩⟩
    simpa [f1ToDrop, f1ZConj, g5ConjPhasePt] using
      (hG (h4ConjParamV1 p) ⟨p, hp, rfl⟩).2.2 r (g5ConjPhasePt q) ⟨q, hq, rfl⟩

private lemma s33b2a0_schwarz_swap_f4 (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {k : ℕ} (d : ℤ) (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
    (A : H1PassiveParameterV1 k → F1ZSym)
    (hΩo : IsOpen Ω) (hA : f4FamilyIsAnalytic d (h4ConjParamV1 ⁻¹' Ω) U A) :
    f4FamilyIsAnalytic d Ω (s33b2a0_swapConjPhase ⁻¹' U)
      (fun p : H1PassiveParameterV1 k => h4LinearBaseOp s33b2a0_swapM (f1ZConj (A (h4ConjParamV1 p)))) := by
  have hP := s33b2a0_conjParam_lin (k := k)
  have hQ := s33b2a0_swapConjPhase_lin
  have hUo : IsOpen (s33b2a0_swapConjPhase ⁻¹' U) := hA.1.2.1.preimage hQ.2.2.2
  have hUc : f1IsConic (s33b2a0_swapConjPhase ⁻¹' U) := fun q hq c hc => by
    have hEq : s33b2a0_swapConjPhase (q.1, c • q.2) =
        ((s33b2a0_swapConjPhase q).1, star c • (s33b2a0_swapConjPhase q).2) :=
      Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a0_swapConjPhase, Pi.smul_apply, smul_eq_mul])
    simpa [Set.mem_preimage, hEq] using hA.1.2.2.1 _ hq (star c) (star_ne_zero.mpr hc)
  refine ⟨⟨hΩo, hUo, hUc, fun p hp m hm q hq => by
      dsimp only; rw [s33b2a0_swapConjOp_apply]
      simp [hA.1.2.2.2.1 (h4ConjParamV1 p) (by simpa [s33b2a0_conjParam_invol] using hp) m hm _ hq],
    fun r => ⟨?_, fun p hp q hq c hc => by
      change h4LinearBaseOp s33b2a0_swapM (f1ZConj (A (h4ConjParamV1 p))) (d - r) q.1 (c • q.2) =
        c ^ (d - r) * h4LinearBaseOp s33b2a0_swapM (f1ZConj (A (h4ConjParamV1 p))) (d - r) q.1 q.2
      rw [s33b2a0_swapConjOp_apply, s33b2a0_swapConjOp_apply]
      have hEq : s33b2a0_swapConjPhase (q.1, c • q.2) =
          ((s33b2a0_swapConjPhase q).1, star c • (s33b2a0_swapConjPhase q).2) :=
        Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a0_swapConjPhase, Pi.smul_apply, smul_eq_mul])
      have hH := (hA.1.2.2.2.2 r).2 (h4ConjParamV1 p) (by simpa [s33b2a0_conjParam_invol] using hp)
        (s33b2a0_swapConjPhase q) hq (star c) (star_ne_zero.mpr hc)
      simpa [f1ZPiece, hEq, star_mul', star_zpow₀] using congrArg star hH⟩⟩, ?_⟩
  · let Φ : H1PassiveParameterV1 k × F1PhasePt → H1PassiveParameterV1 k × F1PhasePt :=
      fun x => (h4ConjParamV1 x.1, s33b2a0_swapConjPhase x.2)
    have hPre : Φ ⁻¹' ((h4ConjParamV1 ⁻¹' Ω) ×ˢ U) = Ω ×ˢ (s33b2a0_swapConjPhase ⁻¹' U) := by
      ext ⟨p, q⟩; simp [Φ, s33b2a0_conjParam_invol]
    have hAn := s33b2a0_schwarz_an_C hC2a Φ
      (fun x y => Prod.ext (hP.1 x.1 y.1) (hQ.1 x.2 y.2))
      (fun c x => Prod.ext (hP.2.1 c x.1) (hQ.2.1 c x.2))
      (fun x => by simp [Φ, Prod.norm_def, hP.2.2.1, hQ.2.2.1])
      ((hP.2.2.2.comp continuous_fst).prodMk (hQ.2.2.2.comp continuous_snd))
      (hA.1.1.prod hA.1.2.1) (hA.1.2.2.2.2 r).1
    rw [hPre] at hAn
    have hFn : (fun x : H1PassiveParameterV1 k × F1PhasePt =>
        h4LinearBaseOp s33b2a0_swapM (f1ZConj (A (h4ConjParamV1 x.1))) (d - r) x.2.1 x.2.2) =
        fun x => star (A (Φ x).1 (d - r) (Φ x).2.1 (Φ x).2.2) :=
      funext fun x => s33b2a0_swapConjOp_apply _ _ _ _
    rwa [hFn]
  · intro S K hS hSΩ hK hKU
    obtain ⟨M, C, hM, hC, hG⟩ := hA.2 (h4ConjParamV1 '' S) (s33b2a0_swapConjPhase '' K)
      (hS.image hP.2.2.2) (Set.image_subset_iff.mpr fun p hp => by
        simpa [s33b2a0_conjParam_invol] using hSΩ hp)
      (hK.image hQ.2.2.2) (Set.image_subset_iff.mpr fun q hq => hKU hq)
    refine ⟨M, C, hM, hC, fun p hp => ⟨hM, hC, fun r q hq => ?_⟩⟩
    change ‖h4LinearBaseOp s33b2a0_swapM (f1ZConj (A (h4ConjParamV1 p))) (d - r) q.1 q.2‖ ≤ _
    rw [s33b2a0_swapConjOp_apply, norm_star]
    exact (hG (h4ConjParamV1 p) ⟨p, hp, rfl⟩).2.2 r (s33b2a0_swapConjPhase q) ⟨q, hq, rfl⟩

private lemma s33b2a0_schwarz_mod (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hTr : T_h_4c2d_real_structure_transport_v1)
    {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (V : Set H3ModQ) (d : ℤ)
    (w : H1PassiveParameterV1 k → OpModSec)
    (hΩo : IsOpen Ω) (hVo : IsOpen V)
    (hw : h4JointModuleFamilyV1 (h4ConjParamV1 ⁻¹' Ω) V d w) :
    h4JointModuleFamilyV1 Ω {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ V} d
      (fun p : H1PassiveParameterV1 k => opModSecConj (w (h4ConjParamV1 p))) := by
  let Vbar : Set H3ModQ := {q : H3ModQ | s33b2a0_conjQ q ∈ V}
  have hP := s33b2a0_conjParam_lin (k := k)
  have hM := s33b2a0_conjSwapPt_lin
  have hConeEq : h3ConeDom Vbar = s33b2a0_conjSwapPt ⁻¹' h3ConeDom V := by
    ext ⟨q, t⟩; simp [h3ConeDom, Vbar, s33b2a0_conjSwapPt]
  have hFormEq : ∀ (p : H1PassiveParameterV1 k) (r : ℕ) (qt : H3ModPt),
      opModToH3Form d (opModSecConj (w (h4ConjParamV1 p))) r qt.1 qt.2 =
        star (opModToH3Form d (w (h4ConjParamV1 p)) r (s33b2a0_conjSwapPt qt).1 (s33b2a0_conjSwapPt qt).2) := by
    intro p r ⟨q, t⟩
    simp [opModToH3Form, opModSecConj, conjAngular, s33b2a0_conjSwapPt, s33b2a0_conjQ]
  refine ⟨fun p hp => ?_, fun r => ?_, fun K W hK hKΩ hW hWV => ?_⟩
  · have hEqDom : opConjModDom (h1SymbolCone V) = h1SymbolCone Vbar := by
      ext ⟨q, t⟩; simp [opConjModDom, h1SymbolCone, Vbar, conjAngular, s33b2a0_conjQ]
    change opModIsAnalytic d (h1SymbolCone Vbar) (opModSecConj (w (h4ConjParamV1 p)))
    rw [← hEqDom]
    exact hTr.1.2.2.1 d (h1SymbolCone V) _ (hw.1 (h4ConjParamV1 p) (by simpa [s33b2a0_conjParam_invol] using hp))
  · let Φ : H1PassiveParameterV1 k × H3ModPt → H1PassiveParameterV1 k × H3ModPt :=
      fun x => (h4ConjParamV1 x.1, s33b2a0_conjSwapPt x.2)
    have hPre : Φ ⁻¹' ((h4ConjParamV1 ⁻¹' Ω) ×ˢ h3ConeDom V) = Ω ×ˢ h3ConeDom Vbar := by
      ext ⟨p, qt⟩; simp [Φ, hConeEq, s33b2a0_conjParam_invol]
    have hOpenV : IsOpen (h3ConeDom V) := (hVo.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
    have hAn := s33b2a0_schwarz_an_C hC2a Φ
      (fun x y => Prod.ext (hP.1 x.1 y.1) (hM.1 x.2 y.2))
      (fun c x => Prod.ext (hP.2.1 c x.1) (hM.2.1 c x.2))
      (fun x => by simp [Φ, Prod.norm_def, hP.2.2.1, hM.2.2.1])
      ((hP.2.2.2.comp continuous_fst).prodMk (hM.2.2.2.comp continuous_snd))
      ((hΩo.preimage hP.2.2.2).prod hOpenV) (hw.2.1 r)
    rw [hPre] at hAn
    have hFn : (fun x : H1PassiveParameterV1 k × H3ModPt =>
        opModToH3Form d (opModSecConj (w (h4ConjParamV1 x.1))) r x.2.1 x.2.2) =
        fun x => star (opModToH3Form d (w (Φ x).1) r (Φ x).2.1 (Φ x).2.2) :=
      funext fun x => hFormEq x.1 r x.2
    rwa [hFn]
  · obtain ⟨M, A, hM0, hA0, hG⟩ := hw.2.2 (h4ConjParamV1 '' K) (s33b2a0_conjSwapPt '' W)
      (hK.image hP.2.2.2) (Set.image_subset_iff.mpr fun p hp => by
        simpa [s33b2a0_conjParam_invol] using hKΩ hp)
      (hW.image hM.2.2.2) (Set.image_subset_iff.mpr fun qt hqt => by
        have hqt' : qt ∈ h3ConeDom Vbar := hWV hqt
        rwa [hConeEq] at hqt')
    refine ⟨M, A, hM0, hA0, fun p hp => ⟨hM0, hA0, fun r qt hqt => ?_⟩⟩
    change ‖opModToH3Form d (opModSecConj (w (h4ConjParamV1 p))) r qt.1 qt.2‖ ≤ _
    rw [hFormEq, norm_star]
    exact (hG (h4ConjParamV1 p) ⟨p, hp, rfl⟩).2.2 r (s33b2a0_conjSwapPt qt) ⟨qt, hqt, rfl⟩

/-! ### Part 3: Pointwise `opStdModAct` Conjugation Identity -/

private lemma s33b2a0_tube_open {V : Set H3ModQ} {r1 r2 : ℝ} (hVo : IsOpen V) :
    IsOpen (h3Tube V r1 r2) := by
  have heq : h3Tube V r1 r2 =
      ({q : F1PhasePt | ‖q.1 0‖ < r1} ∩ {q : F1PhasePt | h3BaseQ q ∈ V}) ∩
      {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < r2 ∧ ‖q.2 2 / q.2 0‖ < r2} := by
    ext q; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  have hf1 : Continuous (fun q : F1PhasePt => q.1) := continuous_fst
  have hf2 : Continuous (fun q : F1PhasePt => q.2) := continuous_snd
  exact ((isOpen_lt (continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp hf1)) continuous_const).inter
    (hVo.preimage (continuous_pi fun k : Fin 2 => by
      fin_cases k
      · exact (continuous_apply (1 : Fin 3)).comp hf1
      · exact (continuous_apply (2 : Fin 3)).comp hf1))).inter
    (isOpen_iff_mem_nhds.mpr fun q ⟨hp0, h1', h2'⟩ => by
      have hc1 := (((continuous_apply (1 : Fin 3)).comp hf2).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp hf2).continuousAt hp0).norm
      have hc2 := (((continuous_apply (2 : Fin 3)).comp hf2).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp hf2).continuousAt hp0).norm
      filter_upwards [(isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp hf2)).mem_nhds hp0,
        hc1.eventually (Iio_mem_nhds h1'), hc2.eventually (Iio_mem_nhds h2')] with z hz1 hz2 hz3
      exact ⟨hz1, hz2, hz3⟩)

private lemma s33b2a0_tube_conic {V : Set H3ModQ} {r1 r2 : ℝ} : f1IsConic (h3Tube V r1 r2) :=
  fun _ ⟨hp0, hqV, h0, h1, h2⟩ c hc =>
    ⟨mul_ne_zero hc hp0, hqV, h0,
     by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
     by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩

private lemma s33b2a0_opStdModAct_conj (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) (hTr : T_h_4c2d_real_structure_transport_v1)
    {V : Set H3ModQ} {rZ rTheta : ℝ} (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTheta)
    {m d : ℤ} {P : F1ZSym} {v : OpModSec}
    (hP : f1ZIsAnalytic m (h3Tube V rZ rTheta) P)
    (hv : opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33b2a0_conjQ q ∈ V}) v) :
    opModEqOn (h1SymbolCone {q : H3ModQ | s33b2a0_conjQ q ∈ V})
      (opModSecConj (opStdModAct m d P (opModSecConj v)))
      (opStdModAct m d (h4LinearBaseOp s33b2a0_swapM (f1ZConj P)) v) := by
  let Vbar : Set H3ModQ := {q : H3ModQ | s33b2a0_conjQ q ∈ V}
  let V0 : Set H3ModQ := (fun q : H3ModQ => ![star (q 0), star (q 1)]) ⁻¹' V
  have hV0o : IsOpen V0 := hVo.preimage (continuous_pi fun k => by
    fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _))
  have hVbo : IsOpen Vbar := hVo.preimage (continuous_pi fun k => by
    fin_cases k <;> exact Complex.continuous_conj.comp (continuous_apply _))
  have hTubeV0_open : IsOpen (h3Tube V0 rZ rTheta) := s33b2a0_tube_open hV0o
  have hMapTube : Set.MapsTo g5ConjPhasePt (h3Tube V0 rZ rTheta) (h3Tube V rZ rTheta) :=
    fun q ⟨hp0, hV, h0, h1, h2⟩ =>
      ⟨by simpa [g5ConjPhasePt, conjVec] using hp0,
       by change (![star (q.1 1), star (q.1 2)] : H3ModQ) ∈ V; simpa [V0, h3BaseQ, g1BaseQ] using hV,
       by simpa [g5ConjPhasePt, conjVec] using h0,
       by simpa [g5ConjPhasePt, conjVec, star_div₀] using h1,
       by simpa [g5ConjPhasePt, conjVec, star_div₀] using h2⟩
  have hConeV0_open : IsOpen (h3ConeDom V0) := (hV0o.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hMapCone : Set.MapsTo s33b2a0_conjNoSwapPt (h3ConeDom V0) (h3ConeDom V) :=
    fun _ ⟨hq, ht⟩ => ⟨hq, star_ne_zero.mpr ht⟩
  have hA_ph := s33b2a0_conjPhase_lin
  have hA_m : (∀ x y : H3ModPt, s33b2a0_conjNoSwapPt (x + y) = s33b2a0_conjNoSwapPt x + s33b2a0_conjNoSwapPt y) ∧
      (∀ (c : ℂ) (x : H3ModPt), s33b2a0_conjNoSwapPt (c • x) = star c • s33b2a0_conjNoSwapPt x) ∧
      (∀ x : H3ModPt, ‖s33b2a0_conjNoSwapPt x‖ = ‖x‖) :=
    ⟨fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> simp [s33b2a0_conjNoSwapPt]) (star_add _ _),
     fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> simp [s33b2a0_conjNoSwapPt, Pi.smul_apply, smul_eq_mul])
       (by simp [s33b2a0_conjNoSwapPt, smul_eq_mul]),
     fun _ => by simp [s33b2a0_conjNoSwapPt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]⟩
  have hConjNoSwap : ∀ (f : H3ModForm), h3ModIsAnalytic d (h3ConeDom V) f →
      h3ModEqOn (h3ConeDom V0) (s33b2a0_conjNoSwapForm (h3Act m P f))
        (h3Act m (f1ZConj P) (s33b2a0_conjNoSwapForm f)) := by
    intro f hf
    have hWeylCongr : ∀ (k : ℕ) {g1 g2 : H3ModPt → ℂ}, Set.EqOn g1 g2 (h3ConeDom V0) →
        Set.EqOn (g1WeylZ^[k] g1) (g1WeylZ^[k] g2) (h3ConeDom V0) := fun k => by
      induction k with
      | zero => intro _ _ h; exact h
      | succ k ih =>
          intro g1 g2 h qt hqt; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hfd := congrArg (fun L : H3ModPt →L[ℂ] ℂ => L (0, 1))
            (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hConeV0_open.mem_nhds hqt) (ih h)))
          change -(fderiv ℂ (g1WeylZ^[k] g1) qt (0, 1)) + 1 / (2 * qt.2) * (g1WeylZ^[k] g1 qt) = _
          rw [hfd, ih h hqt]; rfl
    have hWeylAna : ∀ (k : ℕ) {g : H3ModPt → ℂ}, AnalyticOnNhd ℂ g (h3ConeDom V) →
        AnalyticOnNhd ℂ (g1WeylZ^[k] g) (h3ConeDom V) := fun k => by
      induction k with
      | zero => intro _ hg; exact hg
      | succ k ih =>
          intro g hg; rw [Function.iterate_succ']
          exact fun qt hqt => (((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : H3ModPt)).analyticAt _).comp
            (ih hg qt hqt).fderiv).neg.add ((analyticAt_const.div (analyticAt_const.mul analyticAt_snd)
              (mul_ne_zero (by norm_num) hqt.2)).mul (ih hg qt hqt))
    have hWeylConj : ∀ (k : ℕ) {g : H3ModPt → ℂ}, AnalyticOnNhd ℂ g (h3ConeDom V) →
        Set.EqOn (g1WeylZ^[k] (fun z => star (g (s33b2a0_conjNoSwapPt z))))
          (fun z => star ((g1WeylZ^[k] g) (s33b2a0_conjNoSwapPt z))) (h3ConeDom V0) := fun k => by
      induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ih =>
          intro g hg qt hqt; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hvt : s33b2a0_conjNoSwapPt (0, 1) = (0, 1) := by
            apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [s33b2a0_conjNoSwapPt]
          have hdt := s33b2a0_antilin_fderiv s33b2a0_conjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2 star star_add
            (fun _ _ => by simp [smul_eq_mul, star_mul']) norm_star
            (hWeylAna k hg (s33b2a0_conjNoSwapPt qt) (hMapCone hqt)).differentiableAt (0, 1)
          rw [hvt] at hdt
          exact (hWeylCongr 1 (ih hg) hqt).trans (by
            change -(fderiv ℂ _ qt (0, 1)) + 1 / (2 * qt.2) * star _ =
              star (-(fderiv ℂ _ _ (0, 1)) + 1 / (2 * (s33b2a0_conjNoSwapPt qt).2) * _)
            rw [hdt]; simp [s33b2a0_conjNoSwapPt])
    have hIterQConj : ∀ (b0 b1 : ℕ) {g : H3ModPt → ℂ}, AnalyticOnNhd ℂ g (h3ConeDom V) →
        Set.EqOn (g1ModIterQ ![b0, b1] (fun z => star (g (s33b2a0_conjNoSwapPt z))))
          (fun z => star (g1ModIterQ ![b0, b1] g (s33b2a0_conjNoSwapPt z))) (h3ConeDom V0) := fun b0 b1 g hg qt hqt => by
      have hv0 : s33b2a0_conjNoSwapPt (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by
        apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [s33b2a0_conjNoSwapPt]
      have hv1 : s33b2a0_conjNoSwapPt (Pi.single 1 1, 0) = (Pi.single 1 1, 0) := by
        apply Prod.ext <;> [funext i; skip] <;> (try fin_cases i) <;> simp [s33b2a0_conjNoSwapPt]
      unfold g1ModIterQ; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := s33b2a0_antilin_dirD_iter s33b2a0_conjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2
        hConeV0_open hMapCone (Pi.single 0 1, 0) b0 hg
      rw [hv0] at h0
      have h1b := s33b2a0_antilin_dirD_iter s33b2a0_conjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2
        hConeV0_open hMapCone (Pi.single 1 1, 0) b1 (s33b2a0_dirD_iter_ana (Pi.single 0 1, 0) b0 hg) hqt
      rw [hv1] at h1b
      exact (s33b2a0_dirD_iter_congr hConeV0_open (Pi.single 1 1, 0) b1 h0 hqt).trans h1b
    have hTayConj : ∀ (l h b0 b1 : ℕ) (q : H3ModQ), q ∈ V0 →
        g1SymTaylorCoeff m (f1ZConj P) l h ![b0, b1] q =
          star (g1SymTaylorCoeff m P l h ![b0, b1] ![star (q 0), star (q 1)]) := fun l h b0 b1 q hq => by
      have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ h3Tube V0 rZ rTheta :=
        ⟨one_ne_zero, by have heq : (![q 0, q 1] : H3ModQ) = q := by funext k; fin_cases k <;> rfl
                         simpa [h3BaseQ, heq] using hq, by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
      have hP_f := (hP.2.2.2.1 l).1
      have hvc0 : g5ConjPhasePt (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by
        apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
      have hvc1 : g5ConjPhasePt (0, Pi.single 1 1) = (0, Pi.single 1 1) := by
        apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
      have hvc2 : g5ConjPhasePt (0, Pi.single 2 1) = (0, Pi.single 2 1) := by
        apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
      have hc1 := s33b2a0_antilin_dirD_iter g5ConjPhasePt hA_ph.1 hA_ph.2.1 hA_ph.2.2.1
        hTubeV0_open hMapTube (0, Pi.single 2 1) b1 hP_f
      rw [hvc2] at hc1
      have hc1a := s33b2a0_dirD_iter_ana (0, Pi.single 2 1) b1 hP_f
      have hc2 : Set.EqOn ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
          (fun z => star (((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z)))
          (h3Tube V0 rZ rTheta) := fun z hz =>
        (s33b2a0_dirD_iter_congr hTubeV0_open (0, Pi.single 1 1) b0 hc1 hz).trans (by
          have h' := s33b2a0_antilin_dirD_iter g5ConjPhasePt hA_ph.1 hA_ph.2.1 hA_ph.2.2.1
            hTubeV0_open hMapTube (0, Pi.single 1 1) b0 hc1a hz
          rw [hvc1] at h'; exact h')
      have hc3b : ((f1DY 0)^[h] (fun z => star (((f1DP 1)^[b0] ((f1DP 2)^[b1]
          (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z)))) (![0, q 0, q 1], ![1, 0, 0]) =
          star (((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ))))))
            (![0, star (q 0), star (q 1)], ![1, 0, 0])) := by
        have hpe : g5ConjPhasePt (![0, q 0, q 1], ![1, 0, 0]) = (![0, star (q 0), star (q 1)], ![1, 0, 0]) := by
          apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])
        rw [← hpe]
        have h' := s33b2a0_antilin_dirD_iter g5ConjPhasePt hA_ph.1 hA_ph.2.1 hA_ph.2.2.1
          hTubeV0_open hMapTube (Pi.single 0 1, 0) h (s33b2a0_dirD_iter_ana (0, Pi.single 1 1) b0 hc1a) hpt
        rw [hvc0] at h'; exact h'
      unfold g1SymTaylorCoeff; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_inv₀, star_natCast]
      change _ * ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))))
          (![0, q 0, q 1], ![1, 0, 0]) = _
      have hStep : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))))
          (![0, q 0, q 1], ![1, 0, 0]) =
          star (((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - (l : ℤ))))))
            (![0, star (q 0), star (q 1)], ![1, 0, 0])) :=
        (s33b2a0_dirD_iter_congr hTubeV0_open (Pi.single 0 1, 0) h hc2 hpt).trans hc3b
      rw [hStep]
    intro r qt hqt
    change star (g1Act m P f r (s33b2a0_conjNoSwapPt qt).1 (s33b2a0_conjNoSwapPt qt).2) =
      g1Act m (f1ZConj P) (s33b2a0_conjNoSwapForm f) r qt.1 qt.2
    unfold g1Act; simp only [star_sum]
    refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
    rw [star_mul', show (s33b2a0_conjNoSwapPt qt).1 = ![star (qt.1 0), star (qt.1 1)] from rfl,
      ← hTayConj l h b0 _ qt.1 hqt.1]
    congr 1; set s : ℤ := m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)
    have hf_r0 := (hf.2.2.2.1 r0).1
    have hIn_ana : AnalyticOnNhd ℂ
        (fun x : H3ModPt => x.2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) x) (h3ConeDom V) :=
      fun x hx => (analyticAt_snd.zpow hx.2).mul
        (s33b2a0_dirD_iter_ana (Pi.single 1 1, 0) _ (s33b2a0_dirD_iter_ana (Pi.single 0 1, 0) b0 hf_r0) x hx)
    have hIn_eq : Set.EqOn
        (fun x : H3ModPt => x.2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0]
          (g1ModPiece (s33b2a0_conjNoSwapForm f) r0) x)
        (fun x : H3ModPt => star ((s33b2a0_conjNoSwapPt x).2 ^ s *
          g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) (s33b2a0_conjNoSwapPt x))) (h3ConeDom V0) :=
      fun x hx => by
        dsimp only
        have hIter := hIterQConj b0 (r - r0 - l - h - b0) hf_r0 hx
        change x.2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0]
          (fun z => star (h3ModPiece f r0 (s33b2a0_conjNoSwapPt z))) x =
          star ((s33b2a0_conjNoSwapPt x).2 ^ s * g1ModIterQ ![b0, r - r0 - l - h - b0]
            (h3ModPiece f r0) (s33b2a0_conjNoSwapPt x))
        rw [hIter]; simp [s33b2a0_conjNoSwapPt, star_mul', star_zpow₀]
    exact ((hWeylCongr h hIn_eq hqt).trans (hWeylConj h hIn_ana hqt)).symm
  have hLinear := (hB2a.1.1 s33b2a0_swapA 1 1 s33b2a0_swapA_det one_ne_zero one_ne_zero).2
    V0 Vbar rZ rTheta rZ rTheta hV0o hVbo hrZ hrTh hrZ hrTh
    (fun q hq => by
      have heq : s33b2a0_swapA.mulVec q = ![q 1, q 0] := by
        funext i; fin_cases i <;> simp [s33b2a0_swapA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change s33b2a0_swapA.mulVec q ∈ V0; rw [heq]; simpa [V0, Vbar, s33b2a0_conjQ] using hq)
    (fun q ⟨hp0, hqV, h0, h1, h2⟩ => by
      rw [s33b2a0_swapM_block, s33b2a0_swapPhase_apply]
      exact ⟨hp0, by simpa [V0, Vbar, s33b2a0_conjQ, h3BaseQ] using hqV, h0, h2, h1⟩)
  have hPconj : f1ZIsAnalytic m (h3Tube V0 rZ rTheta) (f1ZConj P) :=
    hB2a.2.2.2.2.2.2.2.2.2.2.1 m _ (h3Tube V0 rZ rTheta) (f1ZConj P) hTubeV0_open s33b2a0_tube_conic
      (fun _ hq => hMapTube hq) (hC2a.2.1.1 m _ P hP)
  have hvC_an : opModIsAnalytic d (h1SymbolCone V) (opModSecConj v) := by
    have heq : opConjModDom (h1SymbolCone Vbar) = h1SymbolCone V := by
      ext ⟨q, t⟩; simp [opConjModDom, h1SymbolCone, Vbar, conjAngular, s33b2a0_conjQ]
    simpa [Vbar, heq] using hTr.1.2.2.1 d (h1SymbolCone Vbar) v hv
  have hvC_h3 : h3ModIsAnalytic d (h3ConeDom V) (opModToH3Form d (opModSecConj v)) := by
    have hset : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
      ext qt; have heq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by funext i; fin_cases i <;> rfl
      show (![qt.1 0, qt.1 1] : H3ModQ) ∈ V ∧ qt.2 ≠ 0 ↔ qt.1 ∈ V ∧ qt.2 ≠ 0; rw [heq]
    rw [← hset]; exact hvC_an.2
  have hvConj_h3 : h3ModIsAnalytic d (h3ConeDom V0) (s33b2a0_conjNoSwapForm (opModToH3Form d (opModSecConj v))) := by
    have hV0cone : h3ConeDom V0 = s33b2a0_conjNoSwapPt ⁻¹' h3ConeDom V := by
      ext qt; simp [h3ConeDom, V0, s33b2a0_conjNoSwapPt]
    have hA_m_cont : Continuous s33b2a0_conjNoSwapPt :=
      (continuous_pi fun k : Fin 2 => by
        fin_cases k
        · exact Complex.continuous_conj.comp ((continuous_apply (0 : Fin 2)).comp continuous_fst)
        · exact Complex.continuous_conj.comp ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk
        (Complex.continuous_conj.comp continuous_snd)
    refine ⟨hConeV0_open, fun _ hqt _ hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun _ hqt => hqt.2,
      fun r => ⟨by rw [hV0cone]
                   exact s33b2a0_schwarz_an_C hC2a s33b2a0_conjNoSwapPt hA_m.1 hA_m.2.1 hA_m.2.2 hA_m_cont
                     hvC_h3.1 (hvC_h3.2.2.2.1 r).1,
        fun qt hqt c hc => by
          simpa [h3ModPiece, s33b2a0_conjNoSwapForm, s33b2a0_conjNoSwapPt, star_mul', star_zpow₀] using
            congrArg star ((hvC_h3.2.2.2.1 r).2 (s33b2a0_conjNoSwapPt qt) (hMapCone hqt)
              (star c) (star_ne_zero.mpr hc))⟩,
      fun K hKc hKV0 => by
        obtain ⟨M, A, hM, hA, hG⟩ := hvC_h3.2.2.2.2 (s33b2a0_conjNoSwapPt '' K) (hKc.image hA_m_cont)
          (Set.image_subset_iff.mpr fun _ hz => hMapCone (hKV0 hz))
        exact ⟨M, A, hM, hA, fun r qt hqt => by
          simpa [s33b2a0_conjNoSwapForm, s33b2a0_conjNoSwapPt] using hG r _ ⟨qt, hqt, rfl⟩⟩⟩
  have hv_pull : h4LinearModPull s33b2a0_swapA 1 1
      (s33b2a0_conjNoSwapForm (opModToH3Form d (opModSecConj v))) = opModToH3Form d v := by
    funext r q t
    have hAq : s33b2a0_swapA.mulVec q = ![q 1, q 0] := by
      funext k; fin_cases k <;> simp [s33b2a0_swapA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [h4LinearModPull, s33b2a0_conjNoSwapForm, opModToH3Form, opModSecConj, conjAngular, hAq]
  have hActEq := hLinear.2 m d (f1ZConj P) _ hPconj hvConj_h3
  rw [hv_pull, s33b2a0_swapM_block] at hActEq
  have hNS := hConjNoSwap _ hvC_h3
  intro k ⟨q, t⟩ hqt
  have hAq : s33b2a0_swapA.mulVec ![q.1, q.2] = ![q.2, q.1] := by
    funext i; fin_cases i <;> simp [s33b2a0_swapA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases hk : k ≤ m + d
  · set r : ℕ := (m + d - k).toNat
    have h1 : h3Act m (f1ZConj P) (s33b2a0_conjNoSwapForm (opModToH3Form d (opModSecConj v))) r ![q.2, q.1] t =
        h3Act m (h4LinearBaseOp s33b2a0_swapM (f1ZConj P)) (opModToH3Form d v) r ![q.1, q.2] t := by
      simpa [h4LinearModPull, hAq] using hActEq r (![q.1, q.2], t) ⟨hqt.1, hqt.2⟩
    change star (opModOfH3Form (m + d) (h3Act m P (opModToH3Form d (opModSecConj v))) k (conjAngular q) (star t)) =
        opModOfH3Form (m + d) (h3Act m (h4LinearBaseOp s33b2a0_swapM (f1ZConj P)) (opModToH3Form d v)) k q t
    simp only [opModOfH3Form, hk, ↓reduceIte, conjAngular]
    have hNS' : star (h3Act m P (opModToH3Form d (opModSecConj v)) r ![star q.2, star q.1] (star t)) =
        h3Act m (f1ZConj P) (s33b2a0_conjNoSwapForm (opModToH3Form d (opModSecConj v))) r ![q.2, q.1] t :=
      hNS r (![q.2, q.1], t) ⟨by simpa [V0, Vbar, s33b2a0_conjQ] using hqt.1, hqt.2⟩
    exact hNS'.trans h1
  · simp [opModSecConj, opStdModAct, opModOfH3Form, hk]

/-! ### Part 4: `f1ZProd` Family Analyticity Closure & Local-to-Global Gluing -/

private def s33b2a0_dirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s33b2a0_dirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)

private lemma s33b2a0_cauchy_1D {U : Set F1PhasePt} (_hU : IsOpen U) (v : F1PhasePt) (n : ℕ)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ}
    (hr : 0 < r) (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, q + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + z • v)‖ ≤ M) :
    ‖(fun h x => fderiv ℂ h x v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hIterEq : ∀ (m : ℕ) (w : F1PhasePt),
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, w + z • v ∈ U) →
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        iteratedDeriv m (fun t : ℂ => f (w + t • v)) z =
          ((fun h x => fderiv ℂ h x v)^[m] f) (w + z • v) := by
    intro m
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
        intro w hw z hz
        rw [iteratedDeriv_succ, Function.iterate_succ_apply']
        have hEv : iteratedDeriv m (fun t : ℂ => f (w + t • v)) =ᶠ[𝓝 z]
            fun t => ((fun h x => fderiv ℂ h x v)^[m] f) (w + t • v) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with t ht
          exact ih w hw t ht
        rw [hEv.deriv_eq]
        have hAn := s33b2a0_dirD_iter_ana v m hf (w + z • v) (hw z (Metric.ball_subset_closedBall hz))
        have hL : HasDerivAt (fun t : ℂ => w + t • v) v z := by
          have h1 := ((hasDerivAt_id z).smul_const v).const_add w
          simpa using h1
        exact (hAn.differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).deriv
  have h0 := hIterEq n q hsub 0 (Metric.mem_ball_self hr)
  simp only [zero_smul, add_zero] at h0
  rw [← h0]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (q + z • v)) (Metric.closedBall 0 r) := fun z hz => by
    have hL : HasDerivAt (fun t : ℂ => q + t • v) v z := by
      simpa using ((hasDerivAt_id z).smul_const v).const_add q
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (q + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound

private lemma s33b2a0_cauchy_3D_Y {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r, ‖f z‖ ≤ M)
    (α : Fin 3 → ℕ) :
    ‖f1IterY α f q‖ ≤ M * (f1MultiFact α : ℝ) / r ^ (α 0 + α 1 + α 2) := by
  have hMem : ∀ (w : F1PhasePt),
      ‖w.1 0 - q.1 0‖ ≤ r → ‖w.1 1 - q.1 1‖ ≤ r → ‖w.1 2 - q.1 2‖ ≤ r →
      w.2 = q.2 → w ∈ Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r := fun w h0 h1 h2 hq2 =>
    ⟨by rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
        intro j; fin_cases j <;> simpa [Pi.sub_apply],
     by rw [hq2]; exact Metric.mem_closedBall_self hr.le⟩
  let S0 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ ‖w.1 1 - q.1 1‖ ≤ r ∧ ‖w.1 2 - q.1 2‖ ≤ r ∧ w.2 = q.2}
  let S1 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ w.1 1 = q.1 1 ∧ ‖w.1 2 - q.1 2‖ ≤ r ∧ w.2 = q.2}
  have hY0 : ∀ w ∈ S0, ‖(f1DY 0)^[α 0] f w‖ ≤ M * ((α 0).factorial : ℝ) / r ^ (α 0) := fun w hw =>
    s33b2a0_cauchy_1D hU (s33b2a0_dirY 0) (α 0) hf hr
      (fun z hz => hsub (hMem _ (by simp [s33b2a0_dirY, hw.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz])
        (by simp [s33b2a0_dirY, hw.2.1]) (by simp [s33b2a0_dirY, hw.2.2.1]) (by simp [s33b2a0_dirY, hw.2.2.2])))
      (fun z hz => hb _ (hMem _ (by simp [s33b2a0_dirY, hw.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz])
        (by simp [s33b2a0_dirY, hw.2.1]) (by simp [s33b2a0_dirY, hw.2.2.1]) (by simp [s33b2a0_dirY, hw.2.2.2])))
  have hY1 : ∀ w ∈ S1, ‖(f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) w‖ ≤
      (M * ((α 0).factorial : ℝ) / r ^ (α 0)) * ((α 1).factorial : ℝ) / r ^ (α 1) := fun w hw =>
    s33b2a0_cauchy_1D hU (s33b2a0_dirY 1) (α 1) (s33b2a0_dirD_iter_ana (s33b2a0_dirY 0) (α 0) hf) hr
      (fun z hz => hsub (hMem _ (by simp [s33b2a0_dirY, hw.1, hr.le])
        (by simp [s33b2a0_dirY, hw.2.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz])
        (by simp [s33b2a0_dirY, hw.2.2.1]) (by simp [s33b2a0_dirY, hw.2.2.2])))
      (fun z hz => hY0 _ ⟨by simp [s33b2a0_dirY, hw.1],
        by simp [s33b2a0_dirY, hw.2.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz],
        by simp [s33b2a0_dirY, hw.2.2.1], by simp [s33b2a0_dirY, hw.2.2.2]⟩)
  have hY2 := s33b2a0_cauchy_1D hU (s33b2a0_dirY 2) (α 2)
    (s33b2a0_dirD_iter_ana (s33b2a0_dirY 1) (α 1) (s33b2a0_dirD_iter_ana (s33b2a0_dirY 0) (α 0) hf)) hr (q := q)
    (fun z hz => hsub (hMem _ (by simp [s33b2a0_dirY, hr.le]) (by simp [s33b2a0_dirY, hr.le])
      (by simp [s33b2a0_dirY, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz]) (by simp [s33b2a0_dirY])))
    (fun z hz => hY1 _ ⟨by simp [s33b2a0_dirY], by simp [s33b2a0_dirY],
      by simp [s33b2a0_dirY, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz], by simp [s33b2a0_dirY]⟩)
  have hEq : ((M * ((α 0).factorial : ℝ) / r ^ (α 0)) * ((α 1).factorial : ℝ) / r ^ (α 1)) *
      ((α 2).factorial : ℝ) / r ^ (α 2) =
      M * (f1MultiFact α : ℝ) / r ^ (α 0 + α 1 + α 2) := by
    simp only [f1MultiFact, Nat.cast_mul, pow_add]; field_simp [hr.ne']
  rw [← hEq]; exact hY2

private lemma s33b2a0_cauchy_3D_P {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r, ‖f z‖ ≤ M)
    (α : Fin 3 → ℕ) :
    ‖f1IterP α f q‖ ≤ M * (f1MultiFact α : ℝ) / r ^ (α 0 + α 1 + α 2) := by
  have hMem : ∀ (w : F1PhasePt), w.1 = q.1 →
      ‖w.2 0 - q.2 0‖ ≤ r → ‖w.2 1 - q.2 1‖ ≤ r → ‖w.2 2 - q.2 2‖ ≤ r →
      w ∈ Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r := fun w hq1 h0 h1 h2 =>
    ⟨by rw [hq1]; exact Metric.mem_closedBall_self hr.le,
     by rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
        intro j; fin_cases j <;> simpa [Pi.sub_apply]⟩
  let S0 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ ‖w.2 1 - q.2 1‖ ≤ r ∧ ‖w.2 2 - q.2 2‖ ≤ r}
  let S1 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ w.2 1 = q.2 1 ∧ ‖w.2 2 - q.2 2‖ ≤ r}
  have hP0 : ∀ w ∈ S0, ‖(f1DP 0)^[α 0] f w‖ ≤ M * ((α 0).factorial : ℝ) / r ^ (α 0) := fun w hw =>
    s33b2a0_cauchy_1D hU (s33b2a0_dirP 0) (α 0) hf hr
      (fun z hz => hsub (hMem _ (by simp [s33b2a0_dirP, hw.1])
        (by simp [s33b2a0_dirP, hw.2.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz])
        (by simp [s33b2a0_dirP, hw.2.2.1]) (by simp [s33b2a0_dirP, hw.2.2.2])))
      (fun z hz => hb _ (hMem _ (by simp [s33b2a0_dirP, hw.1])
        (by simp [s33b2a0_dirP, hw.2.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz])
        (by simp [s33b2a0_dirP, hw.2.2.1]) (by simp [s33b2a0_dirP, hw.2.2.2])))
  have hP1 : ∀ w ∈ S1, ‖(f1DP 1)^[α 1] ((f1DP 0)^[α 0] f) w‖ ≤
      (M * ((α 0).factorial : ℝ) / r ^ (α 0)) * ((α 1).factorial : ℝ) / r ^ (α 1) := fun w hw =>
    s33b2a0_cauchy_1D hU (s33b2a0_dirP 1) (α 1) (s33b2a0_dirD_iter_ana (s33b2a0_dirP 0) (α 0) hf) hr
      (fun z hz => hsub (hMem _ (by simp [s33b2a0_dirP, hw.1]) (by simp [s33b2a0_dirP, hw.2.1, hr.le])
        (by simp [s33b2a0_dirP, hw.2.2.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz])
        (by simp [s33b2a0_dirP, hw.2.2.2])))
      (fun z hz => hP0 _ ⟨by simp [s33b2a0_dirP, hw.1], by simp [s33b2a0_dirP, hw.2.1],
        by simp [s33b2a0_dirP, hw.2.2.1, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz],
        by simp [s33b2a0_dirP, hw.2.2.2]⟩)
  have hP2 := s33b2a0_cauchy_1D hU (s33b2a0_dirP 2) (α 2)
    (s33b2a0_dirD_iter_ana (s33b2a0_dirP 1) (α 1) (s33b2a0_dirD_iter_ana (s33b2a0_dirP 0) (α 0) hf)) hr (q := q)
    (fun z hz => hsub (hMem _ (by simp [s33b2a0_dirP]) (by simp [s33b2a0_dirP, hr.le])
      (by simp [s33b2a0_dirP, hr.le]) (by simp [s33b2a0_dirP, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz])))
    (fun z hz => hP1 _ ⟨by simp [s33b2a0_dirP], by simp [s33b2a0_dirP], by simp [s33b2a0_dirP],
      by simp [s33b2a0_dirP, show ‖z‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hz]⟩)
  have hEq : ((M * ((α 0).factorial : ℝ) / r ^ (α 0)) * ((α 1).factorial : ℝ) / r ^ (α 1)) *
      ((α 2).factorial : ℝ) / r ^ (α 2) =
      M * (f1MultiFact α : ℝ) / r ^ (α 0 + α 1 + α 2) := by
    simp only [f1MultiFact, Nat.cast_mul, pow_add]; field_simp [hr.ne']
  rw [← hEq]; exact hP2

private lemma s33b2a0_fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hpos : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  nlinarith [Nat.mul_le_mul_right (a.factorial * b.factorial) hpos]

private lemma s33b2a0_tri_le_pow3 (d : ℕ) :
    (∑ a0 ∈ Finset.range (d + 1), (d + 1 - a0) : ℕ) ≤ 3 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hsum : ∑ a0 ∈ Finset.range (d + 2), (d + 2 - a0) =
          (d + 2) + ∑ a0 ∈ Finset.range (d + 1), (d + 1 - a0) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
      have hd2 : d + 2 ≤ 2 * 3 ^ d := by
        clear ih hsum
        induction d with
        | zero => norm_num
        | succ n ihn =>
            have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
            rw [pow_succ]; linarith
      rw [hsum, pow_succ]; linarith

private lemma s33b2a0_multiSum_norm_le (d : ℕ) (g : (Fin 3 → ℕ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = d → ‖g α‖ ≤ C) :
    ‖f1MultiSum d g‖ ≤ (3 : ℝ) ^ d * C := by
  unfold f1MultiSum
  have h1 : ‖∑ a0 ∈ Finset.range (d + 1), ∑ a1 ∈ Finset.range (d + 1 - a0), g ![a0, a1, d - a0 - a1]‖ ≤
      ∑ a0 ∈ Finset.range (d + 1), ∑ a1 ∈ Finset.range (d + 1 - a0), C :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 ha0 =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 =>
        hb ![a0, a1, d - a0 - a1] (by
          simp only [Finset.mem_range] at ha0 ha1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          omega)))
  refine h1.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s33b2a0_tri_le_pow3 d) hC

private lemma s33b2a0_compact_buffer {U : Set F1PhasePt} (hU : IsOpen U) {K : Set F1PhasePt}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (ρ : ℝ) (K' : Set F1PhasePt), 0 < ρ ∧ IsCompact K' ∧ K' ⊆ U ∧
      ∀ q ∈ K, Metric.closedBall q.1 ρ ×ˢ Metric.closedBall q.2 ρ ⊆ K' := by
  have hRad : ∀ q : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall q.1.1 (2 * r) ×ˢ Metric.closedBall q.1.2 (2 * r) ⊆ U := by
    intro ⟨q, hq⟩
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
    refine ⟨ε / 4, by linarith, fun z hz => hB ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hz.1) (by linarith),
           lt_of_le_of_lt (Metric.mem_closedBall.mp hz.2) (by linarith)⟩
  choose r hr_pos hr_sub using hRad
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun q : K => Metric.ball q.1.1 (r q) ×ˢ Metric.ball q.1.2 (r q))
    (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩,
      Metric.mem_ball_self (hr_pos ⟨q, hq⟩), Metric.mem_ball_self (hr_pos ⟨q, hq⟩)⟩)
  by_cases hte : t.Nonempty
  · let ρ : ℝ := t.inf' hte r
    have hρ : 0 < ρ := (Finset.lt_inf'_iff hte).mpr fun q _ => hr_pos q
    let K' : Set F1PhasePt := ⋃ q ∈ t, Metric.closedBall q.1.1 (2 * r q) ×ˢ Metric.closedBall q.1.2 (2 * r q)
    refine ⟨ρ, K', hρ, t.isCompact_biUnion fun q _ =>
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _),
      Set.iUnion₂_subset fun q _ => hr_sub q, fun q hq z hz => ?_⟩
    obtain ⟨c, hct, hc1, hc2⟩ := Set.mem_iUnion₂.mp (ht hq)
    have hρle : ρ ≤ r c := Finset.inf'_le r hct
    refine Set.mem_iUnion₂.mpr ⟨c, hct, ?_, ?_⟩
    · exact Metric.mem_closedBall.mpr ((dist_triangle z.1 q.1 c.1.1).trans
        (by linarith [Metric.mem_closedBall.mp hz.1, Metric.mem_ball.mp hc1]))
    · exact Metric.mem_closedBall.mpr ((dist_triangle z.2 q.2 c.1.2).trans
        (by linarith [Metric.mem_closedBall.mp hz.2, Metric.mem_ball.mp hc2]))
  · rw [Finset.not_nonempty_iff_eq_empty] at hte; subst hte
    refine ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset _, fun q hq => ?_⟩
    exact False.elim (by simpa using ht hq)

private lemma s33b2a0_f4_of_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) : f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r =>
    ⟨fun q hq => ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 μ hμ⟩, fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
  exact ⟨M, A, hG μ rfl⟩

private lemma s33b2a0_an_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction with
  | empty => simpa using analyticAt_const (𝕜 := ℂ) (x := x) (v := (0 : ℂ))
  | insert a s ha ih =>
      have hEq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y :=
        funext fun y => Finset.sum_insert ha
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma s33b2a0_f1ZProd_family (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m n : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P Q : E → F1ZSym)
    (hP : f4FamilyIsAnalytic m Ω U P) (hQ : f4FamilyIsAnalytic n Ω U Q) :
    f4FamilyIsAnalytic (m + n) Ω U (fun μ => f1ZProd m n (P μ) (Q μ)) := by
  have hUo : IsOpen U := hP.1.2.1
  have hParamD : ∀ (v : F1PhasePt) (l : ℕ) {f : E × F1PhasePt → ℂ}, AnalyticOnNhd ℂ f (Ω ×ˢ U) →
      (∀ μ ∈ Ω, ∀ q ∈ U,
        ((fun h z => fderiv ℂ h z v)^[l] (fun q => f (μ, q))) q =
          ((fun h x => fderiv ℂ h x ((0 : E), v))^[l] f) (μ, q)) ∧
      AnalyticOnNhd ℂ (fun x : E × F1PhasePt =>
        ((fun h z => fderiv ℂ h z v)^[l] (fun q => f (x.1, q))) x.2) (Ω ×ˢ U) := by
    intro v l
    induction l with
    | zero => intro f hf; exact ⟨fun _ _ _ _ => rfl, hf⟩
    | succ l ih =>
        intro f hf
        obtain ⟨hEq, _⟩ := ih hf
        have hAn2 : AnalyticOnNhd ℂ ((fun h x => fderiv ℂ h x ((0 : E), v))^[l] f) (Ω ×ˢ U) :=
          s33b2a0_dirD_iter_ana ((0 : E), v) l hf
        have hAn3 : AnalyticOnNhd ℂ ((fun h x => fderiv ℂ h x ((0 : E), v))^[l + 1] f) (Ω ×ˢ U) :=
          s33b2a0_dirD_iter_ana ((0 : E), v) (l + 1) hf
        have hEq1 : ∀ μ ∈ Ω, ∀ q ∈ U,
            ((fun h z => fderiv ℂ h z v)^[l + 1] (fun q => f (μ, q))) q =
              ((fun h x => fderiv ℂ h x ((0 : E), v))^[l + 1] f) (μ, q) := fun μ hμ q hq => by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hEv : ((fun h z => fderiv ℂ h z v)^[l] (fun q => f (μ, q))) =ᶠ[𝓝 q]
              fun z => ((fun h x => fderiv ℂ h x ((0 : E), v))^[l] f) (μ, z) := by
            filter_upwards [hUo.mem_nhds hq] with z hz
            exact hEq μ hμ z hz
          rw [hEv.fderiv_eq]
          have hC := (hAn2 (μ, q) ⟨hμ, hq⟩).differentiableAt.hasFDerivAt.comp q
            ((hasFDerivAt_const μ q).prodMk (hasFDerivAt_id q))
          exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hC.fderiv
        refine ⟨hEq1, fun x hx => ?_⟩
        refine (hAn3 x hx).congr ?_
        filter_upwards [(hP.1.1.prod hUo).mem_nhds hx] with y hy
        exact (hEq1 y.1 hy.1 y.2 hy.2).symm
  have hIterP_an : ∀ (r : ℕ) (α : Fin 3 → ℕ),
      AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP α (f1Piece (f1ToDrop m (P x.1)) r) x.2) (Ω ×ˢ U) := by
    intro r α
    have h0 : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1Piece (f1ToDrop m (P x.1)) r x.2) (Ω ×ˢ U) :=
      (hP.1.2.2.2.2 r).1
    have h1 := (hParamD (s33b2a0_dirP 0) (α 0) h0).2
    have h2 := (hParamD (s33b2a0_dirP 1) (α 1) h1).2
    exact (hParamD (s33b2a0_dirP 2) (α 2) h2).2
  have hIterY_an : ∀ (s : ℕ) (α : Fin 3 → ℕ),
      AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (f1Piece (f1ToDrop n (Q x.1)) s) x.2) (Ω ×ˢ U) := by
    intro s α
    have h0 : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1Piece (f1ToDrop n (Q x.1)) s x.2) (Ω ×ˢ U) :=
      (hQ.1.2.2.2.2 s).1
    have h1 := (hParamD (s33b2a0_dirY 0) (α 0) h0).2
    have h2 := (hParamD (s33b2a0_dirY 1) (α 1) h1).2
    exact (hParamD (s33b2a0_dirY 2) (α 2) h2).2
  have hPtAn : ∀ μ ∈ Ω, f1ZIsAnalytic (m + n) U (f1ZProd m n (P μ) (Q μ)) := fun μ hμ =>
    hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n U (P μ) (Q μ)
      (s33b2a0_f4_of_pointwise hP hμ) (s33b2a0_f4_of_pointwise hQ hμ)
  refine ⟨⟨hP.1.1, hUo, hP.1.2.2.1, fun μ hμ => (hPtAn μ hμ).1, fun k => ⟨?_, fun μ hμ =>
    ((hPtAn μ hμ).2.2.2.1 k).2⟩⟩, ?_⟩
  · have hEqFn : (fun x : E × F1PhasePt => f1ZProd m n (P x.1) (Q x.1) (m + n - k) x.2.1 x.2.2) =
        fun x => ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
          ∑ a0 ∈ Finset.range (k - r - s + 1), ∑ a1 ∈ Finset.range (k - r - s + 1 - a0),
            ((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, k - r - s - a0 - a1] (f1Piece (f1ToDrop m (P x.1)) r) x.2 *
              f1IterY ![a0, a1, k - r - s - a0 - a1] (f1Piece (f1ToDrop n (Q x.1)) s) x.2 := by
      ext ⟨μ, q⟩
      have hle : m + n - (k : ℤ) ≤ m + n := by omega
      simp [f1ZProd, f1OfDrop, hle, f1DropProd, f1MultiSum]
    rw [hEqFn]
    intro x hx
    refine s33b2a0_an_sum _ fun r _ => s33b2a0_an_sum _ fun s _ =>
      s33b2a0_an_sum _ fun a0 _ => s33b2a0_an_sum _ fun a1 _ => ?_
    exact (analyticAt_const.mul (hIterP_an r ![a0, a1, k - r - s - a0 - a1] x hx)).mul
      (hIterY_an s ![a0, a1, k - r - s - a0 - a1] x hx)
  · intro S K hS hSΩ hK hKU
    obtain ⟨ρ, K', hρ, hK', hK'U, hbuf⟩ := s33b2a0_compact_buffer hUo hK hKU
    obtain ⟨MP, AP, hMP, hAP, hbP⟩ := hP.2 S K' hS hSΩ hK' hK'U
    obtain ⟨MQ, AQ, hMQ, hAQ, hbQ⟩ := hQ.2 S K' hS hSΩ hK' hK'U
    let A : ℝ := 3 * max (max AP AQ) (3 / ρ ^ 2)
    have hApos : 0 < A := by
      have : 0 < max (max AP AQ) (3 / ρ ^ 2) := lt_of_lt_of_le hAP (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith
    have hAPle : AP ≤ A / 3 := by
      have : AP ≤ max (max AP AQ) (3 / ρ ^ 2) := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hAQle : AQ ≤ A / 3 := by
      have : AQ ≤ max (max AP AQ) (3 / ρ ^ 2) := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hρle : 3 / ρ ^ 2 ≤ A / 3 := by
      have : 3 / ρ ^ 2 ≤ max (max AP AQ) (3 / ρ ^ 2) := le_max_right _ _
      linarith
    refine ⟨MP * MQ, A, mul_nonneg hMP hMQ, hApos, fun μ hμS => ⟨mul_nonneg hMP hMQ, hApos, fun k q hq => ?_⟩⟩
    have hμΩ : μ ∈ Ω := hSΩ hμS
    have hPμ := s33b2a0_f4_of_pointwise hP hμΩ
    have hQμ := s33b2a0_f4_of_pointwise hQ hμΩ
    have hqsub : Metric.closedBall q.1 ρ ×ˢ Metric.closedBall q.2 ρ ⊆ U := (hbuf q hq).trans hK'U
    have hToDrop : f1ToDrop (m + n) (f1ZProd m n (P μ) (Q μ)) k q.1 q.2 =
        f1DropProd (f1ToDrop m (P μ)) (f1ToDrop n (Q μ)) k q.1 q.2 := by
      have hle : m + n - (k : ℤ) ≤ m + n := by omega
      simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
    dsimp only; rw [hToDrop]
    unfold f1DropProd
    have hterm : ∀ r s : ℕ, r + s ≤ k →
        ‖f1MultiSum (k - r - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P μ)) r) q *
            f1IterY α (f1Piece (f1ToDrop n (Q μ)) s) q‖ ≤
          MP * MQ * (A / 3) ^ k * (k.factorial : ℝ) := by
      intro r s hrs
      let d := k - r - s
      have hbound_α : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = d →
          ‖((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop m (P μ)) r) q *
              f1IterY α (f1Piece (f1ToDrop n (Q μ)) s) q‖ ≤
            MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ) := by
        intro α hα
        have hPb : ‖f1IterP α (f1Piece (f1ToDrop m (P μ)) r) q‖ ≤
            (MP * AP ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
          rw [← hα]
          exact s33b2a0_cauchy_3D_P hUo (hPμ.2.2.2.1 r).1 hρ hqsub
            (fun z hz => (hbP μ hμS).2.2 r z (hbuf q hq hz)) α
        have hQb : ‖f1IterY α (f1Piece (f1ToDrop n (Q μ)) s) q‖ ≤
            (MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
          rw [← hα]
          exact s33b2a0_cauchy_3D_Y hUo (hQμ.2.2.2.1 s).1 hρ hqsub
            (fun z hz => (hbQ μ hμS).2.2 s z (hbuf q hq hz)) α
        have hα_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
          unfold f1MultiFact
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            (Nat.factorial_pos _)
        have hfact_le : (r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ) ≤ (k.factorial : ℝ) := by
          have h1 : f1MultiFact α ≤ d.factorial := by
            rw [← hα]; unfold f1MultiFact
            exact le_trans (Nat.mul_le_mul_right _ (s33b2a0_fact_mul_le _ _)) (s33b2a0_fact_mul_le _ _)
          have h2 : r.factorial * s.factorial * d.factorial ≤ k.factorial := by
            have ha := s33b2a0_fact_mul_le r s
            have hb := s33b2a0_fact_mul_le (r + s) d
            have hsum : r + s + d = k := by omega
            rw [hsum] at hb
            exact le_trans (Nat.mul_le_mul_right _ ha) hb
          exact_mod_cast le_trans (Nat.mul_le_mul_left _ h1) h2
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
        have h1 := mul_le_mul hPb hQb (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
        have hsimp : (f1MultiFact α : ℝ)⁻¹ *
            ((MP * AP ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d *
              ((MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d)) =
            MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d *
              ((r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ)) := by
          have hαne : (f1MultiFact α : ℝ) ≠ 0 := hα_pos.ne'
          have hρne : ρ ≠ 0 := hρ.ne'
          rw [one_div, inv_pow, ← pow_mul, mul_comm 2 d, pow_mul, sq]
          field_simp [hαne, hρne]
        rw [hsimp] at h2; rw [mul_assoc]
        exact le_trans h2 (mul_le_mul_of_nonneg_left hfact_le (by positivity))
      have hms := s33b2a0_multiSum_norm_le d _ _ (by positivity) hbound_α
      have h3d : (3 : ℝ) ^ d * (MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ)) =
          MP * MQ * (AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d) * (k.factorial : ℝ) := by
        rw [div_pow, div_pow, one_pow]; ring
      rw [h3d] at hms
      have hpow_le : AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d ≤ (A / 3) ^ k := by
        have hA3 : 0 ≤ A / 3 := by linarith
        have h1 : AP ^ r ≤ (A / 3) ^ r := pow_le_pow_left₀ hAP.le hAPle r
        have h2 : AQ ^ s ≤ (A / 3) ^ s := pow_le_pow_left₀ hAQ.le hAQle s
        have h3 : (3 / ρ ^ 2) ^ d ≤ (A / 3) ^ d := pow_le_pow_left₀ (by positivity) hρle d
        have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
        have hsum : r + s + d = k := by omega
        rwa [← pow_add, ← pow_add, hsum] at h123
      exact hms.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hMP hMQ))
        (Nat.cast_nonneg _))
    have hsum_le : ‖∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop m (P μ)) r) q *
          f1IterY α (f1Piece (f1ToDrop n (Q μ)) s) q)‖ ≤
        ∑ r ∈ Finset.range (k + 1), ∑ _s ∈ Finset.range (k + 1 - r),
          MP * MQ * (A / 3) ^ k * (k.factorial : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs =>
          hterm r s (by simp only [Finset.mem_range] at hr hs; omega)))
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    rw [← Nat.cast_sum]
    have hle3 : ((∑ r ∈ Finset.range (k + 1), (k + 1 - r) : ℕ) : ℝ) *
        (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) ≤
        (3 : ℝ) ^ k * (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast s33b2a0_tri_le_pow3 k) (by positivity)
    refine hle3.trans (le_of_eq ?_)
    rw [div_pow]; field_simp

private lemma s33b2a0_f4_local_to_global {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym)
    (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U)
    (hFil : ∀ μ ∈ Ω, f1InFiltration m U (P μ))
    (hLoc : ∀ μ ∈ Ω, ∀ q ∈ U, ∃ (Ω_loc : Set E) (U_loc : Set F1PhasePt),
      IsOpen Ω_loc ∧ μ ∈ Ω_loc ∧ Ω_loc ⊆ Ω ∧
      IsOpen U_loc ∧ f1IsConic U_loc ∧ q ∈ U_loc ∧ U_loc ⊆ U ∧
      f4FamilyIsAnalytic m Ω_loc U_loc P) :
    f4FamilyIsAnalytic m Ω U P := by
  refine ⟨⟨hΩo, hUo, hUc, hFil, fun r => ⟨fun ⟨μ, q⟩ ⟨hμ, hq⟩ => ?_, fun μ hμ q hq c hc => ?_⟩⟩, ?_⟩
  · obtain ⟨Ω_loc, U_loc, _, hμl, _, _, _, hql, _, hP_loc⟩ := hLoc μ hμ q hq
    exact (hP_loc.1.2.2.2.2 r).1 (μ, q) ⟨hμl, hql⟩
  · obtain ⟨Ω_loc, U_loc, _, hμl, _, _, _, hql, _, hP_loc⟩ := hLoc μ hμ q hq
    exact (hP_loc.1.2.2.2.2 r).2 μ hμl q hql c hc
  · intro S K hS hSΩ hK hKU
    have hBall : ∀ x : S ×ˢ K, ∃ (Ω_loc : Set E) (U_loc : Set F1PhasePt) (r1 r2 : ℝ),
        0 < r1 ∧ 0 < r2 ∧ Metric.closedBall x.1.1 r1 ⊆ Ω_loc ∧ Metric.closedBall x.1.2 r2 ⊆ U_loc ∧
        f4FamilyIsAnalytic m Ω_loc U_loc P := by
      intro ⟨⟨μ, q⟩, hμ, hq⟩
      obtain ⟨Ω_loc, U_loc, hΩlo, hμl, _, hUlo, _, hql, _, hP_loc⟩ := hLoc μ (hSΩ hμ) q (hKU hq)
      obtain ⟨ε1, hε1, hB1⟩ := Metric.isOpen_iff.mp hΩlo μ hμl
      obtain ⟨ε2, hε2, hB2⟩ := Metric.isOpen_iff.mp hUlo q hql
      exact ⟨Ω_loc, U_loc, ε1 / 2, ε2 / 2, by linarith, by linarith,
        (Metric.closedBall_subset_ball (by linarith)).trans hB1,
        (Metric.closedBall_subset_ball (by linarith)).trans hB2, hP_loc⟩
    choose Ω_l U_l r1 r2 hr1 hr2 hSub1 hSub2 hPl using hBall
    obtain ⟨t, ht⟩ := (hS.prod hK).elim_finite_subcover
      (fun x : S ×ˢ K => Metric.ball x.1.1 (r1 x) ×ˢ Metric.ball x.1.2 (r2 x))
      (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩,
        Metric.mem_ball_self (hr1 ⟨x, hx⟩), Metric.mem_ball_self (hr2 ⟨x, hx⟩)⟩)
    have hEach : ∀ x : S ×ˢ K, ∃ M A : ℝ,
        f1DropHasUniformGevrey (S ∩ Metric.closedBall x.1.1 (r1 x))
          (K ∩ Metric.closedBall x.1.2 (r2 x)) (fun μ => f1ToDrop m (P μ)) M A := fun x =>
      (hPl x).2 (S ∩ Metric.closedBall x.1.1 (r1 x)) (K ∩ Metric.closedBall x.1.2 (r2 x))
        (hS.inter_right Metric.isClosed_closedBall) (Set.inter_subset_right.trans (hSub1 x))
        (hK.inter_right Metric.isClosed_closedBall) (Set.inter_subset_right.trans (hSub2 x))
    choose Mf Af hMf using hEach
    let M : ℝ := ∑ x ∈ t, Mf x
    let A : ℝ := 1 + ∑ x ∈ t, Af x
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => (hMf x).1
    have hA0 : 0 < A := by
      have : 0 ≤ ∑ x ∈ t, Af x := Finset.sum_nonneg fun x _ => (hMf x).2.1.le
      linarith
    refine ⟨M, A, hM0, hA0, fun μ hμS => ⟨hM0, hA0, fun r q hqK => ?_⟩⟩
    obtain ⟨x, hxt, hx1, hx2⟩ := Set.mem_iUnion₂.mp (ht (show (μ, q) ∈ S ×ˢ K from ⟨hμS, hqK⟩))
    have hB := (hMf x).2.2 μ ⟨hμS, Metric.ball_subset_closedBall hx1⟩ |>.2.2 r q
      ⟨hqK, Metric.ball_subset_closedBall hx2⟩
    have hMle : Mf x ≤ M := Finset.single_le_sum (fun y _ => (hMf y).1) hxt
    have hAle : Af x ≤ A := by
      have : Af x ≤ ∑ y ∈ t, Af y := Finset.single_le_sum (fun y _ => (hMf y).2.1.le) hxt
      linarith
    exact hB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hMle (pow_le_pow_left₀ (hMf x).2.1.le hAle r) (pow_nonneg (hMf x).2.1.le r) hM0)
      (Nat.cast_nonneg _))

/-! ### Final Theorem -/

theorem S_h_4c2d_lorentz_family_schwarz_and_prod_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hTr : T_h_4c2d_real_structure_transport_v1) :
    T_h_4c2d_lorentz_family_schwarz_and_prod_v1 :=
  ⟨⟨fun d Ω U A hΩo hA => s33b2a0_schwarz_f4 hC2a d Ω U A hΩo hA,
    fun d Ω U A hΩo hA => s33b2a0_schwarz_swap_f4 hC2a d Ω U A hΩo hA⟩,
   fun Ω V d w hΩo hVo hw => s33b2a0_schwarz_mod hC2a hTr Ω V d w hΩo hVo hw,
   fun _ _ _ _ _ _ _ hVo hrZ hrTh hP hv => s33b2a0_opStdModAct_conj hC2a hB2a hTr hVo hrZ hrTh hP hv,
   ⟨fun m n Ω U P Q hP hQ => s33b2a0_f1ZProd_family hB2a m n Ω U P Q hP hQ,
    fun m Ω U P hΩo hUo hUc hFil hLoc => s33b2a0_f4_local_to_global m Ω U P hΩo hUo hUc hFil hLoc⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
