module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_tangent_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Solution Card for `T_g_3_moving_modules_and_framing_v1`

Constructive Stage-1 proof of **Theorem G.3** (manuscript lines 4374–4436) and **Proposition G.4**
(manuscript lines 4439–4451) from `T_f_1_local_model_v1`,
`T_f_3_fixed_quantization_and_sky_points_v1`, `T_g_1_local_model_v1`, and
`T_g_2_tangent_transport_v1`:

1. Relative canonical-line comparison, cone half-form radial invariance, and base-line twist contrast.
2. Moving sky graph flattening (`g3FlattenPhase`), exact skew-adjointness of `g3FlattenGen`,
   and tangent flattened overlap generator `B^{flat}_{ij} = A_i + L_i(B_{ij}) - ψ_{ij}(A_j)`.
3. Two-stage joint Hom generators, rank-1 freeness over `𝒪_S`, projective half-form symbol
   normalization, and finite parameter-jet compatibility.
4. Exact associator-compatible triple equation `τ_{ij} τ_{jk} = C_{ijk} τ_{ik}`, generator law,
   literal inverses, order-zero lattice gluing to `R`, common finite-cover Gevrey-1 bounds,
   non-ring-equality witness, and nontrivial unitary-associator Cayley witness.
5. Global rank-1 `𝒪_S` Hom on `𝒬̂ = 𝒪(-1,-1)^\times`, whole-parameter calibrated framing existence
   and uniqueness, and single-point framing insufficiency contrast.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

/-! ### 0. Shared Basic Analytic, Directional, and Topological Helpers -/

private abbrev SG3Semi (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
    (φ : F1ZSym → F1ZSym) (τ : G1ModForm → G1ModForm) : Prop :=
  (∀ f g, g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ f) (τ g)) ∧
  (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ f)) ∧
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_tgt (τ (g1ModAdd f g)) (g1ModAdd (τ f) (τ g))) ∧
  (∀ d c f, g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (g1ModSmul c f)) (g1ModSmul c (τ f))) ∧
  (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (g1Act m P f)) (g1Act m (φ P) (τ f)))

private lemma sg3Fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sg3Fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def sg3CoordYCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def sg3CoordPCLM (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def sg3DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def sg3DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def sg3DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)
private def sg3DirT : G1ModPt := (0, 1)

private def sg3DirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℂ f x v

private lemma sg3DY_eq (i : Fin 3) (f : F1PhasePt → ℂ) : f1DY i f = sg3DirD (sg3DirY i) f := rfl
private lemma sg3DP_eq (i : Fin 3) (f : F1PhasePt → ℂ) : f1DP i f = sg3DirD (sg3DirP i) f := rfl
private lemma sg3ModDq_eq (i : Fin 2) (f : G1ModPt → ℂ) : g1ModDq i f = sg3DirD (sg3DirQ i) f := rfl
private lemma sg3ModDt_eq (f : G1ModPt → ℂ) : g1ModDt f = sg3DirD sg3DirT f := rfl
private lemma sg3DY_eq_fun (i : Fin 3) : f1DY i = sg3DirD (sg3DirY i) := rfl
private lemma sg3DP_eq_fun (i : Fin 3) : f1DP i = sg3DirD (sg3DirP i) := rfl
private lemma sg3ModDq_eq_fun (i : Fin 2) : g1ModDq i = sg3DirD (sg3DirQ i) := rfl

private lemma sg3ToDrop_ofDrop (m : ℤ) (P : F1DropSym) : f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p; unfold f1ToDrop f1OfDrop
  have h1 : m - (r : ℤ) ≤ m := by omega
  have h2 : (m - (m - (r : ℤ))).toNat = r := by omega
  simp only [h1, ↓reduceIte, h2]

private lemma sg3DirD_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {f : E → ℂ} {L : E →L[ℂ] ℂ} {x : E} (hf : HasFDerivAt f L x) :
    sg3DirD v f x = L v := by
  simp only [sg3DirD, hf.fderiv]

private lemma sg3DirD_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {W : Set E} (hW : IsOpen W) {f g : E → ℂ} (hfg : Set.EqOn f g W) {x : E} (hx : x ∈ W) :
    sg3DirD v f x = sg3DirD v g x := by
  unfold sg3DirD
  rw [(Filter.eventuallyEq_of_mem (hW.mem_nhds hx) hfg).fderiv_eq]

private lemma sg3DirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {W : Set E} (hW : IsOpen W) {f g : E → ℂ} (hfg : Set.EqOn f g W) :
    Set.EqOn ((sg3DirD v)^[k] f) ((sg3DirD v)^[k] g) W := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sg3DirD_congr v hW ih hx

private lemma sg3DirD_iter_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) : (sg3DirD v)^[k] (fun _ : E => (0 : ℂ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x; simp [sg3DirD]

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

private lemma sg3SlitPlane_isPreconnected (s : Bool) : IsPreconnected (f1SlitPlane s) := by
  let Hp : Set ℂ := {z | 0 < z.im}
  let Hm : Set ℂ := {z | z.im < 0}
  have hHp : IsPreconnected Hp :=
    (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
  have hHm : IsPreconnected Hm :=
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
  cases s
  · let Rp : Set ℂ := {z | 0 < z.re}
    have hRp : IsPreconnected Rp :=
      (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
    have h1 : IsPreconnected (Hp ∪ Rp) :=
      hHp.union' ⟨1 + Complex.I, by simp [Hp], by simp [Rp]⟩ hRp
    have h2 : IsPreconnected ((Hp ∪ Rp) ∪ Hm) :=
      h1.union' ⟨1 - Complex.I, Or.inr (by simp [Rp]), by simp [Hm]⟩ hHm
    have heq : f1SlitPlane false = (Hp ∪ Rp) ∪ Hm := by
      ext z; simp only [f1SlitPlane, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
        Set.mem_union, Hp, Rp, Hm]
      constructor
      · intro h
        by_cases hi : z.im = 0
        · exact Or.inl (Or.inr (lt_of_not_ge fun hle => h ⟨hi, hle⟩))
        · rcases lt_or_gt_of_ne hi with hlt | hgt
          · exact Or.inr hlt
          · exact Or.inl (Or.inl hgt)
      · rintro ((h | h) | h) ⟨hi, hr⟩ <;> linarith
    rw [heq]; exact h2
  · let Rm : Set ℂ := {z | z.re < 0}
    have hRm : IsPreconnected Rm :=
      (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
    have h1 : IsPreconnected (Hp ∪ Rm) :=
      hHp.union' ⟨-1 + Complex.I, by simp [Hp], by simp [Rm]⟩ hRm
    have h2 : IsPreconnected ((Hp ∪ Rm) ∪ Hm) :=
      h1.union' ⟨-1 - Complex.I, Or.inr (by simp [Rm]), by simp [Hm]⟩ hHm
    have heq : f1SlitPlane true = (Hp ∪ Rm) ∪ Hm := by
      ext z; simp only [f1SlitPlane, ↓reduceIte, Set.mem_ofPred_eq,
        Set.mem_union, Hp, Rm, Hm]
      constructor
      · intro h
        by_cases hi : z.im = 0
        · exact Or.inl (Or.inr (lt_of_not_ge fun hge => h ⟨hi, hge⟩))
        · rcases lt_or_gt_of_ne hi with hlt | hgt
          · exact Or.inr hlt
          · exact Or.inl (Or.inl hgt)
      · rintro ((h | h) | h) ⟨hi, hr⟩ <;> linarith
    rw [heq]; exact h2

private lemma sg3Complex_ne_zero_preconnected : IsPreconnected {t : ℂ | t ≠ 0} := by
  have heq : {t : ℂ | t ≠ 0} = f1SlitPlane false ∪ f1SlitPlane true := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, f1SlitPlane, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hz
      by_cases hi : z.im = 0
      · have hre : z.re ≠ 0 := fun hr => hz (Complex.ext hr hi)
        rcases lt_or_gt_of_ne hre with hlt | hgt
        · exact Or.inr fun h => by linarith [h.2]
        · exact Or.inl fun h => by linarith [h.2]
      · exact Or.inl fun h => hi h.1
    · rintro (h | h) rfl
      · exact h ⟨rfl, le_rfl⟩
      · exact h ⟨rfl, le_rfl⟩
  rw [heq]
  exact (sg3SlitPlane_isPreconnected false).union'
    ⟨Complex.I, by simp [f1SlitPlane], by simp [f1SlitPlane]⟩
    (sg3SlitPlane_isPreconnected true)

private lemma sg3Const_of_locallyConst {X Y : Type} [PseudoMetricSpace X]
    {U : Set X} (hU : IsPreconnected U) {f : X → Y} (hloc : f1LocallyConstantOn U f)
    {x0 : X} (hx0 : x0 ∈ U) : ∀ x ∈ U, f x = f x0 := by
  intro x hx
  by_contra hne
  let A : Set X := ⋃ (y : X) (hy : y ∈ {y ∈ U | f y = f x0}), Metric.ball y (Classical.choose (hloc y hy.1))
  let B : Set X := ⋃ (y : X) (hy : y ∈ {y ∈ U | f y ≠ f x0}), Metric.ball y (Classical.choose (hloc y hy.1))
  have hA_open : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hB_open : IsOpen B := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hsub : U ⊆ A ∪ B := by
    intro y hy
    by_cases hy0 : f y = f x0
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨y, ⟨hy, hy0⟩, Metric.mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨hy, hy0⟩, Metric.mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩)
  have hA_ne : (U ∩ A).Nonempty :=
    ⟨x0, hx0, Set.mem_iUnion₂.mpr ⟨x0, ⟨hx0, rfl⟩, Metric.mem_ball_self (Classical.choose_spec (hloc x0 hx0)).1⟩⟩
  have hB_ne : (U ∩ B).Nonempty :=
    ⟨x, hx, Set.mem_iUnion₂.mpr ⟨x, ⟨hx, hne⟩, Metric.mem_ball_self (Classical.choose_spec (hloc x hx)).1⟩⟩
  obtain ⟨z, hzU, hzA, hzB⟩ := hU A B hA_open hB_open hsub hA_ne hB_ne
  rw [Set.mem_iUnion₂] at hzA hzB
  obtain ⟨yA, hyA, hzyA⟩ := hzA
  obtain ⟨yB, hyB, hzyB⟩ := hzB
  have heqA : f z = f yA := (Classical.choose_spec (hloc yA hyA.1)).2 z hzU hzyA
  have heqB : f z = f yB := (Classical.choose_spec (hloc yB hyB.1)).2 z hzU hzyB
  exact hyB.2 (heqB.symm.trans (heqA.trans hyA.2))

private lemma sg3Const_of_fderiv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} (hW : IsOpen W) (hWconn : IsPreconnected W)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f W) (hfd : ∀ x ∈ W, fderiv ℂ f x = 0)
    {x0 : E} (hx0 : x0 ∈ W) : ∀ x ∈ W, f x = f x0 := by
  have hloc : f1LocallyConstantOn W f := by
    intro x hx
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hW x hx
    refine ⟨r, hr, fun y _ hyx => ?_⟩
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + (s : ℂ) • (y - x) ∈ W := by
      intro s hs
      apply hrsub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      calc s * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = dist y x := by rw [one_mul, dist_eq_norm]
        _ < r := hyx
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => f (x + (u : ℂ) • (y - x))) 0 s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hlin : HasDerivAt (fun u : ℝ => x + (u : ℂ) • (y - x)) (y - x) s := by
        have h0 := ((Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt.smul_const (y - x)).const_add x
        simpa using h0
      have h1 := ((hf _ (hseg s hs)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
      rw [hfd _ (hseg s hs)] at h1
      change HasDerivAt (fun u : ℝ => f (x + (u : ℂ) • (y - x))) _ s at h1
      simpa using h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuousOn_const.intervalIntegrable)
    simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_smul, add_sub_cancel,
      Complex.ofReal_zero, zero_smul, add_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  exact sg3Const_of_locallyConst hWconn hloc hx0

private lemma sg3Act_deg0_r0 (C : F1ZSym) (f : G1ModForm) (qt : G1ModPt) :
    g1Act 0 C f 0 qt.1 qt.2 = C 0 ![0, qt.1 0, qt.1 1] ![1, 0, 0] * f 0 qt.1 qt.2 := by
  unfold g1Act g1SymTaylorCoeff f1ZPiece g1ModIterQ g1ModPiece
  simp

private lemma sg3Act_g1OpDq (i : Fin 2) (h : G1ModForm) (r : ℕ) (qt : G1ModPt) :
    g1Act 1 (g1OpDq i) h (r + 1) qt.1 qt.2 = g1ModDq i (g1ModPiece h r) qt := by
  have hQ0 : ∀ (l h' : ℕ) (β : Fin 2 → ℕ),
      g1SymTaylorCoeff 1 (g1OpDq i) l h' β qt.1 =
        if l = 0 ∧ h' = 0 ∧ β = Pi.single i 1 then 1 else 0 := by
    intro l h' β
    unfold g1SymTaylorCoeff g1OpDq f1ZCoordP f1ZPiece f1OfDrop f1DropQ0
    by_cases hl : l = 0
    · subst hl
      simp only [Nat.cast_zero, sub_zero, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, true_and]
      have hfn : (fun pt : F1PhasePt => pt.2 i.succ) = fun pt => sg3CoordPCLM i.succ pt := rfl
      have hD_lin : ∀ (v : F1PhasePt), sg3DirD v (fun pt : F1PhasePt => pt.2 i.succ) =
          fun _ => sg3CoordPCLM i.succ v := fun v => funext fun x =>
        sg3DirD_apply v (sg3CoordPCLM i.succ).hasFDerivAt
      have hD_const : ∀ (v : F1PhasePt) (k : ℕ) (c : ℂ),
          (sg3DirD v)^[k] (fun _ : F1PhasePt => c) = fun _ => if k = 0 then c else 0 := by
        intro v k; induction k with
        | zero => intro c; rfl
        | succ k ih => intro c; rw [Function.iterate_succ_apply', ih c]; funext x; simp [sg3DirD]
      simp only [sg3DY_eq_fun, sg3DP_eq_fun]
      have hEval : ∀ b1 b0 hh : ℕ,
          ((sg3DirD (sg3DirY 0))^[hh] ((sg3DirD (sg3DirP 1))^[b0] ((sg3DirD (sg3DirP 2))^[b1]
            (fun pt : F1PhasePt => pt.2 i.succ)))) (![0, qt.1 0, qt.1 1], ![1, 0, 0]) =
          if hh = 0 ∧ ![b0, b1] = Pi.single i 1 then 1 else 0 := by
        intro b1 b0 hh
        cases b1 with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          cases b0 with
          | zero =>
            simp only [Function.iterate_zero, id_eq]
            cases hh with
            | zero =>
              rcases sg3Fin2_cases i with rfl | rfl <;>
                simp [Fin.succ, show (![0, 0] : Fin 2 → ℕ) ≠ Pi.single 0 1 from by decide,
                  show (![0, 0] : Fin 2 → ℕ) ≠ Pi.single 1 1 from by decide]
            | succ hh' =>
              rw [Function.iterate_succ_apply, hD_lin (sg3DirY 0), hD_const]
              have h0 : sg3CoordPCLM i.succ (sg3DirY 0) = 0 := by simp [sg3CoordPCLM, sg3DirY]
              simp [h0]
          | succ b0' =>
            rw [Function.iterate_succ_apply, hD_lin (sg3DirP 1), hD_const, hD_const]
            rcases sg3Fin2_cases i with rfl | rfl
            · have h1 : sg3CoordPCLM (0 : Fin 2).succ (sg3DirP 1) = 1 := by simp [sg3CoordPCLM, sg3DirP]
              rw [h1]
              by_cases hb0' : b0' = 0 <;> by_cases hhh : hh = 0
              · subst hb0' hhh
                have hpeq : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by decide
                simp [hpeq]
              · simp [hb0', hhh]
              · have hpne : (![b0' + 1, 0] : Fin 2 → ℕ) ≠ Pi.single 0 1 := fun heq => by
                  have := congrFun heq 0; simp at this; omega
                simp [hb0', hpne]
              · simp [hhh]
            · have h0 : sg3CoordPCLM (1 : Fin 2).succ (sg3DirP 1) = 0 := by
                simp [sg3CoordPCLM, sg3DirP]
              rw [h0]
              have hpne : (![b0' + 1, 0] : Fin 2 → ℕ) ≠ Pi.single 1 1 := fun heq => by
                have := congrFun heq 1; simp at this
              simp [hpne]
        | succ b1' =>
          rw [Function.iterate_succ_apply, hD_lin (sg3DirP 2), hD_const, hD_const, hD_const]
          rcases sg3Fin2_cases i with rfl | rfl
          · have h0 : sg3CoordPCLM (0 : Fin 2).succ (sg3DirP 2) = 0 := by
              simp [sg3CoordPCLM, sg3DirP]
            rw [h0]
            have hpne : (![b0, b1' + 1] : Fin 2 → ℕ) ≠ Pi.single 0 1 := fun heq => by
              have := congrFun heq 1; simp at this
            simp [hpne]
          · have h1 : sg3CoordPCLM (1 : Fin 2).succ (sg3DirP 2) = 1 := by simp [sg3CoordPCLM, sg3DirP]
            rw [h1]
            by_cases hb1' : b1' = 0 <;> by_cases hb0 : b0 = 0 <;> by_cases hhh : hh = 0
            · subst hb1' hb0 hhh
              have hpeq : (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 := by decide
              simp [hpeq]
            · simp [hb1', hb0, hhh]
            · have hpne : (![b0, 1] : Fin 2 → ℕ) ≠ Pi.single 1 1 := fun heq => by
                have := congrFun heq 0; simp at this; exact hb0 this
              simp [hb1', hb0, hpne]
            · simp [hb1', hhh]
            · subst hb0
              have hpne : (![0, b1' + 1] : Fin 2 → ℕ) ≠ Pi.single 1 1 := fun heq => by
                have := congrFun heq 1; simp at this; omega
              simp [hb1', hpne]
            · simp [hhh]
            · have hpne : (![b0, b1' + 1] : Fin 2 → ℕ) ≠ Pi.single 1 1 := fun heq => by
                have := congrFun heq 1; simp at this; omega
              simp [hb1', hpne]
            · simp [hhh]
      rw [hEval (β 1) (β 0) h']
      have hβeq : ![β 0, β 1] = β := by ext k; rcases sg3Fin2_cases k with rfl | rfl <;> rfl
      rw [hβeq]
      by_cases hcond : h' = 0 ∧ β = Pi.single i 1
      · rcases hcond with ⟨rfl, rfl⟩
        rcases sg3Fin2_cases i with rfl | rfl <;> simp [Pi.single]
      · simp [hcond]
    · have hlpos : (1 - (1 - (l : ℤ))).toNat ≠ 0 := by omega
      have hle : (1 : ℤ) - (l : ℤ) ≤ 1 := by omega
      simp only [hle, ↓reduceIte, hlpos, sg3DY_eq_fun, sg3DP_eq_fun, sg3DirD_iter_zero, mul_zero, hl, false_and]
  unfold g1Act
  have hsum : ∀ r0 ∈ Finset.range (r + 1 + 1),
      ∑ l ∈ Finset.range (r + 1 + 1 - r0),
        ∑ h' ∈ Finset.range (r + 1 + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 + 1 - r0 - l - h'),
            (let b1 := r + 1 - r0 - l - h' - b0
             let β : Fin 2 → ℕ := ![b0, b1]
             let s : ℤ := 1 - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
             g1SymTaylorCoeff 1 (g1OpDq i) l h' β qt.1 *
               (g1WeylZ^[h'] (fun x => x.2 ^ s * g1ModIterQ β (g1ModPiece h r0) x)) qt) =
      if r0 = r then g1ModDq i (g1ModPiece h r) qt else 0 := by
    intro r0 hr0
    have hr0_le : r0 ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
    by_cases hrr : r0 = r
    · subst r0
      have h2 : r + 1 + 1 - r = 2 := by omega
      have h1 : r + 1 - r = 1 := by omega
      rw [h2]; simp only [h1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        show (2 : ℕ) - 1 = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl, hQ0]
      rcases sg3Fin2_cases i with rfl | rfl
      · simp [show (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 from by decide,
          show (![0, 1] : Fin 2 → ℕ) ≠ Pi.single 0 1 from by decide,
          show (![0, 0] : Fin 2 → ℕ) ≠ Pi.single 0 1 from by decide, g1ModIterQ]
      · simp [show (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 from by decide,
          show (![1, 0] : Fin 2 → ℕ) ≠ Pi.single 1 1 from by decide,
          show (![0, 0] : Fin 2 → ℕ) ≠ Pi.single 1 1 from by decide, g1ModIterQ]
    · simp only [hrr, ↓reduceIte]
      refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h' hh' => Finset.sum_eq_zero fun b0 hb0 => ?_
      rw [hQ0]
      have hne : ¬ (l = 0 ∧ h' = 0 ∧ ![b0, r + 1 - r0 - l - h' - b0] = Pi.single i 1) := by
        rintro ⟨rfl, rfl, hβ⟩
        have hb0_lt : b0 < r + 1 + 1 - r0 := by simpa using Finset.mem_range.mp hb0
        have hsum1 : b0 + (r + 1 - r0 - b0) = 1 := by
          have := congrFun hβ 0; have := congrFun hβ 1
          rcases sg3Fin2_cases i with rfl | rfl <;> simp at * <;> omega
        omega
      simp [hne]
  rw [Finset.sum_congr rfl hsum]
  simp [Finset.mem_range]

private lemma sg3OpP0_eval (deg : ℤ) (y p : F1Coord) :
    g1OpP0 deg y p = if deg = 1 then y 0 * p 0 else if deg = 0 then (1 / 2 : ℂ) else 0 := by
  have hprod : f1ZProd 0 1 g1OpZ g1OpDz deg y p = if deg = 1 then y 0 * p 0 else 0 := by
    unfold f1ZProd f1OfDrop
    have hToZ : f1ToDrop 0 g1OpZ = f1DropQ0 fun pt => pt.1 0 := by
      funext r y' p'; unfold f1ToDrop g1OpZ f1ZCoordY f1OfDrop
      have h1 : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have h2 : (0 - (0 - (r : ℤ))).toNat = r := by omega
      simp only [h1, ↓reduceIte, h2]
    have hToDz : f1ToDrop 1 g1OpDz = f1DropQ0 fun pt => pt.2 0 := by
      funext r y' p'; unfold f1ToDrop g1OpDz f1ZCoordP f1OfDrop
      have h1 : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
      have h2 : (1 - (1 - (r : ℤ))).toNat = r := by omega
      simp only [h1, ↓reduceIte, h2]
    rw [hToZ, hToDz]
    by_cases h1 : deg = 1
    · subst h1
      simp only [zero_add, le_refl, ↓reduceIte, sub_self, Int.toNat_zero,
        f1DropProd, Finset.sum_range_one, Nat.sub_zero, f1MultiSum, f1MultiFact,
        f1IterP, f1IterY, f1Piece, f1DropQ0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero,
        Nat.cast_one, mul_one, inv_one, one_mul, Function.iterate_zero, id_eq]
    · simp only [zero_add, h1, ↓reduceIte]
      by_cases hle : deg ≤ 1
      · simp only [hle, ↓reduceIte]
        set k := (1 - deg).toNat
        have hk : 1 ≤ k := by omega
        unfold f1DropProd
        refine Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun r2 _ => ?_
        by_cases hr1 : r1 = 0
        · subst hr1
          by_cases hr2 : r2 = 0
          · subst hr2
            unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
            dsimp only
            have hge1 : 1 ≤ ![a0, a1, k - 0 - 0 - a0 - a1] 0 + ![a0, a1, k - 0 - 0 - a0 - a1] 1 +
                ![a0, a1, k - 0 - 0 - a0 - a1] 2 := by
              have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; simp; omega
            have hDP_z : ∀ j : Fin 3, f1DP j (fun pt : F1PhasePt => pt.1 0) = fun _ => 0 := fun j =>
              funext fun x => by
                have hfd : HasFDerivAt (fun pt : F1PhasePt => pt.1 0) (sg3CoordYCLM 0) x := (sg3CoordYCLM 0).hasFDerivAt
                rw [sg3DP_eq, sg3DirD_apply (sg3DirP j) hfd]
                simp [sg3CoordYCLM, sg3DirP]
            have hp0 : f1Piece (f1DropQ0 fun pt => pt.1 0) 0 = fun pt => pt.1 0 := rfl
            rw [hp0]
            have hIterP0 : ∀ α : Fin 3 → ℕ, 1 ≤ α 0 + α 1 + α 2 →
                f1IterP α (fun pt : F1PhasePt => pt.1 0) = fun _ => 0 := by
              intro α hα; unfold f1IterP
              by_cases h0' : α 0 = 0
              · rw [h0', Function.iterate_zero, id_eq]
                by_cases h1' : α 1 = 0
                · obtain ⟨m2, hm2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
                  rw [h1', Function.iterate_zero, id_eq, hm2, Function.iterate_succ_apply, hDP_z 2]
                  simp only [sg3DP_eq_fun, sg3DirD_iter_zero]
                · obtain ⟨m1, hm1⟩ := Nat.exists_eq_succ_of_ne_zero h1'
                  rw [hm1, Function.iterate_succ_apply, hDP_z 1]
                  simp only [sg3DP_eq_fun, sg3DirD_iter_zero]
              · obtain ⟨m0, hm0⟩ := Nat.exists_eq_succ_of_ne_zero h0'
                rw [hm0, Function.iterate_succ_apply, hDP_z 0]
                simp only [sg3DP_eq_fun, sg3DirD_iter_zero]
            rw [hIterP0 _ hge1]; simp
          · unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only
            have h0 : f1Piece (f1DropQ0 fun pt => pt.2 0) r2 = fun _ => 0 := funext fun _ => by simp [f1Piece, f1DropQ0, hr2]
            rw [h0]; unfold f1IterY; simp only [sg3DY_eq_fun, sg3DirD_iter_zero, mul_zero]
        · unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          dsimp only
          have h0 : f1Piece (f1DropQ0 fun pt => pt.1 0) r1 = fun _ => 0 := funext fun _ => by simp [f1Piece, f1DropQ0, hr1]
          rw [h0]; unfold f1IterP; simp only [sg3DP_eq_fun, sg3DirD_iter_zero, mul_zero, zero_mul]
      · simp only [hle, ↓reduceIte]
  have hhalf : f1ZSmul (1 / 2 : ℂ) f1ZOne deg y p = if deg = 0 then (1 / 2 : ℂ) else 0 := by
    unfold f1ZSmul f1ZOne f1OfDrop f1DropOne
    by_cases h0 : deg = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      by_cases hle : deg ≤ 0
      · have hne : (0 - deg).toNat ≠ 0 := by omega
        simp only [hle, ↓reduceIte, hne, mul_zero]
      · simp only [hle, ↓reduceIte, mul_zero]
  unfold g1OpP0 f1ZAdd
  rw [hprod, hhalf]
  by_cases h1 : deg = 1
  · subst h1; simp
  · by_cases h0 : deg = 0
    · subst h0; simp
    · simp [h1, h0]

private lemma sg3Act_g1OpP0 (h : G1ModForm) (r : ℕ) (qt : G1ModPt) :
    g1Act 1 g1OpP0 h (r + 1) qt.1 qt.2 = g1WeylP0 (g1ModPiece h r) qt := by
  have hQ0 : ∀ (l h' : ℕ) (β : Fin 2 → ℕ),
      g1SymTaylorCoeff 1 g1OpP0 l h' β qt.1 =
        if l = 0 ∧ h' = 1 ∧ β = ![0, 0] then 1
        else if l = 1 ∧ h' = 0 ∧ β = ![0, 0] then (1 / 2 : ℂ) else 0 := by
    intro l h' β
    have hD_const : ∀ (v : F1PhasePt) (k : ℕ) (c : ℂ),
        (sg3DirD v)^[k] (fun _ : F1PhasePt => c) = fun _ => if k = 0 then c else 0 := by
      intro v k; induction k with
      | zero => intro c; rfl
      | succ k ih => intro c; rw [Function.iterate_succ_apply', ih c]; funext x; simp [sg3DirD]
    have hPieceP0 : f1ZPiece g1OpP0 (1 - (l : ℤ)) =
        if l = 0 then (fun pt : F1PhasePt => pt.1 0 * pt.2 0)
        else if l = 1 then (fun _ => (1 / 2 : ℂ)) else fun _ => 0 := by
      funext pt; unfold f1ZPiece; rw [sg3OpP0_eval]
      by_cases hl0 : l = 0
      · subst hl0; simp
      · by_cases hl1 : l = 1
        · subst hl1; simp
        · have hne1 : (1 : ℤ) - (l : ℤ) ≠ 1 := by omega
          have hne0 : (1 : ℤ) - (l : ℤ) ≠ 0 := by omega
          simp [hl0, hl1, hne1, hne0]
    unfold g1SymTaylorCoeff
    rw [hPieceP0]
    simp only [sg3DY_eq_fun, sg3DP_eq_fun]
    by_cases hl0 : l = 0
    · subst hl0
      simp only [↓reduceIte, true_and, zero_ne_one, false_and]
      have hfd : ∀ x : F1PhasePt, HasFDerivAt (fun z : F1PhasePt => z.1 0 * z.2 0)
          (x.1 0 • sg3CoordPCLM 0 + x.2 0 • sg3CoordYCLM 0) x := fun x =>
        (sg3CoordYCLM 0).hasFDerivAt.mul (sg3CoordPCLM 0).hasFDerivAt
      have hDP12 : ∀ j : Fin 3, j ≠ 0 →
          sg3DirD (sg3DirP j) (fun z : F1PhasePt => z.1 0 * z.2 0) = fun _ => 0 := fun j hj =>
        funext fun x => by
          rw [sg3DirD_apply (sg3DirP j) (hfd x)]
          rcases sg3Fin3_cases j with rfl | rfl | rfl
          · exact False.elim (hj rfl)
          · simp [sg3CoordPCLM, sg3CoordYCLM, sg3DirP]
          · simp [sg3CoordPCLM, sg3CoordYCLM, sg3DirP]
      have hDY0 : sg3DirD (sg3DirY 0) (fun z : F1PhasePt => z.1 0 * z.2 0) = fun x => x.2 0 :=
        funext fun x => by
          rw [sg3DirD_apply (sg3DirY 0) (hfd x)]
          simp [sg3CoordPCLM, sg3CoordYCLM, sg3DirY]
      cases hb1 : β 1 with
      | succ b1' =>
        rw [Function.iterate_succ_apply, hDP12 2 (by decide), sg3DirD_iter_zero, sg3DirD_iter_zero, sg3DirD_iter_zero]
        have hne : β ≠ ![0, 0] := fun heq => by have := congrFun heq 1; simp [hb1] at this
        simp [hne]
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        cases hb0 : β 0 with
        | succ b0' =>
          rw [Function.iterate_succ_apply, hDP12 1 (by decide), sg3DirD_iter_zero, sg3DirD_iter_zero]
          have hne : β ≠ ![0, 0] := fun heq => by have := congrFun heq 0; simp [hb0] at this
          simp [hne]
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          have hβ0 : β = ![0, 0] := by ext k; rcases sg3Fin2_cases k with rfl | rfl <;> simp [hb0, hb1]
          cases h' with
          | zero => simp [hβ0]
          | succ hh' =>
            rw [Function.iterate_succ_apply, hDY0]
            cases hh' with
            | zero => simp [hβ0]
            | succ hh'' =>
              rw [Function.iterate_succ_apply]
              have hDY0_p0 : sg3DirD (sg3DirY 0) (fun x : F1PhasePt => x.2 0) = fun _ => 0 :=
                funext fun x => by
                  have hfd' : HasFDerivAt (fun z : F1PhasePt => z.2 0) (sg3CoordPCLM 0) x := (sg3CoordPCLM 0).hasFDerivAt
                  rw [sg3DirD_apply (sg3DirY 0) hfd']
                  simp [sg3CoordPCLM, sg3DirY]
              rw [hDY0_p0, sg3DirD_iter_zero]; simp
    · by_cases hl1 : l = 1
      · subst hl1
        simp only [one_ne_zero, ↓reduceIte, false_and, true_and, hD_const]
        by_cases hcond : h' = 0 ∧ β = ![0, 0]
        · rcases hcond with ⟨rfl, rfl⟩; simp
        · simp only [hcond, ↓reduceIte]
          have hnot : ¬ (β 1 = 0 ∧ β 0 = 0 ∧ h' = 0) := fun ⟨h1, h0, hh⟩ =>
            hcond ⟨hh, by ext k; rcases sg3Fin2_cases k with rfl | rfl <;> simp [h0, h1]⟩
          by_cases hb1 : β 1 = 0
          · by_cases hb0 : β 0 = 0
            · have hh : h' ≠ 0 := fun hh => hnot ⟨hb1, hb0, hh⟩
              simp [hb1, hb0, hh]
            · simp [hb1, hb0]
          · simp [hb1]
      · simp only [hl0, hl1, ↓reduceIte, false_and, sg3DirD_iter_zero, mul_zero]
  unfold g1Act
  have hsum : ∀ r0 ∈ Finset.range (r + 1 + 1),
      ∑ l ∈ Finset.range (r + 1 + 1 - r0),
        ∑ h' ∈ Finset.range (r + 1 + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 + 1 - r0 - l - h'),
            (let b1 := r + 1 - r0 - l - h' - b0
             let β : Fin 2 → ℕ := ![b0, b1]
             let s : ℤ := 1 - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
             g1SymTaylorCoeff 1 g1OpP0 l h' β qt.1 *
               (g1WeylZ^[h'] (fun x => x.2 ^ s * g1ModIterQ β (g1ModPiece h r0) x)) qt) =
      if r0 = r then g1WeylP0 (g1ModPiece h r) qt else 0 := by
    intro r0 hr0
    have hr0_le : r0 ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
    by_cases hrr : r0 = r
    · subst r0
      have h2 : r + 1 + 1 - r = 2 := by omega
      have h1 : r + 1 - r = 1 := by omega
      rw [h2]
      simp only [h1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        show (2 : ℕ) - 1 = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl, hQ0]
      simp [g1WeylP0, g1ModIterQ,
        show (![1, 0] : Fin 2 → ℕ) ≠ ![0, 0] from by decide,
        show (![0, 1] : Fin 2 → ℕ) ≠ ![0, 0] from by decide, add_comm]
      rfl
    · simp only [hrr, ↓reduceIte]
      refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun h' hh' => Finset.sum_eq_zero fun b0 hb0 => ?_
      rw [hQ0]
      have hne1 : ¬ (l = 0 ∧ h' = 1 ∧ ![b0, r + 1 - r0 - l - h' - b0] = ![0, 0]) := by
        rintro ⟨rfl, rfl, hβ⟩
        have hb0_lt : b0 < r + 1 + 1 - r0 - 0 - 1 := Finset.mem_range.mp hb0
        have hb0_0 : b0 = 0 := congrFun hβ 0
        have hb1_0 : r + 1 - r0 - 0 - 1 - b0 = 0 := congrFun hβ 1
        omega
      have hne2 : ¬ (l = 1 ∧ h' = 0 ∧ ![b0, r + 1 - r0 - l - h' - b0] = ![0, 0]) := by
        rintro ⟨rfl, rfl, hβ⟩
        have hb0_lt : b0 < r + 1 + 1 - r0 - 1 - 0 := Finset.mem_range.mp hb0
        have hb0_0 : b0 = 0 := congrFun hβ 0
        have hb1_0 : r + 1 - r0 - 1 - 0 - b0 = 0 := congrFun hβ 1
        omega
      simp only [hne1, hne2, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl hsum]
  simp [Finset.mem_range]

/-- Core scalar rigidity lemma: any order-0 analytic normal form `h` on connected `g1ConeDom V`
annihilated by `P_0` and `D_{q^i}` is a constant multiple `c • u_0`. -/
private lemma sg3Kernel_scalar
    (hG1 : T_g_1_local_model_v1)
    {V : Set G1Q} (hV : IsOpen V) (hVconn : IsPreconnected V) (hVne : V.Nonempty)
    {h : G1ModForm} (hh : g1ModIsAnalytic 0 (g1ConeDom V) h)
    (hP0 : g1ModEqOn (g1ConeDom V) (g1Act 1 g1OpP0 h) g1ModZero)
    (hDq : ∀ i : Fin 2, g1ModEqOn (g1ConeDom V) (g1Act 1 (g1OpDq i) h) g1ModZero) :
    ∃ c : ℂ, g1ModEqOn (g1ConeDom V) h (g1ModSmul c g1ModGen) := by
  have hW : IsOpen (g1ConeDom V) := sg3ConeDom_isOpen hV
  have hW0 : ∀ qt ∈ g1ConeDom V, qt.2 ≠ 0 := fun _ hqt => hqt.2
  have hDt0 : ∀ r : ℕ, ∀ qt ∈ g1ConeDom V, g1ModDt (g1ModPiece h r) qt = 0 := by
    intro r qt hqt
    have h1 := hP0 (r + 1) qt hqt
    rw [sg3Act_g1OpP0] at h1
    have h2 := (hG1.1.1 (g1ConeDom V) (g1ModPiece h r) hW hW0 (hh.2.2.2.1 r).1 qt hqt).2.2.2.2
    rw [h2] at h1
    change -qt.2 * g1ModDt (g1ModPiece h r) qt = 0 at h1
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hqt.2)
  have hDq0 : ∀ (i : Fin 2) (r : ℕ), ∀ qt ∈ g1ConeDom V, g1ModDq i (g1ModPiece h r) qt = 0 := by
    intro i r qt hqt
    have h1 := hDq i (r + 1) qt hqt
    rwa [sg3Act_g1OpDq] at h1
  -- For r ≥ 1, Euler homogeneity -r * h_r = t * ∂_t h_r = 0 forces h_r = 0!
  have hr_zero : ∀ r : ℕ, 1 ≤ r → ∀ qt ∈ g1ConeDom V, h r qt.1 qt.2 = 0 := by
    intro r hr qt hqt
    have hhom : ∀ c : ℂ, c ≠ 0 → h r qt.1 (c * qt.2) = c ^ (-(r : ℤ)) * h r qt.1 qt.2 :=
      fun c hc => by
        have := (hh.2.2.2.1 r).2 qt hqt c hc
        simpa [g1ModPiece] using this
    have hLHS : HasDerivAt (fun c : ℂ => h r qt.1 (c * qt.2)) (qt.2 * g1ModDt (g1ModPiece h r) qt) 1 := by
      have h2 : HasDerivAt (fun c : ℂ => c * qt.2) qt.2 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).mul_const qt.2
      have hlin : HasDerivAt (fun c : ℂ => (qt.1, c * qt.2)) ((0 : G1Q), qt.2) 1 :=
        (hasDerivAt_const (1 : ℂ) qt.1).prodMk h2
      have hfd : HasFDerivAt (g1ModPiece h r) (fderiv ℂ (g1ModPiece h r) (qt.1, 1 * qt.2)) (qt.1, 1 * qt.2) := by
        simpa only [one_mul] using ((hh.2.2.2.1 r).1 qt hqt).differentiableAt.hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt (1 : ℂ) hlin
      have hsm : fderiv ℂ (g1ModPiece h r) qt (0, qt.2) = qt.2 * g1ModDt (g1ModPiece h r) qt := by
        have hv : ((0, qt.2) : G1ModPt) = qt.2 • sg3DirT := by ext <;> simp [sg3DirT]
        rw [hv, map_smul, smul_eq_mul]; rfl
      simpa only [one_mul, Function.comp_def, g1ModPiece, hsm] using hcomp
    have hRHS : HasDerivAt (fun c : ℂ => c ^ (-(r : ℤ)) * h r qt.1 qt.2) ((-(r : ℂ)) * h r qt.1 qt.2) 1 := by
      have hz := (hasDerivAt_zpow (-(r : ℤ)) (1 : ℂ) (Or.inl one_ne_zero)).mul_const (h r qt.1 qt.2)
      simpa using hz
    have hev : (fun c : ℂ => h r qt.1 (c * qt.2)) =ᶠ[𝓝 (1 : ℂ)]
        fun c : ℂ => c ^ (-(r : ℤ)) * h r qt.1 qt.2 :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds one_ne_zero) fun c hc => hhom c hc
    have heq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
    rw [hDt0 r qt hqt, mul_zero] at heq
    have hrne : (-(r : ℂ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp heq.symm).resolve_left hrne
  -- For r = 0, fderiv (h 0) = 0 on connected g1ConeDom V, so h 0 is constant!
  have hfd0 : ∀ qt ∈ g1ConeDom V, fderiv ℂ (g1ModPiece h 0) qt = 0 := by
    intro qt hqt
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 0 • sg3DirQ 0 + v.1 1 • sg3DirQ 1 + v.2 • sg3DirT := by
      ext
      · rename_i k; rcases sg3Fin2_cases k with rfl | rfl <;> simp [sg3DirQ, sg3DirT]
      · simp [sg3DirQ, sg3DirT]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
    change v.1 0 * g1ModDq 0 (g1ModPiece h 0) qt + v.1 1 * g1ModDq 1 (g1ModPiece h 0) qt +
      v.2 * g1ModDt (g1ModPiece h 0) qt = 0
    rw [hDq0 0 0 qt hqt, hDq0 1 0 qt hqt, hDt0 0 qt hqt]; ring
  obtain ⟨q0, hq0⟩ := hVne
  have hWconn : IsPreconnected (g1ConeDom V) := hVconn.prod sg3Complex_ne_zero_preconnected
  have hconst := sg3Const_of_fderiv_zero hW hWconn (hh.2.2.2.1 0).1 hfd0 (show (q0, (1 : ℂ)) ∈ g1ConeDom V from ⟨hq0, one_ne_zero⟩)
  refine ⟨h 0 q0 1, fun r qt hqt => ?_⟩
  cases r with
  | zero =>
    unfold g1ModSmul g1ModGen
    simpa [g1ModPiece] using hconst qt hqt
  | succ r' =>
    unfold g1ModSmul g1ModGen; simp [hr_zero (r' + 1) (Nat.succ_pos r') qt hqt]

/-! ### 1. Clause (1): Relative Canonical Comparison, Cone Half-Form Descent, and Base-Line Twist -/

private lemma sg3Part1 :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
      (D : Matrix (Fin n) (Fin n) ℂ),
      (g3SubmersionJac A B D).det = A.det * D.det) ∧
    (∀ (J : Matrix (Fin 2) (Fin 2) ℂ) (a0 a1 : ℂ),
      (g3ConeFormMatrix J a0 a1).det = J.det) ∧
    (∀ (ι X S : Type) (p : X → S) (O : ι → ι → Set X) (O3 : ι → ι → ι → Set X)
      (s κFS : ι → ι → X → ℂ) (κSB : ι → ι → S → ℂ),
      g3IsRelativeHalfRoot O O3 s κFS →
      (∀ i j, ∀ x ∈ O i j, κSB i j (p x) ≠ 0) →
      (∀ i, ∀ x ∈ O i i, κSB i i (p x) = 1) →
      (∀ i j k, ∀ x ∈ O3 i j k, κSB i j (p x) * κSB j k (p x) = κSB i k (p x)) →
      let κFB : ι → ι → X → ℂ := fun i j x => κFS i j x * κSB i j (p x)
      g3IsCocycle O O3 κFB ∧ g3HasCanonicalBaseComp p O κFB κFS κSB) ∧
    (∃ (ι X S : Type) (p : X → S) (O : ι → ι → Set X) (O3 : ι → ι → ι → Set X)
      (s cInv κFS : ι → ι → X → ℂ) (β : ι → ι → S → ℂ),
      g3IsRelativeHalfRoot O O3 s κFS ∧
      g3IsCocycle O O3 cInv ∧
      g3IsBaseLineTwist p O s cInv β ∧
      ∃ i j x, x ∈ O i j ∧ β i j (p x) ≠ 1 ∧ s i j x ≠ cInv i j x) := by
  refine ⟨fun m n A B D => Matrix.det_fromBlocks_zero₂₁ A B D,
    fun J a0 a1 => by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp [g3ConeFormMatrix],
    ?_, ?_⟩
  · intro ι X S p O O3 s κFS κSB hroot hSB0 hSB1 hSB3
    refine ⟨⟨fun i j x hx => mul_ne_zero (hroot.2.1.1 i j x hx) (hSB0 i j x hx),
      fun i x hx => by simp [hroot.2.1.2.1 i x hx, hSB1 i x hx],
      fun i j k x hx => by
        dsimp only
        rw [← hroot.2.1.2.2 i j k x hx, ← hSB3 i j k x hx]; ring⟩,
      fun _ _ _ _ => rfl⟩
  · let β : Bool → Bool → ℂ → ℂ := fun i j _ =>
      if i = j then 1 else if i = false then 2 else (2 : ℂ)⁻¹
    let s : Bool → Bool → (G1Q × ℂ) → ℂ := fun i j x => β i j x.2
    let cInv : Bool → Bool → (G1Q × ℂ) → ℂ := fun _ _ _ => 1
    let κFS : Bool → Bool → (G1Q × ℂ) → ℂ := fun i j x => (β i j x.2) ^ 2
    refine ⟨Bool, G1Q × ℂ, ℂ, Prod.snd, fun _ _ => Set.univ, fun _ _ _ => Set.univ,
      s, cInv, κFS, β, ?_, ?_, fun _ _ _ _ => by simp [s, cInv],
      false, true, (![0, 0], 0), trivial, by norm_num [β], by norm_num [s, β, cInv]⟩
    · refine ⟨⟨fun i j _ _ => by cases i <;> cases j <;> norm_num [s, β],
        fun i _ _ => by cases i <;> simp [s, β],
        fun i j k _ _ => by cases i <;> cases j <;> cases k <;> norm_num [s, β]⟩,
        ⟨fun i j _ _ => by cases i <;> cases j <;> norm_num [κFS, β],
        fun i _ _ => by cases i <;> simp [κFS, β],
        fun i j k _ _ => by cases i <;> cases j <;> cases k <;> norm_num [κFS, β]⟩,
        fun _ _ _ _ => rfl⟩
    · exact ⟨fun _ _ _ _ => one_ne_zero, fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1⟩

/-! ### 2. Clause (2): Moving Sky Graph Flattening and Tangent Flattened Overlap Generator -/

private lemma sg3FlattenGen_adj_aux
    {V : Set G1Q} (hV : IsOpen V) {df_da : G1Q → ℂ} (hdf : AnalyticOnNhd ℂ df_da V) :
    let W_y : Set F1Coord := {y | ![y 1, y 2] ∈ V}
    ∀ (α : Fin 3 → ℕ), 1 ≤ α 0 + α 1 + α 2 →
      ∀ pt : F1PhasePt, pt.1 ∈ W_y →
        f1IterP α (f1IterY α (f1NegMom fun x => -df_da (g1BaseQ x) * x.2 0)) pt = 0 := by
  intro W_y α hα pt hpt
  have hWy : IsOpen W_y := by
    have hc : Continuous (fun y : F1Coord => (![y 1, y 2] : G1Q)) := continuous_pi fun i => by
      rcases sg3Fin2_cases i with rfl | rfl
      · exact continuous_apply 1
      · exact continuous_apply 2
    exact hV.preimage hc
  have hWprod : IsOpen (W_y ×ˢ (Set.univ : Set F1Coord)) := hWy.prod isOpen_univ
  have hneg : f1NegMom (fun x : F1PhasePt => -df_da (g1BaseQ x) * x.2 0) =
      fun x : F1PhasePt => df_da ![x.1 1, x.1 2] * x.2 0 := funext fun x => by
    simp only [f1NegMom, g1BaseQ, Pi.neg_apply]; ring
  rw [hneg]
  have hG0_ana : AnalyticOnNhd ℂ (fun y : F1Coord => df_da ![y 1, y 2]) W_y := by
    intro y hy
    have hmap : AnalyticAt ℂ (fun z : F1Coord => (![z 1, z 2] : G1Q)) y :=
      AnalyticAt.pi fun i => by
        rcases sg3Fin2_cases i with rfl | rfl
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (1 : Fin 3)).analyticAt y
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (2 : Fin 3)).analyticAt y
    exact (hdf ![y 1, y 2] hy).comp (g := df_da) (f := fun z : F1Coord => (![z 1, z 2] : G1Q)) hmap
  -- f1DY j preserves the class {x ↦ G(x.1) * x.2 0 | G analytic on W_y}, on W_y × Set.univ!
  have hDY_step : ∀ (j : Fin 3) (G : F1Coord → ℂ), AnalyticOnNhd ℂ G W_y →
      ∃ G' : F1Coord → ℂ, AnalyticOnNhd ℂ G' W_y ∧
        Set.EqOn (f1DY j (fun x : F1PhasePt => G x.1 * x.2 0)) (fun x => G' x.1 * x.2 0)
          (W_y ×ˢ Set.univ) := by
    intro j G hG
    let G' : F1Coord → ℂ := fun y => fderiv ℂ G y (Pi.single j 1)
    let ev : (F1Coord →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : F1Coord)
    have hG'A : AnalyticOnNhd ℂ G' W_y := fun y hy =>
      (ev.analyticAt (fderiv ℂ G y)).comp (f := fderiv ℂ G) (hG y hy).fderiv
    refine ⟨G', hG'A, fun x hx => ?_⟩
    have hfdG : HasFDerivAt (fun z : F1PhasePt => G z.1)
        ((fderiv ℂ G x.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) x :=
      (hG x.1 hx.1).differentiableAt.hasFDerivAt.comp x (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
    have hfd := hfdG.mul (sg3CoordPCLM 0).hasFDerivAt
    change HasFDerivAt (fun z : F1PhasePt => G z.1 * z.2 0) _ x at hfd
    rw [sg3DY_eq, sg3DirD_apply (sg3DirY j) hfd]
    simp [sg3DirY, sg3CoordPCLM, G']; ring
  have hDY_iter : ∀ (j : Fin 3) (k : ℕ) (G : F1Coord → ℂ), AnalyticOnNhd ℂ G W_y →
      ∃ G' : F1Coord → ℂ, AnalyticOnNhd ℂ G' W_y ∧
        Set.EqOn ((f1DY j)^[k] (fun x : F1PhasePt => G x.1 * x.2 0)) (fun x => G' x.1 * x.2 0)
          (W_y ×ˢ Set.univ) := by
    intro j k
    induction k with
    | zero => intro G hG; exact ⟨G, hG, fun _ _ => rfl⟩
    | succ k ih =>
      intro G hG
      obtain ⟨G1, hG1, hEq1⟩ := ih G hG
      obtain ⟨G2, hG2, hEq2⟩ := hDY_step j G1 hG1
      refine ⟨G2, hG2, fun x hx => ?_⟩
      rw [Function.iterate_succ_apply', sg3DY_eq, sg3DirD_congr (sg3DirY j) hWprod hEq1 hx, ← sg3DY_eq]
      exact hEq2 hx
  have hDP12_zero : ∀ (j : Fin 3), j ≠ 0 → ∀ (G : F1Coord → ℂ), AnalyticOnNhd ℂ G W_y →
      Set.EqOn (sg3DirD (sg3DirP j) (fun x : F1PhasePt => G x.1 * x.2 0)) (fun _ => 0) (W_y ×ˢ Set.univ) := by
    intro j hj G hG x hx
    have hfdG : HasFDerivAt (fun z : F1PhasePt => G z.1)
        ((fderiv ℂ G x.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) x :=
      (hG x.1 hx.1).differentiableAt.hasFDerivAt.comp x (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
    have hfd := hfdG.mul (sg3CoordPCLM 0).hasFDerivAt
    change HasFDerivAt (fun z : F1PhasePt => G z.1 * z.2 0) _ x at hfd
    rw [sg3DirD_apply (sg3DirP j) hfd]
    rcases sg3Fin3_cases j with rfl | rfl | rfl
    · exact False.elim (hj rfl)
    · simp [sg3DirP, sg3CoordPCLM]
    · simp [sg3DirP, sg3CoordPCLM]
  have hKill_P : ∀ (g : F1PhasePt → ℂ), Set.EqOn g (fun _ => 0) (W_y ×ˢ Set.univ) →
      f1IterP α g pt = 0 := by
    intro g hg
    unfold f1IterP; simp only [sg3DP_eq_fun]
    have h1 := sg3DirD_iter_congr (sg3DirP 0) (α 0) hWprod hg
    have h2 := sg3DirD_iter_congr (sg3DirP 1) (α 1) hWprod h1
    have h3 := sg3DirD_iter_congr (sg3DirP 2) (α 2) hWprod h2
    rw [h3 ⟨hpt, trivial⟩, sg3DirD_iter_zero, sg3DirD_iter_zero, sg3DirD_iter_zero]
  by_cases ha0 : α 0 = 0
  · obtain ⟨G1, hG1, hEq1⟩ := hDY_iter 1 (α 1) (fun y => df_da ![y 1, y 2]) hG0_ana
    obtain ⟨G2, hG2, hEq2⟩ := hDY_iter 2 (α 2) G1 hG1
    have hY_eq : Set.EqOn (f1IterY α (fun x : F1PhasePt => df_da ![x.1 1, x.1 2] * x.2 0))
        (fun x => G2 x.1 * x.2 0) (W_y ×ˢ Set.univ) := by
      intro x hx
      unfold f1IterY; rw [ha0, Function.iterate_zero, id_eq]
      simp only [sg3DY_eq_fun] at hEq1 hEq2 ⊢
      rw [sg3DirD_iter_congr (sg3DirY 2) (α 2) hWprod hEq1 hx]
      exact hEq2 hx
    by_cases ha1 : α 1 = 0
    · obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
      unfold f1IterP; rw [ha0, ha1, hk2]
      simp only [Function.iterate_zero, id_eq, sg3DP_eq_fun]
      rw [sg3DirD_iter_congr (sg3DirP 2) (k2 + 1) hWprod hY_eq ⟨hpt, trivial⟩, Function.iterate_succ_apply]
      have hz := hDP12_zero 2 (by decide) G2 hG2
      rw [sg3DirD_iter_congr (sg3DirP 2) k2 hWprod hz ⟨hpt, trivial⟩, sg3DirD_iter_zero]
    · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero ha1
      unfold f1IterP; rw [ha0, hk1]
      simp only [Function.iterate_zero, id_eq, sg3DP_eq_fun]
      have h1 : Set.EqOn ((sg3DirD (sg3DirP 1))^[k1 + 1]
            (f1IterY α (fun x : F1PhasePt => df_da ![x.1 1, x.1 2] * x.2 0)))
          (fun _ => 0) (W_y ×ˢ Set.univ) := fun x hx => by
        rw [sg3DirD_iter_congr (sg3DirP 1) (k1 + 1) hWprod hY_eq hx, Function.iterate_succ_apply]
        have hz := hDP12_zero 1 (by decide) G2 hG2
        rw [sg3DirD_iter_congr (sg3DirP 1) k1 hWprod hz hx, sg3DirD_iter_zero]
      rw [sg3DirD_iter_congr (sg3DirP 2) (α 2) hWprod h1 ⟨hpt, trivial⟩, sg3DirD_iter_zero]
  · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    have hY0_0 : Set.EqOn (sg3DirD (sg3DirY 0) (fun x : F1PhasePt => df_da ![x.1 1, x.1 2] * x.2 0))
        (fun _ => 0) (W_y ×ˢ Set.univ) := by
      intro x hx
      let Lq : F1PhasePt →L[ℂ] G1Q :=
        ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then sg3CoordYCLM 1 else sg3CoordYCLM 2
      have hmap : HasFDerivAt (fun z : F1PhasePt => (![z.1 1, z.1 2] : G1Q)) Lq x :=
        hasFDerivAt_pi.mpr fun i => by
          rcases sg3Fin2_cases i with rfl | rfl
          · change HasFDerivAt (fun z : F1PhasePt => z.1 1)
              (if (0 : Fin 2) = 0 then sg3CoordYCLM 1 else sg3CoordYCLM 2) x
            simp only [↓reduceIte]
            exact (sg3CoordYCLM 1).hasFDerivAt
          · change HasFDerivAt (fun z : F1PhasePt => z.1 2)
              (if (1 : Fin 2) = 0 then sg3CoordYCLM 1 else sg3CoordYCLM 2) x
            simp only [one_ne_zero, ↓reduceIte]
            exact (sg3CoordYCLM 2).hasFDerivAt
      have hfd := ((hdf ![x.1 1, x.1 2] hx.1).differentiableAt.hasFDerivAt.comp x hmap).mul
        (sg3CoordPCLM 0).hasFDerivAt
      change HasFDerivAt (fun z : F1PhasePt => df_da ![z.1 1, z.1 2] * z.2 0) _ x at hfd
      rw [sg3DirD_apply (sg3DirY 0) hfd]
      have hv0 : Lq (sg3DirY 0) = 0 := by
        ext i; rcases sg3Fin2_cases i with rfl | rfl <;> simp [Lq, sg3CoordYCLM, sg3DirY]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hv0, map_zero]
      simp [sg3CoordPCLM, sg3DirY]
    refine hKill_P _ fun x hx => ?_
    unfold f1IterY; rw [hk0]; simp only [sg3DY_eq_fun]
    have h1 : Set.EqOn ((sg3DirD (sg3DirY 0))^[k0 + 1] (fun z : F1PhasePt => df_da ![z.1 1, z.1 2] * z.2 0))
        (fun _ => 0) (W_y ×ˢ Set.univ) := fun z hz => by
      rw [Function.iterate_succ_apply, sg3DirD_iter_congr (sg3DirY 0) k0 hWprod hY0_0 hz, sg3DirD_iter_zero]
    have h2 := sg3DirD_iter_congr (sg3DirY 1) (α 1) hWprod h1
    have h3 := sg3DirD_iter_congr (sg3DirY 2) (α 2) hWprod h2
    rw [h3 hx, sg3DirD_iter_zero, sg3DirD_iter_zero]

private lemma sg3Part2 (hF1 : T_f_1_local_model_v1) :
    (∀ (V : Set G1Q) (f : G1Q → ℂ),
      IsOpen V → AnalyticOnNhd ℂ f V →
      (∀ pt ∈ g3GraphSet V f, g3FlattenPhase f pt ∈ g1Lambda0Set ∧ g1BaseQ (g3FlattenPhase f pt) ∈ V) ∧
      (∀ pt : F1PhasePt, g1BaseQ pt ∈ V →
        g3FlattenPhase (-f) (g3FlattenPhase f pt) = pt ∧
        g3FlattenPhase f (g3FlattenPhase (-f) pt) = pt) ∧
      (∀ pt ∈ g1Lambda0Set, g1BaseQ pt ∈ V → g3FlattenPhase (-f) pt ∈ g3GraphSet V f) ∧
      (∀ pt : F1PhasePt, g1BaseQ pt ∈ V → ∀ dz dq0 dq1 : ℂ,
        let pt' := g3FlattenPhase f pt
        let dz' := dz - g1ModDq 0 (fun qt => f qt.1) (g1BaseQ pt, 1) * dq0 -
          g1ModDq 1 (fun qt => f qt.1) (g1BaseQ pt, 1) * dq1
        pt'.2 0 * dz' + pt'.2 1 * dq0 + pt'.2 2 * dq1 =
          pt.2 0 * dz + pt.2 1 * dq0 + pt.2 2 * dq1)) ∧
    (∀ (V : Set G1Q) (rZ rTheta : ℝ) (df_da : G1Q → ℂ),
      IsOpen V → 0 < rZ → 0 < rTheta → AnalyticOnNhd ℂ df_da V →
      let U := g1Tube V rZ rTheta
      f1ZIsAnalytic 1 U (g3FlattenGen df_da) ∧
      f1ZEqOn U (f1ZAdjoint 1 (g3FlattenGen df_da)) (f1ZSmul (-1) (g3FlattenGen df_da))) ∧
    (∀ (D_a : Set ℂ) (V_i V_j : Set G1Q) (rZ_i rTheta_i rZ_j rTheta_j : ℝ)
      (U_jCurv U_iCurv : Set F1PhasePt)
      (L_i L_jInv φ_ij : ℂ → F1ZSym → F1ZSym)
      (EL_i EL_jInv Eφ_ij : ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (A_i A_j B_ij : ℂ → F1ZSym),
      IsOpen D_a → IsOpen V_i → IsOpen V_j →
      0 < rZ_i → 0 < rTheta_i → 0 < rZ_j → 0 < rTheta_j →
      let U_i := g1Tube V_i rZ_i rTheta_i
      let U_j := g1Tube V_j rZ_j rTheta_j
      let ψ : ℂ → F1ZSym → F1ZSym := fun a => g3FlattenedMap (L_i a) (L_jInv a) (φ_ij a)
      let Bflat : ℂ → F1ZSym := fun a => g3FlatGenerator (A_i a) (A_j a) (B_ij a) (L_i a) (ψ a)
      (∀ a ∈ D_a,
        f1IsLocalOpMap U_j U_jCurv (L_jInv a) (EL_jInv a) ∧
        f1IsLocalOpMap U_jCurv U_iCurv (φ_ij a) (Eφ_ij a) ∧
        f1IsLocalOpMap U_iCurv U_i (L_i a) (EL_i a) ∧
        f1ZIsAnalytic 1 U_i (A_i a) ∧ f1ZEqOn U_i (f1ZAdjoint 1 (A_i a)) (f1ZSmul (-1) (A_i a)) ∧
        f1ZIsAnalytic 1 U_j (A_j a) ∧ f1ZEqOn U_j (f1ZAdjoint 1 (A_j a)) (f1ZSmul (-1) (A_j a)) ∧
        f1ZIsAnalytic 1 U_iCurv (B_ij a) ∧ f1ZEqOn U_iCurv (f1ZAdjoint 1 (B_ij a)) (f1ZSmul (-1) (B_ij a))) →
      (∀ a ∈ D_a,
        f1ZIsAnalytic 1 U_i (Bflat a) ∧
        f1ZEqOn U_i (f1ZAdjoint 1 (Bflat a)) (f1ZSmul (-1) (Bflat a))) ∧
      (∀ a ∈ D_a, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_j P →
        let Q1 : ℂ → F1ZSym := fun u => L_jInv u P
        let Q2 : ℂ → F1ZSym := fun u => φ_ij u (Q1 u)
        (∀ deg, ∀ pt ∈ U_jCurv,
          deriv (fun u => Q1 u deg pt.1 pt.2) a =
            f1ZSmul (-1) (L_jInv a (f1ZComm 1 m (A_j a) P)) deg pt.1 pt.2) →
        (∀ deg, ∀ pt ∈ U_iCurv,
          deriv (fun u => Q2 u deg pt.1 pt.2) a =
            f1ZAdd (f1ZComm 1 m (B_ij a) (Q2 a))
              (φ_ij a (fun d y p => deriv (fun u => Q1 u d y p) a)) deg pt.1 pt.2) →
        (∀ deg, ∀ pt ∈ U_i,
          deriv (fun u => L_i u (Q2 u) deg pt.1 pt.2) a =
            f1ZAdd (f1ZComm 1 m (A_i a) (L_i a (Q2 a)))
              (L_i a (fun d y p => deriv (fun u => Q2 u d y p) a)) deg pt.1 pt.2) →
        ∀ deg, ∀ pt ∈ U_i,
          deriv (fun u => ψ u P deg pt.1 pt.2) a =
            f1ZComm 1 m (Bflat a) (ψ a P) deg pt.1 pt.2) ∧
      (∀ a ∈ D_a, ∀ (ψ_rel : ℂ → F1ZSym → F1ZSym),
        (∀ u ∈ D_a, ∀ pt ∈ U_i ∩ g1Lambda0Set, f1Principal 0 (ψ_rel u g1OpZ) pt = 0) →
        f1ZEqOn U_i (ψ_rel a g1OpZ) g1OpZ →
        (∀ pt ∈ U_i ∩ g1Lambda0Set,
          deriv (fun u => ψ_rel u g1OpZ 0 pt.1 pt.2) a =
            f1ZComm 1 0 (Bflat a) (ψ_rel a g1OpZ) 0 pt.1 pt.2) →
        g2IsTangentSkewOp U_i (Bflat a))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (2.1) g3FlattenPhase
    intro V f _hV hf
    have hDq_neg : ∀ (k : Fin 2) (q : G1Q), q ∈ V →
        g1ModDq k (fun qt => (-f) qt.1) (q, 1) = -g1ModDq k (fun qt => f qt.1) (q, 1) := by
      intro k q hq
      have hfd : DifferentiableAt ℂ (fun qt : G1ModPt => f qt.1) (q, 1) :=
        ((hf q hq).comp analyticAt_fst).differentiableAt
      unfold g1ModDq
      have hfn : (fun qt : G1ModPt => (-f) qt.1) = -(fun qt : G1ModPt => f qt.1) := rfl
      rw [hfn, fderiv_neg]
      simp
    have hbase : ∀ (g : G1Q → ℂ) (pt : F1PhasePt), g1BaseQ (g3FlattenPhase g pt) = g1BaseQ pt := by
      intro g pt; ext i; rcases sg3Fin2_cases i with rfl | rfl <;> rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro pt ⟨ht, hqV, hz, hξ1, hξ2⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [hbase]; exact hqV⟩
      · unfold g3FlattenPhase; simp [hz]
      · unfold g3FlattenPhase; simp [hξ1]
      · unfold g3FlattenPhase; simp [hξ2]
      · unfold g3FlattenPhase; simpa using ht
    · intro pt hqV
      refine ⟨?_, ?_⟩
      · apply Prod.ext <;> (ext i; rcases sg3Fin3_cases i with rfl | rfl | rfl)
        · conv_lhs => rw [g3FlattenPhase]
          rw [hbase]; simp only [g3FlattenPhase, Matrix.cons_val_zero, Pi.neg_apply]; ring
        · rfl
        · rfl
        · rfl
        · conv_lhs => rw [g3FlattenPhase]
          rw [hbase]; simp only [g3FlattenPhase, Matrix.cons_val_zero, Matrix.cons_val_one, hDq_neg 0 _ hqV]; ring
        · conv_lhs => rw [g3FlattenPhase]
          rw [hbase]; simp only [g3FlattenPhase, Matrix.cons_val_zero, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hDq_neg 1 _ hqV]; ring
      · apply Prod.ext <;> (ext i; rcases sg3Fin3_cases i with rfl | rfl | rfl)
        · conv_lhs => rw [g3FlattenPhase]
          rw [hbase]; simp only [g3FlattenPhase, Matrix.cons_val_zero, Pi.neg_apply]; ring
        · rfl
        · rfl
        · rfl
        · conv_lhs => rw [g3FlattenPhase]
          rw [hbase]; simp only [g3FlattenPhase, Matrix.cons_val_zero, Matrix.cons_val_one, hDq_neg 0 _ hqV]; ring
        · conv_lhs => rw [g3FlattenPhase]
          rw [hbase]; simp only [g3FlattenPhase, Matrix.cons_val_zero, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hDq_neg 1 _ hqV]; ring
    · intro pt ⟨hz, hξ1, hξ2, ht⟩ hqV
      refine ⟨by simpa [g3FlattenPhase] using ht, by rw [hbase]; exact hqV, ?_, ?_, ?_⟩
      · rw [hbase]; unfold g3FlattenPhase; simp only [Matrix.cons_val_zero, hz, Pi.neg_apply]; ring
      · rw [hbase]; unfold g3FlattenPhase; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hξ1, hDq_neg 0 _ hqV]; ring
      · rw [hbase]; unfold g3FlattenPhase; simp only [Matrix.cons_val_zero, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hξ2, hDq_neg 1 _ hqV]; ring
    · intro pt _ dz dq0 dq1
      unfold g3FlattenPhase; simp; ring
  · -- (2.2) g3FlattenGen
    intro V rZ rTheta df_da hV _hrZ _hrTheta hdf
    let U := g1Tube V rZ rTheta
    have hU : IsOpen U := sg3Tube_isOpen hV
    have hUc : f1IsConic U := sg3Tube_isConic
    let H : F1PhasePt → ℂ := fun pt => -df_da (g1BaseQ pt) * pt.2 0
    have hHA : AnalyticOnNhd ℂ H U := by
      intro pt hpt
      have hmap : AnalyticAt ℂ g1BaseQ pt := AnalyticAt.pi fun i => by
        rcases sg3Fin2_cases i with rfl | rfl
        · exact (sg3CoordYCLM 1).analyticAt pt
        · exact (sg3CoordYCLM 2).analyticAt pt
      exact ((hdf (g1BaseQ pt) hpt.2.1).comp hmap).neg.mul ((sg3CoordPCLM 0).analyticAt pt)
    have hToDrop : f1ToDrop 1 (g3FlattenGen df_da) = f1DropQ0 H := by
      funext r y p; unfold f1ToDrop g3FlattenGen f1OfDrop
      have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
      have htn : (1 - (1 - (r : ℤ))).toNat = r := by omega
      simp only [hle, ↓reduceIte, htn]; rfl
    refine ⟨?_, ?_⟩
    · refine ⟨fun deg hd y p => by unfold g3FlattenGen f1OfDrop; simp [not_le.mpr hd],
        hU, hUc, ?_, ?_⟩
      · intro r; rw [hToDrop]
        cases r with
        | zero =>
          have h0 : f1Piece (f1DropQ0 H) 0 = H := funext fun _ => rfl
          rw [h0]
          exact ⟨hHA, fun pt _ c _ => by simp [H, g1BaseQ, Pi.smul_apply, smul_eq_mul]; ring⟩
        | succ r' =>
          have hs : f1Piece (f1DropQ0 H) (r' + 1) = fun _ => 0 := funext fun _ => rfl
          rw [hs]
          exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      · intro K hK hKU; rw [hToDrop]
        by_cases hKne : K.Nonempty
        · obtain ⟨qMax, _, hqMax⟩ := hK.exists_isMaxOn hKne (hHA.continuousOn.mono hKU).norm
          refine ⟨‖H qMax‖, 1, norm_nonneg _, zero_lt_one, fun r pt hpt => ?_⟩
          cases r with
          | zero => simpa [f1DropQ0] using hqMax hpt
          | succ r' => simp [f1DropQ0]; positivity
        · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
          exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ h => False.elim h⟩
    · intro deg pt hpt
      unfold f1ZAdjoint f1ZSmul
      rw [hToDrop]
      unfold g3FlattenGen f1OfDrop
      by_cases hd : deg ≤ 1
      · simp only [hd, ↓reduceIte]
        set k := (1 - deg).toNat
        cases k with
        | zero =>
          unfold f1DropAdjoint f1MultiSum f1IterP f1IterY f1NegMom f1Piece f1DropQ0
          simp [H, f1MultiFact, g1BaseQ]
        | succ k' =>
          have h0 : f1DropQ0 H (k' + 1) pt.1 pt.2 = 0 := by simp [f1DropQ0]
          rw [h0, mul_zero]
          unfold f1DropAdjoint
          refine Finset.sum_eq_zero fun r hr => ?_
          by_cases hr0 : r = 0
          · subst hr0
            have hpiece : f1Piece (f1DropQ0 H) 0 = H := funext fun x => by simp [f1Piece, f1DropQ0]
            rw [hpiece, Nat.sub_zero]
            unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
            dsimp only
            have hge1 : 1 ≤ ![a0, a1, k' + 1 - a0 - a1] 0 + ![a0, a1, k' + 1 - a0 - a1] 1 +
                ![a0, a1, k' + 1 - a0 - a1] 2 := by
              have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; simp; omega
            rw [sg3FlattenGen_adj_aux hV hdf _ hge1 pt hpt.2.1, mul_zero]
          · have hpiece : f1Piece (f1DropQ0 H) r = fun _ => 0 := funext fun x => by simp [f1Piece, f1DropQ0, hr0]
            rw [hpiece]
            unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only
            have hneg0 : f1NegMom (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := rfl
            rw [hneg0]; unfold f1IterP f1IterY; simp only [sg3DY_eq_fun, sg3DP_eq_fun, sg3DirD_iter_zero, mul_zero]
      · simp [hd]
  · -- (2.3) Bflat analyticity, skew-adjointness, derivation identity, and tangency from Λ_0
    intro D_a V_i V_j rZ_i rTheta_i rZ_j rTheta_j U_jCurv U_iCurv L_i L_jInv φ_ij EL_i EL_jInv Eφ_ij A_i A_j B_ij
      hDa hVi hVj _hrZi _hrTi _hrZj _hrTj U_i U_j ψ Bflat hData
    have hUi_open : IsOpen U_i := sg3Tube_isOpen hVi
    have hUi_conic : f1IsConic U_i := sg3Tube_isConic
    have hF1_cl := hF1.2.2.2.2.2.2.2.2.2.2.1
    have hF1_alg := hF1.2.2.2.2.2.2.2.2.2.2.2
    -- Helper: f1IsLocalOpMap preserves f1ZSub and f1ZComm
    have hMap_sub : ∀ {D1 D2 : Set F1PhasePt} {Φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)},
        f1IsLocalOpMap D1 D2 Φ E → ∀ P Q, f1ZEqOn D2 (Φ (f1ZSub P Q)) (f1ZSub (Φ P) (Φ Q)) := by
      intro D1 D2 Φ E hM P Q deg x hx
      have hsub : f1ZEqOn D1 (f1ZSub P Q) (f1ZAdd P (f1ZSmul (-1) Q)) :=
        fun d y _ => by unfold f1ZSub f1ZAdd f1ZSmul; ring
      rw [hM.1 _ _ hsub deg x hx, hM.2.2.1 P _ deg x hx]
      unfold f1ZAdd f1ZSub
      rw [hM.2.2.2.1 (-1) Q deg x hx]
      unfold f1ZSmul; ring
    have hMap_comm : ∀ {D1 D2 : Set F1PhasePt} {Φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)},
        f1IsLocalOpMap D1 D2 Φ E → ∀ (m n : ℤ) (P Q : F1ZSym),
        f1ZIsAnalytic m D1 P → f1ZIsAnalytic n D1 Q →
        f1ZEqOn D2 (Φ (f1ZComm m n P Q)) (f1ZComm m n (Φ P) (Φ Q)) := by
      intro D1 D2 Φ E hM m n P Q hP hQ deg x hx
      unfold f1ZComm
      rw [hMap_sub hM _ _ deg x hx]
      unfold f1ZSub
      rw [hM.2.2.2.2.2.1 m n P Q hP hQ deg x hx, hM.2.2.2.2.2.1 n m Q P hQ hP deg x hx]
    have hBflat_core : ∀ a ∈ D_a,
        f1ZIsAnalytic 1 U_i (Bflat a) ∧
        f1ZEqOn U_i (f1ZAdjoint 1 (Bflat a)) (f1ZSmul (-1) (Bflat a)) := by
      intro a ha
      obtain ⟨hLj, hφ, hLi, hAi, hAi_sk, hAj, hAj_sk, hBij, hBij_sk⟩ := hData a ha
      have hLiBij : f1ZIsAnalytic 1 U_i (L_i a (B_ij a)) := (hLi.2.2.2.2.1 1 _ hBij).1
      have hLjAj : f1ZIsAnalytic 1 U_jCurv (L_jInv a (A_j a)) := (hLj.2.2.2.2.1 1 _ hAj).1
      have hφAj : f1ZIsAnalytic 1 U_iCurv (φ_ij a (L_jInv a (A_j a))) := (hφ.2.2.2.2.1 1 _ hLjAj).1
      have hψAj : f1ZIsAnalytic 1 U_i (ψ a (A_j a)) := (hLi.2.2.2.2.1 1 _ hφAj).1
      have hA_ana : f1ZIsAnalytic 1 U_i (Bflat a) :=
        hF1_cl.2.2.2.2.2.1 U_i 1 _ _ (hF1_cl.2.2.2.1 U_i 1 _ _ hAi hLiBij) hψAj
      refine ⟨hA_ana, ?_⟩
      have hLiBij_sk : f1ZEqOn U_i (f1ZAdjoint 1 (L_i a (B_ij a))) (f1ZSmul (-1) (L_i a (B_ij a))) := by
        intro deg x hx
        rw [← hLi.2.2.2.2.2.2 1 _ hBij deg x hx, hLi.1 _ _ hBij_sk deg x hx, hLi.2.2.2.1 (-1) _ deg x hx]
      have hψAj_sk : f1ZEqOn U_i (f1ZAdjoint 1 (ψ a (A_j a))) (f1ZSmul (-1) (ψ a (A_j a))) := by
        intro deg x hx
        have h1 : f1ZEqOn U_jCurv (f1ZAdjoint 1 (L_jInv a (A_j a))) (f1ZSmul (-1) (L_jInv a (A_j a))) :=
          fun d y hy => by rw [← hLj.2.2.2.2.2.2 1 _ hAj d y hy, hLj.1 _ _ hAj_sk d y hy, hLj.2.2.2.1 (-1) _ d y hy]
        have h2 : f1ZEqOn U_iCurv (f1ZAdjoint 1 (φ_ij a (L_jInv a (A_j a))))
            (f1ZSmul (-1) (φ_ij a (L_jInv a (A_j a)))) :=
          fun d y hy => by rw [← hφ.2.2.2.2.2.2 1 _ hLjAj d y hy, hφ.1 _ _ h1 d y hy, hφ.2.2.2.1 (-1) _ d y hy]
        unfold ψ g3FlattenedMap
        rw [← hLi.2.2.2.2.2.2 1 _ hφAj deg x hx, hLi.1 _ _ h2 deg x hx, hLi.2.2.2.1 (-1) _ deg x hx]
      have hB_eq : f1ZEqOn U_i (Bflat a)
          (f1ZAdd (f1ZAdd (A_i a) (L_i a (B_ij a))) (f1ZSmul (-1) (ψ a (A_j a)))) :=
        fun d y _ => by unfold Bflat g3FlatGenerator f1ZSub f1ZAdd f1ZSmul; ring
      have hNegψ : f1ZIsAnalytic 1 U_i (f1ZSmul (-1) (ψ a (A_j a))) := hF1_cl.2.2.2.2.1 U_i 1 (-1) _ hψAj
      have hAdd1 : f1ZIsAnalytic 1 U_i (f1ZAdd (A_i a) (L_i a (B_ij a))) := hF1_cl.2.2.2.1 U_i 1 _ _ hAi hLiBij
      intro deg x hx
      rw [hF1_alg.2.1 U_i hUi_open hUi_conic 1 _ _ hB_eq deg x hx,
          hF1_alg.2.2.2.2.2.2.2.2.2.2.2.2.1 1 U_i hUi_open hUi_conic _ _
            (fun r => (hAdd1.2.2.2.1 r).1) (fun r => (hNegψ.2.2.2.1 r).1) deg x hx]
      change f1ZAdjoint 1 (f1ZAdd (A_i a) (L_i a (B_ij a))) deg x.1 x.2 +
          f1ZAdjoint 1 (f1ZSmul (-1) (ψ a (A_j a))) deg x.1 x.2 = _
      rw [hF1_alg.2.2.2.2.2.2.2.2.2.2.2.2.1 1 U_i hUi_open hUi_conic _ _
            (fun r => (hAi.2.2.2.1 r).1) (fun r => (hLiBij.2.2.2.1 r).1) deg x hx,
          hF1_alg.2.2.2.2.2.2.2.2.2.2.2.2.2 1 U_i hUi_open hUi_conic (-1) _
            (fun r => (hψAj.2.2.2.1 r).1) deg x hx]
      unfold Bflat g3FlatGenerator f1ZSub f1ZAdd f1ZSmul
      rw [hAi_sk deg x hx, hLiBij_sk deg x hx, hψAj_sk deg x hx]
      unfold f1ZSmul; ring
    refine ⟨hBflat_core, ?_, ?_⟩
    · -- (2.3.b) Derivative identity
      intro a ha m P hP Q1 Q2 hD1 hD2 hD3 deg pt hpt
      obtain ⟨hLj, hφ, hLi, hAi, _, hAj, _, hBij, _⟩ := hData a ha
      have hQ1a : f1ZIsAnalytic m U_jCurv (Q1 a) := (hLj.2.2.2.2.1 m P hP).1
      have hQ2a : f1ZIsAnalytic m U_iCurv (Q2 a) := (hφ.2.2.2.2.1 m _ hQ1a).1
      have hψP : f1ZIsAnalytic m U_i (ψ a P) := (hLi.2.2.2.2.1 m _ hQ2a).1
      have hLiBij : f1ZIsAnalytic 1 U_i (L_i a (B_ij a)) := (hLi.2.2.2.2.1 1 _ hBij).1
      have hψAj : f1ZIsAnalytic 1 U_i (ψ a (A_j a)) :=
        (hLi.2.2.2.2.1 1 _ (hφ.2.2.2.2.1 1 _ (hLj.2.2.2.2.1 1 _ hAj).1).1).1
      have h1 : f1ZEqOn U_jCurv (fun d y p => deriv (fun u => Q1 u d y p) a)
          (f1ZSmul (-1) (L_jInv a (f1ZComm 1 m (A_j a) P))) := fun d x hx => hD1 d x hx
      have h2 : f1ZEqOn U_iCurv (fun d y p => deriv (fun u => Q2 u d y p) a)
          (f1ZAdd (f1ZComm 1 m (B_ij a) (Q2 a))
            (f1ZSmul (-1) (φ_ij a (L_jInv a (f1ZComm 1 m (A_j a) P))))) := by
        intro d x hx
        dsimp only
        rw [hD2 d x hx]
        unfold f1ZAdd
        rw [hφ.1 _ _ h1 d x hx, hφ.2.2.2.1 (-1) _ d x hx]
      have h3 : deriv (fun u => ψ u P deg pt.1 pt.2) a =
          f1ZComm 1 m (A_i a) (ψ a P) deg pt.1 pt.2 +
          f1ZComm 1 m (L_i a (B_ij a)) (ψ a P) deg pt.1 pt.2 -
          f1ZComm 1 m (ψ a (A_j a)) (ψ a P) deg pt.1 pt.2 := by
        change deriv (fun u => L_i u (Q2 u) deg pt.1 pt.2) a = _
        rw [hD3 deg pt hpt]
        unfold f1ZAdd
        rw [hLi.1 _ _ h2 deg pt hpt, hLi.2.2.1 _ _ deg pt hpt]
        unfold f1ZAdd
        rw [hMap_comm hLi 1 m (B_ij a) (Q2 a) hBij hQ2a deg pt hpt,
            hLi.2.2.2.1 (-1) _ deg pt hpt]
        have hψ_comm : f1ZEqOn U_i (ψ a (f1ZComm 1 m (A_j a) P)) (f1ZComm 1 m (ψ a (A_j a)) (ψ a P)) := by
          intro d x hx
          unfold ψ g3FlattenedMap
          have hC1 := hMap_comm hLj 1 m (A_j a) P hAj hP
          have hC2 := hMap_comm hφ 1 m (L_jInv a (A_j a)) (Q1 a) (hLj.2.2.2.2.1 1 _ hAj).1 hQ1a
          have hC3 := hMap_comm hLi 1 m (φ_ij a (L_jInv a (A_j a))) (Q2 a)
            (hφ.2.2.2.2.1 1 _ (hLj.2.2.2.2.1 1 _ hAj).1).1 hQ2a
          rw [hLi.1 _ _ (fun d' y hy => (hφ.1 _ _ hC1 d' y hy).trans (hC2 d' y hy)) d x hx, hC3 d x hx]
        unfold f1ZSmul
        change f1ZComm 1 m (A_i a) (ψ a P) deg pt.1 pt.2 +
          (f1ZComm 1 m (L_i a (B_ij a)) (ψ a P) deg pt.1 pt.2 +
            (-1) * ψ a (f1ZComm 1 m (A_j a) P) deg pt.1 pt.2) = _
        rw [hψ_comm deg pt hpt]; ring
      rw [h3]
      -- Linearly expand f1ZComm 1 m (Bflat a) (ψ a P) using hF1_alg
      have hB_eq : f1ZEqOn U_i (Bflat a)
          (f1ZAdd (f1ZAdd (A_i a) (L_i a (B_ij a))) (f1ZSmul (-1) (ψ a (A_j a)))) :=
        fun d y _ => by unfold Bflat g3FlatGenerator f1ZSub f1ZAdd f1ZSmul; ring
      have hAdd1 : f1ZIsAnalytic 1 U_i (f1ZAdd (A_i a) (L_i a (B_ij a))) := hF1_cl.2.2.2.1 U_i 1 _ _ hAi hLiBij
      have hNegψ : f1ZIsAnalytic 1 U_i (f1ZSmul (-1) (ψ a (A_j a))) := hF1_cl.2.2.2.2.1 U_i 1 (-1) _ hψAj
      unfold f1ZComm f1ZSub
      rw [hF1_alg.1 U_i hUi_open 1 m _ _ _ _ hB_eq (fun _ _ _ => rfl) deg pt hpt,
          hF1_alg.1 U_i hUi_open m 1 _ _ _ _ (fun _ _ _ => rfl) hB_eq deg pt hpt,
          hF1_alg.2.2.2.2.2.1 1 m U_i hUi_open _ _ _ (fun r => (hAdd1.2.2.2.1 r).1) (fun r => (hNegψ.2.2.2.1 r).1) deg pt hpt,
          hF1_alg.2.2.2.2.2.2.1 m 1 U_i hUi_open _ _ _ (fun r => (hAdd1.2.2.2.1 r).1) (fun r => (hNegψ.2.2.2.1 r).1) deg pt hpt]
      change _ = (f1ZProd 1 m (f1ZAdd (A_i a) (L_i a (B_ij a))) (ψ a P) deg pt.1 pt.2 +
            f1ZProd 1 m (f1ZSmul (-1) (ψ a (A_j a))) (ψ a P) deg pt.1 pt.2) -
          (f1ZProd m 1 (ψ a P) (f1ZAdd (A_i a) (L_i a (B_ij a))) deg pt.1 pt.2 +
            f1ZProd m 1 (ψ a P) (f1ZSmul (-1) (ψ a (A_j a))) deg pt.1 pt.2)
      rw [hF1_alg.2.2.2.2.2.1 1 m U_i hUi_open _ _ _ (fun r => (hAi.2.2.2.1 r).1) (fun r => (hLiBij.2.2.2.1 r).1) deg pt hpt,
          hF1_alg.2.2.2.2.2.2.1 m 1 U_i hUi_open _ _ _ (fun r => (hAi.2.2.2.1 r).1) (fun r => (hLiBij.2.2.2.1 r).1) deg pt hpt,
          hF1_alg.2.2.2.2.2.2.2.1 1 m U_i hUi_open (-1) _ _ (fun r => (hψAj.2.2.2.1 r).1) deg pt hpt,
          hF1_alg.2.2.2.2.2.2.2.2.1 m 1 U_i hUi_open (-1) _ _ (fun r => (hψAj.2.2.2.1 r).1) deg pt hpt]
      unfold f1ZAdd f1ZSmul; ring
    · -- (2.3.c) Tangency from Λ_0-preservation via commutator Poisson bracket + Euler identity
      intro a ha ψ_rel hVan hRelEq hRelDeriv
      obtain ⟨hB_ana, hB_sk⟩ := hBflat_core a ha
      refine ⟨hB_ana, hB_sk, fun pt hpt => ?_⟩
      have hd0 : deriv (fun u => ψ_rel u g1OpZ 0 pt.1 pt.2) a = 0 := by
        have hev : (fun u => ψ_rel u g1OpZ 0 pt.1 pt.2) =ᶠ[𝓝 a] fun _ => 0 :=
          Filter.eventuallyEq_of_mem (hDa.mem_nhds ha) fun u hu => hVan u hu pt hpt
        rw [hev.deriv_eq, deriv_const]
      have hcomm0 : f1ZComm 1 0 (Bflat a) (ψ_rel a g1OpZ) 0 pt.1 pt.2 = 0 := by
        rw [← hRelDeriv pt hpt, hd0]
      have hpoiss := (hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 U_i 1 0 (Bflat a) (ψ_rel a g1OpZ)).2 pt hpt.1
      have hdeg0 : (1 : ℤ) + 0 - 1 = 0 := by norm_num
      rw [hdeg0] at hpoiss
      change f1ZComm 1 0 (Bflat a) (ψ_rel a g1OpZ) 0 pt.1 pt.2 =
        f1Poisson (f1Principal 1 (Bflat a)) (f1Principal 0 (ψ_rel a g1OpZ)) pt at hpoiss
      rw [hcomm0] at hpoiss
      have hP0_eq : Set.EqOn (f1Principal 0 (ψ_rel a g1OpZ)) (fun x : F1PhasePt => x.1 0) U_i :=
        fun x hx => by
          unfold f1Principal; rw [hRelEq 0 x hx]; unfold g1OpZ f1ZCoordY f1OfDrop f1DropQ0; simp
      have hDP0_0 : f1DP 0 (f1Principal 1 (Bflat a)) pt = 0 := by
        have hP_eval : f1Poisson (f1Principal 1 (Bflat a)) (f1Principal 0 (ψ_rel a g1OpZ)) pt =
            f1DP 0 (f1Principal 1 (Bflat a)) pt := by
          unfold f1Poisson
          rw [Fin.sum_univ_three]
          have hfdY0 : HasFDerivAt (fun x : F1PhasePt => x.1 0) (sg3CoordYCLM 0) pt := (sg3CoordYCLM 0).hasFDerivAt
          have hDY : ∀ j : Fin 3, f1DY j (f1Principal 0 (ψ_rel a g1OpZ)) pt = if j = 0 then 1 else 0 := by
            intro j
            rw [sg3DY_eq, sg3DirD_congr (sg3DirY j) hUi_open hP0_eq hpt.1,
                sg3DirD_apply (sg3DirY j) hfdY0]
            rcases sg3Fin3_cases j with rfl | rfl | rfl <;> simp [sg3CoordYCLM, sg3DirY]
          have hDP : ∀ j : Fin 3, f1DP j (f1Principal 0 (ψ_rel a g1OpZ)) pt = 0 := by
            intro j
            rw [sg3DP_eq, sg3DirD_congr (sg3DirP j) hUi_open hP0_eq hpt.1,
                sg3DirD_apply (sg3DirP j) hfdY0]
            simp [sg3CoordYCLM, sg3DirP]
          simp [hDY, hDP]
        rw [hP_eval] at hpoiss
        exact hpoiss.symm
      have hPrEq : f1Piece (f1ToDrop 1 (Bflat a)) 0 = f1Principal 1 (Bflat a) :=
        funext fun _ => by simp [f1Piece, f1ToDrop, f1Principal]
      have hEuler := hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.1 1 U_i hUi_conic (f1Principal 1 (Bflat a))
        (hPrEq ▸ (hB_ana.2.2.2.1 0).1) (hPrEq ▸ (hB_ana.2.2.2.1 0).2) pt hpt.1
      rw [Fin.sum_univ_three, Int.cast_one, one_mul, hDP0_0, hpt.2.2.1, hpt.2.2.2.1] at hEuler
      simpa using hEuler.symm

/-! ### 3. Clause (3): Two-Stage Joint Hom Generators, Rank-1 Freeness, Normalization, and Jets -/

private lemma sg3JetEq_add {f₁ f₂ g₁ g₂ : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf₁ : AnalyticAt ℂ f₁ μ0) (hf₂ : AnalyticAt ℂ f₂ μ0)
    (hg₁ : AnalyticAt ℂ g₁ μ0) (hg₂ : AnalyticAt ℂ g₂ μ0)
    (hf : g2ParamJetEq N μ0 f₁ f₂) (hg : g2ParamJetEq N μ0 g₁ g₂) :
    g2ParamJetEq N μ0 (fun μ => f₁ μ + g₁ μ) (fun μ => f₂ μ + g₂ μ) := by
  induction N generalizing f₁ f₂ g₁ g₂ with
  | zero =>
    intro k hk; have : k = 0 := Nat.le_zero.mp hk; subst this
    simpa [iteratedDeriv_zero] using congrArg₂ (· + ·) (hf 0 le_rfl) (hg 0 le_rfl)
  | succ N ih =>
    intro k hk
    cases k with
    | zero => simpa [iteratedDeriv_zero] using congrArg₂ (· + ·) (hf 0 (Nat.zero_le _)) (hg 0 (Nat.zero_le _))
    | succ k' =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hev1 : deriv (fun μ => f₁ μ + g₁ μ) =ᶠ[𝓝 μ0] fun μ => deriv f₁ μ + deriv g₁ μ := by
        filter_upwards [hf₁.eventually_analyticAt, hg₁.eventually_analyticAt] with μ h1 h2
        exact deriv_fun_add h1.differentiableAt h2.differentiableAt
      have hev2 : deriv (fun μ => f₂ μ + g₂ μ) =ᶠ[𝓝 μ0] fun μ => deriv f₂ μ + deriv g₂ μ := by
        filter_upwards [hf₂.eventually_analyticAt, hg₂.eventually_analyticAt] with μ h1 h2
        exact deriv_fun_add h1.differentiableAt h2.differentiableAt
      rw [hev1.iteratedDeriv_eq, hev2.iteratedDeriv_eq]
      exact ih hf₁.deriv hf₂.deriv hg₁.deriv hg₂.deriv
        (fun j hj => by rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hf (j + 1) (Nat.succ_le_succ hj))
        (fun j hj => by rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hg (j + 1) (Nat.succ_le_succ hj))
        k' (Nat.le_of_succ_le_succ hk)

private lemma sg3JetEq_mul {f₁ f₂ g₁ g₂ : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf₁ : AnalyticAt ℂ f₁ μ0) (hf₂ : AnalyticAt ℂ f₂ μ0)
    (hg₁ : AnalyticAt ℂ g₁ μ0) (hg₂ : AnalyticAt ℂ g₂ μ0)
    (hf : g2ParamJetEq N μ0 f₁ f₂) (hg : g2ParamJetEq N μ0 g₁ g₂) :
    g2ParamJetEq N μ0 (fun μ => f₁ μ * g₁ μ) (fun μ => f₂ μ * g₂ μ) := by
  induction N generalizing f₁ f₂ g₁ g₂ with
  | zero =>
    intro k hk; have : k = 0 := Nat.le_zero.mp hk; subst this
    simpa [iteratedDeriv_zero] using congrArg₂ (· * ·) (hf 0 le_rfl) (hg 0 le_rfl)
  | succ N ih =>
    intro k hk
    cases k with
    | zero => simpa [iteratedDeriv_zero] using congrArg₂ (· * ·) (hf 0 (Nat.zero_le _)) (hg 0 (Nat.zero_le _))
    | succ k' =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hev1 : deriv (fun μ => f₁ μ * g₁ μ) =ᶠ[𝓝 μ0] fun μ => deriv f₁ μ * g₁ μ + f₁ μ * deriv g₁ μ := by
        filter_upwards [hf₁.eventually_analyticAt, hg₁.eventually_analyticAt] with μ h1 h2
        exact deriv_fun_mul h1.differentiableAt h2.differentiableAt
      have hev2 : deriv (fun μ => f₂ μ * g₂ μ) =ᶠ[𝓝 μ0] fun μ => deriv f₂ μ * g₂ μ + f₂ μ * deriv g₂ μ := by
        filter_upwards [hf₂.eventually_analyticAt, hg₂.eventually_analyticAt] with μ h1 h2
        exact deriv_fun_mul h1.differentiableAt h2.differentiableAt
      rw [hev1.iteratedDeriv_eq, hev2.iteratedDeriv_eq]
      have hfd : g2ParamJetEq N μ0 (deriv f₁) (deriv f₂) := fun j hj => by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hf (j + 1) (Nat.succ_le_succ hj)
      have hgd : g2ParamJetEq N μ0 (deriv g₁) (deriv g₂) := fun j hj => by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hg (j + 1) (Nat.succ_le_succ hj)
      have hfN : g2ParamJetEq N μ0 f₁ f₂ := fun j hj => hf j (hj.trans (Nat.le_succ N))
      have hgN : g2ParamJetEq N μ0 g₁ g₂ := fun j hj => hg j (hj.trans (Nat.le_succ N))
      exact sg3JetEq_add (hf₁.deriv.mul hg₁) (hf₂.deriv.mul hg₂) (hf₁.mul hg₁.deriv) (hf₂.mul hg₂.deriv)
        (ih hf₁.deriv hf₂.deriv hg₁ hg₂ hfd hgN) (ih hf₁ hf₂ hg₁.deriv hg₂.deriv hfN hgd)
        k' (Nat.le_of_succ_le_succ hk)

private lemma sg3JetEq_inv {f₁ f₂ : ℂ → ℂ} {μ0 : ℂ} {N : ℕ}
    (hf₁ : AnalyticAt ℂ f₁ μ0) (hf₂ : AnalyticAt ℂ f₂ μ0)
    (hne : f₁ μ0 ≠ 0) (hf : g2ParamJetEq N μ0 f₁ f₂) :
    g2ParamJetEq N μ0 (fun μ => (f₁ μ)⁻¹) (fun μ => (f₂ μ)⁻¹) := by
  have heq0 : f₁ μ0 = f₂ μ0 := by simpa using hf 0 (Nat.zero_le N)
  have hne2 : f₂ μ0 ≠ 0 := heq0 ▸ hne
  induction N with
  | zero =>
    intro k hk; have : k = 0 := Nat.le_zero.mp hk; subst this
    simpa [iteratedDeriv_zero] using congrArg Inv.inv heq0
  | succ N ih =>
    have hfN : g2ParamJetEq N μ0 f₁ f₂ := fun j hj => hf j (hj.trans (Nat.le_succ N))
    have hinvN := ih hfN
    intro k hk
    cases k with
    | zero => simpa [iteratedDeriv_zero] using congrArg Inv.inv heq0
    | succ k' =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hev1 : deriv (fun μ => (f₁ μ)⁻¹) =ᶠ[𝓝 μ0] fun μ => (-1 : ℂ) * (deriv f₁ μ * ((f₁ μ)⁻¹ * (f₁ μ)⁻¹)) := by
        filter_upwards [hf₁.eventually_analyticAt, hf₁.continuousAt.eventually_ne hne] with μ hA h0
        have hd := hA.differentiableAt.hasDerivAt.inv h0
        change HasDerivAt (fun u => (f₁ u)⁻¹) _ μ at hd
        rw [hd.deriv]; field_simp [h0]
      have hev2 : deriv (fun μ => (f₂ μ)⁻¹) =ᶠ[𝓝 μ0] fun μ => (-1 : ℂ) * (deriv f₂ μ * ((f₂ μ)⁻¹ * (f₂ μ)⁻¹)) := by
        filter_upwards [hf₂.eventually_analyticAt, hf₂.continuousAt.eventually_ne hne2] with μ hA h0
        have hd := hA.differentiableAt.hasDerivAt.inv h0
        change HasDerivAt (fun u => (f₂ u)⁻¹) _ μ at hd
        rw [hd.deriv]; field_simp [h0]
      rw [hev1.iteratedDeriv_eq, hev2.iteratedDeriv_eq]
      have hfd : g2ParamJetEq N μ0 (deriv f₁) (deriv f₂) := fun j hj => by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hf (j + 1) (Nat.succ_le_succ hj)
      have hsq := sg3JetEq_mul (hf₁.inv hne) (hf₂.inv hne2) (hf₁.inv hne) (hf₂.inv hne2) hinvN hinvN
      have hprod := sg3JetEq_mul hf₁.deriv hf₂.deriv ((hf₁.inv hne).mul (hf₁.inv hne))
        ((hf₂.inv hne2).mul (hf₂.inv hne2)) hfd hsq
      exact sg3JetEq_mul analyticAt_const analyticAt_const
        (hf₁.deriv.mul ((hf₁.inv hne).mul (hf₁.inv hne)))
        (hf₂.deriv.mul ((hf₂.inv hne2).mul (hf₂.inv hne2)))
        (fun _ _ => rfl) hprod k' (Nat.le_of_succ_le_succ hk)

private lemma sg3ZZero_analytic (d : ℤ) {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic d (g1Tube V rZ rTheta) f1ZZero :=
  ⟨fun _ _ _ _ => rfl, sg3Tube_isOpen hV, sg3Tube_isConic,
    fun r => by
      have h0 : f1Piece (f1ToDrop d f1ZZero) r = fun _ => 0 := rfl
      rw [h0]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma sg3ZOne_analytic {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic 0 (g1Tube V rZ rTheta) f1ZOne :=
  ⟨fun deg hd _ _ => by unfold f1ZOne f1OfDrop; simp [not_le.mpr hd],
    sg3Tube_isOpen hV, sg3Tube_isConic,
    fun r => by
      cases r with
      | zero =>
        have h0 : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => 1 := funext fun _ => by
          simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        rw [h0]
        exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      | succ r' =>
        have hs : f1Piece (f1ToDrop 0 f1ZOne) (r' + 1) = fun _ => 0 := funext fun _ => by
          simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        rw [hs]
        exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩,
    fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => by
      cases r with
      | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      | succ r' =>
        have hle : (0 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 0 := by omega
        have hne : (0 - (0 - ((r' + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
        simp only [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hle, ↓reduceIte, hne, norm_zero]
        positivity⟩⟩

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

private lemma sg3ModAdd_analytic {W : Set G1ModPt} {d : ℤ} {f g : G1ModForm}
    (hf : g1ModIsAnalytic d W f) (hg : g1ModIsAnalytic d W g) :
    g1ModIsAnalytic d W (g1ModAdd f g) := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨fun qt hqt => ((hf.2.2.2.1 r).1 qt hqt).add ((hg.2.2.2.1 r).1 qt hqt),
    fun qt hqt c hc => by
      unfold g1ModPiece g1ModAdd
      have h1 := (hf.2.2.2.1 r).2 qt hqt c hc
      have h2 := (hg.2.2.2.1 r).2 qt hqt c hc
      unfold g1ModPiece at h1 h2; rw [h1, h2]; ring⟩,
    fun K hK hKW => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hb1⟩ := hf.2.2.2.2 K hK hKW
  obtain ⟨M2, A2, hM2, hA2, hb2⟩ := hg.2.2.2.2 K hK hKW
  refine ⟨M1 + M2, max A1 A2, by linarith, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
  unfold g1ModAdd
  have h1 := hb1 r qt hqt
  have h2 := hb2 r qt hqt
  have hle1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
  have hle2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
  calc ‖f r qt.1 qt.2 + g r qt.1 qt.2‖ ≤ ‖f r qt.1 qt.2‖ + ‖g r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
    _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
    _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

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

private lemma sg3WeylZ_iter_congr {W : Set G1ModPt} (hW : IsOpen W) (h : ℕ)
    {f g : G1ModPt → ℂ} (hfg : Set.EqOn f g W) :
    Set.EqOn (g1WeylZ^[h] f) (g1WeylZ^[h] g) W := by
  induction h with
  | zero => exact hfg
  | succ h ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change -g1ModDt (g1WeylZ^[h] f) x + (1 / (2 * x.2)) * (g1WeylZ^[h] f) x =
      -g1ModDt (g1WeylZ^[h] g) x + (1 / (2 * x.2)) * (g1WeylZ^[h] g) x
    rw [sg3ModDt_eq, sg3DirD_congr sg3DirT hW ih hx, ih hx, ← sg3ModDt_eq]

private lemma sg3HigherDropOp_congr {W : Set G1ModPt} (hW : IsOpen W)
    (B : F1ZSym) (Δ : ℕ) {f g : G1ModPt → ℂ} (hfg : Set.EqOn f g W) :
    Set.EqOn (g2HigherDropOp B Δ f) (g2HigherDropOp B Δ g) W := by
  intro qt hqt
  unfold g2HigherDropOp
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  dsimp only; congr 1
  refine sg3WeylZ_iter_congr hW h (fun x hx => ?_) hqt
  congr 1
  unfold g1ModIterQ; simp only [sg3ModDq_eq_fun]
  exact sg3DirD_iter_congr (sg3DirQ 1) (Δ + 1 - l - h - b0) hW
    (sg3DirD_iter_congr (sg3DirQ 0) b0 hW hfg) hx

private lemma sg3ActSmulRight {V : Set G1Q} (hV : IsOpen V) (m d : ℤ) (α : ℂ)
    (P : F1ZSym) (f : G1ModForm) (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V) (g1Act m P (g1ModSmul α f)) (g1ModSmul α (g1Act m P f)) := by
  have hW : IsOpen (g1ConeDom V) := sg3ConeDom_isOpen hV
  have hD_smul : ∀ (v : G1ModPt) (k : ℕ) (g : G1ModPt → ℂ), AnalyticOnNhd ℂ g (g1ConeDom V) →
      Set.EqOn ((sg3DirD v)^[k] (fun x => α * g x)) (fun x => α * (sg3DirD v)^[k] g x) (g1ConeDom V) := by
    intro v k
    induction k with
    | zero => intro g _ _ _; rfl
    | succ k ih =>
      intro g hg x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sg3DirD_congr v hW (ih g hg) hx]
      have hA : AnalyticOnNhd ℂ ((sg3DirD v)^[k] g) (g1ConeDom V) := by
        clear ih
        induction k with
        | zero => exact hg
        | succ j ihj =>
          intro y hy; rw [Function.iterate_succ_apply']
          exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ihj y hy).fderiv
      exact sg3DirD_apply v (((hA x hx).differentiableAt.hasFDerivAt).const_mul α)
  have hWeyl_smul : ∀ (h : ℕ) (g : G1ModPt → ℂ), AnalyticOnNhd ℂ g (g1ConeDom V) →
      Set.EqOn (g1WeylZ^[h] (fun x => α * g x)) (fun x => α * g1WeylZ^[h] g x) (g1ConeDom V) := by
    intro h
    induction h with
    | zero => intro g _ _ _; rfl
    | succ h ih =>
      intro g hg x hx
      have hW_ana : ∀ k : ℕ, AnalyticOnNhd ℂ (g1WeylZ^[k] g) (g1ConeDom V) := by
        intro k; induction k with
        | zero => exact hg
        | succ j ihj =>
          intro y hy; rw [Function.iterate_succ_apply']
          have hdt : AnalyticAt ℂ (g1ModDt (g1WeylZ^[j] g)) y :=
            ((ContinuousLinearMap.apply ℂ ℂ sg3DirT).analyticAt _).comp (ihj y hy).fderiv
          have hinv : AnalyticAt ℂ (fun z : G1ModPt => (1 : ℂ) / (2 * z.2)) y :=
            analyticAt_const.div (analyticAt_const.mul analyticAt_snd) (mul_ne_zero two_ne_zero hy.2)
          exact hdt.neg.add (hinv.mul (ihj y hy))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change -g1ModDt (g1WeylZ^[h] fun x => α * g x) x +
          (1 / (2 * x.2)) * (g1WeylZ^[h] fun x => α * g x) x =
        α * (-g1ModDt (g1WeylZ^[h] g) x + (1 / (2 * x.2)) * (g1WeylZ^[h] g) x)
      rw [sg3ModDt_eq, sg3DirD_congr sg3DirT hW (ih g hg) hx,
          sg3DirD_apply sg3DirT (((hW_ana h x hx).differentiableAt.hasFDerivAt).const_mul α),
          ih g hg hx]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, g1ModDt, sg3DirT]; ring
  intro r qt hqt
  unfold g1Act g1ModSmul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  dsimp only
  have hgA : AnalyticOnNhd ℂ (g1ModPiece f r0) (g1ConeDom V) := (hf.2.2.2.1 r0).1
  have hQ_ana : ∀ β : Fin 2 → ℕ, AnalyticOnNhd ℂ (g1ModIterQ β (g1ModPiece f r0)) (g1ConeDom V) := fun β => by
    have hiter : ∀ (v : G1ModPt) (k : ℕ) (u : G1ModPt → ℂ), AnalyticOnNhd ℂ u (g1ConeDom V) →
        AnalyticOnNhd ℂ ((sg3DirD v)^[k] u) (g1ConeDom V) := by
      intro v k; induction k with
      | zero => intro u hu; exact hu
      | succ j ihj => intro u hu y hy; rw [Function.iterate_succ_apply']; exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ihj u hu y hy).fderiv
    unfold g1ModIterQ; simp only [sg3ModDq_eq_fun]
    exact hiter (sg3DirQ 1) (β 1) _ (hiter (sg3DirQ 0) (β 0) _ hgA)
  let β : Fin 2 → ℕ := ![b0, r - r0 - l - h - b0]
  let s' : ℤ := m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)
  have hQeq : Set.EqOn (g1ModIterQ β (g1ModPiece (g1ModSmul α f) r0))
      (fun x => α * g1ModIterQ β (g1ModPiece f r0) x) (g1ConeDom V) := by
    intro x hx
    unfold g1ModIterQ; simp only [sg3ModDq_eq_fun]
    have h0 := hD_smul (sg3DirQ 0) (β 0) (g1ModPiece f r0) hgA
    have h1 : AnalyticOnNhd ℂ ((sg3DirD (sg3DirQ 0))^[β 0] (g1ModPiece f r0)) (g1ConeDom V) := by
      have hiter : ∀ k : ℕ, AnalyticOnNhd ℂ ((sg3DirD (sg3DirQ 0))^[k] (g1ModPiece f r0)) (g1ConeDom V) := by
        intro k; induction k with
        | zero => exact hgA
        | succ j ihj => intro y hy; rw [Function.iterate_succ_apply']; exact ((ContinuousLinearMap.apply ℂ ℂ (sg3DirQ 0)).analyticAt _).comp (ihj y hy).fderiv
      exact hiter (β 0)
    have hsm : g1ModPiece (g1ModSmul α f) r0 = fun y => α * g1ModPiece f r0 y := rfl
    rw [hsm, sg3DirD_iter_congr (sg3DirQ 1) (β 1) hW h0 hx]
    exact hD_smul (sg3DirQ 1) (β 1) _ h1 hx
  have hBaseA : AnalyticOnNhd ℂ (fun x : G1ModPt => x.2 ^ s' * g1ModIterQ β (g1ModPiece f r0) x) (g1ConeDom V) := by
    intro x hx
    have hpowA : AnalyticAt ℂ (fun y : G1ModPt => y.2 ^ s') x := by
      cases s' with
      | ofNat k =>
        have hfn : (fun y : G1ModPt => y.2 ^ Int.ofNat k) = (fun y : G1ModPt => y.2) ^ k :=
          funext fun y => zpow_natCast y.2 k
        rw [hfn]; exact (analyticAt_snd (p := x)).pow k
      | negSucc k =>
        have hne : x.2 ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hx.2
        have hfn : (fun y : G1ModPt => y.2 ^ Int.negSucc k) = ((fun y : G1ModPt => y.2) ^ (k + 1))⁻¹ :=
          funext fun y => zpow_negSucc y.2 k
        rw [hfn]; exact ((analyticAt_snd (p := x)).pow (k + 1)).inv hne
    exact hpowA.mul (hQ_ana β x hx)
  have hIn : Set.EqOn (fun x : G1ModPt => x.2 ^ s' * g1ModIterQ β (g1ModPiece (g1ModSmul α f) r0) x)
      (fun x : G1ModPt => α * (x.2 ^ s' * g1ModIterQ β (g1ModPiece f r0) x)) (g1ConeDom V) :=
    fun x hx => by dsimp only; rw [hQeq hx]; ring
  change g1SymTaylorCoeff m P l h β qt.1 *
      (g1WeylZ^[h] (fun x => x.2 ^ s' * g1ModIterQ β (g1ModPiece (g1ModSmul α f) r0) x)) qt =
    α * (g1SymTaylorCoeff m P l h β qt.1 *
      (g1WeylZ^[h] (fun x => x.2 ^ s' * g1ModIterQ β (g1ModPiece f r0) x)) qt)
  rw [sg3WeylZ_iter_congr hW h hIn hqt, hWeyl_smul h _ hBaseA hqt]; ring

private lemma sg3SmulSemi {U_src : Set F1PhasePt} {V_tgt : Set G1Q} {W_src : Set G1ModPt}
    (hVtgt : IsOpen V_tgt) (φ : F1ZSym → F1ZSym) (τ : G1ModForm → G1ModForm) (α : ℂ)
    (hτ : SG3Semi U_src W_src (g1ConeDom V_tgt) φ τ) :
    SG3Semi U_src W_src (g1ConeDom V_tgt) φ (fun f => g1ModSmul α (τ f)) :=
  ⟨fun f g hfg r qt hqt => by
     change α * τ f r qt.1 qt.2 = α * τ g r qt.1 qt.2
     rw [hτ.1 f g hfg r qt hqt],
   fun d f hf => sg3SmulAnalytic α (hτ.2.1 d f hf),
   fun d f g hf hg r qt hqt => by
     change α * τ (g1ModAdd f g) r qt.1 qt.2 = α * τ f r qt.1 qt.2 + α * τ g r qt.1 qt.2
     rw [hτ.2.2.1 d f g hf hg r qt hqt]; unfold g1ModAdd; ring,
   fun d c f hf r qt hqt => by
     change α * τ (g1ModSmul c f) r qt.1 qt.2 = c * (α * τ f r qt.1 qt.2)
     rw [hτ.2.2.2.1 d c f hf r qt hqt]; unfold g1ModSmul; ring,
   fun m d P f hP hf r qt hqt => by
     have h1 := hτ.2.2.2.2 m d P f hP hf r qt hqt
     have h2 := sg3ActSmulRight hVtgt m d α (φ P) (τ f) (hτ.2.1 d f hf) r qt hqt
     rw [h2]
     change α * τ (g1Act m P f) r qt.1 qt.2 = α * g1Act m (φ P) (τ f) r qt.1 qt.2
     rw [h1]⟩

private lemma sg3OpP0_analytic (hG1 : T_g_1_local_model_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) :
    f1ZIsAnalytic 1 (g1Tube V rZ rTheta) g1OpP0 :=
  sg3ZAnalytic_mono (sg3Tube_isOpen hV) sg3Tube_isConic (fun _ h => h.1) hG1.1.2.2.1

private lemma sg3OpDq_analytic (hG1 : T_g_1_local_model_v1)
    {V : Set G1Q} {rZ rTheta : ℝ} (hV : IsOpen V) (i : Fin 2) :
    f1ZIsAnalytic 1 (g1Tube V rZ rTheta) (g1OpDq i) :=
  sg3ZAnalytic_mono (sg3Tube_isOpen hV) sg3Tube_isConic (fun _ h => h.1) (hG1.1.2.2.2.1 i)

/-- Shared buffered rank-1 scalar rigidity: any semilinear intertwiner `τ'` over `φ` on buffered
nested domains `(V_src0 ⊆ V_src, V_tgt0 ⊆ V_tgt)` is a scalar multiple `c • τRaw` on `W_tgt0`. -/
private lemma sg3BufferedScalar
    (hG1 : T_g_1_local_model_v1)
    {V_src0 V_src V_tgt0 V_tgt : Set G1Q}
    {rZ_src0 rTheta_src0 rZ_src rTheta_src rZ_tgt rTheta_tgt : ℝ}
    {φ φInv : F1ZSym → F1ZSym}
    {τRaw τRawInv τ' : G1ModForm → G1ModForm}
    (hVsrc0 : IsOpen V_src0) (hVsrc0_conn : IsPreconnected V_src0) (hVsrc0_ne : V_src0.Nonempty)
    (hVsrc : IsOpen V_src) (hVsrc_sub : V_src0 ⊆ V_src)
    (hVtgt_sub : V_tgt0 ⊆ V_tgt)
    (hrZs0 : 0 < rZ_src0) (hrTs0 : 0 < rTheta_src0)
    (hrZs_le : rZ_src0 ≤ rZ_src) (hrTs_le : rTheta_src0 ≤ rTheta_src)
    (hRaw : SG3Semi (g1Tube V_src rZ_src rTheta_src) (g1ConeDom V_src) (g1ConeDom V_tgt) φ τRaw)
    (hRaw_loc : ∀ f g, g1ModEqOn (g1ConeDom V_src0) f g → g1ModEqOn (g1ConeDom V_tgt0) (τRaw f) (τRaw g))
    (hRawInv : SG3Semi (g1Tube V_tgt rZ_tgt rTheta_tgt) (g1ConeDom V_tgt) (g1ConeDom V_src0) φInv τRawInv)
    (hφInv : ∀ m P, f1ZIsAnalytic m (g1Tube V_src rZ_src rTheta_src) P →
      f1ZIsAnalytic m (g1Tube V_tgt rZ_tgt rTheta_tgt) (φ P) ∧
      f1ZEqOn (g1Tube V_src0 rZ_src0 rTheta_src0) (φInv (φ P)) P)
    (hRRInv : ∀ d f, g1ModIsAnalytic d (g1ConeDom V_tgt) f →
      g1ModEqOn (g1ConeDom V_tgt0) (τRaw (τRawInv f)) f)
    (hτ' : SG3Semi (g1Tube V_src rZ_src rTheta_src) (g1ConeDom V_src) (g1ConeDom V_tgt) φ τ') :
    ∃ c : ℂ,
      g1ModEqOn (g1ConeDom V_src0) (τRawInv (τ' g1ModGen)) (g1ModSmul c g1ModGen) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom V_src) f →
        g1ModEqOn (g1ConeDom V_tgt0) (τ' f) (g1ModSmul c (τRaw f))) := by
  let U_src0 := g1Tube V_src0 rZ_src0 rTheta_src0
  let U_src := g1Tube V_src rZ_src rTheta_src
  let W_src0 := g1ConeDom V_src0
  let W_src := g1ConeDom V_src
  let W_tgt0 := g1ConeDom V_tgt0
  let W_tgt := g1ConeDom V_tgt
  have hrZs : 0 < rZ_src := lt_of_lt_of_le hrZs0 hrZs_le
  have hrTs : 0 < rTheta_src := lt_of_lt_of_le hrTs0 hrTs_le
  have hGen_src : g1ModIsAnalytic 0 W_src g1ModGen := (hG1.1.2.1 V_src hVsrc).1
  have hGen_src0 : g1ModIsAnalytic 0 W_src0 g1ModGen := (hG1.1.2.1 V_src0 hVsrc0).1
  have hP0_src : f1ZIsAnalytic 1 U_src g1OpP0 := sg3OpP0_analytic hG1 hVsrc
  have hDq_src : ∀ i : Fin 2, f1ZIsAnalytic 1 U_src (g1OpDq i) := sg3OpDq_analytic hG1 hVsrc
  have hG1_src0 := hG1.2.2.2.1 V_src0 rZ_src0 rTheta_src0 hVsrc0 hrZs0 hrTs0
  let h0 : G1ModForm := τRawInv (τ' g1ModGen)
  have hh0_ana : g1ModIsAnalytic 0 W_src0 h0 := hRawInv.2.1 0 _ (hτ'.2.1 0 _ hGen_src)
  have hComm_act : ∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
      g1ModEqOn W_src0 (τRawInv (τ' (g1Act m P f))) (g1Act m P (τRawInv (τ' f))) := by
    intro m d P f hP hf
    have h1 := hτ'.2.2.2.2 m d P f hP hf
    have h2 := hRawInv.1 _ _ h1
    have h3 := hRawInv.2.2.2.2 m d (φ P) (τ' f) (hφInv m P hP).1 (hτ'.2.1 d f hf)
    have h4 := hG1_src0.2.1 m (φInv (φ P)) P (τRawInv (τ' f)) (τRawInv (τ' f))
      (hφInv m P hP).2 (fun _ _ _ => rfl)
    exact fun r qt hqt => ((h2 r qt hqt).trans (h3 r qt hqt)).trans (h4 r qt hqt)
  have hT_zero : ∀ d : ℤ, g1ModEqOn W_src0 (τRawInv (τ' g1ModZero)) g1ModZero := by
    intro d
    have h0A : g1ModIsAnalytic d W_src g1ModZero := sg3ModZero_analytic hVsrc d
    have hsm1 : g1ModEqOn W_src g1ModZero (g1ModSmul 0 g1ModZero) := fun _ _ _ => by simp [g1ModZero, g1ModSmul]
    have h1 := hτ'.1 _ _ hsm1
    have h2 := hτ'.2.2.2.1 d 0 g1ModZero h0A
    have h3 := hRawInv.1 _ _ (fun r qt hqt => (h1 r qt hqt).trans (h2 r qt hqt))
    have h4 := hRawInv.2.2.2.1 d 0 (τ' g1ModZero) (hτ'.2.1 d _ h0A)
    intro r qt hqt
    rw [h3 r qt hqt, h4 r qt hqt]; simp [g1ModSmul, g1ModZero]
  have hP0_kill : g1ModEqOn W_src0 (g1Act 1 g1OpP0 h0) g1ModZero := by
    intro r qt hqt
    rw [← hComm_act 1 0 g1OpP0 g1ModGen hP0_src hGen_src r qt hqt,
        hRawInv.1 _ _ (hτ'.1 _ _ (hG1.1.2.1 V_src hVsrc).2.1) r qt hqt,
        hT_zero 0 r qt hqt]
  have hDq_kill : ∀ i : Fin 2, g1ModEqOn W_src0 (g1Act 1 (g1OpDq i) h0) g1ModZero := by
    intro i r qt hqt
    rw [← hComm_act 1 0 (g1OpDq i) g1ModGen (hDq_src i) hGen_src r qt hqt,
        hRawInv.1 _ _ (hτ'.1 _ _ ((hG1.1.2.1 V_src hVsrc).2.2.1 i)) r qt hqt,
        hT_zero 0 r qt hqt]
  obtain ⟨c, hc⟩ := sg3Kernel_scalar hG1 hVsrc0 hVsrc0_conn hVsrc0_ne hh0_ana hP0_kill hDq_kill
  refine ⟨c, hc, fun d f hf => ?_⟩
  obtain ⟨hSymA, hSymEq⟩ := sg3FormToSym hG1 hVsrc hrZs hrTs d hf
  have hSymA0 : f1ZIsAnalytic d U_src0 (g1FormToSym d f) :=
    sg3ZAnalytic_mono (sg3Tube_isOpen hVsrc0) sg3Tube_isConic (sg3Tube_mono hVsrc_sub hrZs_le hrTs_le) hSymA
  have hStep1 : g1ModEqOn W_src0 (τRawInv (τ' f)) (g1ModSmul c f) := by
    have ha := hRawInv.1 _ _ (hτ'.1 _ _ (fun r qt hqt => (hSymEq r qt hqt).symm))
    have hb := hComm_act d 0 (g1FormToSym d f) g1ModGen hSymA hGen_src
    have hd_act := hG1_src0.2.1 d (g1FormToSym d f) (g1FormToSym d f) h0 (g1ModSmul c g1ModGen) (fun _ _ _ => rfl) hc
    have he_sm := hG1_src0.2.2.2.2.2.2.1 d 0 c (g1FormToSym d f) g1ModGen hSymA0 hGen_src0
    intro r qt hqt
    rw [ha r qt hqt, hb r qt hqt, hd_act r qt hqt, he_sm r qt hqt]
    unfold g1ModSmul; rw [hSymEq r qt (sg3ConeDom_mono hVsrc_sub hqt)]
  have hStep2 := hRaw_loc _ _ hStep1
  have hStep3 := hRaw.2.2.2.1 d c f hf
  have hStep4 := hRRInv d (τ' f) (hτ'.2.1 d f hf)
  exact fun r qt hqt =>
    ((hStep4 r qt hqt).symm.trans (hStep2 r qt hqt)).trans (hStep3 r qt (sg3ConeDom_mono hVtgt_sub hqt))

private lemma sg3RevInter_eq_pull
    (hG2b : T_g_2b_inter_engine_v1)
    {D_a : Set ℂ} {V_n V_2 V_B : Set G1Q}
    (hDaConv : Convex ℝ D_a)
    (hVn : IsOpen V_n) (hV2 : IsOpen V_2) (hVB : IsOpen V_B)
    (hVn2 : V_n ⊆ V_2) (hV2B : V_2 ⊆ V_B)
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χ aq.1 aq.2 i) (D_a ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χInv aq.1 aq.2 i) (D_a ×ˢ V_B))
    (hV2_map : ∀ a ∈ D_a, ∀ q ∈ V_2, χ a q ∈ V_B ∧ χInv a q ∈ V_B ∧ χInv a (χ a q) = q ∧ χ a (χInv a q) = q)
    (hNonZero : ∀ a ∈ D_a, ∀ q ∈ V_B, lam a q ≠ 0 ∧ J a q ≠ 0)
    {a0 : ℂ} (ha0 : a0 ∈ D_a) (n : G1ModForm) :
    let V_n' : Set G1Q := {q' ∈ V_n | χ a0 q' ∈ V_2}
    let ntilde : G1ModForm := fun r q t => g2HalfFormPullInv (χInv a0) (lam a0) (J a0) (g1ModPiece n r) (q, t)
    ∀ (r : ℕ) (u : ℂ), a0 - u ∈ D_a → ∀ qt' ∈ g1ConeDom V_n',
      g2InteractionPrefix (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
        (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) n r r u qt' =
      g2HalfFormPull (χ a0) (lam a0) (J a0)
        (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
          (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde r r u) qt' := by
  intro V_n' ntilde r
  have hχ_cont : ∀ v ∈ D_a, ContinuousOn (χ v) V_B := fun v hv =>
    continuousOn_pi.mpr fun k q hq =>
      ((hχA k (v, q) ⟨hv, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hχInv_cont : ContinuousOn (χInv a0) V_B :=
    continuousOn_pi.mpr fun k q hq =>
      ((hχInvA k (a0, q) ⟨ha0, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hVn'_open : IsOpen V_n' :=
    ((hχ_cont a0 ha0).mono (hVn2.trans hV2B)).isOpen_inter_preimage hVn hV2
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro u hu qt' hqt'
    have hq'_V2 : qt'.1 ∈ V_2 := hVn2 hqt'.1.1
    have hχq'_V2 : χ a0 qt'.1 ∈ V_2 := hqt'.1.2
    have hinvq' : χInv a0 (χ a0 qt'.1) = qt'.1 := (hV2_map a0 ha0 qt'.1 hq'_V2).2.2.1
    have hJa0_ne : J a0 qt'.1 ≠ 0 := (hNonZero a0 ha0 qt'.1 (hV2B hq'_V2)).2
    have hlama0_ne : lam a0 qt'.1 ≠ 0 := (hNonZero a0 ha0 qt'.1 (hV2B hq'_V2)).1
    cases r with
    | zero =>
      simp only [g2InteractionPrefix, ↓reduceIte, g2HalfFormPull, g2HalfFormPullInv, ntilde, g1ModPiece]
      rw [hinvq', ← mul_assoc, mul_inv_cancel₀ hJa0_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlama0_ne, one_mul]
    | succ r =>
      unfold g2HalfFormPull
      rw [hG2b.1.2.1, hG2b.1.2.1]
      rw [mul_add, ← intervalIntegral.integral_const_mul]
      have hbase : n (r + 1) qt'.1 qt'.2 =
          J a0 qt'.1 * ntilde (r + 1) (χ a0 qt'.1) (lam a0 qt'.1 * qt'.2) := by
        unfold ntilde g2HalfFormPullInv g1ModPiece
        dsimp only
        rw [hinvq', ← mul_assoc, mul_inv_cancel₀ hJa0_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlama0_ne, one_mul]
      rw [hbase]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hsu : a0 - (s : ℂ) * u ∈ D_a := by
        have hcomb : a0 - (s : ℂ) * u = (1 - s) • a0 + s • (a0 - u) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [hcomb]
        exact hDaConv ha0 hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hmul_comm : J a0 qt'.1 * (u * ∑ d ∈ Finset.range (r + 1),
          g2HalfFormPullInv (χInv (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
            (g2HigherDropOp (g2RevOp B a0 ((s : ℂ) * u)) (d + 1)
              (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
                (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
                  (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u))))
            (χ a0 qt'.1, lam a0 qt'.1 * qt'.2)) =
          u * ∑ d ∈ Finset.range (r + 1),
            J a0 qt'.1 * g2HalfFormPullInv (χInv (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
              (g2HigherDropOp (g2RevOp B a0 ((s : ℂ) * u)) (d + 1)
                (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
                  (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
                    (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u))))
              (χ a0 qt'.1, lam a0 qt'.1 * qt'.2) := by
        rw [← Finset.mul_sum]; ring
      rw [hmul_comm]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      let q1 : G1Q := χInv (a0 - (s : ℂ) * u) (χ a0 qt'.1)
      have hq1_VB : q1 ∈ V_B := (hV2_map _ hsu _ hχq'_V2).2.1
      have hχq1 : χ (a0 - (s : ℂ) * u) q1 = χ a0 qt'.1 := (hV2_map _ hsu _ hχq'_V2).2.2.2
      have hrev_q1 : χInv a0 (χ (a0 - (s : ℂ) * u) q1) = qt'.1 := by rw [hχq1, hinvq']
      have hlam_q1_ne : lam (a0 - (s : ℂ) * u) q1 ≠ 0 := (hNonZero _ hsu q1 hq1_VB).1
      let O_u : Set G1Q := {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2 ∧ χInv a0 (χ (a0 - (s : ℂ) * u) w) ∈ V_n'}
      have hOu_open : IsOpen O_u := by
        have hO1 : IsOpen {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2} :=
          (hχ_cont _ hsu).isOpen_inter_preimage hVB hV2
        have hcomp_cont : ContinuousOn (fun w => χInv a0 (χ (a0 - (s : ℂ) * u) w))
            {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2} :=
          hχInv_cont.comp ((hχ_cont _ hsu).mono fun _ hw => hw.1) (fun _ hw => hV2B hw.2)
        have hO2 := hcomp_cont.isOpen_inter_preimage hO1 hVn'_open
        convert hO2 using 1
        ext w
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      have hq1_Ou : q1 ∈ O_u := ⟨hq1_VB, by rw [hχq1]; exact hχq'_V2, by rw [hrev_q1]; exact hqt'.1⟩
      have hEq_O : Set.EqOn
          (g2HalfFormPull (g2RevChi χ χInv a0 ((s : ℂ) * u))
            (g2RevLam χ χInv lam a0 ((s : ℂ) * u)) (g2RevJ χ χInv J a0 ((s : ℂ) * u))
            (g2InteractionPrefix (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
              (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) n (r - d) (r - d) ((s : ℂ) * u)))
          (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
            (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
              (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u)))
          (g1ConeDom O_u) := by
        intro w hw
        let q'' : G1Q := χInv a0 (χ (a0 - (s : ℂ) * u) w.1)
        have hq''_Vn' : q'' ∈ V_n' := hw.1.2.2
        have hq''_VB : q'' ∈ V_B := hV2B (hVn2 hq''_Vn'.1)
        have hχa0_q'' : χ a0 q'' = χ (a0 - (s : ℂ) * u) w.1 := (hV2_map a0 ha0 _ hw.1.2.1).2.2.2
        have hlam_q''_ne : lam a0 q'' ≠ 0 := (hNonZero a0 ha0 q'' hq''_VB).1
        have hJ_q''_ne : J a0 q'' ≠ 0 := (hNonZero a0 ha0 q'' hq''_VB).2
        have hlam_w_ne : lam (a0 - (s : ℂ) * u) w.1 ≠ 0 := (hNonZero _ hsu w.1 hw.1.1).1
        have ht''_ne : (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (inv_ne_zero hlam_q''_ne) hlam_w_ne) hw.2
        have hih := ih (r - d) (by omega) ((s : ℂ) * u) hsu (q'', (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2)
          ⟨hq''_Vn', ht''_ne⟩
        have hχw : g2RevChi χ χInv a0 ((s : ℂ) * u) w.1 = q'' := rfl
        have hlamw : g2RevLam χ χInv lam a0 ((s : ℂ) * u) w.1 = (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 := rfl
        have hJw : g2RevJ χ χInv J a0 ((s : ℂ) * u) w.1 = (J a0 q'')⁻¹ * J (a0 - (s : ℂ) * u) w.1 := rfl
        unfold g2HalfFormPull
        rw [hχw, hlamw, hJw, hih]
        unfold g2HalfFormPull
        rw [hχa0_q'']
        have ht_eq : lam a0 q'' * ((lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2) =
            lam (a0 - (s : ℂ) * u) w.1 * w.2 := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hlam_q''_ne, one_mul]
        rw [ht_eq]
        have hJ_eq : (J a0 q'')⁻¹ * J (a0 - (s : ℂ) * u) w.1 * J a0 q'' = J (a0 - (s : ℂ) * u) w.1 := by
          rw [mul_comm ((J a0 q'')⁻¹), mul_assoc, inv_mul_cancel₀ hJ_q''_ne, mul_one]
        rw [← mul_assoc, hJ_eq]
      have ht1_eq : (g2RevLam χ χInv lam a0 ((s : ℂ) * u) q1)⁻¹ * qt'.2 =
          (lam (a0 - (s : ℂ) * u) q1)⁻¹ * (lam a0 qt'.1 * qt'.2) := by
        unfold g2RevLam; rw [hrev_q1, mul_inv, inv_inv]; ring
      have hJ1_eq : (g2RevJ χ χInv J a0 ((s : ℂ) * u) q1)⁻¹ = J a0 qt'.1 * (J (a0 - (s : ℂ) * u) q1)⁻¹ := by
        unfold g2RevJ; rw [hrev_q1, mul_inv, inv_inv, mul_comm]
      have ht1_ne : (lam (a0 - (s : ℂ) * u) q1)⁻¹ * (lam a0 qt'.1 * qt'.2) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hlam_q1_ne) (mul_ne_zero hlama0_ne hqt'.2)
      have hχinv1 : g2RevChiInv χ χInv a0 ((s : ℂ) * u) qt'.1 = q1 := rfl
      unfold g2HalfFormPullInv
      rw [hχinv1, hJ1_eq, ht1_eq, mul_assoc]
      congr 2
      exact sg3HigherDropOp_congr (sg3ConeDom_isOpen hOu_open) _ (d + 1) hEq_O ⟨hq1_Ou, ht1_ne⟩

private lemma sg3SInv_eq_Wtilde
    (hG2b : T_g_2b_inter_engine_v1)
    {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q}
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hDaConv : Convex ℝ D_a)
    (hFlow : g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B B χ χInv lam J)
    {a0 : ℂ} (ha0 : a0 ∈ D_a) {W_dom : Set G1Q}
    (hWdom2 : W_dom ⊆ V_2) (hWdom_inv : ∀ q ∈ W_dom, χInv a0 q ∈ V_2)
    (n : G1ModForm) :
    let ntilde : G1ModForm :=
      fun r q t => g2HalfFormPullInv (χInv a0) (lam a0) (J a0) (g1ModPiece n r) (q, t)
    g1ModEqOn (g1ConeDom W_dom)
      (g2TangentEvolInv B χ χInv lam J a0 n)
      (g2InteractionEvol (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
        (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde a0) := by
  intro ntilde r qt hqt
  obtain ⟨_, hDa0, _, _, _, hV2, hVB, _, _, hV2B, hχA, hχInvA, _, _, _, _, hV2_map, hNZ, hInit0, _⟩ := hFlow
  have hqV2 : qt.1 ∈ V_2 := hWdom2 hqt.1
  have hq'V2 : χInv a0 qt.1 ∈ V_2 := hWdom_inv qt.1 hqt.1
  have hχq' : χ a0 (χInv a0 qt.1) = qt.1 := (hV2_map a0 ha0 qt.1 hqV2).2.2.2
  have hq'VB : χInv a0 qt.1 ∈ V_B := hV2B hq'V2
  have hJne : J a0 (χInv a0 qt.1) ≠ 0 := (hNZ a0 ha0 _ hq'VB).2.1
  have hlamne : lam a0 (χInv a0 qt.1) ≠ 0 := (hNZ a0 ha0 _ hq'VB).1
  have hpull := sg3RevInter_eq_pull (B := B) hG2b hDaConv hV2 hV2 hVB Set.Subset.rfl hV2B hχA hχInvA
    hV2_map (fun a ha q hq => ⟨(hNZ a ha q hq).1, (hNZ a ha q hq).2.1⟩) ha0 n r a0
    (by simpa using hDa0) (χInv a0 qt.1, (lam a0 (χInv a0 qt.1))⁻¹ * qt.2)
    ⟨⟨hq'V2, by rwa [hχq']⟩, mul_ne_zero (inv_ne_zero hlamne) hqt.2⟩
  have h0q := hInit0 qt.1 (hV2B hqV2)
  have hχa : g2RevChi χ χInv a0 a0 qt.1 = χInv a0 qt.1 := by
    unfold g2RevChi; rw [sub_self, h0q.1]
  have hlama : g2RevLam χ χInv lam a0 a0 qt.1 = (lam a0 (χInv a0 qt.1))⁻¹ := by
    unfold g2RevLam; rw [sub_self, h0q.1, h0q.2.1, mul_one]
  have hJa : g2RevJ χ χInv J a0 a0 qt.1 = (J a0 (χInv a0 qt.1))⁻¹ := by
    unfold g2RevJ; rw [sub_self, h0q.1, h0q.2.2, mul_one]
  unfold g2TangentEvolInv g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece
  dsimp only
  rw [hχa, hlama, hJa, hpull]
  unfold g2HalfFormPull; dsimp only
  rw [hχq', ← mul_assoc, inv_mul_cancel₀ hJne, one_mul, ← mul_assoc, mul_inv_cancel₀ hlamne, one_mul]

private lemma sg3SInv_loc
    (hG2b : T_g_2b_inter_engine_v1)
    {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q}
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hDaConv : Convex ℝ D_a)
    (hFlow : g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B B χ χInv lam J)
    {a0 : ℂ} (ha0 : a0 ∈ D_a) {n₁ n₂ : G1ModForm}
    (hEq : g1ModEqOn (g1ConeDom V_1) n₁ n₂) :
    g1ModEqOn (g1ConeDom V_0)
      (g2TangentEvolInv B χ χInv lam J a0 n₁) (g2TangentEvolInv B χ χInv lam J a0 n₂) := by
  have ⟨_, hDa0, _, hV0, _, _, hVB, hV01, hV12, hV2B, hχA, _, hlamA, _, hV0_map, _, hV2_map, hNZ, _, _⟩ := hFlow
  have hW1 := sg3SInv_eq_Wtilde hG2b hDaConv hFlow ha0 (hV01.trans hV12)
    (fun q hq => hV12 (hV0_map a0 ha0 q hq).2) n₁
  have hW2 := sg3SInv_eq_Wtilde hG2b hDaConv hFlow ha0 (hV01.trans hV12)
    (fun q hq => hV12 (hV0_map a0 ha0 q hq).2) n₂
  let D_rev : Set ℂ := {u | a0 - u ∈ D_a}
  have hDrev_star : ∀ u ∈ D_rev, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * u ∈ D_rev := fun u hu s hs => by
    change a0 - (s : ℂ) * u ∈ D_a
    have hcomb : a0 - (s : ℂ) * u = (1 - s) • a0 + s • (a0 - u) := by simp [Complex.real_smul]; ring
    rw [hcomb]; exact hDaConv ha0 hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hnt_eq : g1ModEqOn (g1ConeDom V_0)
      (fun r q t => g2HalfFormPullInv (χInv a0) (lam a0) (J a0) (g1ModPiece n₁ r) (q, t))
      (fun r q t => g2HalfFormPullInv (χInv a0) (lam a0) (J a0) (g1ModPiece n₂ r) (q, t)) := by
    intro r qt hqt
    have hq'V1 : χInv a0 qt.1 ∈ V_1 := (hV0_map a0 ha0 qt.1 hqt.1).2
    have hlamne : lam a0 (χInv a0 qt.1) ≠ 0 := (hNZ a0 ha0 _ (hV2B (hV12 hq'V1))).1
    unfold g2HalfFormPullInv g1ModPiece; dsimp only
    rw [hEq r (χInv a0 qt.1, (lam a0 (χInv a0 qt.1))⁻¹ * qt.2) ⟨hq'V1, mul_ne_zero (inv_ne_zero hlamne) hqt.2⟩]
  have hloc := hG2b.2.1 D_rev V_0 V_B (g2RevOp B a0) (fun v => χ (a0 - v))
    (fun v => χInv (a0 - v)) (fun v => lam (a0 - v)) (fun v => J (a0 - v)) _ _
    hV0 hVB hDrev_star
    (fun u hu => continuousOn_pi.mpr fun k q hq =>
      ((hχA k (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
    (fun u hu q hq => (hV2_map _ hu q (hV12 (hV01 hq))).2.1)
    (fun u hu q hq => (hV2_map _ hu q (hV12 (hV01 hq))).2.2.2)
    (fun u hu => fun q hq => ((hlamA (a0 - u, q) ⟨hu, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt)
    (fun u hu q hq => (hNZ _ hu q hq).1) hnt_eq
  intro r qt hqt
  rw [hW1 r qt hqt, hW2 r qt hqt]
  exact hloc r a0 (by change a0 - a0 ∈ D_a; simpa using hDa0) qt hqt

private lemma sg3Thickening_segment {D_a : Set ℂ} (hDa : IsOpen D_a) (hDaConv : Convex ℝ D_a)
    (hDa0 : (0 : ℂ) ∈ D_a) {a0 : ℂ} (ha0 : a0 ∈ D_a) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ Metric.ball a0 δ, ∀ u : ℂ,
        (∃ s ∈ Set.Icc (0 : ℝ) 1, ‖u - (s : ℂ) * a0‖ < δ) → a - u ∈ D_a := by
  let L : Set ℂ := (fun s : ℝ => (s : ℂ) * a0) '' Set.Icc (0 : ℝ) 1
  have hL_comp : IsCompact L := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hL_sub : L ⊆ D_a := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    have hcomb : (s : ℂ) * a0 = (1 - s) • (0 : ℂ) + s • a0 := by simp [Complex.real_smul]
    rw [hcomb]; exact hDaConv hDa0 ha0 (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hrad : ∀ z ∈ L, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ D_a :=
    fun z hz => Metric.isOpen_iff.mp hDa z (hL_sub hz)
  choose r hr_pos hr_sub using hrad
  have hcov : L ⊆ ⋃ z : L, Metric.ball z.1 (r z.1 z.2 / 2) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos z hz))⟩
  obtain ⟨t, ht⟩ := hL_comp.elim_finite_subcover (fun z : L => Metric.ball z.1 (r z.1 z.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0L : (0 : ℂ) ∈ L := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hmem := ht h0L
    simp [hemp] at hmem
  let ε : ℝ := t.inf' ht_ne (fun z => r z.1 z.2 / 2)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro z _; exact half_pos (hr_pos z.1 z.2)
  refine ⟨ε / 2, half_pos hε_pos, fun a ha u ⟨s, hs, hu⟩ => ?_⟩
  have h1sL : ((1 - s : ℝ) : ℂ) * a0 ∈ L := ⟨1 - s, ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩, rfl⟩
  have hmem := ht h1sL
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨z, hzt, hzball⟩ := hmem
  apply hr_sub z.1 z.2
  rw [Metric.mem_ball] at ha hzball ⊢
  have hdist1 : dist (a - u) (((1 - s : ℝ) : ℂ) * a0) < ε := by
    rw [dist_eq_norm]
    have heq : (a - u) - ((1 - s : ℝ) : ℂ) * a0 = (a - a0) - (u - (s : ℂ) * a0) := by push_cast; ring
    rw [heq]
    calc ‖(a - a0) - (u - (s : ℂ) * a0)‖ ≤ ‖a - a0‖ + ‖u - (s : ℂ) * a0‖ := norm_sub_le _ _
      _ = dist a a0 + ‖u - (s : ℂ) * a0‖ := by rw [dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add ha hu
      _ = ε := add_halves ε
  have hε_le : ε ≤ r z.1 z.2 / 2 := Finset.inf'_le (fun w : L => r w.1 w.2 / 2) hzt
  calc dist (a - u) z.1
      ≤ dist (a - u) (((1 - s : ℝ) : ℂ) * a0) + dist (((1 - s : ℝ) : ℂ) * a0) z.1 := dist_triangle _ _ _
    _ < ε + r z.1 z.2 / 2 := add_lt_add hdist1 hzball
    _ ≤ r z.1 z.2 / 2 + r z.1 z.2 / 2 := by linarith
    _ = r z.1 z.2 := add_halves _

private lemma sg3SInv_joint_and_gevrey
    (hG2b : T_g_2b_inter_engine_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_1 V_2 V_3 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hS : IsOpen S_μ) (hDaConv : Convex ℝ D_a) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hFlow1 : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_1 V_2 V_3 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlamA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    {d : ℤ} {n : E_μ → G1ModForm}
    (_hn_ana : ∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_2) (n μ))
    (hn_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => n p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2))
    (hn_gev : ∀ (K_μ : Set E_μ) (K_W2 : Set G1ModPt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W2 → K_W2 ⊆ g1ConeDom V_2 →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W2 n M A) :
    (∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        g2TangentEvolInv (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) p.1.2 (n p.1.1) r p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1)) ∧
    (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W1 : Set G1ModPt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a →
      IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
      ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W1
        (fun p => g2TangentEvolInv (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) p.2 (n p.1)) M' A') := by
  by_cases hSne : S_μ.Nonempty
  · obtain ⟨μ_wit, hμ_wit⟩ := hSne
    obtain ⟨hDa, hDa0, _, hV1, _, _, hVB, hV12, hV23, hV3B, _, _, _, _, _, _, _, _, _, _⟩ := hFlow1 μ_wit hμ_wit
    have hV1B : V_1 ⊆ V_B := hV12.trans (hV23.trans hV3B)
    -- Local reverse-flow helper on a thickened ball around any a0 ∈ D_a!
    have hLocal : ∀ a0 ∈ D_a, ∃ δ > 0,
        Metric.ball a0 δ ⊆ D_a ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt =>
            g2TangentEvolInv (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) p.1.2 (n p.1.1) r p.2.1 p.2.2)
          ((S_μ ×ˢ Metric.ball a0 δ) ×ˢ g1ConeDom V_1)) ∧
        (∀ (K_μ : Set E_μ) (K_W1 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ Metric.closedBall a0 (δ / 2)) K_W1
            (fun p => g2TangentEvolInv (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) p.2 (n p.1)) M' A') := by
      intro a0 ha0
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := sg3Thickening_segment hDa hDaConv hDa0 ha0
      let B_a : Set ℂ := Metric.ball a0 δ
      let D_rev : Set ℂ := {u : ℂ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖u - (s : ℂ) * a0‖ < δ}
      have hBa_open : IsOpen B_a := Metric.isOpen_ball
      have hBa_sub : B_a ⊆ D_a := fun a ha => by
        have := hδ_sub a ha 0 ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hδ_pos⟩
        simpa using this
      have hDrev_open : IsOpen D_rev := by
        have heq : D_rev = ⋃ s : Set.Icc (0 : ℝ) 1, Metric.ball ((s.1 : ℂ) * a0) δ := by
          ext u; simp [D_rev, Metric.mem_ball, dist_eq_norm]
        rw [heq]; exact isOpen_iUnion fun _ => Metric.isOpen_ball
      have hDrev_star : ∀ u ∈ D_rev, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * u ∈ D_rev := by
        rintro u ⟨s, hs, hu⟩ t ht
        refine ⟨t * s, ⟨mul_nonneg ht.1 hs.1, (mul_le_mul ht.2 hs.2 hs.1 zero_le_one).trans_eq (one_mul 1)⟩, ?_⟩
        have heq : (t : ℂ) * u - ((t * s : ℝ) : ℂ) * a0 = (t : ℂ) * (u - (s : ℂ) * a0) := by push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖u - (s : ℂ) * a0‖ ≤ 1 * ‖u - (s : ℂ) * a0‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖u - (s : ℂ) * a0‖ := one_mul _
          _ < δ := hu
      have hBa_Drev : B_a ⊆ D_rev := fun a ha => ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [B_a, Metric.mem_ball, dist_eq_norm] using ha⟩
      let B_rev : (E_μ × ℂ) → ℂ → F1ZSym := fun p u => g2RevOp (B p.1) p.2 u
      let χ_rev : (E_μ × ℂ) → ℂ → G1Q → G1Q := fun p u => χ p.1 (p.2 - u)
      let χInv_rev : (E_μ × ℂ) → ℂ → G1Q → G1Q := fun p u => χInv p.1 (p.2 - u)
      let lam_rev : (E_μ × ℂ) → ℂ → G1Q → ℂ := fun p u => lam p.1 (p.2 - u)
      let J_rev : (E_μ × ℂ) → ℂ → G1Q → ℂ := fun p u => J p.1 (p.2 - u)
      let ntilde : (E_μ × ℂ) → G1ModForm :=
        fun p r q t => g2HalfFormPullInv (χInv p.1 p.2) (lam p.1 p.2) (J p.1 p.2) (g1ModPiece (n p.1) r) (q, t)
      have hSub_map : ∀ p : (E_μ × ℂ) × ℂ, p ∈ (S_μ ×ˢ B_a) ×ˢ D_rev → (p.1.1, p.1.2 - p.2) ∈ S_μ ×ˢ D_a :=
        fun p hp => ⟨hp.1.1, hδ_sub p.1.2 hp.1.2 p.2 hp.2⟩
      have hSub_ana : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × ℂ => (p.1.1, p.1.2 - p.2)) ((S_μ ×ˢ B_a) ×ˢ D_rev) :=
        fun _ _ => (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).sub analyticAt_snd)
      have hBA_rev : ∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × F1PhasePt => B_rev p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ g1Tube V_B rZ rTheta) := fun l p hp =>
        analyticAt_const.mul (AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × F1PhasePt => B q.1.1 q.1.2 (1 - (l : ℤ)) q.2.1 q.2.2)
          (f := fun x : ((E_μ × ℂ) × ℂ) × F1PhasePt => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hBA l ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd))
      have hχA_rev : ∀ i : Fin 2, AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => χ_rev p.1.1 p.1.2 p.2 i)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_B) := fun i p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => χ q.1.1 q.1.2 q.2 i)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hχA i ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hχInvA_rev : ∀ i : Fin 2, AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => χInv_rev p.1.1 p.1.2 p.2 i)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_1) := fun i p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 i)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hχInvA i ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hV1B hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hlamA_rev : AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => lam_rev p.1.1 p.1.2 p.2)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_B) := fun p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => lam q.1.1 q.1.2 q.2)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hlamA ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hJA_rev : AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => J_rev p.1.1 p.1.2 p.2)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_B) := fun p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => J q.1.1 q.1.2 q.2)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hJA ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hχInv_pt : ∀ p : (E_μ × ℂ) × G1ModPt, p ∈ (S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1 →
          χInv p.1.1 p.1.2 p.2.1 ∈ V_2 := fun p hp =>
        ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) p.2.1 hp.2.1).2
      have hPsiInv_ana : ∀ p : (E_μ × ℂ) × G1ModPt, p ∈ (S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1 →
          AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt =>
            (x.1.1, (χInv x.1.1 x.1.2 x.2.1, (lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2))) p := by
        intro p hp
        have hq'V2 : χInv p.1.1 p.1.2 p.2.1 ∈ V_2 := hχInv_pt p hp
        have hq'VB : χInv p.1.1 p.1.2 p.2.1 ∈ V_B := hV3B (hV23 hq'V2)
        have hχI_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => χInv x.1.1 x.1.2 x.2.1) p :=
          AnalyticAt.pi fun k =>
            AnalyticAt.comp
              (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 k)
              (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
              (hχInvA k (p.1, p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hV1B hp.2.1⟩)
              (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
        have hlam_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1)) p :=
          AnalyticAt.comp
            (g := fun q : (E_μ × ℂ) × G1Q => lam q.1.1 q.1.2 q.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, χInv x.1.1 x.1.2 x.2.1))
            (hlamA (p.1, χInv p.1.1 p.1.2 p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hq'VB⟩)
            (analyticAt_fst.prod hχI_at)
        have hlam_ne : lam p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1) ≠ 0 :=
          ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) _ hq'VB).1
        exact (analyticAt_fst.comp analyticAt_fst).prod
          (hχI_at.prod ((hlam_at.inv hlam_ne).mul (analyticAt_snd.comp analyticAt_snd)))
      have hnt_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => ntilde p.1 r p.2.1 p.2.2) ((S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1) := by
        intro r p hp
        have hq'V2 : χInv p.1.1 p.1.2 p.2.1 ∈ V_2 := hχInv_pt p hp
        have hq'VB : χInv p.1.1 p.1.2 p.2.1 ∈ V_B := hV3B (hV23 hq'V2)
        have hχI_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => χInv x.1.1 x.1.2 x.2.1) p :=
          AnalyticAt.pi fun k =>
            AnalyticAt.comp
              (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 k)
              (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
              (hχInvA k (p.1, p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hV1B hp.2.1⟩)
              (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
        have hJ_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1)) p :=
          AnalyticAt.comp
            (g := fun q : (E_μ × ℂ) × G1Q => J q.1.1 q.1.2 q.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, χInv x.1.1 x.1.2 x.2.1))
            (hJA (p.1, χInv p.1.1 p.1.2 p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hq'VB⟩)
            (analyticAt_fst.prod hχI_at)
        have hJ_ne : J p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1) ≠ 0 :=
          ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) _ hq'VB).2.1
        have hlam_ne : lam p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1) ≠ 0 :=
          ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) _ hq'VB).1
        have hn_at : AnalyticAt ℂ
            (fun x : (E_μ × ℂ) × G1ModPt =>
              n x.1.1 r (χInv x.1.1 x.1.2 x.2.1) ((lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2)) p :=
          AnalyticAt.comp
            (g := fun q : E_μ × G1ModPt => n q.1 r q.2.1 q.2.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt =>
              (x.1.1, (χInv x.1.1 x.1.2 x.2.1, (lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2)))
            (hn_joint r (p.1.1, (χInv p.1.1 p.1.2 p.2.1, (lam p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1))⁻¹ * p.2.2))
              ⟨hp.1.1, hq'V2, mul_ne_zero (inv_ne_zero hlam_ne) hp.2.2⟩)
            (hPsiInv_ana p hp)
        exact (hJ_at.inv hJ_ne).mul hn_at
      have hW_joint := hG2b.2.2.1 (E_μ × ℂ) (S_μ ×ˢ B_a) D_rev V_1 V_B rZ rTheta
        B_rev χ_rev χInv_rev lam_rev J_rev ntilde
        (hS.prod hBa_open) hDrev_open hDrev_star hV1 hVB hrZ hrTheta
        hBA_rev hχA_rev hχInvA_rev hlamA_rev hJA_rev
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.1)
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.2.2)
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).1)
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).2.1)
        hnt_joint
      have hEq_on_Ba : ∀ r : ℕ, Set.EqOn
          (fun p : (E_μ × ℂ) × G1ModPt =>
            g2TangentEvolInv (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) p.1.2 (n p.1.1) r p.2.1 p.2.2)
          (fun p : (E_μ × ℂ) × G1ModPt =>
            g2InteractionPrefix (B_rev p.1) (χ_rev p.1) (χInv_rev p.1) (lam_rev p.1) (J_rev p.1) (ntilde p.1)
              r r p.1.2 p.2)
          ((S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1) := fun r p hp =>
        sg3SInv_eq_Wtilde hG2b hDaConv (hFlow1 p.1.1 hp.1.1) (hBa_sub hp.1.2) (hV12.trans hV23)
          (fun q hq => hV23 (((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) q hq).2))
          (n p.1.1) r p.2 hp.2
      refine ⟨δ, hδ_pos, hBa_sub, fun r p hp => ?_, fun K_μ K_W1 hKμ hKμS hKW1 hKW1sub => ?_⟩
      · have hdiag : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => ((x.1, x.1.2), x.2)) p :=
          (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
        have hW_at : AnalyticAt ℂ
            (fun x : (E_μ × ℂ) × G1ModPt =>
              g2InteractionPrefix (B_rev x.1) (χ_rev x.1) (χInv_rev x.1) (lam_rev x.1) (J_rev x.1) (ntilde x.1)
                r r x.1.2 x.2) p :=
          AnalyticAt.comp
            (g := fun q : ((E_μ × ℂ) × ℂ) × G1ModPt =>
              g2InteractionPrefix (B_rev q.1.1) (χ_rev q.1.1) (χInv_rev q.1.1) (lam_rev q.1.1) (J_rev q.1.1)
                (ntilde q.1.1) r r q.1.2 q.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt => ((x.1, x.1.2), x.2))
            (hW_joint r ((p.1, p.1.2), p.2) ⟨⟨hp.1, hBa_Drev hp.1.2⟩, hp.2⟩) hdiag
        exact hW_at.congr (Filter.eventuallyEq_of_mem
          (((hS.prod hBa_open).prod (sg3ConeDom_isOpen hV1)).mem_nhds hp)
          fun x hx => (hEq_on_Ba r hx).symm)
      · let K_b : Set ℂ := Metric.closedBall a0 (δ / 2)
        have hKb_comp : IsCompact K_b := isCompact_closedBall a0 (δ / 2)
        have hKb_Ba : K_b ⊆ B_a := Metric.closedBall_subset_ball (half_lt_self hδ_pos)
        let K_u : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ K_b)
        have hKu_comp : IsCompact K_u :=
          (isCompact_Icc.prod hKb_comp).image ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
        have hKu_Drev : K_u ⊆ D_rev := by
          rintro _ ⟨⟨s, b⟩, ⟨hs, hb⟩, rfl⟩
          refine ⟨s, hs, ?_⟩
          have heq : (s : ℂ) * b - (s : ℂ) * a0 = (s : ℂ) * (b - a0) := by ring
          rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          have hble : ‖b - a0‖ ≤ δ / 2 := by simpa [K_b, Metric.mem_closedBall, dist_eq_norm] using hb
          calc s * ‖b - a0‖ ≤ 1 * (δ / 2) := mul_le_mul hs.2 hble (norm_nonneg _) zero_le_one
            _ < δ := by linarith
        have hKu_star : ∀ u ∈ K_u, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * u ∈ K_u := by
          rintro _ ⟨⟨s, b⟩, ⟨hs, hb⟩, rfl⟩ t ht
          refine ⟨(t * s, b), ⟨⟨mul_nonneg ht.1 hs.1, (mul_le_mul ht.2 hs.2 hs.1 zero_le_one).trans_eq (one_mul 1)⟩, hb⟩, ?_⟩
          push_cast; ring
        have hKb_Ku : K_b ⊆ K_u := fun b hb => ⟨(1, b), ⟨⟨zero_le_one, le_rfl⟩, hb⟩, by simp⟩
        have hBrev_ana : ∀ p ∈ S_μ ×ˢ B_a, ∀ u ∈ D_rev, f1ZIsAnalytic 1 (g1Tube V_B rZ rTheta) (B_rev p u) := by
          intro p hp u hu
          have hb := (hB_skew p.1 hp.1 (p.2 - u) (hδ_sub p.2 hp.2 u hu)).1
          refine ⟨fun deg hd q hq => by unfold B_rev g2RevOp f1ZSmul; rw [hb.1 deg hd q hq, mul_zero],
            hb.2.1, hb.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
          · refine ⟨fun q hq => analyticAt_const.mul ((hb.2.2.2.1 r).1 q hq), fun q hq c hc => ?_⟩
            unfold f1Piece f1ToDrop B_rev g2RevOp f1ZSmul
            have hh := (hb.2.2.2.1 r).2 q hq c hc; unfold f1Piece f1ToDrop at hh; rw [hh]; ring
          · obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hb.2.2.2.2 K hK hKU
            exact ⟨M0, A0, hM0, hA0, fun r q hq => by
              unfold f1ToDrop B_rev g2RevOp f1ZSmul; rw [norm_mul, norm_neg, norm_one, one_mul]; exact hbd r q hq⟩
        have hBrev_gev : ∀ (K_p : Set (E_μ × ℂ)) (K_u' : Set ℂ) (K_U : Set F1PhasePt),
            IsCompact K_p → K_p ⊆ S_μ ×ˢ B_a → IsCompact K_u' → K_u' ⊆ D_rev →
            IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
            ∃ M A : ℝ, f1DropHasUniformGevrey (K_p ×ˢ K_u') K_U (fun x => f1ToDrop 1 (B_rev x.1 x.2)) M A := by
          intro K_p K_u' K_U hKp hKpS hKu' hKu'D hKU hKUU
          let K_μ1 := Prod.fst '' K_p
          let K_a1 := (fun x : (E_μ × ℂ) × ℂ => x.1.2 - x.2) '' (K_p ×ˢ K_u')
          have hKμ1 : IsCompact K_μ1 := hKp.image continuous_fst
          have hKμ1S : K_μ1 ⊆ S_μ := by rintro _ ⟨p, hp, rfl⟩; exact (hKpS hp).1
          have hKa1 : IsCompact K_a1 :=
            (hKp.prod hKu').image ((continuous_snd.comp continuous_fst).sub continuous_snd)
          have hKa1D : K_a1 ⊆ D_a := by rintro _ ⟨⟨p, u⟩, ⟨hp, hu⟩, rfl⟩; exact hδ_sub p.2 (hKpS hp).2 u (hKu'D hu)
          obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hB_gev K_μ1 K_a1 K_U hKμ1 hKμ1S hKa1 hKa1D hKU hKUU
          refine ⟨M0, A0, hM0, hA0, fun x hx => ⟨hM0, hA0, fun l q hq => ?_⟩⟩
          have h1 := (hbd (x.1.1, x.1.2 - x.2) ⟨⟨x.1, hx.1, rfl⟩, ⟨x, hx, rfl⟩⟩).2.2 l q hq
          unfold f1ToDrop B_rev g2RevOp f1ZSmul; rw [norm_mul, norm_neg, norm_one, one_mul]; exact h1
        have hnt_gev : ∀ (K_p : Set (E_μ × ℂ)) (K_W' : Set G1ModPt),
            IsCompact K_p → K_p ⊆ S_μ ×ˢ B_a → IsCompact K_W' → K_W' ⊆ g1ConeDom V_1 →
            ∃ M A : ℝ, g1ModHasUniformGevrey K_p K_W' ntilde M A := by
          intro K_p K_W' hKp hKpS hKW' hKW'sub
          let K_all := K_p ×ˢ K_W'
          have hKall : IsCompact K_all := hKp.prod hKW'
          have hKall_sub : K_all ⊆ (S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1 := Set.prod_mono hKpS hKW'sub
          by_cases hKne : K_all.Nonempty
          · let K_μ1 := Prod.fst '' K_p
            let Φ2 : (E_μ × ℂ) × G1ModPt → G1ModPt :=
              fun x => (χInv x.1.1 x.1.2 x.2.1, (lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2)
            have hΦ2_cont : ContinuousOn Φ2 K_all := fun x hx =>
              (analyticAt_snd.comp (hPsiInv_ana x (hKall_sub hx))).continuousAt.continuousWithinAt
            have hKW2 : IsCompact (Φ2 '' K_all) := hKall.image_of_continuousOn hΦ2_cont
            have hKW2_sub : Φ2 '' K_all ⊆ g1ConeDom V_2 := by
              rintro _ ⟨x, hx, rfl⟩
              have hxs := hKall_sub hx
              have hq'V2 := hχInv_pt x hxs
              have hlamne : lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1) ≠ 0 :=
                ((hFlow1 x.1.1 hxs.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.1.2 (hBa_sub hxs.1.2) _ (hV3B (hV23 hq'V2))).1
              exact ⟨hq'V2, mul_ne_zero (inv_ne_zero hlamne) hxs.2.2⟩
            obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hn_gev K_μ1 (Φ2 '' K_all) (hKp.image continuous_fst)
              (by rintro _ ⟨p, hp, rfl⟩; exact (hKpS hp).1) hKW2 hKW2_sub
            have hJinv_raw : ContinuousOn
                (fun x : (E_μ × ℂ) × G1ModPt => (J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹) K_all := by
              intro x hx
              have hxs := hKall_sub hx
              have hq'VB : χInv x.1.1 x.1.2 x.2.1 ∈ V_B := hV3B (hV23 (hχInv_pt x hxs))
              have hχI_at : AnalyticAt ℂ (fun y : (E_μ × ℂ) × G1ModPt => χInv y.1.1 y.1.2 y.2.1) x :=
                AnalyticAt.pi fun k =>
                  AnalyticAt.comp
                    (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 k)
                    (f := fun y : (E_μ × ℂ) × G1ModPt => (y.1, y.2.1))
                    (hχInvA k (x.1, x.2.1) ⟨⟨hxs.1.1, hBa_sub hxs.1.2⟩, hV1B hxs.2.1⟩)
                    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
              have hJ_at : AnalyticAt ℂ (fun y : (E_μ × ℂ) × G1ModPt => J y.1.1 y.1.2 (χInv y.1.1 y.1.2 y.2.1)) x :=
                AnalyticAt.comp
                  (g := fun q : (E_μ × ℂ) × G1Q => J q.1.1 q.1.2 q.2)
                  (f := fun y : (E_μ × ℂ) × G1ModPt => (y.1, χInv y.1.1 y.1.2 y.2.1))
                  (hJA (x.1, χInv x.1.1 x.1.2 x.2.1) ⟨⟨hxs.1.1, hBa_sub hxs.1.2⟩, hq'VB⟩)
                  (analyticAt_fst.prod hχI_at)
              have hJ_ne : J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1) ≠ 0 :=
                ((hFlow1 x.1.1 hxs.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.1.2 (hBa_sub hxs.1.2) _ hq'VB).2.1
              exact (hJ_at.inv hJ_ne).continuousAt.continuousWithinAt
            have hJinv_cont : ContinuousOn
                (fun x : (E_μ × ℂ) × G1ModPt => ‖(J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹‖) K_all :=
              hJinv_raw.norm
            obtain ⟨xMax, _, hxMax⟩ := hKall.exists_isMaxOn hKne hJinv_cont
            let C_J : ℝ := ‖(J xMax.1.1 xMax.1.2 (χInv xMax.1.1 xMax.1.2 xMax.2.1))⁻¹‖
            have hCM : 0 ≤ C_J * M0 := by positivity
            refine ⟨C_J * M0, A0, hCM, hA0, fun p hp => ⟨hCM, hA0, fun r qt hqt => ?_⟩⟩
            unfold ntilde g2HalfFormPullInv g1ModPiece; dsimp only
            rw [norm_mul]
            have hJle : ‖(J p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹‖ ≤ C_J := hxMax (a := (p, qt)) ⟨hp, hqt⟩
            calc ‖(J p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹‖ * ‖n p.1 r (χInv p.1 p.2 qt.1) ((lam p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹ * qt.2)‖
                ≤ C_J * (M0 * A0 ^ r * (r.factorial : ℝ)) :=
                  mul_le_mul hJle
                    ((hbd p.1 ⟨p, hp, rfl⟩).2.2 r (Φ2 (p, qt)) ⟨(p, qt), ⟨hp, hqt⟩, rfl⟩)
                    (norm_nonneg _) (norm_nonneg _)
              _ = C_J * M0 * A0 ^ r * (r.factorial : ℝ) := by ring
          · rw [Set.not_nonempty_iff_eq_empty] at hKne
            exact ⟨0, 1, le_rfl, zero_lt_one, fun p hp => ⟨le_rfl, zero_lt_one, fun _ qt hqt =>
              False.elim (by have hmem : (p, qt) ∈ K_all := ⟨hp, hqt⟩; rw [hKne] at hmem; exact hmem)⟩⟩
        obtain ⟨M', A', hM', hA', hbd⟩ := hG2b.2.2.2.2 (E_μ × ℂ) (S_μ ×ˢ B_a) D_rev V_1 V_B rZ rTheta
          B_rev χ_rev χInv_rev lam_rev J_rev ntilde (K_μ ×ˢ K_b) K_u K_W1
          (hS.prod hBa_open) hDrev_open hDrev_star hV1 hVB hrZ hrTheta
          hBrev_ana hBA_rev hBrev_gev hχA_rev hχInvA_rev hlamA_rev hJA_rev
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.1)
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.2.2)
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).1)
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).2.1)
          hnt_joint hnt_gev (hKμ.prod hKb_comp) (Set.prod_mono hKμS hKb_Ba) hKu_comp hKu_Drev hKu_star hKW1 hKW1sub
        refine ⟨M', A', hM', hA', fun p hp => ⟨hM', hA', fun r qt hqt => ?_⟩⟩
        have hEq := hEq_on_Ba r (x := (p, qt)) ⟨⟨hKμS hp.1, hKb_Ba hp.2⟩, hKW1sub hqt⟩
        dsimp only at hEq ⊢
        rw [hEq]
        exact (hbd (p, p.2) ⟨hp, hKb_Ku hp.2⟩).2.2 r qt hqt
    refine ⟨fun r p hp => ?_, fun K_μ K_a K_W1 hKμ hKμS hKa hKaD hKW1 hKW1sub => ?_⟩
    · obtain ⟨δ, hδ_pos, _, hA_loc, _⟩ := hLocal p.1.2 hp.1.2
      exact hA_loc r p ⟨⟨hp.1.1, Metric.mem_ball_self hδ_pos⟩, hp.2⟩
    · by_cases hKane : K_a.Nonempty
      · choose δ hδ_pos _ _ hGev_loc using fun a : K_a => hLocal a.1 (hKaD a.2)
        have hcov : K_a ⊆ ⋃ a : K_a, Metric.ball a.1 (δ a / 2) := fun a ha =>
          Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨a, ha⟩))⟩
        obtain ⟨t, ht⟩ := hKa.elim_finite_subcover (fun a : K_a => Metric.ball a.1 (δ a / 2))
          (fun _ => Metric.isOpen_ball) hcov
        have ht_ne : t.Nonempty := by
          obtain ⟨a0, ha0⟩ := hKane
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hmem := ht ha0; simp [hemp] at hmem
        choose M_t A_t hMA_t using fun a : K_a => hGev_loc a K_μ K_W1 hKμ hKμS hKW1 hKW1sub
        let Mmax : ℝ := t.sup' ht_ne M_t
        let Amax : ℝ := t.sup' ht_ne A_t
        obtain ⟨a_wit, ha_wit⟩ := ht_ne
        have hM0 : 0 ≤ Mmax := (hMA_t a_wit).1.trans (Finset.le_sup' M_t ha_wit)
        have hA0 : 0 < Amax := lt_of_lt_of_le (hMA_t a_wit).2.1 (Finset.le_sup' A_t ha_wit)
        refine ⟨Mmax, Amax, hM0, hA0, fun p hp => ⟨hM0, hA0, fun r qt hqt => ?_⟩⟩
        have hmem := ht hp.2
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨a, hat, haball⟩ := hmem
        have hbd := ((hMA_t a).2.2 p ⟨hp.1, Metric.ball_subset_closedBall haball⟩).2.2 r qt hqt
        have hMa : M_t a ≤ Mmax := Finset.le_sup' M_t hat
        have hAa : A_t a ≤ Amax := Finset.le_sup' A_t hat
        have hAa0 : 0 ≤ A_t a := le_of_lt (hMA_t a).2.1
        calc ‖g2TangentEvolInv (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) p.2 (n p.1) r qt.1 qt.2‖
            ≤ M_t a * (A_t a) ^ r * (r.factorial : ℝ) := hbd
          _ ≤ Mmax * Amax ^ r * (r.factorial : ℝ) := by gcongr
      · rw [Set.not_nonempty_iff_eq_empty] at hKane; subst hKane
        exact ⟨0, 1, le_rfl, zero_lt_one, fun _ hp => False.elim hp.2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact ⟨fun _ p hp => False.elim (by have h := hp.1.1; rw [hSne] at h; exact h),
      fun _ _ _ _ hKμS _ _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun p hp =>
        False.elim (by have h := hKμS hp.1; rw [hSne] at h; exact h)⟩⟩

private lemma sg3TangentSkew_mono {U0 U : Set F1PhasePt}
    (hU0 : IsOpen U0) (hU0c : f1IsConic U0) (hsub : U0 ⊆ U)
    {B : F1ZSym} (hB : g2IsTangentSkewOp U B) : g2IsTangentSkewOp U0 B :=
  ⟨sg3ZAnalytic_mono hU0 hU0c hsub hB.1,
   fun deg pt hpt => hB.2.1 deg pt (hsub hpt),
   fun pt hpt => hB.2.2 pt ⟨hsub hpt.1, hpt.2⟩⟩

private lemma sg3Part3a
    (hG1 : T_g_1_local_model_v1) (hG2b : T_g_2b_inter_engine_v1) (hG2 : T_g_2_tangent_transport_v1) :
    ∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ)
      (V_src0 V_src : Set G1Q) (rZ_src0 rTheta_src0 rZ_src rTheta_src : ℝ)
      (V_0 V_1 V_2 V_3 V_4 V_5 V_6 V_B : Set G1Q) (rZ_in rTheta_in rZ rTheta : ℝ)
      (B : E_μ → ℂ → F1ZSym)
      (χ χInv : E_μ → ℂ → G1Q → G1Q) (lam J : E_μ → ℂ → G1Q → ℂ)
      (φ : E_μ → ℂ → F1ZSym → F1ZSym)
      (φ0Inv : E_μ → F1ZSym → F1ZSym) (φBInv : E_μ → ℂ → F1ZSym → F1ZSym)
      (τ0 τ0Inv : E_μ → G1ModForm → G1ModForm),
      IsOpen S_μ → Convex ℝ D_a →
      IsOpen V_src0 → IsOpen V_src → V_src0 ⊆ V_src →
      0 < rZ_src0 → 0 < rTheta_src0 → rZ_src0 ≤ rZ_src → rTheta_src0 ≤ rTheta_src →
      0 < rZ_in → 0 < rTheta_in → rZ_in ≤ rZ → rTheta_in ≤ rTheta →
      let U_src := g1Tube V_src rZ_src rTheta_src
      let W_src0 := g1ConeDom V_src0
      let W_src := g1ConeDom V_src
      let U_B := g1Tube V_B rZ rTheta
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp U_B (B μ a)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((S_μ ×ˢ D_a) ×ˢ U_B)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
        IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ U_B →
        ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_1 V_2 V_3 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_2 V_3 V_4 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_3 V_4 V_5 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_4 V_5 V_6 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      (∀ μ ∈ S_μ,
        SG3Semi U_src W_src (g1ConeDom V_6) (φ μ 0) (τ0 μ) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn (g1ConeDom V_1) (τ0 μ f) (τ0 μ g))) →
      (∀ μ ∈ S_μ,
        SG3Semi (g1Tube V_2 rZ_in rTheta_in) (g1ConeDom V_2) W_src0 (φ0Inv μ) (τ0Inv μ) ∧
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τ0Inv μ (τ0 μ f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_4) g → g1ModEqOn (g1ConeDom V_1) (τ0 μ (τ0Inv μ g)) g)) →
      (∀ μ ∈ S_μ, ∀ mOp P, f1ZIsAnalytic mOp U_src P →
        f1ZIsAnalytic mOp (g1Tube V_6 rZ rTheta) (φ μ 0 P) ∧
        (∀ a ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_5 rZ rTheta) (φ μ a P)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => φ μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
          (D_a ×ˢ g1Tube V_5 rZ rTheta)) ∧
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_5 rZ rTheta,
          deriv (fun u => φ μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 mOp (B μ a) (φ μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ mOp Q, f1ZIsAnalytic mOp (g1Tube V_5 rZ rTheta) Q →
        f1ZIsAnalytic mOp (g1Tube V_4 rZ_in rTheta_in) (φBInv μ a Q) ∧
        ∃ ψ : ℂ → F1ZSym,
          (∀ u ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_3 rZ_in rTheta_in) (ψ u)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => ψ p.1 (mOp - (l : ℤ)) p.2.1 p.2.2)
            (D_a ×ˢ g1Tube V_3 rZ_in rTheta_in)) ∧
          f1ZEqOn (g1Tube V_3 rZ_in rTheta_in) (ψ 0) (φBInv μ a Q) ∧
          f1ZEqOn (g1Tube V_3 rZ_in rTheta_in) (ψ a) Q ∧
          (∀ u ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_3 rZ_in rTheta_in,
            deriv (fun w => ψ w (mOp - (l : ℤ)) pt.1 pt.2) u =
              f1ZComm 1 mOp (B μ u) (ψ u) (mOp - (l : ℤ)) pt.1 pt.2)) →
      let SInv : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a g
      let τRaw : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (τ0 μ f) a
      let τRawInv : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => τ0Inv μ (SInv μ a g)
      let φInv : E_μ → ℂ → F1ZSym → F1ZSym :=
        fun μ a Q => φ0Inv μ (φBInv μ a Q)
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        SG3Semi U_src W_src (g1ConeDom V_5) (φ μ a) (τRaw μ a) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn (g1ConeDom V_0) (τRaw μ a f) (τRaw μ a g)) ∧
        SG3Semi (g1Tube V_5 rZ rTheta) (g1ConeDom V_5) W_src0 (φInv μ a) (τRawInv μ a)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τRawInv μ a (τRaw μ a f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_5) g → g1ModEqOn (g1ConeDom V_0) (τRaw μ a (τRawInv μ a g)) g)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_5,
        τRaw μ a g1ModGen 0 qt.1 qt.2 =
          g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece (τ0 μ g1ModGen) 0) qt) ∧
      ((∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × G1ModPt => τ0 p.1 g1ModGen r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_6)) →
       (∀ (K_μ : Set E_μ) (K_W6 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W6 → K_W6 ⊆ g1ConeDom V_6 →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W6 (fun μ => τ0 μ g1ModGen) M A) →
       (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => τRaw p.1.1 p.1.2 g1ModGen r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_5)) ∧
       (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W5 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
          IsCompact K_W5 → K_W5 ⊆ g1ConeDom V_5 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W5
            (fun p => τRaw p.1 p.2 g1ModGen) M' A')) ∧
      (∀ (d : ℤ) (n : E_μ → G1ModForm),
        (∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_5) (n μ)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × G1ModPt => n p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_5)) →
        (∀ (K_μ : Set E_μ) (K_W5 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W5 → K_W5 ⊆ g1ConeDom V_5 →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W5 n M A) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => SInv p.1.1 p.1.2 (n p.1.1) r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_4)) ∧
        (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W4 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a →
          IsCompact K_W4 → K_W4 ⊆ g1ConeDom V_4 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W4
            (fun p => SInv p.1 p.2 (n p.1)) M' A')) := by
  intro E_μ _ _ _ S_μ D_a V_src0 V_src rZ_src0 rTheta_src0 rZ_src rTheta_src
    V_0 V_1 V_2 V_3 V_4 V_5 V_6 V_B rZ_in rTheta_in rZ rTheta B χ χInv lam J φ φ0Inv φBInv τ0 τ0Inv
    hS hDaConv _hVsrc0 hVsrc _hVsrc_sub _hrZs0 _hrTs0 _hrZs_le _hrTs_le hrZin hrTin hrZin_le hrTin_le
    U_src W_src0 W_src _U_B hB_skew hBA hB_gev hFlowAll hχA hχInvA hlamA hJA
    hτ0All hτ0InvAll hφODE hφBInv SInv τRaw τRawInv φInv
  have hrZ : 0 < rZ := lt_of_lt_of_le hrZin hrZin_le
  have hrTheta : 0 < rTheta := lt_of_lt_of_le hrTin hrTin_le
  have hB_skew_in : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ_in rTheta_in) (B μ a) :=
    fun μ hμ a ha => by
      have ⟨_, _, _, _, _, _, hVB, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := (hFlowAll μ hμ).1
      exact sg3TangentSkew_mono (sg3Tube_isOpen hVB) sg3Tube_isConic
        (sg3Tube_mono Set.Subset.rfl hrZin_le hrTin_le) (hB_skew μ hμ a ha)
  have hBA_in : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ_in rTheta_in) := fun l =>
    (hBA l).mono (Set.prod_mono Set.Subset.rfl (sg3Tube_mono Set.Subset.rfl hrZin_le hrTin_le))
  have hB_gev_in : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a →
      IsCompact K_U → K_U ⊆ g1Tube V_B rZ_in rTheta_in →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A :=
    fun Kμ Ka KU h1 h2 h3 h4 h5 h6 =>
      hB_gev Kμ Ka KU h1 h2 h3 h4 h5 (h6.trans (sg3Tube_mono Set.Subset.rfl hrZin_le hrTin_le))
  have hT2_0 := hG2.2.2.1 E_μ S_μ D_a V_0 V_1 V_2 V_B rZ rTheta B χ χInv lam J
    hS hDaConv hrZ hrTheta hB_skew hBA hB_gev (fun μ hμ => (hFlowAll μ hμ).1) hχA hχInvA hlamA hJA
  have hT2_2_in := hG2.2.2.1 E_μ S_μ D_a V_2 V_3 V_4 V_B rZ_in rTheta_in B χ χInv lam J
    hS hDaConv hrZin hrTin hB_skew_in hBA_in hB_gev_in (fun μ hμ => (hFlowAll μ hμ).2.2.1) hχA hχInvA hlamA hJA
  have hT2_3 := hG2.2.2.1 E_μ S_μ D_a V_3 V_4 V_5 V_B rZ rTheta B χ χInv lam J
    hS hDaConv hrZ hrTheta hB_skew hBA hB_gev (fun μ hμ => (hFlowAll μ hμ).2.2.2.1) hχA hχInvA hlamA hJA
  have hT2_4 := hG2.2.2.1 E_μ S_μ D_a V_4 V_5 V_6 V_B rZ rTheta B χ χInv lam J
    hS hDaConv hrZ hrTheta hB_skew hBA hB_gev (fun μ hμ => (hFlowAll μ hμ).2.2.2.2) hχA hχInvA hlamA hJA
  obtain ⟨_h3a0, _h3b0, _h3c0, _h3d10, h3d20, _h3e0, h3f0⟩ := hT2_0
  obtain ⟨_h3a2, h3b2_in, _h3c2, _h3d12, h3d22_in, h3e2_in, _h3f2⟩ := hT2_2_in
  obtain ⟨_h3a3, _h3b3, _h3c3, _h3d13, h3d23, _h3e3, _h3f3⟩ := hT2_3
  obtain ⟨h3a4, h3b4, h3c4, _h3d14, h3d24, h3e4, h3f4⟩ := hT2_4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Semilinearity of τRaw (W_src → W_5), inner locality (W_src0 → W_0), and semilinearity of τRawInv (W_5 → W_src0)
    intro μ hμ a ha
    have hFl0 := (hFlowAll μ hμ).1
    have hFl2 := (hFlowAll μ hμ).2.2.1
    have hFl3 := (hFlowAll μ hμ).2.2.2.1
    have hFl4 := (hFlowAll μ hμ).2.2.2.2
    obtain ⟨_, _, _, _, hV1, _, _, hV01, hV12, _, _, _, _, _, hV0_map, _, _, _, _, _⟩ := hFl0
    have ⟨_, _, _, hV2, hV3, hV4, _, hV23, hV34, _, _, _, _, _, _, _, _, _, _, _⟩ := hFl2
    obtain ⟨_, _, _, _, _, _, _, _, hV45, _, _, _, _, _, _, _, _, _, _, _⟩ := hFl3
    obtain ⟨_, _, _, _, _, hV6, _, _, _, _, _, _, _, _, _, hV5_map, _, _, _, _⟩ := hFl4
    obtain ⟨hτ0, hτ0_loc⟩ := hτ0All μ hμ
    obtain ⟨hτ0Inv, _, _⟩ := hτ0InvAll μ hμ
    have hSemiRaw : SG3Semi U_src W_src (g1ConeDom V_5) (φ μ a) (τRaw μ a) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro f g hfg r qt hqt
        exact h3f4 μ hμ a ha V_6 (τ0 μ f) (τ0 μ g) hV6 Set.Subset.rfl (hτ0.1 f g hfg) qt hqt (hV5_map a ha qt.1 hqt.1).1 r
      · intro d f hf
        exact ((h3a4 μ hμ d (τ0 μ f) (hτ0.2.1 d f hf)).2.1 a ha).1
      · intro d f g hf hg
        have hloc : g1ModEqOn (g1ConeDom V_5)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (τ0 μ (g1ModAdd f g)) a)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1ModAdd (τ0 μ f) (τ0 μ g)) a) :=
          fun r qt hqt => h3f4 μ hμ a ha V_6 _ _ hV6 Set.Subset.rfl (hτ0.2.2.1 d f g hf hg) qt hqt (hV5_map a ha qt.1 hqt.1).1 r
        have hlin := (h3b4 μ hμ a ha d 1 (τ0 μ f) (τ0 μ g) (hτ0.2.1 d f hf) (hτ0.2.1 d g hg)).1
        exact fun r qt hqt => (hloc r qt hqt).trans (hlin r qt hqt)
      · intro d c f hf
        have hloc : g1ModEqOn (g1ConeDom V_5)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (τ0 μ (g1ModSmul c f)) a)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1ModSmul c (τ0 μ f)) a) :=
          fun r qt hqt => h3f4 μ hμ a ha V_6 _ _ hV6 Set.Subset.rfl (hτ0.2.2.2.1 d c f hf) qt hqt (hV5_map a ha qt.1 hqt.1).1 r
        have hlin := (h3b4 μ hμ a ha d c (τ0 μ f) (τ0 μ f) (hτ0.2.1 d f hf) (hτ0.2.1 d f hf)).2
        exact fun r qt hqt => (hloc r qt hqt).trans (hlin r qt hqt)
      · intro mOp d P f hP hf
        have hloc : g1ModEqOn (g1ConeDom V_5)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (τ0 μ (g1Act mOp P f)) a)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1Act mOp (φ μ 0 P) (τ0 μ f)) a) :=
          fun r qt hqt => h3f4 μ hμ a ha V_6 _ _ hV6 Set.Subset.rfl (hτ0.2.2.2.2 mOp d P f hP hf) qt hqt (hV5_map a ha qt.1 hqt.1).1 r
        obtain ⟨hφ0A, hφaA, hφJoint, hφD⟩ := hφODE μ hμ mOp P hP
        have hsemi := h3e4 μ hμ mOp d (φ μ 0 P) (fun u _ => φ μ u P) (τ0 μ f)
          hφ0A (hτ0.2.1 d f hf) hφaA hφJoint (fun _ _ _ => rfl) hφD a ha
        exact fun r qt hqt => (hloc r qt hqt).trans (hsemi r qt hqt)
    have hRawLoc0 : ∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn (g1ConeDom V_0) (τRaw μ a f) (τRaw μ a g) :=
      fun f g hfg r qt hqt =>
        h3f0 μ hμ a ha V_1 (τ0 μ f) (τ0 μ g) hV1 hV12 (hτ0_loc f g hfg) qt
          ⟨hV01 hqt.1, hqt.2⟩ (hV0_map a ha qt.1 hqt.1).1 r
    -- Semilinearity of SInv μ a : (U_5, W_5) → W_2 over φBInv μ a (using inner radii rZ_in, rTheta_in!)
    have hSInv_semi : SG3Semi (g1Tube V_5 rZ rTheta) (g1ConeDom V_5) (g1ConeDom V_2) (φBInv μ a) (SInv μ a) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro g₁ g₂ hEq
        exact sg3SInv_loc hG2b hDaConv hFl2 ha
          (fun r qt hqt => hEq r qt (sg3ConeDom_mono (hV34.trans hV45) hqt))
      · intro d g hg
        exact sg3ModAnalytic_mono hV2 (hV23.trans hV34) (h3d23 μ hμ a ha d g hg).1
      · intro d g₁ g₂ hg₁ hg₂
        obtain ⟨hf₁, _, hSf₁⟩ := h3d23 μ hμ a ha d g₁ hg₁
        obtain ⟨hf₂, _, hSf₂⟩ := h3d23 μ hμ a ha d g₂ hg₂
        have haddA := sg3ModAdd_analytic hf₁ hf₂
        have hSadd : g1ModEqOn (g1ConeDom V_3)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1ModAdd (SInv μ a g₁) (SInv μ a g₂)) a)
            (g1ModAdd g₁ g₂) := fun r qt hqt => by
          have htmp := (h3b2_in μ hμ a ha d 1 _ _ hf₁ hf₂).1 r qt hqt
          have h1 := hSf₁ r qt hqt
          have h2 := hSf₂ r qt hqt
          dsimp only [SInv] at htmp h1 h2 ⊢
          rw [htmp]; unfold g1ModAdd; rw [h1, h2]
        have hL := (h3d22_in μ hμ a ha d _ haddA).2.1
        have hC := sg3SInv_loc hG2b hDaConv hFl2 ha hSadd
        exact fun r qt hqt => (hC r qt hqt).symm.trans (hL r qt hqt)
      · intro d c g hg
        obtain ⟨hf, _, hSf⟩ := h3d23 μ hμ a ha d g hg
        have hsmA := sg3SmulAnalytic c hf
        have hSsm : g1ModEqOn (g1ConeDom V_3)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1ModSmul c (SInv μ a g)) a)
            (g1ModSmul c g) := fun r qt hqt => by
          have htmp := (h3b2_in μ hμ a ha d c _ _ hf hf).2 r qt hqt
          have h1 := hSf r qt hqt
          dsimp only [SInv] at htmp h1 ⊢
          rw [htmp]; unfold g1ModSmul; rw [h1]
        have hL := (h3d22_in μ hμ a ha d _ hsmA).2.1
        have hC := sg3SInv_loc hG2b hDaConv hFl2 ha hSsm
        exact fun r qt hqt => (hC r qt hqt).symm.trans (hL r qt hqt)
      · intro mOp d P g hP hg
        obtain ⟨hQA, ψ, hψA, hψJ, hψ0, hψa, hψD⟩ := hφBInv μ hμ a ha mOp P hP
        obtain ⟨hf, _, hSf⟩ := h3d23 μ hμ a ha d g hg
        have hhA : g1ModIsAnalytic (mOp + d) (g1ConeDom V_4) (g1Act mOp (φBInv μ a P) (SInv μ a g)) :=
          (hG1.2.2.2.1 V_4 rZ_in rTheta_in hV4 hrZin hrTin).1 mOp d _ _ hQA hf
        have hSact := h3e2_in μ hμ mOp d (φBInv μ a P) (fun u _ => ψ u) (SInv μ a g)
          hQA hf hψA hψJ hψ0 hψD a ha
        have hEq1 : g1ModEqOn (g1ConeDom V_3)
            (g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (g1Act mOp (φBInv μ a P) (SInv μ a g)) a)
            (g1Act mOp P g) := fun r qt hqt =>
          (hSact r qt hqt).trans
            ((hG1.2.2.2.1 V_3 rZ_in rTheta_in hV3 hrZin hrTin).2.1 mOp (ψ a) P _ g hψa hSf r qt hqt)
        have hL := (h3d22_in μ hμ a ha (mOp + d) _ hhA).2.1
        have hC := sg3SInv_loc hG2b hDaConv hFl2 ha hEq1
        exact fun r qt hqt => (hC r qt hqt).symm.trans (hL r qt hqt)
    -- Compose τ0Inv ∘ SInv for SG3Semi of τRawInv!
    have hSemiInv : SG3Semi (g1Tube V_5 rZ rTheta) (g1ConeDom V_5) W_src0 (φInv μ a) (τRawInv μ a) :=
      ⟨fun g₁ g₂ hEq => hτ0Inv.1 _ _ (hSInv_semi.1 g₁ g₂ hEq),
       fun d g hg => hτ0Inv.2.1 d _ (hSInv_semi.2.1 d g hg),
       fun d g₁ g₂ hg₁ hg₂ r qt hqt =>
         (hτ0Inv.1 _ _ (hSInv_semi.2.2.1 d g₁ g₂ hg₁ hg₂) r qt hqt).trans
           (hτ0Inv.2.2.1 d _ _ (hSInv_semi.2.1 d g₁ hg₁) (hSInv_semi.2.1 d g₂ hg₂) r qt hqt),
       fun d c g hg r qt hqt =>
         (hτ0Inv.1 _ _ (hSInv_semi.2.2.2.1 d c g hg) r qt hqt).trans
           (hτ0Inv.2.2.2.1 d c _ (hSInv_semi.2.1 d g hg) r qt hqt),
       fun mOp d P g hP hg r qt hqt => by
         have hQA2 : f1ZIsAnalytic mOp (g1Tube V_2 rZ_in rTheta_in) (φBInv μ a P) :=
           sg3ZAnalytic_mono (sg3Tube_isOpen hV2) sg3Tube_isConic
             (sg3Tube_mono (hV23.trans hV34) le_rfl le_rfl) (hφBInv μ hμ a ha mOp P hP).1
         exact (hτ0Inv.1 _ _ (hSInv_semi.2.2.2.2 mOp d P g hP hg) r qt hqt).trans
           (hτ0Inv.2.2.2.2 mOp d (φBInv μ a P) (SInv μ a g) hQA2 (hSInv_semi.2.1 d g hg) r qt hqt)⟩
    exact ⟨hSemiRaw, hRawLoc0, hSemiInv⟩
  · -- Two-sided buffered inverses on W_src0 and W_0
    intro μ hμ a ha
    obtain ⟨_, _, _, _, hV1, hV2, _, hV01, hV12, _, _, _, _, _, hV0_map, _, _, _, _, _⟩ := (hFlowAll μ hμ).1
    obtain ⟨_, _, _, _, _, _, _, hV23, hV34, _, _, _, _, _, _, _, _, _, _, _⟩ := (hFlowAll μ hμ).2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, hV45, _, _, _, _, _, _, _, _, _, _, _⟩ := (hFlowAll μ hμ).2.2.2.1
    obtain ⟨hτ0, _⟩ := hτ0All μ hμ
    obtain ⟨hτ0Inv, hτ0InvL, hτ0InvR⟩ := hτ0InvAll μ hμ
    refine ⟨fun d f hf => ?_, fun d g hg => ?_⟩
    · have h1 := (h3d24 μ hμ a ha d (τ0 μ f) (hτ0.2.1 d f hf)).2.1
      have h1_2 : g1ModEqOn (g1ConeDom V_2) (SInv μ a (τRaw μ a f)) (τ0 μ f) :=
        fun r qt hqt => h1 r qt (sg3ConeDom_mono (hV23.trans hV34) hqt)
      exact fun r qt hqt => (hτ0Inv.1 _ _ h1_2 r qt hqt).trans (hτ0InvL d f hf r qt hqt)
    · have hSInv4 := (h3d23 μ hμ a ha d g hg).1
      have hcancel := hτ0InvR d _ hSInv4
      have hSSInv := (h3d20 μ hμ a ha d g (sg3ModAnalytic_mono hV2 (hV23.trans (hV34.trans hV45)) hg)).2.2
      intro r qt hqt
      have hloc := h3f0 μ hμ a ha V_1 _ _ hV1 hV12 hcancel qt ⟨hV01 hqt.1, hqt.2⟩ (hV0_map a ha qt.1 hqt.1).1 r
      exact hloc.trans (hSSInv r qt hqt)
  · -- Leading half-form transport on W_5
    intro μ hμ a ha qt hqt
    have hgen : g1ModIsAnalytic 0 W_src g1ModGen := (hG1.1.2.1 V_src hVsrc).1
    exact ((h3a4 μ hμ 0 (τ0 μ g1ModGen) ((hτ0All μ hμ).1.2.1 0 g1ModGen hgen)).2.1 a ha).2.1 qt hqt
  · -- Joint holomorphy and uniform Gevrey bounds for τRaw on W_5
    intro hJoint0 hGev0
    have hgen0 : ∀ μ ∈ S_μ, g1ModIsAnalytic 0 (g1ConeDom V_6) (τ0 μ g1ModGen) :=
      fun μ hμ => (hτ0All μ hμ).1.2.1 0 g1ModGen (hG1.1.2.1 V_src hVsrc).1
    exact h3c4 0 (fun μ => τ0 μ g1ModGen) hgen0 hJoint0 hGev0
  · -- Joint holomorphy and uniform Gevrey bounds for SInv on W_4
    intro d n hn_ana hn_joint hn_gev
    exact sg3SInv_joint_and_gevrey hG2b hS hDaConv hrZ hrTheta hB_skew hBA hB_gev
      (fun μ hμ => (hFlowAll μ hμ).2.2.2.2) hχA hχInvA hlamA hJA hn_ana hn_joint hn_gev

private lemma sg3Part3
    (hG1 : T_g_1_local_model_v1) (hG2b : T_g_2b_inter_engine_v1) (hG2 : T_g_2_tangent_transport_v1) :
    (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ)
      (V_src0 V_src : Set G1Q) (rZ_src0 rTheta_src0 rZ_src rTheta_src : ℝ)
      (V_0 V_1 V_2 V_3 V_4 V_5 V_6 V_B : Set G1Q) (rZ_in rTheta_in rZ rTheta : ℝ)
      (B : E_μ → ℂ → F1ZSym)
      (χ χInv : E_μ → ℂ → G1Q → G1Q) (lam J : E_μ → ℂ → G1Q → ℂ)
      (φ : E_μ → ℂ → F1ZSym → F1ZSym)
      (φ0Inv : E_μ → F1ZSym → F1ZSym) (φBInv : E_μ → ℂ → F1ZSym → F1ZSym)
      (τ0 τ0Inv : E_μ → G1ModForm → G1ModForm),
      IsOpen S_μ → Convex ℝ D_a →
      IsOpen V_src0 → IsOpen V_src → V_src0 ⊆ V_src →
      0 < rZ_src0 → 0 < rTheta_src0 → rZ_src0 ≤ rZ_src → rTheta_src0 ≤ rTheta_src →
      0 < rZ_in → 0 < rTheta_in → rZ_in ≤ rZ → rTheta_in ≤ rTheta →
      let U_src := g1Tube V_src rZ_src rTheta_src
      let W_src0 := g1ConeDom V_src0
      let W_src := g1ConeDom V_src
      let U_B := g1Tube V_B rZ rTheta
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp U_B (B μ a)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((S_μ ×ˢ D_a) ×ˢ U_B)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
        IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ U_B →
        ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_1 V_2 V_3 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_2 V_3 V_4 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_3 V_4 V_5 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_4 V_5 V_6 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      (∀ μ ∈ S_μ,
        SG3Semi U_src W_src (g1ConeDom V_6) (φ μ 0) (τ0 μ) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn (g1ConeDom V_1) (τ0 μ f) (τ0 μ g))) →
      (∀ μ ∈ S_μ,
        SG3Semi (g1Tube V_2 rZ_in rTheta_in) (g1ConeDom V_2) W_src0 (φ0Inv μ) (τ0Inv μ) ∧
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τ0Inv μ (τ0 μ f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_4) g → g1ModEqOn (g1ConeDom V_1) (τ0 μ (τ0Inv μ g)) g)) →
      (∀ μ ∈ S_μ, ∀ mOp P, f1ZIsAnalytic mOp U_src P →
        f1ZIsAnalytic mOp (g1Tube V_6 rZ rTheta) (φ μ 0 P) ∧
        (∀ a ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_5 rZ rTheta) (φ μ a P)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => φ μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
          (D_a ×ˢ g1Tube V_5 rZ rTheta)) ∧
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_5 rZ rTheta,
          deriv (fun u => φ μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 mOp (B μ a) (φ μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ mOp Q, f1ZIsAnalytic mOp (g1Tube V_5 rZ rTheta) Q →
        f1ZIsAnalytic mOp (g1Tube V_4 rZ_in rTheta_in) (φBInv μ a Q) ∧
        ∃ ψ : ℂ → F1ZSym,
          (∀ u ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_3 rZ_in rTheta_in) (ψ u)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => ψ p.1 (mOp - (l : ℤ)) p.2.1 p.2.2)
            (D_a ×ˢ g1Tube V_3 rZ_in rTheta_in)) ∧
          f1ZEqOn (g1Tube V_3 rZ_in rTheta_in) (ψ 0) (φBInv μ a Q) ∧
          f1ZEqOn (g1Tube V_3 rZ_in rTheta_in) (ψ a) Q ∧
          (∀ u ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_3 rZ_in rTheta_in,
            deriv (fun w => ψ w (mOp - (l : ℤ)) pt.1 pt.2) u =
              f1ZComm 1 mOp (B μ u) (ψ u) (mOp - (l : ℤ)) pt.1 pt.2)) →
      let SInv : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a g
      let τRaw : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (τ0 μ f) a
      let τRawInv : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => τ0Inv μ (SInv μ a g)
      let φInv : E_μ → ℂ → F1ZSym → F1ZSym :=
        fun μ a Q => φ0Inv μ (φBInv μ a Q)
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        SG3Semi U_src W_src (g1ConeDom V_5) (φ μ a) (τRaw μ a) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn (g1ConeDom V_0) (τRaw μ a f) (τRaw μ a g)) ∧
        SG3Semi (g1Tube V_5 rZ rTheta) (g1ConeDom V_5) W_src0 (φInv μ a) (τRawInv μ a)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τRawInv μ a (τRaw μ a f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_5) g → g1ModEqOn (g1ConeDom V_0) (τRaw μ a (τRawInv μ a g)) g)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_5,
        τRaw μ a g1ModGen 0 qt.1 qt.2 =
          g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece (τ0 μ g1ModGen) 0) qt) ∧
      ((∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × G1ModPt => τ0 p.1 g1ModGen r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_6)) →
       (∀ (K_μ : Set E_μ) (K_W6 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W6 → K_W6 ⊆ g1ConeDom V_6 →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W6 (fun μ => τ0 μ g1ModGen) M A) →
       (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => τRaw p.1.1 p.1.2 g1ModGen r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_5)) ∧
       (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W5 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
          IsCompact K_W5 → K_W5 ⊆ g1ConeDom V_5 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W5
            (fun p => τRaw p.1 p.2 g1ModGen) M' A')) ∧
      (∀ (d : ℤ) (n : E_μ → G1ModForm),
        (∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_5) (n μ)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × G1ModPt => n p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_5)) →
        (∀ (K_μ : Set E_μ) (K_W5 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W5 → K_W5 ⊆ g1ConeDom V_5 →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W5 n M A) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => SInv p.1.1 p.1.2 (n p.1.1) r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_4)) ∧
        (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W4 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a →
          IsCompact K_W4 → K_W4 ⊆ g1ConeDom V_4 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W4
            (fun p => SInv p.1 p.2 (n p.1)) M' A'))) ∧
    (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] [FiniteDimensional ℂ E_S]
      (S : Set E_S) (V_src0 V_src V_tgt0 V_tgt : Set G1Q)
      (rZ_src0 rTheta_src0 rZ_src rTheta_src rZ_tgt rTheta_tgt : ℝ)
      (φ φInv : E_S → F1ZSym → F1ZSym)
      (τRaw τRawInv : E_S → G1ModForm → G1ModForm)
      (pt₀ : E_S → G1ModPt) (s_ij : E_S → G1Q → ℂ),
      IsOpen S → IsOpen V_src0 → IsPreconnected V_src0 → V_src0.Nonempty →
      IsOpen V_src → V_src0 ⊆ V_src →
      IsOpen V_tgt0 → IsOpen V_tgt → V_tgt0 ⊆ V_tgt →
      0 < rZ_src0 → 0 < rTheta_src0 → rZ_src0 ≤ rZ_src → rTheta_src0 ≤ rTheta_src →
      0 < rZ_tgt → 0 < rTheta_tgt →
      (∀ s ∈ S, pt₀ s ∈ g1ConeDom V_tgt0) →
      let U_src0 := g1Tube V_src0 rZ_src0 rTheta_src0
      let U_src := g1Tube V_src rZ_src rTheta_src
      let U_tgt := g1Tube V_tgt rZ_tgt rTheta_tgt
      let W_src0 := g1ConeDom V_src0
      let W_src := g1ConeDom V_src
      let W_tgt0 := g1ConeDom V_tgt0
      let W_tgt := g1ConeDom V_tgt
      (∀ s ∈ S,
        SG3Semi U_src W_src W_tgt (φ s) (τRaw s) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn W_tgt0 (τRaw s f) (τRaw s g)) ∧
        SG3Semi U_tgt W_tgt W_src0 (φInv s) (τRawInv s) ∧
        (∀ m P, f1ZIsAnalytic m U_src P →
          f1ZIsAnalytic m U_tgt (φ s P) ∧ f1ZEqOn U_src0 (φInv s (φ s P)) P) ∧
        (∀ d f, g1ModIsAnalytic d W_tgt f → g1ModEqOn W_tgt0 (τRaw s (τRawInv s f)) f) ∧
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τRawInv s (τRaw s f)) f)) →
      (∀ s ∈ S, g3LeadingCoeff (τRaw s) (pt₀ s) ≠ 0) →
      AnalyticOnNhd ℂ (fun s => g3LeadingCoeff (τRaw s) (pt₀ s)) S →
      (∀ s ∈ S, s_ij s (pt₀ s).1 ≠ 0) →
      AnalyticOnNhd ℂ (fun s => s_ij s (pt₀ s).1) S →
      (∀ τ' : E_S → G1ModForm → G1ModForm,
        (∀ s ∈ S, SG3Semi U_src W_src W_tgt (φ s) (τ' s)) →
        (∀ r : ℕ, ∀ qt ∈ W_src0, AnalyticOnNhd ℂ (fun s => τRawInv s (τ' s g1ModGen) r qt.1 qt.2) S) →
        ∃ c : E_S → ℂ,
          AnalyticOnNhd ℂ c S ∧
          (∀ s ∈ S, ∀ d f, g1ModIsAnalytic d W_src f →
            g1ModEqOn W_tgt0 (τ' s f) (g1ModSmul (c s) (τRaw s f))) ∧
          (∀ c' : E_S → ℂ,
            (∀ s ∈ S, ∀ d f, g1ModIsAnalytic d W_src f →
              g1ModEqOn W_tgt0 (τ' s f) (g1ModSmul (c' s) (τRaw s f))) →
            ∀ s ∈ S, c' s = c s)) ∧
      (let e_ij : E_S → ℂ := fun s => g3LeadingCoeff (τRaw s) (pt₀ s)
       let s0_ij : E_S → ℂ := fun s => s_ij s (pt₀ s).1
       let τNorm : E_S → G1ModForm → G1ModForm :=
         fun s => g3NormalizeIntertwiner (s0_ij s) (e_ij s) (τRaw s)
       let τNormInv : E_S → G1ModForm → G1ModForm :=
         fun s => g3NormalizeIntertwiner (e_ij s) (s0_ij s) (τRawInv s)
       AnalyticOnNhd ℂ (fun s => e_ij s / s0_ij s) S ∧
       (∀ s ∈ S, e_ij s / s0_ij s ≠ 0) ∧
       (∀ s ∈ S,
         SG3Semi U_src W_src W_tgt (φ s) (τNorm s) ∧
         (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn W_tgt0 (τNorm s f) (τNorm s g)) ∧
         SG3Semi U_tgt W_tgt W_src0 (φInv s) (τNormInv s) ∧
         g3LeadingCoeff (τNorm s) (pt₀ s) = s0_ij s ∧
         ((∀ q ∈ V_tgt0, τRaw s g1ModGen 0 q 1 * s0_ij s = e_ij s * s_ij s q) →
           ∀ qt ∈ W_tgt0, τNorm s g1ModGen 0 qt.1 qt.2 = s_ij s qt.1) ∧
         (∀ d f, g1ModIsAnalytic d W_tgt f → g1ModEqOn W_tgt0 (τNorm s (τNormInv s f)) f) ∧
         (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τNormInv s (τNorm s f)) f) ∧
         (∀ τ' : G1ModForm → G1ModForm,
           SG3Semi U_src W_src W_tgt (φ s) τ' →
           g3LeadingCoeff τ' (pt₀ s) = s0_ij s →
           ∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_tgt0 (τ' f) (τNorm s f))))) ∧
    (∀ (S : Set ℂ) (μ0 : ℂ) (N : ℕ) (pt₀ : ℂ → G1ModPt)
      (s₁ s₂ : ℂ → ℂ) (τ₁ τ₂ : ℂ → G1ModForm → G1ModForm),
      IsOpen S → μ0 ∈ S →
      AnalyticOnNhd ℂ s₁ S → AnalyticOnNhd ℂ s₂ S →
      g2ParamJetEq N μ0 s₁ s₂ →
      AnalyticOnNhd ℂ (fun μ => g3LeadingCoeff (τ₁ μ) (pt₀ μ)) S →
      AnalyticOnNhd ℂ (fun μ => g3LeadingCoeff (τ₂ μ) (pt₀ μ)) S →
      g3LeadingCoeff (τ₁ μ0) (pt₀ μ0) ≠ 0 →
      g2ParamJetEq N μ0 (fun μ => g3LeadingCoeff (τ₁ μ) (pt₀ μ))
        (fun μ => g3LeadingCoeff (τ₂ μ) (pt₀ μ)) →
      ∀ (f₁ f₂ : ℂ → G1ModForm) (r : ℕ) (qt : G1ModPt),
        AnalyticAt ℂ (fun μ => τ₁ μ (f₁ μ) r qt.1 qt.2) μ0 →
        AnalyticAt ℂ (fun μ => τ₂ μ (f₂ μ) r qt.1 qt.2) μ0 →
        g2ParamJetEq N μ0 (fun μ => τ₁ μ (f₁ μ) r qt.1 qt.2) (fun μ => τ₂ μ (f₂ μ) r qt.1 qt.2) →
        g2ParamJetEq N μ0
          (fun μ => g3NormalizeIntertwiner (s₁ μ) (g3LeadingCoeff (τ₁ μ) (pt₀ μ)) (τ₁ μ) (f₁ μ) r qt.1 qt.2)
          (fun μ => g3NormalizeIntertwiner (s₂ μ) (g3LeadingCoeff (τ₂ μ) (pt₀ μ)) (τ₂ μ) (f₂ μ) r qt.1 qt.2)) ∧
    ((∀ (V : Set G1Q) (h : G1ModForm),
      IsOpen V → IsPreconnected V → V.Nonempty →
      g1ModIsAnalytic 0 (g1ConeDom V) h →
      g1ModEqOn (g1ConeDom V) (g1Act 1 g1OpP0 h) g1ModZero →
      (∀ i : Fin 2, g1ModEqOn (g1ConeDom V) (g1Act 1 (g1OpDq i) h) g1ModZero) →
      ∃ c : ℂ, g1ModEqOn (g1ConeDom V) h (g1ModSmul c g1ModGen)) ∧
     (∀ (V : Set G1Q) (rZ rTheta : ℝ) (T : G1ModForm → G1ModForm),
      IsOpen V → IsPreconnected V → V.Nonempty → 0 < rZ → 0 < rTheta →
      SG3Semi (g1Tube V rZ rTheta) (g1ConeDom V) (g1ConeDom V) id T →
      ∃! c : ℂ, ∀ d f, g1ModIsAnalytic d (g1ConeDom V) f →
        g1ModEqOn (g1ConeDom V) (T f) (g1ModSmul c f))) := by
  refine ⟨sg3Part3a hG1 hG2b hG2, ?_, ?_, ?_⟩
  · -- (3b) Buffered rank-1 freeness over 𝒪_S and q-dependent projective half-form symbol normalization
    intro E_S _ _ _ S V_src0 V_src V_tgt0 V_tgt rZ_src0 rTheta_src0 rZ_src rTheta_src rZ_tgt rTheta_tgt
      φ φInv τRaw τRawInv pt₀ s_ij
      _hS hVsrc0 hVsrc0_conn hVsrc0_ne hVsrc hVsrc_sub _hVtgt0 hVtgt hVtgt_sub
      hrZs0 hrTs0 hrZs_le hrTs_le _hrZt _hrTt hpt0
      U_src0 U_src U_tgt W_src0 W_src W_tgt0 W_tgt hIso he0 heA hs0 hsA
    have hGen_src : g1ModIsAnalytic 0 W_src g1ModGen := (hG1.1.2.1 V_src hVsrc).1
    refine ⟨?_, ?_⟩
    · -- (3b.i) Local Hom free of rank 1 over 𝒪_S on buffered domains
      intro τ' hτ' hτ'_ana
      have ⟨q0, hq0⟩ := hVsrc0_ne
      let c : E_S → ℂ := fun s => τRawInv s (τ' s g1ModGen) 0 q0 1
      have hcA : AnalyticOnNhd ℂ c S := hτ'_ana 0 (q0, 1) ⟨hq0, one_ne_zero⟩
      have hEq : ∀ s ∈ S, ∀ d f, g1ModIsAnalytic d W_src f →
          g1ModEqOn W_tgt0 (τ' s f) (g1ModSmul (c s) (τRaw s f)) := by
        intro s hs
        obtain ⟨hRaw, hRaw_loc, hRawInv, hφInv, hRRInv, _⟩ := hIso s hs
        obtain ⟨c0, hc0_gen, hc0_eq⟩ := sg3BufferedScalar hG1 hVsrc0 hVsrc0_conn hVsrc0_ne hVsrc
          hVsrc_sub hVtgt_sub hrZs0 hrTs0 hrZs_le hrTs_le hRaw hRaw_loc hRawInv hφInv hRRInv (hτ' s hs)
        have hceq : c s = c0 := by
          have := hc0_gen 0 (q0, 1) ⟨hq0, one_ne_zero⟩
          simpa [c, g1ModSmul, g1ModGen] using this
        rw [hceq]; exact hc0_eq
      refine ⟨c, hcA, hEq, fun c' hc' s hs => ?_⟩
      have h1 := hEq s hs 0 g1ModGen hGen_src 0 (pt₀ s) (hpt0 s hs)
      have h2 := hc' s hs 0 g1ModGen hGen_src 0 (pt₀ s) (hpt0 s hs)
      exact mul_right_cancel₀ (he0 s hs) (h2.symm.trans h1)
    · -- (3b.ii) Projective half-form symbol normalization with full-W_tgt0 q-dependent symbol identity
      let e_ij : E_S → ℂ := fun s => g3LeadingCoeff (τRaw s) (pt₀ s)
      let s0_ij : E_S → ℂ := fun s => s_ij s (pt₀ s).1
      let τNorm : E_S → G1ModForm → G1ModForm :=
        fun s => g3NormalizeIntertwiner (s0_ij s) (e_ij s) (τRaw s)
      let τNormInv : E_S → G1ModForm → G1ModForm :=
        fun s => g3NormalizeIntertwiner (e_ij s) (s0_ij s) (τRawInv s)
      refine ⟨fun s hs => (heA s hs).div (hsA s hs) (hs0 s hs),
        fun s hs => div_ne_zero (he0 s hs) (hs0 s hs), fun s hs => ?_⟩
      obtain ⟨hRaw, hRaw_loc, hRawInv, hφInv, hRRInv, hRInvR⟩ := hIso s hs
      have hSemiN : SG3Semi U_src W_src W_tgt (φ s) (τNorm s) :=
        sg3SmulSemi hVtgt (φ s) (τRaw s) (s0_ij s / e_ij s) hRaw
      have hNormLoc : ∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn W_tgt0 (τNorm s f) (τNorm s g) :=
        fun f g hfg r qt hqt => by
          unfold τNorm g3NormalizeIntertwiner g1ModSmul; rw [hRaw_loc f g hfg r qt hqt]
      have hSemiNInv : SG3Semi U_tgt W_tgt W_src0 (φInv s) (τNormInv s) :=
        sg3SmulSemi hVsrc0 (φInv s) (τRawInv s) (e_ij s / s0_ij s) hRawInv
      refine ⟨hSemiN, hNormLoc, hSemiNInv, ?_, ?_, ?_, ?_, ?_⟩
      · change (s0_ij s / e_ij s) * e_ij s = s0_ij s
        exact div_mul_cancel₀ (s0_ij s) (he0 s hs)
      · intro hRatio qt hqt
        have hNormA : g1ModIsAnalytic 0 W_tgt (τNorm s g1ModGen) := hSemiN.2.1 0 g1ModGen hGen_src
        have hhom := (hNormA.2.2.2.1 0).2 (qt.1, 1) ⟨hVtgt_sub hqt.1, one_ne_zero⟩ qt.2 hqt.2
        unfold g1ModPiece at hhom
        simp only [Nat.cast_zero, sub_zero, zpow_zero, one_mul, mul_one] at hhom
        change τNorm s g1ModGen 0 qt.1 qt.2 = s_ij s qt.1
        rw [hhom]
        change (s0_ij s / e_ij s) * τRaw s g1ModGen 0 qt.1 1 = s_ij s qt.1
        have he := he0 s hs
        have hr := hRatio qt.1 hqt.1
        rw [div_mul_eq_mul_div, mul_comm (s0_ij s), hr, mul_div_cancel_left₀ _ he]
      · intro d f hf r qt hqt
        change (s0_ij s / e_ij s) * τRaw s (g1ModSmul (e_ij s / s0_ij s) (τRawInv s f)) r qt.1 qt.2 = f r qt.1 qt.2
        have h1 : g1ModEqOn W_src0 (g1ModSmul (e_ij s / s0_ij s) (τRawInv s f))
            (τRawInv s (g1ModSmul (e_ij s / s0_ij s) f)) :=
          fun r' qt' hqt' => (hRawInv.2.2.2.1 d (e_ij s / s0_ij s) f hf r' qt' hqt').symm
        have h2 := hRaw_loc _ _ h1 r qt hqt
        have h3 := hRRInv d (g1ModSmul (e_ij s / s0_ij s) f) (sg3SmulAnalytic _ hf) r qt hqt
        rw [h2, h3]; unfold g1ModSmul
        have he : e_ij s ≠ 0 := he0 s hs
        have hs' : s0_ij s ≠ 0 := hs0 s hs
        field_simp [he, hs']
      · intro d f hf r qt hqt
        change (e_ij s / s0_ij s) * τRawInv s (g1ModSmul (s0_ij s / e_ij s) (τRaw s f)) r qt.1 qt.2 = f r qt.1 qt.2
        have h1 := hRawInv.2.2.2.1 d (s0_ij s / e_ij s) (τRaw s f) (hRaw.2.1 d f hf) r qt hqt
        have h2 := hRInvR d f hf r qt hqt
        rw [h1]; unfold g1ModSmul; rw [h2]
        have he : e_ij s ≠ 0 := he0 s hs
        have hs' : s0_ij s ≠ 0 := hs0 s hs
        field_simp [he, hs']
      · intro τ' hτ' hlead' d f hf
        obtain ⟨c0, _, hc0_eq⟩ := sg3BufferedScalar hG1 hVsrc0 hVsrc0_conn hVsrc0_ne hVsrc
          hVsrc_sub hVtgt_sub hrZs0 hrTs0 hrZs_le hrTs_le hRaw hRaw_loc hRawInv hφInv hRRInv hτ'
        have hce : c0 * e_ij s = s0_ij s := (hc0_eq 0 g1ModGen hGen_src 0 (pt₀ s) (hpt0 s hs)).symm.trans hlead'
        have hc0 : c0 = s0_ij s / e_ij s := eq_div_of_mul_eq (he0 s hs) hce
        rw [hc0] at hc0_eq
        exact hc0_eq d f hf
  · -- (3c) Finite parameter-jet compatibility of normalized intertwiners along moving pt₀
    intro S μ0 N pt₀ s₁ s₂ τ₁ τ₂ _hS hμ0 hs₁ hs₂ hs_jet he₁ he₂ he10 he_jet f₁ f₂ r qt hf₁ hf₂ hf_jet
    have hinv := sg3JetEq_inv (he₁ μ0 hμ0) (he₂ μ0 hμ0) he10 he_jet
    have hne2 : g3LeadingCoeff (τ₂ μ0) (pt₀ μ0) ≠ 0 := by
      rw [← (by simpa using he_jet 0 (Nat.zero_le N) : g3LeadingCoeff (τ₁ μ0) (pt₀ μ0) = g3LeadingCoeff (τ₂ μ0) (pt₀ μ0))]
      exact he10
    have hq := sg3JetEq_mul (hs₁ μ0 hμ0) (hs₂ μ0 hμ0) ((he₁ μ0 hμ0).inv he10)
      ((he₂ μ0 hμ0).inv hne2) hs_jet hinv
    have hprod := sg3JetEq_mul ((hs₁ μ0 hμ0).mul ((he₁ μ0 hμ0).inv he10))
      ((hs₂ μ0 hμ0).mul ((he₂ μ0 hμ0).inv hne2)) hf₁ hf₂ hq hf_jet
    intro k hk
    have h1 : (fun μ => g3NormalizeIntertwiner (s₁ μ) (g3LeadingCoeff (τ₁ μ) (pt₀ μ)) (τ₁ μ) (f₁ μ) r qt.1 qt.2) =
        fun μ => (s₁ μ * (g3LeadingCoeff (τ₁ μ) (pt₀ μ))⁻¹) * τ₁ μ (f₁ μ) r qt.1 qt.2 :=
      funext fun μ => by unfold g3NormalizeIntertwiner g1ModSmul; rw [div_eq_mul_inv]
    have h2 : (fun μ => g3NormalizeIntertwiner (s₂ μ) (g3LeadingCoeff (τ₂ μ) (pt₀ μ)) (τ₂ μ) (f₂ μ) r qt.1 qt.2) =
        fun μ => (s₂ μ * (g3LeadingCoeff (τ₂ μ) (pt₀ μ))⁻¹) * τ₂ μ (f₂ μ) r qt.1 qt.2 :=
      funext fun μ => by unfold g3NormalizeIntertwiner g1ModSmul; rw [div_eq_mul_inv]
    rw [h1, h2]; exact hprod k hk
  · -- (3d) Analytic-guarded Schur lemma
    refine ⟨fun V h hV hVconn hVne hh hP0 hDq => sg3Kernel_scalar hG1 hV hVconn hVne hh hP0 hDq,
      fun V rZ rTheta T hV hVconn hVne hrZ hrTheta hT => ?_⟩
    have hIdSemi : SG3Semi (g1Tube V rZ rTheta) (g1ConeDom V) (g1ConeDom V) id id :=
      ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ _ _ _ _ => rfl,
       fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    obtain ⟨c, _, hc_eq⟩ := sg3BufferedScalar hG1 hV hVconn hVne hV Set.Subset.rfl Set.Subset.rfl
      hrZ hrTheta le_rfl le_rfl hIdSemi (fun _ _ h => h) hIdSemi
      (fun _ _ hP => ⟨hP, fun _ _ _ => rfl⟩) (fun _ _ _ _ _ _ => rfl) hT
    refine ⟨c, hc_eq, fun c' hc' => ?_⟩
    obtain ⟨q0, hq0⟩ := hVne
    have h1 := hc_eq 0 g1ModGen (hG1.1.2.1 V hV).1 0 (q0, 1) ⟨hq0, one_ne_zero⟩
    have h2 := hc' 0 g1ModGen (hG1.1.2.1 V hV).1 0 (q0, 1) ⟨hq0, one_ne_zero⟩
    simpa [g1ModSmul, g1ModGen] using h2.symm.trans h1

/-! ### 4. Clause (4): Exact Associator-Compatible Triple Descent, Inverses, Bounds, and Witnesses -/

private lemma sg3Part4a
    (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1) :
    ∀ (V_i0 V_i V_j V_k0 V_k : Set G1Q)
      (rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j rTheta_j rZ_k0 rTheta_k0 rZ_k rTheta_k : ℝ)
      (φij φjk φik φikInv : F1ZSym → F1ZSym)
      (Eij Ejk Eik EikInv : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Cijk : F1ZSym)
      (τij τjk τik τikInv : G1ModForm → G1ModForm)
      (pt₀ : G1ModPt) (q_j : G1Q) (s_ij s_jk s_ik : ℂ),
      IsOpen V_i0 → IsOpen V_i → V_i0 ⊆ V_i →
      IsOpen V_j →
      IsOpen V_k0 → IsPreconnected V_k0 → V_k0.Nonempty → IsOpen V_k → V_k0 ⊆ V_k →
      0 < rZ_i0 → 0 < rTheta_i0 → rZ_i0 ≤ rZ_i → rTheta_i0 ≤ rTheta_i →
      0 < rZ_j → 0 < rTheta_j →
      0 < rZ_k0 → 0 < rTheta_k0 → rZ_k0 ≤ rZ_k → rTheta_k0 ≤ rTheta_k →
      pt₀ ∈ g1ConeDom V_i0 → q_j ∈ V_j →
      let U_i := g1Tube V_i rZ_i rTheta_i
      let U_j := g1Tube V_j rZ_j rTheta_j
      let U_k0 := g1Tube V_k0 rZ_k0 rTheta_k0
      let U_k := g1Tube V_k rZ_k rTheta_k
      let W_i0 := g1ConeDom V_i0
      let W_i := g1ConeDom V_i
      let W_j := g1ConeDom V_j
      let W_k0 := g1ConeDom V_k0
      let W_k := g1ConeDom V_k
      f1IsLocalOpMap U_j U_i φij Eij →
      f1IsLocalOpMap U_k U_j φjk Ejk →
      f1IsLocalOpMap U_k U_i φik Eik →
      f1IsLocalOpMap U_i U_k0 φikInv EikInv →
      (∀ m P, f1ZIsAnalytic m U_k P → f1ZEqOn U_k0 (φikInv (φik P)) P) →
      f1ZIsAnalytic 0 U_i Cijk →
      f1FirstUnitClass U_i Cijk →
      f1ZEqOn U_i (f1ZProd 0 0 (f1ZAdjoint 0 Cijk) Cijk) f1ZOne →
      f1ZEqOn U_i (f1ZProd 0 0 Cijk (f1ZAdjoint 0 Cijk)) f1ZOne →
      (∀ m P, f1ZIsAnalytic m U_k P →
        f1ZEqOn U_i (φij (φjk P))
          (f1ZProd m 0 (f1ZProd 0 m Cijk (φik P)) (f1ZAdjoint 0 Cijk))) →
      SG3Semi U_j W_j W_i φij τij →
      SG3Semi U_k W_k W_j φjk τjk →
      SG3Semi U_k W_k W_i φik τik →
      (∀ f g, g1ModEqOn W_k0 f g → g1ModEqOn W_i0 (τik f) (τik g)) →
      SG3Semi U_i W_i W_k0 φikInv τikInv →
      (∀ d f, g1ModIsAnalytic d W_i f → g1ModEqOn W_i0 (τik (τikInv f)) f) →
      (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j g →
        Eij g (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) = g (![0, q_j 0, q_j 1], ![1, 0, 0])) →
      s_ij ≠ 0 → s_jk ≠ 0 → s_ij * s_jk = s_ik →
      g3LeadingCoeff τij pt₀ = s_ij →
      g3LeadingCoeff τjk (q_j, 1) = s_jk →
      g3LeadingCoeff τik pt₀ = s_ik →
      g3SatisfiesTripleEq W_k W_i0 Cijk τij τjk τik ∧
      g3SatisfiesGenTripleEq W_i0 φij Cijk
        (g1FormToSym 0 (τij g1ModGen))
        (g1FormToSym 0 (τjk g1ModGen))
        (g1FormToSym 0 (τik g1ModGen)) ∧
      (∀ f, g3InOrderZeroLattice W_k f →
        g3InOrderZeroLattice W_i (τij (τjk f)) ∧
        g3InOrderZeroLattice W_i (τik f) ∧
        g3Gr0EqOn W_i0 (g3ActDeg0 Cijk (τik f)) (τik f) ∧
        g3Gr0EqOn W_i0 (τij (τjk f)) (τik f)) := by
  intro V_i0 V_i V_j V_k0 V_k rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j rTheta_j rZ_k0 rTheta_k0 rZ_k rTheta_k
    φij φjk φik φikInv Eij Ejk Eik EikInv Cijk τij τjk τik τikInv pt₀ q_j s_ij s_jk s_ik
    hVi0 hVi hVi0i hVj hVk0 hVk0_conn hVk0_ne hVk hVk0k
    hrZi0 hrTi0 hrZi_le hrTi_le hrZj hrTj hrZk0 hrTk0 hrZk_le hrTk_le hpt0 _hqj
    U_i U_j U_k0 U_k W_i0 W_i W_j W_k0 W_k
    hφij hφjk hφik _hφikInv hφik_inv hCA hCunit hCstarC hCCstar hCoh
    hτij hτjk hτik hτik_loc hτikInv hτik_R hEij hsij hsjk hsik hLij hLjk hLik
  let U_i0 := g1Tube V_i0 rZ_i0 rTheta_i0
  have hrZi : 0 < rZ_i := lt_of_lt_of_le hrZi0 hrZi_le
  have hrTi : 0 < rTheta_i := lt_of_lt_of_le hrTi0 hrTi_le
  have hrZk : 0 < rZ_k := lt_of_lt_of_le hrZk0 hrZk_le
  have hrTk : 0 < rTheta_k := lt_of_lt_of_le hrTk0 hrTk_le
  have hUi_open : IsOpen U_i := sg3Tube_isOpen hVi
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
  have hGen_j : g1ModIsAnalytic 0 W_j g1ModGen := (hG1.1.2.1 V_j hVj).1
  have hGen_i0 : g1ModIsAnalytic 0 W_i0 g1ModGen := (hG1.1.2.1 V_i0 hVi0).1
  let L : G1ModForm → G1ModForm := fun f => τij (τjk f)
  let R : G1ModForm → G1ModForm := fun f => g3ActDeg0 Cijk (τik f)
  let RInv : G1ModForm → G1ModForm := fun g => τikInv (g3ActDeg0 (f1ZAdjoint 0 Cijk) g)
  have hLA : ∀ d f, g1ModIsAnalytic d W_k f → g1ModIsAnalytic d W_i (L f) :=
    fun d f hf => hτij.2.1 d _ (hτjk.2.1 d f hf)
  have hRInvA : ∀ d g, g1ModIsAnalytic d W_i g → g1ModIsAnalytic d W_k0 (RInv g) := fun d g hg => by
    have h1 : g1ModIsAnalytic (0 + d) W_i (g3ActDeg0 (f1ZAdjoint 0 Cijk) g) := hG1_i.1 0 d _ g hCstarA hg
    rw [zero_add] at h1
    exact hτikInv.2.1 d _ h1
  have hRRInv : ∀ d g, g1ModIsAnalytic d W_i g → g1ModEqOn W_i0 (R (RInv g)) g := by
    intro d g hg
    have hg0 : g1ModIsAnalytic d W_i0 g := sg3ModAnalytic_mono hVi0 hVi0i hg
    have h1 : g1ModIsAnalytic d W_i (g3ActDeg0 (f1ZAdjoint 0 Cijk) g) := by
      unfold g3ActDeg0; simpa using hG1_i.1 0 d _ g hCstarA hg
    have h2 := hτik_R d _ h1
    have h3 : g1ModEqOn W_i0 (R (RInv g)) (g1Act 0 Cijk (g1Act 0 (f1ZAdjoint 0 Cijk) g)) :=
      hG1_i0.2.1 0 Cijk Cijk _ _ (fun _ _ _ => rfl) h2
    have h4 := hG1_i0.2.2.2.2.2.2.2.1 0 0 d Cijk (f1ZAdjoint 0 Cijk) g hCA0 hCstarA0 hg0
    rw [zero_add] at h4
    have h5 := hG1_i0.2.1 0 _ f1ZOne g g hCCstar0 (fun _ _ _ => rfl)
    have h6 := hG1_i0.2.2.1 d g hg0
    intro r qt hqt
    rw [h3 r qt hqt, ← h4 r qt hqt, h5 r qt hqt, h6 r qt hqt]
  have hComm : ∀ m d P f, f1ZIsAnalytic m U_k P → g1ModIsAnalytic d W_k f →
      g1ModEqOn W_k0 (RInv (L (g1Act m P f))) (g1Act m P (RInv (L f))) := by
    intro m d P f hP hf
    have hL1 : g1ModEqOn W_i (L (g1Act m P f)) (g1Act m (φij (φjk P)) (L f)) := by
      have h1 := hτij.1 _ _ (hτjk.2.2.2.2 m d P f hP hf)
      have h2 := hτij.2.2.2.2 m d (φjk P) (τjk f) (hφjk.2.2.2.2.1 m P hP).1 (hτjk.2.1 d f hf)
      exact fun r qt hqt => (h1 r qt hqt).trans (h2 r qt hqt)
    have hφikP : f1ZIsAnalytic m U_i (φik P) := (hφik.2.2.2.2.1 m P hP).1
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
    have hL2 : g1ModEqOn W_i (g3ActDeg0 (f1ZAdjoint 0 Cijk) (L (g1Act m P f)))
        (g1Act m (φik P) (g3ActDeg0 (f1ZAdjoint 0 Cijk) (L f))) := by
      have ha := hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl) hL1
      have hφijjkP : f1ZIsAnalytic m U_i (φij (φjk P)) := (hφij.2.2.2.2.1 m _ (hφjk.2.2.2.2.1 m P hP).1).1
      have hb := hG1_i.2.2.2.2.2.2.2.1 0 m d (f1ZAdjoint 0 Cijk) (φij (φjk P)) (L f) hCstarA hφijjkP (hLA d f hf)
      have hc := hG1_i.2.1 m _ _ (L f) (L f) hConj (fun _ _ _ => rfl)
      have hd := hG1_i.2.2.2.2.2.2.2.1 m 0 d (φik P) (f1ZAdjoint 0 Cijk) (L f) hφikP hCstarA (hLA d f hf)
      rw [zero_add] at hb; rw [add_zero] at hd
      intro r qt hqt
      unfold g3ActDeg0
      rw [ha r qt hqt, ← hb r qt hqt, hc r qt hqt, hd r qt hqt]
    have hL3 := hτikInv.1 _ _ hL2
    have hL4 := hτikInv.2.2.2.2 m d (φik P) (g3ActDeg0 (f1ZAdjoint 0 Cijk) (L f)) hφikP
      (by unfold g3ActDeg0; simpa using hG1_i.1 0 d _ _ hCstarA (hLA d f hf))
    have hL5 := hG1_k0.2.1 m (φikInv (φik P)) P (RInv (L f)) (RInv (L f)) (hφik_inv m P hP) (fun _ _ _ => rfl)
    exact fun r qt hqt => ((hL3 r qt hqt).trans (hL4 r qt hqt)).trans (hL5 r qt hqt)
  -- Kill h0 := RInv (L g1ModGen) by P_0 and D_{q^i} on W_k0, hence h0 = c • u_0 on W_k0!
  let h0 : G1ModForm := RInv (L g1ModGen)
  have hh0A : g1ModIsAnalytic 0 W_k0 h0 := hRInvA 0 _ (hLA 0 _ hGen_k)
  have hZero_kill : g1ModEqOn W_k0 (RInv (L g1ModZero)) g1ModZero := by
    have h0k : g1ModIsAnalytic 0 W_k g1ModZero := sg3ModZero_analytic hVk 0
    have hsm : g1ModEqOn W_k g1ModZero (g1ModSmul 0 g1ModZero) := fun _ _ _ => by simp [g1ModZero, g1ModSmul]
    have h1 := hτjk.1 _ _ hsm
    have h2 := hτjk.2.2.2.1 0 0 g1ModZero h0k
    have h3 := hτij.1 _ _ (fun r qt hqt => (h1 r qt hqt).trans (h2 r qt hqt))
    have h4 := hτij.2.2.2.1 0 0 (τjk g1ModZero) (hτjk.2.1 0 _ h0k)
    have h5 := hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl)
      (fun r qt hqt => (h3 r qt hqt).trans (h4 r qt hqt))
    have h6 := hG1_i.2.2.2.2.2.2.1 0 0 0 (f1ZAdjoint 0 Cijk) (L g1ModZero) hCstarA (hLA 0 _ h0k)
    have h7 := hτikInv.1 _ _ (fun r qt hqt => (h5 r qt hqt).trans (h6 r qt hqt))
    have h8 := hτikInv.2.2.2.1 0 0 (g3ActDeg0 (f1ZAdjoint 0 Cijk) (L g1ModZero))
      (by unfold g3ActDeg0; simpa using hG1_i.1 0 0 _ _ hCstarA (hLA 0 _ h0k))
    intro r qt hqt; dsimp only [RInv, L, g3ActDeg0] at h8 ⊢; rw [h7 r qt hqt, h8 r qt hqt]; simp [g1ModSmul, g1ModZero]
  have hP0_k : f1ZIsAnalytic 1 U_k g1OpP0 := sg3OpP0_analytic hG1 hVk
  have hDq_k : ∀ i : Fin 2, f1ZIsAnalytic 1 U_k (g1OpDq i) := sg3OpDq_analytic hG1 hVk
  have hP0_kill : g1ModEqOn W_k0 (g1Act 1 g1OpP0 h0) g1ModZero := fun r qt hqt => by
    rw [← hComm 1 0 g1OpP0 g1ModGen hP0_k hGen_k r qt hqt]
    have hstep := hτikInv.1 _ _ (hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl)
      (hτij.1 _ _ (hτjk.1 _ _ (hG1.1.2.1 V_k hVk).2.1))) r qt hqt
    exact hstep.trans (hZero_kill r qt hqt)
  have hDq_kill : ∀ i : Fin 2, g1ModEqOn W_k0 (g1Act 1 (g1OpDq i) h0) g1ModZero := fun i r qt hqt => by
    rw [← hComm 1 0 (g1OpDq i) g1ModGen (hDq_k i) hGen_k r qt hqt]
    have hstep := hτikInv.1 _ _ (hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl)
      (hτij.1 _ _ (hτjk.1 _ _ ((hG1.1.2.1 V_k hVk).2.2.1 i)))) r qt hqt
    exact hstep.trans (hZero_kill r qt hqt)
  obtain ⟨c, hc⟩ := sg3Kernel_scalar hG1 hVk0 hVk0_conn hVk0_ne hh0A hP0_kill hDq_kill
  -- Deduce L f = c • R f on W_i0 for all analytic f on W_k!
  have hLR_c : ∀ d f, g1ModIsAnalytic d W_k f → g1ModEqOn W_i0 (L f) (g1ModSmul c (R f)) := by
    intro d f hf
    obtain ⟨hSymA, hSymEq⟩ := sg3FormToSym hG1 hVk hrZk hrTk d hf
    have hSymA0 : f1ZIsAnalytic d U_k0 (g1FormToSym d f) :=
      sg3ZAnalytic_mono (sg3Tube_isOpen hVk0) sg3Tube_isConic hUk0_sub hSymA
    have h1 : g1ModEqOn W_k0 (RInv (L f)) (g1ModSmul c f) := by
      have ha := hτikInv.1 _ _ (hG1_i.2.1 0 (f1ZAdjoint 0 Cijk) (f1ZAdjoint 0 Cijk) _ _ (fun _ _ _ => rfl)
        (hτij.1 _ _ (hτjk.1 _ _ fun r qt hqt => (hSymEq r qt hqt).symm)))
      have hb := hComm d 0 (g1FormToSym d f) g1ModGen hSymA hGen_k
      have hd := hG1_k0.2.1 d (g1FormToSym d f) (g1FormToSym d f) h0 (g1ModSmul c g1ModGen) (fun _ _ _ => rfl) hc
      have he := hG1_k0.2.2.2.2.2.2.1 d 0 c (g1FormToSym d f) g1ModGen hSymA0 hGen_k0
      intro r qt hqt
      exact (ha r qt hqt).trans ((hb r qt hqt).trans ((hd r qt hqt).trans (by
        rw [he r qt hqt]; unfold g1ModSmul; rw [hSymEq r qt (sg3ConeDom_mono hVk0k hqt)])))
    have h2 : g1ModEqOn W_i0 (R (RInv (L f))) (g1ModSmul c (R f)) := by
      have ha := hG1_i0.2.1 0 Cijk Cijk _ _ (fun _ _ _ => rfl) (hτik_loc _ _ h1)
      have hb := hG1_i0.2.1 0 Cijk Cijk _ _ (fun _ _ _ => rfl)
        (fun r qt hqt => hτik.2.2.2.1 d c f hf r qt (sg3ConeDom_mono hVi0i hqt))
      have hc' := hG1_i0.2.2.2.2.2.2.1 0 d c Cijk (τik f) hCA0
        (sg3ModAnalytic_mono hVi0 hVi0i (hτik.2.1 d f hf))
      exact fun r qt hqt => ((ha r qt hqt).trans (hb r qt hqt)).trans (hc' r qt hqt)
    have h3 := hRRInv d (L f) (hLA d f hf)
    exact fun r qt hqt => (h3 r qt hqt).symm.trans (h2 r qt hqt)
  -- Identify c = 1 via degree-0 homogeneous symbol evaluation at pt₀!
  obtain ⟨hbjkA, hbjkEq⟩ := sg3FormToSym hG1 hVj hrZj hrTj 0 (hτjk.2.1 0 _ hGen_k)
  obtain ⟨hbijA, hbijEq⟩ := sg3FormToSym hG1 hVi hrZi hrTi 0 (hτij.2.1 0 _ hGen_j)
  obtain ⟨hbikA, hbikEq⟩ := sg3FormToSym hG1 hVi hrZi hrTi 0 (hτik.2.1 0 _ hGen_k)
  have hGr0_C : ∀ f : G1ModForm, g3Gr0EqOn W_i0 (g3ActDeg0 Cijk f) f := by
    intro f qt hqt
    unfold g3ActDeg0; rw [sg3Act_deg0_r0]
    have h1 : Cijk 0 ![0, qt.1 0, qt.1 1] ![1, 0, 0] = 1 :=
      hCunit.2 _ (sg3Embed_mem_tube hrZi hrTi (hVi0i hqt.1))
    rw [h1, one_mul]
  have hc1 : c = 1 := by
    have hev := hLR_c 0 g1ModGen hGen_k 0 pt₀ hpt0
    unfold g1ModSmul at hev
    have hR0 : R g1ModGen 0 pt₀.1 pt₀.2 = s_ik := by
      dsimp only [R]; rw [hGr0_C (τik g1ModGen) pt₀ hpt0]; exact hLik
    have hL0 : L g1ModGen 0 pt₀.1 pt₀.2 = s_ik := by
      have h1 : g1ModEqOn W_i (L g1ModGen) (g1Act 0 (φij (g1FormToSym 0 (τjk g1ModGen))) (τij g1ModGen)) :=
        fun r qt hqt =>
          (hτij.1 _ _ (fun r' qt' hqt' => (hbjkEq r' qt' hqt').symm) r qt hqt).trans
          (hτij.2.2.2.2 0 0 (g1FormToSym 0 (τjk g1ModGen)) g1ModGen hbjkA hGen_j r qt hqt)
      rw [h1 0 pt₀ (sg3ConeDom_mono hVi0i hpt0), sg3Act_deg0_r0]
      have hPr := (hφij.2.2.2.2.1 0 _ hbjkA).2 (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0])
        (sg3Embed_mem_tube hrZi hrTi (hVi0i hpt0.1))
      have hPrHom : f1IsHomog 0 U_j (f1Principal 0 (g1FormToSym 0 (τjk g1ModGen))) := by
        have hPrEq : f1Piece (f1ToDrop 0 (g1FormToSym 0 (τjk g1ModGen))) 0 =
            f1Principal 0 (g1FormToSym 0 (τjk g1ModGen)) :=
          funext fun _ => by simp [f1Piece, f1ToDrop, f1Principal]
        simpa [hPrEq] using (hbjkA.2.2.2.1 0).2
      change f1Principal 0 (φij (g1FormToSym 0 (τjk g1ModGen))) (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) *
        g3LeadingCoeff τij pt₀ = s_ik
      rw [hPr, hEij _ hPrHom, hLij]
      unfold f1Principal g1FormToSym f1OfDrop
      have hqeq : ![![0, q_j 0, q_j 1] 1, ![0, q_j 0, q_j 1] 2] = q_j := by
        ext i; rcases sg3Fin2_cases i with rfl | rfl <;> rfl
      simp only [le_refl, ↓reduceIte, sub_self, Int.toNat_zero, hqeq, Matrix.cons_val_zero]
      change g3LeadingCoeff τjk (q_j, 1) * s_ij = s_ik
      rw [hLjk, mul_comm, hsik]
    rw [hL0, hR0] at hev
    have hsik_ne : s_ik ≠ 0 := by rw [← hsik]; exact mul_ne_zero hsij hsjk
    have hev' : 1 * s_ik = c * s_ik := by rw [one_mul]; exact hev
    exact (mul_right_cancel₀ hsik_ne hev').symm
  have hTriple : g3SatisfiesTripleEq W_k W_i0 Cijk τij τjk τik := fun d f hf r qt hqt => by
    have := hLR_c d f hf r qt hqt
    rw [hc1] at this; simpa [g1ModSmul] using this
  refine ⟨hTriple, ?_, ?_⟩
  · -- Generator triple equation on W_i0
    intro r qt hqt
    have hφbjkA0 : f1ZIsAnalytic 0 U_i0 (φij (g1FormToSym 0 (τjk g1ModGen))) :=
      sg3ZAnalytic_mono (sg3Tube_isOpen hVi0) sg3Tube_isConic hUi0_sub (hφij.2.2.2.2.1 0 _ hbjkA).1
    have hbijA0 : f1ZIsAnalytic 0 U_i0 (g1FormToSym 0 (τij g1ModGen)) :=
      sg3ZAnalytic_mono (sg3Tube_isOpen hVi0) sg3Tube_isConic hUi0_sub hbijA
    have hbikA0 : f1ZIsAnalytic 0 U_i0 (g1FormToSym 0 (τik g1ModGen)) :=
      sg3ZAnalytic_mono (sg3Tube_isOpen hVi0) sg3Tube_isConic hUi0_sub hbikA
    have hLHS := hG1_i0.2.2.2.2.2.2.2.1 0 0 0 (φij (g1FormToSym 0 (τjk g1ModGen))) (g1FormToSym 0 (τij g1ModGen))
      g1ModGen hφbjkA0 hbijA0 hGen_i0 r qt hqt
    have hRHS := hG1_i0.2.2.2.2.2.2.2.1 0 0 0 Cijk (g1FormToSym 0 (τik g1ModGen))
      g1ModGen hCA0 hbikA0 hGen_i0 r qt hqt
    rw [zero_add] at hLHS hRHS
    rw [hLHS, hRHS,
        hG1_i0.2.1 0 _ _ _ _ (fun _ _ _ => rfl) (fun r' qt' hqt' => hbijEq r' qt' (sg3ConeDom_mono hVi0i hqt')) r qt hqt,
        hG1_i0.2.1 0 _ _ _ _ (fun _ _ _ => rfl) (fun r' qt' hqt' => hbikEq r' qt' (sg3ConeDom_mono hVi0i hqt')) r qt hqt,
        ← hτij.2.2.2.2 0 0 (g1FormToSym 0 (τjk g1ModGen)) g1ModGen hbjkA hGen_j r qt (sg3ConeDom_mono hVi0i hqt),
        hτij.1 _ _ hbjkEq r qt (sg3ConeDom_mono hVi0i hqt)]
    exact hTriple 0 g1ModGen hGen_k r qt hqt
  · -- Order-zero lattice and gr_0 gluing on W_i0
    intro f hf
    refine ⟨hLA 0 f hf, hτik.2.1 0 f hf, hGr0_C (τik f), fun qt hqt => ?_⟩
    rw [hTriple 0 f hf 0 qt hqt, hGr0_C (τik f) qt hqt]

open Classical in
private lemma sg3Part4e_cayley (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1) :
    ∃ (C : F1ZSym) (φij φjk φik : F1ZSym → F1ZSym)
      (τij τjk τik : G1ModForm → G1ModForm),
      let U := g1Tube Set.univ 1 1
      let W := g1ConeDom Set.univ
      f1ZIsAnalytic 0 U C ∧
      f1FirstUnitClass U C ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne ∧
      (∀ m P, f1ZIsAnalytic m U P →
        f1ZEqOn U (φij (φjk P)) (f1ZProd m 0 (f1ZProd 0 m C (φik P)) (f1ZAdjoint 0 C))) ∧
      SG3Semi U W W φij τij ∧
      SG3Semi U W W φjk τjk ∧
      SG3Semi U W W φik τik ∧
      g3SatisfiesTripleEq W W C τij τjk τik ∧
      g3SatisfiesGenTripleEq W φij C
        (g1FormToSym 0 (τij g1ModGen))
        (g1FormToSym 0 (τjk g1ModGen))
        (g1FormToSym 0 (τik g1ModGen)) ∧
      (∀ f, g3InOrderZeroLattice W f → g3Gr0EqOn W (τij (τjk f)) (τik f)) ∧
      ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ ∧
      τij (τjk g1ModGen) 1 ![0, 0] 1 ≠ τik g1ModGen 1 ![0, 0] 1 := by
  let U : Set F1PhasePt := g1Tube Set.univ 1 1
  let W : Set G1ModPt := g1ConeDom Set.univ
  have hU_open : IsOpen U := sg3Tube_isOpen isOpen_univ
  have hU_conic : f1IsConic U := sg3Tube_isConic
  have hW_open : IsOpen W := sg3ConeDom_isOpen isOpen_univ
  have hF1_cl := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_alg := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hG1_U := hG1.2.2.2.1 Set.univ 1 1 isOpen_univ zero_lt_one zero_lt_one
  let Cdrop : F1DropSym := fun r _ p => if r = 0 then 1 else 2 * ((2 * p 0) ^ r)⁻¹
  let C : F1ZSym := f1OfDrop 0 Cdrop
  have hToDropC : f1ToDrop 0 C = Cdrop := sg3ToDrop_ofDrop 0 Cdrop
  have hCA : f1ZIsAnalytic 0 U C := by
    refine ⟨fun deg hd _ _ => by unfold C f1OfDrop; simp [not_le.mpr hd], hU_open, hU_conic, ?_, ?_⟩
    · intro r; rw [hToDropC]
      cases r with
      | zero =>
        have h0 : f1Piece Cdrop 0 = fun _ => 1 := funext fun _ => rfl
        rw [h0]
        exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      | succ r' =>
        have hs : f1Piece Cdrop (r' + 1) = fun pt => 2 * ((2 * pt.2 0) ^ (r' + 1))⁻¹ := funext fun _ => rfl
        rw [hs]
        refine ⟨fun pt hpt => ?_, fun pt _ c hc => ?_⟩
        · have hne : (2 * pt.2 0) ^ (r' + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hpt.1)
          have h1 : AnalyticAt ℂ (fun x : F1PhasePt => (2 * x.2 0) ^ (r' + 1)) pt :=
            (analyticAt_const.mul ((sg3CoordPCLM 0).analyticAt pt)).pow (r' + 1)
          exact analyticAt_const.mul (h1.inv hne)
        · simp only [Pi.smul_apply, smul_eq_mul, zero_sub, zpow_neg, zpow_natCast]
          have h2 : (2 * (c * pt.2 0)) ^ (r' + 1) = c ^ (r' + 1) * (2 * pt.2 0) ^ (r' + 1) := by
            rw [← mul_assoc, mul_comm (2 : ℂ) c, mul_assoc, mul_pow]
          rw [h2, mul_inv]; ring
    · intro K hK hKU; rw [hToDropC]
      by_cases hKne : K.Nonempty
      · have hcont : ContinuousOn (fun pt : F1PhasePt => ‖2 * pt.2 0‖) K :=
          (continuous_const.mul (sg3CoordPCLM 0).continuous).norm.continuousOn
        obtain ⟨qMin, hqMinK, hqMin⟩ := hK.exists_isMinOn hKne hcont
        have hδpos : 0 < ‖2 * qMin.2 0‖ := norm_pos_iff.mpr (mul_ne_zero two_ne_zero (hKU hqMinK).1)
        refine ⟨2, ‖2 * qMin.2 0‖⁻¹, by norm_num, by positivity, fun r pt hpt => ?_⟩
        cases r with
        | zero => simp [Cdrop]
        | succ r' =>
          simp only [Cdrop, Nat.succ_ne_zero, ↓reduceIte]
          rw [norm_mul, norm_inv, norm_pow]
          have hle : ‖2 * qMin.2 0‖ ≤ ‖2 * pt.2 0‖ := hqMin hpt
          have hinv : ‖2 * pt.2 0‖⁻¹ ≤ ‖2 * qMin.2 0‖⁻¹ := inv_anti₀ hδpos hle
          have h1f : (1 : ℝ) ≤ ((r' + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r' + 1)
          calc ‖(2 : ℂ)‖ * (‖2 * pt.2 0‖ ^ (r' + 1))⁻¹
              = 2 * (‖2 * pt.2 0‖⁻¹) ^ (r' + 1) := by rw [Complex.norm_ofNat, inv_pow]
            _ ≤ 2 * (‖2 * qMin.2 0‖⁻¹) ^ (r' + 1) * 1 := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv _) (by norm_num)
            _ ≤ 2 * (‖2 * qMin.2 0‖⁻¹) ^ (r' + 1) * ((r' + 1).factorial : ℝ) := by gcongr
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
        exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ h => False.elim h⟩
  have hCunit : f1FirstUnitClass U C :=
    ⟨hCA.1, fun _ _ => by simp [C, f1OfDrop, Cdrop]⟩
  -- Any y-independent function has zero f1DY j everywhere!
  have hDY_indep : ∀ (g : F1Coord → ℂ) (j : Fin 3),
      f1DY j (fun pt : F1PhasePt => g pt.2) = fun _ => 0 := by
    intro g j; funext pt
    unfold f1DY
    have hcomp : HasFDerivAt (fun x : F1PhasePt => g x.2)
        ((fderiv ℂ g pt.2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) pt ∨
        ¬ DifferentiableAt ℂ g pt.2 := by
      by_cases hd : DifferentiableAt ℂ g pt.2
      · exact Or.inl (hd.hasFDerivAt.comp pt (ContinuousLinearMap.snd ℂ F1Coord F1Coord).hasFDerivAt)
      · exact Or.inr hd
    rcases hcomp with hfd | hnd
    · rw [hfd.fderiv]; simp
    · have hnd' : ¬ DifferentiableAt ℂ (fun x : F1PhasePt => g x.2) pt := fun h => by
        have hcomp := h.comp (g := fun x : F1PhasePt => g x.2) (f := fun p' : F1Coord => (pt.1, p')) pt.2
          ((differentiableAt_const pt.1).prodMk differentiableAt_id)
        exact hnd hcomp
      rw [fderiv_zero_of_not_differentiableAt hnd']; simp
  have hIterY_indep : ∀ (g : F1Coord → ℂ) (α : Fin 3 → ℕ),
      1 ≤ α 0 + α 1 + α 2 → f1IterY α (fun pt : F1PhasePt => g pt.2) = fun _ => 0 := by
    intro g α hα
    unfold f1IterY
    by_cases h0 : α 0 = 0
    · rw [h0, Function.iterate_zero, id_eq]
      by_cases h1 : α 1 = 0
      · obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
        rw [h1, Function.iterate_zero, id_eq, hk2, Function.iterate_succ_apply, hDY_indep g 2]
        simp only [sg3DY_eq_fun, sg3DirD_iter_zero]
      · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
        rw [hk1, Function.iterate_succ_apply, hDY_indep g 1]
        simp only [sg3DY_eq_fun, sg3DirD_iter_zero]
    · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk0, Function.iterate_succ_apply, hDY_indep g 0]
      simp only [sg3DY_eq_fun, sg3DirD_iter_zero]
  have hCstar_drop : f1DropAdjoint Cdrop = fun r _ p => if r = 0 then 1 else (-1 : ℂ) ^ r * (2 * ((2 * p 0) ^ r)⁻¹) := by
    funext r y p
    unfold f1DropAdjoint
    have hsum : ∀ j ∈ Finset.range (r + 1),
        f1MultiSum (r - j) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece Cdrop j))) (y, p)) =
        if j = r then f1NegMom (f1Piece Cdrop r) (y, p) else 0 := by
      intro j hj
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjeq : j = r
      · subst hjeq; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]
      · simp only [hjeq, ↓reduceIte]
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        dsimp only
        have hge1 : 1 ≤ ![a0, a1, r - j - a0 - a1] 0 + ![a0, a1, r - j - a0 - a1] 1 + ![a0, a1, r - j - a0 - a1] 2 := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; simp; omega
        have hind : f1NegMom (f1Piece Cdrop j) = fun pt : F1PhasePt => (fun p' : F1Coord => Cdrop j 0 (-p')) pt.2 :=
          funext fun _ => by simp [f1NegMom, f1Piece, Cdrop]
        rw [hind, hIterY_indep (fun p' => Cdrop j 0 (-p')) _ hge1]
        unfold f1IterP; simp only [sg3DP_eq_fun, sg3DirD_iter_zero, mul_zero]
    rw [Finset.sum_congr rfl hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
    unfold f1NegMom f1Piece Cdrop
    cases r with
    | zero => simp
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Pi.neg_apply]
      have hneg : (2 * (-p 0)) ^ (r' + 1) = (-1 : ℂ) ^ (r' + 1) * (2 * p 0) ^ (r' + 1) := by
        rw [show (2 : ℂ) * -p 0 = (-1 : ℂ) * (2 * p 0) by ring, mul_pow]
      rw [hneg, mul_inv]
      have hinv1 : ((-1 : ℂ) ^ (r' + 1))⁻¹ = (-1 : ℂ) ^ (r' + 1) := by
        rw [← inv_pow, inv_neg, inv_one]
      rw [hinv1]; ring
  have hAlt_sum : ∀ k : ℕ, 1 ≤ k →
      (2 : ℂ) + 2 * (-1 : ℂ) ^ k + 4 * ∑ r ∈ Finset.Ico 1 k, (-1 : ℂ) ^ r = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        rw [Finset.sum_Ico_succ_top hk1]
        have hih := ih hk1
        have hpow : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by rw [pow_succ]; ring
        rw [hpow]
        linear_combination hih
  -- Compute f1DropProd of two y-independent drop symbols!
  have hProd_indep : ∀ (A B : F1DropSym),
      (∀ r y p, B r y p = B r 0 p) →
      ∀ k y p, f1DropProd A B k y p = ∑ r ∈ Finset.range (k + 1), A r y p * B (k - r) y p := by
    intro A B hBind k y p
    unfold f1DropProd
    refine Finset.sum_congr rfl fun r1 hr1 => ?_
    have hr1le : r1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
    have hinner : ∀ r2 ∈ Finset.range (k + 1 - r1),
        f1MultiSum (k - r1 - r2) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece A r1) (y, p) * f1IterY α (f1Piece B r2) (y, p)) =
        if r2 = k - r1 then A r1 y p * B (k - r1) y p else 0 := by
      intro r2 hr2
      have hr2le : r2 ≤ k - r1 := by have := Finset.mem_range.mp hr2; omega
      by_cases hr2eq : r2 = k - r1
      · subst hr2eq; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece]
      · simp only [hr2eq, ↓reduceIte]
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        dsimp only
        have hge1 : 1 ≤ ![a0, a1, k - r1 - r2 - a0 - a1] 0 + ![a0, a1, k - r1 - r2 - a0 - a1] 1 +
            ![a0, a1, k - r1 - r2 - a0 - a1] 2 := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; simp; omega
        have hBeq : f1Piece B r2 = fun pt : F1PhasePt => (fun p' => B r2 0 p') pt.2 :=
          funext fun pt => hBind r2 pt.1 pt.2
        rw [hBeq, hIterY_indep _ _ hge1]; simp
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_range, show k - r1 < k + 1 - r1 by omega]
  have hCstarC : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne := by
    intro deg pt hpt
    unfold f1ZProd f1ZAdjoint f1ZOne
    rw [sg3ToDrop_ofDrop, hToDropC]
    unfold f1OfDrop
    by_cases hd : deg ≤ 0
    · simp only [zero_add, hd, ↓reduceIte]
      rw [hProd_indep _ _ (fun _ _ _ => rfl)]
      set k := (0 - deg).toNat
      cases k with
      | zero => rw [hCstar_drop]; simp [Cdrop, f1DropOne]
      | succ k' =>
        simp only [f1DropOne, Nat.succ_ne_zero, ↓reduceIte]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have h0 : f1DropAdjoint Cdrop 0 pt.1 pt.2 * Cdrop (k' + 1) pt.1 pt.2 = 2 * ((2 * pt.2 0) ^ (k' + 1))⁻¹ := by
          rw [hCstar_drop]; simp [Cdrop]
        have htop : f1DropAdjoint Cdrop (k' + 1) pt.1 pt.2 * Cdrop 0 pt.1 pt.2 =
            (-1 : ℂ) ^ (k' + 1) * (2 * ((2 * pt.2 0) ^ (k' + 1))⁻¹) := by
          rw [hCstar_drop]; simp [Cdrop]
        have hmid : ∑ x ∈ Finset.range k', f1DropAdjoint Cdrop (x + 1) pt.1 pt.2 *
            Cdrop (k' + 1 - (x + 1)) pt.1 pt.2 =
            (4 * ∑ r ∈ Finset.Ico 1 (k' + 1), (-1 : ℂ) ^ r) * ((2 * pt.2 0) ^ (k' + 1))⁻¹ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          have hIco : ∑ r ∈ Finset.Ico 1 (k' + 1), (4 * (-1 : ℂ) ^ r) * ((2 * pt.2 0) ^ (k' + 1))⁻¹ =
              ∑ x ∈ Finset.range k', (4 * (-1 : ℂ) ^ (x + 1)) * ((2 * pt.2 0) ^ (k' + 1))⁻¹ := by
            rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
          rw [hIco]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxlt : x < k' := Finset.mem_range.mp hx
          have hsub_ne : k' + 1 - (x + 1) ≠ 0 := by omega
          rw [hCstar_drop]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Cdrop, hsub_ne]
          have hpow : (2 * pt.2 0) ^ (x + 1) * (2 * pt.2 0) ^ (k' + 1 - (x + 1)) = (2 * pt.2 0) ^ (k' + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [← hpow, mul_inv]; ring
        have hsum_eq : (∑ x ∈ Finset.range k', f1DropAdjoint Cdrop (x + 1) pt.1 pt.2 * Cdrop (k' + 1 - (x + 1)) pt.1 pt.2) +
            f1DropAdjoint Cdrop 0 pt.1 pt.2 * Cdrop (k' + 1) pt.1 pt.2 +
            f1DropAdjoint Cdrop (k' + 1) pt.1 pt.2 * Cdrop 0 pt.1 pt.2 =
            ((2 : ℂ) + 2 * (-1 : ℂ) ^ (k' + 1) + 4 * ∑ r ∈ Finset.Ico 1 (k' + 1), (-1 : ℂ) ^ r) *
              ((2 * pt.2 0) ^ (k' + 1))⁻¹ := by
          rw [hmid, h0, htop]; ring
        simpa [Nat.sub_zero, Nat.sub_self] using hsum_eq.trans (by rw [hAlt_sum (k' + 1) (Nat.succ_pos k'), zero_mul])
    · simp [hd]
  have hCCstar : f1ZEqOn U (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne := by
    intro deg pt hpt
    have hcomm : f1ZProd 0 0 C (f1ZAdjoint 0 C) deg pt.1 pt.2 =
        f1ZProd 0 0 (f1ZAdjoint 0 C) C deg pt.1 pt.2 := by
      unfold f1ZProd f1ZAdjoint
      rw [hToDropC, sg3ToDrop_ofDrop]
      unfold f1OfDrop
      by_cases hd : deg ≤ 0 + 0
      · simp only [hd, ↓reduceIte]
        rw [hProd_indep Cdrop (f1DropAdjoint Cdrop) (fun r y p => by rw [hCstar_drop]),
            hProd_indep (f1DropAdjoint Cdrop) Cdrop (fun _ _ _ => rfl)]
        set k := (0 + 0 - deg).toNat
        rw [← Finset.sum_range_reflect (fun r => Cdrop r pt.1 pt.2 * f1DropAdjoint Cdrop (k - r) pt.1 pt.2) (k + 1)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub1 : k + 1 - 1 - r = k - r := by omega
        have hsub2 : k - (k - r) = r := by omega
        rw [hsub1, hsub2, mul_comm]
      · simp only [hd, ↓reduceIte]
    rw [hcomm, hCstarC deg pt hpt]
  have hCstarA : f1ZIsAnalytic 0 U (f1ZAdjoint 0 C) := hF1_cl.2.2.2.2.2.2.2.2.1 U 0 C hCA
  -- Order-independent inner conjugation φjk via Classical.choose + hF1 order-bound independence!
  let φjk : F1ZSym → F1ZSym := fun P =>
    if h : ∃ m : ℤ, f1ZIsAnalytic m U P then
      let m0 := Classical.choose h
      f1ZProd m0 0 (f1ZProd 0 m0 C P) (f1ZAdjoint 0 C)
    else P
  have hφjk_eq : ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φjk P) (f1ZProd m 0 (f1ZProd 0 m C P) (f1ZAdjoint 0 C)) := by
    intro m P hP
    have hex : ∃ m' : ℤ, f1ZIsAnalytic m' U P := ⟨m, hP⟩
    simp only [φjk, hex, ↓reduceDIte]
    set m0 := Classical.choose hex
    have hP0 : f1ZIsAnalytic m0 U P := Classical.choose_spec hex
    set M := max m m0
    have hPM : f1ZIsAnalytic M U P := hF1_cl.2.2.1 U m M (le_max_left m m0) P hP
    have h1 := hF1.2.2.2.2.2.2.2.2.2.1.1 U hU_open 0 0 m0 M le_rfl (le_max_right m m0) C P hCA.1 hP0.1
    have h2 := hF1.2.2.2.2.2.2.2.2.2.1.1 U hU_open 0 0 m M le_rfl (le_max_left m m0) C P hCA.1 hP.1
    have hCP0_in : f1InFiltration m0 U (f1ZProd 0 m0 C P) := by
      simpa using (hF1_cl.2.2.2.2.2.2.2.1 U 0 m0 C P hCA hP0).1
    have hCP_in : f1InFiltration m U (f1ZProd 0 m C P) := by
      simpa using (hF1_cl.2.2.2.2.2.2.2.1 U 0 m C P hCA hP).1
    have h3 := hF1.2.2.2.2.2.2.2.2.2.1.1 U hU_open m0 M 0 0 (le_max_right m m0) le_rfl
      (f1ZProd 0 m0 C P) (f1ZAdjoint 0 C) hCP0_in hCstarA.1
    have h4 := hF1.2.2.2.2.2.2.2.2.2.1.1 U hU_open m M 0 0 (le_max_left m m0) le_rfl
      (f1ZProd 0 m C P) (f1ZAdjoint 0 C) hCP_in hCstarA.1
    intro deg x hx
    rw [← h3 deg x hx, hF1_alg.1 U hU_open M 0 _ _ _ _ (fun d y hy => (h1 d y hy).symm.trans (h2 d y hy))
      (fun _ _ _ => rfl) deg x hx, h4 deg x hx]
  let τij : G1ModForm → G1ModForm := fun f => g1ModSmul 2 f
  let τjk : G1ModForm → G1ModForm := fun f => g1ModSmul 3 (g1Act 0 C f)
  let τik : G1ModForm → G1ModForm := fun f => g1ModSmul 6 f
  have hSmulAnalytic : ∀ {d : ℤ} {f : G1ModForm} (α : ℂ),
      g1ModIsAnalytic d W f → g1ModIsAnalytic d W (g1ModSmul α f) := fun {d} {f} α hf =>
    ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨fun qt hqt => analyticAt_const.mul ((hf.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by unfold g1ModPiece g1ModSmul; have hh := (hf.2.2.2.1 r).2 qt hqt c hc; unfold g1ModPiece at hh; rw [hh]; ring⟩,
      fun K hK hKW => by
        obtain ⟨M, A, hM, hA, hbd⟩ := hf.2.2.2.2 K hK hKW
        exact ⟨‖α‖ * M, A, by positivity, hA, fun r qt hqt => by
          unfold g1ModSmul
          calc ‖α * f r qt.1 qt.2‖ = ‖α‖ * ‖f r qt.1 qt.2‖ := norm_mul _ _
            _ ≤ ‖α‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg α)
            _ = ‖α‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩⟩
  have hSemi_smul : ∀ (α : ℂ), SG3Semi U W W id (fun f => g1ModSmul α f) := fun α =>
    ⟨fun f g hfg r qt hqt => by dsimp only [g1ModSmul]; rw [hfg r qt hqt],
     fun d f hf => hSmulAnalytic α hf,
     fun d f g _ _ r qt hqt => by unfold g1ModSmul g1ModAdd; ring,
     fun d c f _ r qt hqt => by unfold g1ModSmul; ring,
     fun m d P f hP hf r qt hqt => (hG1_U.2.2.2.2.2.2.1 m d α P f hP hf r qt hqt).symm⟩
  have hSemi_jk : SG3Semi U W W φjk τjk := by
    refine ⟨fun f g hfg r qt hqt => by unfold τjk g1ModSmul; rw [hG1_U.2.1 0 C C f g (fun _ _ _ => rfl) hfg r qt hqt],
      fun d f hf => hSmulAnalytic 3 (by simpa using hG1_U.1 0 d C f hCA hf),
      fun d f g hf hg r qt hqt => by
        change 3 * g1Act 0 C (g1ModAdd f g) r qt.1 qt.2 =
          3 * g1Act 0 C f r qt.1 qt.2 + 3 * g1Act 0 C g r qt.1 qt.2
        rw [hG1_U.2.2.2.2.2.1 0 d C f g hCA hf hg r qt hqt]; unfold g1ModAdd; ring,
      fun d c f hf r qt hqt => by
        change 3 * g1Act 0 C (g1ModSmul c f) r qt.1 qt.2 = c * (3 * g1Act 0 C f r qt.1 qt.2)
        rw [hG1_U.2.2.2.2.2.2.1 0 d c C f hCA hf r qt hqt]; unfold g1ModSmul; ring,
      fun m d P f hP hf r qt hqt => ?_⟩
    have hCP : f1ZIsAnalytic m U (f1ZProd 0 m C P) := by simpa using hF1_cl.2.2.2.2.2.2.2.1 U 0 m C P hCA hP
    have hφP : f1ZIsAnalytic m U (φjk P) :=
      hF1_cl.2.2.2.2.2.2.2.2.2.1 U m _ _ (by simpa using hF1_cl.2.2.2.2.2.2.2.1 U m 0 _ _ hCP hCstarA)
        (fun d' x hx => (hφjk_eq m P hP d' x hx).symm)
    have hConjC : f1ZEqOn U (f1ZProd m 0 (φjk P) C) (f1ZProd 0 m C P) := by
      intro deg x hx
      rw [hF1_alg.1 U hU_open m 0 _ _ _ _ (hφjk_eq m P hP) (fun _ _ _ => rfl) deg x hx]
      have ha := hF1_alg.2.2.1 U m 0 0 (f1ZProd 0 m C P) (f1ZAdjoint 0 C) C hCP hCstarA hCA deg x hx
      rw [add_zero, zero_add] at ha; rw [ha,
        hF1_alg.1 U hU_open m 0 _ _ _ _ (fun _ _ _ => rfl) hCstarC deg x hx,
        hF1_alg.2.2.2.2.1 U m _ hCP deg x hx]
    have hCfA : g1ModIsAnalytic d W (g1Act 0 C f) := by simpa using hG1_U.1 0 d C f hCA hf
    have h1 := hG1_U.2.2.2.2.2.2.1 m d 3 (φjk P) (g1Act 0 C f) hφP hCfA r qt hqt
    have h2 := hG1_U.2.2.2.2.2.2.2.1 m 0 d (φjk P) C f hφP hCA hf r qt hqt
    have h3 := hG1_U.2.1 m _ _ f f hConjC (fun _ _ _ => rfl) r qt hqt
    have h4 := hG1_U.2.2.2.2.2.2.2.1 0 m d C P f hCA hP hf r qt hqt
    rw [add_zero] at h2; rw [zero_add] at h4
    change 3 * g1Act 0 C (g1Act m P f) r qt.1 qt.2 = g1Act m (φjk P) (g1ModSmul 3 (g1Act 0 C f)) r qt.1 qt.2
    rw [h1]
    change 3 * g1Act 0 C (g1Act m P f) r qt.1 qt.2 = 3 * g1Act m (φjk P) (g1Act 0 C f) r qt.1 qt.2
    rw [← h2, h3, h4]
  have hTriple : g3SatisfiesTripleEq W W C τij τjk τik := fun d f hf r qt hqt => by
    have h1 := hG1_U.2.2.2.2.2.2.1 0 d 6 C f hCA hf r qt hqt
    unfold τij τjk τik g3ActDeg0 g1ModSmul
    unfold g1ModSmul at h1
    rw [h1]; ring
  have hGenU : g1ModIsAnalytic 0 W g1ModGen := (hG1.1.2.1 Set.univ isOpen_univ).1
  obtain ⟨hbijA, hbijEq⟩ := sg3FormToSym hG1 isOpen_univ zero_lt_one zero_lt_one 0 ((hSemi_smul 2).2.1 0 _ hGenU)
  obtain ⟨hbjkA, hbjkEq⟩ := sg3FormToSym hG1 isOpen_univ zero_lt_one zero_lt_one 0 (hSemi_jk.2.1 0 _ hGenU)
  obtain ⟨hbikA, hbikEq⟩ := sg3FormToSym hG1 isOpen_univ zero_lt_one zero_lt_one 0 ((hSemi_smul 6).2.1 0 _ hGenU)
  -- Check ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ at deg = -2, pt = (![0, 0, 0], ![1, 0, 0])!
  have hNotId : ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ := by
    intro hEq
    have hZ_ana : f1ZIsAnalytic 0 U g1OpZ := by
      refine ⟨fun deg hd _ _ => by unfold g1OpZ f1ZCoordY f1OfDrop; simp [not_le.mpr hd], hU_open, hU_conic, ?_, ?_⟩
      · intro r
        cases r with
        | zero =>
          have h0 : f1Piece (f1ToDrop 0 g1OpZ) 0 = fun pt => pt.1 0 := funext fun _ => by
            simp [f1Piece, f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [h0]
          exact ⟨fun pt _ => (sg3CoordYCLM 0).analyticAt pt, fun _ _ _ _ => by simp⟩
        | succ r' =>
          have hs : f1Piece (f1ToDrop 0 g1OpZ) (r' + 1) = fun _ => 0 := funext fun _ => by
            simp [f1Piece, f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [hs]
          exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      · intro K _ hKU
        exact ⟨1, 1, zero_le_one, zero_lt_one, fun r pt hpt => by
          cases r with
          | zero =>
            simp only [f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero,
              le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
            exact le_of_lt (hKU hpt).2.2.1
          | succ r' =>
            have hle : (0 : ℤ) - ((r' + 1 : ℕ) : ℤ) ≤ 0 := by omega
            have hne : (0 - (0 - ((r' + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
            simp only [f1ToDrop, g1OpZ, f1ZCoordY, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne, norm_zero]
            positivity⟩
    have hpt0 : ((![0, 0, 0], ![1, 0, 0]) : F1PhasePt) ∈ U :=
      sg3Embed_mem_tube zero_lt_one zero_lt_one (q := ![0, 0]) trivial
    have hev := (hφjk_eq 0 g1OpZ hZ_ana (-2) _ hpt0).symm.trans (hEq (-2) _ hpt0)
    have hZ_m2 : g1OpZ (-2) ![0, 0, 0] ![1, 0, 0] = 0 := by
      unfold g1OpZ f1ZCoordY f1OfDrop f1DropQ0; norm_num
    rw [hZ_m2] at hev
    -- Evaluate ((C ∘ g1OpZ) ∘ C^*) (-2) at (![0, 0, 0], ![1, 0, 0]) = -1!
    have hCZ_012 : ∀ r ∈ Finset.range 3,
        f1ZProd 0 0 C g1OpZ (-(r : ℤ)) ![0, 0, 0] ![1, 0, 0] = if r = 2 then -1 else 0 := by
      intro r hr
      unfold f1ZProd f1OfDrop
      have hle : (-(r : ℤ)) ≤ 0 := by omega
      have htn : (0 - -(r : ℤ)).toNat = r := by omega
      simp only [zero_add, hle, ↓reduceIte, htn, hToDropC]
      have hToDropZ : f1ToDrop 0 g1OpZ = f1DropQ0 (fun pt => pt.1 0) := sg3ToDrop_ofDrop 0 _
      rw [hToDropZ]
      have hIterZ : ∀ α : Fin 3 → ℕ, f1IterY α (fun pt : F1PhasePt => pt.1 0) (![0, 0, 0], ![1, 0, 0]) =
          if α = ![1, 0, 0] then 1 else 0 := by
        intro α
        have hDY_z : ∀ j : Fin 3, f1DY j (fun pt : F1PhasePt => pt.1 0) = fun _ => if j = 0 then 1 else 0 := fun j =>
          funext fun x => by
            have hfd : HasFDerivAt (fun pt : F1PhasePt => pt.1 0) (sg3CoordYCLM 0) x := (sg3CoordYCLM 0).hasFDerivAt
            rw [sg3DY_eq, sg3DirD_apply (sg3DirY j) hfd]
            rcases sg3Fin3_cases j with rfl | rfl | rfl <;> simp [sg3CoordYCLM, sg3DirY]
        have hD_c : ∀ (v : F1PhasePt) (k : ℕ) (c : ℂ), (sg3DirD v)^[k] (fun _ : F1PhasePt => c) = fun _ => if k = 0 then c else 0 := by
          intro v k; induction k with
          | zero => intro c; rfl
          | succ k ih => intro c; rw [Function.iterate_succ_apply', ih c]; funext x; simp [sg3DirD]
        unfold f1IterY
        cases ha0 : α 0 with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          cases ha1 : α 1 with
          | zero =>
            simp only [Function.iterate_zero, id_eq]
            cases ha2 : α 2 with
            | zero =>
              have hne : α ≠ ![1, 0, 0] := fun h => by have := congrFun h 0; simp [ha0] at this
              simp [hne]
            | succ k2 =>
              rw [Function.iterate_succ_apply, hDY_z 2]
              have hne : α ≠ ![1, 0, 0] := fun h => by have := congrFun h 0; simp [ha0] at this
              simp [sg3DY_eq_fun, sg3DirD_iter_zero, hne]
          | succ k1 =>
            rw [Function.iterate_succ_apply, hDY_z 1]
            have hne : α ≠ ![1, 0, 0] := fun h => by have := congrFun h 0; simp [ha0] at this
            simp [sg3DY_eq_fun, sg3DirD_iter_zero, hne]
        | succ k0 =>
          rw [Function.iterate_succ_apply, hDY_z 0]
          simp only [↓reduceIte, sg3DY_eq_fun, hD_c]
          by_cases hk0 : k0 = 0 <;> by_cases ha1 : α 1 = 0 <;> by_cases ha2 : α 2 = 0
          · subst hk0
            have heq : α = ![1, 0, 0] := by ext i; rcases sg3Fin3_cases i with rfl | rfl | rfl <;> simp [ha0, ha1, ha2]
            simp [heq]
          · have hne : α ≠ ![1, 0, 0] := fun h => ha2 (by have := congrFun h 2; simpa using this)
            simp [ha2, hne]
          · have hne : α ≠ ![1, 0, 0] := fun h => ha1 (by have := congrFun h 1; simpa using this)
            simp [ha1, ha2, hne]
          · have hne : α ≠ ![1, 0, 0] := fun h => ha1 (by have := congrFun h 1; simpa using this)
            simp [ha2, hne]
          · have hne : α ≠ ![1, 0, 0] := fun h => hk0 (by have := congrFun h 0; simp [ha0] at this; exact this)
            simp [hk0, ha1, ha2, hne]
          · have hne : α ≠ ![1, 0, 0] := fun h => ha2 (by have := congrFun h 2; simpa using this)
            simp [ha2, hne]
          · have hne : α ≠ ![1, 0, 0] := fun h => ha1 (by have := congrFun h 1; simpa using this)
            simp [ha1, ha2, hne]
          · have hne : α ≠ ![1, 0, 0] := fun h => ha1 (by have := congrFun h 1; simpa using this)
            simp [ha2, hne]
      have hDP0_C1 : f1DP 0 (f1Piece Cdrop 1) (![0, 0, 0], ![1, 0, 0]) = -1 := by
        have hfn : f1Piece Cdrop 1 = fun x : F1PhasePt => (x.2 0)⁻¹ := funext fun x => by
          simp only [f1Piece, Cdrop, one_ne_zero, ↓reduceIte, pow_one, mul_inv]; ring
        rw [hfn, sg3DP_eq]
        have hinv1 := (hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)).comp_hasFDerivAt
          (![0, 0, 0], ![1, 0, 0]) ((sg3CoordPCLM 0).hasFDerivAt (x := (![0, 0, 0], ![1, 0, 0])))
        change HasFDerivAt (fun x : F1PhasePt => (x.2 0)⁻¹) _ (![0, 0, 0], ![1, 0, 0]) at hinv1
        rw [sg3DirD_apply (sg3DirP 0) hinv1]; simp [sg3CoordPCLM, sg3DirP]
      have hDP0_C0 : f1DP 0 (f1Piece Cdrop 0) (![0, 0, 0], ![1, 0, 0]) = 0 := by
        have hfn : f1Piece Cdrop 0 = fun _ => 1 := funext fun _ => by simp [f1Piece, Cdrop]
        rw [hfn]; simp [f1DP]
      have hIterZ_zero : ∀ (r2 : ℕ) (α : Fin 3 → ℕ), r2 ≠ 0 →
          f1IterY α (f1Piece (f1DropQ0 fun pt => pt.1 0) r2) (![0, 0, 0], ![1, 0, 0]) = 0 := by
        intro r2 α hr2
        have h0 : f1Piece (f1DropQ0 fun pt => pt.1 0) r2 = fun _ => 0 := funext fun _ => by simp [f1Piece, f1DropQ0, hr2]
        rw [h0]; unfold f1IterY; simp only [sg3DY_eq_fun, sg3DirD_iter_zero]
      have hIterZ_0 : f1Piece (f1DropQ0 fun pt => pt.1 0) 0 = fun pt => pt.1 0 := funext fun _ => by simp [f1Piece, f1DropQ0]
      have hDropProd_Z : ∀ k : ℕ,
          f1DropProd Cdrop (f1DropQ0 fun pt => pt.1 0) k ![0, 0, 0] ![1, 0, 0] =
            if k = 0 then 0 else f1DP 0 (f1Piece Cdrop (k - 1)) (![0, 0, 0], ![1, 0, 0]) := by
        intro k
        unfold f1DropProd
        have hsum_r1 : ∀ r1 ∈ Finset.range (k + 1),
            ∑ r2 ∈ Finset.range (k + 1 - r1),
              f1MultiSum (k - r1 - r2) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece Cdrop r1) (![0, 0, 0], ![1, 0, 0]) *
                f1IterY α (f1Piece (f1DropQ0 fun pt => pt.1 0) r2) (![0, 0, 0], ![1, 0, 0])) =
            if k ≠ 0 ∧ r1 = k - 1 then f1DP 0 (f1Piece Cdrop (k - 1)) (![0, 0, 0], ![1, 0, 0]) else 0 := by
          intro r1 hr1
          have hr1_le : r1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
          have hsum_r2 : ∀ r2 ∈ Finset.range (k + 1 - r1),
              f1MultiSum (k - r1 - r2) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece Cdrop r1) (![0, 0, 0], ![1, 0, 0]) *
                f1IterY α (f1Piece (f1DropQ0 fun pt => pt.1 0) r2) (![0, 0, 0], ![1, 0, 0])) =
              if r2 = 0 ∧ k - r1 = 1 then f1DP 0 (f1Piece Cdrop r1) (![0, 0, 0], ![1, 0, 0]) else 0 := by
            intro r2 _
            by_cases hr2 : r2 = 0
            · subst hr2
              rw [Nat.sub_zero]
              by_cases hkr : k - r1 = 1
              · rw [hkr]
                simp only [true_and, ↓reduceIte, hIterZ_0, hIterZ]
                unfold f1MultiSum
                rw [show (1 : ℕ) + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
                simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
                  Finset.sum_range_succ, Finset.sum_range_zero,
                  show (![0, 0, 1] : Fin 3 → ℕ) ≠ ![1, 0, 0] from by decide,
                  show (![0, 1, 0] : Fin 3 → ℕ) ≠ ![1, 0, 0] from by decide,
                  ↓reduceIte, mul_zero, zero_add, add_zero, mul_one, f1MultiFact, f1IterP,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, Nat.factorial_one,
                  Function.iterate_zero, Function.iterate_one, id_eq, Nat.cast_one, inv_one, one_mul]
              · simp only [true_and, hkr, ↓reduceIte, hIterZ_0, hIterZ]
                unfold f1MultiSum
                refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
                have ha0' : a0 ≤ k - r1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
                have ha1' : a1 ≤ k - r1 - a0 := by have := Finset.mem_range.mp ha1; omega
                have hne : ![a0, a1, k - r1 - a0 - a1] ≠ ![1, 0, 0] := fun heq => by
                  have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
                  simp at h0 h1 h2; omega
                simp [hne]
            · simp only [hr2, false_and, ↓reduceIte]
              unfold f1MultiSum
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                dsimp only; rw [hIterZ_zero r2 _ hr2, mul_zero]
          rw [Finset.sum_congr rfl hsum_r2]
          by_cases hcond : k ≠ 0 ∧ r1 = k - 1
          · rcases hcond with ⟨hk0, rfl⟩
            have h1 : k - (k - 1) = 1 := by omega
            have h0lt : 0 < k + 1 - (k - 1) := by omega
            simp only [h1, and_true, Finset.sum_ite_eq', Finset.mem_range, h0lt, ↓reduceIte]
            exact (ite_eq_left_iff.mpr fun h => False.elim (h hk0)).symm
          · simp only [hcond, ↓reduceIte]
            refine Finset.sum_eq_zero fun r2 _ => ?_
            have hnot : ¬ (r2 = 0 ∧ k - r1 = 1) := fun ⟨_, h1⟩ => hcond ⟨by omega, by omega⟩
            simp [hnot]
        rw [Finset.sum_congr rfl hsum_r1]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hlt : k - 1 < k + 1 := by omega
          simp only [ne_eq, hk0, not_false_eq_true, true_and, ↓reduceIte, Finset.sum_ite_eq',
            Finset.mem_range, hlt]
      rw [hDropProd_Z r]
      have hr_lt : r < 3 := Finset.mem_range.mp hr
      interval_cases r
      · simp
      · simpa using hDP0_C0
      · simpa using hDP0_C1
    have hOuter : f1ZProd 0 0 (f1ZProd 0 0 C g1OpZ) (f1ZAdjoint 0 C) (-2) ![0, 0, 0] ![1, 0, 0] = -1 := by
      change f1OfDrop (0 + 0) (f1DropProd (f1ToDrop 0 (f1ZProd 0 0 C g1OpZ)) (f1ToDrop 0 (f1ZAdjoint 0 C)))
          (-2) ![0, 0, 0] ![1, 0, 0] = -1
      unfold f1ZAdjoint
      rw [sg3ToDrop_ofDrop, hToDropC]
      unfold f1OfDrop
      have hle : (-2 : ℤ) ≤ 0 + 0 := by omega
      have htn : (0 + 0 - -2 : ℤ).toNat = 2 := by rfl
      simp only [hle, ↓reduceIte, htn]
      rw [hProd_indep _ _ (fun r y p => by rw [hCstar_drop])]
      rw [Finset.sum_range_succ]
      have h2sum : ∀ g : ℕ → ℂ, ∑ x ∈ Finset.range 2, g x = g 0 + g 1 := fun g => by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
      rw [h2sum]
      have hT0 : f1ToDrop 0 (f1ZProd 0 0 C g1OpZ) 0 ![0, 0, 0] ![1, 0, 0] = 0 := by
        simpa [f1ToDrop] using hCZ_012 0 (by simp)
      have hT1 : f1ToDrop 0 (f1ZProd 0 0 C g1OpZ) 1 ![0, 0, 0] ![1, 0, 0] = 0 := by
        simpa [f1ToDrop] using hCZ_012 1 (by simp)
      have hT2 : f1ToDrop 0 (f1ZProd 0 0 C g1OpZ) 2 ![0, 0, 0] ![1, 0, 0] = -1 := by
        simpa [f1ToDrop] using hCZ_012 2 (by simp)
      change f1ToDrop 0 (f1ZProd 0 0 C g1OpZ) 0 ![0, 0, 0] ![1, 0, 0] * _ +
          f1ToDrop 0 (f1ZProd 0 0 C g1OpZ) 1 ![0, 0, 0] ![1, 0, 0] * _ +
          f1ToDrop 0 (f1ZProd 0 0 C g1OpZ) 2 ![0, 0, 0] ![1, 0, 0] * f1DropAdjoint Cdrop 0 ![0, 0, 0] ![1, 0, 0] = -1
      rw [hT0, hT1, hT2, hCstar_drop]; simp
    rw [hOuter] at hev
    norm_num at hev
  -- Check drop-1 difference τij (τjk u_0) 1 ![0,0] 1 = 6 ≠ 0 = τik u_0 1 ![0,0] 1!
  have hDrop1 : τij (τjk g1ModGen) 1 ![0, 0] 1 ≠ τik g1ModGen 1 ![0, 0] 1 := by
    have hAct1 : g1Act 0 C g1ModGen 1 ![0, 0] 1 = 1 := by
      unfold g1Act
      have hGen_zero : ∀ (r0 : ℕ) (h' : ℕ) (s' : ℤ) (β : Fin 2 → ℕ),
          (r0 ≠ 0 ∨ β ≠ ![0, 0]) →
          (g1WeylZ^[h'] (fun x => x.2 ^ s' * g1ModIterQ β (g1ModPiece g1ModGen r0) x)) (![0, 0], 1) = 0 := by
        intro r0 h' s' β hcond
        have hQ0 : g1ModIterQ β (g1ModPiece g1ModGen r0) = fun _ => 0 := by
          rcases hcond with hr0 | hβ
          · have hp0 : g1ModPiece g1ModGen r0 = fun _ => 0 := funext fun _ => by simp [g1ModPiece, g1ModGen, hr0]
            rw [hp0]; unfold g1ModIterQ; simp only [sg3ModDq_eq_fun, sg3DirD_iter_zero]
          · have hp : g1ModPiece g1ModGen r0 = fun _ => if r0 = 0 then 1 else 0 :=
              funext fun _ => by simp [g1ModPiece, g1ModGen]
            rw [hp]; unfold g1ModIterQ; simp only [sg3ModDq_eq_fun]
            have hD_c : ∀ (v : G1ModPt) (k : ℕ) (c : ℂ), (sg3DirD v)^[k] (fun _ : G1ModPt => c) = fun _ => if k = 0 then c else 0 := by
              intro v k; induction k with
              | zero => intro c; rfl
              | succ k ih => intro c; rw [Function.iterate_succ_apply', ih c]; funext x; simp [sg3DirD]
            rw [hD_c (sg3DirQ 0) (β 0), hD_c (sg3DirQ 1) (β 1)]
            have hnot : ¬ (β 0 = 0 ∧ β 1 = 0) := fun ⟨h0, h1⟩ =>
              hβ (by ext i; rcases sg3Fin2_cases i with rfl | rfl <;> assumption)
            by_cases h0 : β 0 = 0 <;> by_cases h1 : β 1 = 0
            · exact False.elim (hnot ⟨h0, h1⟩)
            · simp [h1]
            · simp [h0, h1]
            · simp [h1]
        have hW0 : ∀ k : ℕ, g1WeylZ^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih]; funext x; simp [g1WeylZ, g1ModDt]
        simp only [hQ0, mul_zero, hW0]
      have hTC01 : g1SymTaylorCoeff 0 C 0 1 ![0, 0] ![0, 0] = 0 := by
        unfold g1SymTaylorCoeff f1ZPiece C f1OfDrop Cdrop
        simp only [Nat.cast_zero, sub_zero, le_refl, ↓reduceIte, Int.toNat_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one, Function.iterate_zero, Function.iterate_one, id_eq]
        have h0 : f1DY 0 (fun _ : F1PhasePt => (1 : ℂ)) (![0, 0, 0], ![1, 0, 0]) = 0 := by simp [f1DY]
        rw [h0, mul_zero]
      have hTC10 : g1SymTaylorCoeff 0 C 1 0 ![0, 0] ![0, 0] = 1 := by
        unfold g1SymTaylorCoeff f1ZPiece C f1OfDrop Cdrop
        simp only [Nat.cast_one, zero_sub, show (-1 : ℤ) ≤ 0 by omega, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero, id_eq,
          Nat.factorial_zero, mul_one, inv_one, one_mul]
        norm_num
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        show (2 : ℕ) - 1 = 1 from rfl, show (1 : ℕ) - 1 = 0 from rfl,
        hGen_zero 1 _ _ _ (Or.inl one_ne_zero),
        hGen_zero 0 _ _ ![0, 1] (Or.inr (by decide)),
        hGen_zero 0 _ _ ![1, 0] (Or.inr (by decide)),
        hTC01, hTC10, mul_zero, zero_mul, add_zero, zero_add]
      simp [g1ModIterQ, g1ModPiece, g1ModGen]
    unfold τij τjk τik g1ModSmul
    rw [hAct1]
    have h0 : g1ModGen 1 ![0, 0] 1 = 0 := by simp [g1ModGen]
    rw [h0]; norm_num
  refine ⟨C, id, φjk, id, τij, τjk, τik, hCA, hCunit, hCstarC, hCCstar, hφjk_eq,
    hSemi_smul 2, hSemi_jk, hSemi_smul 6, hTriple, ?_, ?_, hNotId, hDrop1⟩
  · -- Generator triple eq
    intro r qt hqt
    have hLHS := hG1_U.2.2.2.2.2.2.2.1 0 0 0 (g1FormToSym 0 (τjk g1ModGen)) (g1FormToSym 0 (τij g1ModGen))
      g1ModGen hbjkA hbijA hGenU r qt hqt
    have hRHS := hG1_U.2.2.2.2.2.2.2.1 0 0 0 C (g1FormToSym 0 (τik g1ModGen))
      g1ModGen hCA hbikA hGenU r qt hqt
    rw [zero_add] at hLHS hRHS
    have hSM := (hSemi_smul 2).2.2.2.2 0 0 (g1FormToSym 0 (τjk g1ModGen)) g1ModGen hbjkA hGenU r qt hqt
    have hSM1 := (hSemi_smul 2).1 _ _ hbjkEq r qt hqt
    dsimp only [id_eq] at hSM hSM1 ⊢
    rw [hLHS, hRHS,
        hG1_U.2.1 0 _ _ _ _ (fun _ _ _ => rfl) hbijEq r qt hqt,
        hG1_U.2.1 0 _ _ _ _ (fun _ _ _ => rfl) hbikEq r qt hqt,
        ← hSM, hSM1]
    exact hTriple 0 g1ModGen hGenU r qt hqt
  · intro f hf qt hqt
    rw [hTriple 0 f hf 0 qt hqt]
    unfold g3ActDeg0; rw [sg3Act_deg0_r0]
    have h1 : C 0 ![0, qt.1 0, qt.1 1] ![1, 0, 0] = 1 :=
      hCunit.2 _ (sg3Embed_mem_tube zero_lt_one zero_lt_one trivial)
    rw [h1, one_mul]

private lemma sg3Part4f
    (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1)
    (hG2b : T_g_2b_inter_engine_v1) (hG2 : T_g_2_tangent_transport_v1) :
    ∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ)
      (V_k0 V_k : Set G1Q) (rZ_k0 rTheta_k0 rZ_k rTheta_k : ℝ)
      (V_j2 V_j3 V_j4 V_jB : Set G1Q) (rZ_j rTheta_j : ℝ)
      (V_i0 V_i1 V_i2 V_i3 V_i4 V_i5 V_i6 V_iB : Set G1Q) (rZ_iIn rTheta_iIn rZ_i rTheta_i : ℝ)
      (B_ij B_jk B_ik : E_μ → ℂ → F1ZSym)
      (χ_ij χInv_ij χ_jk χInv_jk χ_ik χInv_ik : E_μ → ℂ → G1Q → G1Q)
      (lam_ij J_ij lam_jk J_jk lam_ik J_ik : E_μ → ℂ → G1Q → ℂ)
      (φ_ij φ_jk φ_ik : E_μ → ℂ → F1ZSym → F1ZSym)
      (E_ij E_jk E_ik EInv_ik : E_μ → ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (φ0Inv_ik : E_μ → F1ZSym → F1ZSym) (φBInv_ik : E_μ → ℂ → F1ZSym → F1ZSym)
      (τ0_ij τ0_jk τ0_ik τ0Inv_ik : E_μ → G1ModForm → G1ModForm)
      (C_ijk : E_μ → ℂ → F1ZSym)
      (pt₀ pt_jk : E_μ → ℂ → G1ModPt) (q_j : E_μ → ℂ → G1Q)
      (s_ij s_jk s_ik : E_μ → ℂ → G1Q → ℂ),
      IsOpen S_μ → Convex ℝ D_a →
      IsOpen V_k0 → IsPreconnected V_k0 → V_k0.Nonempty → IsOpen V_k → V_k0 ⊆ V_k →
      0 < rZ_k0 → 0 < rTheta_k0 → rZ_k0 ≤ rZ_k → rTheta_k0 ≤ rTheta_k →
      0 < rZ_j → 0 < rTheta_j →
      0 < rZ_iIn → 0 < rTheta_iIn → rZ_iIn ≤ rZ_i → rTheta_iIn ≤ rTheta_i →
      let U_k0 := g1Tube V_k0 rZ_k0 rTheta_k0
      let U_k := g1Tube V_k rZ_k rTheta_k
      let U_j3 := g1Tube V_j3 rZ_j rTheta_j
      let U_i5 := g1Tube V_i5 rZ_i rTheta_i
      let W_k0 := g1ConeDom V_k0
      let W_k := g1ConeDom V_k
      let W_j3 := g1ConeDom V_j3
      let W_i0 := g1ConeDom V_i0
      let W_i5 := g1ConeDom V_i5
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        g2IsTangentSkewOp (g1Tube V_iB rZ_i rTheta_i) (B_ij μ a) ∧
        g2IsTangentSkewOp (g1Tube V_jB rZ_j rTheta_j) (B_jk μ a) ∧
        g2IsTangentSkewOp (g1Tube V_iB rZ_i rTheta_i) (B_ik μ a)) →
      (∀ l : ℕ,
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_ij p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_iB rZ_i rTheta_i) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_jk p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_jB rZ_j rTheta_j) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_ik p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_iB rZ_i rTheta_i)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ), IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a →
        (∀ K_U, IsCompact K_U → K_U ⊆ g1Tube V_iB rZ_i rTheta_i →
          (∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_ij p.1 p.2)) M A) ∧
          (∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_ik p.1 p.2)) M A)) ∧
        (∀ K_U, IsCompact K_U → K_U ⊆ g1Tube V_jB rZ_j rTheta_j →
          ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_jk p.1 p.2)) M A)) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_i4 V_i5 V_i6 V_iB (B_ij μ) (χ_ij μ) (χInv_ij μ) (lam_ij μ) (J_ij μ) ∧
        g2IsTangentConeFlow D_a V_j2 V_j3 V_j4 V_jB (B_jk μ) (χ_jk μ) (χInv_jk μ) (lam_jk μ) (J_jk μ) ∧
        g2IsTangentConeFlow D_a V_i0 V_i1 V_i2 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i1 V_i2 V_i3 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i2 V_i3 V_i4 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i3 V_i4 V_i5 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i4 V_i5 V_i6 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ)) →
      (∀ i : Fin 2,
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_ij p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_ij p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_jk p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_jk p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_ik p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_ik p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB)) →
      (AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_ij p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_ij p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_jk p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_jk p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_ik p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_ik p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB)) →
      (∀ μ ∈ S_μ,
        SG3Semi U_j3 W_j3 (g1ConeDom V_i6) (φ_ij μ 0) (τ0_ij μ) ∧
        SG3Semi U_k W_k (g1ConeDom V_j4) (φ_jk μ 0) (τ0_jk μ) ∧
        SG3Semi U_k W_k (g1ConeDom V_i6) (φ_ik μ 0) (τ0_ik μ) ∧
        (∀ f g, g1ModEqOn W_k0 f g → g1ModEqOn (g1ConeDom V_i1) (τ0_ik μ f) (τ0_ik μ g)) ∧
        SG3Semi (g1Tube V_i2 rZ_iIn rTheta_iIn) (g1ConeDom V_i2) W_k0 (φ0Inv_ik μ) (τ0Inv_ik μ) ∧
        (∀ d f, g1ModIsAnalytic d W_k f → g1ModEqOn W_k0 (τ0Inv_ik μ (τ0_ik μ f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_i4) g → g1ModEqOn (g1ConeDom V_i1) (τ0_ik μ (τ0Inv_ik μ g)) g)) →
      (∀ μ ∈ S_μ,
        (∀ mOp P, f1ZIsAnalytic mOp U_j3 P →
          f1ZIsAnalytic mOp (g1Tube V_i6 rZ_i rTheta_i) (φ_ij μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_i5 (φ_ij μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_ij μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_i5)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_i5,
            deriv (fun u => φ_ij μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_ij μ a) (φ_ij μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ mOp P, f1ZIsAnalytic mOp U_k P →
          f1ZIsAnalytic mOp (g1Tube V_j4 rZ_j rTheta_j) (φ_jk μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_j3 (φ_jk μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_jk μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_j3)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_j3,
            deriv (fun u => φ_jk μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_jk μ a) (φ_jk μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ mOp P, f1ZIsAnalytic mOp U_k P →
          f1ZIsAnalytic mOp (g1Tube V_i6 rZ_i rTheta_i) (φ_ik μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_i5 (φ_ik μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_ik μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_i5)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_i5,
            deriv (fun u => φ_ik μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_ik μ a) (φ_ik μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ a ∈ D_a, ∀ mOp Q, f1ZIsAnalytic mOp U_i5 Q →
          f1ZIsAnalytic mOp (g1Tube V_i4 rZ_iIn rTheta_iIn) (φBInv_ik μ a Q) ∧
          ∃ ψ : ℂ → F1ZSym,
            (∀ u ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ u)) ∧
            (∀ l : ℕ, AnalyticOnNhd ℂ
              (fun p : ℂ × F1PhasePt => ψ p.1 (mOp - (l : ℤ)) p.2.1 p.2.2)
              (D_a ×ˢ g1Tube V_i3 rZ_iIn rTheta_iIn)) ∧
            f1ZEqOn (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ 0) (φBInv_ik μ a Q) ∧
            f1ZEqOn (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ a) Q ∧
            (∀ u ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_i3 rZ_iIn rTheta_iIn,
              deriv (fun w => ψ w (mOp - (l : ℤ)) pt.1 pt.2) u =
                f1ZComm 1 mOp (B_ik μ u) (ψ u) (mOp - (l : ℤ)) pt.1 pt.2))) →
      let φInv_ik : E_μ → ℂ → F1ZSym → F1ZSym := fun μ a Q => φ0Inv_ik μ (φBInv_ik μ a Q)
      let τRaw_ij : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_ij μ) (χ_ij μ) (χInv_ij μ) (lam_ij μ) (J_ij μ) (τ0_ij μ f) a
      let τRaw_jk : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_jk μ) (χ_jk μ) (χInv_jk μ) (lam_jk μ) (J_jk μ) (τ0_jk μ f) a
      let τRaw_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) (τ0_ik μ f) a
      let τRawInv_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => τ0Inv_ik μ (g2TangentEvolInv (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) a g)
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        pt₀ μ a ∈ W_i0 ∧ pt_jk μ a ∈ W_j3 ∧ q_j μ a ∈ V_j3 ∧
        f1IsLocalOpMap U_j3 U_i5 (φ_ij μ a) (E_ij μ a) ∧
        f1IsLocalOpMap U_k U_j3 (φ_jk μ a) (E_jk μ a) ∧
        f1IsLocalOpMap U_k U_i5 (φ_ik μ a) (E_ik μ a) ∧
        f1IsLocalOpMap U_i5 U_k0 (φInv_ik μ a) (EInv_ik μ a) ∧
        (∀ m P, f1ZIsAnalytic m U_k P → f1ZEqOn U_k0 (φInv_ik μ a (φ_ik μ a P)) P) ∧
        f1ZIsAnalytic 0 U_i5 (C_ijk μ a) ∧
        f1FirstUnitClass U_i5 (C_ijk μ a) ∧
        f1ZEqOn U_i5 (f1ZProd 0 0 (f1ZAdjoint 0 (C_ijk μ a)) (C_ijk μ a)) f1ZOne ∧
        f1ZEqOn U_i5 (f1ZProd 0 0 (C_ijk μ a) (f1ZAdjoint 0 (C_ijk μ a))) f1ZOne ∧
        (∀ m P, f1ZIsAnalytic m U_k P →
          f1ZEqOn U_i5 (φ_ij μ a (φ_jk μ a P))
            (f1ZProd m 0 (f1ZProd 0 m (C_ijk μ a) (φ_ik μ a P)) (f1ZAdjoint 0 (C_ijk μ a)))) ∧
        (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j3 g →
          E_ij μ a g (![0, (pt₀ μ a).1 0, (pt₀ μ a).1 1], ![1, 0, 0]) =
            g (![0, (q_j μ a) 0, (q_j μ a) 1], ![1, 0, 0])) ∧
        g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a) ≠ 0 ∧
        g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a) ≠ 0 ∧
        g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a) ≠ 0 ∧
        τRaw_jk μ a g1ModGen 0 (q_j μ a) 1 * s_jk μ a (pt_jk μ a).1 =
          g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a) * s_jk μ a (q_j μ a) ∧
        s_ij μ a (pt₀ μ a).1 ≠ 0 ∧ s_jk μ a (q_j μ a) ≠ 0 ∧
        s_ij μ a (pt₀ μ a).1 * s_jk μ a (q_j μ a) = s_ik μ a (pt₀ μ a).1) →
      let τNorm_ij : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_ij μ a (pt₀ μ a).1)
          (g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a)) (τRaw_ij μ a)
      let τNorm_jk : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_jk μ a (pt_jk μ a).1)
          (g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a)) (τRaw_jk μ a)
      let τNorm_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_ik μ a (pt₀ μ a).1)
          (g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a)) (τRaw_ik μ a)
      let τNormInv_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a))
          (s_ik μ a (pt₀ μ a).1) (τRawInv_ik μ a)
      ∀ μ ∈ S_μ, ∀ a ∈ D_a,
        SG3Semi U_j3 W_j3 W_i5 (φ_ij μ a) (τNorm_ij μ a) ∧
        SG3Semi U_k W_k W_j3 (φ_jk μ a) (τNorm_jk μ a) ∧
        SG3Semi U_k W_k W_i5 (φ_ik μ a) (τNorm_ik μ a) ∧
        SG3Semi U_i5 W_i5 W_k0 (φInv_ik μ a) (τNormInv_ik μ a) ∧
        g3SatisfiesTripleEq W_k W_i0 (C_ijk μ a) (τNorm_ij μ a) (τNorm_jk μ a) (τNorm_ik μ a) ∧
        g3SatisfiesGenTripleEq W_i0 (φ_ij μ a) (C_ijk μ a)
          (g1FormToSym 0 (τNorm_ij μ a g1ModGen))
          (g1FormToSym 0 (τNorm_jk μ a g1ModGen))
          (g1FormToSym 0 (τNorm_ik μ a g1ModGen)) ∧
        (∀ f, g3InOrderZeroLattice W_k f →
          g3InOrderZeroLattice W_i5 (τNorm_ij μ a (τNorm_jk μ a f)) ∧
          g3InOrderZeroLattice W_i5 (τNorm_ik μ a f) ∧
          g3Gr0EqOn W_i0 (g3ActDeg0 (C_ijk μ a) (τNorm_ik μ a f)) (τNorm_ik μ a f) ∧
          g3Gr0EqOn W_i0 (τNorm_ij μ a (τNorm_jk μ a f)) (τNorm_ik μ a f)) := by
  intro E_μ _ _ _ S_μ D_a V_k0 V_k rZ_k0 rTheta_k0 rZ_k rTheta_k
    V_j2 V_j3 V_j4 V_jB rZ_j rTheta_j V_i0 V_i1 V_i2 V_i3 V_i4 V_i5 V_i6 V_iB rZ_iIn rTheta_iIn rZ_i rTheta_i
    B_ij B_jk B_ik χ_ij χInv_ij χ_jk χInv_jk χ_ik χInv_ik lam_ij J_ij lam_jk J_jk lam_ik J_ik
    φ_ij φ_jk φ_ik E_ij E_jk E_ik EInv_ik φ0Inv_ik φBInv_ik τ0_ij τ0_jk τ0_ik τ0Inv_ik C_ijk
    pt₀ pt_jk q_j s_ij s_jk s_ik
    hS hDaConv hVk0 hVk0_conn hVk0_ne hVk hVk0k hrZk0 hrTk0 hrZk_le hrTk_le hrZj hrTj
    hrZiIn hrTiIn hrZiIn_le hrTiIn_le
    U_k0 U_k U_j3 U_i5 W_k0 W_k W_j3 W_i0 W_i5
    hB_skew hBA hB_gev hFlowAll hχA hlamJA hτ0All hφODEAll
    φInv_ik τRaw_ij τRaw_jk τRaw_ik τRawInv_ik hCohAll τNorm_ij τNorm_jk τNorm_ik τNormInv_ik
    μ hμ a ha
  have hrZi : 0 < rZ_i := lt_of_lt_of_le hrZiIn hrZiIn_le
  have hrTi : 0 < rTheta_i := lt_of_lt_of_le hrTiIn hrTiIn_le
  -- Build forward semilinearity for τRaw_ij and τRaw_jk via T_g_2, and two-sided package for ik via sg3Part3a!
  have hT2_ij := hG2.2.2.1 E_μ S_μ D_a V_i4 V_i5 V_i6 V_iB rZ_i rTheta_i B_ij χ_ij χInv_ij lam_ij J_ij
    hS hDaConv hrZi hrTi (fun μ' hμ' a' ha' => (hB_skew μ' hμ' a' ha').1)
    (fun l => (hBA l).1) (fun Kμ Ka KU h1 h2 h3 h4 h5 h6 => ((hB_gev Kμ Ka h1 h2 h3 h4).1 KU h5 h6).1)
    (fun μ' hμ' => (hFlowAll μ' hμ').1) (fun i => (hχA i).1) (fun i => (hχA i).2.1) hlamJA.1 hlamJA.2.1
  have hT2_jk := hG2.2.2.1 E_μ S_μ D_a V_j2 V_j3 V_j4 V_jB rZ_j rTheta_j B_jk χ_jk χInv_jk lam_jk J_jk
    hS hDaConv hrZj hrTj (fun μ' hμ' a' ha' => (hB_skew μ' hμ' a' ha').2.1)
    (fun l => (hBA l).2.1) (fun Kμ Ka KU h1 h2 h3 h4 h5 h6 => (hB_gev Kμ Ka h1 h2 h3 h4).2 KU h5 h6)
    (fun μ' hμ' => (hFlowAll μ' hμ').2.1) (fun i => (hχA i).2.2.1) (fun i => (hχA i).2.2.2.1) hlamJA.2.2.1 hlamJA.2.2.2.1
  have h3a_ik := sg3Part3a hG1 hG2b hG2 E_μ S_μ D_a V_k0 V_k rZ_k0 rTheta_k0 rZ_k rTheta_k
    V_i0 V_i1 V_i2 V_i3 V_i4 V_i5 V_i6 V_iB rZ_iIn rTheta_iIn rZ_i rTheta_i
    B_ik χ_ik χInv_ik lam_ik J_ik φ_ik φ0Inv_ik φBInv_ik τ0_ik τ0Inv_ik
    hS hDaConv hVk0 hVk hVk0k hrZk0 hrTk0 hrZk_le hrTk_le hrZiIn hrTiIn hrZiIn_le hrTiIn_le
    (fun μ' hμ' a' ha' => (hB_skew μ' hμ' a' ha').2.2) (fun l => (hBA l).2.2)
    (fun Kμ Ka KU h1 h2 h3 h4 h5 h6 => ((hB_gev Kμ Ka h1 h2 h3 h4).1 KU h5 h6).2)
    (fun μ' hμ' => (hFlowAll μ' hμ').2.2)
    (fun i => (hχA i).2.2.2.2.1) (fun i => (hχA i).2.2.2.2.2) hlamJA.2.2.2.2.1 hlamJA.2.2.2.2.2
    (fun μ' hμ' => ⟨(hτ0All μ' hμ').2.2.1, (hτ0All μ' hμ').2.2.2.1⟩)
    (fun μ' hμ' => ⟨(hτ0All μ' hμ').2.2.2.2.1, (hτ0All μ' hμ').2.2.2.2.2.1, (hτ0All μ' hμ').2.2.2.2.2.2⟩)
    (fun μ' hμ' => (hφODEAll μ' hμ').2.2.1) (fun μ' hμ' => (hφODEAll μ' hμ').2.2.2)
  obtain ⟨_, _, _, _, hVi5, hVi6, _, _, _, _, _, _, _, _, _, hVi5_map, _, _, _, _⟩ := (hFlowAll μ hμ).1
  obtain ⟨_, _, _, _, hVj3, hVj4, _, _, _, _, _, _, _, _, _, hVj3_map, _, _, _, _⟩ := (hFlowAll μ hμ).2.1
  obtain ⟨_, _, _, hVi0, _, _, _, hVi01, hVi12, _, _, _, _, _, _, _, _, _, _, _⟩ := (hFlowAll μ hμ).2.2.1
  obtain ⟨_, _, _, _, _, _, _, hVi23, hVi34, _, _, _, _, _, _, _, _, _, _, _⟩ := (hFlowAll μ hμ).2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, hVi45, _, _, _, _, _, _, _, _, _, _, _⟩ := (hFlowAll μ hμ).2.2.2.2.2.1
  have hVi05 : V_i0 ⊆ V_i5 := hVi01.trans (hVi12.trans (hVi23.trans (hVi34.trans hVi45)))
  -- Helper building SG3Semi for forward g2TangentEvol ∘ τ0
  have hSemiRaw_ij : SG3Semi U_j3 W_j3 W_i5 (φ_ij μ a) (τRaw_ij μ a) := by
    have hτ0 := (hτ0All μ hμ).1
    refine ⟨fun f g hfg r qt hqt =>
        hT2_ij.2.2.2.2.2.2 μ hμ a ha V_i6 _ _ hVi6 Set.Subset.rfl (hτ0.1 f g hfg) qt hqt (hVi5_map a ha qt.1 hqt.1).1 r,
      fun d f hf => ((hT2_ij.1 μ hμ d _ (hτ0.2.1 d f hf)).2.1 a ha).1,
      fun d f g hf hg r qt hqt =>
        (hT2_ij.2.2.2.2.2.2 μ hμ a ha V_i6 _ _ hVi6 Set.Subset.rfl (hτ0.2.2.1 d f g hf hg) qt hqt (hVi5_map a ha qt.1 hqt.1).1 r).trans
          ((hT2_ij.2.1 μ hμ a ha d 1 _ _ (hτ0.2.1 d f hf) (hτ0.2.1 d g hg)).1 r qt hqt),
      fun d c f hf r qt hqt =>
        (hT2_ij.2.2.2.2.2.2 μ hμ a ha V_i6 _ _ hVi6 Set.Subset.rfl (hτ0.2.2.2.1 d c f hf) qt hqt (hVi5_map a ha qt.1 hqt.1).1 r).trans
          ((hT2_ij.2.1 μ hμ a ha d c _ _ (hτ0.2.1 d f hf) (hτ0.2.1 d f hf)).2 r qt hqt),
      fun mOp d P f hP hf r qt hqt => by
        obtain ⟨hφ0, hφa, hφJ, hφD⟩ := (hφODEAll μ hμ).1 mOp P hP
        exact (hT2_ij.2.2.2.2.2.2 μ hμ a ha V_i6 _ _ hVi6 Set.Subset.rfl (hτ0.2.2.2.2 mOp d P f hP hf) qt hqt (hVi5_map a ha qt.1 hqt.1).1 r).trans
          (hT2_ij.2.2.2.2.2.1 μ hμ mOp d _ (fun u _ => φ_ij μ u P) _ hφ0 (hτ0.2.1 d f hf) hφa hφJ (fun _ _ _ => rfl) hφD a ha r qt hqt)⟩
  have hSemiRaw_jk : SG3Semi U_k W_k W_j3 (φ_jk μ a) (τRaw_jk μ a) := by
    have hτ0 := (hτ0All μ hμ).2.1
    refine ⟨fun f g hfg r qt hqt =>
        hT2_jk.2.2.2.2.2.2 μ hμ a ha V_j4 _ _ hVj4 Set.Subset.rfl (hτ0.1 f g hfg) qt hqt (hVj3_map a ha qt.1 hqt.1).1 r,
      fun d f hf => ((hT2_jk.1 μ hμ d _ (hτ0.2.1 d f hf)).2.1 a ha).1,
      fun d f g hf hg r qt hqt =>
        (hT2_jk.2.2.2.2.2.2 μ hμ a ha V_j4 _ _ hVj4 Set.Subset.rfl (hτ0.2.2.1 d f g hf hg) qt hqt (hVj3_map a ha qt.1 hqt.1).1 r).trans
          ((hT2_jk.2.1 μ hμ a ha d 1 _ _ (hτ0.2.1 d f hf) (hτ0.2.1 d g hg)).1 r qt hqt),
      fun d c f hf r qt hqt =>
        (hT2_jk.2.2.2.2.2.2 μ hμ a ha V_j4 _ _ hVj4 Set.Subset.rfl (hτ0.2.2.2.1 d c f hf) qt hqt (hVj3_map a ha qt.1 hqt.1).1 r).trans
          ((hT2_jk.2.1 μ hμ a ha d c _ _ (hτ0.2.1 d f hf) (hτ0.2.1 d f hf)).2 r qt hqt),
      fun mOp d P f hP hf r qt hqt => by
        obtain ⟨hφ0, hφa, hφJ, hφD⟩ := (hφODEAll μ hμ).2.1 mOp P hP
        exact (hT2_jk.2.2.2.2.2.2 μ hμ a ha V_j4 _ _ hVj4 Set.Subset.rfl (hτ0.2.2.2.2 mOp d P f hP hf) qt hqt (hVj3_map a ha qt.1 hqt.1).1 r).trans
          (hT2_jk.2.2.2.2.2.1 μ hμ mOp d _ (fun u _ => φ_jk μ u P) _ hφ0 (hτ0.2.1 d f hf) hφa hφJ (fun _ _ _ => rfl) hφD a ha r qt hqt)⟩
  obtain ⟨hSemiRaw_ik, hRawLoc_ik, hSemiRawInv_ik⟩ := h3a_ik.1 μ hμ a ha
  obtain ⟨_hRawInvL_ik, hRawInvR_ik⟩ := h3a_ik.2.1 μ hμ a ha
  obtain ⟨hpt0, _hptjk, hqj, hφij, hφjk, hφik, hφInv_ik, hφik_inv, hCA, hCunit, hCstarC, hCCstar,
    hCoh, hEij, he_ij, he_jk, he_ik, hRatio_jk, hsij, hsjk, hsprod⟩ := hCohAll μ hμ a ha
  have hSemiN_ij : SG3Semi U_j3 W_j3 W_i5 (φ_ij μ a) (τNorm_ij μ a) :=
    sg3SmulSemi hVi5 _ _ _ hSemiRaw_ij
  have hSemiN_jk : SG3Semi U_k W_k W_j3 (φ_jk μ a) (τNorm_jk μ a) :=
    sg3SmulSemi hVj3 _ _ _ hSemiRaw_jk
  have hSemiN_ik : SG3Semi U_k W_k W_i5 (φ_ik μ a) (τNorm_ik μ a) :=
    sg3SmulSemi hVi5 _ _ _ hSemiRaw_ik
  have hSemiNInv_ik : SG3Semi U_i5 W_i5 W_k0 (φInv_ik μ a) (τNormInv_ik μ a) :=
    sg3SmulSemi hVk0 _ _ _ hSemiRawInv_ik
  have hNLoc_ik : ∀ f g, g1ModEqOn W_k0 f g → g1ModEqOn W_i0 (τNorm_ik μ a f) (τNorm_ik μ a g) :=
    fun f g hfg r qt hqt => by
      have htmp := hRawLoc_ik f g hfg r qt hqt
      dsimp only at htmp
      change (s_ik μ a (pt₀ μ a).1 / g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a)) *
          g2TangentEvol (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) (τ0_ik μ f) a r qt.1 qt.2 =
        (s_ik μ a (pt₀ μ a).1 / g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a)) *
          g2TangentEvol (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) (τ0_ik μ g) a r qt.1 qt.2
      rw [htmp]
  have hsik : s_ik μ a (pt₀ μ a).1 ≠ 0 := by rw [← hsprod]; exact mul_ne_zero hsij hsjk
  have hNInvR_ik : ∀ d f, g1ModIsAnalytic d W_i5 f → g1ModEqOn W_i0 (τNorm_ik μ a (τNormInv_ik μ a f)) f := by
    intro d f hf r qt hqt
    let α_ik : ℂ := g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a) / s_ik μ a (pt₀ μ a).1
    have h1 : g1ModEqOn W_k0 (g1ModSmul α_ik (τRawInv_ik μ a f)) (τRawInv_ik μ a (g1ModSmul α_ik f)) :=
      fun r' qt' hqt' => (hSemiRawInv_ik.2.2.2.1 d α_ik f hf r' qt' hqt').symm
    have h2 := hRawLoc_ik _ _ h1 r qt hqt
    have h3 := hRawInvR_ik d (g1ModSmul α_ik f) (sg3SmulAnalytic α_ik hf) r qt hqt
    dsimp only [τRawInv_ik] at h2
    dsimp only at h3
    change (s_ik μ a (pt₀ μ a).1 / g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a)) *
        g2TangentEvol (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ)
          (τ0_ik μ (g1ModSmul α_ik (τ0Inv_ik μ (g2TangentEvolInv (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) a f))))
          a r qt.1 qt.2 = f r qt.1 qt.2
    rw [h2, h3]; unfold g1ModSmul; dsimp only [α_ik]; field_simp [he_ik, hsik]
  have hLij : g3LeadingCoeff (τNorm_ij μ a) (pt₀ μ a) = s_ij μ a (pt₀ μ a).1 := by
    change (s_ij μ a (pt₀ μ a).1 / g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a)) *
      g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a) = s_ij μ a (pt₀ μ a).1
    exact div_mul_cancel₀ _ he_ij
  have hLjk : g3LeadingCoeff (τNorm_jk μ a) (q_j μ a, 1) = s_jk μ a (q_j μ a) := by
    change (s_jk μ a (pt_jk μ a).1 / g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a)) *
      τRaw_jk μ a g1ModGen 0 (q_j μ a) 1 = s_jk μ a (q_j μ a)
    rw [div_mul_eq_mul_div, mul_comm (s_jk μ a (pt_jk μ a).1), hRatio_jk, mul_div_cancel_left₀ _ he_jk]
  have hLik : g3LeadingCoeff (τNorm_ik μ a) (pt₀ μ a) = s_ik μ a (pt₀ μ a).1 := by
    change (s_ik μ a (pt₀ μ a).1 / g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a)) *
      g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a) = s_ik μ a (pt₀ μ a).1
    exact div_mul_cancel₀ _ he_ik
  have hTri := sg3Part4a hF1 hG1 V_i0 V_i5 V_j3 V_k0 V_k
    rZ_i rTheta_i rZ_i rTheta_i rZ_j rTheta_j rZ_k0 rTheta_k0 rZ_k rTheta_k
    (φ_ij μ a) (φ_jk μ a) (φ_ik μ a) (φInv_ik μ a) (E_ij μ a) (E_jk μ a) (E_ik μ a) (EInv_ik μ a)
    (C_ijk μ a) (τNorm_ij μ a) (τNorm_jk μ a) (τNorm_ik μ a) (τNormInv_ik μ a)
    (pt₀ μ a) (q_j μ a) (s_ij μ a (pt₀ μ a).1) (s_jk μ a (q_j μ a)) (s_ik μ a (pt₀ μ a).1)
    hVi0 hVi5 hVi05 hVj3 hVk0 hVk0_conn hVk0_ne hVk hVk0k
    hrZi hrTi le_rfl le_rfl hrZj hrTj hrZk0 hrTk0 hrZk_le hrTk_le hpt0 hqj
    hφij hφjk hφik hφInv_ik hφik_inv hCA hCunit hCstarC hCCstar hCoh
    hSemiN_ij hSemiN_jk hSemiN_ik hNLoc_ik hSemiNInv_ik hNInvR_ik
    hEij hsij hsjk hsprod hLij hLjk hLik
  exact ⟨hSemiN_ij, hSemiN_jk, hSemiN_ik, hSemiNInv_ik, hTri.1, hTri.2.1, hTri.2.2⟩

private lemma sg3Part4
    (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1)
    (hG2b : T_g_2b_inter_engine_v1) (hG2 : T_g_2_tangent_transport_v1) :
    (∀ (V_i0 V_i V_j V_k0 V_k : Set G1Q)
      (rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j rTheta_j rZ_k0 rTheta_k0 rZ_k rTheta_k : ℝ)
      (φij φjk φik φikInv : F1ZSym → F1ZSym)
      (Eij Ejk Eik EikInv : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Cijk : F1ZSym)
      (τij τjk τik τikInv : G1ModForm → G1ModForm)
      (pt₀ : G1ModPt) (q_j : G1Q) (s_ij s_jk s_ik : ℂ),
      IsOpen V_i0 → IsOpen V_i → V_i0 ⊆ V_i →
      IsOpen V_j →
      IsOpen V_k0 → IsPreconnected V_k0 → V_k0.Nonempty → IsOpen V_k → V_k0 ⊆ V_k →
      0 < rZ_i0 → 0 < rTheta_i0 → rZ_i0 ≤ rZ_i → rTheta_i0 ≤ rTheta_i →
      0 < rZ_j → 0 < rTheta_j →
      0 < rZ_k0 → 0 < rTheta_k0 → rZ_k0 ≤ rZ_k → rTheta_k0 ≤ rTheta_k →
      pt₀ ∈ g1ConeDom V_i0 → q_j ∈ V_j →
      let U_i := g1Tube V_i rZ_i rTheta_i
      let U_j := g1Tube V_j rZ_j rTheta_j
      let U_k0 := g1Tube V_k0 rZ_k0 rTheta_k0
      let U_k := g1Tube V_k rZ_k rTheta_k
      let W_i0 := g1ConeDom V_i0
      let W_i := g1ConeDom V_i
      let W_j := g1ConeDom V_j
      let W_k0 := g1ConeDom V_k0
      let W_k := g1ConeDom V_k
      f1IsLocalOpMap U_j U_i φij Eij →
      f1IsLocalOpMap U_k U_j φjk Ejk →
      f1IsLocalOpMap U_k U_i φik Eik →
      f1IsLocalOpMap U_i U_k0 φikInv EikInv →
      (∀ m P, f1ZIsAnalytic m U_k P → f1ZEqOn U_k0 (φikInv (φik P)) P) →
      f1ZIsAnalytic 0 U_i Cijk →
      f1FirstUnitClass U_i Cijk →
      f1ZEqOn U_i (f1ZProd 0 0 (f1ZAdjoint 0 Cijk) Cijk) f1ZOne →
      f1ZEqOn U_i (f1ZProd 0 0 Cijk (f1ZAdjoint 0 Cijk)) f1ZOne →
      (∀ m P, f1ZIsAnalytic m U_k P →
        f1ZEqOn U_i (φij (φjk P))
          (f1ZProd m 0 (f1ZProd 0 m Cijk (φik P)) (f1ZAdjoint 0 Cijk))) →
      SG3Semi U_j W_j W_i φij τij →
      SG3Semi U_k W_k W_j φjk τjk →
      SG3Semi U_k W_k W_i φik τik →
      (∀ f g, g1ModEqOn W_k0 f g → g1ModEqOn W_i0 (τik f) (τik g)) →
      SG3Semi U_i W_i W_k0 φikInv τikInv →
      (∀ d f, g1ModIsAnalytic d W_i f → g1ModEqOn W_i0 (τik (τikInv f)) f) →
      (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j g →
        Eij g (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) = g (![0, q_j 0, q_j 1], ![1, 0, 0])) →
      s_ij ≠ 0 → s_jk ≠ 0 → s_ij * s_jk = s_ik →
      g3LeadingCoeff τij pt₀ = s_ij →
      g3LeadingCoeff τjk (q_j, 1) = s_jk →
      g3LeadingCoeff τik pt₀ = s_ik →
      g3SatisfiesTripleEq W_k W_i0 Cijk τij τjk τik ∧
      g3SatisfiesGenTripleEq W_i0 φij Cijk
        (g1FormToSym 0 (τij g1ModGen))
        (g1FormToSym 0 (τjk g1ModGen))
        (g1FormToSym 0 (τik g1ModGen)) ∧
      (∀ f, g3InOrderZeroLattice W_k f →
        g3InOrderZeroLattice W_i (τij (τjk f)) ∧
        g3InOrderZeroLattice W_i (τik f) ∧
        g3Gr0EqOn W_i0 (g3ActDeg0 Cijk (τik f)) (τik f) ∧
        g3Gr0EqOn W_i0 (τij (τjk f)) (τik f))) ∧
    ((∀ (V_i0 V_i V_j1 : Set G1Q)
       (rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j1 rTheta_j1 : ℝ)
       (φij φji : F1ZSym → F1ZSym) (Eij Eji : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
       (τij τji : G1ModForm → G1ModForm)
       (pt_i : G1ModPt) (q_j : G1Q) (s_ij s_ji : ℂ),
       IsOpen V_i0 → IsPreconnected V_i0 → V_i0.Nonempty → IsOpen V_i → V_i0 ⊆ V_i →
       IsOpen V_j1 →
       0 < rZ_i0 → 0 < rTheta_i0 → rZ_i0 ≤ rZ_i → rTheta_i0 ≤ rTheta_i →
       0 < rZ_j1 → 0 < rTheta_j1 →
       pt_i ∈ g1ConeDom V_i0 → q_j ∈ V_j1 →
       let U_i0 := g1Tube V_i0 rZ_i0 rTheta_i0
       let U_i := g1Tube V_i rZ_i rTheta_i
       let U_j1 := g1Tube V_j1 rZ_j1 rTheta_j1
       let W_i0 := g1ConeDom V_i0
       let W_i := g1ConeDom V_i
       let W_j1 := g1ConeDom V_j1
       f1IsLocalOpMap U_j1 U_i0 φij Eij →
       f1IsLocalOpMap U_i U_j1 φji Eji →
       (∀ m P, f1ZIsAnalytic m U_i P → f1ZEqOn U_i0 (φij (φji P)) P) →
       SG3Semi U_j1 W_j1 W_i0 φij τij →
       SG3Semi U_i W_i W_j1 φji τji →
       (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j1 g →
         Eij g (![0, pt_i.1 0, pt_i.1 1], ![1, 0, 0]) = g (![0, q_j 0, q_j 1], ![1, 0, 0])) →
       s_ij ≠ 0 → s_ij * s_ji = 1 →
       g3LeadingCoeff τij pt_i = s_ij →
       g3LeadingCoeff τji (q_j, 1) = s_ji →
       ∀ d f, g1ModIsAnalytic d W_i f → g1ModEqOn W_i0 (τij (τji f)) f) ∧
     (∀ (V_j0 V_j V_i1 : Set G1Q)
       (rZ_j0 rTheta_j0 rZ_j rTheta_j rZ_i1 rTheta_i1 : ℝ)
       (φji φij : F1ZSym → F1ZSym) (Eji Eij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
       (τji τij : G1ModForm → G1ModForm)
       (pt_j : G1ModPt) (q_i : G1Q) (s_ji s_ij : ℂ),
       IsOpen V_j0 → IsPreconnected V_j0 → V_j0.Nonempty → IsOpen V_j → V_j0 ⊆ V_j →
       IsOpen V_i1 →
       0 < rZ_j0 → 0 < rTheta_j0 → rZ_j0 ≤ rZ_j → rTheta_j0 ≤ rTheta_j →
       0 < rZ_i1 → 0 < rTheta_i1 →
       pt_j ∈ g1ConeDom V_j0 → q_i ∈ V_i1 →
       let U_j0 := g1Tube V_j0 rZ_j0 rTheta_j0
       let U_j := g1Tube V_j rZ_j rTheta_j
       let U_i1 := g1Tube V_i1 rZ_i1 rTheta_i1
       let W_j0 := g1ConeDom V_j0
       let W_j := g1ConeDom V_j
       let W_i1 := g1ConeDom V_i1
       f1IsLocalOpMap U_i1 U_j0 φji Eji →
       f1IsLocalOpMap U_j U_i1 φij Eij →
       (∀ m P, f1ZIsAnalytic m U_j P → f1ZEqOn U_j0 (φji (φij P)) P) →
       SG3Semi U_i1 W_i1 W_j0 φji τji →
       SG3Semi U_j W_j W_i1 φij τij →
       (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_i1 g →
         Eji g (![0, pt_j.1 0, pt_j.1 1], ![1, 0, 0]) = g (![0, q_i 0, q_i 1], ![1, 0, 0])) →
       s_ji ≠ 0 → s_ji * s_ij = 1 →
       g3LeadingCoeff τji pt_j = s_ji →
       g3LeadingCoeff τij (q_i, 1) = s_ij →
       ∀ d f, g1ModIsAnalytic d W_j f → g1ModEqOn W_j0 (τji (τij f)) f)) ∧
    (∀ (N : ℕ) (E_S : Type) (K_S : Set E_S) (K : Fin N → Set G1ModPt)
      (F : Fin N → E_S → G1ModForm),
      (∀ i : Fin N, ∃ M A : ℝ, g1ModHasUniformGevrey K_S (K i) (F i) M A) →
      ∃ M A : ℝ, ∀ i : Fin N, g1ModHasUniformGevrey K_S (K i) (F i) M A) ∧
    (∃ C : F1ZSym,
      f1ZIsAnalytic 0 (g1Tube Set.univ 1 1) C ∧
      f1FirstUnitClass (g1Tube Set.univ 1 1) C ∧
      g3SatisfiesGenTripleEq (g1ConeDom Set.univ) id C f1ZOne f1ZOne f1ZOne ∧
      ¬ f1ZEqOn (g1Tube Set.univ 1 1) (f1ZProd 0 0 f1ZOne f1ZOne) (f1ZProd 0 0 C f1ZOne)) ∧
    (∃ (C : F1ZSym) (φij φjk φik : F1ZSym → F1ZSym)
      (τij τjk τik : G1ModForm → G1ModForm),
      let U := g1Tube Set.univ 1 1
      let W := g1ConeDom Set.univ
      f1ZIsAnalytic 0 U C ∧
      f1FirstUnitClass U C ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne ∧
      (∀ m P, f1ZIsAnalytic m U P →
        f1ZEqOn U (φij (φjk P)) (f1ZProd m 0 (f1ZProd 0 m C (φik P)) (f1ZAdjoint 0 C))) ∧
      SG3Semi U W W φij τij ∧
      SG3Semi U W W φjk τjk ∧
      SG3Semi U W W φik τik ∧
      g3SatisfiesTripleEq W W C τij τjk τik ∧
      g3SatisfiesGenTripleEq W φij C
        (g1FormToSym 0 (τij g1ModGen))
        (g1FormToSym 0 (τjk g1ModGen))
        (g1FormToSym 0 (τik g1ModGen)) ∧
      (∀ f, g3InOrderZeroLattice W f → g3Gr0EqOn W (τij (τjk f)) (τik f)) ∧
      ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ ∧
      τij (τjk g1ModGen) 1 ![0, 0] 1 ≠ τik g1ModGen 1 ![0, 0] 1) ∧
    (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ)
      (V_k0 V_k : Set G1Q) (rZ_k0 rTheta_k0 rZ_k rTheta_k : ℝ)
      (V_j2 V_j3 V_j4 V_jB : Set G1Q) (rZ_j rTheta_j : ℝ)
      (V_i0 V_i1 V_i2 V_i3 V_i4 V_i5 V_i6 V_iB : Set G1Q) (rZ_iIn rTheta_iIn rZ_i rTheta_i : ℝ)
      (B_ij B_jk B_ik : E_μ → ℂ → F1ZSym)
      (χ_ij χInv_ij χ_jk χInv_jk χ_ik χInv_ik : E_μ → ℂ → G1Q → G1Q)
      (lam_ij J_ij lam_jk J_jk lam_ik J_ik : E_μ → ℂ → G1Q → ℂ)
      (φ_ij φ_jk φ_ik : E_μ → ℂ → F1ZSym → F1ZSym)
      (E_ij E_jk E_ik EInv_ik : E_μ → ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (φ0Inv_ik : E_μ → F1ZSym → F1ZSym) (φBInv_ik : E_μ → ℂ → F1ZSym → F1ZSym)
      (τ0_ij τ0_jk τ0_ik τ0Inv_ik : E_μ → G1ModForm → G1ModForm)
      (C_ijk : E_μ → ℂ → F1ZSym)
      (pt₀ pt_jk : E_μ → ℂ → G1ModPt) (q_j : E_μ → ℂ → G1Q)
      (s_ij s_jk s_ik : E_μ → ℂ → G1Q → ℂ),
      IsOpen S_μ → Convex ℝ D_a →
      IsOpen V_k0 → IsPreconnected V_k0 → V_k0.Nonempty → IsOpen V_k → V_k0 ⊆ V_k →
      0 < rZ_k0 → 0 < rTheta_k0 → rZ_k0 ≤ rZ_k → rTheta_k0 ≤ rTheta_k →
      0 < rZ_j → 0 < rTheta_j →
      0 < rZ_iIn → 0 < rTheta_iIn → rZ_iIn ≤ rZ_i → rTheta_iIn ≤ rTheta_i →
      let U_k0 := g1Tube V_k0 rZ_k0 rTheta_k0
      let U_k := g1Tube V_k rZ_k rTheta_k
      let U_j3 := g1Tube V_j3 rZ_j rTheta_j
      let U_i5 := g1Tube V_i5 rZ_i rTheta_i
      let W_k0 := g1ConeDom V_k0
      let W_k := g1ConeDom V_k
      let W_j3 := g1ConeDom V_j3
      let W_i0 := g1ConeDom V_i0
      let W_i5 := g1ConeDom V_i5
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        g2IsTangentSkewOp (g1Tube V_iB rZ_i rTheta_i) (B_ij μ a) ∧
        g2IsTangentSkewOp (g1Tube V_jB rZ_j rTheta_j) (B_jk μ a) ∧
        g2IsTangentSkewOp (g1Tube V_iB rZ_i rTheta_i) (B_ik μ a)) →
      (∀ l : ℕ,
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_ij p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_iB rZ_i rTheta_i) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_jk p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_jB rZ_j rTheta_j) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_ik p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_iB rZ_i rTheta_i)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ), IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a →
        (∀ K_U, IsCompact K_U → K_U ⊆ g1Tube V_iB rZ_i rTheta_i →
          (∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_ij p.1 p.2)) M A) ∧
          (∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_ik p.1 p.2)) M A)) ∧
        (∀ K_U, IsCompact K_U → K_U ⊆ g1Tube V_jB rZ_j rTheta_j →
          ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_jk p.1 p.2)) M A)) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_i4 V_i5 V_i6 V_iB (B_ij μ) (χ_ij μ) (χInv_ij μ) (lam_ij μ) (J_ij μ) ∧
        g2IsTangentConeFlow D_a V_j2 V_j3 V_j4 V_jB (B_jk μ) (χ_jk μ) (χInv_jk μ) (lam_jk μ) (J_jk μ) ∧
        g2IsTangentConeFlow D_a V_i0 V_i1 V_i2 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i1 V_i2 V_i3 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i2 V_i3 V_i4 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i3 V_i4 V_i5 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i4 V_i5 V_i6 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ)) →
      (∀ i : Fin 2,
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_ij p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_ij p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_jk p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_jk p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_ik p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_ik p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB)) →
      (AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_ij p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_ij p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_jk p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_jk p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_ik p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_ik p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB)) →
      (∀ μ ∈ S_μ,
        SG3Semi U_j3 W_j3 (g1ConeDom V_i6) (φ_ij μ 0) (τ0_ij μ) ∧
        SG3Semi U_k W_k (g1ConeDom V_j4) (φ_jk μ 0) (τ0_jk μ) ∧
        SG3Semi U_k W_k (g1ConeDom V_i6) (φ_ik μ 0) (τ0_ik μ) ∧
        (∀ f g, g1ModEqOn W_k0 f g → g1ModEqOn (g1ConeDom V_i1) (τ0_ik μ f) (τ0_ik μ g)) ∧
        SG3Semi (g1Tube V_i2 rZ_iIn rTheta_iIn) (g1ConeDom V_i2) W_k0 (φ0Inv_ik μ) (τ0Inv_ik μ) ∧
        (∀ d f, g1ModIsAnalytic d W_k f → g1ModEqOn W_k0 (τ0Inv_ik μ (τ0_ik μ f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_i4) g → g1ModEqOn (g1ConeDom V_i1) (τ0_ik μ (τ0Inv_ik μ g)) g)) →
      (∀ μ ∈ S_μ,
        (∀ mOp P, f1ZIsAnalytic mOp U_j3 P →
          f1ZIsAnalytic mOp (g1Tube V_i6 rZ_i rTheta_i) (φ_ij μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_i5 (φ_ij μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_ij μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_i5)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_i5,
            deriv (fun u => φ_ij μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_ij μ a) (φ_ij μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ mOp P, f1ZIsAnalytic mOp U_k P →
          f1ZIsAnalytic mOp (g1Tube V_j4 rZ_j rTheta_j) (φ_jk μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_j3 (φ_jk μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_jk μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_j3)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_j3,
            deriv (fun u => φ_jk μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_jk μ a) (φ_jk μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ mOp P, f1ZIsAnalytic mOp U_k P →
          f1ZIsAnalytic mOp (g1Tube V_i6 rZ_i rTheta_i) (φ_ik μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_i5 (φ_ik μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_ik μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_i5)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_i5,
            deriv (fun u => φ_ik μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_ik μ a) (φ_ik μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ a ∈ D_a, ∀ mOp Q, f1ZIsAnalytic mOp U_i5 Q →
          f1ZIsAnalytic mOp (g1Tube V_i4 rZ_iIn rTheta_iIn) (φBInv_ik μ a Q) ∧
          ∃ ψ : ℂ → F1ZSym,
            (∀ u ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ u)) ∧
            (∀ l : ℕ, AnalyticOnNhd ℂ
              (fun p : ℂ × F1PhasePt => ψ p.1 (mOp - (l : ℤ)) p.2.1 p.2.2)
              (D_a ×ˢ g1Tube V_i3 rZ_iIn rTheta_iIn)) ∧
            f1ZEqOn (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ 0) (φBInv_ik μ a Q) ∧
            f1ZEqOn (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ a) Q ∧
            (∀ u ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_i3 rZ_iIn rTheta_iIn,
              deriv (fun w => ψ w (mOp - (l : ℤ)) pt.1 pt.2) u =
                f1ZComm 1 mOp (B_ik μ u) (ψ u) (mOp - (l : ℤ)) pt.1 pt.2))) →
      let φInv_ik : E_μ → ℂ → F1ZSym → F1ZSym := fun μ a Q => φ0Inv_ik μ (φBInv_ik μ a Q)
      let τRaw_ij : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_ij μ) (χ_ij μ) (χInv_ij μ) (lam_ij μ) (J_ij μ) (τ0_ij μ f) a
      let τRaw_jk : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_jk μ) (χ_jk μ) (χInv_jk μ) (lam_jk μ) (J_jk μ) (τ0_jk μ f) a
      let τRaw_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) (τ0_ik μ f) a
      let τRawInv_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => τ0Inv_ik μ (g2TangentEvolInv (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) a g)
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        pt₀ μ a ∈ W_i0 ∧ pt_jk μ a ∈ W_j3 ∧ q_j μ a ∈ V_j3 ∧
        f1IsLocalOpMap U_j3 U_i5 (φ_ij μ a) (E_ij μ a) ∧
        f1IsLocalOpMap U_k U_j3 (φ_jk μ a) (E_jk μ a) ∧
        f1IsLocalOpMap U_k U_i5 (φ_ik μ a) (E_ik μ a) ∧
        f1IsLocalOpMap U_i5 U_k0 (φInv_ik μ a) (EInv_ik μ a) ∧
        (∀ m P, f1ZIsAnalytic m U_k P → f1ZEqOn U_k0 (φInv_ik μ a (φ_ik μ a P)) P) ∧
        f1ZIsAnalytic 0 U_i5 (C_ijk μ a) ∧
        f1FirstUnitClass U_i5 (C_ijk μ a) ∧
        f1ZEqOn U_i5 (f1ZProd 0 0 (f1ZAdjoint 0 (C_ijk μ a)) (C_ijk μ a)) f1ZOne ∧
        f1ZEqOn U_i5 (f1ZProd 0 0 (C_ijk μ a) (f1ZAdjoint 0 (C_ijk μ a))) f1ZOne ∧
        (∀ m P, f1ZIsAnalytic m U_k P →
          f1ZEqOn U_i5 (φ_ij μ a (φ_jk μ a P))
            (f1ZProd m 0 (f1ZProd 0 m (C_ijk μ a) (φ_ik μ a P)) (f1ZAdjoint 0 (C_ijk μ a)))) ∧
        (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j3 g →
          E_ij μ a g (![0, (pt₀ μ a).1 0, (pt₀ μ a).1 1], ![1, 0, 0]) =
            g (![0, (q_j μ a) 0, (q_j μ a) 1], ![1, 0, 0])) ∧
        g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a) ≠ 0 ∧
        g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a) ≠ 0 ∧
        g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a) ≠ 0 ∧
        τRaw_jk μ a g1ModGen 0 (q_j μ a) 1 * s_jk μ a (pt_jk μ a).1 =
          g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a) * s_jk μ a (q_j μ a) ∧
        s_ij μ a (pt₀ μ a).1 ≠ 0 ∧ s_jk μ a (q_j μ a) ≠ 0 ∧
        s_ij μ a (pt₀ μ a).1 * s_jk μ a (q_j μ a) = s_ik μ a (pt₀ μ a).1) →
      let τNorm_ij : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_ij μ a (pt₀ μ a).1)
          (g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a)) (τRaw_ij μ a)
      let τNorm_jk : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_jk μ a (pt_jk μ a).1)
          (g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a)) (τRaw_jk μ a)
      let τNorm_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_ik μ a (pt₀ μ a).1)
          (g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a)) (τRaw_ik μ a)
      let τNormInv_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a))
          (s_ik μ a (pt₀ μ a).1) (τRawInv_ik μ a)
      ∀ μ ∈ S_μ, ∀ a ∈ D_a,
        SG3Semi U_j3 W_j3 W_i5 (φ_ij μ a) (τNorm_ij μ a) ∧
        SG3Semi U_k W_k W_j3 (φ_jk μ a) (τNorm_jk μ a) ∧
        SG3Semi U_k W_k W_i5 (φ_ik μ a) (τNorm_ik μ a) ∧
        SG3Semi U_i5 W_i5 W_k0 (φInv_ik μ a) (τNormInv_ik μ a) ∧
        g3SatisfiesTripleEq W_k W_i0 (C_ijk μ a) (τNorm_ij μ a) (τNorm_jk μ a) (τNorm_ik μ a) ∧
        g3SatisfiesGenTripleEq W_i0 (φ_ij μ a) (C_ijk μ a)
          (g1FormToSym 0 (τNorm_ij μ a g1ModGen))
          (g1FormToSym 0 (τNorm_jk μ a g1ModGen))
          (g1FormToSym 0 (τNorm_ik μ a g1ModGen)) ∧
        (∀ f, g3InOrderZeroLattice W_k f →
          g3InOrderZeroLattice W_i5 (τNorm_ij μ a (τNorm_jk μ a f)) ∧
          g3InOrderZeroLattice W_i5 (τNorm_ik μ a f) ∧
          g3Gr0EqOn W_i0 (g3ActDeg0 (C_ijk μ a) (τNorm_ik μ a f)) (τNorm_ik μ a f) ∧
          g3Gr0EqOn W_i0 (τNorm_ij μ a (τNorm_jk μ a f)) (τNorm_ik μ a f))) := by
  refine ⟨sg3Part4a hF1 hG1, ?_, ?_, ?_, sg3Part4e_cayley hF1 hG1, sg3Part4f hF1 hG1 hG2b hG2⟩
  · -- (4b) Two independent acyclic buffered literal inverse chains via sg3Part4a
    have hChain : ∀ (V_i0 V_i V_j1 : Set G1Q)
        (rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j1 rTheta_j1 : ℝ)
        (φij φji : F1ZSym → F1ZSym) (Eij Eji : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
        (τij τji : G1ModForm → G1ModForm)
        (pt_i : G1ModPt) (q_j : G1Q) (s_ij s_ji : ℂ),
        IsOpen V_i0 → IsPreconnected V_i0 → V_i0.Nonempty → IsOpen V_i → V_i0 ⊆ V_i →
        IsOpen V_j1 →
        0 < rZ_i0 → 0 < rTheta_i0 → rZ_i0 ≤ rZ_i → rTheta_i0 ≤ rTheta_i →
        0 < rZ_j1 → 0 < rTheta_j1 →
        pt_i ∈ g1ConeDom V_i0 → q_j ∈ V_j1 →
        let U_i0 := g1Tube V_i0 rZ_i0 rTheta_i0
        let U_i := g1Tube V_i rZ_i rTheta_i
        let U_j1 := g1Tube V_j1 rZ_j1 rTheta_j1
        let W_i0 := g1ConeDom V_i0
        let W_i := g1ConeDom V_i
        let W_j1 := g1ConeDom V_j1
        f1IsLocalOpMap U_j1 U_i0 φij Eij →
        f1IsLocalOpMap U_i U_j1 φji Eji →
        (∀ m P, f1ZIsAnalytic m U_i P → f1ZEqOn U_i0 (φij (φji P)) P) →
        SG3Semi U_j1 W_j1 W_i0 φij τij →
        SG3Semi U_i W_i W_j1 φji τji →
        (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j1 g →
          Eij g (![0, pt_i.1 0, pt_i.1 1], ![1, 0, 0]) = g (![0, q_j 0, q_j 1], ![1, 0, 0])) →
        s_ij ≠ 0 → s_ij * s_ji = 1 →
        g3LeadingCoeff τij pt_i = s_ij →
        g3LeadingCoeff τji (q_j, 1) = s_ji →
        ∀ d f, g1ModIsAnalytic d W_i f → g1ModEqOn W_i0 (τij (τji f)) f := by
      intro V_i0 V_i V_j1 rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j1 rTheta_j1
        φij φji Eij Eji τij τji pt_i q_j s_ij s_ji
        hVi0 hVi0_conn hVi0_ne hVi hVi0i hVj1
        hrZi0 hrTi0 hrZi_le hrTi_le hrZj1 hrTj1 hpti hqj
        U_i0 U_i U_j1 W_i0 W_i W_j1
        hφij hφji hφijji hτij hτji hEij hsij hsprod hLij hLji
      have hUi0_sub : U_i0 ⊆ U_i := sg3Tube_mono hVi0i hrZi_le hrTi_le
      have hF1_alg := hF1.2.2.2.2.2.2.2.2.2.2.2
      have hIdMapSub : ∀ {D_s D_t : Set F1PhasePt}, IsOpen D_t → f1IsConic D_t → D_t ⊆ D_s →
          f1IsLocalOpMap D_s D_t id id := fun h0 h0c hsub =>
        ⟨fun _ _ h deg x hx => h deg x (hsub hx), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
         fun _ _ _ _ _ => rfl, fun _ _ hP => ⟨sg3ZAnalytic_mono h0 h0c hsub hP, fun _ _ => rfl⟩,
         fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
      have hIdSemiSub : ∀ {U_s : Set F1PhasePt} {V_s V_t : Set G1Q}, IsOpen V_t → V_t ⊆ V_s →
          SG3Semi U_s (g1ConeDom V_s) (g1ConeDom V_t) id id := fun h0 hsub =>
        ⟨fun _ _ h r qt hqt => h r qt (sg3ConeDom_mono hsub hqt),
         fun _ _ hf => sg3ModAnalytic_mono h0 hsub hf,
         fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
      have hOneAdj : f1ZEqOn U_i0 (f1ZAdjoint 0 f1ZOne) f1ZOne := fun deg pt _ => by
        unfold f1ZAdjoint f1ZOne
        rw [sg3ToDrop_ofDrop]
        unfold f1OfDrop
        by_cases hd : deg ≤ 0
        · simp only [hd, ↓reduceIte]
          rw [hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.2]
        · simp [hd]
      have h1A_i0 : f1ZIsAnalytic 0 U_i0 f1ZOne := sg3ZOne_analytic (rZ := rZ_i0) (rTheta := rTheta_i0) hVi0
      have hUi0_open : IsOpen U_i0 := sg3Tube_isOpen hVi0
      have h1U_i0 : f1FirstUnitClass U_i0 f1ZOne :=
        ⟨h1A_i0.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩
      have h1s1_i0 : f1ZEqOn U_i0 (f1ZProd 0 0 (f1ZAdjoint 0 f1ZOne) f1ZOne) f1ZOne := fun deg pt hpt => by
        rw [hF1_alg.1 _ hUi0_open 0 0 _ _ _ _ hOneAdj (fun _ _ _ => rfl) deg pt hpt,
            hF1_alg.2.2.2.1 _ 0 f1ZOne h1A_i0 deg pt hpt]
      have h11s_i0 : f1ZEqOn U_i0 (f1ZProd 0 0 f1ZOne (f1ZAdjoint 0 f1ZOne)) f1ZOne := fun deg pt hpt => by
        rw [hF1_alg.1 _ hUi0_open 0 0 _ _ _ _ (fun _ _ _ => rfl) hOneAdj deg pt hpt,
            hF1_alg.2.2.2.1 _ 0 f1ZOne h1A_i0 deg pt hpt]
      have hsji : s_ji ≠ 0 := fun h => by rw [h, mul_zero] at hsprod; exact zero_ne_one hsprod
      have hTri := (sg3Part4a hF1 hG1 V_i0 V_i0 V_j1 V_i0 V_i
        rZ_i0 rTheta_i0 rZ_i0 rTheta_i0 rZ_j1 rTheta_j1 rZ_i0 rTheta_i0 rZ_i rTheta_i
        φij φji id id Eij Eji id id f1ZOne τij τji id id pt_i q_j s_ij s_ji 1
        hVi0 hVi0 Set.Subset.rfl hVj1 hVi0 hVi0_conn hVi0_ne hVi hVi0i
        hrZi0 hrTi0 le_rfl le_rfl hrZj1 hrTj1 hrZi0 hrTi0 hrZi_le hrTi_le hpti hqj
        hφij hφji (hIdMapSub hUi0_open sg3Tube_isConic hUi0_sub)
        (hIdMapSub hUi0_open sg3Tube_isConic Set.Subset.rfl)
        (fun _ _ _ _ _ _ => rfl) h1A_i0 h1U_i0 h1s1_i0 h11s_i0
        (fun m P hP deg x hx => by
          dsimp only [id_eq]
          have hP0 : f1ZIsAnalytic m U_i0 P := sg3ZAnalytic_mono hUi0_open sg3Tube_isConic hUi0_sub hP
          rw [hφijji m P hP deg x hx,
              hF1_alg.1 U_i0 hUi0_open m 0 _ _ _ _ (fun _ _ _ => rfl) hOneAdj deg x hx,
              hF1_alg.2.2.2.2.1 U_i0 m _ (by simpa using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U_i0 0 m f1ZOne P h1A_i0 hP0) deg x hx,
              hF1_alg.2.2.2.1 U_i0 m P hP0 deg x hx])
        hτij hτji (hIdSemiSub hVi0 hVi0i) (fun _ _ h => h)
        (hIdSemiSub hVi0 Set.Subset.rfl) (fun _ _ _ _ _ _ => rfl)
        hEij hsij hsji hsprod hLij hLji (by simp [g3LeadingCoeff, g1ModGen])).1
      have hG1_i0 := hG1.2.2.2.1 V_i0 rZ_i0 rTheta_i0 hVi0 hrZi0 hrTi0
      exact fun d f hf r qt hqt =>
        (hTri d f hf r qt hqt).trans (hG1_i0.2.2.1 d f (sg3ModAnalytic_mono hVi0 hVi0i hf) r qt hqt)
    exact ⟨hChain, hChain⟩
  · -- (4c) Common bounded-family Gevrey-1 estimates across a finite cover Fin N
    intro N E_S K_S K F hEach
    cases N with
    | zero => exact ⟨0, 1, fun i => Fin.elim0 i⟩
    | succ N' =>
      choose M A hMA using hEach
      let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty M
      let Amax : ℝ := Finset.univ.sup' Finset.univ_nonempty A
      have hM0 : 0 ≤ Mmax := (hMA 0).1.trans (Finset.le_sup' M (Finset.mem_univ 0))
      have hA0 : 0 < Amax := lt_of_lt_of_le (hMA 0).2.1 (Finset.le_sup' A (Finset.mem_univ 0))
      refine ⟨Mmax, Amax, fun i => ⟨hM0, hA0, fun s hs => ⟨hM0, hA0, fun r qt hqt => ?_⟩⟩⟩
      have hbd := ((hMA i).2.2 s hs).2.2 r qt hqt
      have hMi : M i ≤ Mmax := Finset.le_sup' M (Finset.mem_univ i)
      have hAi : A i ≤ Amax := Finset.le_sup' A (Finset.mem_univ i)
      have hAi0 : 0 ≤ A i := le_of_lt (hMA i).2.1
      calc ‖F i s r qt.1 qt.2‖ ≤ M i * (A i) ^ r * (r.factorial : ℝ) := hbd
        _ ≤ Mmax * Amax ^ r * (r.factorial : ℝ) := by gcongr
  · -- (4d) Non-ring-equality witness: C = 1 + D_z^{-2} ∘ P_0
    let U : Set F1PhasePt := g1Tube Set.univ 1 1
    let W : Set G1ModPt := g1ConeDom Set.univ
    have hU_open : IsOpen U := sg3Tube_isOpen isOpen_univ
    have hU_conic : f1IsConic U := sg3Tube_isConic
    have hW_open : IsOpen W := sg3ConeDom_isOpen isOpen_univ
    have hF1_cl := hF1.2.2.2.2.2.2.2.2.2.2.1
    have hF1_alg := hF1.2.2.2.2.2.2.2.2.2.2.2
    have hG1_U := hG1.2.2.2.1 Set.univ 1 1 isOpen_univ zero_lt_one zero_lt_one
    let DzNeg2 : F1ZSym := f1OfDrop (-2) (f1DropQ0 fun pt => ((pt.2 0) ^ 2)⁻¹)
    let C : F1ZSym := f1ZAdd f1ZOne (f1ZProd (-2) 1 DzNeg2 g1OpP0)
    have hDzA : f1ZIsAnalytic (-2) U DzNeg2 := by
      have hTo : f1ToDrop (-2) DzNeg2 = f1DropQ0 (fun pt => ((pt.2 0) ^ 2)⁻¹) := sg3ToDrop_ofDrop (-2) _
      refine ⟨fun deg hd _ _ => by unfold DzNeg2 f1OfDrop; simp [not_le.mpr hd], hU_open, hU_conic, ?_, ?_⟩
      · intro r; rw [hTo]
        cases r with
        | zero =>
          have h0 : f1Piece (f1DropQ0 fun pt => ((pt.2 0) ^ 2)⁻¹) 0 = fun pt => ((pt.2 0) ^ 2)⁻¹ := rfl
          rw [h0]
          refine ⟨fun pt hpt => (((sg3CoordPCLM 0).analyticAt pt).pow 2).inv (pow_ne_zero 2 hpt.1),
            fun pt _ c _ => by
              simp only [Nat.cast_zero, sub_zero, Pi.smul_apply, smul_eq_mul,
                show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, mul_pow, mul_inv]⟩
        | succ r' =>
          have hs : f1Piece (f1DropQ0 fun pt => ((pt.2 0) ^ 2)⁻¹) (r' + 1) = fun _ => 0 := rfl
          rw [hs]
          exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
      · intro K hK hKU; rw [hTo]
        by_cases hKne : K.Nonempty
        · have hcont : ContinuousOn (fun pt : F1PhasePt => ‖((pt.2 0) ^ 2)⁻¹‖) K :=
            (((sg3CoordPCLM 0).continuous.pow 2).continuousOn.inv₀ fun pt hpt => pow_ne_zero 2 (hKU hpt).1).norm
          obtain ⟨qMax, _, hqMax⟩ := hK.exists_isMaxOn hKne hcont
          refine ⟨‖((qMax.2 0) ^ 2)⁻¹‖, 1, norm_nonneg _, zero_lt_one, fun r pt hpt => ?_⟩
          cases r with
          | zero => simpa [f1DropQ0] using hqMax hpt
          | succ r' => simp [f1DropQ0]; positivity
        · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
          exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ h => False.elim h⟩
    have hP0_U : f1ZIsAnalytic 1 U g1OpP0 := by
      have h := hG1.1.2.2.1; have hsub : U ⊆ f1ConicSector := fun pt hpt => hpt.1
      exact ⟨fun deg hd pt hpt => h.1 deg hd pt (hsub hpt), hU_open, hU_conic,
        fun r => ⟨(h.2.2.2.1 r).1.mono hsub, fun pt hpt c hc => (h.2.2.2.1 r).2 pt (hsub hpt) c hc⟩,
        fun K hK hKU => h.2.2.2.2 K hK (hKU.trans hsub)⟩
    have hProd_m1 : f1ZIsAnalytic (-1) U (f1ZProd (-2) 1 DzNeg2 g1OpP0) := by
      simpa using hF1_cl.2.2.2.2.2.2.2.1 U (-2) 1 DzNeg2 g1OpP0 hDzA hP0_U
    have hProd_0 : f1ZIsAnalytic 0 U (f1ZProd (-2) 1 DzNeg2 g1OpP0) :=
      hF1_cl.2.2.1 U (-1) 0 (by omega) _ hProd_m1
    have h1A : f1ZIsAnalytic 0 U f1ZOne := sg3ZOne_analytic isOpen_univ
    have hCA : f1ZIsAnalytic 0 U C := hF1_cl.2.2.2.1 U 0 _ _ h1A hProd_0
    have hCunit : f1FirstUnitClass U C :=
      ⟨hCA.1, fun pt hpt => by
        unfold C f1ZAdd
        rw [hProd_m1.1 0 (by omega) pt hpt, add_zero]
        simp [f1ZOne, f1OfDrop, f1DropOne]⟩
    have hGenU : g1ModIsAnalytic 0 W g1ModGen := (hG1.1.2.1 Set.univ isOpen_univ).1
    refine ⟨C, hCA, hCunit, ?_, ?_⟩
    · -- g3SatisfiesGenTripleEq W id C f1ZOne f1ZOne f1ZOne
      intro r qt hqt
      dsimp only [id_eq]
      rw [hG1_U.2.1 0 _ _ _ _ (hF1_alg.2.2.2.2.1 U 0 f1ZOne h1A) (fun _ _ _ => rfl) r qt hqt,
          hG1_U.2.1 0 _ _ _ _ (hF1_alg.2.2.2.2.1 U 0 C hCA) (fun _ _ _ => rfl) r qt hqt,
          hG1_U.2.2.2.1 0 0 f1ZOne _ g1ModGen h1A hProd_0 hGenU r qt hqt]
      unfold g1ModAdd
      have hShift := hG1_U.2.2.2.2.2.2.2.2 (-1) 0 0 (f1ZProd (-2) 1 DzNeg2 g1OpP0) g1ModGen (by omega) hProd_m1 hGenU
      have hKill_m1 : g1ModEqOn W (g1Act (-1) (f1ZProd (-2) 1 DzNeg2 g1OpP0) g1ModGen) g1ModZero := by
        intro r' qt' hqt'
        have ha := hG1_U.2.2.2.2.2.2.2.1 (-2) 1 0 DzNeg2 g1OpP0 g1ModGen hDzA hP0_U hGenU r' qt' hqt'
        rw [show (-2 : ℤ) + 1 = -1 by omega] at ha
        rw [ha, hG1_U.2.1 (-2) DzNeg2 DzNeg2 _ _ (fun _ _ _ => rfl) (hG1.1.2.1 Set.univ isOpen_univ).2.1 r' qt' hqt']
        have h0A : g1ModIsAnalytic 1 W g1ModZero :=
          ⟨hW_open, fun _ h c hc => ⟨h.1, mul_ne_zero hc h.2⟩, fun _ h => h.2,
            fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [g1ModPiece, g1ModZero]⟩,
            fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [g1ModZero]⟩⟩
        have hsm := hG1_U.2.2.2.2.2.2.1 (-2) 1 0 DzNeg2 g1ModZero hDzA h0A r' qt' hqt'
        have h0eq : g1ModEqOn W g1ModZero (g1ModSmul 0 g1ModZero) := fun _ _ _ => by simp [g1ModZero, g1ModSmul]
        rw [hG1_U.2.1 (-2) DzNeg2 DzNeg2 _ _ (fun _ _ _ => rfl) h0eq r' qt' hqt', hsm]; simp [g1ModSmul, g1ModZero]
      have hKill_0 : g1Act 0 (f1ZProd (-2) 1 DzNeg2 g1OpP0) g1ModGen r qt.1 qt.2 = 0 := by
        cases r with
        | zero => exact hShift.1 0 (by decide) qt hqt
        | succ r' =>
          have h2 := hShift.2 r' qt hqt
          rw [show (0 - (-1 : ℤ)).toNat = 1 by rfl] at h2
          rw [h2, hKill_m1 r' qt hqt]; rfl
      rw [hKill_0, add_zero]
    · -- ¬ f1ZEqOn U (f1ZProd 0 0 1 1) (f1ZProd 0 0 C 1) at deg = -1, pt = (![1/2, 0, 0], ![1, 0, 0])!
      intro hEq
      have hpt : ((![(1 / 2 : ℂ), 0, 0], ![1, 0, 0]) : F1PhasePt) ∈ U := by
        refine ⟨one_ne_zero, trivial, ?_, by norm_num, by norm_num⟩
        norm_num
      have hev := hEq (-1) _ hpt
      rw [hF1_alg.2.2.2.2.1 U 0 f1ZOne h1A (-1) _ hpt,
          hF1_alg.2.2.2.2.1 U 0 C hCA (-1) _ hpt] at hev
      have h1_m1 : f1ZOne (-1) ![(1 / 2 : ℂ), 0, 0] ![1, 0, 0] = 0 := by
        unfold f1ZOne f1OfDrop f1DropOne; norm_num
      have hP_m1 : f1ZProd (-2) 1 DzNeg2 g1OpP0 (-1) ![(1 / 2 : ℂ), 0, 0] ![1, 0, 0] = 1 / 2 := by
        unfold f1ZProd
        rw [show f1ToDrop (-2) DzNeg2 = f1DropQ0 fun pt => ((pt.2 0) ^ 2)⁻¹ from sg3ToDrop_ofDrop (-2) _]
        unfold f1OfDrop f1DropProd f1MultiSum
        simp only [show (-2 : ℤ) + 1 = -1 by omega, le_refl, ↓reduceIte, sub_self, Int.toNat_zero,
          f1MultiFact, f1IterP, f1IterY, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        simp [f1Piece, f1ToDrop, f1DropQ0, sg3OpP0_eval]
      unfold C f1ZAdd at hev
      rw [h1_m1, hP_m1, zero_add] at hev
      norm_num at hev

/-! ### 5. Clause (5): Proposition G.4 — Global Rank-1 `𝒪_S` Hom and Whole-Parameter Framing -/

private lemma sg3ConeBridge_mem (I : F1ConeCoverIdx) :
    g4ConeBridgePt I ∈ f1SkyConeSlitDom ((false, false), false) ∩ f1SkyConeSlitDom I := by
  rcases I with ⟨⟨a, b⟩, s⟩
  cases a <;> cases b <;> cases s <;>
    refine ⟨⟨⟨by norm_num [g4ConeBridgePt], by norm_num [g4ConeBridgePt]⟩, ?_⟩,
            ⟨⟨by norm_num [g4ConeBridgePt], by norm_num [g4ConeBridgePt]⟩, ?_⟩⟩ <;>
    simp [g4ConeBridgePt, f1SkyConeSlot, f1SlitPlane]

private lemma sg3ConeSlitDom_isPreconnected
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) (I : F1ConeCoverIdx) :
    IsPreconnected (f1SkyConeSlitDom I) := by
  have hCont : Continuous (f1SkyConeChartInv I.1) := by
    rcases I with ⟨⟨a, b⟩, _⟩
    cases a <;> cases b
    · exact continuous_snd.snd.prodMk ((continuous_snd.fst.mul continuous_snd.snd).prodMk
        ((continuous_fst.mul continuous_snd.snd).prodMk ((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd)))
    · exact (continuous_snd.fst.mul continuous_snd.snd).prodMk (continuous_snd.snd.prodMk
        (((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd).prodMk (continuous_fst.mul continuous_snd.snd)))
    · exact (continuous_fst.mul continuous_snd.snd).prodMk (((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd).prodMk
        (continuous_snd.snd.prodMk (continuous_snd.fst.mul continuous_snd.snd)))
    · exact ((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd).prodMk ((continuous_fst.mul continuous_snd.snd).prodMk
        ((continuous_snd.fst.mul continuous_snd.snd).prodMk continuous_snd.snd))
  have hSlit_ne0 : ∀ (s : Bool) (z : ℂ), z ∈ f1SlitPlane s → z ≠ 0 := by
    intro s z hz rfl; cases s <;> exact hz ⟨rfl, le_rfl⟩
  have hSlot_inv : ∀ (σ : P1P1Chart) (w : ℂ × ℂ × ℂ), f1SkyConeSlot σ (f1SkyConeChartInv σ w) = w.2.2 := by
    rintro ⟨a, b⟩ w; cases a <;> cases b <;> rfl
  have hSlot_coord : ∀ (σ : P1P1Chart) (x : F1QuadricPt), (f1SkyConeChartCoord σ x).2.2 = f1SkyConeSlot σ x := by
    rintro ⟨a, b⟩ x; cases a <;> cases b <;> rfl
  have hEq : f1SkyConeSlitDom I = f1SkyConeChartInv I.1 '' ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set ℂ) ×ˢ f1SlitPlane I.2) := by
    ext x; constructor
    · intro ⟨hxCone, hxSlit⟩
      have hxDom : x ∈ f1SkyConeChartDom I.1 := ⟨hxCone, hSlit_ne0 I.2 _ hxSlit⟩
      refine ⟨f1SkyConeChartCoord I.1 x, ⟨trivial, trivial, ?_⟩, (hF3.2.2.2.2.2.1.2.1 I.1 x hxDom).2⟩
      rwa [hSlot_coord]
    · rintro ⟨w, ⟨_, _, hwSlit⟩, rfl⟩
      have hw0 : w.2.2 ≠ 0 := hSlit_ne0 I.2 w.2.2 hwSlit
      refine ⟨(hF3.2.2.2.2.2.1.2.2.1 I.1 w hw0).1.1, ?_⟩
      rwa [hSlot_inv]
  rw [hEq]
  have hProd : IsPreconnected ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set ℂ) ×ˢ f1SlitPlane I.2) :=
    isPreconnected_univ.prod (isPreconnected_univ.prod (sg3SlitPlane_isPreconnected I.2))
  exact hProd.image (f1SkyConeChartInv I.1) hCont.continuousOn

private lemma sg3Part5
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) (hG1 : T_g_1_local_model_v1) :
    (∀ I : F1ConeCoverIdx,
      g4ConeBridgePt I ∈ f1SkyConeSlitDom ((false, false), false) ∩ f1SkyConeSlitDom I) ∧
    (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] (S : Set E_S),
      IsOpen S →
      g4IsRelConeLocalSystem S (g4TrivialRelConeLocalSystem (E_S := E_S)) ∧
      (∀ g : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystem S g →
        ∃ h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g g4TrivialRelConeLocalSystem h) ∧
      (∀ g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
        ∃ h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g₁ g₂ h) ∧
      (∀ u : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystemIso S g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem u →
        ∃ f : E_S → ℂ,
          AnalyticOnNhd ℂ f S ∧
          (∀ s ∈ S, f s ≠ 0) ∧
          (∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, u s I x = f s) ∧
          (∀ f' : E_S → ℂ,
            (∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, u s I x = f' s) →
            ∀ s ∈ S, f' s = f s)) ∧
      (∀ f : E_S → ℂ, AnalyticOnNhd ℂ f S → (∀ s ∈ S, f s ≠ 0) →
        g4IsRelConeLocalSystemIso S g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem
          (fun s _ _ => f s)) ∧
      (∀ (g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v₁ v₂ : E_S → ℂ),
        g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
        g4IsWholeParamFrame S I_σ σ v₁ → g4IsWholeParamFrame S I_σ σ v₂ →
        (∀ s ∈ S, ∀ᶠ s' in nhds s, I_σ s' = I_σ s) →
        (∃ h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g₁ g₂ h ∧
          g4PreservesWholeFrame S I_σ σ v₁ v₂ h) ∧
        (∀ h₁ h₂ : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g₁ g₂ h₁ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₁ →
          g4IsRelConeLocalSystemIso S g₁ g₂ h₂ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₂ →
          ∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h₁ s I x = h₂ s I x)) ∧
      (∀ (g : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v : E_S → ℂ)
        (h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ),
        g4IsRelConeLocalSystem S g →
        g4IsWholeParamFrame S I_σ σ v →
        g4IsRelConeLocalSystemIso S g g h →
        g4PreservesWholeFrame S I_σ σ v v h →
        ∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h s I x = 1)) ∧
    (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] (S : Set E_S)
      (V_V0 V_V V_U0 V_U : F1ConeCoverIdx → Set G1Q)
      (rZ_V0 rTheta_V0 rZ_V rTheta_V rZ_U0 rTheta_U0 rZ_U rTheta_U : F1ConeCoverIdx → ℝ)
      (ψ ψInv : E_S → F1ConeCoverIdx → F1ZSym → F1ZSym)
      (τV τU : E_S → F1ConeCoverIdx → F1ConeCoverIdx → G1ModForm → G1ModForm)
      (T_op : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1ZSym)
      (F₁ F₂ F₁Inv : E_S → F1ConeCoverIdx → G1ModForm → G1ModForm)
      (I_σ : E_S → F1ConeCoverIdx) (pt_σ : E_S → G1ModPt) (d_fr : ℤ) (r_fr : ℕ)
      (v_src : E_S → G1ModForm),
      IsOpen S →
      (∀ I : F1ConeCoverIdx,
        IsOpen (V_V0 I) ∧ IsPreconnected (V_V0 I) ∧ (V_V0 I).Nonempty ∧
        IsOpen (V_V I) ∧ V_V0 I ⊆ V_V I ∧
        IsOpen (V_U0 I) ∧ IsOpen (V_U I) ∧ V_U0 I ⊆ V_U I ∧
        0 < rZ_V0 I ∧ 0 < rTheta_V0 I ∧ rZ_V0 I ≤ rZ_V I ∧ rTheta_V0 I ≤ rTheta_V I ∧
        0 < rZ_U0 I ∧ 0 < rTheta_U0 I ∧ rZ_U0 I ≤ rZ_U I ∧ rTheta_U0 I ≤ rTheta_U I) →
      (∀ s ∈ S, ∀ I : F1ConeCoverIdx,
        let U_V0 := g1Tube (V_V0 I) (rZ_V0 I) (rTheta_V0 I)
        let U_V := g1Tube (V_V I) (rZ_V I) (rTheta_V I)
        let U_U := g1Tube (V_U I) (rZ_U I) (rTheta_U I)
        let W_V0 := g1ConeDom (V_V0 I)
        let W_V := g1ConeDom (V_V I)
        let W_U0 := g1ConeDom (V_U0 I)
        let W_U := g1ConeDom (V_U I)
        SG3Semi U_V W_V W_U (ψ s I) (F₁ s I) ∧
        (∀ f g, g1ModEqOn W_V0 f g → g1ModEqOn W_U0 (F₁ s I f) (F₁ s I g)) ∧
        SG3Semi U_V W_V W_U (ψ s I) (F₂ s I) ∧
        SG3Semi U_U W_U W_V0 (ψInv s I) (F₁Inv s I) ∧
        (∀ m P, f1ZIsAnalytic m U_V P →
          f1ZIsAnalytic m U_U (ψ s I P) ∧ f1ZEqOn U_V0 (ψInv s I (ψ s I P)) P) ∧
        (∀ d f, g1ModIsAnalytic d W_U f → g1ModEqOn W_U0 (F₁ s I (F₁Inv s I f)) f)) →
      (∀ s ∈ S, ∀ I J : F1ConeCoverIdx,
        (f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J).Nonempty →
        ∃ (V_Vov0 V_Vov V_Uov0 V_Uov : Set G1Q)
          (rZ_Vov0 rTheta_Vov0 rZ_Vov rTheta_Vov rZ_Uov0 rTheta_Uov0 rZ_Uov rTheta_Uov : ℝ),
          IsOpen V_Vov0 ∧ IsPreconnected V_Vov0 ∧ V_Vov0.Nonempty ∧
          IsOpen V_Vov ∧ V_Vov0 ⊆ V_Vov ∧ V_Vov ⊆ V_V I ∧
          IsOpen V_Uov0 ∧ IsOpen V_Uov ∧ V_Uov0 ⊆ V_Uov ∧ V_Uov0 ⊆ V_U0 I ∧ V_Uov ⊆ V_U I ∧
          0 < rZ_Vov0 ∧ 0 < rTheta_Vov0 ∧ rZ_Vov0 ≤ rZ_Vov ∧ rTheta_Vov0 ≤ rTheta_Vov ∧
          0 < rZ_Uov0 ∧ 0 < rTheta_Uov0 ∧ rZ_Uov0 ≤ rZ_Uov ∧ rTheta_Uov0 ≤ rTheta_Uov ∧
          let U_Vov0 := g1Tube V_Vov0 rZ_Vov0 rTheta_Vov0
          let U_Vov := g1Tube V_Vov rZ_Vov rTheta_Vov
          let U_Uov0 := g1Tube V_Uov0 rZ_Uov0 rTheta_Uov0
          let U_Uov := g1Tube V_Uov rZ_Uov rTheta_Uov
          let W_Vov0 := g1ConeDom V_Vov0
          let W_Vov := g1ConeDom V_Vov
          let W_Uov0 := g1ConeDom V_Uov0
          let W_Uov := g1ConeDom V_Uov
          SG3Semi U_Vov W_Vov W_Uov (ψ s I) (F₁ s I) ∧
          (∀ f g, g1ModEqOn W_Vov0 f g → g1ModEqOn W_Uov0 (F₁ s I f) (F₁ s I g)) ∧
          SG3Semi U_Vov W_Vov W_Uov (ψ s I) (F₂ s I) ∧
          SG3Semi U_Uov W_Uov W_Vov0 (ψInv s I) (F₁Inv s I) ∧
          (∀ m P, f1ZIsAnalytic m U_Vov P →
            f1ZIsAnalytic m U_Uov (ψ s I P) ∧ f1ZEqOn U_Vov0 (ψInv s I (ψ s I P)) P) ∧
          (∀ d f, g1ModIsAnalytic d W_Uov f → g1ModEqOn W_Uov0 (F₁ s I (F₁Inv s I f)) f) ∧
          f1ZIsAnalytic 0 U_Uov0 (T_op s I J) ∧
          f1FirstUnitClass U_Uov0 (T_op s I J) ∧
          g1ModIsAnalytic 0 W_Vov (τV s I J g1ModGen) ∧
          g1ModIsAnalytic 0 W_Uov0 (τU s I J (F₁ s J g1ModGen)) ∧
          (∀ f g, g1ModEqOn (g1ConeDom (V_U0 J)) f g →
            g1ModEqOn W_Uov0 (τU s I J f) (τU s I J g)) ∧
          (∀ c : ℂ, g1ModEqOn W_Uov0
            (τU s I J (g1ModSmul c (F₁ s J g1ModGen)))
            (g1ModSmul c (τU s I J (F₁ s J g1ModGen)))) ∧
          g1ModEqOn W_Uov0
            (F₁ s I (τV s I J g1ModGen))
            (g3ActDeg0 (T_op s I J) (τU s I J (F₁ s J g1ModGen))) ∧
          g1ModEqOn W_Uov0
            (F₂ s I (τV s I J g1ModGen))
            (g3ActDeg0 (T_op s I J) (τU s I J (F₂ s J g1ModGen))) ∧
          (∃ pt ∈ W_Uov0, F₁ s I g1ModGen 0 pt.1 pt.2 ≠ 0) ∧
          (∃ qt ∈ W_Uov0, τU s I J (F₁ s J g1ModGen) 0 qt.1 qt.2 ≠ 0)) →
      (∀ s ∈ S,
        pt_σ s ∈ g1ConeDom (V_U0 (I_σ s)) ∧
        g1ModIsAnalytic d_fr (g1ConeDom (V_V (I_σ s))) (v_src s) ∧
        F₁ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2 ≠ 0 ∧
        F₂ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2 =
          F₁ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2) →
      ∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ d f, g1ModIsAnalytic d (g1ConeDom (V_V I)) f →
        g1ModEqOn (g1ConeDom (V_U0 I)) (F₂ s I f) (F₁ s I f)) ∧
    (∃ h : ℂ → F1ConeCoverIdx → F1QuadricPt → ℂ,
      g4IsRelConeLocalSystemIso Set.univ g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem h ∧
      g4PreservesSinglePointFrame (0 : ℂ) ((false, false), false) f1CalibratedConePt 1 h ∧
      h 1 ((false, false), false) f1CalibratedConePt ≠ 1) := by
  let I₀ : F1ConeCoverIdx := ((false, false), false)
  have hF3_6 := hF3.2.2.2.2.2.2.2.1
  refine ⟨sg3ConeBridge_mem, ?_, ?_, ?_⟩
  · intro E_S _ _ S hS
    -- Explicit bridge-point trivialization of any relative cone local system g
    have hTriv : ∀ g : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystem S g →
        g4IsRelConeLocalSystemIso S g g4TrivialRelConeLocalSystem
          (fun s I _ => g s I I₀ (g4ConeBridgePt I)) := by
      intro g hg
      refine ⟨fun s hs => ?_, fun I _ _ => hg.2.2 I I₀ (g4ConeBridgePt I)
        ⟨(sg3ConeBridge_mem I).2, (sg3ConeBridge_mem I).1⟩⟩
      obtain ⟨k, hk_loc, hk_ne, hk_eq⟩ := hF3_6.2.2.2.1 (g s) (hg.2.1 s hs)
      have hk_const : ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I,
          k I x = k I (g4ConeBridgePt I) := fun I x hx =>
        sg3Const_of_locallyConst (sg3ConeSlitDom_isPreconnected hF3 I) (hk_loc I) (sg3ConeBridge_mem I).2 x hx
      have hk0_const : ∀ x ∈ f1SkyConeSlitDom I₀, k I₀ x = k I₀ f1CalibratedConePt := fun x hx =>
        sg3Const_of_locallyConst (sg3ConeSlitDom_isPreconnected hF3 I₀) (hk_loc I₀) hF3_6.2.1 x hx
      have hg_bridge : ∀ I : F1ConeCoverIdx,
          g s I I₀ (g4ConeBridgePt I) * k I₀ f1CalibratedConePt = k I (g4ConeBridgePt I) := by
        intro I
        have hmem := sg3ConeBridge_mem I
        have h1 := hk_eq I I₀ (g4ConeBridgePt I) ⟨hmem.2, hmem.1⟩
        unfold f1TrivialConeLocalSystem at h1
        rw [mul_one, hk0_const (g4ConeBridgePt I) hmem.1] at h1
        exact h1.symm
      refine ⟨fun I x _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩,
        fun I _ _ => (hg.2.1 s hs).2.1 I I₀ (g4ConeBridgePt I) ⟨(sg3ConeBridge_mem I).2, (sg3ConeBridge_mem I).1⟩,
        fun I J x ⟨hxI, hxJ⟩ => ?_⟩
      unfold g4TrivialRelConeLocalSystem f1TrivialConeLocalSystem
      rw [mul_one]
      have h1 := hk_eq I J x ⟨hxI, hxJ⟩
      unfold f1TrivialConeLocalSystem at h1
      rw [mul_one, hk_const I x hxI, hk_const J x hxJ, ← hg_bridge I, ← hg_bridge J] at h1
      have hk0_ne : k I₀ f1CalibratedConePt ≠ 0 := hk_ne I₀ f1CalibratedConePt hF3_6.2.1
      have h2 : g s I I₀ (g4ConeBridgePt I) * k I₀ f1CalibratedConePt =
          (g s I J x * g s J I₀ (g4ConeBridgePt J)) * k I₀ f1CalibratedConePt := by
        rw [mul_assoc]; exact h1
      exact mul_right_cancel₀ hk0_ne h2
    have hIso_any : ∀ g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
        g4IsRelConeLocalSystemIso S g₁ g₂
          (fun s I _ => g₁ s I I₀ (g4ConeBridgePt I) * (g₂ s I I₀ (g4ConeBridgePt I))⁻¹) := by
      intro g₁ g₂ hg₁ hg₂
      have ht1 := hTriv g₁ hg₁
      have ht2 := hTriv g₂ hg₂
      refine ⟨fun s hs => ⟨fun _ _ _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩,
        fun I x hx => mul_ne_zero ((ht1.1 s hs).2.1 I x hx) (inv_ne_zero ((ht2.1 s hs).2.1 I x hx)),
        fun I J x ⟨hxI, hxJ⟩ => ?_⟩,
        fun I x hx s hs => (ht1.2 I x hx s hs).mul ((ht2.2 I x hx s hs).inv ((ht2.1 s hs).2.1 I x hx))⟩
      have h1 := (ht1.1 s hs).2.2 I J x ⟨hxI, hxJ⟩
      have h2 := (ht2.1 s hs).2.2 I J x ⟨hxI, hxJ⟩
      unfold g4TrivialRelConeLocalSystem f1TrivialConeLocalSystem at h1 h2
      rw [mul_one] at h1 h2
      have hneJ : g₂ s J I₀ (g4ConeBridgePt J) ≠ 0 := (ht2.1 s hs).2.1 J x hxJ
      have hneI : g₂ s I I₀ (g4ConeBridgePt I) ≠ 0 := (ht2.1 s hs).2.1 I x hxI
      dsimp only at h1 h2 ⊢
      have hdiv : g₂ s I J x = g₂ s I I₀ (g4ConeBridgePt I) * (g₂ s J I₀ (g4ConeBridgePt J))⁻¹ := by
        rw [h2]; field_simp [hneJ]
      rw [h1, hdiv]; field_simp [hneI, hneJ]
    refine ⟨⟨hS, fun _ _ => hF3_6.2.2.1, fun _ _ _ _ _ _ => analyticAt_const⟩,
      fun g hg => ⟨_, hTriv g hg⟩,
      fun g₁ g₂ hg₁ hg₂ => ⟨_, hIso_any g₁ g₂ hg₁ hg₂⟩,
      ?_, ?_, ?_, ?_⟩
    · -- Aut(trivial) ≅ 𝒪_S^×
      intro u hu
      let f : E_S → ℂ := fun s => u s I₀ f1CalibratedConePt
      have hfA : AnalyticOnNhd ℂ f S := hu.2 I₀ f1CalibratedConePt hF3_6.2.1
      have hf0 : ∀ s ∈ S, f s ≠ 0 := fun s hs => (hu.1 s hs).2.1 I₀ f1CalibratedConePt hF3_6.2.1
      have hu_eq : ∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, u s I x = f s := by
        intro s hs I x hx
        obtain ⟨c, ⟨_, hc_eq⟩, _⟩ := hF3_6.2.2.2.2.2.1 (u s) (hu.1 s hs)
        rw [hc_eq I x hx, ← hc_eq I₀ f1CalibratedConePt hF3_6.2.1]
      refine ⟨f, hfA, hf0, hu_eq, fun f' hf' s hs => ?_⟩
      exact (hf' s hs I₀ f1CalibratedConePt hF3_6.2.1).symm
    · -- Constant-in-x holomorphic f gives an iso
      intro f hfA hf0
      exact ⟨fun s hs => hF3_6.2.2.2.2.2.2.1 (f s) (hf0 s hs), fun _ _ _ => hfA⟩
    · -- Whole-parameter framing existence and uniqueness
      intro g₁ g₂ I_σ σ v₁ v₂ hg₁ hg₂ hFr1 hFr2 hIσ_loc
      let h0 : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ :=
        fun s I _ => g₁ s I I₀ (g4ConeBridgePt I) * (g₂ s I I₀ (g4ConeBridgePt I))⁻¹
      have hh0_iso : g4IsRelConeLocalSystemIso S g₁ g₂ h0 := hIso_any g₁ g₂ hg₁ hg₂
      let lam : E_S → ℂ := fun s => (v₁ s / v₂ s) * (h0 s (I_σ s) (σ s))⁻¹
      have hlam_ne : ∀ s ∈ S, lam s ≠ 0 := fun s hs =>
        mul_ne_zero (div_ne_zero (hFr1.2.1 s hs) (hFr2.2.1 s hs))
          (inv_ne_zero ((hh0_iso.1 s hs).2.1 (I_σ s) (σ s) (hFr1.1 s hs)))
      have hlamA : AnalyticOnNhd ℂ lam S := by
        intro s hs
        have hh0_at : AnalyticAt ℂ (fun s' => h0 s' (I_σ s') (σ s')) s := by
          have hbase : AnalyticAt ℂ (fun s' => h0 s' (I_σ s) (g4ConeBridgePt (I_σ s))) s :=
            hh0_iso.2 (I_σ s) (g4ConeBridgePt (I_σ s)) (sg3ConeBridge_mem (I_σ s)).2 s hs
          refine hbase.congr ?_
          filter_upwards [hIσ_loc s hs] with s' hs'
          simp [h0, hs']
        exact ((hFr1.2.2 s hs).div (hFr2.2.2 s hs) (hFr2.2.1 s hs)).mul
          (hh0_at.inv ((hh0_iso.1 s hs).2.1 (I_σ s) (σ s) (hFr1.1 s hs)))
      refine ⟨⟨fun s I x => lam s * h0 s I x, ?_, ?_⟩, ?_⟩
      · refine ⟨fun s hs => ⟨fun I x hx => ?_,
          fun I x hx => mul_ne_zero (hlam_ne s hs) ((hh0_iso.1 s hs).2.1 I x hx),
          fun I J x hx => by
            have h1 := (hh0_iso.1 s hs).2.2 I J x hx
            calc (lam s * h0 s I x) * g₂ s I J x = lam s * (h0 s I x * g₂ s I J x) := by ring
              _ = lam s * (g₁ s I J x * h0 s J x) := by rw [h1]
              _ = g₁ s I J x * (lam s * h0 s J x) := by ring⟩,
          fun I x hx s hs => (hlamA s hs).mul (hh0_iso.2 I x hx s hs)⟩
        exact ⟨1, zero_lt_one, fun _ _ _ => rfl⟩
      · intro s hs
        dsimp only [lam]
        have hv2 := hFr2.2.1 s hs
        have hh0ne := (hh0_iso.1 s hs).2.1 (I_σ s) (σ s) (hFr1.1 s hs)
        field_simp [hv2, hh0ne]
      · -- Uniqueness of whole-parameter framed comparison
        intro h₁ h₂ hh1 hF1_p hh2 hF2_p s hs I x hx
        let u : F1ConeCoverIdx → F1QuadricPt → ℂ := fun J y => h₁ s J y * (h₂ s J y)⁻¹
        have hu_iso : f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem u := by
          refine ⟨fun J y hy => ?_,
            fun J y hy => mul_ne_zero ((hh1.1 s hs).2.1 J y hy) (inv_ne_zero ((hh2.1 s hs).2.1 J y hy)),
            fun J K y ⟨hyJ, hyK⟩ => ?_⟩
          · obtain ⟨r1, hr1, hloc1⟩ := (hh1.1 s hs).1 J y hy
            obtain ⟨r2, hr2, hloc2⟩ := (hh2.1 s hs).1 J y hy
            exact ⟨min r1 r2, lt_min hr1 hr2, fun z hz hdist => by
              simp only [u, hloc1 z hz (lt_of_lt_of_le hdist (min_le_left _ _)),
                hloc2 z hz (lt_of_lt_of_le hdist (min_le_right _ _))]⟩
          · unfold f1TrivialConeLocalSystem
            rw [mul_one, one_mul]
            have h1 := (hh1.1 s hs).2.2 J K y ⟨hyJ, hyK⟩
            have h2 := (hh2.1 s hs).2.2 J K y ⟨hyJ, hyK⟩
            have hg2ne := (hg₂.2.1 s hs).2.1 J K y ⟨hyJ, hyK⟩
            have hh2J := (hh2.1 s hs).2.1 J y hyJ
            have hh2K := (hh2.1 s hs).2.1 K y hyK
            dsimp only [u]
            have h1' : h₁ s J y = g₁ s J K y * h₁ s K y * (g₂ s J K y)⁻¹ := by rw [← h1]; field_simp [hg2ne]
            have h2' : h₂ s J y = g₁ s J K y * h₂ s K y * (g₂ s J K y)⁻¹ := by rw [← h2]; field_simp [hg2ne]
            have hg1ne := (hg₁.2.1 s hs).2.1 J K y ⟨hyJ, hyK⟩
            rw [h1', h2']; field_simp [hg1ne, hg2ne, hh2K]
        have hu_fr : f1PreservesConeFrame (I_σ s) (σ s) 1 u := by
          refine ⟨one_ne_zero, ?_⟩
          rw [mul_one]; dsimp only [u]
          have h1 := hF1_p s hs; have h2 := hF2_p s hs
          have hv2 := hFr2.2.1 s hs
          have hh2s := (hh2.1 s hs).2.1 (I_σ s) (σ s) (hFr1.1 s hs)
          have heq12 : h₁ s (I_σ s) (σ s) = h₂ s (I_σ s) (σ s) :=
            mul_right_cancel₀ hv2 (h1.trans h2.symm)
          rw [heq12, mul_inv_cancel₀ hh2s]
        have hu1 := hF3_6.2.2.2.2.2.2.2 (I_σ s) (σ s) 1 u (hFr1.1 s hs) hu_iso hu_fr I x hx
        have hh2x := (hh2.1 s hs).2.1 I x hx
        dsimp only [u] at hu1
        calc h₁ s I x = h₁ s I x * (h₂ s I x)⁻¹ * h₂ s I x := by field_simp [hh2x]
          _ = 1 * h₂ s I x := by rw [hu1]
          _ = h₂ s I x := one_mul _
    · -- Framed automorphism of g is identically 1
      intro g I_σ σ v h hg hFr hh hPres s hs I x hx
      have hu_iso : f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem (h s) :=
        ⟨(hh.1 s hs).1, (hh.1 s hs).2.1, fun J K y hy => by
          unfold f1TrivialConeLocalSystem; rw [mul_one, one_mul]
          have h1 := (hh.1 s hs).2.2 J K y hy
          have hgne := (hg.2.1 s hs).2.1 J K y hy
          rw [mul_comm (g s J K y)] at h1
          exact mul_right_cancel₀ hgne h1⟩
      exact hF3_6.2.2.2.2.2.2.2 (I_σ s) (σ s) (v s) (h s) (hFr.1 s hs) hu_iso ⟨hFr.2.1 s hs, hPres s hs⟩ I x hx
  · -- (5.3) Prop G.4 bridge to buffered framed module comparisons F₁, F₂ on 𝒬̂ = 𝒪(-1,-1)^\times
    intro E_S _ _ S V_V0 V_V V_U0 V_U rZ_V0 rTheta_V0 rZ_V rTheta_V rZ_U0 rTheta_U0 rZ_U rTheta_U
      ψ ψInv τV τU T_op F₁ F₂ F₁Inv I_σ pt_σ d_fr r_fr v_src
      _hS hDom hChart hOvl hFrame s hs I d f hf
    -- Per-chart scalar c(I) with F₂ s I = c(I) • F₁ s I on W_U0 I via sg3BufferedScalar!
    have hEach : ∀ J : F1ConeCoverIdx, ∃ c : ℂ,
        ∀ d' g, g1ModIsAnalytic d' (g1ConeDom (V_V J)) g →
          g1ModEqOn (g1ConeDom (V_U0 J)) (F₂ s J g) (g1ModSmul c (F₁ s J g)) := by
      intro J
      obtain ⟨hVV0, hVV0c, hVV0ne, hVV, hVVsub, _hVU0, _hVU, hVUsub, hrZV0, hrTV0, hrZVle, hrTVle,
        _hrZU0, _hrTU0, _hrZUle, _hrTUle⟩ := hDom J
      obtain ⟨hF1s, hF1loc, hF2s, hF1Inv, hψInv, hF1R⟩ := hChart s hs J
      obtain ⟨c, _, hceq⟩ := sg3BufferedScalar hG1 hVV0 hVV0c hVV0ne hVV hVVsub hVUsub
        hrZV0 hrTV0 hrZVle hrTVle hF1s hF1loc hF1Inv hψInv hF1R hF2s
      exact ⟨c, hceq⟩
    choose c hc using hEach
    -- Overlapping charts share the exact same scalar c J = c_ov = c K via overlap sg3BufferedScalar!
    have hOvlEq : ∀ J K : F1ConeCoverIdx, (f1SkyConeSlitDom J ∩ f1SkyConeSlitDom K).Nonempty → c J = c K := by
      intro J K hne
      obtain ⟨V_Vov0, V_Vov, V_Uov0, _V_Uov, rZ_Vov0, rTheta_Vov0, _rZ_Vov, _rTheta_Vov,
        rZ_Uov0, rTheta_Uov0, _rZ_Uov, _rTheta_Uov,
        hVVov0, hVVov0c, hVVov0ne, hVVov, hVVov_sub, _hVVov_subJ,
        hVUov0, _hVUov, hVUov_sub, hVUov0_subJ, _hVUov_subJ,
        hrZVov0, hrTVov0, hrZVov_le, hrTVov_le,
        hrZUov0, hrTUov0, _hrZUov_le, _hrTUov_le,
        hF1ov, hF1ov_loc, hF2ov, hF1Inv_ov, hψInv_ov, hF1R_ov,
        hTA, hTunit, hτVA, hτUA, hτUloc, hτUsm, hEq1, hEq2,
        ⟨pt, hpt, hF1pt_ne⟩, ⟨qt, hqt, hτUne⟩⟩ := hOvl s hs J K hne
      obtain ⟨c_ov, _, hc_ov⟩ := sg3BufferedScalar hG1 hVVov0 hVVov0c hVVov0ne hVVov
        hVVov_sub hVUov_sub hrZVov0 hrTVov0 hrZVov_le hrTVov_le
        hF1ov hF1ov_loc hF1Inv_ov hψInv_ov hF1R_ov hF2ov
      have hVVJ_open : IsOpen (V_V J) := (hDom J).2.2.2.1
      have hVVK_open : IsOpen (V_V K) := (hDom K).2.2.2.1
      have hGenJ : g1ModIsAnalytic 0 (g1ConeDom (V_V J)) g1ModGen := (hG1.1.2.1 (V_V J) hVVJ_open).1
      have hGenOv : g1ModIsAnalytic 0 (g1ConeDom V_Vov) g1ModGen := (hG1.1.2.1 V_Vov hVVov).1
      have hGenK : g1ModIsAnalytic 0 (g1ConeDom (V_V K)) g1ModGen := (hG1.1.2.1 (V_V K) hVVK_open).1
      have hCJ_ov : c J = c_ov := by
        have h1 := hc J 0 g1ModGen hGenJ 0 pt (sg3ConeDom_mono hVUov0_subJ hpt)
        have h2 := hc_ov 0 g1ModGen hGenOv 0 pt hpt
        unfold g1ModSmul at h1 h2
        exact mul_right_cancel₀ hF1pt_ne (h1.symm.trans h2)
      have hCov_K : c_ov = c K := by
        have hLHS : F₂ s J (τV s J K g1ModGen) 0 qt.1 qt.2 =
            c_ov * g3ActDeg0 (T_op s J K) (τU s J K (F₁ s K g1ModGen)) 0 qt.1 qt.2 := by
          rw [hc_ov 0 _ hτVA 0 qt hqt]; unfold g1ModSmul; rw [hEq1 0 qt hqt]
        have hRHS : F₂ s J (τV s J K g1ModGen) 0 qt.1 qt.2 =
            c K * g3ActDeg0 (T_op s J K) (τU s J K (F₁ s K g1ModGen)) 0 qt.1 qt.2 := by
          rw [hEq2 0 qt hqt]
          have hF2K : g1ModEqOn (g1ConeDom (V_U0 K)) (F₂ s K g1ModGen) (g1ModSmul (c K) (F₁ s K g1ModGen)) :=
            hc K 0 g1ModGen hGenK
          have hτU_eq : g1ModEqOn (g1ConeDom V_Uov0) (τU s J K (F₂ s K g1ModGen))
              (g1ModSmul (c K) (τU s J K (F₁ s K g1ModGen))) := fun r' qt' hqt' =>
            (hτUloc _ _ hF2K r' qt' hqt').trans (hτUsm (c K) r' qt' hqt')
          have hG1_ov := hG1.2.2.2.1 V_Uov0 rZ_Uov0 rTheta_Uov0 hVUov0 hrZUov0 hrTUov0
          unfold g3ActDeg0
          rw [hG1_ov.2.1 0 (T_op s J K) (T_op s J K) _ _ (fun _ _ _ => rfl) hτU_eq 0 qt hqt,
              hG1_ov.2.2.2.2.2.2.1 0 0 (c K) (T_op s J K) _ hTA hτUA 0 qt hqt]
          rfl
        have hTval : g3ActDeg0 (T_op s J K) (τU s J K (F₁ s K g1ModGen)) 0 qt.1 qt.2 ≠ 0 := by
          unfold g3ActDeg0; rw [sg3Act_deg0_r0]
          have h1 : T_op s J K 0 ![0, qt.1 0, qt.1 1] ![1, 0, 0] = 1 :=
            hTunit.2 _ (sg3Embed_mem_tube hrZUov0 hrTUov0 hqt.1)
          rw [h1, one_mul]; exact hτUne
        exact mul_right_cancel₀ hTval (hLHS.symm.trans hRHS)
      exact hCJ_ov.trans hCov_K
    -- Connect I to I_σ s via the universal bridge point in chart I₀!
    have hEq_I0 : ∀ J : F1ConeCoverIdx, c J = c I₀ := fun J =>
      (hOvlEq I₀ J ⟨g4ConeBridgePt J, sg3ConeBridge_mem J⟩).symm
    have hCI : c I = c (I_σ s) := (hEq_I0 I).trans (hEq_I0 (I_σ s)).symm
    obtain ⟨hptσ, hvA, hvne, hveq⟩ := hFrame s hs
    have hCσ1 : c (I_σ s) = 1 := by
      have h1 := hc (I_σ s) d_fr (v_src s) hvA r_fr (pt_σ s) hptσ
      unfold g1ModSmul at h1
      have h2 : c (I_σ s) * F₁ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2 =
          1 * F₁ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2 := by
        rw [one_mul, ← h1]; exact hveq
      exact mul_right_cancel₀ hvne h2
    have hCI1 : c I = 1 := hCI.trans hCσ1
    intro r qt hqt
    have h1 := hc I d f hf r qt hqt
    rw [hCI1] at h1; simpa [g1ModSmul] using h1
  · -- (5.4) Single-point framing insufficiency contrast: h s _ _ = exp s
    refine ⟨fun s _ _ => Complex.exp s,
      ⟨fun s _ => hF3_6.2.2.2.2.2.2.1 (Complex.exp s) (Complex.exp_ne_zero s),
       fun _ _ _ s _ => Complex.differentiable_exp.differentiableOn.analyticAt Filter.univ_mem⟩,
      ⟨one_ne_zero, by simp⟩, ?_⟩
    intro h1
    have hreal : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hcast : ((Real.exp 1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa [Complex.ofReal_exp] using h1
    exact ne_of_gt hreal (Complex.ofReal_injective hcast)

/-- Constructive Stage-1 proof of Theorem G.3 and Proposition G.4 (`T_g_3_moving_modules_and_framing_v1`). -/
theorem S_g_3_moving_modules_and_framing_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG2b : T_g_2b_inter_engine_v1)
    (hG2 : T_g_2_tangent_transport_v1) :
    T_g_3_moving_modules_and_framing_v1 :=
  ⟨sg3Part1, sg3Part2 hF1, sg3Part3 hG1 hG2b hG2, sg3Part4 hF1 hG1 hG2b hG2, sg3Part5 hF3 hG1⟩

end ProjectiveTwistorEinsteinGerms.Cards
