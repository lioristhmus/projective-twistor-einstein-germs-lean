module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_affine_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.FinCases

/-!
# Proof of `T_5_7_calibrated_affine_equivalence_v1` (Proposition 5.7 Full Equivalence `ℭ_Λ ≃ 𝔖_Λ`)

Assembles Proposition 5.7 (the v1.1 manuscript, L1110–1124,
Appendices D.7–D.9 L3351–3544) for all numerical `Λ : ℂ` (including `Λ = 0`):
- Clause 1: Bidirectional equivalence `ℭ_Λ ≃ 𝔖_Λ` with BOTH actual inverse comparisons,
  fixed-mark comparability and `QMetFix ≃ QRayFix ≃ QCalFix` bijections, and Prop 8.1 chart match;
- Clause 2: Moving physical full-spin arrows on `ℭ_Λ`, moving base pullback admissibility,
  6D vertical rigidity, 5-way commuting `Equiv` bijections `Src ≃ QMet ≃ QRay ≃ QAff ≃ QCalAff`,
  and nontrivial central spin arrow `(id, (-1, -1)) ≠ (id, (1, 1))`;
- Clause 3: Antiholomorphic conjugation functoriality on `ℭ_Λ`, commutation with
  `rayToCalibratedAffine`, and the grand 5-way Lorentzian reality equivalence (`Λ : ℝ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### 0. Unified Antilinear Conjugation Calculus & `conjCalibratedAffineTuple` Functoriality -/

private structure CalAntiIso (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  toFun : E → E
  inv_self : ∀ x, toFun (toFun x) = x
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : ℂ) (x : E), toFun (c • x) = star c • toFun x
  norm_eq : ∀ x, ‖toFun x‖ = ‖x‖

private lemma CalAntiIso.map_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : CalAntiIso E) : J.toFun 0 = 0 := by
  have h := J.map_smul' 0 0
  simpa only [zero_smul, star_zero] using h

private lemma CalAntiIso.map_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : CalAntiIso E) (x y : E) : J.toFun (x - y) = J.toFun x - J.toFun y := by
  have h := J.map_add' (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma CalAntiIso.isometry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : CalAntiIso E) : Isometry J.toFun :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ← J.map_sub, J.norm_eq]

private lemma CalAntiIso.continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : CalAntiIso E) : Continuous J.toFun := J.isometry.continuous

private lemma CalAntiIso.tendsto_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : CalAntiIso E) (x : E) : Tendsto J.toFun (𝓝 (J.toFun x)) (𝓝 x) := by
  simpa only [J.inv_self] using (J.continuous.continuousAt (x := J.toFun x)).tendsto

private lemma CalAntiIso.preimage_preimage {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : CalAntiIso E) (s : Set E) : J.toFun ⁻¹' (J.toFun ⁻¹' s) = s := by
  ext x; simp only [mem_preimage, J.inv_self]

private def CalAntiIso.conjOp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) (L : E →L[ℂ] F) : E →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun v => J₂.toFun (L (J₁.toFun v))
      map_add' := fun u v => by rw [J₁.map_add', map_add, J₂.map_add']
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, J₁.map_smul', map_smul, J₂.map_smul', star_star] }
    ‖L‖ (fun v => by
      change ‖J₂.toFun (L (J₁.toFun v))‖ ≤ ‖L‖ * ‖v‖
      rw [J₂.norm_eq, ← J₁.norm_eq v]
      exact L.le_opNorm (J₁.toFun v))

private lemma CalAntiIso.conjOp_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) (L : E →L[ℂ] F) (v : E) :
    CalAntiIso.conjOp J₁ J₂ L v = J₂.toFun (L (J₁.toFun v)) := rfl

private lemma CalAntiIso.conjOp_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) (L : E →L[ℂ] F) :
    ‖CalAntiIso.conjOp J₁ J₂ L‖ = ‖L‖ := by
  have hle : ∀ (A : E →L[ℂ] F), ‖CalAntiIso.conjOp J₁ J₂ A‖ ≤ ‖A‖ := fun A =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => by
      rw [CalAntiIso.conjOp_apply, J₂.norm_eq, ← J₁.norm_eq v]
      exact A.le_opNorm (J₁.toFun v)
  have hinv : CalAntiIso.conjOp J₁ J₂ (CalAntiIso.conjOp J₁ J₂ L) = L := by
    apply ContinuousLinearMap.ext; intro v
    simp only [CalAntiIso.conjOp_apply, J₁.inv_self, J₂.inv_self]
  exact le_antisymm (hle L) (by simpa only [hinv] using hle (CalAntiIso.conjOp J₁ J₂ L))

private lemma CalAntiIso.hasFDerivAt_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) {f : E → F} {L : E →L[ℂ] F} {x : E}
    (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun y => J₂.toFun (f (J₁.toFun y))) (CalAntiIso.conjOp J₁ J₂ L) (J₁.toFun x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have hT : Tendsto J₁.toFun (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    simpa only [J₁.map_zero] using (J₁.continuous.continuousAt (x := (0 : E))).tendsto
  have hcomp := hf.comp_tendsto hT
  rw [Asymptotics.isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with h hh
  have hsub : J₂.toFun (f (J₁.toFun (J₁.toFun x + h))) - J₂.toFun (f (J₁.toFun (J₁.toFun x))) -
      CalAntiIso.conjOp J₁ J₂ L h =
      J₂.toFun (f (x + J₁.toFun h) - f x - L (J₁.toFun h)) := by
    rw [J₁.map_add', J₁.inv_self, J₂.map_sub, J₂.map_sub, CalAntiIso.conjOp_apply]
  rw [hsub, J₂.norm_eq, ← J₁.norm_eq h]
  exact hh

private lemma CalAntiIso.differentiableAt_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) {f : E → F} {x : E}
    (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun x) :=
  (CalAntiIso.hasFDerivAt_conj J₁ J₂ hf.hasFDerivAt).differentiableAt

private lemma CalAntiIso.fderiv_conj_uncond {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) (f : E → F) (x v : E) :
    fderiv ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun x) v =
      J₂.toFun (fderiv ℂ f x (J₁.toFun v)) := by
  by_cases hf : DifferentiableAt ℂ f x
  · rw [(CalAntiIso.hasFDerivAt_conj J₁ J₂ hf.hasFDerivAt).fderiv]; rfl
  · have hnot : ¬ DifferentiableAt ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun x) := by
      intro hdiff
      have h2 := CalAntiIso.differentiableAt_conj J₁ J₂ hdiff
      have hfun : (fun z => J₂.toFun (J₂.toFun (f (J₁.toFun (J₁.toFun z))))) = f := by
        funext z; rw [J₁.inv_self, J₂.inv_self]
      rw [hfun, J₁.inv_self] at h2
      exact hf h2
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]
    simp only [zero_apply, J₂.map_zero]

private lemma CalAntiIso.hasFDerivWithinAt_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) {f : E → F} {L : E →L[ℂ] F} {U : Set E} {x : E}
    (hf : HasFDerivWithinAt f L U x) :
    HasFDerivWithinAt (fun y => J₂.toFun (f (J₁.toFun y))) (CalAntiIso.conjOp J₁ J₂ L)
      (J₁.toFun ⁻¹' U) (J₁.toFun x) := by
  rw [hasFDerivWithinAt_iff_isLittleO] at hf ⊢
  have hT : Tendsto J₁.toFun (𝓝[J₁.toFun ⁻¹' U] (J₁.toFun x)) (𝓝[U] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((J₁.tendsto_nhds x).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hy => hy)
  have hcomp := hf.comp_tendsto hT
  rw [Asymptotics.isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with y hy
  have hsub1 : J₂.toFun (f (J₁.toFun y)) - J₂.toFun (f (J₁.toFun (J₁.toFun x))) -
      CalAntiIso.conjOp J₁ J₂ L (y - J₁.toFun x) =
      J₂.toFun (f (J₁.toFun y) - f x - L (J₁.toFun y - x)) := by
    rw [J₁.inv_self, J₂.map_sub, J₂.map_sub, CalAntiIso.conjOp_apply, J₁.map_sub, J₁.inv_self]
  have hsub2 : ‖y - J₁.toFun x‖ = ‖J₁.toFun y - x‖ := by
    rw [← J₁.norm_eq (y - J₁.toFun x), J₁.map_sub, J₁.inv_self]
  rw [hsub1, J₂.norm_eq, hsub2]
  exact hy

private lemma CalAntiIso.differentiableOn_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) {f : E → F} {U : Set E}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun ⁻¹' U) := by
  intro y hy
  have h1 := CalAntiIso.hasFDerivWithinAt_conj J₁ J₂ (hf (J₁.toFun y) hy).hasFDerivWithinAt
  rw [J₁.inv_self] at h1
  exact h1.differentiableWithinAt

private abbrev cal_antiC : CalAntiIso ℂ :=
  ⟨star, star_star, star_add, fun c z => by simp [smul_eq_mul], norm_star⟩

private lemma cal_conjVec_inv {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma cal_conjVec_zero {n : ℕ} : conjVec (0 : Fin n → ℂ) = 0 := by
  funext k; exact star_zero (R := ℂ)

private lemma cal_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext a; exact star_zero (R := ℂ)

private abbrev cal_antiVec (n : ℕ) : CalAntiIso (Fin n → ℂ) where
  toFun := conjVec
  inv_self := cal_conjVec_inv
  map_add' x y := by funext k; exact star_add (x k) (y k)
  map_smul' c x := by funext k; simp [conjVec]
  norm_eq x := by
    rw [Pi.norm_def, Pi.norm_def]; congr 1
    exact Finset.sup_congr rfl fun k _ => by simp [conjVec]

private abbrev cal_antiMPt : CalAntiIso MPt where
  toFun := LorentzWavePair.sigma
  inv_self := LorentzWavePair.sigma_sigma
  map_add' x y := by funext a; exact star_add (x a.swap) (y a.swap)
  map_smul' c x := by funext a; simp [LorentzWavePair.sigma]
  norm_eq x := by
    rw [Pi.norm_def, Pi.norm_def]; congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun a _ => ?_
      have h1 : ‖LorentzWavePair.sigma x a‖₊ = ‖x a.swap‖₊ := nnnorm_star _
      rw [h1]; exact Finset.le_sup (f := fun b : Index => ‖x b‖₊) (Finset.mem_univ a.swap)
    · refine Finset.sup_le fun a _ => ?_
      have h1 : ‖x a‖₊ = ‖LorentzWavePair.sigma x a.swap‖₊ := by
        change ‖x a‖₊ = ‖star (x a.swap.swap)‖₊; rw [Prod.swap_swap, nnnorm_star]
      rw [h1]; exact Finset.le_sup (f := fun b : Index => ‖LorentzWavePair.sigma x b‖₊) (Finset.mem_univ a.swap)

private lemma cal_conjAngular_inv (z : ℂ × ℂ) : conjAngular (conjAngular z) = z := by
  rcases z with ⟨z₁, z₂⟩; simp [conjAngular]

private abbrev cal_antiAng : CalAntiIso (ℂ × ℂ) where
  toFun := conjAngular
  inv_self := cal_conjAngular_inv
  map_add' z w := by rcases z with ⟨z₁, z₂⟩; rcases w with ⟨w₁, w₂⟩; simp [conjAngular]
  map_smul' c z := by rcases z with ⟨z₁, z₂⟩; simp [conjAngular]
  norm_eq z := by rcases z with ⟨z₁, z₂⟩; simp only [conjAngular, Prod.norm_def, norm_star, max_comm]

private abbrev cal_antiProd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : CalAntiIso E) (J₂ : CalAntiIso F) : CalAntiIso (E × F) where
  toFun p := (J₁.toFun p.1, J₂.toFun p.2)
  inv_self p := by simp [J₁.inv_self, J₂.inv_self]
  map_add' p q := by simp [J₁.map_add', J₂.map_add']
  map_smul' c p := by simp [J₁.map_smul', J₂.map_smul']
  norm_eq p := by simp [Prod.norm_def, J₁.norm_eq, J₂.norm_eq]

private abbrev cal_antiInc : CalAntiIso (MPt × (ℂ × ℂ)) := cal_antiProd cal_antiMPt cal_antiAng

private abbrev cal_antiMat2 : CalAntiIso (Fin 2 → Fin 2 → ℂ) where
  toFun M a b := star (M a b)
  inv_self M := by funext a b; exact star_star (M a b)
  map_add' M N := by funext a b; exact star_add (M a b) (N a b)
  map_smul' c M := by funext a b; simp [smul_eq_mul]
  norm_eq M := by
    rw [Pi.norm_def, Pi.norm_def]; congr 1
    refine Finset.sup_congr rfl fun a _ => ?_
    rw [Pi.nnnorm_def, Pi.nnnorm_def]
    exact Finset.sup_congr rfl fun b _ => nnnorm_star (M a b)

private lemma cal_conjCLM_apply {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    conjCLM L v = star (L (conjVec v)) := by
  have hv : conjVec v = ∑ k : Fin n, star (v k) • Pi.single (M := fun _ : Fin n => ℂ) k (1 : ℂ) := by
    funext j; simp [conjVec, Finset.sum_apply, Pi.single_apply]
  have hL : L (conjVec v) = ∑ k : Fin n, star (v k) * L (Pi.single (M := fun _ : Fin n => ℂ) k (1 : ℂ)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  rw [hL, star_sum]
  simp only [conjCLM, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [star_mul, star_star]

private abbrev cal_antiCLM (n : ℕ) : CalAntiIso ((Fin n → ℂ) →L[ℂ] ℂ) where
  toFun := conjCLM
  inv_self L := ContinuousLinearMap.ext fun v => by
    rw [cal_conjCLM_apply, cal_conjCLM_apply, cal_conjVec_inv, star_star]
  map_add' L₁ L₂ := ContinuousLinearMap.ext fun v => by
    simp only [add_apply, cal_conjCLM_apply, star_add]
  map_smul' c L := ContinuousLinearMap.ext fun v => by
    simp only [smul_apply, cal_conjCLM_apply, smul_eq_mul, star_mul, mul_comm]
  norm_eq L := by
    have hEq : conjCLM L = CalAntiIso.conjOp (cal_antiVec n) cal_antiC L :=
      ContinuousLinearMap.ext fun v => cal_conjCLM_apply L v
    rw [hEq]; exact CalAntiIso.conjOp_norm (cal_antiVec n) cal_antiC L

private lemma cal_analyticAt_conj_C {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hOsg : T_holo_osgood) (J₁ : CalAntiIso E)
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => star (f (J₁.toFun y))) (J₁.toFun x) := by
  obtain ⟨W, hW_sub, hW_open, hx_W⟩ := _root_.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hDiff' := CalAntiIso.differentiableOn_conj J₁ cal_antiC
    (fun z hz => (hW_sub z hz).differentiableAt.differentiableWithinAt)
  exact hOsg E (J₁.toFun ⁻¹' W) (fun y => star (f (J₁.toFun y)))
    (hW_open.preimage J₁.continuous) hDiff' (J₁.toFun x)
    (by change J₁.toFun (J₁.toFun x) ∈ W; rwa [J₁.inv_self])

private lemma cal_analyticAt_conj_MPt (hOsg : T_holo_osgood) {f : MPt → MPt} {x : MPt}
    (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => LorentzWavePair.sigma (f (LorentzWavePair.sigma y)))
      (LorentzWavePair.sigma x) := by
  have hcomp : ∀ a : Index,
      AnalyticAt ℂ (fun y => star (f (LorentzWavePair.sigma y) a.swap)) (LorentzWavePair.sigma x) :=
    fun a => cal_analyticAt_conj_C hOsg cal_antiMPt
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a.swap).analyticAt (f x)).comp hf)
  have hsum : (fun y => LorentzWavePair.sigma (f (LorentzWavePair.sigma y))) =
      fun y => ∑ a : Index, star (f (LorentzWavePair.sigma y) a.swap) • Pi.single (M := fun _ : Index => ℂ) a (1 : ℂ) := by
    funext y b; simp [LorentzWavePair.sigma, Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ => (hcomp a).smul analyticAt_const

private lemma cal_deriv_conj {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₂ : CalAntiIso F) (f : ℂ → F) (u : ℂ) :
    deriv (fun t => J₂.toFun (f (star t))) u = J₂.toFun (deriv f (star u)) := by
  have h := CalAntiIso.fderiv_conj_uncond cal_antiC J₂ f (star u) 1
  simp only [star_star, star_one] at h
  change fderiv ℂ (fun t => J₂.toFun (f (star t))) u 1 = J₂.toFun (fderiv ℂ f (star u) 1)
  exact h

private lemma cal_iteratedDeriv_conj {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₂ : CalAntiIso F) (n : ℕ) (f : ℂ → F) (u : ℂ) :
    iteratedDeriv n (fun t => J₂.toFun (f (star t))) u = J₂.toFun (iteratedDeriv n f (star u)) := by
  induction n generalizing u with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => J₂.toFun (f (star t))) =
        fun t => J₂.toFun (iteratedDeriv k f (star t)) := funext fun t => ih t
    rw [hfun]
    exact cal_deriv_conj J₂ (iteratedDeriv k f) u

private lemma cal_tendsto_sigma_zero :
    Tendsto LorentzWavePair.sigma (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
  have h := cal_antiMPt.tendsto_nhds 0
  dsimp only [cal_antiMPt] at h
  rwa [cal_sigma_zero] at h

private lemma cal_conjAtlasPt_inv {ι : Type} {n : ℕ} (p : ι × (Fin n → ℂ)) :
    conjAtlasPt (conjAtlasPt p) = p := by
  rcases p with ⟨i, y⟩; simp only [conjAtlasPt, cal_conjVec_inv]

private lemma cal_atlasInChart_conj {ι : Type} {n : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {j : ι} :
    AtlasInChart (fun i k => conjVec ⁻¹' O i k) (conjAtlasPt p) j ↔ AtlasInChart O p j := by
  change conjVec (conjVec p.2) ∈ O p.1 j ↔ p.2 ∈ O p.1 j; rw [cal_conjVec_inv]

private lemma cal_atlasCoord_conj {ι : Type} {n : ℕ}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (p : ι × (Fin n → ℂ)) (j : ι) :
    atlasCoord (fun i k y => conjVec (φ i k (conjVec y))) (conjAtlasPt p) j =
      conjVec (atlasCoord φ p j) := by
  change conjVec (φ p.1 j (conjVec (conjVec p.2))) = conjVec (φ p.1 j p.2); rw [cal_conjVec_inv]

private lemma cal_atlasSame_conj {ι : Type} {n : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {p q : ι × (Fin n → ℂ)} :
    AtlasSame (fun i k => conjVec ⁻¹' O i k) (fun i k y => conjVec (φ i k (conjVec y)))
      (conjAtlasPt p) (conjAtlasPt q) ↔ AtlasSame O φ p q := by
  change (conjVec (conjVec p.2) ∈ O p.1 q.1 ∧ conjVec (φ p.1 q.1 (conjVec (conjVec p.2))) = conjVec q.2) ↔
    (p.2 ∈ O p.1 q.1 ∧ φ p.1 q.1 p.2 = q.2)
  rw [cal_conjVec_inv]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa only [cal_conjVec_inv] using congrArg conjVec h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, congrArg conjVec h2⟩⟩

private lemma cal_atlasIn_conj {ι : Type} {n : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} :
    AtlasIn (fun i k => conjVec ⁻¹' O i k) (fun i k y => conjVec (φ i k (conjVec y)))
      (conjAtlasSets V) (conjAtlasPt p) ↔ AtlasIn O φ V p := by
  constructor
  · rintro ⟨q, hs, hq⟩
    exact ⟨conjAtlasPt q, cal_atlasSame_conj.mp (by rwa [cal_conjAtlasPt_inv]), hq⟩
  · rintro ⟨q, hs, hq⟩
    exact ⟨conjAtlasPt q, cal_atlasSame_conj.mpr hs, by change conjVec (conjVec q.2) ∈ V q.1; rwa [cal_conjVec_inv]⟩

private lemma cal_atlasMapsTo_conj {ι κ : Type} {n m : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {O' : κ → κ → Set (Fin m → ℂ)} {φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    {p : ι × (Fin n → ℂ)} {q : κ × (Fin m → ℂ)} :
    AtlasMapsTo (fun i k => conjVec ⁻¹' O i k) (fun i k y => conjVec (φ i k (conjVec y)))
      (fun i k => conjVec ⁻¹' O' i k) (fun i k y => conjVec (φ' i k (conjVec y)))
      (conjAtlasSets V) (fun r => conjAtlasPt (f (conjAtlasPt r)))
      (conjAtlasPt p) (conjAtlasPt q) ↔
    AtlasMapsTo O φ O' φ' V f p q := by
  constructor
  · rintro ⟨p₀, hs1, hp0V, hs2⟩
    exact ⟨conjAtlasPt p₀, cal_atlasSame_conj.mp (by rwa [cal_conjAtlasPt_inv]), hp0V, cal_atlasSame_conj.mp hs2⟩
  · rintro ⟨p₀, hs1, hp0V, hs2⟩
    refine ⟨conjAtlasPt p₀, cal_atlasSame_conj.mpr hs1,
      by change conjVec (conjVec p₀.2) ∈ V p₀.1; rwa [cal_conjVec_inv], ?_⟩
    dsimp only; rw [cal_conjAtlasPt_inv]; exact cal_atlasSame_conj.mpr hs2

private lemma cal_atlasNbhd_conj {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {S : Set (ι × (Fin 5 → ℂ))}
    (hV : IsAtlasNbhd U O φ V S) :
    IsAtlasNbhd (conjAtlasSets U) (fun i j => conjVec ⁻¹' O i j)
      (fun i j y => conjVec (φ i j (conjVec y)))
      (conjAtlasSets V) (conjAtlasPt ⁻¹' S) := by
  refine ⟨fun i => ⟨(hV.1 i).1.preimage (cal_antiVec 5).continuous, fun _ hy => (hV.1 i).2 hy⟩, ?_⟩
  intro p hp
  have hIn : AtlasIn O φ V (conjAtlasPt p) := hV.2 (conjAtlasPt p) hp
  have h1 := cal_atlasIn_conj.mpr hIn
  rwa [cal_conjAtlasPt_inv] at h1

private lemma cal_atlasMapOn_conj {ι κ : Type}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {O' : κ → κ → Set (Fin 5 → ℂ)} {φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    (hf : IsAtlasMapOn O φ O' φ' V f) :
    IsAtlasMapOn (fun i j => conjVec ⁻¹' O i j) (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i j => conjVec ⁻¹' O' i j) (fun i j y => conjVec (φ' i j (conjVec y)))
      (conjAtlasSets V) (fun r => conjAtlasPt (f (conjAtlasPt r))) := by
  refine ⟨fun p q hp hq hs => ?_, fun p hp => ?_⟩
  · have hs' : AtlasSame O φ (conjAtlasPt p) (conjAtlasPt q) :=
      cal_atlasSame_conj.mp (by simpa only [cal_conjAtlasPt_inv] using hs)
    exact cal_atlasSame_conj.mpr (hf.1 (conjAtlasPt p) (conjAtlasPt q) hp hq hs')
  · obtain ⟨j, hjEv, hjD⟩ := hf.2 (conjAtlasPt p) hp
    refine ⟨j, ?_, ?_⟩
    · have hT := (cal_antiVec 5).tendsto_nhds (conjVec p.2)
      dsimp only [cal_antiVec] at hT
      rw [cal_conjVec_inv] at hT
      filter_upwards [hT.eventually hjEv] with u hu
      exact cal_atlasInChart_conj.mpr hu
    · have hd := CalAntiIso.differentiableAt_conj (cal_antiVec 5) (cal_antiVec 5) hjD
      dsimp only [cal_antiVec, conjAtlasPt] at hd
      rw [cal_conjVec_inv] at hd
      have hfun : (fun u => conjVec (atlasCoord φ' (f (p.1, conjVec u)) j)) =
          fun u => atlasCoord (fun i k y => conjVec (φ' i k (conjVec y)))
            (conjAtlasPt (f (conjAtlasPt (p.1, u)))) j := funext fun u => (cal_atlasCoord_conj _ j).symm
      rwa [hfun] at hd

private lemma cal_skyKod_conj {ι : Type}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    (x v : MPt) (a b : Bool) (z : ℂ × ℂ) (j : ι) :
    skyKod (fun i k y => conjVec (φ i k (conjVec y)))
      (fun i y => conjCLM (α i (conjVec y)))
      (fun x' a' b' z' => conjAtlasPt (Q (LorentzWavePair.sigma x') b' a' (conjAngular z')))
      x v a b z j =
    star (skyKod φ α Q (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) b a (conjAngular z) j) := by
  unfold skyKod
  have hfun : (fun x' => atlasCoord (fun i k y => conjVec (φ i k (conjVec y)))
      (conjAtlasPt (Q (LorentzWavePair.sigma x') b a (conjAngular z))) j) =
      fun x' => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma x') b a (conjAngular z)) j) :=
    funext fun x' => cal_atlasCoord_conj _ j
  rw [hfun]
  have hf := CalAntiIso.fderiv_conj_uncond cal_antiMPt (cal_antiVec 5)
    (fun x' => atlasCoord φ (Q x' b a (conjAngular z)) j) (LorentzWavePair.sigma x) v
  dsimp only [cal_antiMPt, cal_antiVec] at hf
  rw [LorentzWavePair.sigma_sigma] at hf
  dsimp only
  rw [cal_atlasCoord_conj, cal_conjVec_inv, hf, cal_conjCLM_apply, cal_conjVec_inv]

private lemma cal_sigmaMatrix_metric :
    LorentzWavePair.sigmaMatrix FixedTangent.metric = FixedTangent.metric := by
  ext a b
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [LorentzWavePair.sigmaMatrix, FixedTangent.metric, epsilonLower]

private lemma cal_rayKodModel_conj (lam π : Fin 2 → ℂ) (v : MPt) :
    star (rayKodModel lam π (LorentzWavePair.sigma v)) =
      rayKodModel (conjVec π) (conjVec lam) v := by
  unfold rayKodModel
  rw [star_sum]
  let e : Index ≃ Index := Equiv.prodComm (Fin 2) (Fin 2)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [star_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hm : star (FixedTangent.metric (e p) (e q)) = FixedTangent.metric p q :=
    congrFun (congrFun cal_sigmaMatrix_metric p) q
  have hv : star (LorentzWavePair.sigma v (e p)) = v p := by
    change star (star (v (e p).swap)) = v p; rw [star_star]; rfl
  change star (FixedTangent.metric (e p) (e q) * (lam (e q).1 * π (e q).2) *
      LorentzWavePair.sigma v (e p)) =
    FixedTangent.metric p q * (star (π q.1) * star (lam q.2)) * v p
  rw [star_mul, star_mul, star_mul, hm, hv]
  change v p * (star (π q.1) * star (lam q.2) * FixedTangent.metric p q) = _
  ring

private lemma cal_metricPair_conj (M : Matrix Index Index ℂ) (v u : MPt) :
    metricPair (LorentzWavePair.sigmaMatrix M) v u =
      star (metricPair M (LorentzWavePair.sigma v) (LorentzWavePair.sigma u)) := by
  simp only [metricPair, Matrix.mulVec, dotProduct, LorentzWavePair.sigmaMatrix]
  let e : Index ≃ Index := Equiv.prodComm (Fin 2) (Fin 2)
  conv_rhs => rw [star_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hv : star (LorentzWavePair.sigma v (e p)) = v p := by
    change star (star (v (e p).swap)) = v p; rw [star_star]; rfl
  conv_rhs => rw [star_mul, hv, mul_comm, star_sum, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have hu : star (LorentzWavePair.sigma u (e q)) = u q := by
    change star (star (u (e q).swap)) = u q; rw [star_star]; rfl
  rw [star_mul, hu, mul_comm]; rfl

private lemma cal_sigmaMatrix_det (M : Matrix Index Index ℂ) :
    (LorentzWavePair.sigmaMatrix M).det = star M.det := by
  let e : Index ≃ Index := Equiv.prodComm (Fin 2) (Fin 2)
  have hEq : LorentzWavePair.sigmaMatrix M = Matrix.reindex e e (M.map (starRingEnd ℂ)) := by
    ext p q; rfl
  rw [hEq, Matrix.det_reindex_self]
  exact (RingHom.map_det (starRingEnd ℂ) M).symm

private lemma cal_conjMat_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j; simp only [conjMat, Matrix.mul_apply, star_sum, star_mul, mul_comm]

private lemma cal_conjMat_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (conjMat A).det = star A.det :=
  (RingHom.map_det (starRingEnd ℂ) A).symm

private lemma cal_conjMat_inv_mat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) :
    (conjMat A)⁻¹ = conjMat A⁻¹ := by
  have h1 : conjMat A * conjMat A⁻¹ = 1 := by
    rw [← cal_conjMat_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]
    ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]
  exact Matrix.inv_eq_right_inv h1

private lemma cal_skyIncidence_conj {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    (hInc : IsSkyIncidence U O φ α c Q) :
    IsSkyIncidence (conjAtlasSets U) (fun i j => conjVec ⁻¹' O i j)
      (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i y => conjCLM (α i (conjVec y))) (fun i j y => star (c i j (conjVec y)))
      (fun x a b z => conjAtlasPt (Q (LorentzWavePair.sigma x) b a (conjAngular z))) := by
  obtain ⟨⟨hUopen, hO, hdiag, hdiff, hmaps, hinv, hcoc, hhaus⟩,
    ⟨⟨hcdiff, hcdiag, hccoc⟩, hαdiff, hαnz, hnondeg, hpull⟩, ⟨W, hW, hHol⟩, hSky⟩ := hInc
  have hc : Continuous (conjVec (N := 5)) := (cal_antiVec 5).continuous
  have hAt' : IsHoloAtlas 5 (conjAtlasSets U) (fun i j => conjVec ⁻¹' O i j)
      (fun i j y => conjVec (φ i j (conjVec y))) := by
    refine ⟨fun i => (hUopen i).preimage hc,
      fun i j => ⟨(hO i j).1.preimage hc, fun _ hy => (hO i j).2 hy⟩,
      fun i => ⟨by change conjVec ⁻¹' O i i = conjVec ⁻¹' U i; rw [(hdiag i).1], fun x hx => by
        change conjVec (φ i i (conjVec x)) = x; rw [(hdiag i).2 (conjVec x) hx, cal_conjVec_inv]⟩,
      fun i j => CalAntiIso.differentiableOn_conj (cal_antiVec 5) (cal_antiVec 5) (hdiff i j),
      fun i j x hx => by change conjVec (conjVec (φ i j (conjVec x))) ∈ O j i; rw [cal_conjVec_inv]; exact hmaps i j hx,
      fun i j x hx => by change conjVec (φ j i (conjVec (conjVec (φ i j (conjVec x))))) = x; rw [cal_conjVec_inv, hinv i j _ hx, cal_conjVec_inv],
      fun i j l x hx hjl => by
        change conjVec (conjVec (φ i j (conjVec x))) ∈ O j l at hjl; rw [cal_conjVec_inv] at hjl
        obtain ⟨h1, h2⟩ := hcoc i j l _ hx hjl
        exact ⟨h1, by change conjVec (φ j l (conjVec (conjVec (φ i j (conjVec x))))) = conjVec (φ i l (conjVec x)); rw [cal_conjVec_inv, h2]⟩,
      fun i j x hx y hy ⟨s, hsO, hsx, hsy⟩ => ?_⟩
    have h3 : Tendsto (fun m => φ i j (conjVec (s m))) atTop (𝓝 (conjVec y)) :=
      ((hc.continuousAt (x := y)).tendsto.comp hsy).congr fun m => cal_conjVec_inv _
    obtain ⟨hmem, heq⟩ := hhaus i j (conjVec x) hx (conjVec y) hy
      ⟨fun m => conjVec (s m), hsO, (hc.continuousAt (x := x)).tendsto.comp hsx, h3⟩
    exact ⟨hmem, by change conjVec (φ i j (conjVec x)) = y; rw [heq, cal_conjVec_inv]⟩
  have hCt' : IsHoloContact (conjAtlasSets U) (fun i j => conjVec ⁻¹' O i j)
      (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i y => conjCLM (α i (conjVec y))) (fun i j y => star (c i j (conjVec y))) := by
    refine ⟨⟨fun i j => CalAntiIso.differentiableOn_conj (cal_antiVec 5) cal_antiC (hcdiff i j),
        fun i x hx => by dsimp only; rw [hcdiag i (conjVec x) hx, star_one],
        fun i j l x hx hjl => by
          change conjVec (conjVec (φ i j (conjVec x))) ∈ O j l at hjl; rw [cal_conjVec_inv] at hjl
          change star (c j l (conjVec (conjVec (φ i j (conjVec x))))) * star (c i j (conjVec x)) =
            star (c i l (conjVec x))
          rw [cal_conjVec_inv, ← star_mul, mul_comm, hccoc i j l _ hx hjl]⟩,
      fun i => CalAntiIso.differentiableOn_conj (cal_antiVec 5) (cal_antiCLM 5) (hαdiff i),
      fun i x hx hz => hαnz i (conjVec x) hx (ContinuousLinearMap.ext fun w => by
        have h1 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] ℂ => L (conjVec w)) hz
        rw [cal_conjCLM_apply, cal_conjVec_inv] at h1
        simpa only [zero_apply, star_eq_zero] using h1),
      fun i x hx v hv hdv => ?_,
      fun i j x hx v => ?_⟩
    · have hv' : α i (conjVec x) (conjVec v) = 0 := star_eq_zero.mp (by rwa [cal_conjCLM_apply] at hv)
      have hzero : conjVec v = 0 := hnondeg i (conjVec x) hx (conjVec v) hv' fun w hw => by
        have hw' : conjCLM (α i (conjVec x)) (conjVec w) = 0 := by rw [cal_conjCLM_apply, cal_conjVec_inv, hw, star_zero]
        have hfd := hdv (conjVec w) hw'
        have hform : formDeriv (fun y => conjCLM (α i (conjVec y))) x v (conjVec w) =
            star (formDeriv (α i) (conjVec x) (conjVec v) w) := by
          unfold formDeriv
          have hf1 := CalAntiIso.fderiv_conj_uncond (cal_antiVec 5) (cal_antiCLM 5) (α i) (conjVec x) v
          have hf2 := CalAntiIso.fderiv_conj_uncond (cal_antiVec 5) (cal_antiCLM 5) (α i) (conjVec x) (conjVec w)
          dsimp only [cal_antiVec, cal_antiCLM] at hf1 hf2
          rw [cal_conjVec_inv] at hf1 hf2; rw [hf1, hf2]
          change conjCLM (fderiv ℂ (α i) (conjVec x) (conjVec v)) (conjVec w) -
              conjCLM (fderiv ℂ (α i) (conjVec x) (conjVec (conjVec w))) v = _
          rw [cal_conjCLM_apply, cal_conjCLM_apply, cal_conjVec_inv, star_sub]
        rw [hform] at hfd; exact star_eq_zero.mp hfd
      simpa only [cal_conjVec_inv, cal_conjVec_zero] using congrArg conjVec hzero
    · have hf := CalAntiIso.fderiv_conj_uncond (cal_antiVec 5) (cal_antiVec 5) (φ i j) (conjVec x) v
      dsimp only [cal_antiVec] at hf
      rw [cal_conjVec_inv] at hf
      change conjCLM (α j (conjVec (conjVec (φ i j (conjVec x)))))
          (fderiv ℂ (fun y => conjVec (φ i j (conjVec y))) x v) =
        star (c i j (conjVec x)) * conjCLM (α i (conjVec x)) v
      rw [cal_conjVec_inv, hf, cal_conjCLM_apply, cal_conjVec_inv, cal_conjCLM_apply,
        hpull i j (conjVec x) hx (conjVec v), star_mul, mul_comm]
  have hP1Same : ∀ {a a' : Bool} {w w' : ℂ}, P1Same a w a' w' → P1Same a (star w) a' (star w') := by
    intro a a' w w' h
    rcases h with ⟨rfl, rfl⟩ | ⟨hne, hw, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne, star_ne_zero.mpr hw, star_inv₀ w⟩
  have hLineSec : ∀ {x : MPt} {k l : ℤ} {s : Bool → Bool → ℂ × ℂ → ι → ℂ},
      IsSkyLineSection O φ c (Q x) k l s →
      IsSkyLineSection (fun i j => conjVec ⁻¹' O i j) (fun i j y => conjVec (φ i j (conjVec y)))
        (fun i j y => star (c i j (conjVec y)))
        (fun a b z => conjAtlasPt (Q x b a (conjAngular z))) l k
        (fun a b z i => star (s b a (conjAngular z) i)) := by
    intro x k l s ⟨hdiffS, htr, hz1, hz2⟩
    refine ⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi1 hi2 => ?_, fun a z i hz hi1 hi2 => ?_⟩
    · have hd := CalAntiIso.differentiableOn_conj cal_antiAng cal_antiC (hdiffS b a i)
      dsimp only [cal_antiAng, cal_antiC] at hd
      have hset : conjAngular ⁻¹' {z | AtlasInChart O (Q x b a z) i} =
          {z | AtlasInChart (fun p q => conjVec ⁻¹' O p q) (conjAtlasPt (Q x b a (conjAngular z))) i} :=
        Set.ext fun z => cal_atlasInChart_conj.symm
      rwa [hset] at hd
    · dsimp only
      rw [cal_atlasCoord_conj, cal_conjVec_inv,
        htr b a (conjAngular z) i j (cal_atlasInChart_conj.mp hi) (cal_atlasInChart_conj.mp hj),
        star_mul, mul_comm]
    · have h1 := hz2 b (conjAngular z) i (star_ne_zero.mpr hz) (cal_atlasInChart_conj.mp hi1)
        (by have h := cal_atlasInChart_conj.mp hi2; simpa only [conjAngular, star_inv₀] using h)
      have h2 := congrArg star h1
      simp only [conjAngular, star_mul, star_zpow₀, star_star, star_inv₀, mul_comm] at h2 ⊢; exact h2
    · have h1 := hz1 a (conjAngular z) i (star_ne_zero.mpr hz) (cal_atlasInChart_conj.mp hi1)
        (by have h := cal_atlasInChart_conj.mp hi2; simpa only [conjAngular, star_inv₀] using h)
      have h2 := congrArg star h1
      simp only [conjAngular, star_mul, star_zpow₀, star_star, star_inv₀, mul_comm] at h2 ⊢; exact h2
  refine ⟨hAt', hCt', ?_, ?_⟩
  · refine ⟨LorentzWavePair.sigma ⁻¹' W, cal_tendsto_sigma_zero.eventually hW, fun a b ⟨x, z⟩ hp => ?_⟩
    obtain ⟨j, hj1, hj2⟩ := hHol b a (LorentzWavePair.sigma x, conjAngular z) ⟨hp.1, mem_univ _⟩
    refine ⟨j, ?_, ?_⟩
    · have hT := cal_antiInc.tendsto_nhds (LorentzWavePair.sigma x, conjAngular z)
      rw [show cal_antiInc.toFun (LorentzWavePair.sigma x, conjAngular z) = (x, z) by
        simp [LorentzWavePair.sigma_sigma, conjAngular]] at hT
      filter_upwards [hT.eventually hj1] with q hq; exact cal_atlasInChart_conj.mpr hq
    · have hd := CalAntiIso.differentiableAt_conj cal_antiInc (cal_antiVec 5) hj2
      dsimp only [cal_antiInc, cal_antiProd, cal_antiMPt, cal_antiAng, cal_antiVec] at hd
      rw [LorentzWavePair.sigma_sigma, cal_conjAngular_inv] at hd
      have hfun : (fun q : MPt × (ℂ × ℂ) => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma q.1) b a (conjAngular q.2)) j)) =
          fun q => atlasCoord (fun i k u => conjVec (φ i k (conjVec u)))
            (conjAtlasPt (Q (LorentzWavePair.sigma q.1) b a (conjAngular q.2))) j :=
        funext fun q => (cal_atlasCoord_conj _ j).symm
      rwa [hfun] at hd
  · filter_upwards [cal_tendsto_sigma_zero.eventually hSky] with x ⟨hcompat, ⟨hinjP, hinjD⟩, hleg, ⟨s₀, hs₀_sec, hs₀_nz⟩, hkodInj, hkodSurj, hsubm⟩
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b z a' b' z' hp
      exact cal_atlasSame_conj.mpr (hcompat b a (conjAngular z) b' a' (conjAngular z') ⟨hP1Same hp.2, hP1Same hp.1⟩)
    · intro a b z a' b' z' hs
      have hp := hinjP b a (conjAngular z) b' a' (conjAngular z') (cal_atlasSame_conj.mp hs)
      have hp' : P1P1Same a b (conjAngular (conjAngular z)) a' b' (conjAngular (conjAngular z')) :=
        ⟨hP1Same hp.2, hP1Same hp.1⟩
      simpa only [cal_conjAngular_inv] using hp'
    · intro a b z j hj u v huv
      have hfun : (fun z' => atlasCoord (fun i k y => conjVec (φ i k (conjVec y)))
          (conjAtlasPt (Q (LorentzWavePair.sigma x) b a (conjAngular z'))) j) =
          fun z' => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma x) b a (conjAngular z')) j) :=
        funext fun z' => cal_atlasCoord_conj _ j
      rw [hfun] at huv
      have h1 := CalAntiIso.fderiv_conj_uncond cal_antiAng (cal_antiVec 5)
        (fun z' => atlasCoord φ (Q (LorentzWavePair.sigma x) b a z') j) (conjAngular z) u
      have h2 := CalAntiIso.fderiv_conj_uncond cal_antiAng (cal_antiVec 5)
        (fun z' => atlasCoord φ (Q (LorentzWavePair.sigma x) b a z') j) (conjAngular z) v
      dsimp only [cal_antiAng, cal_antiVec] at h1 h2
      rw [cal_conjAngular_inv] at h1 h2; rw [h1, h2] at huv
      have h4 := hinjD b a (conjAngular z) j (cal_atlasInChart_conj.mp hj)
        (by simpa only [cal_conjVec_inv] using congrArg conjVec huv)
      simpa only [cal_conjAngular_inv] using congrArg conjAngular h4
    · intro a b z j hj w
      have hfun : (fun z' => atlasCoord (fun i k y => conjVec (φ i k (conjVec y)))
          (conjAtlasPt (Q (LorentzWavePair.sigma x) b a (conjAngular z'))) j) =
          fun z' => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma x) b a (conjAngular z')) j) :=
        funext fun z' => cal_atlasCoord_conj _ j
      rw [hfun]
      have hf := CalAntiIso.fderiv_conj_uncond cal_antiAng (cal_antiVec 5)
        (fun z' => atlasCoord φ (Q (LorentzWavePair.sigma x) b a z') j) (conjAngular z) w
      dsimp only [cal_antiAng, cal_antiVec] at hf
      rw [cal_conjAngular_inv] at hf
      dsimp only
      rw [cal_atlasCoord_conj, cal_conjVec_inv, hf, cal_conjCLM_apply, cal_conjVec_inv,
        hleg b a (conjAngular z) j (cal_atlasInChart_conj.mp hj) (conjAngular w), star_zero]
    · exact ⟨fun a b z i => star (s₀ b a (conjAngular z) i), hLineSec hs₀_sec,
        fun a b z i hi => star_ne_zero.mpr (hs₀_nz b a (conjAngular z) i (cal_atlasInChart_conj.mp hi))⟩
    · intro v hv
      have hzero : LorentzWavePair.sigma v = 0 := hkodInj (LorentzWavePair.sigma v) fun a b z j hj => by
        have h1 := hv b a (conjAngular z) j (by
          change AtlasInChart (fun p q => conjVec ⁻¹' O p q) (conjAtlasPt (Q (LorentzWavePair.sigma x) a b (conjAngular (conjAngular z)))) j
          rw [cal_conjAngular_inv]; exact cal_atlasInChart_conj.mpr hj)
        rw [cal_skyKod_conj, cal_conjAngular_inv] at h1
        exact star_eq_zero.mp h1
      simpa only [LorentzWavePair.sigma_sigma, cal_sigma_zero] using congrArg LorentzWavePair.sigma hzero
    · intro s hs
      have hs_orig : IsSkyLineSection O φ c (Q (LorentzWavePair.sigma x)) 0 0
          (fun a b z i => star (s b a (conjAngular z) i)) := by
        obtain ⟨hd, ht, hz1, hz2⟩ := hs
        refine ⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi1 hi2 => ?_, fun a z i hz hi1 hi2 => ?_⟩
        · have h2 := CalAntiIso.differentiableOn_conj cal_antiAng cal_antiC (hd b a i)
          dsimp only [cal_antiAng, cal_antiC] at h2
          have hset : conjAngular ⁻¹' {z | AtlasInChart (fun p q => conjVec ⁻¹' O p q) (conjAtlasPt (Q (LorentzWavePair.sigma x) a b (conjAngular z))) i} =
              {z | AtlasInChart O (Q (LorentzWavePair.sigma x) a b z) i} :=
            Set.ext fun z => by
              change AtlasInChart (fun p q => conjVec ⁻¹' O p q) (conjAtlasPt (Q (LorentzWavePair.sigma x) a b (conjAngular (conjAngular z)))) i ↔
                AtlasInChart O (Q (LorentzWavePair.sigma x) a b z) i
              rw [cal_conjAngular_inv, cal_atlasInChart_conj]
          rwa [hset] at h2
        · have h2 := ht b a (conjAngular z) i j
            (by dsimp only; rw [cal_conjAngular_inv]; exact cal_atlasInChart_conj.mpr hi)
            (by dsimp only; rw [cal_conjAngular_inv]; exact cal_atlasInChart_conj.mpr hj)
          dsimp only at h2 ⊢
          rw [cal_conjAngular_inv, cal_atlasCoord_conj, cal_conjVec_inv] at h2
          have h3 := congrArg star h2
          simp only [star_mul, star_star] at h3
          linear_combination h3
        · have h2 := hz2 b (conjAngular z) i (star_ne_zero.mpr hz)
            (by dsimp only; rw [cal_conjAngular_inv]; exact cal_atlasInChart_conj.mpr hi1)
            (by
              dsimp only
              have hEq : conjAngular ((conjAngular z).1, (conjAngular z).2⁻¹) = (z.1⁻¹, z.2) := by
                simp [conjAngular, star_inv₀]
              rw [hEq]; exact cal_atlasInChart_conj.mpr hi2)
          have h3 := congrArg star h2
          simp only [conjAngular, zpow_zero, one_mul] at h3 ⊢
          simpa only [star_inv₀] using h3
        · have h2 := hz1 a (conjAngular z) i (star_ne_zero.mpr hz)
            (by dsimp only; rw [cal_conjAngular_inv]; exact cal_atlasInChart_conj.mpr hi1)
            (by
              dsimp only
              have hEq : conjAngular ((conjAngular z).1⁻¹, (conjAngular z).2) = (z.1, z.2⁻¹) := by
                simp [conjAngular, star_inv₀]
              rw [hEq]; exact cal_atlasInChart_conj.mpr hi2)
          have h3 := congrArg star h2
          simp only [conjAngular, zpow_zero, one_mul] at h3 ⊢
          simpa only [star_inv₀] using h3
      obtain ⟨v, hv⟩ := hkodSurj _ hs_orig
      refine ⟨LorentzWavePair.sigma v, fun a b z j hj => ?_⟩
      rw [cal_skyKod_conj, LorentzWavePair.sigma_sigma]
      simpa only [cal_conjAngular_inv, star_star] using congrArg star (hv b a (conjAngular z) j (cal_atlasInChart_conj.mp hj))
    · intro a b z j hj y
      obtain ⟨⟨w1, w2⟩, hw⟩ := hsubm b a (conjAngular z) j (cal_atlasInChart_conj.mp hj) (conjVec y)
      refine ⟨(LorentzWavePair.sigma w1, conjAngular w2), ?_⟩
      have hfun : (fun p : MPt × (ℂ × ℂ) => atlasCoord (fun i k u => conjVec (φ i k (conjVec u)))
          (conjAtlasPt (Q (LorentzWavePair.sigma p.1) b a (conjAngular p.2))) j) =
          fun p => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma p.1) b a (conjAngular p.2)) j) :=
        funext fun p => cal_atlasCoord_conj _ j
      rw [hfun]
      have hf := CalAntiIso.fderiv_conj_uncond cal_antiInc (cal_antiVec 5)
        (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 b a p.2) j)
        (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma w1, conjAngular w2)
      change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma p.1) b a (conjAngular p.2)) j))
          (LorentzWavePair.sigma (LorentzWavePair.sigma x), conjAngular (conjAngular z))
          (LorentzWavePair.sigma w1, conjAngular w2) =
        conjVec (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 b a p.2) j)
          (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma (LorentzWavePair.sigma w1), conjAngular (conjAngular w2))) at hf
      rw [LorentzWavePair.sigma_sigma, cal_conjAngular_inv, LorentzWavePair.sigma_sigma, cal_conjAngular_inv] at hf
      rw [hf, hw, cal_conjVec_inv]

private lemma cal_conjCalibratedAffineTuple_inv {ι : Type} (C : CalibratedAffineTuple ι) :
    conjCalibratedAffineTuple (conjCalibratedAffineTuple C) = C := by
  cases C with
  | mk U O phi alpha c Q a tau e0 beta0 =>
    simp only [conjCalibratedAffineTuple, CalibratedAffineTuple.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, star_star e0, star_star beta0⟩
    · funext i; exact (cal_antiVec 5).preimage_preimage (U i)
    · funext i j; exact (cal_antiVec 5).preimage_preimage (O i j)
    · funext i j y; simp only [cal_conjVec_inv]
    · funext i y; rw [cal_conjVec_inv]; exact (cal_antiCLM 5).inv_self _
    · funext i j y; simp only [cal_conjVec_inv, star_star]
    · funext x a1 b1 z; simp only [conjAtlasPt, conjAngular, LorentzWavePair.sigma_sigma, star_star, cal_conjVec_inv]
    · funext i j y; simp only [cal_conjVec_inv, star_star]
    · funext x a1 b1 z i; simp only [conjAngular, LorentzWavePair.sigma_sigma, star_star]

private lemma cal_conjCalibratedAffineHom_inv {ι κ : Type} (h : CalibratedAffineHom ι κ) :
    conjCalibratedAffineHom (conjCalibratedAffineHom h) = h := by
  cases h with
  | mk base Vsrc Vtgt f fInv unit shift =>
    simp only [conjCalibratedAffineHom, CalibratedAffineHom.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext x
      change LorentzWavePair.sigma (LorentzWavePair.sigma (base (LorentzWavePair.sigma (LorentzWavePair.sigma x)))) = base x
      simp only [LorentzWavePair.sigma_sigma]
    · funext i; exact (cal_antiVec 5).preimage_preimage (Vsrc i)
    · funext j; exact (cal_antiVec 5).preimage_preimage (Vtgt j)
    · funext p; simp only [conjAtlasPt, cal_conjVec_inv]
    · funext q; simp only [conjAtlasPt, cal_conjVec_inv]
    · funext i j y; simp only [cal_conjVec_inv, star_star]
    · funext i j y; simp only [cal_conjVec_inv, star_star]

private lemma cal_affineVerticalPairing_conj {ι : Type} (C : CalibratedAffineTuple ι)
    (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι) (v : MPt) (w : ℂ × ℂ) (u : MPt) :
    affineVerticalPairing (conjCalibratedAffineTuple C) x ab1 ab2 z i v w u =
      star (affineVerticalPairing C (LorentzWavePair.sigma x) ab2 ab1 (conjAngular z) i
        (LorentzWavePair.sigma v) (conjAngular w) (LorentzWavePair.sigma u)) := by
  unfold affineVerticalPairing
  have hf := CalAntiIso.fderiv_conj_uncond cal_antiInc cal_antiC
    (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab2 ab1 y.2 i) (LorentzWavePair.sigma x, conjAngular z) (v, w)
  change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => star (C.tau (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2) i))
      (LorentzWavePair.sigma (LorentzWavePair.sigma x), conjAngular (conjAngular z)) (v, w) =
    star (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab2 ab1 y.2 i)
      (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma v, conjAngular w)) at hf
  rw [LorentzWavePair.sigma_sigma, cal_conjAngular_inv] at hf
  change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => star (C.tau (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2) i))
      (x, z) (v, w) *
      skyKod (fun i k y => conjVec (C.phi i k (conjVec y)))
        (fun i y => conjCLM (C.alpha i (conjVec y)))
        (fun x' a' b' z' => conjAtlasPt (C.Q (LorentzWavePair.sigma x') b' a' (conjAngular z')))
        x u ab1 ab2 z i = _
  rw [hf, cal_skyKod_conj, star_mul, mul_comm]

private lemma cal_recovers_conj (hConjHol : T_8_4_conj_holomorphic)
    {ι : Type} {C : CalibratedAffineTuple ι} {g : MetricField}
    (hRec : CalibratedAffineRecovers C g) :
    CalibratedAffineRecovers (conjCalibratedAffineTuple C) (conjMetric g) := by
  refine ⟨by have h := hConjHol.2.2.2.2.2.1 g 0 hRec.1; rwa [cal_sigma_zero] at h, ?_⟩
  filter_upwards [cal_tendsto_sigma_zero.eventually hRec.2] with x ⟨hsym, hdet, hpair⟩
  refine ⟨fun p q => ?_, ?_, fun ab1 ab2 z i hi v w hker u => ?_⟩
  · change star (g (LorentzWavePair.sigma x) p.swap q.swap) = star (g (LorentzWavePair.sigma x) q.swap p.swap)
    rw [hsym p.swap q.swap]
  · rw [show conjMetric g x = LorentzWavePair.sigmaMatrix (g (LorentzWavePair.sigma x)) from rfl,
      cal_sigmaMatrix_det]
    exact star_ne_zero.mpr hdet
  · have hker' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
        (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma v, conjAngular w) = 0 := by
      have hfun : (fun y : MPt × (ℂ × ℂ) => atlasCoord (conjCalibratedAffineTuple C).phi
          ((conjCalibratedAffineTuple C).Q y.1 ab1 ab2 y.2) i) =
          fun y => conjVec (atlasCoord C.phi (C.Q (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2)) i) :=
        funext fun y => cal_atlasCoord_conj _ i
      rw [hfun] at hker
      have hf := CalAntiIso.fderiv_conj_uncond cal_antiInc (cal_antiVec 5)
        (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
        (LorentzWavePair.sigma x, conjAngular z) (v, w)
      change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => conjVec (atlasCoord C.phi (C.Q (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2)) i))
          (LorentzWavePair.sigma (LorentzWavePair.sigma x), conjAngular (conjAngular z)) (v, w) =
        conjVec (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
          (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma v, conjAngular w)) at hf
      rw [LorentzWavePair.sigma_sigma, cal_conjAngular_inv] at hf
      rw [hf] at hker
      simpa only [cal_conjVec_inv, cal_conjVec_zero] using congrArg conjVec hker
    rw [show conjMetric g x = LorentzWavePair.sigmaMatrix (g (LorentzWavePair.sigma x)) from rfl,
      cal_metricPair_conj, cal_affineVerticalPairing_conj,
      hpair ab2 ab1 (conjAngular z) i (cal_atlasInChart_conj.mp hi) (LorentzWavePair.sigma v) (conjAngular w) hker' (LorentzWavePair.sigma u)]

private lemma cal_projectiveExt_conj (hOsg : T_holo_osgood)
    {ι : Type} {C : CalibratedAffineTuple ι}
    (hExt : IsCalibratedAffineProjectiveExt C) :
    IsCalibratedAffineProjectiveExt (conjCalibratedAffineTuple C) := by
  obtain ⟨W, hW, hSpec⟩ := hExt
  refine ⟨LorentzWavePair.sigma ⁻¹' W, cal_tendsto_sigma_zero.eventually hW, ?_⟩
  intro i zc ab1 ab2 gamma z e f D Sgr hTSG tauRay kappa u0 hu0D hgamW
  -- Conjugate the tangent-sky graph back to `C`!
  let zc' : Fin 5 → ℂ := conjVec zc
  let gamma' : ℂ → MPt := fun u => LorentzWavePair.sigma (gamma (star u))
  let z' : ℂ → ℂ × ℂ := fun u => conjAngular (z (star u))
  let e' : Fin 2 → Fin 5 → ℂ := fun k => conjVec (e k)
  let f' : Fin 2 → Fin 5 → ℂ := fun k => conjVec (f k)
  let D' : Set ℂ := star ⁻¹' D
  let Sgr' : ℂ → Fin 2 → Fin 2 → ℂ := fun u a b => star (Sgr (star u) a b)
  obtain ⟨hEF0, ⟨μ, hμNz, hSymp⟩, hDopen, hgamD, hzD, hSgrD, hAllD⟩ := hTSG
  have hTSG' : IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc' ab2 ab1 gamma' z' e' f' D' Sgr' := by
    refine ⟨fun k => ?_, ⟨star μ, star_ne_zero.mpr hμNz, fun k l => ?_⟩,
      hDopen.preimage cal_antiC.continuous,
      CalAntiIso.differentiableOn_conj cal_antiC cal_antiMPt hgamD,
      CalAntiIso.differentiableOn_conj cal_antiC cal_antiAng hzD,
      CalAntiIso.differentiableOn_conj cal_antiC cal_antiMat2 hSgrD,
      fun u hu => ?_⟩
    · have h1 := (hEF0 k).1; have h2 := (hEF0 k).2
      change conjCLM (C.alpha i zc') (e k) = 0 at h1
      change conjCLM (C.alpha i zc') (f k) = 0 at h2
      rw [cal_conjCLM_apply] at h1 h2
      exact ⟨star_eq_zero.mp h1, star_eq_zero.mp h2⟩
    · have hfd : ∀ v w : Fin 5 → ℂ,
          formDeriv ((conjCalibratedAffineTuple C).alpha i) zc v w =
            star (formDeriv (C.alpha i) zc' (conjVec v) (conjVec w)) := fun v w => by
        unfold formDeriv
        have hf1 := CalAntiIso.fderiv_conj_uncond (cal_antiVec 5) (cal_antiCLM 5) (C.alpha i) zc' v
        have hf2 := CalAntiIso.fderiv_conj_uncond (cal_antiVec 5) (cal_antiCLM 5) (C.alpha i) zc' w
        change fderiv ℂ (fun y => conjCLM (C.alpha i (conjVec y))) (conjVec (conjVec zc)) v =
          conjCLM (fderiv ℂ (C.alpha i) zc' (conjVec v)) at hf1
        change fderiv ℂ (fun y => conjCLM (C.alpha i (conjVec y))) (conjVec (conjVec zc)) w =
          conjCLM (fderiv ℂ (C.alpha i) zc' (conjVec w)) at hf2
        rw [cal_conjVec_inv] at hf1 hf2
        change fderiv ℂ (fun y => conjCLM (C.alpha i (conjVec y))) zc v w -
            fderiv ℂ (fun y => conjCLM (C.alpha i (conjVec y))) zc w v = _
        rw [hf1, hf2, cal_conjCLM_apply, cal_conjCLM_apply, star_sub]
      obtain ⟨h1, h2, h3⟩ := hSymp k l
      rw [hfd] at h1 h2 h3
      refine ⟨star_eq_zero.mp h1, star_eq_zero.mp h2, ?_⟩
      have h3' := congrArg star h3
      rw [star_star] at h3'
      by_cases hkl : k = l <;> simp [hkl] at h3' ⊢ <;> exact h3'
    · obtain ⟨hIn, hCoord, hSymm, hDet, hSpan1, hSpan2⟩ := hAllD (star u) hu
      have hMatD : matDeriv 1 Sgr' u = conjMat (matDeriv 1 Sgr (star u)) := by
        ext a b; unfold matDeriv conjMat
        have h := cal_iteratedDeriv_conj cal_antiMat2 1 Sgr u
        exact congrFun (congrFun h a) b
      have hQfd : ∀ t : ℂ × ℂ,
          fderiv ℂ (fun w' => atlasCoord (conjCalibratedAffineTuple C).phi
            ((conjCalibratedAffineTuple C).Q (gamma (star u)) ab1 ab2 w') i) (z (star u)) t =
          conjVec (fderiv ℂ (fun w' => atlasCoord C.phi (C.Q (gamma' u) ab2 ab1 w') i) (z' u) (conjAngular t)) := fun t => by
        have hfun : (fun w' => atlasCoord (conjCalibratedAffineTuple C).phi
            ((conjCalibratedAffineTuple C).Q (gamma (star u)) ab1 ab2 w') i) =
            fun w' => conjVec (atlasCoord C.phi (C.Q (gamma' u) ab2 ab1 (conjAngular w')) i) :=
          funext fun w' => cal_atlasCoord_conj _ i
        rw [hfun]
        have hf := CalAntiIso.fderiv_conj_uncond cal_antiAng (cal_antiVec 5)
          (fun w' => atlasCoord C.phi (C.Q (gamma' u) ab2 ab1 w') i) (z' u) t
        change fderiv ℂ (fun w' => conjVec (atlasCoord C.phi (C.Q (gamma' u) ab2 ab1 (conjAngular w')) i))
            (conjAngular (conjAngular (z (star u)))) t =
          conjVec (fderiv ℂ (fun w' => atlasCoord C.phi (C.Q (gamma' u) ab2 ab1 w') i) (z' u) (conjAngular t)) at hf
        rwa [cal_conjAngular_inv] at hf
      refine ⟨cal_atlasInChart_conj.mp hIn, ?_, fun k l => congrArg star (hSymm k l), ?_, fun k => ?_, fun t => ?_⟩
      · have hc' := congrArg conjVec hCoord
        dsimp only [conjCalibratedAffineTuple] at hc'
        rw [cal_atlasCoord_conj, cal_conjVec_inv] at hc'
        exact hc'
      · rw [hMatD, cal_conjMat_det]; exact star_ne_zero.mpr hDet
      · obtain ⟨t, ht⟩ := hSpan1 k
        refine ⟨conjAngular t, ?_⟩
        rw [hQfd t] at ht
        have ht' := congrArg conjVec ht
        rw [cal_conjVec_inv] at ht'
        rw [ht']
        funext m; simp [conjVec, Sgr', e', f', star_add, star_mul, mul_comm]
      · obtain ⟨c, hc⟩ := hSpan2 (conjAngular t)
        refine ⟨fun k => star (c k), ?_⟩
        have h1 := hQfd (conjAngular t)
        rw [cal_conjAngular_inv] at h1
        rw [h1] at hc
        have hc' := congrArg conjVec hc
        rw [cal_conjVec_inv] at hc'
        rw [hc']
        funext m; simp [conjVec, Sgr', e', f', star_add, star_mul, mul_comm]
  -- Invoke `hSpec` on `hTSG'` at `star u0`!
  have hRes := hSpec i zc' ab2 ab1 gamma' z' e' f' D' Sgr' hTSG' (star u0)
    (by change star (star u0) ∈ D; rwa [star_star]) (by change LorentzWavePair.sigma (gamma (star (star u0))) ∈ W; rwa [star_star])
  obtain ⟨hTauAn', hTauD', hSchw', hExt'⟩ := hRes
  let tauRay' : ℂ → ℂ := fun u => C.tau (gamma' u) ab2 ab1 (z' u) i
  have hTauEq : tauRay = fun u => star (tauRay' (star u)) := by
    funext u; change star (C.tau (LorentzWavePair.sigma (gamma u)) ab2 ab1 (conjAngular (z u)) i) =
      star (C.tau (LorentzWavePair.sigma (gamma (star (star u)))) ab2 ab1 (conjAngular (z (star (star u)))) i)
    rw [star_star]
  have hDerivEq : ∀ u, deriv tauRay u = star (deriv tauRay' (star u)) := fun u => by
    rw [hTauEq]; exact cal_deriv_conj cal_antiC tauRay' u
  have hIterEq : ∀ n u, iteratedDeriv n tauRay u = star (iteratedDeriv n tauRay' (star u)) := fun n u => by
    rw [hTauEq]; exact cal_iteratedDeriv_conj cal_antiC n tauRay' u
  have hOptEq : ∀ u ∈ D, opticalPotential Sgr u = star (opticalPotential Sgr' (star u)) := fun u hu => by
    have hSgrEq : Sgr = fun t a b => star (Sgr' (star t) a b) := by
      funext t a b; simp [Sgr']
    have hMatD : ∀ n, matDeriv n Sgr u = conjMat (matDeriv n Sgr' (star u)) := fun n => by
      ext a b; unfold matDeriv conjMat
      rw [hSgrEq]
      exact congrFun (congrFun (cal_iteratedDeriv_conj cal_antiMat2 n Sgr' u) a) b
    have hDet1 : (matDeriv 1 Sgr' (star u)).det ≠ 0 := by
      have h1 := (hAllD u hu).2.2.2.1
      rw [hMatD 1, cal_conjMat_det] at h1
      exact star_ne_zero.mp h1
    unfold opticalPotential matrixSchwarzian
    rw [hMatD 1, hMatD 2, hMatD 3, cal_conjMat_inv_mat hDet1,
      ← cal_conjMat_mul, ← cal_conjMat_mul, ← cal_conjMat_mul]
    have hHalf : (1 / 2 : ℂ) = star (1 / 2 : ℂ) := by simp
    have hThreeFourth : (3 / 4 : ℂ) = star (3 / 4 : ℂ) := by simp
    have hLin : ∀ (c1 c2 : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ),
        (star c1 • conjMat A - star c2 • conjMat B).trace = star (c1 • A - c2 • B).trace := fun c1 c2 A B => by
      simp [Matrix.trace, Matrix.diag, conjMat, star_sub, star_mul, mul_comm]
    conv_lhs => rw [hHalf, hThreeFourth]
    have hL := hLin (1 / 2) (3 / 4) ((matDeriv 1 Sgr' (star u))⁻¹ * matDeriv 3 Sgr' (star u))
      (((matDeriv 1 Sgr' (star u))⁻¹ * matDeriv 2 Sgr' (star u)) *
        ((matDeriv 1 Sgr' (star u))⁻¹ * matDeriv 2 Sgr' (star u)))
    rw [hL, mul_comm, ← star_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTauEq]
    have h := cal_analyticAt_conj_C hOsg cal_antiC hTauAn'
    simpa only [star_star] using h
  · rw [hDerivEq]; exact star_ne_zero.mpr hTauD'
  · unfold scalarSchwarzian
    dsimp only [kappa]
    rw [hIterEq 3 u0, hIterEq 2 u0, hDerivEq u0, hOptEq u0 hu0D]
    have hSchw0 : scalarSchwarzian tauRay' (star u0) = 2 * opticalPotential Sgr' (star u0) := hSchw'
    unfold scalarSchwarzian at hSchw0
    have hStar := congrArg star hSchw0
    have h32 : star (3 / 2 : ℂ) = (3 / 2 : ℂ) := by simp
    have h2 : star (2 : ℂ) = (2 : ℂ) := by simp
    simp only [star_sub, star_div₀, star_mul, star_pow, h32, h2] at hStar
    rw [mul_comm _ (3 / 2 : ℂ), mul_comm _ (2 : ℂ)] at hStar
    exact hStar
  · intro y1 y2 hy1 hy2 hy1Nz hWNz
    let y1' : ℂ → ℂ := fun u => star (y1 (star u))
    let y2' : ℂ → ℂ := fun u => star (y2 (star u))
    have hSol : ∀ {y : ℂ → ℂ}, IsRayOpticalSolution kappa D y →
        IsRayOpticalSolution (opticalPotential Sgr') D' (fun u => star (y (star u))) := by
      intro y ⟨_, hyD, hyEq⟩
      refine ⟨hDopen.preimage cal_antiC.continuous, CalAntiIso.differentiableOn_conj cal_antiC cal_antiC hyD, fun u hu => ?_⟩
      have hD2 := cal_iteratedDeriv_conj cal_antiC 2 y u
      dsimp only [cal_antiC] at hD2
      rw [hD2]
      have h1 := congrArg star (hyEq (star u) hu)
      dsimp only [kappa] at h1
      rw [star_add, star_mul, star_zero, hOptEq (star u) hu, star_star, star_star, mul_comm] at h1
      exact h1
    have hW' : y1' (star u0) * deriv y2' (star u0) - deriv y1' (star u0) * y2' (star u0) ≠ 0 := by
      have h1 : y1' (star u0) * deriv y2' (star u0) - deriv y1' (star u0) * y2' (star u0) =
          star (y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0) := by
        dsimp only [y1', y2']
        have hd1 := cal_deriv_conj cal_antiC y1 (star u0)
        have hd2 := cal_deriv_conj cal_antiC y2 (star u0)
        dsimp only [cal_antiC] at hd1 hd2
        rw [hd2, hd1, star_star, star_sub, star_mul, star_mul,
          mul_comm (star (deriv y2 u0)), mul_comm (star (y2 u0))]
      rw [h1]; exact star_ne_zero.mpr hWNz
    obtain ⟨tau0', v0', d0', hv0', hEv'⟩ := hExt' y1' y2' (hSol hy1) (hSol hy2)
      (by dsimp only [y1']; rw [star_star]; exact star_ne_zero.mpr hy1Nz) hW'
    refine ⟨star tau0', star v0', star d0', star_ne_zero.mpr hv0', ?_⟩
    have hT : Tendsto (star : ℂ → ℂ) (𝓝 u0) (𝓝 (star u0)) := cal_antiC.continuous.continuousAt.tendsto
    filter_upwards [hT.eventually hEv'] with u ⟨hDen', hJet'⟩
    have hwEq : y2' (star u) / y1' (star u) - y2' (star u0) / y1' (star u0) =
        star (y2 u / y1 u - y2 u0 / y1 u0) := by
      dsimp only [y1', y2']; rw [star_star, star_star, star_sub, star_div₀, star_div₀]
    refine ⟨?_, ?_⟩
    · have h1 : 1 - star d0' * (y2 u / y1 u - y2 u0 / y1 u0) =
          star (1 - d0' * (y2' (star u) / y1' (star u) - y2' (star u0) / y1' (star u0))) := by
        rw [hwEq, star_sub, star_one, star_mul, star_star, mul_comm]
      rw [h1]; exact star_ne_zero.mpr hDen'
    · rw [hTauEq]
      have h1 := congrArg star hJet'
      unfold p57ProjectiveJet at h1 ⊢
      rw [hwEq] at h1
      simp only [star_add, star_div₀, star_mul, star_sub, star_one, star_star] at h1
      rw [mul_comm (y2 u / y1 u - y2 u0 / y1 u0), mul_comm (y2 u / y1 u - y2 u0 / y1 u0)] at h1
      exact h1

private lemma cal_isObject_conj
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hExists : T_4_2_b_ray_object_exists)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hConjHol : T_8_4_conj_holomorphic)
    (hReal84 : T_8_4_ray_affine_reality_v1)
    (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C) :
    IsCalibratedAffineObject (star Λ) (conjCalibratedAffineTuple C) := by
  obtain ⟨hInc, hRul1, hRul2, hTor, hLift, he0, hbeta0, hbe, hMark0, hExt, hLam⟩ := hObj
  have hInc' := cal_skyIncidence_conj hInc
  have hRul1' : ∀ (b : Bool) (z2 : ℂ), ∃ pi : Fin 2 → ℂ, pi ≠ 0 ∧
      ∀ (ab1 : Bool) (z1 : ℂ) (j : ι), AtlasInChart (conjCalibratedAffineTuple C).O ((conjCalibratedAffineTuple C).Q 0 ab1 b (z1, z2)) j →
        ∃ lam : Fin 2 → ℂ, ∀ v : MPt,
          skyKod (conjCalibratedAffineTuple C).phi (conjCalibratedAffineTuple C).alpha (conjCalibratedAffineTuple C).Q
            0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro b z2
    obtain ⟨lam, hlamNz, hlam⟩ := hRul2 b (star z2)
    refine ⟨conjVec lam, fun h0 => hlamNz (by simpa only [cal_conjVec_inv, cal_conjVec_zero] using congrArg conjVec h0), ?_⟩
    intro ab1 z1 j hj
    have hj' : AtlasInChart C.O (C.Q 0 b ab1 (star z2, star z1)) j := by
      have h := cal_atlasInChart_conj.mp hj; simpa only [cal_sigma_zero, conjAngular] using h
    obtain ⟨pi, hpi⟩ := hlam ab1 (star z1) j hj'
    refine ⟨conjVec pi, fun v => ?_⟩
    change skyKod (fun i k y => conjVec (C.phi i k (conjVec y))) (fun i y => conjCLM (C.alpha i (conjVec y)))
      (fun x' a' b' z' => conjAtlasPt (C.Q (LorentzWavePair.sigma x') b' a' (conjAngular z'))) 0 v ab1 b (z1, z2) j = _
    rw [cal_skyKod_conj, cal_sigma_zero, conjAngular, hpi (LorentzWavePair.sigma v), cal_rayKodModel_conj]
  have hRul2' : ∀ (ab1 : Bool) (z1 : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
      ∀ (b : Bool) (z2 : ℂ) (j : ι), AtlasInChart (conjCalibratedAffineTuple C).O ((conjCalibratedAffineTuple C).Q 0 ab1 b (z1, z2)) j →
        ∃ pi : Fin 2 → ℂ, ∀ v : MPt,
          skyKod (conjCalibratedAffineTuple C).phi (conjCalibratedAffineTuple C).alpha (conjCalibratedAffineTuple C).Q
            0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro ab1 z1
    obtain ⟨pi, hpiNz, hpi⟩ := hRul1 ab1 (star z1)
    refine ⟨conjVec pi, fun h0 => hpiNz (by simpa only [cal_conjVec_inv, cal_conjVec_zero] using congrArg conjVec h0), ?_⟩
    intro b z2 j hj
    have hj' : AtlasInChart C.O (C.Q 0 b ab1 (star z2, star z1)) j := by
      have h := cal_atlasInChart_conj.mp hj; simpa only [cal_sigma_zero, conjAngular] using h
    obtain ⟨lam, hlam⟩ := hpi b (star z2) j hj'
    refine ⟨conjVec lam, fun v => ?_⟩
    change skyKod (fun i k y => conjVec (C.phi i k (conjVec y))) (fun i y => conjCLM (C.alpha i (conjVec y)))
      (fun x' a' b' z' => conjAtlasPt (C.Q (LorentzWavePair.sigma x') b' a' (conjAngular z'))) 0 v ab1 b (z1, z2) j = _
    rw [cal_skyKod_conj, cal_sigma_zero, conjAngular, hlam (LorentzWavePair.sigma v), cal_rayKodModel_conj]
  have hTor' : IsCalibratedAffineTorsor (conjCalibratedAffineTuple C).U (conjCalibratedAffineTuple C).O
      (conjCalibratedAffineTuple C).phi (conjCalibratedAffineTuple C).c (conjCalibratedAffineTuple C).a := by
    refine ⟨fun i j => CalAntiIso.differentiableOn_conj (cal_antiVec 5) cal_antiC (hTor.1 i j),
      fun i z hz => by change star (C.a i i (conjVec z)) = 0; rw [hTor.2.1 i _ hz, star_zero],
      fun i j k z hz hjk => ?_⟩
    change conjVec (conjVec (C.phi i j (conjVec z))) ∈ C.O j k at hjk; rw [cal_conjVec_inv] at hjk
    change star (C.a i k (conjVec z)) =
      star (C.a j k (conjVec (conjVec (C.phi i j (conjVec z))))) +
        (star (C.c j k (conjVec (conjVec (C.phi i j (conjVec z))))))⁻¹ * star (C.a i j (conjVec z))
    rw [cal_conjVec_inv, hTor.2.2 i j k (conjVec z) hz hjk, star_add, star_mul, star_inv₀, mul_comm]
  have hLift' : IsCalibratedAffineSkyLift (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi
      (conjCalibratedAffineTuple C).c (conjCalibratedAffineTuple C).Q (conjCalibratedAffineTuple C).a
      (conjCalibratedAffineTuple C).tau := by
    filter_upwards [cal_tendsto_sigma_zero.eventually hLift] with x ⟨hDiff, hP1, hP2, hTr, hVert⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ab1 ab2 z i hi
      have h1 := CalAntiIso.differentiableAt_conj cal_antiInc cal_antiC (hDiff ab2 ab1 (conjAngular z) i (cal_atlasInChart_conj.mp hi))
      dsimp only [conjCalibratedAffineTuple]
      simpa only [cal_antiC, cal_antiInc, cal_antiProd, cal_antiMPt, cal_antiAng, LorentzWavePair.sigma_sigma, conjAngular, star_star] using h1
    · intro b z i hz hi1 hi2
      have h1 := hP2 b (conjAngular z) i (star_ne_zero.mpr hz) (cal_atlasInChart_conj.mp hi1)
        (by have h := cal_atlasInChart_conj.mp hi2; simpa only [conjAngular, star_inv₀] using h)
      dsimp only [conjCalibratedAffineTuple]
      simpa only [conjAngular, star_inv₀] using congrArg star h1
    · intro ab1 z i hz hi1 hi2
      have h1 := hP1 ab1 (conjAngular z) i (star_ne_zero.mpr hz) (cal_atlasInChart_conj.mp hi1)
        (by have h := cal_atlasInChart_conj.mp hi2; simpa only [conjAngular, star_inv₀] using h)
      dsimp only [conjCalibratedAffineTuple]
      simpa only [conjAngular, star_inv₀] using congrArg star h1
    · intro ab1 ab2 z i j hi hj
      dsimp only [conjCalibratedAffineTuple]
      rw [cal_atlasCoord_conj, cal_conjVec_inv,
        hTr ab2 ab1 (conjAngular z) i j (cal_atlasInChart_conj.mp hi) (cal_atlasInChart_conj.mp hj),
        star_add, star_mul, star_inv₀, mul_comm]
    · intro ab1 ab2 z i hi v w hker hvw
      have hker' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
          (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma v, conjAngular w) = 0 := by
        have hfun : (fun y : MPt × (ℂ × ℂ) => atlasCoord (conjCalibratedAffineTuple C).phi
            ((conjCalibratedAffineTuple C).Q y.1 ab1 ab2 y.2) i) =
            fun y => conjVec (atlasCoord C.phi (C.Q (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2)) i) :=
          funext fun y => cal_atlasCoord_conj _ i
        rw [hfun] at hker
        have hf := CalAntiIso.fderiv_conj_uncond cal_antiInc (cal_antiVec 5)
          (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
          (LorentzWavePair.sigma x, conjAngular z) (v, w)
        change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => conjVec (atlasCoord C.phi (C.Q (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2)) i))
            (LorentzWavePair.sigma (LorentzWavePair.sigma x), conjAngular (conjAngular z)) (v, w) =
          conjVec (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
            (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma v, conjAngular w)) at hf
        rw [LorentzWavePair.sigma_sigma, cal_conjAngular_inv] at hf
        rw [hf] at hker
        simpa only [cal_conjVec_inv, cal_conjVec_zero] using congrArg conjVec hker
      have hvw' : (LorentzWavePair.sigma v, conjAngular w) ≠ 0 := fun h0 => hvw (by
        have h1 := congrArg cal_antiInc.toFun h0
        change (LorentzWavePair.sigma (LorentzWavePair.sigma v), conjAngular (conjAngular w)) = cal_antiInc.toFun 0 at h1
        rw [LorentzWavePair.sigma_sigma, cal_conjAngular_inv, cal_antiInc.map_zero] at h1
        exact h1)
      have hNe := hVert ab2 ab1 (conjAngular z) i (cal_atlasInChart_conj.mp hi)
        (LorentzWavePair.sigma v) (conjAngular w) hker' hvw'
      have hf := CalAntiIso.fderiv_conj_uncond cal_antiInc cal_antiC
        (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab2 ab1 y.2 i) (LorentzWavePair.sigma x, conjAngular z) (v, w)
      change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => star (C.tau (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2) i))
          (LorentzWavePair.sigma (LorentzWavePair.sigma x), conjAngular (conjAngular z)) (v, w) =
        star (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab2 ab1 y.2 i)
          (LorentzWavePair.sigma x, conjAngular z) (LorentzWavePair.sigma v, conjAngular w)) at hf
      rw [LorentzWavePair.sigma_sigma, cal_conjAngular_inv] at hf
      change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => star (C.tau (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2) i)) (x, z) (v, w) ≠ 0
      rw [hf]; exact star_ne_zero.mpr hNe
  have hMark0' : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart (conjCalibratedAffineTuple C).O ((conjCalibratedAffineTuple C).Q 0 ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord (conjCalibratedAffineTuple C).phi ((conjCalibratedAffineTuple C).Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
        ∀ u : MPt, affineVerticalPairing (conjCalibratedAffineTuple C) 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u := by
    intro ab1 ab2 z i hi v w hker u
    have hker' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
        (0, conjAngular z) (LorentzWavePair.sigma v, conjAngular w) = 0 := by
      have hfun : (fun y : MPt × (ℂ × ℂ) => atlasCoord (conjCalibratedAffineTuple C).phi
          ((conjCalibratedAffineTuple C).Q y.1 ab1 ab2 y.2) i) =
          fun y => conjVec (atlasCoord C.phi (C.Q (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2)) i) :=
        funext fun y => cal_atlasCoord_conj _ i
      rw [hfun] at hker
      have hf := CalAntiIso.fderiv_conj_uncond cal_antiInc (cal_antiVec 5)
        (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i) (0, conjAngular z) (v, w)
      change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => conjVec (atlasCoord C.phi (C.Q (LorentzWavePair.sigma y.1) ab2 ab1 (conjAngular y.2)) i))
          (LorentzWavePair.sigma 0, conjAngular (conjAngular z)) (v, w) =
        conjVec (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab2 ab1 y.2) i)
          (0, conjAngular z) (LorentzWavePair.sigma v, conjAngular w)) at hf
      rw [cal_sigma_zero, cal_conjAngular_inv] at hf
      rw [hf] at hker
      simpa only [cal_conjVec_inv, cal_conjVec_zero] using congrArg conjVec hker
    have hi' : AtlasInChart C.O (C.Q 0 ab2 ab1 (conjAngular z)) i := by
      have h := cal_atlasInChart_conj.mp hi; rwa [cal_sigma_zero] at h
    rw [cal_affineVerticalPairing_conj, cal_sigma_zero, hMark0 ab2 ab1 (conjAngular z) i hi' _ _ hker' (LorentzWavePair.sigma u),
      ← cal_metricPair_conj, cal_sigmaMatrix_metric]
  -- Numerical invariant `normalProlongationLambda g' 1 0 = star Λ` via `conjRayTuple S`!
  obtain ⟨g, hRecg, hEg⟩ := (hProj.2.2.1.2.2 Λ ι C ⟨hInc, hRul1, hRul2, hTor, hLift, he0, hbeta0, hbe, hMark0, hExt, hLam⟩).1
  obtain ⟨κ, hFinκ, S, hS, hRS, _⟩ := hExists Λ g hEg
  have hSbar : IsRayObjectT (star Λ) (conjRayTuple S) := hReal84.2.1.1 Λ κ S hS
  have hRSbar : RayRecoversT (conjRayTuple S) (conjMetric g) := hReal84.2.1.2.1 κ S g hRS
  obtain ⟨⟨Vbar, Tbar, hCalbar, hSatbar⟩, _⟩ := hCalCard.2.1 (star Λ) κ hFinκ (conjRayTuple S) hSbar
  obtain ⟨_, Cbar, _, _, _, _, _, _, _, _, _, _, _, hObjCbar, hRecCbar, _, _, _⟩ :=
    hProj.2.2.2.1 (star Λ) κ hFinκ (conjRayTuple S) hSbar (conjMetric g) hRSbar Vbar Tbar hCalbar hSatbar
  have hRecConj : CalibratedAffineRecovers (conjCalibratedAffineTuple C) (conjMetric g) := cal_recovers_conj hConjHol hRecg
  have hLam' : ∀ g' : MetricField, CalibratedAffineRecovers (conjCalibratedAffineTuple C) g' →
      normalProlongationLambda g' (fun _ => 1) 0 = star Λ := by
    intro g' hRec'
    have hgEq : g' =ᶠ[𝓝 (0 : MPt)] conjMetric g :=
      (hProj.2.2.1.2.1 ι (conjCalibratedAffineTuple C) hInc' hTor' hLift' hMark0').2.1 g' (conjMetric g) hRec' hRecConj
    have hRecCbar' : CalibratedAffineRecovers Cbar g' := by
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hgEq, hRecCbar.2] with x hx hC
      rw [hx]; exact hC
    exact hObjCbar.2.2.2.2.2.2.2.2.2.2 g' hRecCbar'
  refine ⟨hInc', hRul1', hRul2', hTor', hLift', star_ne_zero.mpr he0, star_ne_zero.mpr hbeta0, ?_, hMark0',
    cal_projectiveExt_conj hOsg hExt, hLam'⟩
  change star C.beta0 * star C.e0 ^ 2 = 1
  rw [← star_pow, ← star_mul, mul_comm, hbe, star_one]

private lemma cal_comparison_conj (hOsg : T_holo_osgood)
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C₁ C₂ h) :
    IsCalibratedAffineComparison (conjCalibratedAffineTuple C₁) (conjCalibratedAffineTuple C₂)
      (conjCalibratedAffineHom h) := by
  obtain ⟨hBAn, hB0, hBD, hV, hW, hf, hbk, hfw, hbw, hDiff, hCon, hCoc, hSky⟩ := hc
  have hBAn' : AnalyticAt ℂ (conjBaseMap h.base) 0 := by
    have h1 := cal_analyticAt_conj_MPt hOsg hBAn; rwa [cal_sigma_zero] at h1
  have hB0' : conjBaseMap h.base 0 = 0 := by
    simp only [conjBaseMap, cal_sigma_zero, hB0]
  have hBD' : HasFDerivAt (conjBaseMap h.base) (ContinuousLinearMap.id ℂ MPt) 0 := by
    have h1 := CalAntiIso.hasFDerivAt_conj cal_antiMPt cal_antiMPt hBD
    have hOp : CalAntiIso.conjOp cal_antiMPt cal_antiMPt (ContinuousLinearMap.id ℂ MPt) = ContinuousLinearMap.id ℂ MPt :=
      ContinuousLinearMap.ext fun v => LorentzWavePair.sigma_sigma v
    rw [hOp, show cal_antiMPt.toFun 0 = 0 from cal_sigma_zero] at h1
    exact h1
  have hSetV : ∀ (i : ι) (j : κ),
      {y | y ∈ (conjCalibratedAffineHom h).Vsrc i ∧ AtlasInChart (conjCalibratedAffineTuple C₂).O ((conjCalibratedAffineHom h).f (i, y)) j} =
      conjVec ⁻¹' {y | y ∈ h.Vsrc i ∧ AtlasInChart C₂.O (h.f (i, y)) j} := fun i j => Set.ext fun y => by
    change (conjVec y ∈ h.Vsrc i ∧ AtlasInChart (fun p q => conjVec ⁻¹' C₂.O p q) (conjAtlasPt (h.f (i, conjVec y))) j) ↔
      (conjVec y ∈ h.Vsrc i ∧ AtlasInChart C₂.O (h.f (i, conjVec y)) j)
    rw [cal_atlasInChart_conj]
  refine ⟨hBAn', hB0', hBD', ?_, ?_, cal_atlasMapOn_conj hf, cal_atlasMapOn_conj hbk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := cal_atlasNbhd_conj hV
    have hS : conjAtlasPt ⁻¹' {p | ∃ a b z, p = C₁.Q 0 a b z} =
        {p | ∃ a b z, p = (conjCalibratedAffineTuple C₁).Q 0 a b z} := Set.ext fun p => by
      constructor
      · rintro ⟨a, b, z, hp⟩
        refine ⟨b, a, conjAngular z, ?_⟩
        change p = conjAtlasPt (C₁.Q (LorentzWavePair.sigma 0) a b (conjAngular (conjAngular z)))
        rw [cal_sigma_zero, cal_conjAngular_inv, ← hp, cal_conjAtlasPt_inv]
      · rintro ⟨a, b, z, rfl⟩
        exact ⟨b, a, conjAngular z, by change conjAtlasPt (conjAtlasPt (C₁.Q (LorentzWavePair.sigma 0) b a (conjAngular z))) = _; rw [cal_conjAtlasPt_inv, cal_sigma_zero]⟩
    rwa [hS] at h1
  · have h1 := cal_atlasNbhd_conj hW
    have hS : conjAtlasPt ⁻¹' {q | ∃ a b z, q = C₂.Q 0 a b z} =
        {q | ∃ a b z, q = (conjCalibratedAffineTuple C₂).Q 0 a b z} := Set.ext fun q => by
      constructor
      · rintro ⟨a, b, z, hq⟩
        refine ⟨b, a, conjAngular z, ?_⟩
        change q = conjAtlasPt (C₂.Q (LorentzWavePair.sigma 0) a b (conjAngular (conjAngular z)))
        rw [cal_sigma_zero, cal_conjAngular_inv, ← hq, cal_conjAtlasPt_inv]
      · rintro ⟨a, b, z, rfl⟩
        exact ⟨b, a, conjAngular z, by change conjAtlasPt (conjAtlasPt (C₂.Q (LorentzWavePair.sigma 0) b a (conjAngular z))) = _; rw [cal_conjAtlasPt_inv, cal_sigma_zero]⟩
    rwa [hS] at h1
  · intro p q hpq
    dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom] at hpq ⊢
    have h1 := hfw (conjAtlasPt p) (conjAtlasPt q) (cal_atlasMapsTo_conj.mp (by simpa only [cal_conjAtlasPt_inv] using hpq))
    simpa only [cal_conjAtlasPt_inv] using cal_atlasMapsTo_conj.mpr h1
  · intro p q hqp
    dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom] at hqp ⊢
    have h1 := hbw (conjAtlasPt p) (conjAtlasPt q) (cal_atlasMapsTo_conj.mp (by simpa only [cal_conjAtlasPt_inv] using hqp))
    simpa only [cal_conjAtlasPt_inv] using cal_atlasMapsTo_conj.mpr h1
  · intro i j
    rw [hSetV i j]
    exact ⟨CalAntiIso.differentiableOn_conj (cal_antiVec 5) cal_antiC (hDiff i j).1,
      CalAntiIso.differentiableOn_conj (cal_antiVec 5) cal_antiC (hDiff i j).2⟩
  · intro i y j hy hj
    have hj' : AtlasInChart C₂.O (h.f (i, conjVec y)) j := cal_atlasInChart_conj.mp hj
    obtain ⟨huNz, huPull⟩ := hCon i (conjVec y) j hy hj'
    refine ⟨star_ne_zero.mpr huNz, fun w => ?_⟩
    have hfun : (fun y' => atlasCoord (conjCalibratedAffineTuple C₂).phi ((conjCalibratedAffineHom h).f (i, y')) j) =
        fun y' => conjVec (atlasCoord C₂.phi (h.f (i, conjVec y')) j) :=
      funext fun y' => cal_atlasCoord_conj (h.f (i, conjVec y')) j
    rw [hfun]
    have hf' := CalAntiIso.fderiv_conj_uncond (cal_antiVec 5) (cal_antiVec 5)
      (fun u => atlasCoord C₂.phi (h.f (i, u)) j) (conjVec y) w
    dsimp only [cal_antiVec] at hf'
    rw [cal_conjVec_inv] at hf'
    change conjCLM (C₂.alpha j (conjVec (atlasCoord (fun i k y => conjVec (C₂.phi i k (conjVec y))) (conjAtlasPt (h.f (i, conjVec y))) j)))
        (fderiv ℂ (fun y' => conjVec (atlasCoord C₂.phi (h.f (i, conjVec y')) j)) y w) =
      star (h.unit i j (conjVec y)) * conjCLM (C₁.alpha i (conjVec y)) w
    rw [cal_atlasCoord_conj, cal_conjVec_inv, hf', cal_conjCLM_apply, cal_conjVec_inv, cal_conjCLM_apply,
      huPull (conjVec w), star_mul, mul_comm]
  · intro i i2 j j2 y y2 hy hy2 hS hj hj2
    dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom] at hS hj hj2 ⊢
    have hS' : AtlasSame C₁.O C₁.phi (i, conjVec y) (i2, conjVec y2) :=
      cal_atlasSame_conj.mp (by simpa only [conjAtlasPt, cal_conjVec_inv] using hS)
    have hC := hCoc i i2 j j2 (conjVec y) (conjVec y2) hy hy2 hS' (cal_atlasInChart_conj.mp hj) (cal_atlasInChart_conj.mp hj2)
    rw [cal_atlasCoord_conj, cal_conjVec_inv]
    dsimp only [conjAtlasPt]
    refine ⟨?_, ?_⟩
    · have h1 := congrArg star hC.1; simp only [star_mul] at h1; linear_combination h1
    · have h1 := congrArg star hC.2; simp only [star_add, star_mul, star_inv₀] at h1; linear_combination h1
  · filter_upwards [cal_tendsto_sigma_zero.eventually hSky] with x ⟨r1, r2, hr⟩
    refine ⟨fun a z1 => ((r2 a (star z1)).1, star (r2 a (star z1)).2),
      fun b z2 => ((r1 b (star z2)).1, star (r1 b (star z2)).2), fun ab1 ab2 z => ?_⟩
    have hpt := hr ab2 ab1 (conjAngular z)
    have hBase : LorentzWavePair.sigma (conjBaseMap h.base x) = h.base (LorentzWavePair.sigma x) :=
      LorentzWavePair.sigma_sigma _
    have hAng : conjAngular ((r2 ab1 (star z.1)).2 |> star, (r1 ab2 (star z.2)).2 |> star) =
        ((r1 ab2 (star z.2)).2, (r2 ab1 (star z.1)).2) := by
      simp [conjAngular]
    refine ⟨?_, fun i j hi hy hjF hjQ => ?_⟩
    · dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom]
      rw [hBase, hAng]
      exact cal_atlasMapsTo_conj.mpr hpt.1
    · dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom, conjAtlasSets] at hi hy hjF hjQ ⊢
      rw [hBase, hAng] at hjQ ⊢
      rw [cal_atlasCoord_conj] at hy hjF ⊢
      have hy' : atlasCoord C₁.phi (C₁.Q (LorentzWavePair.sigma x) ab2 ab1 (conjAngular z)) i ∈ h.Vsrc i := by
        change conjVec (conjVec _) ∈ h.Vsrc i at hy; rwa [cal_conjVec_inv] at hy
      dsimp only [conjAtlasPt] at hjF ⊢
      rw [cal_conjVec_inv] at hjF ⊢
      have hT := hpt.2 i j (cal_atlasInChart_conj.mp hi) hy' (cal_atlasInChart_conj.mp hjF) (cal_atlasInChart_conj.mp hjQ)
      have hT' := congrArg star hT
      simp only [star_add, star_mul, star_inv₀] at hT'
      dsimp only [conjAngular] at hT' ⊢
      linear_combination hT'

private lemma cal_germEq_conj {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h₁ h₂ : CalibratedAffineHom ι κ} (heq : CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂) :
    CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple C₁) (conjCalibratedAffineTuple C₂)
      (conjCalibratedAffineHom h₁) (conjCalibratedAffineHom h₂) := by
  obtain ⟨hBase, W, hWNbhd, hWin, hMap, hUS⟩ := heq
  refine ⟨?_, conjAtlasSets W, ?_, ?_, ?_, ?_⟩
  · filter_upwards [cal_tendsto_sigma_zero.eventually hBase] with x hx
    exact congrArg LorentzWavePair.sigma hx
  · have h1 := cal_atlasNbhd_conj hWNbhd
    have hS : conjAtlasPt ⁻¹' {p | ∃ a b z, p = C₁.Q 0 a b z} =
        {p | ∃ a b z, p = (conjCalibratedAffineTuple C₁).Q 0 a b z} := Set.ext fun p => by
      constructor
      · rintro ⟨a, b, z, hp⟩
        refine ⟨b, a, conjAngular z, ?_⟩
        change p = conjAtlasPt (C₁.Q (LorentzWavePair.sigma 0) a b (conjAngular (conjAngular z)))
        rw [cal_sigma_zero, cal_conjAngular_inv, ← hp, cal_conjAtlasPt_inv]
      · rintro ⟨a, b, z, rfl⟩
        exact ⟨b, a, conjAngular z, by change conjAtlasPt (conjAtlasPt (C₁.Q (LorentzWavePair.sigma 0) b a (conjAngular z))) = _; rw [cal_conjAtlasPt_inv, cal_sigma_zero]⟩
    rwa [hS] at h1
  · intro p hp
    dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom] at hp ⊢
    have h1 := hWin (conjAtlasPt p) (cal_atlasIn_conj.mp (by simpa only [cal_conjAtlasPt_inv] using hp))
    exact ⟨by simpa only [cal_conjAtlasPt_inv] using cal_atlasIn_conj.mpr h1.1,
      by simpa only [cal_conjAtlasPt_inv] using cal_atlasIn_conj.mpr h1.2⟩
  · intro p q hp
    dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom] at hp ⊢
    have h1 := hMap (conjAtlasPt p) (conjAtlasPt q) (cal_atlasIn_conj.mp (by simpa only [cal_conjAtlasPt_inv] using hp))
    have hL : AtlasMapsTo (fun i k => conjVec ⁻¹' C₁.O i k) (fun i k y => conjVec (C₁.phi i k (conjVec y)))
        (fun i k => conjVec ⁻¹' C₂.O i k) (fun i k y => conjVec (C₂.phi i k (conjVec y)))
        (conjAtlasSets h₁.Vsrc) (fun r => conjAtlasPt (h₁.f (conjAtlasPt r))) p q ↔
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₁.Vsrc h₁.f (conjAtlasPt p) (conjAtlasPt q) := by
      simpa only [cal_conjAtlasPt_inv] using
        (cal_atlasMapsTo_conj (O := C₁.O) (φ := C₁.phi) (O' := C₂.O) (φ' := C₂.phi)
          (V := h₁.Vsrc) (f := h₁.f) (p := conjAtlasPt p) (q := conjAtlasPt q))
    have hR : AtlasMapsTo (fun i k => conjVec ⁻¹' C₁.O i k) (fun i k y => conjVec (C₁.phi i k (conjVec y)))
        (fun i k => conjVec ⁻¹' C₂.O i k) (fun i k y => conjVec (C₂.phi i k (conjVec y)))
        (conjAtlasSets h₂.Vsrc) (fun r => conjAtlasPt (h₂.f (conjAtlasPt r))) p q ↔
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₂.Vsrc h₂.f (conjAtlasPt p) (conjAtlasPt q) := by
      simpa only [cal_conjAtlasPt_inv] using
        (cal_atlasMapsTo_conj (O := C₁.O) (φ := C₁.phi) (O' := C₂.O) (φ' := C₂.phi)
          (V := h₂.Vsrc) (f := h₂.f) (p := conjAtlasPt p) (q := conjAtlasPt q))
    exact hL.trans (h1.trans hR.symm)
  · intro i i2 j y y2 hy hy2 hyW hS hj1 hj2
    dsimp only [conjCalibratedAffineTuple, conjCalibratedAffineHom] at hyW hS hj1 hj2 ⊢
    have hyW' : AtlasIn C₁.O C₁.phi W (i, conjVec y) :=
      cal_atlasIn_conj.mp (by simpa only [conjAtlasPt, cal_conjVec_inv] using hyW)
    have hS' : AtlasSame C₁.O C₁.phi (i, conjVec y) (i2, conjVec y2) :=
      cal_atlasSame_conj.mp (by simpa only [conjAtlasPt, cal_conjVec_inv] using hS)
    have hRes := hUS i i2 j (conjVec y) (conjVec y2) hy hy2 hyW' hS'
      (cal_atlasInChart_conj.mp hj1) (cal_atlasInChart_conj.mp hj2)
    refine ⟨?_, ?_⟩
    · have h1 := congrArg star hRes.1; simp only [star_mul] at h1; linear_combination h1
    · have h1 := congrArg star hRes.2; simp only [star_add, star_mul, star_inv₀] at h1; linear_combination h1

/-! ### 1. Clause 1: Bidirectional Equivalence `ℭ_Λ ≃ 𝔖_Λ` & Fixed-Mark Hom Bijections -/

private lemma cal_clause1a
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecog : T_4_3_ray_recognition)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (Λ : ℂ) (ι : Type) (hFin : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S)
    (g : MetricField) (hRg : RayRecoversT S g) :
    ∃ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (C : CalibratedAffineTuple ι),
      IsContactDualTranslation S V Tcal ∧
      IsCalibratedAffineObject Λ C ∧
      CalibratedAffineRecovers C g ∧
      IsMarkedEinsteinGerm Λ g ∧
      normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
      match S with
      | (_, O, phi, alpha, c, Q, G, H, I, Y, T) =>
        (∀ i, C.U i ⊆ V i) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
          atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ C.U i) ∧
        C.O = (fun i j => O i j ∩ C.U i ∩ (phi i j) ⁻¹' C.U j) ∧
        C.phi = phi ∧ C.alpha = alpha ∧ C.c = c ∧
        (∀ ab1 ab2 z, C.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
        (∀ i j, ∀ y ∈ C.O i j,
          (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
          (G i j y).mulVec (Y i y) = Y j (phi i j y) + C.a i j y • Tcal j (phi i j y)) ∧
        (∀ (i i' : ι) (Phi : P81SourceComparison),
          IsCalibratedChartTransition S V Tcal i i' Phi →
          ∀ y ∈ Phi.ray.source, y ∈ C.O i i' → C.a i i' y = Phi.shift y) ∧
        (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
          (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
          (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
            AtlasInChart C.O (C.Q x ab1 ab2 z) i →
            let y := atlasCoord phi (C.Q x ab1 ab2 z) i
            (∑ k, xi x k • E x k ab1 ab2 z i) = Y i y + C.tau x ab1 ab2 z i • Tcal i y) ∧
        (∀ (κ : Type), Fintype κ → ∀ (S' : RayTuple κ), IsRayObjectT Λ S' → RayRecoversT S' g →
          (∃ h₁ : RayHom ι κ, IsRayComparisonT S S' h₁ ∧ (RayHom.base h₁) =ᶠ[𝓝 (0 : MPt)] id) ∧
          (∃ h₂ : RayHom κ ι, IsRayComparisonT S' S h₂ ∧ (RayHom.base h₂) =ᶠ[𝓝 (0 : MPt)] id)) := by
  obtain ⟨⟨V, Tcal, hCal, hSat⟩, _⟩ := hCalCard.2.1 Λ ι hFin S hS
  rcases S with ⟨U, O, phi, alpha, c, Q, G, H, I, Y, T⟩
  obtain ⟨V', C, hV'sub, hSat', hUeq, hOeq, hphieq, halphaeq, hceq, _, _, hQ0, hQsame, hObjC, hRecC, hG, hShift, hFr⟩ :=
    hProj.2.2.2.1 Λ ι hFin (U, O, phi, alpha, c, Q, G, H, I, Y, T) hS g hRg V Tcal hCal hSat
  have hE : IsMarkedEinsteinGerm Λ g := (hProj.2.2.1.2.2 Λ ι C hObjC).2 g hRecC
  have hLam : normalProlongationLambda g (fun _ => 1) 0 = Λ := hObjC.2.2.2.2.2.2.2.2.2.2 g hRecC
  have hIsoId : IsFixedMarkIsometryVia id g g := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, Eventually.of_forall fun x => ?_⟩
    ext p q
    unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
    have hJ : LinearMap.toMatrix' (fderiv ℂ (id : MPt → MPt) x).toLinearMap = 1 := by
      rw [fderiv_id]; ext a b; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
    rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl
  refine ⟨V, Tcal, C, hCal, hObjC, hRecC, hE, hLam, by rw [hUeq]; exact hV'sub,
    by rw [hUeq]; exact hSat', by rw [hUeq]; exact hOeq, hphieq, halphaeq, hceq, hQ0, hQsame, hG, hShift, hFr, ?_⟩
  intro κ hFinκ S' hS' hRg'
  exact ⟨((hRecog Λ ι hFin _ hS).2.2 κ hFinκ S' hS' g g hRg hRg').2.1 id hIsoId,
    ((hRecog Λ κ hFinκ S' hS').2.2 ι hFin _ hS g g hRg' hRg).2.1 id hIsoId⟩

private lemma cal_clause1b
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecogAff : T_5_7_affine_recognition_v1)
    (hExists : T_4_2_b_ray_object_exists)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι) (hObj : IsCalibratedAffineObject Λ C) :
    ∃ (g : MetricField) (κ : Type) (_ : Fintype κ) (S : RayTuple κ)
      (V : κ → Set (Fin 5 → ℂ)) (Tcal : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (C' : CalibratedAffineTuple κ)
      (h : CalibratedAffineHom ι κ) (hInv : CalibratedAffineHom κ ι),
      CalibratedAffineRecovers C g ∧
      (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
      IsMarkedEinsteinGerm Λ g ∧
      normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
      IsRayObjectT Λ S ∧ RayRecoversT S g ∧ IsCanonicalRayOf Λ g S ∧
      IsContactDualTranslation S V Tcal ∧
      IsCalibratedAffineObject Λ C' ∧ CalibratedAffineRecovers C' g ∧
      (match S with
      | (_, O, phi, alpha, c, Q, G, H, I, Y, T) =>
        (∀ j, C'.U j ⊆ V j) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O (Q 0 ab1 ab2 z0) j →
          atlasCoord phi (Q 0 ab1 ab2 z0) j ∈ C'.U j) ∧
        C'.O = (fun i j => O i j ∩ C'.U i ∩ (phi i j) ⁻¹' C'.U j) ∧
        C'.phi = phi ∧ C'.alpha = alpha ∧ C'.c = c ∧
        (∀ ab1 ab2 z, C'.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C'.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
        (∀ i j, ∀ y ∈ C'.O i j,
          (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
          (G i j y).mulVec (Y i y) = Y j (phi i j y) + C'.a i j y • Tcal j (phi i j y)) ∧
        (∀ (i i' : κ) (Phi : P81SourceComparison),
          IsCalibratedChartTransition S V Tcal i i' Phi →
          ∀ y ∈ Phi.ray.source, y ∈ C'.O i i' → C'.a i i' y = Phi.shift y) ∧
        (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ))
          (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
          (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : κ),
            AtlasInChart C'.O (C'.Q x ab1 ab2 z) j →
            let y := atlasCoord phi (C'.Q x ab1 ab2 z) j
            (∑ k, xi x k • E x k ab1 ab2 z j) = Y j y + C'.tau x ab1 ab2 z j • Tcal j y)) ∧
      IsCalibratedAffineComparison C C' h ∧ h.base = id ∧
      IsCalibratedAffineComparison C' C hInv ∧ hInv.base = id ∧
      hInv.Vsrc = h.Vtgt ∧ hInv.Vtgt = h.Vsrc ∧
      hInv.f = h.fInv ∧ hInv.fInv = h.f ∧
      (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
        y ∈ h.Vsrc i → AtlasInChart C'.O (h.f (i, y)) j →
        let y' := atlasCoord C'.phi (h.f (i, y)) j
        y' ∈ h.Vtgt j →
        AtlasSame C.O C.phi (hInv.f (j, y')) (i, y) ∧
        hInv.unit j i y' * h.unit i j y = 1 ∧
        (hInv.unit j i y')⁻¹ * h.shift i j y + hInv.shift j i y' = 0) ∧
      (∃ hCC : CalibratedAffineHom ι ι, IsCalibratedAffineComparison C C hCC ∧
        hCC.base = id ∧
        (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
          y ∈ h.Vsrc i → AtlasInChart C'.O (h.f (i, y)) j →
          let w := atlasCoord C'.phi (h.f (i, y)) j
          w ∈ hInv.Vsrc j →
          y ∈ hCC.Vsrc i ∧
          AtlasSame C.O C.phi (hCC.f (i, y)) (hInv.f (j, w)) ∧
          ∀ (k : ι), AtlasInChart C.O (hInv.f (j, w)) k →
            AtlasInChart C.O (hCC.f (i, y)) k ∧
            hCC.unit i k y = hInv.unit j k w * h.unit i j y ∧
            hCC.shift i k y = (hInv.unit j k w)⁻¹ * h.shift i j y + hInv.shift j k w) ∧
        CalibratedAffineComparisonGermEq C C hCC (idCalibratedAffineHom C)) ∧
      (∃ hC'C' : CalibratedAffineHom κ κ, IsCalibratedAffineComparison C' C' hC'C' ∧
        hC'C'.base = id ∧
        (∀ (j : κ) (i : ι) (w : Fin 5 → ℂ),
          w ∈ hInv.Vsrc j → AtlasInChart C.O (hInv.f (j, w)) i →
          let y := atlasCoord C.phi (hInv.f (j, w)) i
          y ∈ h.Vsrc i →
          w ∈ hC'C'.Vsrc j ∧
          AtlasSame C'.O C'.phi (hC'C'.f (j, w)) (h.f (i, y)) ∧
          ∀ (j' : κ), AtlasInChart C'.O (h.f (i, y)) j' →
            AtlasInChart C'.O (hC'C'.f (j, w)) j' ∧
            hC'C'.unit j j' w = h.unit i j' y * hInv.unit j i w ∧
            hC'C'.shift j j' w = (h.unit i j' y)⁻¹ * hInv.shift j i w + h.shift i j' y) ∧
        CalibratedAffineComparisonGermEq C' C' hC'C' (idCalibratedAffineHom C')) := by
  obtain ⟨g, hRecg, hEg⟩ := (hProj.2.2.1.2.2 Λ ι C hObj).1
  have hUniqG : ∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] g :=
    fun g' hRec' => (hProj.2.2.1.2.1 ι C hObj.1 hObj.2.2.2.1 hObj.2.2.2.2.1 hObj.2.2.2.2.2.2.2.2.1).2.1 g' g hRec' hRecg
  have hLam : normalProlongationLambda g (fun _ => 1) 0 = Λ := hObj.2.2.2.2.2.2.2.2.2.2 g hRecg
  obtain ⟨κ, hFinκ, S, hS, hRS, hCan⟩ := hExists Λ g hEg
  obtain ⟨⟨V, Tcal, hCal, hSat⟩, _⟩ := hCalCard.2.1 Λ κ hFinκ S hS
  rcases S with ⟨U, O, phi, alpha, c, Q, G, H, I, Y, T⟩
  obtain ⟨V', C', hV'sub, hSat', hUeq, hOeq, hphieq, halphaeq, hceq, _, _, hQ0, hQsame, hObjC', hRecC', hG', hShift', hFr'⟩ :=
    hProj.2.2.2.1 Λ κ hFinκ (U, O, phi, alpha, c, Q, G, H, I, Y, T) hS g hRS V Tcal hCal hSat
  obtain ⟨h, hhComp, hhBase⟩ := hRecogAff.1 Λ ι C hObj g hRecg κ hFinκ
    (U, O, phi, alpha, c, Q, G, H, I, Y, T) hS hCan C' hObjC' hRecC'
    (fun j => by rw [hUeq]; exact (hV'sub j).trans (hCal.1.1 j).2)
    (by rw [hUeq]; exact hSat') (by rw [hUeq]; exact hOeq) hphieq halphaeq hceq hQ0 hQsame
  obtain ⟨hInv, hInvComp, _, _, hInvId, hInvVsrc, hInvVtgt, hInvF, hInvFInv, hInvLaw⟩ :=
    hRecogAff.2.1.2.2 Λ ι κ C C' hObj hObjC' h hhComp
  have hInvBase : hInv.base = id := hInvId hhBase
  obtain ⟨hCC, hCCComp, hCCBase, hCCLaw⟩ :=
    hRecogAff.2.1.2.1 Λ ι κ ι C C' C hObj hObjC' hObj h hInv hhComp hInvComp
  have hCCId : hCC.base = id := by rw [hCCBase, hInvBase, hhBase]; rfl
  have hCCEq : CalibratedAffineComparisonGermEq C C hCC (idCalibratedAffineHom C) :=
    (hRecogAff.2.2.1 Λ ι ι C C hObj hObj g g hRecg hRecg).2.2 hCC (idCalibratedAffineHom C) hCCComp
      (hRecogAff.2.1.1 Λ ι C hObj) (by rw [hCCId]; exact EventuallyEq.rfl)
  obtain ⟨hC'C', hC'C'Comp, hC'C'Base, hC'C'Law⟩ :=
    hRecogAff.2.1.2.1 Λ κ ι κ C' C C' hObjC' hObj hObjC' hInv h hInvComp hhComp
  have hC'C'Id : hC'C'.base = id := by rw [hC'C'Base, hhBase, hInvBase]; rfl
  have hC'C'Eq : CalibratedAffineComparisonGermEq C' C' hC'C' (idCalibratedAffineHom C') :=
    (hRecogAff.2.2.1 Λ κ κ C' C' hObjC' hObjC' g g hRecC' hRecC').2.2 hC'C' (idCalibratedAffineHom C') hC'C'Comp
      (hRecogAff.2.1.1 Λ κ C' hObjC') (by rw [hC'C'Id]; exact EventuallyEq.rfl)
  exact ⟨g, κ, hFinκ, (U, O, phi, alpha, c, Q, G, H, I, Y, T), V, Tcal, C', h, hInv,
    hRecg, hUniqG, hEg, hLam, hS, hRS, hCan, hCal, hObjC', hRecC',
    ⟨by rw [hUeq]; exact hV'sub, by rw [hUeq]; exact hSat', by rw [hUeq]; exact hOeq,
      hphieq, halphaeq, hceq, hQ0, hQsame, hG', hShift', hFr'⟩,
    hhComp, hhBase, hInvComp, hInvBase, hInvVsrc, hInvVtgt, hInvF, hInvFInv, hInvLaw,
    ⟨hCC, hCCComp, hCCId, hCCLaw, hCCEq⟩, ⟨hC'C', hC'C'Comp, hC'C'Id, hC'C'Law, hC'C'Eq⟩⟩

private lemma cal_clause1c
    (hRecogAff : T_5_7_affine_recognition_v1)
    (hRecog : T_4_3_ray_recognition)
    (Λ : ℂ) (ι κ ι' κ' : Type) (hFin1 : Fintype ι') (hFin2 : Fintype κ')
    (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
    (S₁ : RayTuple ι') (S₂ : RayTuple κ') (g₁ g₂ : MetricField)
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    (hRec₁ : CalibratedAffineRecovers C₁ g₁) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    (hRS₁ : RayRecoversT S₁ g₁) (hRS₂ : RayRecoversT S₂ g₂) :
    (CalibratedAffineComparable C₁ C₂ ↔ RayComparableT S₁ S₂) ∧
    (CalibratedAffineComparable C₁ C₂ ↔ FixedMarkIsometric g₁ g₂) ∧
    (let MetFix := {F : MPt → MPt // IsFixedMarkIsometryVia F g₁ g₂}
     let RayFix := {h : RayHom ι' κ' // IsRayComparisonT S₁ S₂ h}
     let CalFix := {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ C₂ h}
     let QMetFix := Quot (fun a b : MetFix => a.1 =ᶠ[𝓝 (0 : MPt)] b.1)
     let QRayFix := Quot (fun a b : RayFix => RayComparisonGermEqT S₁ S₂ a.1 b.1)
     let QCalFix := Quot (fun a b : CalFix => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1)
     ∃ (eMetRay : QMetFix ≃ QRayFix) (eMetCal : QMetFix ≃ QCalFix) (eRayCal : QRayFix ≃ QCalFix),
       (∀ h : RayFix, ∀ F : MetFix, eMetRay (Quot.mk _ F) = Quot.mk _ h ↔
         F.1 =ᶠ[𝓝 (0 : MPt)] RayHom.base h.1) ∧
       (∀ h : CalFix, ∀ F : MetFix, eMetCal (Quot.mk _ F) = Quot.mk _ h ↔
         F.1 =ᶠ[𝓝 (0 : MPt)] h.1.base) ∧
       (∀ q : QMetFix, eRayCal (eMetRay q) = eMetCal q)) := by
  classical
  have hFFRay := (hRecog Λ ι' hFin1 S₁ hS₁).2.2 κ' hFin2 S₂ hS₂ g₁ g₂ hRS₁ hRS₂
  have hFFCal := hRecogAff.2.2.1 Λ ι κ C₁ C₂ hObj₁ hObj₂ g₁ g₂ hRec₁ hRec₂
  have hC2M : CalibratedAffineComparable C₁ C₂ ↔ FixedMarkIsometric g₁ g₂ :=
    ⟨fun ⟨h, hc⟩ => ⟨h.base, hFFCal.1 h hc⟩, fun ⟨F, hF⟩ => let ⟨h, hc, _⟩ := hFFCal.2.1 F hF; ⟨h, hc⟩⟩
  have hR2M : RayComparableT S₁ S₂ ↔ FixedMarkIsometric g₁ g₂ :=
    ⟨fun ⟨ψ, V, V', f, f', B, hc⟩ => ⟨ψ, hFFRay.1 (ψ, V, V', f, f', B) hc⟩,
     fun ⟨F, hF⟩ => let ⟨⟨ψ, V, V', f, f', B⟩, hc, _⟩ := hFFRay.2.1 F hF; ⟨ψ, V, V', f, f', B, hc⟩⟩
  refine ⟨hC2M.trans hR2M.symm, hC2M, ?_⟩
  let MetFix := {F : MPt → MPt // IsFixedMarkIsometryVia F g₁ g₂}
  let RayFix := {h : RayHom ι' κ' // IsRayComparisonT S₁ S₂ h}
  let CalFix := {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ C₂ h}
  let rM : MetFix → MetFix → Prop := fun a b => a.1 =ᶠ[𝓝 (0 : MPt)] b.1
  let rR : RayFix → RayFix → Prop := fun a b => RayComparisonGermEqT S₁ S₂ a.1 b.1
  let rC : CalFix → CalFix → Prop := fun a b => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1
  -- `QMetFix ≃ QRayFix`
  have hrR_base : ∀ a b : RayFix, rR a b → RayHom.base a.1 =ᶠ[𝓝 (0 : MPt)] RayHom.base b.1 :=
    fun a b h => h.1
  have hrC_base : ∀ a b : CalFix, rC a b → a.1.base =ᶠ[𝓝 (0 : MPt)] b.1.base :=
    fun a b h => h.1
  let liftRay : MetFix → RayFix := fun F =>
    let h := Classical.choose (hFFRay.2.1 F.1 F.2)
    ⟨h, (Classical.choose_spec (hFFRay.2.1 F.1 F.2)).1⟩
  have hLiftRayBase : ∀ F : MetFix, RayHom.base (liftRay F).1 =ᶠ[𝓝 (0 : MPt)] F.1 :=
    fun F => (Classical.choose_spec (hFFRay.2.1 F.1 F.2)).2
  let toRay : Quot rM → Quot rR := Quot.lift (fun F => Quot.mk rR (liftRay F)) fun F₁ F₂ hEq =>
    Quot.sound (hFFRay.2.2 _ _ (liftRay F₁).2 (liftRay F₂).2 ((hLiftRayBase F₁).trans (hEq.trans (hLiftRayBase F₂).symm)))
  let fromRay : Quot rR → Quot rM := Quot.lift (fun h => Quot.mk rM ⟨RayHom.base h.1, hFFRay.1 h.1 h.2⟩) fun h₁ h₂ hEq =>
    Quot.sound (hrR_base h₁ h₂ hEq)
  have hRayLeft : ∀ q : Quot rM, fromRay (toRay q) = q :=
    Quot.ind fun F => Quot.sound (hLiftRayBase F)
  have hRayRight : ∀ q : Quot rR, toRay (fromRay q) = q :=
    Quot.ind fun h => Quot.sound (hFFRay.2.2 _ _ (liftRay _).2 h.2 (hLiftRayBase _))
  let eMetRay : Quot rM ≃ Quot rR := ⟨toRay, fromRay, hRayLeft, hRayRight⟩
  -- `QMetFix ≃ QCalFix`
  let liftCal : MetFix → CalFix := fun F =>
    let h := Classical.choose (hFFCal.2.1 F.1 F.2)
    ⟨h, (Classical.choose_spec (hFFCal.2.1 F.1 F.2)).1⟩
  have hLiftCalBase : ∀ F : MetFix, (liftCal F).1.base =ᶠ[𝓝 (0 : MPt)] F.1 :=
    fun F => (Classical.choose_spec (hFFCal.2.1 F.1 F.2)).2
  let toCal : Quot rM → Quot rC := Quot.lift (fun F => Quot.mk rC (liftCal F)) fun F₁ F₂ hEq =>
    Quot.sound (hFFCal.2.2 _ _ (liftCal F₁).2 (liftCal F₂).2 ((hLiftCalBase F₁).trans (hEq.trans (hLiftCalBase F₂).symm)))
  let fromCal : Quot rC → Quot rM := Quot.lift (fun h => Quot.mk rM ⟨h.1.base, hFFCal.1 h.1 h.2⟩) fun h₁ h₂ hEq =>
    Quot.sound (hrC_base h₁ h₂ hEq)
  have hCalLeft : ∀ q : Quot rM, fromCal (toCal q) = q :=
    Quot.ind fun F => Quot.sound (hLiftCalBase F)
  have hCalRight : ∀ q : Quot rC, toCal (fromCal q) = q :=
    Quot.ind fun h => Quot.sound (hFFCal.2.2 _ _ (liftCal _).2 h.2 (hLiftCalBase _))
  let eMetCal : Quot rM ≃ Quot rC := ⟨toCal, fromCal, hCalLeft, hCalRight⟩
  have hEqvM : Equivalence rM := ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  refine ⟨eMetRay, eMetCal, eMetRay.symm.trans eMetCal, ?_, ?_, fun q => by simp [Equiv.trans_apply]⟩
  · intro h F
    constructor
    · intro hEq
      have h1 := congrArg eMetRay.symm hEq
      rw [eMetRay.symm_apply_apply] at h1
      exact Quotient.exact (s := ⟨rM, hEqvM⟩) h1
    · intro hEq
      have h1 : Quot.mk rM F = eMetRay.symm (Quot.mk rR h) := Quot.sound hEq
      rw [h1, eMetRay.apply_symm_apply]
  · intro h F
    constructor
    · intro hEq
      have h1 := congrArg eMetCal.symm hEq
      rw [eMetCal.symm_apply_apply] at h1
      exact Quotient.exact (s := ⟨rM, hEqvM⟩) h1
    · intro hEq
      have h1 : Quot.mk rM F = eMetCal.symm (Quot.mk rC h) := Quot.sound hEq
      rw [h1, eMetCal.apply_symm_apply]

private lemma cal_clause1d
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (Λ : ℂ) (ι κ : Type) (hFin1 : Fintype ι) (hFin2 : Fintype κ)
    (S₁ : RayTuple ι) (S₂ : RayTuple κ) (g₁ g₂ : MetricField)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    (hRS₁ : RayRecoversT S₁ g₁) (hRS₂ : RayRecoversT S₂ g₂) :
    ∃ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (C₁ : CalibratedAffineTuple ι)
      (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (C₂ : CalibratedAffineTuple κ),
      IsContactDualTranslation S₁ V₁ Tcal₁ ∧ IsContactDualTranslation S₂ V₂ Tcal₂ ∧
      IsCalibratedAffineObject Λ C₁ ∧ CalibratedAffineRecovers C₁ g₁ ∧
      IsCalibratedAffineObject Λ C₂ ∧ CalibratedAffineRecovers C₂ g₂ ∧
      match S₁, S₂ with
      | (_, O₁, phi1, alpha1, c1, Q₁, G₁, _, _, Y₁, _),
        (_, O₂, phi2, alpha2, c2, Q₂, G₂, _, _, Y₂, _) =>
        (∀ i, C₁.U i ⊆ V₁ i) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O₁ (Q₁ 0 ab1 ab2 z0) i →
          atlasCoord phi1 (Q₁ 0 ab1 ab2 z0) i ∈ C₁.U i) ∧
        C₁.O = (fun i j => O₁ i j ∩ C₁.U i ∩ (phi1 i j) ⁻¹' C₁.U j) ∧
        C₁.phi = phi1 ∧ C₁.alpha = alpha1 ∧ C₁.c = c1 ∧
        (∀ ab1 ab2 z, C₁.Q 0 ab1 ab2 z = Q₁ 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O₁ phi1 (C₁.Q x ab1 ab2 z) (Q₁ x ab1 ab2 z)) ∧
        (∀ i j, ∀ y ∈ C₁.O i j,
          (G₁ i j y).mulVec (Tcal₁ i y) = (c1 i j y)⁻¹ • Tcal₁ j (phi1 i j y) ∧
          (G₁ i j y).mulVec (Y₁ i y) = Y₁ j (phi1 i j y) + C₁.a i j y • Tcal₁ j (phi1 i j y)) ∧
        (∀ j, C₂.U j ⊆ V₂ j) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O₂ (Q₂ 0 ab1 ab2 z0) j →
          atlasCoord phi2 (Q₂ 0 ab1 ab2 z0) j ∈ C₂.U j) ∧
        C₂.O = (fun i j => O₂ i j ∩ C₂.U i ∩ (phi2 i j) ⁻¹' C₂.U j) ∧
        C₂.phi = phi2 ∧ C₂.alpha = alpha2 ∧ C₂.c = c2 ∧
        (∀ ab1 ab2 z, C₂.Q 0 ab1 ab2 z = Q₂ 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O₂ phi2 (C₂.Q x ab1 ab2 z) (Q₂ x ab1 ab2 z)) ∧
        (∀ i j, ∀ y ∈ C₂.O i j,
          (G₂ i j y).mulVec (Tcal₂ i y) = (c2 i j y)⁻¹ • Tcal₂ j (phi2 i j y) ∧
          (G₂ i j y).mulVec (Y₂ i y) = Y₂ j (phi2 i j y) + C₂.a i j y • Tcal₂ j (phi2 i j y)) ∧
        ∀ h : RayHom ι κ, IsRayComparisonT S₁ S₂ h →
          ∃ hAff : CalibratedAffineHom ι κ,
            IsCalibratedAffineComparison C₁ C₂ hAff ∧
            hAff.base = h.1 ∧
            ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι) (j : κ) (A : P81SourceComparison),
              AtlasInChart C₁.O (C₁.Q 0 ab1 ab2 z0) i →
              let y0 := atlasCoord phi1 (C₁.Q 0 ab1 ab2 z0) i
              y0 ∈ A.ray.source →
              IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A →
              ∃ U0 : Set P81RayChart, IsOpen U0 ∧ y0 ∈ U0 ∧ U0 ⊆ A.ray.source ∧
                ∀ y ∈ U0, y ∈ hAff.Vsrc i ∧ AtlasInChart C₂.O (hAff.f (i, y)) j ∧
                  A.ray y = atlasCoord phi2 (hAff.f (i, y)) j ∧
                  A.unit y = hAff.unit i j y ∧ A.shift y = hAff.shift i j y := by
  obtain ⟨⟨V₁, Tcal₁, hCal₁, hSat₁⟩, _⟩ := hCalCard.2.1 Λ ι hFin1 S₁ hS₁
  obtain ⟨⟨V₂, Tcal₂, hCal₂, hSat₂⟩, _⟩ := hCalCard.2.1 Λ κ hFin2 S₂ hS₂
  rcases S₁ with ⟨U₁, O₁, phi1, alpha1, c1, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, phi2, alpha2, c2, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  obtain ⟨V₁', C₁, hV₁'sub, hSat₁', hU₁', hO₁', hφ₁', hα₁', hc₁', _, _, hQ₁0, hQ₁S, hObjC₁, hRecC₁, hG₁', _, hFr₁'⟩ :=
    hProj.2.2.2.1 Λ ι hFin1 (U₁, O₁, phi1, alpha1, c1, Q₁, G₁, H₁, I₁, Y₁, T₁) hS₁ g₁ hRS₁ V₁ Tcal₁ hCal₁ hSat₁
  obtain ⟨V₂', C₂, hV₂'sub, hSat₂', hU₂', hO₂', hφ₂', hα₂', hc₂', _, _, hQ₂0, hQ₂S, hObjC₂, hRecC₂, hG₂', _, hFr₂'⟩ :=
    hProj.2.2.2.1 Λ κ hFin2 (U₂, O₂, phi2, alpha2, c2, Q₂, G₂, H₂, I₂, Y₂, T₂) hS₂ g₂ hRS₂ V₂ Tcal₂ hCal₂ hSat₂
  refine ⟨V₁, Tcal₁, C₁, V₂, Tcal₂, C₂, hCal₁, hCal₂, hObjC₁, hRecC₁, hObjC₂, hRecC₂,
    by rw [hU₁']; exact hV₁'sub, by rw [hU₁']; exact hSat₁', by rw [hU₁']; exact hO₁',
    hφ₁', hα₁', hc₁', hQ₁0, hQ₁S, hG₁',
    by rw [hU₂']; exact hV₂'sub, by rw [hU₂']; exact hSat₂', by rw [hU₂']; exact hO₂',
    hφ₂', hα₂', hc₂', hQ₂0, hQ₂S, hG₂', ?_⟩
  intro h hComp
  exact hProj.2.2.2.2 Λ ι κ hFin1 hFin2 _ _ hS₁ hS₂ V₁ Tcal₁ V₂ Tcal₂ C₁ C₂ hCal₁ hCal₂ hObjC₁ hObjC₂
    (by rw [hU₁']; exact hV₁'sub) (by rw [hU₁']; exact hSat₁') (by rw [hU₁']; exact hO₁') hφ₁' hα₁' hc₁' hQ₁0 hQ₁S hG₁' hFr₁'
    (by rw [hU₂']; exact hV₂'sub) (by rw [hU₂']; exact hSat₂') (by rw [hU₂']; exact hO₂') hφ₂' hα₂' hc₂' hQ₂0 hQ₂S hG₂' hFr₂'
    h hComp


/-! ### 2. Clause 2: Moving Physical Full-Spin Arrows, Base Pullbacks, & 5-Way Hom Bijections -/

private lemma cal_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma cal_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h12 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h12.1, by rw [← h12.2, h1.2, h2.2]⟩

private lemma cal_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι} (hSame : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have h := cal_atlasSame_trans hAt (cal_atlasSame_symm hAt hSame) (⟨hp, rfl⟩ : AtlasSame O φ p (i, atlasCoord φ p i))
  exact ⟨h.1, h.2⟩

private lemma cal_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := cal_atlasInChart_of_same hAt (⟨hk.1.self_of_nhds, rfl⟩ : AtlasSame O φ (g x₀) (k, atlasCoord φ (g x₀) k)) hi
  have hCont : ContinuousAt (fun x => atlasCoord φ (g x) k) x₀ := hk.2.continuousAt
  have hEv : ∀ᶠ x in 𝓝 x₀, AtlasInChart O (g x) k ∧ atlasCoord φ (g x) k ∈ O k i :=
    hk.1.and (hCont.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1))
  refine ⟨hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).1, ?_⟩
  have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) :=
    hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).2.symm
  have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ :=
    (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
  exact hComp.congr_of_eventuallyEq hEq

private lemma cal_atlasMap_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {i : ι}
    (hEx : ∃ k, IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  obtain ⟨k, hk⟩ := hEx
  exact cal_atlasHolAt_inChart hAt hk hi

private lemma cal_contact_kodaira_law
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hSky₁ : IsSkyIncidence C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q)
    (hSky₂ : IsSkyIncidence C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q)
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hV : IsAtlasNbhd C₁.U C₁.O C₁.phi V {p | ∃ a b z, p = C₁.Q 0 a b z})
    (hf : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi V f)
    (hMap : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x a b z)
        (C₂.Q (ψ x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ) (μ : ℂ),
      AtlasInChart C₁.O (C₁.Q x a b z) i →
      let y := atlasCoord C₁.phi (C₁.Q x a b z) i
      y ∈ V i → AtlasInChart C₂.O (f (i, y)) j →
      (∀ v, C₂.alpha j (atlasCoord C₂.phi (f (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f (i, u)) j) y v) = μ * C₁.alpha i y v) →
      ∀ (a' b' : Bool) (w : ℂ × ℂ),
        AtlasSame C₂.O C₂.phi (f (i, y)) (C₂.Q (ψ x) a' b' w) →
        AtlasInChart C₂.O (C₂.Q (ψ x) a' b' w) j →
        ∀ v : MPt,
          skyKod C₂.phi C₂.alpha C₂.Q (ψ x) (fderiv ℂ ψ x v) a' b' w j =
            μ * skyKod C₁.phi C₁.alpha C₁.Q x v a b z i := by
  have hΨ : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hψ0] using hψ.continuousAt.tendsto
  have hT := hΨ.eventually ((hLift κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and
    ((hChart κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and hSky₂.2.2.2))
  filter_upwards [hT, hψ.eventually_analyticAt,
    hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hSky₁, hMap.eventually_nhds]
    with x hx hψx hChartx hMapx a b z i j μ hi y hy hj hμ a' b' w hIm hWj
  let q := fun u : MPt => atlasCoord C₁.phi (C₁.Q u a b z) i
  have hfJ := cal_atlasMap_inChart hSky₂.1 (hf.2 (i, y) hy) hj
  let F := fun u : Fin 5 → ℂ => atlasCoord C₂.phi (f (i, u)) j
  let g := fun u : MPt => F (q u)
  have hfixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) x :=
    (hasFDerivAt_prodMk_left x z).differentiableAt
  obtain ⟨hqChart, hqd⟩ := hChartx a b z i hi
  have hq : DifferentiableAt ℂ q x := (hqd.differentiableAt (by decide)).fun_comp' x hfixZ
  have hqLocal := hfixZ.continuousAt.tendsto.eventually hqChart
  have hVLocal : ∀ᶠ u in 𝓝 x, q u ∈ V i := hq.continuousAt.tendsto.eventually ((hV.1 i).1.mem_nhds hy)
  have hFLocal := hq.continuousAt.tendsto.eventually hfJ.1
  have hExist : ∀ᶠ u in 𝓝 x, ∃ a₁ b₁ w₁, AtlasSame C₂.O C₂.phi (C₂.Q (ψ u) a₁ b₁ w₁) (j, g u) := by
    filter_upwards [hMapx, hqLocal, hVLocal, hFLocal] with u hu hqi hvi hfj
    obtain ⟨r₁, r₂, hr⟩ := hu
    obtain ⟨p₀, h₀, hVp, hTarget⟩ := hr a b z
    have hp : AtlasSame C₁.O C₁.phi (C₁.Q u a b z) (i, q u) := ⟨hqi, rfl⟩
    have hsp := cal_atlasSame_trans hSky₁.1 (cal_atlasSame_symm hSky₁.1 h₀) hp
    have hff := hf.1 p₀ (i, q u) hVp hvi hsp
    have ht : AtlasSame C₂.O C₂.phi (f (i, q u)) (j, g u) := ⟨hfj, rfl⟩
    exact ⟨_, _, _, cal_atlasSame_trans hSky₂.1 (cal_atlasSame_symm hSky₂.1 hTarget)
      (cal_atlasSame_trans hSky₂.1 hff ht)⟩
  have hW : AtlasSame C₂.O C₂.phi (C₂.Q (ψ x) a' b' w) (j, g x) :=
    cal_atlasSame_trans hSky₂.1 (cal_atlasSame_symm hSky₂.1 hIm) ⟨hj, rfl⟩
  obtain ⟨L, hL0, hLd, hLocalL⟩ := hx.1 a' b' w j hWj
  have hwCoord : atlasCoord C₂.phi (C₂.Q (ψ x) a' b' w) j = g x := hW.2
  rw [hwCoord] at hL0 hLd hLocalL
  let Z := fun u : MPt => L (ψ u, g u)
  have hZ0 : Z x = w := hL0
  have hg : DifferentiableAt ℂ g x := hfJ.2.fun_comp' x hq
  have hPair := hψx.differentiableAt.prodMk hg
  have hZ : DifferentiableAt ℂ Z x := hLd.fun_comp' x hPair
  have hPairLocal := hPair.continuousAt.tendsto.eventually hLocalL
  let R := fun s : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q s.1 a' b' s.2) j
  have hEq : (fun u => R (ψ u, Z u)) =ᶠ[𝓝 x] g := by
    filter_upwards [hExist, hPairLocal] with u hu hl
    exact (hl hu).2
  have hR : DifferentiableAt ℂ R (ψ x, Z x) := by
    rw [hZ0]; exact ((hx.2.1 a' b' w j hWj).2).differentiableAt (by decide)
  have hLegendrian : ∀ v, C₂.alpha j (g x) (fderiv ℂ (fun z' => R (ψ x, z')) (Z x) v) = 0 := by
    rw [hZ0, ← hwCoord]; exact hx.2.2.2.2.1 a' b' w j hWj
  have hK := hChain q F R ψ Z x (C₁.alpha i (q x)) (C₂.alpha j (g x)) μ hq hfJ.2 hR
    hψx.differentiableAt hZ hEq hμ hLegendrian
  rw [hZ0] at hK
  intro v
  simpa only [skyKod, hwCoord, R, q] using hK v

private lemma cal_skyKod_pullback {ι : Type} {U O φ α Q}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {F : MPt → MPt} {x : MPt} {a b : Bool} {z : ℂ × ℂ} {i : ι}
    (hFD : DifferentiableAt ℂ F x)
    (hHol : ∃ k, IsAtlasHolAt O φ (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2) (F x, z) k)
    (hi : AtlasInChart O (Q (F x) a b z) i) (v : MPt) :
    skyKod φ α (fun u => Q (F u)) x v a b z i =
      skyKod φ α Q (F x) (fderiv ℂ F x v) a b z i := by
  have hQAt := cal_atlasMap_inChart hAt hHol hi
  have hFixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) (F x) := (hasFDerivAt_prodMk_left (F x) z).differentiableAt
  have hQx : DifferentiableAt ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x) := by
    simpa only [Function.comp_def] using hQAt.2.comp (F x) hFixZ
  unfold skyKod
  have hComp : HasFDerivAt (fun u : MPt => atlasCoord φ (Q (F u) a b z) i)
      ((fderiv ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x)).comp (fderiv ℂ F x)) x :=
    hQx.hasFDerivAt.comp x hFD.hasFDerivAt
  rw [hComp.fderiv, ContinuousLinearMap.comp_apply]

private lemma cal_skyKod_chart_change {ι : Type} {U O φ α c Q}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    (hCon : IsHoloContact U O φ α c)
    {x : MPt} {a b : Bool} {z : ℂ × ℂ} {i₀ i : ι}
    (hHol : ∃ k, IsAtlasHolAt O φ (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2) (x, z) k)
    (hi₀ : AtlasInChart O (Q x a b z) i₀) (hi : AtlasInChart O (Q x a b z) i) (v : MPt) :
    skyKod φ α Q x v a b z i =
      c i₀ i (atlasCoord φ (Q x a b z) i₀) * skyKod φ α Q x v a b z i₀ := by
  have hQ₀ := cal_atlasMap_inChart hAt hHol hi₀
  have hFixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) x := (hasFDerivAt_prodMk_left x z).differentiableAt
  have hq₀D : DifferentiableAt ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i₀) x := by
    simpa only [Function.comp_def] using hQ₀.2.comp x hFixZ
  have hO := cal_atlasInChart_of_same hAt (⟨hi₀, rfl⟩ : AtlasSame O φ (Q x a b z) (i₀, atlasCoord φ (Q x a b z) i₀)) hi
  have hφD : DifferentiableAt ℂ (φ i₀ i) (atlasCoord φ (Q x a b z) i₀) :=
    (hAt.2.2.2.1 i₀ i _ hO.1).differentiableAt ((hAt.2.1 i₀ i).1.mem_nhds hO.1)
  have hEvEq : (fun u : MPt => atlasCoord φ (Q u a b z) i) =ᶠ[𝓝 x]
      fun u => φ i₀ i (atlasCoord φ (Q u a b z) i₀) := by
    filter_upwards [hFixZ.continuousAt.tendsto.eventually hQ₀.1,
      hq₀D.continuousAt.tendsto.eventually ((hAt.2.1 i₀ i).1.mem_nhds hO.1)] with u h1 h2
    exact (hAt.2.2.2.2.2.2.1 (Q u a b z).1 i₀ i (Q u a b z).2 h1 h2).2.symm
  unfold skyKod
  have hComp : HasFDerivAt (fun u : MPt => φ i₀ i (atlasCoord φ (Q u a b z) i₀))
      ((fderiv ℂ (φ i₀ i) (atlasCoord φ (Q x a b z) i₀)).comp
        (fderiv ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i₀) x)) x :=
    hφD.hasFDerivAt.comp x hq₀D.hasFDerivAt
  rw [hEvEq.fderiv_eq, hComp.fderiv, ContinuousLinearMap.comp_apply, ← hO.2]
  exact hCon.2.2.2.2 i₀ i (atlasCoord φ (Q x a b z) i₀) hO.1 _

private lemma cal_rayKodModel_smul_left (μ : ℂ) (lam pi : Fin 2 → ℂ) (v : MPt) :
    rayKodModel (μ • lam) pi v = μ * rayKodModel lam pi v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma cal_rayKodModel_smul_right (μ : ℂ) (lam pi : Fin 2 → ℂ) (v : MPt) :
    rayKodModel lam (μ • pi) v = μ * rayKodModel lam pi v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma cal_metricPair_pullback (F : MPt → MPt) (g : MetricField) (x v u : MPt) :
    metricPair (ActualNonlinearMetricPullback.pullback F g x) v u =
      metricPair (g (F x)) (fderiv ℂ F x v) (fderiv ℂ F x u) := by
  let J := ActualNonlinearMetricPullback.jacobian F x
  have hJv : J.mulVec v = fderiv ℂ F x v := by
    have h1 := LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
    simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using h1
  have hJu : J.mulVec u = fderiv ℂ F x u := by
    have h1 := LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap u
    simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using h1
  unfold metricPair ActualNonlinearMetricPullback.pullback
  change dotProduct v ((Jᵀ * g (F x) * J).mulVec u) = dotProduct (fderiv ℂ F x v) ((g (F x)).mulVec (fderiv ℂ F x u))
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hJv, hJu]

private lemma cal_pullback_id_eq (g : MetricField) :
    ActualNonlinearMetricPullback.pullback id g = g := by
  funext x; ext a b
  unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
  have hJ : LinearMap.toMatrix' (fderiv ℂ (id : MPt → MPt) x).toLinearMap = 1 := by
    rw [fderiv_id]; ext p q; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl

private lemma cal_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have hM : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext a b
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [Matrix.mul_apply, FixedTangent.metric, epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two]
  intro h0
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

private lemma cal_clause2_reduction
    (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
    (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A ↔
      (AnalyticAt ℂ h.base 0 ∧
        ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ' ∧
        φ₂ (ψ₂ (h.base 0)) = h.base 0 ∧
        HasFDerivAt h.base
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (h.base 0)) *
            E₂ (ψ₂ (h.base 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
      IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h.base C₂) { h with base := id } := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨⟨h1, h2, h3, h4⟩, analyticAt_id, rfl, hasFDerivAt_id 0, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · intro ⟨⟨h1, h2, h3, h4⟩, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private lemma cal_clause2a
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecogAff : T_5_7_affine_recognition_v1)
    (hRecog : T_4_3_ray_recognition)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (Λ : ℂ) (κ κ' : Type) (hFinκ' : Fintype κ')
    (C₂ : CalibratedAffineTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField)
    (hObj₂ : IsCalibratedAffineObject Λ C₂) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    (hS₂ : IsRayObjectT Λ S₂) (hRS₂ : RayRecoversT S₂ g₂)
    (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) :
    ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
      ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        AnalyticAt ℂ F 0 →
        ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂' →
        φ₂ (ψ₂ (F 0)) = F 0 →
        HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) *
            E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C₂) ∧
        CalibratedAffineRecovers (calibratedAffineBasePullback F C₂)
          (ActualNonlinearMetricPullback.pullback F g₂) := by
  classical
  -- Build a calibrated affine realization `C₂'` of `S₂` and a fixed-mark comparison `h₂ : C₂ → C₂'` over `id`!
  obtain ⟨V₂, Tcal₂, C₂', _, hObj₂', hRec₂', _, _, hC2'⟩ :=
    cal_clause1a hProj hRecog hCalCard Λ κ' hFinκ' S₂ hS₂ g₂ hRS₂
  rcases S₂ with ⟨U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S⟩
  obtain ⟨hU₂'sub, _, hO₂'eq, hφ₂'eq, hα₂'eq, _, _, hQsame₂', _, _, _⟩ := hC2'
  have hIsoId : IsFixedMarkIsometryVia id g₂ g₂ :=
    ⟨analyticAt_id, rfl, hasFDerivAt_id 0, Eventually.of_forall fun x => congrFun (cal_pullback_id_eq g₂) x⟩
  obtain ⟨h₂, hh₂, hh₂Base⟩ := (hRecogAff.2.2.1 Λ κ κ' C₂ C₂' hObj₂ hObj₂' g₂ g₂ hRec₂ hRec₂').2.1 id hIsoId
  -- Collect all open neighborhoods around `0 : MPt` needed on `C₂`, `C₂'`, and `h₂`
  obtain ⟨W_hol, hWhol, hHol2⟩ := hObj₂.1.2.2.1
  obtain ⟨W_ext, hWext, hExt2⟩ := hObj₂.2.2.2.2.2.2.2.2.2.1
  have hKod := cal_contact_kodaira_law hLift hChain hChart hObj₂.1 hObj₂'.1 h₂.base h₂.Vsrc h₂.f
    hh₂.1 hh₂.2.1 hh₂.2.2.2.1 hh₂.2.2.2.2.2.1
    (hh₂.2.2.2.2.2.2.2.2.2.2.2.2.mono fun x ⟨r₁, r₂, hr⟩ => ⟨r₁, r₂, fun a b z => (hr a b z).1⟩)
  have hW_ok : ∀ᶠ x₀ in 𝓝 (0 : MPt),
      (∀ p q : Index, AnalyticAt ℂ (fun x => g₂ x p q) x₀) ∧
      x₀ ∈ interior W_hol ∧
      (∀ᶠ x in 𝓝 x₀, IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x) ∧
      (∀ᶠ x in 𝓝 x₀,
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i →
          DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C₂.tau y.1 ab1 ab2 y.2 i) (x, z)) ∧
        (∀ (b : Bool) (z : ℂ × ℂ) (i : κ), z.1 ≠ 0 →
          AtlasInChart C₂.O (C₂.Q x false b z) i → AtlasInChart C₂.O (C₂.Q x true b (z.1⁻¹, z.2)) i →
          C₂.tau x false b z i = C₂.tau x true b (z.1⁻¹, z.2) i) ∧
        (∀ (ab1 : Bool) (z : ℂ × ℂ) (i : κ), z.2 ≠ 0 →
          AtlasInChart C₂.O (C₂.Q x ab1 false z) i → AtlasInChart C₂.O (C₂.Q x ab1 true (z.1, z.2⁻¹)) i →
          C₂.tau x ab1 false z i = C₂.tau x ab1 true (z.1, z.2⁻¹) i) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : κ),
          AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i → AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) j →
          let y := atlasCoord C₂.phi (C₂.Q x ab1 ab2 z) i
          C₂.tau x ab1 ab2 z j = (C₂.c i j y)⁻¹ * C₂.tau x ab1 ab2 z i + C₂.a i j y) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i →
          ∀ (v : MPt) (w : ℂ × ℂ),
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
            (v, w) ≠ 0 →
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C₂.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) ≠ 0)) ∧
      x₀ ∈ interior W_ext ∧
      (∀ᶠ x in 𝓝 x₀,
        (∀ a b : Index, g₂ x a b = g₂ x b a) ∧
        (g₂ x).det ≠ 0 ∧
        ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i →
          ∀ (v : MPt) (w : ℂ × ℂ),
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
            ∀ u : MPt, metricPair (g₂ x) v u = affineVerticalPairing C₂ x ab1 ab2 z i v w u) ∧
      h₂.base =ᶠ[𝓝 x₀] id ∧
      (∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
        AtlasMapsTo C₂.O C₂.phi C₂'.O C₂'.phi h₂.Vsrc h₂.f (C₂.Q x₀ a b z)
          (C₂'.Q (h₂.base x₀) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ a b z, AtlasSame O_S phi_S (C₂'.Q x a b z) (Q_S x a b z)) ∧
      IsSkyAt C₂'.O C₂'.phi C₂'.alpha C₂'.c C₂'.Q x₀ ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (j : κ'), AtlasInChart C₂'.O (C₂'.Q x₀ a b z) j →
        (∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x₀, z), AtlasInChart C₂'.O (C₂'.Q p.1 a b p.2) j) ∧
        ContDiffAt ℂ 2 (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂'.phi (C₂'.Q p.1 a b p.2) j) (x₀, z)) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : κ) (j : κ') (μ : ℂ),
        AtlasInChart C₂.O (C₂.Q x₀ a b z) i →
        let y := atlasCoord C₂.phi (C₂.Q x₀ a b z) i
        y ∈ h₂.Vsrc i → AtlasInChart C₂'.O (h₂.f (i, y)) j →
        (∀ v, C₂'.alpha j (atlasCoord C₂'.phi (h₂.f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord C₂'.phi (h₂.f (i, u)) j) y v) = μ * C₂.alpha i y v) →
        ∀ (a' b' : Bool) (w : ℂ × ℂ),
          AtlasSame C₂'.O C₂'.phi (h₂.f (i, y)) (C₂'.Q (h₂.base x₀) a' b' w) →
          AtlasInChart C₂'.O (C₂'.Q (h₂.base x₀) a' b' w) j →
          ∀ v : MPt,
            skyKod C₂'.phi C₂'.alpha C₂'.Q (h₂.base x₀) (fderiv ℂ h₂.base x₀ v) a' b' w j =
              μ * skyKod C₂.phi C₂.alpha C₂.Q x₀ v a b z i) := by
    have hRec2Ev : ∀ᶠ x₀ in 𝓝 (0 : MPt), ∀ p q : Index, AnalyticAt ℂ (fun x => g₂ x p q) x₀ := by
      rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
      exact (hRec₂.1 p q).eventually_analyticAt
    filter_upwards [hRec2Ev, interior_mem_nhds.mpr hWhol,
      hObj₂.1.2.2.2.eventually_nhds, hObj₂.2.2.2.2.1.eventually_nhds,
      interior_mem_nhds.mpr hWext, hRec₂.2.eventually_nhds,
      hh₂Base.eventually_nhds, hh₂.2.2.2.2.2.2.2.2.2.2.2.2,
      hQsame₂'.eventually_nhds, hObj₂'.1.2.2.2,
      hChart κ' C₂'.U C₂'.O C₂'.phi C₂'.alpha C₂'.c C₂'.Q hObj₂'.1, hKod]
      with x₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12⟩
    obtain ⟨r₁, r₂, hr⟩ := h8
    exact ⟨r₁, r₂, fun a b z => (hr a b z).1⟩
  have hTφ : Tendsto φ₂ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hAdm.1.2.2.2.1] using hAdm.1.2.2.1.continuousAt.tendsto
  obtain ⟨r₀, hr₀pos, hr₀sub⟩ := Metric.mem_nhds_iff.mp (hTφ.eventually hW_ok)
  let ρ₂' : ℝ := min ρ₂ r₀
  have hρ₂'pos : 0 < ρ₂' := lt_min hAdm.1.1.1 hr₀pos
  refine ⟨ρ₂', hρ₂'pos, min_le_left ρ₂ r₀, ?_⟩
  intro F A hFAn hψF hφψ hFD
  let a₀ : Point := ψ₂ (F 0)
  have ha₀Ball : a₀ ∈ Metric.ball (0 : Point) ρ₂ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hψF) (min_le_left ρ₂ r₀))
  have ha₀r₀ : a₀ ∈ Metric.ball (0 : Point) r₀ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hψF) (min_le_right ρ₂ r₀))
  have hOK := hr₀sub ha₀r₀
  dsimp only [Set.mem_ofPred_eq, a₀] at hOK
  rw [hφψ] at hOK
  obtain ⟨hg₂An, hF0Hol, hF0Sky, hF0Lift, hF0Ext, hF0Rec, hh₂Id, ⟨r₁0, r₂0, hr0⟩, hQsame0, hSky2'0, hChart2'0, hKod0⟩ := hOK
  have hAdmF := hAdm.2 F A hFAn ha₀Ball hφψ hFD
  have hS₂pb : IsRayObjectT Λ (rayBasePullback F (U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S)) := hAdmF.1
  have hRS₂pb : RayRecoversT (rayBasePullback F (U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S))
      (ActualNonlinearMetricPullback.pullback F g₂) := hAdmF.2
  -- Show `(jacobian F 0).det ≠ 0` and hence `∀ᶠ x in 𝓝 0, (jacobian F x).det ≠ 0`!
  have hJacF0 : ActualNonlinearMetricPullback.jacobian F 0 =
      (ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hFD.fderiv]
    exact LinearMap.toMatrix'_toLin' _
  have hφ₂Inv : (ActualNonlinearMetricPullback.jacobian φ₂ a₀).det ≠ 0 := by
    have hSpec := hAdm.1.2.2.2.2.2.2.2.2.2.2 a₀ ha₀Ball
    have hComp : (fun x => ψ₂ (φ₂ x)) =ᶠ[𝓝 a₀] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha₀Ball) fun x hx =>
        (hAdm.1.2.2.2.2.2.2.2.2.2.2 x hx).2.2.1
    have hFDComp : HasFDerivAt (fun x => ψ₂ (φ₂ x))
        ((fderiv ℂ ψ₂ (φ₂ a₀)).comp (fderiv ℂ φ₂ a₀)) a₀ :=
      hSpec.2.1.differentiableAt.hasFDerivAt.comp a₀ hSpec.1.differentiableAt.hasFDerivAt
    have hEqId : (fderiv ℂ ψ₂ (φ₂ a₀)).comp (fderiv ℂ φ₂ a₀) = ContinuousLinearMap.id ℂ Point := by
      rw [← hFDComp.fderiv, hComp.fderiv_eq, fderiv_id]
    have hMat : ActualNonlinearMetricPullback.jacobian ψ₂ (φ₂ a₀) *
        ActualNonlinearMetricPullback.jacobian φ₂ a₀ = 1 := by
      unfold ActualNonlinearMetricPullback.jacobian
      rw [← LinearMap.toMatrix'_comp]
      have h1 : (fderiv ℂ ψ₂ (φ₂ a₀)).toLinearMap.comp (fderiv ℂ φ₂ a₀).toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro v; exact congrArg (fun L : Point →L[ℂ] Point => L v) hEqId
      rw [h1, LinearMap.toMatrix'_id]
    intro h0
    have hd := congrArg Matrix.det hMat
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hE₂Inv : (E₂ a₀).det ≠ 0 := by
    have hOrth := (hAdm.1.2.1.2 a₀ ha₀Ball).2.1
    intro h0
    have hd := congrArg Matrix.det hOrth
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero] at hd
    exact cal_metric_det_ne_zero hd.symm
  have hAInv : (FullSpinGroup.vectorMatrix A).det ≠ 0 := by
    have hMul : FullSpinGroup.vectorMatrix A * FullSpinGroup.vectorMatrix A⁻¹ = 1 := by
      rw [← FullSpinGroup.vectorMatrix_mul, mul_inv_cancel, FullSpinGroup.vectorMatrix_one]
    intro h0
    have hd := congrArg Matrix.det hMul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hJacF0Det : (ActualNonlinearMetricPullback.jacobian F 0).det ≠ 0 := by
    rw [hJacF0, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hφ₂Inv hE₂Inv) hAInv
  have hJacFCont : ContinuousAt (fun x => (ActualNonlinearMetricPullback.jacobian F x).det) 0 := by
    let M : MPt → Matrix Index Index ℂ := fun x => ActualNonlinearMetricPullback.jacobian F x
    have hEntryCont : ∀ p q : Index, ContinuousAt (fun x => M x p q) 0 := by
      intro p q
      have h1 : (fun x => M x p q) =
          fun x => fderiv ℂ F x (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ)) p := by
        funext x; simp [M, ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_apply]
      rw [h1]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).continuous.continuousAt.comp
        (((ContinuousLinearMap.apply ℂ Point (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ))).continuous.continuousAt).comp
          hFAn.fderiv.continuousAt)
    have hSum : ∀ (s : Finset (Equiv.Perm Index)) (f : Equiv.Perm Index → MPt → ℂ),
        (∀ σ ∈ s, ContinuousAt (f σ) 0) → ContinuousAt (fun x => ∑ σ ∈ s, f σ x) 0 := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousAt_const
      | @insert a s ha ih =>
        have hE : (fun x => ∑ σ ∈ insert a s, f σ x) = fun x => f a x + ∑ σ ∈ s, f σ x := by
          ext x; exact Finset.sum_insert ha
        rw [hE]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun σ hσ => hf σ (Finset.mem_insert_of_mem hσ))
    have hProd : ∀ (σ : Equiv.Perm Index) (t : Finset Index),
        ContinuousAt (fun x => ∏ i ∈ t, M x (σ i) i) 0 := by
      intro σ t
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using continuousAt_const
      | @insert i t hi ih =>
        have hE : (fun x => ∏ j ∈ insert i t, M x (σ j) j) = fun x => M x (σ i) i * ∏ j ∈ t, M x (σ j) j := by
          ext x; exact Finset.prod_insert hi
        rw [hE]; exact (hEntryCont (σ i) i).mul ih
    have hEq : (fun x => (M x).det) =
        fun x => ∑ σ : Equiv.Perm Index, (Equiv.Perm.sign σ : ℂ) * ∏ i : Index, M x (σ i) i := by
      ext x; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    change ContinuousAt (fun x => (M x).det) 0
    rw [hEq]
    exact hSum Finset.univ _ fun σ _ => continuousAt_const.mul (hProd σ Finset.univ)
  have hJacEv : ∀ᶠ x in 𝓝 (0 : MPt), (ActualNonlinearMetricPullback.jacobian F x).det ≠ 0 :=
    hJacFCont.eventually_ne hJacF0Det
  have hF_inj_surj : ∀ {x : MPt}, (ActualNonlinearMetricPullback.jacobian F x).det ≠ 0 →
      Function.Injective (fderiv ℂ F x) ∧ Function.Surjective (fderiv ℂ F x) := by
    intro x hdet
    let J := ActualNonlinearMetricPullback.jacobian F x
    have hApp : ∀ v, J.mulVec v = fderiv ℂ F x v := fun v => by
      simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using
        LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
    refine ⟨fun v₁ v₂ hv => ?_, fun w => ⟨J⁻¹.mulVec w, ?_⟩⟩
    · rw [← hApp v₁, ← hApp v₂] at hv
      have h1 := congrArg J⁻¹.mulVec hv
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec, Matrix.one_mulVec] at h1
    · rw [← hApp, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  -- Check `pullback F g₂ 0 = FixedTangent.metric`!
  have hPb0 : ActualNonlinearMetricPullback.pullback F g₂ 0 = FixedTangent.metric := by
    have hSpec := hAdm.1.2.2.2.2.2.2.2.2.2.2 a₀ ha₀Ball
    have hφPb : ActualNonlinearMetricPullback.pullback φ₂ g₂ a₀ = hN₂ a₀ := hSpec.2.2.2.1.self_of_nhds
    have hOrth := (hAdm.1.2.1.2 a₀ ha₀Ball).2.1
    unfold ActualNonlinearMetricPullback.pullback at hφPb ⊢
    rw [hJacF0]
    calc ((ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A)ᵀ *
          g₂ (F 0) * ((ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A)
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * ((E₂ a₀)ᵀ * ((ActualNonlinearMetricPullback.jacobian φ₂ a₀)ᵀ *
            g₂ (φ₂ a₀) * ActualNonlinearMetricPullback.jacobian φ₂ a₀) * E₂ a₀) *
            FullSpinGroup.vectorMatrix A := by
          rw [hφψ, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric * FullSpinGroup.vectorMatrix A := by
          rw [hφPb, hOrth]
      _ = FixedTangent.metric := by
          ext p q
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          have h1 : ∀ a b : Index,
              (∑ x : Index, ∑ y : Index, FullSpinGroup.vectorMatrix A y a * FixedTangent.metric y x *
                FullSpinGroup.vectorMatrix A x b) =
              ∑ i : Index, ∑ j : Index, FullSpinGroup.vectorMatrix A i a * FullSpinGroup.vectorMatrix A j b *
                FixedTangent.metric i j := fun a b => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1 p q]
          exact FullSpinGroup.metric_columns_preserved A p q
  -- Build `W_F` open around `0` where `F` is analytic and maps into `interior W_hol`!
  let W_F : Set MPt := {x | AnalyticAt ℂ F x} ∩ F ⁻¹' interior W_hol
  have hWF_mem : W_F ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem hFAn.eventually_analyticAt
      (hFAn.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds hF0Hol))
  have hT_F : Tendsto F (𝓝 (0 : MPt)) (𝓝 (F 0)) := hFAn.continuousAt.tendsto
  -- 1. `IsSkyIncidence` for `pb F C₂`
  let Cpb := calibratedAffineBasePullback F C₂
  have hIncPb : IsSkyIncidence Cpb.U Cpb.O Cpb.phi Cpb.alpha Cpb.c Cpb.Q := by
    refine ⟨hObj₂.1.1, hObj₂.1.2.1, ⟨W_F, hWF_mem, fun a b ⟨x, z⟩ ⟨⟨hxAn, hxHol⟩, _⟩ => ?_⟩, ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩
      have hPairD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2)) (x, z) :=
        (hxAn.differentiableAt.comp (x, z) differentiableAt_fst).prodMk differentiableAt_snd
      refine ⟨k, hPairD.continuousAt.tendsto.eventually hk1, ?_⟩
      exact hk2.comp (x, z) hPairD
    · filter_upwards [hT_F.eventually hF0Sky, hFAn.eventually_analyticAt, hJacEv,
        hT_F.eventually (isOpen_interior.mem_nhds hF0Hol)] with x hSkyx hxAn hxDet hxHol
      obtain ⟨hFinj, hFsurj⟩ := hF_inj_surj hxDet
      have hKodEq : ∀ v a b z i, AtlasInChart C₂.O (C₂.Q (F x) a b z) i →
          skyKod C₂.phi C₂.alpha (fun u => C₂.Q (F u)) x v a b z i =
            skyKod C₂.phi C₂.alpha C₂.Q (F x) (fderiv ℂ F x v) a b z i :=
        fun v a b z i hi => cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
          (hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi v
      refine ⟨hSkyx.1, hSkyx.2.1, hSkyx.2.2.1, hSkyx.2.2.2.1, ?_, ?_, ?_⟩
      · intro v hv
        have h0 : fderiv ℂ F x v = 0 := hSkyx.2.2.2.2.1 (fderiv ℂ F x v) fun a b z j hj => by
          rw [← hKodEq v a b z j hj]; exact hv a b z j hj
        exact hFinj (h0.trans (map_zero _).symm)
      · intro s hs
        obtain ⟨v', hv'⟩ := hSkyx.2.2.2.2.2.1 s hs
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨v, fun a b z j hj => ?_⟩
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hKodEq v a b z j hj, hv]; exact hv' a b z j hj
      · intro a b z j hj y
        obtain ⟨⟨v', w⟩, hvw⟩ := hSkyx.2.2.2.2.2.2 a b z j hj y
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨(v, w), ?_⟩
        have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hj
        have hPairD : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
          (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
        have hComp : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) a b p.2) j)
            ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) j) (F x, z)).comp
              (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
                (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
          simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) hPairD
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hComp.fderiv]
        change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) j) (F x, z)
          (fderiv ℂ F x v, w) = y
        rw [hv]; exact hvw
  -- 2. `IsCalibratedAffineSkyLift` for `pb F C₂`
  have hLiftPb : IsCalibratedAffineSkyLift Cpb.O Cpb.phi Cpb.c Cpb.Q Cpb.a Cpb.tau := by
    filter_upwards [hT_F.eventually hF0Lift, hFAn.eventually_analyticAt, hJacEv,
      hT_F.eventually (isOpen_interior.mem_nhds hF0Hol)] with x hLx hxAn hxDet hxHol
    obtain ⟨hFinj, _⟩ := hF_inj_surj hxDet
    have hPairD : ∀ z, HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
        (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
          (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) := fun z =>
      (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    refine ⟨?_, hLx.2.1, hLx.2.2.1, hLx.2.2.2.1, ?_⟩
    · intro a b z i hi
      exact (hLx.1 a b z i hi).comp (x, z) (hPairD z).differentiableAt
    · intro a b z i hi v w hker hvw
      have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi
      have hCompQ : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) a b p.2) i)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) i) (F x, z)).comp
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
        simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) (hPairD z)
      have hCompT : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => C₂.tau (F p.1) a b p.2 i)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C₂.tau p.1 a b p.2 i) (F x, z)).comp
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
        simpa only [Function.comp_def] using (hLx.1 a b z i hi).hasFDerivAt.comp (x, z) (hPairD z)
      dsimp only [Cpb, calibratedAffineBasePullback] at hker ⊢
      rw [hCompQ.fderiv] at hker
      change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) i) (F x, z)
        (fderiv ℂ F x v, w) = 0 at hker
      have hvw' : (fderiv ℂ F x v, w) ≠ 0 := fun h0 => hvw (Prod.ext
        (hFinj ((congrArg Prod.fst h0).trans (map_zero _).symm))
        (show w = 0 from congrArg Prod.snd h0))
      rw [hCompT.fderiv]
      exact hLx.2.2.2.2 a b z i hi (fderiv ℂ F x v) w hker hvw'
  -- 3. `CalibratedAffineRecovers Cpb (pullback F g₂)` AND central isometric marking `hMark0Pb`!
  have hRecPb : CalibratedAffineRecovers Cpb (ActualNonlinearMetricPullback.pullback F g₂) := by
    refine ⟨?_, ?_⟩
    · -- Analyticity of `pullback F g₂` at `0`
      have hJEntry : ∀ p q : Index, AnalyticAt ℂ (fun x => ActualNonlinearMetricPullback.jacobian F x p q) 0 := by
        intro p q
        have h1 : (fun x => ActualNonlinearMetricPullback.jacobian F x p q) =
            fun x => fderiv ℂ F x (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ)) p := by
          funext x; simp [ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_apply]
        rw [h1]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).analyticAt _).comp
          (((ContinuousLinearMap.apply ℂ Point (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ))).analyticAt _).comp hFAn.fderiv)
      have hgEntry : ∀ l k : Index, AnalyticAt ℂ (fun x => g₂ (F x) l k) 0 := fun l k => (hg₂An l k).comp hFAn
      intro p q
      unfold ActualNonlinearMetricPullback.pullback
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.analyticAt_fun_sum Finset.univ fun k _ => ?_
      refine AnalyticAt.mul ?_ (hJEntry k q)
      refine Finset.analyticAt_fun_sum Finset.univ fun l _ => ?_
      exact (hJEntry l p).mul (hgEntry l k)
    · filter_upwards [hT_F.eventually hF0Rec, hT_F.eventually hF0Lift, hFAn.eventually_analyticAt, hJacEv,
        hT_F.eventually (isOpen_interior.mem_nhds hF0Hol)] with x hRx hLx hxAn hxDet hxHol
      refine ⟨fun p q => ?_, ?_, fun ab1 ab2 z i hi v w hker u => ?_⟩
      · unfold ActualNonlinearMetricPullback.pullback
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hRx.1 l k]; ring
      · unfold ActualNonlinearMetricPullback.pullback
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        exact mul_ne_zero (mul_ne_zero hxDet hRx.2.1) hxDet
      · have hPairD : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
          (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
        have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 ab1 ab2 (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi
        have hCompQ : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) ab1 ab2 p.2) i)
            ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 p.2) i) (F x, z)).comp
              (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
                (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
          simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) hPairD
        have hCompT : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => C₂.tau (F p.1) ab1 ab2 p.2 i)
            ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C₂.tau p.1 ab1 ab2 p.2 i) (F x, z)).comp
              (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
                (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
          simpa only [Function.comp_def] using (hLx.1 ab1 ab2 z i hi).hasFDerivAt.comp (x, z) hPairD
        dsimp only [Cpb, calibratedAffineBasePullback] at hker ⊢
        rw [hCompQ.fderiv] at hker
        change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 p.2) i) (F x, z)
          (fderiv ℂ F x v, w) = 0 at hker
        rw [cal_metricPair_pullback]
        unfold affineVerticalPairing
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hCompT.fderiv, cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
          (hHol2 ab1 ab2 (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi u]
        exact hRx.2.2 ab1 ab2 z i hi (fderiv ℂ F x v) w hker (fderiv ℂ F x u)
  have hMark0Pb : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord Cpb.phi (Cpb.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
        ∀ u : MPt, affineVerticalPairing Cpb 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u := by
    intro ab1 ab2 z i hi v w hker u
    rw [← hPb0]
    exact (hRecPb.2.self_of_nhds.2.2 ab1 ab2 z i hi v w hker u).symm
  -- 4. Ordered rulings `hRul1Pb`, `hRul2Pb` transferred from `S₂_pb` via `h₂`!
  have hKodTransfer : ∀ (a b : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q (F 0) a b z) i →
      let a' := (r₁0 a z.1).1; let b' := (r₂0 b z.2).1; let z' := ((r₁0 a z.1).2, (r₂0 b z.2).2)
      ∃ (j : κ') (μ : ℂ), μ ≠ 0 ∧ AtlasInChart O_S (Q_S (F 0) a' b' z') j ∧
        ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v a b z i =
          μ * skyKod phi_S alpha_S (fun u => Q_S (F u)) 0 v a' b' z' j := by
    intro a b z i hi a' b' z'
    have hh₂0 : h₂.base (F 0) = F 0 := hh₂Id.self_of_nhds
    have hh₂d : fderiv ℂ h₂.base (F 0) = ContinuousLinearMap.id ℂ MPt := by rw [hh₂Id.fderiv_eq, fderiv_id]
    obtain ⟨⟨i₀, y₀⟩, hp₀S, hy₀V, hfp₀⟩ := hr0 a b z
    rw [hh₂0] at hfp₀
    let j : κ' := (C₂'.Q (F 0) a' b' z').1
    have hjC2' : AtlasInChart C₂'.O (C₂'.Q (F 0) a' b' z') j := by
      have hSelf := hSky2'0.1 a' b' z' a' b' z' ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      exact hSelf.1
    have hjf : AtlasInChart C₂'.O (h₂.f (i₀, y₀)) j := (cal_atlasInChart_of_same hObj₂'.1.1 (cal_atlasSame_symm hObj₂'.1.1 hfp₀) hjC2').1
    have hi₀ : AtlasInChart C₂.O (C₂.Q (F 0) a b z) i₀ := hp₀S.1
    have hy₀Eq : atlasCoord C₂.phi (C₂.Q (F 0) a b z) i₀ = y₀ := hp₀S.2
    have hUnit := hh₂.2.2.2.2.2.2.2.2.2.2.1 i₀ y₀ j hy₀V hjf
    have hK := hKod0 a b z i₀ j (h₂.unit i₀ j y₀) hi₀ (by rw [hy₀Eq]; exact hy₀V) (by rw [hy₀Eq]; exact hjf)
      (by rw [hy₀Eq]; exact hUnit.2) a' b' z' (by rw [hy₀Eq, hh₂0]; exact hfp₀) (by rw [hh₂0]; exact hjC2')
    rw [hh₂0, hh₂d] at hK
    have hjO_S : AtlasInChart O_S (C₂'.Q (F 0) a' b' z') j := by rw [hO₂'eq] at hjC2'; exact hjC2'.1.1
    have hjQS : AtlasInChart O_S (Q_S (F 0) a' b' z') j :=
      (cal_atlasInChart_of_same hS₂.1.1.1 (hQsame0.self_of_nhds a' b' z') hjO_S).1
    have hci₀i : C₂.c i₀ i y₀ ≠ 0 := by
      have hO := (cal_atlasInChart_of_same hObj₂.1.1 hp₀S hi).1
      have hji := hObj₂.1.1.2.2.2.2.1 i₀ i hO
      have hcoc := hObj₂.1.2.1.1.2.2 i₀ i i₀ y₀ hO hji
      rw [hObj₂.1.2.1.1.2.1 i₀ y₀ ((hObj₂.1.1.2.1 i₀ i).2 hO)] at hcoc
      exact right_ne_zero_of_mul (by rw [hcoc]; exact one_ne_zero)
    refine ⟨j, C₂.c i₀ i y₀ * (h₂.unit i₀ j y₀)⁻¹, mul_ne_zero hci₀i (inv_ne_zero hUnit.1), hjQS, fun v => ?_⟩
    have h1 := cal_skyKod_pullback (α := C₂.alpha) hObj₂.1.1 hFAn.differentiableAt
      (hHol2 a b (F 0, z) ⟨interior_subset hF0Hol, mem_univ _⟩) hi v
    have h2 := cal_skyKod_chart_change hObj₂.1.1 hObj₂.1.2.1
      (hHol2 a b (F 0, z) ⟨interior_subset hF0Hol, mem_univ _⟩) hi₀ hi (fderiv ℂ F 0 v)
    rw [hy₀Eq] at h2
    have h3 := hK (fderiv ℂ F 0 v)
    rw [ContinuousLinearMap.id_apply] at h3
    have h5 : skyKod phi_S alpha_S (fun u => Q_S (F u)) 0 v a' b' z' j =
        skyKod C₂'.phi C₂'.alpha C₂'.Q (F 0) (fderiv ℂ F 0 v) a' b' z' j := by
      have hCh := (hChart2'0 a' b' z' j hjC2').1
      have hFixZ' : DifferentiableAt ℂ (fun u : MPt => (u, z')) (F 0) :=
        (hasFDerivAt_prodMk_left (F 0) z').differentiableAt
      have hEv2 : (fun u => atlasCoord phi_S (Q_S (F u) a' b' z') j) =ᶠ[𝓝 (0 : MPt)]
          fun u => atlasCoord C₂'.phi (C₂'.Q (F u) a' b' z') j := by
        filter_upwards [hT_F.eventually (hFixZ'.continuousAt.tendsto.eventually hCh),
          hT_F.eventually hQsame0] with u hu1 hu2
        have hInO : AtlasInChart O_S (C₂'.Q (F u) a' b' z') j := by rw [hO₂'eq] at hu1; exact hu1.1.1
        rw [hφ₂'eq]
        exact (cal_atlasInChart_of_same hS₂.1.1.1 (hu2 a' b' z') hInO).2
      have hQ2'D : DifferentiableAt ℂ (fun u => atlasCoord C₂'.phi (C₂'.Q u a' b' z') j) (F 0) := by
        simpa only [Function.comp_def] using
          ((hChart2'0 a' b' z' j hjC2').2.differentiableAt (by decide)).comp (F 0) hFixZ'
      have hComp : HasFDerivAt (fun u => atlasCoord C₂'.phi (C₂'.Q (F u) a' b' z') j)
          ((fderiv ℂ (fun u => atlasCoord C₂'.phi (C₂'.Q u a' b' z') j) (F 0)).comp (fderiv ℂ F 0)) 0 :=
        hQ2'D.hasFDerivAt.comp 0 hFAn.differentiableAt.hasFDerivAt
      unfold skyKod
      rw [hEv2.fderiv_eq, hComp.fderiv, ContinuousLinearMap.comp_apply, ← hα₂'eq]
      dsimp only
      have h0 : atlasCoord phi_S (Q_S (F 0) a' b' z') j = atlasCoord C₂'.phi (C₂'.Q (F 0) a' b' z') j :=
        hEv2.self_of_nhds
      rw [h0]
    dsimp only [Cpb, calibratedAffineBasePullback]
    rw [h1, h2, h5]
    have hInv : skyKod C₂.phi C₂.alpha C₂.Q (F 0) (fderiv ℂ F 0 v) a b z i₀ =
        (h₂.unit i₀ j y₀)⁻¹ * skyKod C₂'.phi C₂'.alpha C₂'.Q (F 0) (fderiv ℂ F 0 v) a' b' z' j := by
      rw [h3, ← mul_assoc, inv_mul_cancel₀ hUnit.1, one_mul]
    rw [hInv, mul_assoc]
  have hRul1Pb : ∀ (b : Bool) (z2 : ℂ), ∃ pi : Fin 2 → ℂ, pi ≠ 0 ∧
      ∀ (ab1 : Bool) (z1 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ lam : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro b z2
    obtain ⟨pi, hpiNz, hpi⟩ := hS₂pb.2.2.1 (r₂0 b z2).1 (r₂0 b z2).2
    refine ⟨pi, hpiNz, fun ab1 z1 i hi => ?_⟩
    obtain ⟨j, μ, _, hjS, hEq⟩ := hKodTransfer ab1 b (z1, z2) i hi
    obtain ⟨lam, hlam⟩ := hpi (r₁0 ab1 z1).1 (r₁0 ab1 z1).2 j hjS
    exact ⟨μ • lam, fun v => by rw [hEq v, hlam v, cal_rayKodModel_smul_left]⟩
  have hRul2Pb : ∀ (ab1 : Bool) (z1 : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
      ∀ (b : Bool) (z2 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ pi : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro ab1 z1
    obtain ⟨lam, hlamNz, hlam⟩ := hS₂pb.2.2.2 (r₁0 ab1 z1).1 (r₁0 ab1 z1).2
    refine ⟨lam, hlamNz, fun b z2 i hi => ?_⟩
    obtain ⟨j, μ, _, hjS, hEq⟩ := hKodTransfer ab1 b (z1, z2) i hi
    obtain ⟨pi, hpi⟩ := hlam (r₂0 b z2).1 (r₂0 b z2).2 j hjS
    exact ⟨μ • pi, fun v => by rw [hEq v, hpi v, cal_rayKodModel_smul_right]⟩
  -- 5. `IsCalibratedAffineProjectiveExt` for `pb F C₂`
  have hExtPb : IsCalibratedAffineProjectiveExt Cpb := by
    obtain ⟨W_F', hWF'sub, hWF'open, h0WF'⟩ := _root_.mem_nhds_iff.mp hFAn.eventually_analyticAt
    let W_pb : Set MPt := W_F' ∩ F ⁻¹' interior W_ext
    have hContOn : ContinuousOn F W_F' := fun x hx => (hWF'sub hx).continuousAt.continuousWithinAt
    have hDiffOn : DifferentiableOn ℂ F W_F' := fun x hx => (hWF'sub hx).differentiableAt.differentiableWithinAt
    have hWpbOpen' : IsOpen W_pb := hContOn.isOpen_inter_preimage hWF'open isOpen_interior
    have h0Wpb : (0 : MPt) ∈ W_pb := ⟨h0WF', hF0Ext⟩
    refine ⟨W_pb, hWpbOpen'.mem_nhds h0Wpb, ?_⟩
    intro i zc ab1 ab2 gamma z e f D Sgr hTSG tauRay kappa u0 hu0D hgamW
    let D' : Set ℂ := D ∩ gamma ⁻¹' W_F'
    have hD'open : IsOpen D' := hTSG.2.2.2.1.continuousOn.isOpen_inter_preimage hTSG.2.2.1 hWF'open
    have hu0D' : u0 ∈ D' := ⟨hu0D, hgamW.1⟩
    have hTSG' : IsTangentSkyGraph C₂.O C₂.phi C₂.alpha C₂.Q i zc ab1 ab2 (fun u => F (gamma u)) z e f D' Sgr :=
      ⟨hTSG.1, hTSG.2.1, hD'open,
       fun u hu => (hDiffOn _ hu.2).comp u ((hTSG.2.2.2.1 u hu.1).mono Set.inter_subset_left) (fun _ hy => hy.2),
       hTSG.2.2.2.2.1.mono Set.inter_subset_left,
       hTSG.2.2.2.2.2.1.mono Set.inter_subset_left,
       fun u hu => hTSG.2.2.2.2.2.2 u hu.1⟩
    have hRes := hExt2 i zc ab1 ab2 (fun u => F (gamma u)) z e f D' Sgr hTSG' u0 hu0D' (interior_subset hgamW.2)
    refine ⟨hRes.1, hRes.2.1, hRes.2.2.1, fun y1 y2 hy1 hy2 hy1Nz hWNz => ?_⟩
    exact hRes.2.2.2 y1 y2 ⟨hD'open, hy1.2.1.mono Set.inter_subset_left, fun u hu => hy1.2.2 u hu.1⟩
      ⟨hD'open, hy2.2.1.mono Set.inter_subset_left, fun u hu => hy2.2.2 u hu.1⟩ hy1Nz hWNz
  -- 6. Numerical invariant `hLamPb` via auxiliary calibrated affine realization `C_aux` of `S₂_pb`!
  obtain ⟨_, _, C_aux, _, hObjAux, hRecAux, _, _, _⟩ :=
    cal_clause1a hProj hRecog hCalCard Λ κ' hFinκ' _ hS₂pb _ hRS₂pb
  have hLamPb : ∀ g' : MetricField, CalibratedAffineRecovers Cpb g' →
      normalProlongationLambda g' (fun _ => 1) 0 = Λ := by
    intro g' hRec'
    have hgEq : g' =ᶠ[𝓝 (0 : MPt)] ActualNonlinearMetricPullback.pullback F g₂ :=
      (hProj.2.2.1.2.1 κ Cpb hIncPb hObj₂.2.2.2.1 hLiftPb hMark0Pb).2.1 g' _ hRec' hRecPb
    have hRecAux' : CalibratedAffineRecovers C_aux g' := by
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hgEq, hRecAux.2] with x hx hA; rw [hx]; exact hA
    exact hObjAux.2.2.2.2.2.2.2.2.2.2 g' hRecAux'
  exact ⟨⟨hIncPb, hRul1Pb, hRul2Pb, hObj₂.2.2.2.1, hLiftPb, hObj₂.2.2.2.2.2.1, hObj₂.2.2.2.2.2.2.1,
    hObj₂.2.2.2.2.2.2.2.1, hMark0Pb, hExtPb, hLamPb⟩, hRecPb⟩

private lemma cal_clause2
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecogAff : T_5_7_affine_recognition_v1)
    (hRecog : T_4_3_ray_recognition)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (h83 : T_8_3_ray_affine_physical_hom_v1) :
    (∀ (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
      (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A ↔
        (AnalyticAt ℂ h.base 0 ∧
          ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ' ∧
          φ₂ (ψ₂ (h.base 0)) = h.base 0 ∧
          HasFDerivAt h.base
            (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (h.base 0)) *
              E₂ (ψ₂ (h.base 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
        IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h.base C₂) { h with base := id }) ∧
    (∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' →
      ∀ (C₂ : CalibratedAffineTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
        IsCalibratedAffineObject Λ C₂ → CalibratedAffineRecovers C₂ g₂ →
        IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
            (∀ (F : Point → Point) (A : FullSpinGroup.Spin),
              AnalyticAt ℂ F 0 →
              ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂' →
              φ₂ (ψ₂ (F 0)) = F 0 →
              HasFDerivAt F
                (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) *
                  E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
              IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C₂) ∧
              CalibratedAffineRecovers (calibratedAffineBasePullback F C₂)
                (ActualNonlinearMetricPullback.pullback F g₂)) ∧
            (∀ (ι ι' : Type), Fintype ι' →
              ∀ (C₁ : CalibratedAffineTuple ι) (S₁ : RayTuple ι') (g₁ : MetricField),
                IsCalibratedAffineObject Λ C₁ → CalibratedAffineRecovers C₁ g₁ →
                IsRayObjectT Λ S₁ → RayRecoversT S₁ g₁ →
                ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
                  (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
                    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A →
                    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.base A ∧
                    ∃! p : Point × FullSpinGroup.Spin,
                      p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                      IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁) ∧
                      h.base 0 = φ₂ p.1 ∧ p.2 = A) ∧
                  (∀ (h₁ h₂ : CalibratedAffineHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
                    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₁ A₁ →
                    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₂ A₂ →
                    h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base → A₁ = A₂ →
                    CalibratedAffinePhysicalArrowGermEq C₁ C₂ (h₁, A₁) (h₂, A₂)) ∧
                  (let Src := {p : Point × FullSpinGroup.Spin //
                      p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                      IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
                   let Met := {q : (Point → Point) × FullSpinGroup.Spin //
                      IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                   let Ray := {q : RayHom ι' κ' × FullSpinGroup.Spin //
                      IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                   let Aff := {D : AffinePhysicalArrowData ι' κ' //
                      IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
                   let CalAff := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
                      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                   let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
                   let QRay := Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1)
                   let QAff := Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1)
                   let QCalAff := Quot (fun q₁ q₂ : CalAff => CalibratedAffinePhysicalArrowGermEq C₁ C₂ q₁.1 q₂.1)
                   ∃ (eSrcMet : Src ≃ QMet) (eSrcRay : Src ≃ QRay) (eSrcAff : Src ≃ QAff)
                     (eSrcCalAff : Src ≃ QCalAff) (eMetCalAff : QMet ≃ QCalAff)
                     (eRayCalAff : QRay ≃ QCalAff) (eAffCalAff : QAff ≃ QCalAff),
                     (∀ q : Met, (eSrcMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
                     (∀ q : Ray, (eSrcRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
                     (∀ D : Aff, (eSrcAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
                     (∀ q : CalAff, (eSrcCalAff.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.base 0), q.1.2)) ∧
                     (∀ p : Src, eMetCalAff (eSrcMet p) = eSrcCalAff p) ∧
                     (∀ p : Src, eRayCalAff (eSrcRay p) = eSrcCalAff p) ∧
                     (∀ p : Src, eAffCalAff (eSrcAff p) = eSrcCalAff p))) ∧
            (IsCalibratedAffinePhysicalArrow C₂ C₂ ρ₂' E₂ φ₂ ψ₂ (idCalibratedAffineHom C₂) 1 ∧
              IsCalibratedAffinePhysicalArrow C₂ C₂ ρ₂' E₂ φ₂ ψ₂
                (idCalibratedAffineHom C₂) FullSpinGroup.central ∧
              ¬ CalibratedAffinePhysicalArrowGermEq C₂ C₂
                (idCalibratedAffineHom C₂, FullSpinGroup.central) (idCalibratedAffineHom C₂, 1))) := by
  classical
  refine ⟨cal_clause2_reduction, ?_⟩
  intro Λ κ κ' hFinκ' C₂ S₂ g₂ hObj₂ hRec₂ hS₂ hRS₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
  obtain ⟨ρ₂', hρ₂'pos, hρ₂'le, hPbAdm⟩ :=
    cal_clause2a hProj hRecogAff hRecog hLift hChain hChart hCalCard Λ κ κ' hFinκ' C₂ S₂ g₂
      hObj₂ hRec₂ hS₂ hRS₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
  have h83_2 := h83.2.2.2.1 Λ κ' hFinκ' S₂ hS₂ g₂ hRS₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
  refine ⟨ρ₂', hρ₂'pos, hρ₂'le, hPbAdm, ?_, ?_⟩
  · intro ι ι' hFinι' C₁ S₁ g₁ hObj₁ hRec₁ hS₁ hRS₁ ρ' hρ'pos hρ'le
    have h83_2c := h83_2.1 ι' hFinι' S₁ hS₁ g₁ hRS₁ ρ' hρ'pos (le_trans hρ'le hρ₂'le)
    obtain ⟨eSrcMet, eSrcRay, eSrcAff, _, _, heSrcMet, heSrcRay, heSrcAff, _, _, _⟩ := h83_2c.2.2.2.2
    -- Helper: physical arrow → physical spin-isometry
    have hArrToIso : ∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A →
        IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.base A := by
      intro h A hArr
      obtain ⟨⟨hAn, hBall, hφψ, hFD⟩, hCompPb⟩ := (cal_clause2_reduction ι κ C₁ C₂ ρ' E₂ φ₂ ψ₂ h A).mp hArr
      have hBall' : ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ₂' :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hBall) hρ'le)
      obtain ⟨hObjPb, hRecPb⟩ := hPbAdm h.base A hAn hBall' hφψ hFD
      have hIsoId := (hRecogAff.2.2.1 Λ ι κ C₁ (calibratedAffineBasePullback h.base C₂)
        hObj₁ hObjPb g₁ _ hRec₁ hRecPb).1 { h with base := id } hCompPb
      have hPbEq : ActualNonlinearMetricPullback.pullback h.base g₂ =ᶠ[𝓝 (0 : Point)] g₁ := by
        simpa only [cal_pullback_id_eq] using hIsoId.2.2.2
      exact ⟨hAn, hBall, hφψ, hFD, hPbEq⟩
    -- Helper: 6D vertical rigidity on `ℭ_Λ`
    have hRigid : ∀ (h₁ h₂ : CalibratedAffineHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₁ A₁ →
        IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₂ A₂ →
        h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base → A₁ = A₂ →
        CalibratedAffinePhysicalArrowGermEq C₁ C₂ (h₁, A₁) (h₂, A₂) := by
      intro h₁ h₂ A₁ A₂ hArr₁ hArr₂ hBaseEq hAEq
      obtain ⟨⟨hAn₁, hBall₁, hφψ₁, hFD₁⟩, hComp₁⟩ := (cal_clause2_reduction ι κ C₁ C₂ ρ' E₂ φ₂ ψ₂ h₁ A₁).mp hArr₁
      obtain ⟨_, hComp₂⟩ := (cal_clause2_reduction ι κ C₁ C₂ ρ' E₂ φ₂ ψ₂ h₂ A₂).mp hArr₂
      have hBall₁' : ψ₂ (h₁.base 0) ∈ Metric.ball (0 : Point) ρ₂' :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hBall₁) hρ'le)
      obtain ⟨hObjPb, hRecPb⟩ := hPbAdm h₁.base A₁ hAn₁ hBall₁' hφψ₁ hFD₁
      have hB0Eq : h₁.base 0 = h₂.base 0 := hBaseEq.self_of_nhds
      have hComp₂' : IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h₁.base C₂) { h₂ with base := id } := by
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hComp₂
        refine ⟨c1, c2, c3, c4, ?_, c6, c7, c8, c9, c10, c11, c12, ?_⟩
        · simpa only [calibratedAffineBasePullback, hB0Eq] using c5
        · filter_upwards [hBaseEq, c13] with x hx hcx
          simpa only [calibratedAffineBasePullback, id_eq, hx] using hcx
      have hGermPb := (hRecogAff.2.2.1 Λ ι κ C₁ (calibratedAffineBasePullback h₁.base C₂)
        hObj₁ hObjPb g₁ _ hRec₁ hRecPb).2.2 { h₁ with base := id } { h₂ with base := id } hComp₁ hComp₂' EventuallyEq.rfl
      exact ⟨⟨hBaseEq, hGermPb.2⟩, hAEq⟩
    -- Helper: lift any `IsGeneralPhysicalSpinIsometry` to `IsCalibratedAffinePhysicalArrow`
    have hLiftIso : ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ F A →
        ∃ h : CalibratedAffineHom ι κ,
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A ∧ h.base =ᶠ[𝓝 (0 : Point)] F := by
      intro F A ⟨hFAn, hBall, hφψ, hFD, hPbEq⟩
      have hBall' : ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂' :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hBall) hρ'le)
      obtain ⟨hObjPb, hRecPb⟩ := hPbAdm F A hFAn hBall' hφψ hFD
      have hIsoId : IsFixedMarkIsometryVia id g₁ (ActualNonlinearMetricPullback.pullback F g₂) :=
        ⟨analyticAt_id, rfl, hasFDerivAt_id 0, by simpa only [cal_pullback_id_eq] using hPbEq⟩
      obtain ⟨h₀, hh₀, hh₀Base⟩ := (hRecogAff.2.2.1 Λ ι κ C₁ (calibratedAffineBasePullback F C₂)
        hObj₁ hObjPb g₁ _ hRec₁ hRecPb).2.1 id hIsoId
      let h : CalibratedAffineHom ι κ := { h₀ with base := fun x => F (h₀.base x) }
      have hBaseEq : h.base =ᶠ[𝓝 (0 : Point)] F := hh₀Base.mono fun x hx => congrArg F hx
      have hB0 : h.base 0 = F 0 := by change F (h₀.base 0) = F 0; rw [hh₀.2.1]
      refine ⟨h, ?_, hBaseEq⟩
      obtain ⟨_, _, _, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hh₀
      refine ⟨hFAn.congr hBaseEq.symm, by rwa [hB0], by rwa [hB0],
        by rw [hB0]; exact hFD.congr_of_eventuallyEq hBaseEq,
        c4, by simpa only [calibratedAffineBasePullback, hB0] using c5,
        c6, c7, c8, c9, c10, c11, c12, c13⟩
    refine ⟨?_, hRigid, ?_⟩
    · intro h A hArr
      have hIso := hArrToIso h A hArr
      refine ⟨hIso, ?_⟩
      let qMet : {q : (Point → Point) × FullSpinGroup.Spin // IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2} :=
        ⟨(h.base, A), hIso⟩
      let pSrc := eSrcMet.symm (Quot.mk _ qMet)
      have hpVal : pSrc.1 = (ψ₂ (h.base 0), A) := heSrcMet qMet
      refine ⟨pSrc.1, ⟨pSrc.2.1, pSrc.2.2, ?_, ?_⟩, ?_⟩
      · rw [hpVal]; exact hIso.2.2.1.symm
      · rw [hpVal]
      · intro p' ⟨hp'Ball, _, hp'φ, hp'A⟩
        have hLeft := (hAdm.1.2.2.2.2.2.2.2.2.2.2 p'.1
          (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hp'Ball) (le_trans hρ'le hρ₂'le)))).2.2.1
        rw [hpVal]; exact Prod.ext (by rw [hp'φ, hLeft]) hp'A
    · let Src := {p : Point × FullSpinGroup.Spin //
          p.1 ∈ Metric.ball (0 : Point) ρ' ∧
          IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
      let Met := {q : (Point → Point) × FullSpinGroup.Spin //
          IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
      let Ray := {q : RayHom ι' κ' × FullSpinGroup.Spin //
          IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
      let Aff := {D : AffinePhysicalArrowData ι' κ' //
          IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
      let CalAff := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
      let rM : Met → Met → Prop := fun q₁ q₂ => PhysicalSpinArrowGermEq q₁.1 q₂.1
      let rC : CalAff → CalAff → Prop := fun q₁ q₂ => CalibratedAffinePhysicalArrowGermEq C₁ C₂ q₁.1 q₂.1
      let liftC : Met → CalAff := fun q =>
        let h := Classical.choose (hLiftIso q.1.1 q.1.2 q.2)
        ⟨(h, q.1.2), (Classical.choose_spec (hLiftIso q.1.1 q.1.2 q.2)).1⟩
      have hLiftBase : ∀ q : Met, (liftC q).1.1.base =ᶠ[𝓝 (0 : Point)] q.1.1 :=
        fun q => (Classical.choose_spec (hLiftIso q.1.1 q.1.2 q.2)).2
      let toCal : Quot rM → Quot rC := Quot.lift (fun q => Quot.mk rC (liftC q)) fun q₁ q₂ hEq =>
        Quot.sound (hRigid _ _ _ _ (liftC q₁).2 (liftC q₂).2
          ((hLiftBase q₁).trans (hEq.1.trans (hLiftBase q₂).symm)) hEq.2)
      let fromCal : Quot rC → Quot rM := Quot.lift
        (fun q => Quot.mk rM ⟨(q.1.1.base, q.1.2), hArrToIso q.1.1 q.1.2 q.2⟩) fun q₁ q₂ hEq =>
        Quot.sound ⟨hEq.1.1, hEq.2⟩
      have hLeft : ∀ q : Quot rM, fromCal (toCal q) = q :=
        Quot.ind fun q => Quot.sound ⟨hLiftBase q, rfl⟩
      have hRight : ∀ q : Quot rC, toCal (fromCal q) = q :=
        Quot.ind fun q => Quot.sound (hRigid _ _ _ _ (liftC _).2 q.2 (hLiftBase _) rfl)
      let eMetCalAff : Quot rM ≃ Quot rC := ⟨toCal, fromCal, hLeft, hRight⟩
      let eSrcCalAff : Src ≃ Quot rC := eSrcMet.trans eMetCalAff
      let eRayCalAff : Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1) ≃ Quot rC :=
        eSrcRay.symm.trans eSrcCalAff
      let eAffCalAff : Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1) ≃ Quot rC :=
        eSrcAff.symm.trans eSrcCalAff
      refine ⟨eSrcMet, eSrcRay, eSrcAff, eSrcCalAff, eMetCalAff, eRayCalAff, eAffCalAff,
        heSrcMet, heSrcRay, heSrcAff, ?_, ?_, ?_, ?_⟩
      · intro q
        exact heSrcMet ⟨(q.1.1.base, q.1.2), hArrToIso q.1.1 q.1.2 q.2⟩
      · intro p; rfl
      · intro p; simp [eRayCalAff, Equiv.trans_apply]
      · intro p; simp [eAffCalAff, Equiv.trans_apply]
  · -- (2c) Nontrivial central spin arrow on `C₂`
    obtain ⟨hR1, hRCen, _, _⟩ := h83_2.2
    have hBase1 := (h83.2.2.1 κ' κ' S₂ S₂ ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂) 1).mp hR1 |>.1
    have hBaseCen := (h83.2.2.1 κ' κ' S₂ S₂ ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂) FullSpinGroup.central).mp hRCen |>.1
    have hIdC2 : IsCalibratedAffineComparison C₂ (calibratedAffineBasePullback id C₂)
        { idCalibratedAffineHom C₂ with base := id } := hRecogAff.2.1.1 Λ κ C₂ hObj₂
    have hψ0 : ψ₂ ((idCalibratedAffineHom C₂).base 0) ∈ Metric.ball (0 : Point) ρ₂' := by
      change ψ₂ 0 ∈ Metric.ball (0 : Point) ρ₂'
      rw [hAdm.1.2.2.2.2.2.2.1]; exact Metric.mem_ball_self hρ₂'pos
    refine ⟨?_, ?_, ?_⟩
    · exact (cal_clause2_reduction κ κ C₂ C₂ ρ₂' E₂ φ₂ ψ₂ (idCalibratedAffineHom C₂) 1).mpr
        ⟨⟨hBase1.1, hψ0, hBase1.2.2.1, hBase1.2.2.2⟩, hIdC2⟩
    · exact (cal_clause2_reduction κ κ C₂ C₂ ρ₂' E₂ φ₂ ψ₂ (idCalibratedAffineHom C₂) FullSpinGroup.central).mpr
        ⟨⟨hBaseCen.1, hψ0, hBaseCen.2.2.1, hBaseCen.2.2.2⟩, hIdC2⟩
    · intro hEq; exact FullSpinGroup.central_ne_one hEq.2

/-! ### 3. Clause 3: Antiholomorphic Conjugation & Grand 5-Way Lorentzian Reality Equivalence -/

private lemma cal_clause3_commute
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecogAff : T_5_7_affine_recognition_v1)
    (hExists : T_4_2_b_ray_object_exists)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hConjHol : T_8_4_conj_holomorphic)
    (hReal84 : T_8_4_ray_affine_reality_v1)
    (hOsg : T_holo_osgood)
    (Λ : ℂ) (ι : Type) (_ : Fintype ι) (S : RayTuple ι) (_ : IsRayObjectT Λ S)
    (g : MetricField) (_ : RayRecoversT S g)
    (C Cbar : CalibratedAffineTuple ι)
    (hObj : IsCalibratedAffineObject Λ C) (hRec : CalibratedAffineRecovers C g)
    (hObjBar : IsCalibratedAffineObject (star Λ) Cbar) (hRecBar : CalibratedAffineRecovers Cbar (conjMetric g)) :
    ∃ h : CalibratedAffineHom ι ι,
      IsCalibratedAffineComparison (conjCalibratedAffineTuple C) Cbar h ∧
      h.base =ᶠ[𝓝 (0 : MPt)] id := by
  have hObjConj := cal_isObject_conj hProj hExists hCalCard hConjHol hReal84 hOsg hObj
  have hRecConj := cal_recovers_conj hConjHol hRec
  have hIsoId : IsFixedMarkIsometryVia id (conjMetric g) (conjMetric g) :=
    ⟨analyticAt_id, rfl, hasFDerivAt_id 0, Eventually.of_forall fun x => congrFun (cal_pullback_id_eq (conjMetric g)) x⟩
  exact (hRecogAff.2.2.1 (star Λ) ι ι (conjCalibratedAffineTuple C) Cbar hObjConj hObjBar
    (conjMetric g) (conjMetric g) hRecConj hRecBar).2.1 id hIsoId

private lemma cal_clause3_reality
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecogAff : T_5_7_affine_recognition_v1)
    (hExists : T_4_2_b_ray_object_exists)
    (hRecog : T_4_3_ray_recognition)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hConjHol : T_8_4_conj_holomorphic)
    (hReal84 : T_8_4_ray_affine_reality_v1)
    (hOsg : T_holo_osgood)
    (Λ : ℝ) (ι : Type) (C : CalibratedAffineTuple ι)
    (hObj : IsCalibratedAffineObject (Λ : ℂ) C)
    (g : MetricField) (hRec : CalibratedAffineRecovers C g) :
    ((∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
        ∃ h : MetricField, IsComplexificationOf h gR ∧ FixedMarkIsometric g h) ↔
      FixedMarkIsometric g (conjMetric g)) ∧
    (FixedMarkIsometric g (conjMetric g) ↔
      IsLorentzRealRecordPair (Λ : ℂ)
        (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g)) ∧
    (IsLorentzRealRecordPair (Λ : ℂ)
        (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
      CalibratedAffineComparable C (conjCalibratedAffineTuple C)) ∧
    (CalibratedAffineComparable C (conjCalibratedAffineTuple C) ↔
      ∃ J : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution C J) ∧
    (IsLorentzRealGerm g →
      ∃ J : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution C J ∧
        J.base =ᶠ[𝓝 (0 : MPt)] id) ∧
    (IsLorentzRealGerm g →
      ∀ J : CalibratedAffineHom ι ι,
        IsCalibratedAffineComparison C (conjCalibratedAffineTuple C) J →
        IsCalibratedAffineRealityInvolution C J ∧ J.base =ᶠ[𝓝 (0 : MPt)] id) := by
  have hStarΛ : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  have hEg : IsMarkedEinsteinGerm (Λ : ℂ) g := (hProj.2.2.1.2.2 (Λ : ℂ) ι C hObj).2 g hRec
  obtain ⟨κ, hFinκ, S, hS, hRS, _⟩ := hExists (Λ : ℂ) g hEg
  have h84 := hReal84.2.2.1 Λ κ hFinκ S hS g hRS
  have hSbar : IsRayObjectT (Λ : ℂ) (conjRayTuple S) := by rw [← hStarΛ]; exact hReal84.2.1.1 (Λ : ℂ) κ S hS
  have hRSbar : RayRecoversT (conjRayTuple S) (conjMetric g) := hReal84.2.1.2.1 κ S g hRS
  have hObjBar : IsCalibratedAffineObject (Λ : ℂ) (conjCalibratedAffineTuple C) := by
    rw [← hStarΛ]; exact cal_isObject_conj hProj hExists hCalCard hConjHol hReal84 hOsg hObj
  have hRecBar : CalibratedAffineRecovers (conjCalibratedAffineTuple C) (conjMetric g) :=
    cal_recovers_conj hConjHol hRec
  have hCompIff : CalibratedAffineComparable C (conjCalibratedAffineTuple C) ↔ RayComparableT S (conjRayTuple S) :=
    (cal_clause1c hRecogAff hRecog (Λ : ℂ) ι ι κ κ hFinκ hFinκ C (conjCalibratedAffineTuple C)
      S (conjRayTuple S) g (conjMetric g) hObj hObjBar hRec hRecBar hS hSbar hRS hRSbar).1
  -- Helper: lift any ray reality involution `hR` to a calibrated affine reality involution `J` with `J.base =ᶠ hR.1`!
  have hLiftInv : ∀ hR : RayHom κ κ, IsRayRealityInvolution S hR →
      ∃ J : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution C J ∧ J.base =ᶠ[𝓝 (0 : MPt)] hR.1 := by
    intro hR hInvR
    have hIsoR := ((hRecog (Λ : ℂ) κ hFinκ S hS).2.2 κ hFinκ (conjRayTuple S) hSbar g (conjMetric g) hRS hRSbar).1 hR hInvR.1
    obtain ⟨J, hJComp, hJBase⟩ := (hRecogAff.2.2.1 (Λ : ℂ) ι ι C (conjCalibratedAffineTuple C)
      hObj hObjBar g (conjMetric g) hRec hRecBar).2.1 hR.1 hIsoR
    have hJConj : IsCalibratedAffineComparison (conjCalibratedAffineTuple C) C (conjCalibratedAffineHom J) := by
      have h1 := cal_comparison_conj hOsg hJComp
      rwa [cal_conjCalibratedAffineTuple_inv C] at h1
    have hConjBaseEq : (conjCalibratedAffineHom J).base =ᶠ[𝓝 (0 : MPt)] (conjRayHom hR).1 := by
      filter_upwards [cal_tendsto_sigma_zero.eventually hJBase] with x hx
      exact congrArg LorentzWavePair.sigma hx
    have hTJ : Tendsto J.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa only [hJComp.2.1] using hJComp.1.continuousAt.tendsto
    have hTCJ : Tendsto (conjCalibratedAffineHom J).base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa only [hJConj.2.1] using hJConj.1.continuousAt.tendsto
    have hComp1 : (fun x => (conjCalibratedAffineHom J).base (J.base x)) =ᶠ[𝓝 (0 : MPt)] id := by
      filter_upwards [hJBase, hTJ.eventually hConjBaseEq, hInvR.2.2.1] with x hx1 hx2 hx3
      change (conjCalibratedAffineHom J).base (J.base x) = x
      rw [hx2, hx1]; exact hx3
    have hComp2 : (fun x => J.base ((conjCalibratedAffineHom J).base x)) =ᶠ[𝓝 (0 : MPt)] id := by
      have h1 : (fun x => J.base ((conjCalibratedAffineHom J).base x)) =ᶠ[𝓝 (0 : MPt)]
          fun x => hR.1 ((conjRayHom hR).1 x) := by
        filter_upwards [hConjBaseEq, hTCJ.eventually hJBase] with x hx1 hx2
        rw [hx2, hx1]
      exact h1.trans hInvR.2.2.2
    exact ⟨J, ⟨hJComp, hJConj, hComp1, hComp2⟩, hJBase⟩
  refine ⟨h84.1, h84.2.1, h84.2.2.1.trans hCompIff.symm, ?_, ?_, ?_⟩
  · constructor
    · intro hComp
      obtain ⟨hR, hInvR⟩ := h84.2.2.2.1.mp (hCompIff.mp hComp)
      obtain ⟨J, hJ, _⟩ := hLiftInv hR hInvR
      exact ⟨J, hJ⟩
    · rintro ⟨J, hJ⟩; exact ⟨J, hJ.1⟩
  · intro hLR
    obtain ⟨hR, hInvR, hRId⟩ := h84.2.2.2.2.1 hLR
    obtain ⟨J, hJ, hJBase⟩ := hLiftInv hR hInvR
    exact ⟨J, hJ, hJBase.trans hRId⟩
  · intro hLR J hJComp
    have hIsoJ := (hRecogAff.2.2.1 (Λ : ℂ) ι ι C (conjCalibratedAffineTuple C)
      hObj hObjBar g (conjMetric g) hRec hRecBar).1 J hJComp
    obtain ⟨hR, hRComp, hRBase⟩ := ((hRecog (Λ : ℂ) κ hFinκ S hS).2.2 κ hFinκ (conjRayTuple S) hSbar
      g (conjMetric g) hRS hRSbar).2.1 J.base hIsoJ
    have hRId := (h84.2.2.2.2.2 hLR hR hRComp).2
    have hJId : J.base =ᶠ[𝓝 (0 : MPt)] id := hRBase.symm.trans hRId
    have hJConj : IsCalibratedAffineComparison (conjCalibratedAffineTuple C) C (conjCalibratedAffineHom J) := by
      have h1 := cal_comparison_conj hOsg hJComp
      rwa [cal_conjCalibratedAffineTuple_inv C] at h1
    have hCJId : (conjCalibratedAffineHom J).base =ᶠ[𝓝 (0 : MPt)] id := by
      filter_upwards [cal_tendsto_sigma_zero.eventually hJId] with x hx
      change LorentzWavePair.sigma (J.base (LorentzWavePair.sigma x)) = x
      rw [hx]; exact LorentzWavePair.sigma_sigma x
    have hTJ : Tendsto J.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa only [hJComp.2.1] using hJComp.1.continuousAt.tendsto
    have hTCJ : Tendsto (conjCalibratedAffineHom J).base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa only [hJConj.2.1] using hJConj.1.continuousAt.tendsto
    have hComp1 : (fun x => (conjCalibratedAffineHom J).base (J.base x)) =ᶠ[𝓝 (0 : MPt)] id := by
      filter_upwards [hJId, hTJ.eventually hCJId] with x hx1 hx2
      change (conjCalibratedAffineHom J).base (J.base x) = x
      rw [hx2, hx1]; rfl
    have hComp2 : (fun x => J.base ((conjCalibratedAffineHom J).base x)) =ᶠ[𝓝 (0 : MPt)] id := by
      filter_upwards [hCJId, hTCJ.eventually hJId] with x hx1 hx2
      change J.base ((conjCalibratedAffineHom J).base x) = x
      rw [hx2, hx1]; rfl
    exact ⟨⟨hJComp, hJConj, hComp1, hComp2⟩, hJId⟩

theorem S_5_7_calibrated_affine_equivalence_v1_v1
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecogAff : T_5_7_affine_recognition_v1)
    (hExists : T_4_2_b_ray_object_exists)
    (hRecog : T_4_3_ray_recognition)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (h83 : T_8_3_ray_affine_physical_hom_v1)
    (hConjHol : T_8_4_conj_holomorphic)
    (hReal84 : T_8_4_ray_affine_reality_v1)
    (hOsg : T_holo_osgood) :
    T_5_7_calibrated_affine_equivalence_v1 :=
  ⟨⟨cal_clause1a hProj hRecog hCalCard,
    cal_clause1b hProj hRecogAff hExists hCalCard,
    cal_clause1c hRecogAff hRecog,
    cal_clause1d hProj hCalCard⟩,
   cal_clause2 hProj hRecogAff hRecog hLift hChain hChart hCalCard h83,
   ⟨fun _ => cal_conjCalibratedAffineTuple_inv,
    fun _ _ => cal_conjCalibratedAffineHom_inv,
    fun _ _ _ => cal_isObject_conj hProj hExists hCalCard hConjHol hReal84 hOsg,
    fun _ _ _ => cal_recovers_conj hConjHol,
    fun _ _ _ _ _ => cal_comparison_conj hOsg,
    fun _ _ _ _ _ _ => cal_germEq_conj,
    cal_clause3_commute hProj hRecogAff hExists hCalCard hConjHol hReal84 hOsg,
    cal_clause3_reality hProj hRecogAff hExists hRecog hCalCard hConjHol hReal84 hOsg⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
