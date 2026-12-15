module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_reality_functor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_4_ray_reality_functor_v1` (Section 8.4 Blocks LR5–LR6 Core: Antiholomorphic Conjugation Functor on Ray Objects and Prop 8.1 Charts)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Unified Antilinear Isometric Involution (`AntiIso`) Calculus Engine -/

private structure AntiIso (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  toFun : E → E
  inv_self : ∀ x, toFun (toFun x) = x
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : ℂ) (x : E), toFun (c • x) = star c • toFun x
  norm_eq : ∀ x, ‖toFun x‖ = ‖x‖

private lemma AntiIso.map_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : AntiIso E) : J.toFun 0 = 0 := by
  have h := J.map_smul' 0 0
  simpa only [zero_smul, star_zero] using h

private lemma AntiIso.map_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : AntiIso E) (x y : E) : J.toFun (x - y) = J.toFun x - J.toFun y := by
  have h := J.map_add' (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma AntiIso.isometry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : AntiIso E) : Isometry J.toFun := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← J.map_sub, J.norm_eq]

private lemma AntiIso.continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : AntiIso E) : Continuous J.toFun := J.isometry.continuous

private lemma AntiIso.tendsto_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : AntiIso E) (x : E) : Tendsto J.toFun (𝓝 (J.toFun x)) (𝓝 x) := by
  simpa only [J.inv_self] using (J.continuous.continuousAt (x := J.toFun x)).tendsto

private lemma AntiIso.preimage_preimage {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : AntiIso E) (s : Set E) : J.toFun ⁻¹' (J.toFun ⁻¹' s) = s := by
  ext x; simp only [mem_preimage, J.inv_self]

private def AntiIso.conjOp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) (L : E →L[ℂ] F) : E →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun v => J₂.toFun (L (J₁.toFun v))
      map_add' := fun u v => by rw [J₁.map_add', map_add, J₂.map_add']
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, J₁.map_smul', map_smul, J₂.map_smul', star_star] }
    ‖L‖ (fun v => by
      change ‖J₂.toFun (L (J₁.toFun v))‖ ≤ ‖L‖ * ‖v‖
      rw [J₂.norm_eq, ← J₁.norm_eq v]
      exact L.le_opNorm (J₁.toFun v))

private lemma AntiIso.conjOp_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) (L : E →L[ℂ] F) (v : E) :
    AntiIso.conjOp J₁ J₂ L v = J₂.toFun (L (J₁.toFun v)) := rfl

private lemma AntiIso.conjOp_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) (L : E →L[ℂ] F) :
    ‖AntiIso.conjOp J₁ J₂ L‖ = ‖L‖ := by
  have hle : ∀ (A : E →L[ℂ] F), ‖AntiIso.conjOp J₁ J₂ A‖ ≤ ‖A‖ := fun A =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => by
      rw [AntiIso.conjOp_apply, J₂.norm_eq, ← J₁.norm_eq v]
      exact A.le_opNorm (J₁.toFun v)
  have hinv : AntiIso.conjOp J₁ J₂ (AntiIso.conjOp J₁ J₂ L) = L := by
    apply ContinuousLinearMap.ext; intro v
    simp only [AntiIso.conjOp_apply, J₁.inv_self, J₂.inv_self]
  exact le_antisymm (hle L) (by simpa only [hinv] using hle (AntiIso.conjOp J₁ J₂ L))

private lemma AntiIso.hasFDerivAt_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) {f : E → F} {L : E →L[ℂ] F} {x : E}
    (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun y => J₂.toFun (f (J₁.toFun y))) (AntiIso.conjOp J₁ J₂ L) (J₁.toFun x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have hT : Tendsto J₁.toFun (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    simpa only [J₁.map_zero] using (J₁.continuous.continuousAt (x := (0 : E))).tendsto
  have hcomp := hf.comp_tendsto hT
  rw [Asymptotics.isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with h hh
  have hsub : J₂.toFun (f (J₁.toFun (J₁.toFun x + h))) - J₂.toFun (f (J₁.toFun (J₁.toFun x))) -
      AntiIso.conjOp J₁ J₂ L h =
      J₂.toFun (f (x + J₁.toFun h) - f x - L (J₁.toFun h)) := by
    rw [J₁.map_add', J₁.inv_self, J₂.map_sub, J₂.map_sub, AntiIso.conjOp_apply]
  rw [hsub, J₂.norm_eq, ← J₁.norm_eq h]
  exact hh

private lemma AntiIso.differentiableAt_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) {f : E → F} {x : E}
    (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun x) :=
  (AntiIso.hasFDerivAt_conj J₁ J₂ hf.hasFDerivAt).differentiableAt

private lemma AntiIso.fderiv_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) {f : E → F} {x : E}
    (hf : DifferentiableAt ℂ f x) (v : E) :
    fderiv ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun x) v =
      J₂.toFun (fderiv ℂ f x (J₁.toFun v)) := by
  rw [(AntiIso.hasFDerivAt_conj J₁ J₂ hf.hasFDerivAt).fderiv]
  rfl

private lemma AntiIso.fderiv_conj_uncond {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) (f : E → F) (x v : E) :
    fderiv ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun x) v =
      J₂.toFun (fderiv ℂ f x (J₁.toFun v)) := by
  by_cases hf : DifferentiableAt ℂ f x
  · exact AntiIso.fderiv_conj J₁ J₂ hf v
  · have hnot : ¬ DifferentiableAt ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun x) := by
      intro hdiff
      have h2 := AntiIso.differentiableAt_conj J₁ J₂ hdiff
      have hfun : (fun z => J₂.toFun (J₂.toFun (f (J₁.toFun (J₁.toFun z))))) = f := by
        funext z; rw [J₁.inv_self, J₂.inv_self]
      rw [hfun, J₁.inv_self] at h2
      exact hf h2
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]
    simp only [zero_apply, J₂.map_zero]

private lemma AntiIso.hasFDerivWithinAt_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) {f : E → F} {L : E →L[ℂ] F} {U : Set E} {x : E}
    (hf : HasFDerivWithinAt f L U x) :
    HasFDerivWithinAt (fun y => J₂.toFun (f (J₁.toFun y))) (AntiIso.conjOp J₁ J₂ L)
      (J₁.toFun ⁻¹' U) (J₁.toFun x) := by
  rw [hasFDerivWithinAt_iff_isLittleO] at hf ⊢
  have hT : Tendsto J₁.toFun (𝓝[J₁.toFun ⁻¹' U] (J₁.toFun x)) (𝓝[U] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((J₁.tendsto_nhds x).mono_left nhdsWithin_le_nhds) ?_
    exact eventually_nhdsWithin_of_forall fun y hy => hy
  have hcomp := hf.comp_tendsto hT
  rw [Asymptotics.isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with y hy
  have hsub1 : J₂.toFun (f (J₁.toFun y)) - J₂.toFun (f (J₁.toFun (J₁.toFun x))) -
      AntiIso.conjOp J₁ J₂ L (y - J₁.toFun x) =
      J₂.toFun (f (J₁.toFun y) - f x - L (J₁.toFun y - x)) := by
    rw [J₁.inv_self, J₂.map_sub, J₂.map_sub, AntiIso.conjOp_apply, J₁.map_sub, J₁.inv_self]
  have hsub2 : ‖y - J₁.toFun x‖ = ‖J₁.toFun y - x‖ := by
    rw [← J₁.norm_eq (y - J₁.toFun x), J₁.map_sub, J₁.inv_self]
  rw [hsub1, J₂.norm_eq, hsub2]
  exact hy

private lemma AntiIso.differentiableOn_conj {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) {f : E → F} {U : Set E}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun y => J₂.toFun (f (J₁.toFun y))) (J₁.toFun ⁻¹' U) := by
  intro y hy
  have hL := (hf (J₁.toFun y) hy).hasFDerivWithinAt
  have h1 := AntiIso.hasFDerivWithinAt_conj J₁ J₂ hL
  rw [J₁.inv_self] at h1
  exact h1.differentiableWithinAt

private lemma AntiIso.analyticAt_conj_C {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hOsg : T_holo_osgood) (J₁ : AntiIso E)
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => star (f (J₁.toFun y))) (J₁.toFun x) := by
  obtain ⟨W, hW_sub, hW_open, hx_W⟩ := eventually_nhds_iff.mp hf.eventually_analyticAt
  have hDiff : DifferentiableOn ℂ f W := fun z hz => (hW_sub z hz).differentiableAt.differentiableWithinAt
  let J_C : AntiIso ℂ := ⟨star, star_star, star_add, fun c z => by simp [smul_eq_mul], norm_star⟩
  have hDiff' := AntiIso.differentiableOn_conj J₁ J_C hDiff
  have hOpen' : IsOpen (J₁.toFun ⁻¹' W) := hW_open.preimage J₁.continuous
  have hmem : J₁.toFun x ∈ J₁.toFun ⁻¹' W := by change J₁.toFun (J₁.toFun x) ∈ W; rwa [J₁.inv_self]
  exact hOsg E (J₁.toFun ⁻¹' W) (fun y => star (f (J₁.toFun y))) hOpen' hDiff' (J₁.toFun x) hmem

-- Concrete AntiIso instances

private def lr5_antiC : AntiIso ℂ :=
  ⟨star, star_star, star_add, fun c z => by simp [smul_eq_mul], norm_star⟩

private lemma lr5_conjVec_inv {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma lr5_conjVec_zero {n : ℕ} : conjVec (0 : Fin n → ℂ) = 0 := by
  funext k; exact star_zero (R := ℂ)

private lemma lr5_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext a; exact star_zero (R := ℂ)

private def lr5_antiVec (n : ℕ) : AntiIso (Fin n → ℂ) where
  toFun := conjVec
  inv_self := lr5_conjVec_inv
  map_add' x y := by funext k; exact star_add (x k) (y k)
  map_smul' c x := by funext k; simp [conjVec]
  norm_eq x := by
    rw [Pi.norm_def, Pi.norm_def]
    congr 1
    apply Finset.sup_congr rfl
    intro k _
    simp [conjVec]

private def lr5_antiMPt : AntiIso MPt where
  toFun := LorentzWavePair.sigma
  inv_self := LorentzWavePair.sigma_sigma
  map_add' x y := by funext a; exact star_add (x a.swap) (y a.swap)
  map_smul' c x := by funext a; simp [LorentzWavePair.sigma]
  norm_eq x := by
    rw [Pi.norm_def, Pi.norm_def]
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun a _ => ?_
      have h1 : ‖LorentzWavePair.sigma x a‖₊ = ‖x a.swap‖₊ := by
        change ‖star (x a.swap)‖₊ = ‖x a.swap‖₊
        exact nnnorm_star _
      rw [h1]
      exact Finset.le_sup (f := fun b : Index => ‖x b‖₊) (Finset.mem_univ a.swap)
    · refine Finset.sup_le fun a _ => ?_
      have h1 : ‖x a‖₊ = ‖LorentzWavePair.sigma x a.swap‖₊ := by
        change ‖x a‖₊ = ‖star (x a.swap.swap)‖₊
        rw [Prod.swap_swap, nnnorm_star]
      rw [h1]
      exact Finset.le_sup (f := fun b : Index => ‖LorentzWavePair.sigma x b‖₊) (Finset.mem_univ a.swap)

private def lr5_antiAng : AntiIso (ℂ × ℂ) where
  toFun := conjAngular
  inv_self z := by rcases z with ⟨z₁, z₂⟩; simp [conjAngular]
  map_add' z w := by rcases z with ⟨z₁, z₂⟩; rcases w with ⟨w₁, w₂⟩; simp [conjAngular]
  map_smul' c z := by rcases z with ⟨z₁, z₂⟩; simp [conjAngular]
  norm_eq z := by
    rcases z with ⟨z₁, z₂⟩
    simp only [conjAngular, Prod.norm_def, norm_star, max_comm]

private def lr5_antiProd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J₁ : AntiIso E) (J₂ : AntiIso F) : AntiIso (E × F) where
  toFun p := (J₁.toFun p.1, J₂.toFun p.2)
  inv_self p := by simp [J₁.inv_self, J₂.inv_self]
  map_add' p q := by simp [J₁.map_add', J₂.map_add']
  map_smul' c p := by simp [J₁.map_smul', J₂.map_smul']
  norm_eq p := by simp [Prod.norm_def, J₁.norm_eq, J₂.norm_eq]

private def lr5_antiInc : AntiIso (MPt × (ℂ × ℂ)) := lr5_antiProd lr5_antiMPt lr5_antiAng

private def lr5_antiAff : AntiIso P81AffineChart := lr5_antiProd (lr5_antiVec 5) lr5_antiC

private lemma lr5_conjCLM_apply {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    conjCLM L v = star (L (conjVec v)) := by
  have hv : conjVec v = ∑ k : Fin n, star (v k) • Pi.single k (1 : ℂ) := by
    funext j; simp [conjVec, Finset.sum_apply, Pi.single_apply]
  have hL : L (conjVec v) = ∑ k : Fin n, star (v k) * L (Pi.single k 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _; rw [map_smul, smul_eq_mul]
  rw [hL, star_sum]
  simp only [conjCLM, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [star_mul, star_star]

private lemma lr5_conjCLM_eq_conjOp {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) :
    conjCLM L = AntiIso.conjOp (lr5_antiVec n) lr5_antiC L := by
  apply ContinuousLinearMap.ext; intro v
  exact lr5_conjCLM_apply L v

private def lr5_antiCLM (n : ℕ) : AntiIso ((Fin n → ℂ) →L[ℂ] ℂ) where
  toFun := conjCLM
  inv_self L := by
    apply ContinuousLinearMap.ext; intro v
    rw [lr5_conjCLM_apply, lr5_conjCLM_apply, lr5_conjVec_inv, star_star]
  map_add' L₁ L₂ := by
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, lr5_conjCLM_apply, star_add]
  map_smul' c L := by
    apply ContinuousLinearMap.ext; intro v
    simp only [smul_apply, lr5_conjCLM_apply, smul_eq_mul, star_mul, mul_comm]
  norm_eq L := by
    rw [lr5_conjCLM_eq_conjOp]
    exact AntiIso.conjOp_norm (lr5_antiVec n) lr5_antiC L

private def lr5_conjMPtCLM (L : MPt →L[ℂ] ℂ) : MPt →L[ℂ] ℂ :=
  AntiIso.conjOp lr5_antiMPt lr5_antiC L

private def lr5_antiMPtCLM : AntiIso (MPt →L[ℂ] ℂ) where
  toFun := lr5_conjMPtCLM
  inv_self L := by
    apply ContinuousLinearMap.ext; intro v
    change star (star (L (LorentzWavePair.sigma (LorentzWavePair.sigma v)))) = L v
    rw [LorentzWavePair.sigma_sigma, star_star]
  map_add' L₁ L₂ := by
    apply ContinuousLinearMap.ext; intro v
    change star (L₁ (LorentzWavePair.sigma v) + L₂ (LorentzWavePair.sigma v)) = _
    exact star_add _ _
  map_smul' c L := by
    apply ContinuousLinearMap.ext; intro v
    change star (c * L (LorentzWavePair.sigma v)) = star c * star (L (LorentzWavePair.sigma v))
    rw [star_mul, mul_comm]
  norm_eq L := AntiIso.conjOp_norm lr5_antiMPt lr5_antiC L

private lemma lr5_analyticAt_conj_vec {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hOsg : T_holo_osgood) (J₁ : AntiIso E)
    {f : E → (Fin n → ℂ)} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => conjVec (f (J₁.toFun y))) (J₁.toFun x) := by
  have hcomp : ∀ k : Fin n, AnalyticAt ℂ (fun y => star (f (J₁.toFun y) k)) (J₁.toFun x) := fun k =>
    AntiIso.analyticAt_conj_C hOsg J₁
      (((ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt (f x)).comp hf)
  have hsum : (fun y => conjVec (f (J₁.toFun y))) =
      fun y => ∑ k : Fin n, star (f (J₁.toFun y) k) • Pi.single k (1 : ℂ) := by
    funext y j; simp [conjVec, Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hcomp k).smul analyticAt_const

-- Concrete `.toFun`-free calculus wrappers for transparent rewriting

private lemma lr5_tendsto_sigma_zero :
    Tendsto LorentzWavePair.sigma (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
  have h : Tendsto LorentzWavePair.sigma (𝓝 (LorentzWavePair.sigma 0)) (𝓝 (0 : MPt)) :=
    lr5_antiMPt.tendsto_nhds 0
  rwa [lr5_sigma_zero] at h

private lemma lr5_analyticAt_conj_C_vec {n : ℕ} (hOsg : T_holo_osgood)
    {f : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => star (f (conjVec y))) (conjVec x) :=
  AntiIso.analyticAt_conj_C hOsg (lr5_antiVec n) hf

private lemma lr5_analyticAt_conj_vec_vec {n m : ℕ} (hOsg : T_holo_osgood)
    {f : (Fin n → ℂ) → (Fin m → ℂ)} {x : Fin n → ℂ} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => conjVec (f (conjVec y))) (conjVec x) :=
  lr5_analyticAt_conj_vec hOsg (lr5_antiVec n) hf

private lemma lr5_diffOn_conj_vec_vec {n m : ℕ} {f : (Fin n → ℂ) → (Fin m → ℂ)}
    {U : Set (Fin n → ℂ)} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun y => conjVec (f (conjVec y))) (conjVec ⁻¹' U) :=
  AntiIso.differentiableOn_conj (lr5_antiVec n) (lr5_antiVec m) hf

private lemma lr5_diffOn_conj_vec_C {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun y => star (f (conjVec y))) (conjVec ⁻¹' U) :=
  AntiIso.differentiableOn_conj (lr5_antiVec n) lr5_antiC hf

private lemma lr5_diffOn_conj_vec_CLM {n : ℕ} {f : (Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] ℂ)}
    {U : Set (Fin n → ℂ)} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun y => conjCLM (f (conjVec y))) (conjVec ⁻¹' U) :=
  AntiIso.differentiableOn_conj (lr5_antiVec n) (lr5_antiCLM n) hf

private lemma lr5_diffOn_conj_ang_C {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z => star (f (conjAngular z))) (conjAngular ⁻¹' U) :=
  AntiIso.differentiableOn_conj lr5_antiAng lr5_antiC hf

private lemma lr5_diffOn_conj_ang_vec {r : ℕ} {f : ℂ × ℂ → (Fin r → ℂ)} {U : Set (ℂ × ℂ)}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z => conjVec (f (conjAngular z))) (conjAngular ⁻¹' U) :=
  AntiIso.differentiableOn_conj lr5_antiAng (lr5_antiVec r) hf

private lemma lr5_diffAt_conj_vec_vec {n m : ℕ} {f : (Fin n → ℂ) → (Fin m → ℂ)} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => conjVec (f (conjVec y))) (conjVec x) :=
  AntiIso.differentiableAt_conj (lr5_antiVec n) (lr5_antiVec m) hf

private lemma lr5_diffAt_conj_inc_vec {m : ℕ} {f : MPt × (ℂ × ℂ) → (Fin m → ℂ)}
    {x : MPt} {z : ℂ × ℂ} (hf : DifferentiableAt ℂ f (x, z)) :
    DifferentiableAt ℂ
      (fun p : MPt × (ℂ × ℂ) => conjVec (f (LorentzWavePair.sigma p.1, conjAngular p.2)))
      (LorentzWavePair.sigma x, conjAngular z) :=
  AntiIso.differentiableAt_conj lr5_antiInc (lr5_antiVec m) hf

private lemma lr5_diffAt_conj_mpt_vec {m : ℕ} {f : MPt → (Fin m → ℂ)} {x : MPt}
    (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => conjVec (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma x) :=
  AntiIso.differentiableAt_conj lr5_antiMPt (lr5_antiVec m) hf

private lemma lr5_diffAt_conj_mpt_clm {f : MPt → (MPt →L[ℂ] ℂ)} {x : MPt}
    (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => lr5_conjMPtCLM (f (LorentzWavePair.sigma y)))
      (LorentzWavePair.sigma x) :=
  AntiIso.differentiableAt_conj lr5_antiMPt lr5_antiMPtCLM hf

private lemma lr5_fderiv_conj_vec_vec {n m : ℕ} (f : (Fin n → ℂ) → (Fin m → ℂ))
    (x v : Fin n → ℂ) :
    fderiv ℂ (fun y => conjVec (f (conjVec y))) (conjVec x) v =
      conjVec (fderiv ℂ f x (conjVec v)) :=
  AntiIso.fderiv_conj_uncond (lr5_antiVec n) (lr5_antiVec m) f x v

private lemma lr5_fderiv_conj_vec_clm {n : ℕ} (f : (Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] ℂ))
    (x v : Fin n → ℂ) :
    fderiv ℂ (fun y => conjCLM (f (conjVec y))) (conjVec x) v =
      conjCLM (fderiv ℂ f x (conjVec v)) :=
  AntiIso.fderiv_conj_uncond (lr5_antiVec n) (lr5_antiCLM n) f x v

private lemma lr5_fderiv_conj_mpt_vec {m : ℕ} (f : MPt → (Fin m → ℂ)) (x v : MPt) :
    fderiv ℂ (fun y => conjVec (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma x) v =
      conjVec (fderiv ℂ f x (LorentzWavePair.sigma v)) :=
  AntiIso.fderiv_conj_uncond lr5_antiMPt (lr5_antiVec m) f x v

private lemma lr5_fderiv_conj_mpt_clm (f : MPt → (MPt →L[ℂ] ℂ)) (x v : MPt) :
    fderiv ℂ (fun y => lr5_conjMPtCLM (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma x) v =
      lr5_conjMPtCLM (fderiv ℂ f x (LorentzWavePair.sigma v)) :=
  AntiIso.fderiv_conj_uncond lr5_antiMPt lr5_antiMPtCLM f x v

private lemma lr5_fderiv_conj_ang_vec {m : ℕ} (f : ℂ × ℂ → (Fin m → ℂ)) (z w : ℂ × ℂ) :
    fderiv ℂ (fun z' => conjVec (f (conjAngular z'))) (conjAngular z) w =
      conjVec (fderiv ℂ f z (conjAngular w)) :=
  AntiIso.fderiv_conj_uncond lr5_antiAng (lr5_antiVec m) f z w

private lemma lr5_fderiv_conj_inc_vec {m : ℕ} (f : MPt × (ℂ × ℂ) → (Fin m → ℂ))
    (x v : MPt) (z w : ℂ × ℂ) :
    fderiv ℂ (fun p : MPt × (ℂ × ℂ) => conjVec (f (LorentzWavePair.sigma p.1, conjAngular p.2)))
      (LorentzWavePair.sigma x, conjAngular z) (v, w) =
      conjVec (fderiv ℂ f (x, z) (LorentzWavePair.sigma v, conjAngular w)) :=
  AntiIso.fderiv_conj_uncond lr5_antiInc (lr5_antiVec m) f (x, z) (v, w)

private lemma lr5_hasFDerivAt_conj_mpt {f : MPt → MPt} {L : MPt →L[ℂ] MPt} {x : MPt}
    (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun y => LorentzWavePair.sigma (f (LorentzWavePair.sigma y)))
      (AntiIso.conjOp lr5_antiMPt lr5_antiMPt L) (LorentzWavePair.sigma x) :=
  AntiIso.hasFDerivAt_conj lr5_antiMPt lr5_antiMPt hf

private lemma lr5_tendsto_conjVec {n : ℕ} (x : Fin n → ℂ) :
    Tendsto (conjVec (N := n)) (𝓝 (conjVec x)) (𝓝 x) :=
  (lr5_antiVec n).tendsto_nhds x

private lemma lr5_tendsto_inc (x : MPt) (z : ℂ × ℂ) :
    Tendsto (fun q : MPt × (ℂ × ℂ) => (LorentzWavePair.sigma q.1, conjAngular q.2))
      (𝓝 (LorentzWavePair.sigma x, conjAngular z)) (𝓝 (x, z)) :=
  lr5_antiInc.tendsto_nhds (x, z)

private lemma lr5_analyticAt_conj_MPt (hOsg : T_holo_osgood)
    {f : MPt → MPt} {x : MPt} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => LorentzWavePair.sigma (f (LorentzWavePair.sigma y)))
      (LorentzWavePair.sigma x) := by
  have hcomp : ∀ a : Index,
      AnalyticAt ℂ (fun y => star (f (LorentzWavePair.sigma y) a.swap)) (LorentzWavePair.sigma x) :=
    fun a => AntiIso.analyticAt_conj_C hOsg lr5_antiMPt
      (((ContinuousLinearMap.proj a.swap : MPt →L[ℂ] ℂ).analyticAt (f x)).comp hf)
  have hsum : (fun y => LorentzWavePair.sigma (f (LorentzWavePair.sigma y))) =
      fun y => ∑ a : Index, star (f (LorentzWavePair.sigma y) a.swap) • Pi.single a (1 : ℂ) := by
    funext y b; simp [LorentzWavePair.sigma, Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ => (hcomp a).smul analyticAt_const

private lemma lr5_analyticAt_conj_Aff (hOsg : T_holo_osgood)
    {f : P81AffineChart → P81AffineChart} {p : P81AffineChart} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun q => conjAffinePt (f (conjAffinePt q))) (conjAffinePt p) := by
  have h1 : AnalyticAt ℂ (fun q : P81AffineChart => conjVec (f (conjAffinePt q)).1) (conjAffinePt p) :=
    lr5_analyticAt_conj_vec hOsg lr5_antiAff
      (((ContinuousLinearMap.fst ℂ P81RayChart ℂ).analyticAt (f p)).comp hf)
  have h2 : AnalyticAt ℂ (fun q : P81AffineChart => star (f (conjAffinePt q)).2) (conjAffinePt p) :=
    AntiIso.analyticAt_conj_C hOsg lr5_antiAff
      (((ContinuousLinearMap.snd ℂ P81RayChart ℂ).analyticAt (f p)).comp hf)
  have hsum : (fun q : P81AffineChart => conjAffinePt (f (conjAffinePt q))) =
      fun q => ContinuousLinearMap.inl ℂ P81RayChart ℂ (conjVec (f (conjAffinePt q)).1) +
        ContinuousLinearMap.inr ℂ P81RayChart ℂ (star (f (conjAffinePt q)).2) := by
    funext q; ext <;> simp [conjAffinePt]
  rw [hsum]
  exact (((ContinuousLinearMap.inl ℂ P81RayChart ℂ).analyticAt _).comp h1).add
    (((ContinuousLinearMap.inr ℂ P81RayChart ℂ).analyticAt _).comp h2)

private lemma lr5_conjMat_inv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    conjMat (conjMat M) = M := by
  ext i j; exact star_star (M i j)

private lemma lr5_conjMat_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j
  simp only [conjMat, Matrix.mul_apply, star_sum, star_mul, mul_comm]

private lemma lr5_conjMat_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (conjMat A).transpose = conjMat A.transpose := rfl

private lemma lr5_conjMat_one {n : ℕ} : conjMat (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

private lemma lr5_conjMat_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    (conjMat A).mulVec (conjVec v) = conjVec (A.mulVec v) := by
  funext i
  simp only [conjMat, conjVec, Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]

private lemma lr5_conjMat_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (conjMat A).det = star A.det := by
  change (A.map (starRingEnd ℂ)).det = starRingEnd ℂ A.det
  exact (RingHom.map_det (starRingEnd ℂ) A).symm

private lemma lr5_bundleForm_conj {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (u v : Fin r → ℂ) :
    bundleForm (conjMat H) (conjVec u) (conjVec v) = star (bundleForm H u v) := by
  unfold bundleForm
  rw [lr5_conjMat_mulVec]
  simp only [dotProduct, conjVec, star_sum, star_mul, mul_comm]

private lemma lr5_conjVec_smul {n : ℕ} (c : ℂ) (v : Fin n → ℂ) :
    conjVec (c • v) = star c • conjVec v := (lr5_antiVec n).map_smul' c v

private lemma lr5_conjVec_add {n : ℕ} (u v : Fin n → ℂ) :
    conjVec (u + v) = conjVec u + conjVec v := (lr5_antiVec n).map_add' u v

private lemma lr5_conjVec_sub {n : ℕ} (u v : Fin n → ℂ) :
    conjVec (u - v) = conjVec u - conjVec v := (lr5_antiVec n).map_sub u v

private lemma lr5_conjVec_sum {n : ℕ} {α : Type*} (s : Finset α) (f : α → Fin n → ℂ) :
    conjVec (∑ k ∈ s, f k) = ∑ k ∈ s, conjVec (f k) := by
  funext j; simp [conjVec, Finset.sum_apply, star_sum]

/-! ### Part 1: Strict Involutivity and `P81SourceComparison` Conjugation Functoriality -/

private lemma lr5_conjRayTuple_inv {ι : Type} (S : RayTuple ι) :
    conjRayTuple (conjRayTuple S) = S := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  simp only [conjRayTuple, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; exact (lr5_antiVec 5).preimage_preimage (U i)
  · funext i j; exact (lr5_antiVec 5).preimage_preimage (O i j)
  · funext i j y; simp only [lr5_conjVec_inv]
  · funext i y; rw [lr5_conjVec_inv]; exact (lr5_antiCLM 5).inv_self _
  · funext i j y; simp only [lr5_conjVec_inv, star_star]
  · funext x a b z
    simp only [conjAtlasPt, conjAngular, LorentzWavePair.sigma_sigma, star_star, lr5_conjVec_inv]
  · funext i j y; rw [lr5_conjVec_inv, lr5_conjMat_inv]
  · funext i y; rw [lr5_conjVec_inv, lr5_conjMat_inv]
  · funext i y; simp only [lr5_conjVec_inv]
  · funext i y; simp only [lr5_conjVec_inv]
  · funext i y; simp only [lr5_conjVec_inv]

private lemma lr5_conjRayHom_inv {ι κ : Type} (h : RayHom ι κ) :
    conjRayHom (conjRayHom h) = h := by
  rcases h with ⟨ψ, V, V', f, f', B⟩
  simp only [conjRayHom, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x; simp only [conjBaseMap, LorentzWavePair.sigma_sigma]
  · funext i; exact (lr5_antiVec 5).preimage_preimage (V i)
  · funext j; exact (lr5_antiVec 5).preimage_preimage (V' j)
  · funext p; simp only [conjAtlasPt, lr5_conjVec_inv]
  · funext q; simp only [conjAtlasPt, lr5_conjVec_inv]
  · funext i j y; rw [lr5_conjVec_inv, lr5_conjMat_inv]

private lemma lr5_conjP81Ray_inv (K : OpenPartialHomeomorph P81RayChart P81RayChart) :
    conjP81Ray (conjP81Ray K) = K := by
  apply OpenPartialHomeomorph.ext
  · intro z
    change conjVec (conjVec (K (conjVec (conjVec z)))) = K z
    simp only [lr5_conjVec_inv]
  · intro z
    change conjVec (conjVec (K.symm (conjVec (conjVec z)))) = K.symm z
    simp only [lr5_conjVec_inv]
  · ext z
    change conjVec (conjVec z) ∈ K.source ↔ z ∈ K.source
    simp only [lr5_conjVec_inv]

private lemma lr5_conjP81Comparison_inv (A : P81SourceComparison) :
    conjP81Comparison (conjP81Comparison A) = A := by
  cases A with
  | mk ray unit shift =>
    simp only [conjP81Comparison, P81SourceComparison.mk.injEq]
    refine ⟨lr5_conjP81Ray_inv ray, ?_, ?_⟩
    · funext z; simp only [lr5_conjVec_inv, star_star]
    · funext z; simp only [lr5_conjVec_inv, star_star]

private lemma lr5_conjP81Comparison_affine (A : P81SourceComparison) (p : P81AffineChart) :
    (conjP81Comparison A).affine p = conjAffinePt (A.affine (conjAffinePt p)) := by
  rcases p with ⟨z, τ⟩
  refine Prod.ext rfl ?_
  change (star (A.unit (conjVec z)))⁻¹ * τ + star (A.shift (conjVec z)) =
    star ((A.unit (conjVec z))⁻¹ * star τ + A.shift (conjVec z))
  rw [star_add, star_mul, star_inv₀, star_star, mul_comm]

private lemma lr5_conjP81Comparison_comp (A B : P81SourceComparison) :
    (conjP81Comparison A).comp (conjP81Comparison B) = conjP81Comparison (A.comp B) := by
  cases A with
  | mk rayA unitA shiftA =>
    cases B with
    | mk rayB unitB shiftB =>
      simp only [P81SourceComparison.comp, conjP81Comparison, P81SourceComparison.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · apply OpenPartialHomeomorph.ext
        · intro z
          change conjVec (rayB (conjVec (conjVec (rayA (conjVec z))))) =
            conjVec (rayB (rayA (conjVec z)))
          rw [lr5_conjVec_inv]
        · intro z
          change conjVec (rayA.symm (conjVec (conjVec (rayB.symm (conjVec z))))) =
            conjVec (rayA.symm (rayB.symm (conjVec z)))
          rw [lr5_conjVec_inv]
        · ext z
          change (conjVec z ∈ rayA.source ∧ conjVec (conjVec (rayA (conjVec z))) ∈ rayB.source) ↔
            (conjVec z ∈ rayA.source ∧ rayA (conjVec z) ∈ rayB.source)
          rw [lr5_conjVec_inv]
      · funext z
        change star (unitB (conjVec (conjVec (rayA (conjVec z))))) * star (unitA (conjVec z)) =
          star (unitB (rayA (conjVec z)) * unitA (conjVec z))
        rw [lr5_conjVec_inv, star_mul, mul_comm]
      · funext z
        change (star (unitB (conjVec (conjVec (rayA (conjVec z))))))⁻¹ * star (shiftA (conjVec z)) +
            star (shiftB (conjVec (conjVec (rayA (conjVec z))))) =
          star ((unitB (rayA (conjVec z)))⁻¹ * shiftA (conjVec z) + shiftB (rayA (conjVec z)))
        rw [lr5_conjVec_inv, star_add, star_mul, star_inv₀, mul_comm]

private lemma lr5_conjP81Comparison_inverse (A : P81SourceComparison) :
    (conjP81Comparison A).inverse = conjP81Comparison A.inverse := by
  cases A with
  | mk ray unit shift =>
    simp only [P81SourceComparison.inverse, conjP81Comparison, P81SourceComparison.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · apply OpenPartialHomeomorph.ext
      · intro _; rfl
      · intro _; rfl
      · rfl
    · funext w
      change (star (unit (conjVec (conjVec (ray.symm (conjVec w))))))⁻¹ =
        star (unit (ray.symm (conjVec w)))⁻¹
      rw [lr5_conjVec_inv, star_inv₀]
    · funext w
      change -(star (unit (conjVec (conjVec (ray.symm (conjVec w))))) *
          star (shift (conjVec (conjVec (ray.symm (conjVec w)))))) =
        star (-(unit (ray.symm (conjVec w)) * shift (ray.symm (conjVec w))))
      rw [lr5_conjVec_inv, star_neg, star_mul, mul_comm]

private lemma lr5_conjP81Comparison_identity (U : Set P81RayChart) (hU : IsOpen U)
    (hU' : IsOpen (conjVec ⁻¹' U)) :
    conjP81Comparison (P81SourceComparison.identity U hU) =
      P81SourceComparison.identity (conjVec ⁻¹' U) hU' := by
  simp only [P81SourceComparison.identity, conjP81Comparison, P81SourceComparison.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply OpenPartialHomeomorph.ext
    · intro z; change conjVec (conjVec z) = z; exact lr5_conjVec_inv z
    · intro z; change conjVec (conjVec z) = z; exact lr5_conjVec_inv z
    · rfl
  · funext _; simp
  · funext _; simp

private lemma lr5_conjP81Comparison_isContactAffine (hOsg : T_holo_osgood)
    (A : P81SourceComparison) (α β : P81ContactForm)
    (hA : A.IsContactAffine α β) :
    (conjP81Comparison A).IsContactAffine
      (fun y => conjCLM (α (conjVec y))) (fun y => conjCLM (β (conjVec y))) := by
  obtain ⟨hray, hsymm, hunit, hshift, hnz, hpull⟩ := hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := lr5_analyticAt_conj_vec_vec hOsg (hray (conjVec z) hz)
    rwa [lr5_conjVec_inv] at h1
  · intro w hw
    have h1 := lr5_analyticAt_conj_vec_vec hOsg (hsymm (conjVec w) hw)
    rwa [lr5_conjVec_inv] at h1
  · intro z hz
    have h1 := lr5_analyticAt_conj_C_vec hOsg (hunit (conjVec z) hz)
    rwa [lr5_conjVec_inv] at h1
  · intro z hz
    have h1 := lr5_analyticAt_conj_C_vec hOsg (hshift (conjVec z) hz)
    rwa [lr5_conjVec_inv] at h1
  · intro z hz
    change star (A.unit (conjVec z)) ≠ 0
    exact star_ne_zero.mpr (hnz (conjVec z) hz)
  · intro z hz v
    have hfd := lr5_fderiv_conj_vec_vec (A.ray : P81RayChart → P81RayChart) (conjVec z) v
    rw [lr5_conjVec_inv] at hfd
    change conjCLM (β (conjVec (conjVec (A.ray (conjVec z)))))
        (fderiv ℂ (fun y => conjVec (A.ray (conjVec y))) z v) =
      star (A.unit (conjVec z)) * conjCLM (α (conjVec z)) v
    rw [lr5_conjVec_inv, hfd, lr5_conjCLM_apply, lr5_conjVec_inv, lr5_conjCLM_apply,
      hpull (conjVec z) hz (conjVec v), star_mul, mul_comm]

private lemma lr5_conjP81_overlapSquare
    (before after : OpenPartialHomeomorph P81RayChart P81RayChart)
    (F G : P81RayChart → P81RayChart) (D E S : Set P81RayChart)
    (hSq : P81OverlapSquare before after F G D E S) :
    P81OverlapSquare (conjP81Ray before) (conjP81Ray after)
      (fun y => conjVec (F (conjVec y))) (fun y => conjVec (G (conjVec y)))
      (conjVec ⁻¹' D) (conjVec ⁻¹' E) (conjVec ⁻¹' S) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hSq
  refine ⟨fun z hz => h1 hz, fun z hz => h2 hz, ?_, ?_, ?_⟩
  · intro z hz
    change conjVec (conjVec (F (conjVec z))) ∈ after.source
    rw [lr5_conjVec_inv]
    exact h3 hz
  · intro z hz
    change conjVec (conjVec (before (conjVec z))) ∈ E
    rw [lr5_conjVec_inv]
    exact h4 hz
  · intro z hz
    change conjVec (G (conjVec (conjVec (before (conjVec z))))) =
      conjVec (after (conjVec (conjVec (F (conjVec z)))))
    rw [lr5_conjVec_inv, lr5_conjVec_inv]
    exact congrArg conjVec (h5 hz)


/-! ### Part 2: Functorial Preservation of Ray Objects, Metric Recovery, Comparisons, Calibrations, and Prop 8.1 Charts -/

private lemma lr5_conjAtlasPt_inv {ι : Type} {n : ℕ} (p : ι × (Fin n → ℂ)) :
    conjAtlasPt (conjAtlasPt p) = p := by
  rcases p with ⟨i, y⟩
  simp only [conjAtlasPt, lr5_conjVec_inv]

private lemma lr5_conjAngular_inv (z : ℂ × ℂ) : conjAngular (conjAngular z) = z :=
  lr5_antiAng.inv_self z

private lemma lr5_p1Same_star {a a' : Bool} {w w' : ℂ} (h : P1Same a w a' w') :
    P1Same a (star w) a' (star w') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hw, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne, star_ne_zero.mpr hw, star_inv₀ w⟩

private lemma lr5_p1p1Same_conjAngular {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') :
    P1P1Same b a (conjAngular z) b' a' (conjAngular z') :=
  ⟨lr5_p1Same_star h.2, lr5_p1Same_star h.1⟩

private lemma lr5_atlasInChart_conj {ι : Type} {n : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {j : ι} :
    AtlasInChart (fun i k => conjVec ⁻¹' O i k) (conjAtlasPt p) j ↔ AtlasInChart O p j := by
  change conjVec (conjVec p.2) ∈ O p.1 j ↔ p.2 ∈ O p.1 j
  rw [lr5_conjVec_inv]

private lemma lr5_atlasCoord_conj {ι : Type} {n : ℕ}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (p : ι × (Fin n → ℂ)) (j : ι) :
    atlasCoord (fun i k y => conjVec (φ i k (conjVec y))) (conjAtlasPt p) j =
      conjVec (atlasCoord φ p j) := by
  change conjVec (φ p.1 j (conjVec (conjVec p.2))) = conjVec (φ p.1 j p.2)
  rw [lr5_conjVec_inv]

private lemma lr5_atlasCoord_conj_pair {ι κ : Type} {n : ℕ}
    {φ : κ → κ → (Fin n → ℂ) → (Fin n → ℂ)}
    (f : ι × (Fin n → ℂ) → κ × (Fin n → ℂ)) (i : ι) (y : Fin n → ℂ) (j : κ) :
    atlasCoord (fun p q u => conjVec (φ p q (conjVec u)))
      (conjAtlasPt (f (conjAtlasPt (i, y)))) j =
      conjVec (atlasCoord φ (f (i, conjVec y)) j) :=
  lr5_atlasCoord_conj (f (i, conjVec y)) j

private lemma lr5_atlasSame_conj {ι : Type} {n : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {p q : ι × (Fin n → ℂ)} :
    AtlasSame (fun i k => conjVec ⁻¹' O i k) (fun i k y => conjVec (φ i k (conjVec y)))
      (conjAtlasPt p) (conjAtlasPt q) ↔ AtlasSame O φ p q := by
  change (conjVec (conjVec p.2) ∈ O p.1 q.1 ∧ conjVec (φ p.1 q.1 (conjVec (conjVec p.2))) = conjVec q.2) ↔
    (p.2 ∈ O p.1 q.1 ∧ φ p.1 q.1 p.2 = q.2)
  rw [lr5_conjVec_inv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 := congrArg conjVec h2
    simpa only [lr5_conjVec_inv] using h3
  · rintro ⟨h1, h2⟩
    exact ⟨h1, congrArg conjVec h2⟩

private lemma lr5_atlasIn_conj {ι : Type} {n : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} :
    AtlasIn (fun i k => conjVec ⁻¹' O i k) (fun i k y => conjVec (φ i k (conjVec y)))
      (conjAtlasSets V) (conjAtlasPt p) ↔ AtlasIn O φ V p := by
  constructor
  · rintro ⟨q, hsame, hqV⟩
    refine ⟨conjAtlasPt q, ?_, hqV⟩
    have h1 : AtlasSame (fun i k => conjVec ⁻¹' O i k)
        (fun i k y => conjVec (φ i k (conjVec y))) (conjAtlasPt p) (conjAtlasPt (conjAtlasPt q)) := by
      rwa [lr5_conjAtlasPt_inv]
    exact lr5_atlasSame_conj.mp h1
  · rintro ⟨q, hsame, hqV⟩
    exact ⟨conjAtlasPt q, lr5_atlasSame_conj.mpr hsame, by
      change conjVec (conjVec q.2) ∈ V q.1; rwa [lr5_conjVec_inv]⟩

private lemma lr5_atlasMapsTo_conj {ι κ : Type} {n m : ℕ}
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
    refine ⟨conjAtlasPt p₀, ?_, hp0V, ?_⟩
    · have h1 : AtlasSame (fun i k => conjVec ⁻¹' O i k) (fun i k y => conjVec (φ i k (conjVec y)))
          (conjAtlasPt p) (conjAtlasPt (conjAtlasPt p₀)) := by rwa [lr5_conjAtlasPt_inv]
      exact lr5_atlasSame_conj.mp h1
    · exact lr5_atlasSame_conj.mp hs2
  · rintro ⟨p₀, hs1, hp0V, hs2⟩
    refine ⟨conjAtlasPt p₀, lr5_atlasSame_conj.mpr hs1, ?_, ?_⟩
    · change conjVec (conjVec p₀.2) ∈ V p₀.1; rwa [lr5_conjVec_inv]
    · dsimp only
      rw [lr5_conjAtlasPt_inv]
      exact lr5_atlasSame_conj.mpr hs2

private lemma lr5_holoAtlas_conj {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) :
    IsHoloAtlas n (fun i => conjVec ⁻¹' U i) (fun i j => conjVec ⁻¹' O i j)
      (fun i j y => conjVec (φ i j (conjVec y))) := by
  obtain ⟨hUopen, hO, hdiag, hdiff, hmaps, hinv, hcoc, hhaus⟩ := hA
  have hc : Continuous (conjVec (N := n)) := (lr5_antiVec n).continuous
  refine ⟨fun i => (hUopen i).preimage hc,
    fun i j => ⟨(hO i j).1.preimage hc, fun y hy => (hO i j).2 hy⟩,
    fun i => ⟨by dsimp only; rw [(hdiag i).1], fun x hx => by
      change conjVec (φ i i (conjVec x)) = x
      rw [(hdiag i).2 (conjVec x) hx, lr5_conjVec_inv]⟩,
    fun i j => lr5_diffOn_conj_vec_vec (hdiff i j),
    fun i j x hx => by
      change conjVec (conjVec (φ i j (conjVec x))) ∈ O j i
      rw [lr5_conjVec_inv]
      exact hmaps i j hx,
    fun i j x hx => by
      change conjVec (φ j i (conjVec (conjVec (φ i j (conjVec x))))) = x
      rw [lr5_conjVec_inv, hinv i j (conjVec x) hx, lr5_conjVec_inv],
    fun i j l x hx hjl => by
      change conjVec (conjVec (φ i j (conjVec x))) ∈ O j l at hjl
      rw [lr5_conjVec_inv] at hjl
      obtain ⟨h1, h2⟩ := hcoc i j l (conjVec x) hx hjl
      refine ⟨h1, ?_⟩
      change conjVec (φ j l (conjVec (conjVec (φ i j (conjVec x))))) = conjVec (φ i l (conjVec x))
      rw [lr5_conjVec_inv, h2],
    fun i j x hx y hy ⟨s, hsO, hsx, hsy⟩ => ?_⟩
  have h1 : ∀ m, conjVec (s m) ∈ O i j := hsO
  have h2 : Tendsto (fun m => conjVec (s m)) atTop (𝓝 (conjVec x)) :=
    (hc.continuousAt (x := x)).tendsto.comp hsx
  have h3 : Tendsto (fun m => φ i j (conjVec (s m))) atTop (𝓝 (conjVec y)) := by
    have h4 := (hc.continuousAt (x := y)).tendsto.comp hsy
    refine h4.congr fun m => ?_
    change conjVec (conjVec (φ i j (conjVec (s m)))) = φ i j (conjVec (s m))
    exact lr5_conjVec_inv _
  obtain ⟨hmem, heq⟩ := hhaus i j (conjVec x) hx (conjVec y) hy ⟨fun m => conjVec (s m), h1, h2, h3⟩
  refine ⟨hmem, ?_⟩
  change conjVec (φ i j (conjVec x)) = y
  rw [heq, lr5_conjVec_inv]

private lemma lr5_holoContact_conj {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {α : ι → (Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin n → ℂ) → ℂ}
    (hC : IsHoloContact U O φ α c) :
    IsHoloContact (fun i => conjVec ⁻¹' U i) (fun i j => conjVec ⁻¹' O i j)
      (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i y => conjCLM (α i (conjVec y)))
      (fun i j y => star (c i j (conjVec y))) := by
  obtain ⟨⟨hcdiff, hcdiag, hccoc⟩, hαdiff, hαnz, hnondeg, hpull⟩ := hC
  refine ⟨⟨fun i j => lr5_diffOn_conj_vec_C (hcdiff i j),
      fun i x hx => by dsimp only; rw [hcdiag i (conjVec x) hx, star_one],
      fun i j l x hx hjl => by
        change conjVec (conjVec (φ i j (conjVec x))) ∈ O j l at hjl
        rw [lr5_conjVec_inv] at hjl
        change star (c j l (conjVec (conjVec (φ i j (conjVec x))))) * star (c i j (conjVec x)) =
          star (c i l (conjVec x))
        rw [lr5_conjVec_inv, ← star_mul, mul_comm, hccoc i j l (conjVec x) hx hjl]⟩,
    fun i => lr5_diffOn_conj_vec_CLM (hαdiff i),
    fun i x hx hz => ?_,
    fun i x hx v hv hdv => ?_,
    fun i j x hx v => ?_⟩
  · apply hαnz i (conjVec x) hx
    apply ContinuousLinearMap.ext; intro w
    have h1 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ => L (conjVec w)) hz
    rw [lr5_conjCLM_apply, lr5_conjVec_inv] at h1
    simpa only [zero_apply, star_eq_zero] using h1
  · have hv' : α i (conjVec x) (conjVec v) = 0 := by
      rw [lr5_conjCLM_apply] at hv
      exact star_eq_zero.mp hv
    have hzero : conjVec v = 0 := by
      apply hnondeg i (conjVec x) hx (conjVec v) hv'
      intro w hw
      have hw' : conjCLM (α i (conjVec x)) (conjVec w) = 0 := by
        rw [lr5_conjCLM_apply, lr5_conjVec_inv, hw, star_zero]
      have hfd := hdv (conjVec w) hw'
      have hform : formDeriv (fun y => conjCLM (α i (conjVec y))) x v (conjVec w) =
          star (formDeriv (α i) (conjVec x) (conjVec v) w) := by
        unfold formDeriv
        have hf1 := lr5_fderiv_conj_vec_clm (α i) (conjVec x) v
        have hf2 := lr5_fderiv_conj_vec_clm (α i) (conjVec x) (conjVec w)
        rw [lr5_conjVec_inv] at hf1 hf2
        rw [hf1, hf2]
        change conjCLM (fderiv ℂ (α i) (conjVec x) (conjVec v)) (conjVec w) -
            conjCLM (fderiv ℂ (α i) (conjVec x) (conjVec (conjVec w))) v = _
        rw [lr5_conjCLM_apply, lr5_conjCLM_apply, lr5_conjVec_inv, star_sub]
      rw [hform] at hfd
      exact star_eq_zero.mp hfd
    have h1 := congrArg conjVec hzero
    simpa only [lr5_conjVec_inv, lr5_conjVec_zero] using h1
  · have hf := lr5_fderiv_conj_vec_vec (φ i j) (conjVec x) v
    rw [lr5_conjVec_inv] at hf
    change conjCLM (α j (conjVec (conjVec (φ i j (conjVec x)))))
        (fderiv ℂ (fun y => conjVec (φ i j (conjVec y))) x v) =
      star (c i j (conjVec x)) * conjCLM (α i (conjVec x)) v
    rw [lr5_conjVec_inv, hf, lr5_conjCLM_apply, lr5_conjVec_inv, lr5_conjCLM_apply,
      hpull i j (conjVec x) hx (conjVec v), star_mul, mul_comm]

private lemma lr5_skyKod_conj {ι : Type}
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
      fun x' => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma x') b a (conjAngular z)) j) := by
    funext x'; exact lr5_atlasCoord_conj _ j
  rw [hfun]
  have hf := lr5_fderiv_conj_mpt_vec
    (fun x' => atlasCoord φ (Q x' b a (conjAngular z)) j) (LorentzWavePair.sigma x) v
  rw [LorentzWavePair.sigma_sigma] at hf
  dsimp only
  rw [lr5_atlasCoord_conj, lr5_conjVec_inv, hf, lr5_conjCLM_apply, lr5_conjVec_inv]

private lemma lr5_skyLineSection_conj {ι : Type} {n : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {lam : ι → ι → (Fin n → ℂ) → ℂ} {σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)}
    {k l : ℤ} {s : Bool → Bool → ℂ × ℂ → ι → ℂ}
    (hs : IsSkyLineSection O φ lam σ k l s) :
    IsSkyLineSection (fun i j => conjVec ⁻¹' O i j) (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i j y => star (lam i j (conjVec y)))
      (fun a b z => conjAtlasPt (σ b a (conjAngular z))) l k
      (fun a b z i => star (s b a (conjAngular z) i)) := by
  obtain ⟨hdiff, htr, hz1, hz2⟩ := hs
  refine ⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi1 hi2 => ?_,
    fun a z i hz hi1 hi2 => ?_⟩
  · have hd := lr5_diffOn_conj_ang_C (hdiff b a i)
    have hset : conjAngular ⁻¹' {z | AtlasInChart O (σ b a z) i} =
        {z | AtlasInChart (fun p q => conjVec ⁻¹' O p q) (conjAtlasPt (σ b a (conjAngular z))) i} := by
      ext z; exact lr5_atlasInChart_conj.symm
    rwa [hset] at hd
  · dsimp only
    rw [lr5_atlasCoord_conj, lr5_conjVec_inv,
      htr b a (conjAngular z) i j (lr5_atlasInChart_conj.mp hi) (lr5_atlasInChart_conj.mp hj),
      star_mul, mul_comm]
  · have h1 := hz2 b (conjAngular z) i (star_ne_zero.mpr hz)
      (lr5_atlasInChart_conj.mp hi1) (by
        have h := lr5_atlasInChart_conj.mp hi2
        simpa only [conjAngular, star_inv₀] using h)
    have h2 := congrArg star h1
    simp only [conjAngular, star_mul, star_zpow₀, star_star, star_inv₀, mul_comm] at h2 ⊢
    exact h2
  · have h1 := hz1 a (conjAngular z) i (star_ne_zero.mpr hz)
      (lr5_atlasInChart_conj.mp hi1) (by
        have h := lr5_atlasInChart_conj.mp hi2
        simpa only [conjAngular, star_inv₀] using h)
    have h2 := congrArg star h1
    simp only [conjAngular, star_mul, star_zpow₀, star_star, star_inv₀, mul_comm] at h2 ⊢
    exact h2

private lemma lr5_skyVecSection_conj {ι : Type} {n r : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)}
    {k l : ℤ} {s : Bool → Bool → ℂ × ℂ → ι → (Fin r → ℂ)}
    (hs : IsSkyVecSection O φ G σ k l s) :
    IsSkyVecSection (fun i j => conjVec ⁻¹' O i j) (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i j y => conjMat (G i j (conjVec y)))
      (fun a b z => conjAtlasPt (σ b a (conjAngular z))) l k
      (fun a b z i => conjVec (s b a (conjAngular z) i)) := by
  obtain ⟨hdiff, htr, hz1, hz2⟩ := hs
  refine ⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi1 hi2 => ?_,
    fun a z i hz hi1 hi2 => ?_⟩
  · have hd := lr5_diffOn_conj_ang_vec (hdiff b a i)
    have hset : conjAngular ⁻¹' {z | AtlasInChart O (σ b a z) i} =
        {z | AtlasInChart (fun p q => conjVec ⁻¹' O p q) (conjAtlasPt (σ b a (conjAngular z))) i} := by
      ext z; exact lr5_atlasInChart_conj.symm
    rwa [hset] at hd
  · dsimp only
    rw [lr5_atlasCoord_conj, lr5_conjVec_inv,
      htr b a (conjAngular z) i j (lr5_atlasInChart_conj.mp hi) (lr5_atlasInChart_conj.mp hj),
      lr5_conjMat_mulVec]
  · have h1 := hz2 b (conjAngular z) i (star_ne_zero.mpr hz)
      (lr5_atlasInChart_conj.mp hi1) (by
        have h := lr5_atlasInChart_conj.mp hi2
        simpa only [conjAngular, star_inv₀] using h)
    have h2 := congrArg conjVec h1
    rw [lr5_conjVec_smul, star_zpow₀] at h2
    simp only [conjAngular, star_star, star_inv₀] at h2 ⊢
    exact h2
  · have h1 := hz1 a (conjAngular z) i (star_ne_zero.mpr hz)
      (lr5_atlasInChart_conj.mp hi1) (by
        have h := lr5_atlasInChart_conj.mp hi2
        simpa only [conjAngular, star_inv₀] using h)
    have h2 := congrArg conjVec h1
    rw [lr5_conjVec_smul, star_zpow₀] at h2
    simp only [conjAngular, star_star, star_inv₀] at h2 ⊢
    exact h2

private lemma lr5_skyAt_conj {ι : Type}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}
    (hSky : IsSkyAt O φ α c Q x) :
    IsSkyAt (fun i j => conjVec ⁻¹' O i j) (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i y => conjCLM (α i (conjVec y))) (fun i j y => star (c i j (conjVec y)))
      (fun x' a b z => conjAtlasPt (Q (LorentzWavePair.sigma x') b a (conjAngular z)))
      (LorentzWavePair.sigma x) := by
  obtain ⟨hcompat, ⟨hinjP, hinjD⟩, hleg, ⟨s₀, hs₀_sec, hs₀_nz⟩, hkodInj, hkodSurj, hsubm⟩ := hSky
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b z a' b' z' hp
    dsimp only
    rw [LorentzWavePair.sigma_sigma]
    exact lr5_atlasSame_conj.mpr (hcompat b a (conjAngular z) b' a' (conjAngular z')
      (lr5_p1p1Same_conjAngular hp))
  · intro a b z a' b' z' hs
    dsimp only at hs
    rw [LorentzWavePair.sigma_sigma] at hs
    have hp := hinjP b a (conjAngular z) b' a' (conjAngular z') (lr5_atlasSame_conj.mp hs)
    have hp' := lr5_p1p1Same_conjAngular hp
    simpa only [lr5_conjAngular_inv] using hp'
  · intro a b z j hj u v huv
    dsimp only at hj huv
    rw [LorentzWavePair.sigma_sigma] at hj
    have hfun : (fun z' => atlasCoord (fun i k y => conjVec (φ i k (conjVec y)))
        (conjAtlasPt (Q (LorentzWavePair.sigma (LorentzWavePair.sigma x)) b a (conjAngular z'))) j) =
        fun z' => conjVec (atlasCoord φ (Q x b a (conjAngular z')) j) := by
      funext z'; rw [LorentzWavePair.sigma_sigma, lr5_atlasCoord_conj]
    rw [hfun] at huv
    have h1 := lr5_fderiv_conj_ang_vec (fun z' => atlasCoord φ (Q x b a z') j) (conjAngular z) u
    have h2 := lr5_fderiv_conj_ang_vec (fun z' => atlasCoord φ (Q x b a z') j) (conjAngular z) v
    rw [lr5_conjAngular_inv] at h1 h2
    rw [h1, h2] at huv
    have h3 := congrArg conjVec huv
    simp only [lr5_conjVec_inv] at h3
    have h4 := hinjD b a (conjAngular z) j (lr5_atlasInChart_conj.mp hj) h3
    have h5 := congrArg conjAngular h4
    simpa only [lr5_conjAngular_inv] using h5
  · intro a b z j hj w
    dsimp only at hj ⊢
    rw [LorentzWavePair.sigma_sigma] at hj
    have hfun : (fun z' => atlasCoord (fun i k y => conjVec (φ i k (conjVec y)))
        (conjAtlasPt (Q (LorentzWavePair.sigma (LorentzWavePair.sigma x)) b a (conjAngular z'))) j) =
        fun z' => conjVec (atlasCoord φ (Q x b a (conjAngular z')) j) := by
      funext z'; rw [LorentzWavePair.sigma_sigma, lr5_atlasCoord_conj]
    rw [hfun]
    have hf := lr5_fderiv_conj_ang_vec (fun z' => atlasCoord φ (Q x b a z') j) (conjAngular z) w
    rw [lr5_conjAngular_inv] at hf
    rw [LorentzWavePair.sigma_sigma, lr5_atlasCoord_conj, lr5_conjVec_inv, hf,
      lr5_conjCLM_apply, lr5_conjVec_inv,
      hleg b a (conjAngular z) j (lr5_atlasInChart_conj.mp hj) (conjAngular w), star_zero]
  · refine ⟨fun a b z i => star (s₀ b a (conjAngular z) i), ?_, ?_⟩
    · have h := lr5_skyLineSection_conj hs₀_sec
      simpa only [LorentzWavePair.sigma_sigma] using h
    · intro a b z i hi
      dsimp only at hi ⊢
      rw [LorentzWavePair.sigma_sigma] at hi
      exact star_ne_zero.mpr (hs₀_nz b a (conjAngular z) i (lr5_atlasInChart_conj.mp hi))
  · intro v hv
    have hzero : LorentzWavePair.sigma v = 0 := by
      apply hkodInj (LorentzWavePair.sigma v)
      intro a b z j hj
      have h1 := hv b a (conjAngular z) j (by
        dsimp only
        rw [LorentzWavePair.sigma_sigma, lr5_conjAngular_inv]
        exact lr5_atlasInChart_conj.mpr hj)
      rw [lr5_skyKod_conj, LorentzWavePair.sigma_sigma, lr5_conjAngular_inv] at h1
      exact star_eq_zero.mp h1
    have h1 := congrArg LorentzWavePair.sigma hzero
    simpa only [LorentzWavePair.sigma_sigma, lr5_sigma_zero] using h1
  · intro s hs
    have hs_orig : IsSkyLineSection O φ c (Q x) 0 0 (fun a b z i => star (s b a (conjAngular z) i)) := by
      have h1 := lr5_skyLineSection_conj hs
      have hO : (fun i j => conjVec ⁻¹' (conjVec ⁻¹' O i j)) = O := by
        funext i j; exact (lr5_antiVec 5).preimage_preimage _
      have hφ : (fun i j y => conjVec (conjVec (φ i j (conjVec (conjVec y))))) = φ := by
        funext i j y; simp only [lr5_conjVec_inv]
      have hc : (fun i j y => star (star (c i j (conjVec (conjVec y))))) = c := by
        funext i j y; simp only [lr5_conjVec_inv, star_star]
      have hQ : (fun a b z => conjAtlasPt (conjAtlasPt (Q (LorentzWavePair.sigma (LorentzWavePair.sigma x)) a b (conjAngular (conjAngular z))))) = Q x := by
        funext a b z; simp only [lr5_conjAtlasPt_inv, LorentzWavePair.sigma_sigma, lr5_conjAngular_inv]
      simpa only [hO, hφ, hc, hQ] using h1
    obtain ⟨v, hv⟩ := hkodSurj _ hs_orig
    refine ⟨LorentzWavePair.sigma v, fun a b z j hj => ?_⟩
    dsimp only at hj ⊢
    rw [LorentzWavePair.sigma_sigma] at hj
    rw [lr5_skyKod_conj, LorentzWavePair.sigma_sigma, LorentzWavePair.sigma_sigma]
    have h1 := hv b a (conjAngular z) j (lr5_atlasInChart_conj.mp hj)
    have h2 := congrArg star h1
    simpa only [lr5_conjAngular_inv, star_star] using h2
  · intro a b z j hj y
    dsimp only at hj ⊢
    rw [LorentzWavePair.sigma_sigma] at hj
    obtain ⟨⟨w1, w2⟩, hw⟩ := hsubm b a (conjAngular z) j (lr5_atlasInChart_conj.mp hj) (conjVec y)
    refine ⟨(LorentzWavePair.sigma w1, conjAngular w2), ?_⟩
    have hfun : (fun p : MPt × (ℂ × ℂ) => atlasCoord (fun i k u => conjVec (φ i k (conjVec u)))
        (conjAtlasPt (Q (LorentzWavePair.sigma p.1) b a (conjAngular p.2))) j) =
        fun p => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma p.1) b a (conjAngular p.2)) j) := by
      funext p; exact lr5_atlasCoord_conj _ j
    rw [hfun]
    have hf := lr5_fderiv_conj_inc_vec
      (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 b a p.2) j)
      x (LorentzWavePair.sigma w1) (conjAngular z) (conjAngular w2)
    rw [lr5_conjAngular_inv, LorentzWavePair.sigma_sigma, lr5_conjAngular_inv] at hf
    rw [hf, hw, lr5_conjVec_inv]

private lemma lr5_skyIncidence_conj {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    (hInc : IsSkyIncidence U O φ α c Q) :
    IsSkyIncidence (fun i => conjVec ⁻¹' U i) (fun i j => conjVec ⁻¹' O i j)
      (fun i j y => conjVec (φ i j (conjVec y)))
      (fun i y => conjCLM (α i (conjVec y))) (fun i j y => star (c i j (conjVec y)))
      (fun x a b z => conjAtlasPt (Q (LorentzWavePair.sigma x) b a (conjAngular z))) := by
  obtain ⟨hAt, hCt, ⟨W, hW, hHol⟩, hSky⟩ := hInc
  have hT0 := lr5_tendsto_sigma_zero
  refine ⟨lr5_holoAtlas_conj hAt, lr5_holoContact_conj hCt, ?_, ?_⟩
  · refine ⟨LorentzWavePair.sigma ⁻¹' W, hT0.eventually hW, fun a b ⟨x, z⟩ hp => ?_⟩
    obtain ⟨j, hj1, hj2⟩ := hHol b a (LorentzWavePair.sigma x, conjAngular z) ⟨hp.1, mem_univ _⟩
    refine ⟨j, ?_, ?_⟩
    · have hT := lr5_tendsto_inc (LorentzWavePair.sigma x) (conjAngular z)
      rw [LorentzWavePair.sigma_sigma, lr5_conjAngular_inv] at hT
      filter_upwards [hT.eventually hj1] with q hq
      exact lr5_atlasInChart_conj.mpr hq
    · have hd := lr5_diffAt_conj_inc_vec hj2
      rw [LorentzWavePair.sigma_sigma, lr5_conjAngular_inv] at hd
      have hfun : (fun q : MPt × (ℂ × ℂ) => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma q.1) b a (conjAngular q.2)) j)) =
          fun q => atlasCoord (fun i k u => conjVec (φ i k (conjVec u)))
            (conjAtlasPt (Q (LorentzWavePair.sigma q.1) b a (conjAngular q.2))) j := by
        funext q; exact (lr5_atlasCoord_conj _ j).symm
      rwa [hfun] at hd
  · filter_upwards [hT0.eventually hSky] with x hx
    have h := lr5_skyAt_conj hx
    rwa [LorentzWavePair.sigma_sigma] at h

private lemma lr5_linearIndependent_conj {ι : Type} [Fintype ι] {r : ℕ}
    {v : ι → Fin r → ℂ} (hLI : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun k => conjVec (v k)) := by
  rw [Fintype.linearIndependent_iff] at hLI ⊢
  intro c hc
  have h1 := congrArg conjVec hc
  rw [lr5_conjVec_sum, lr5_conjVec_zero] at h1
  have h2 : ∑ k : ι, star (c k) • v k = 0 := by
    convert h1 using 2 with k
    rw [lr5_conjVec_smul, lr5_conjVec_inv]
  intro k
  exact star_eq_zero.mp (hLI (fun j => star (c j)) h2 k)

private def lr5_conjE {ι : Type}
    (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)) :
    MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
  fun x k a b z i => conjVec (E (LorentzWavePair.sigma x) k b a (conjAngular z) i)

private def lr5_conjA (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) :
    MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
  fun x l k => lr5_conjMPtCLM (A (LorentzWavePair.sigma x) l k)

private def lr5_conjVecMPt (ξ : MPt → (Fin 6 → ℂ)) : MPt → (Fin 6 → ℂ) :=
  fun x => conjVec (ξ (LorentzWavePair.sigma x))

private def lr5_conjMatMPt (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) : MPt → Matrix (Fin 6) (Fin 6) ℂ :=
  fun x => conjMat (Hm (LorentzWavePair.sigma x))

private lemma lr5_rayTheta_conj (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ξ : MPt → (Fin 6 → ℂ)) (x v : MPt) :
    rayTheta (lr5_conjA A) (lr5_conjVecMPt ξ) x v =
      conjVec (rayTheta A ξ (LorentzWavePair.sigma x) (LorentzWavePair.sigma v)) := by
  funext l
  unfold rayTheta lr5_conjA lr5_conjVecMPt
  have hf := lr5_fderiv_conj_mpt_vec ξ (LorentzWavePair.sigma x) v
  rw [LorentzWavePair.sigma_sigma] at hf
  rw [hf]
  change star (fderiv ℂ ξ (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) l) +
      ∑ k : Fin 6, star (A (LorentzWavePair.sigma x) l k (LorentzWavePair.sigma v)) *
        star (ξ (LorentzWavePair.sigma x) k) =
    star (fderiv ℂ ξ (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) l +
      ∑ k : Fin 6, A (LorentzWavePair.sigma x) l k (LorentzWavePair.sigma v) *
        ξ (LorentzWavePair.sigma x) k)
  rw [star_add, star_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [star_mul, mul_comm]

private lemma lr5_rayCurv_conj (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (x v w : MPt) :
    rayCurv (lr5_conjA A) x v w =
      conjMat (rayCurv A (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) (LorentzWavePair.sigma w)) := by
  ext l k
  unfold rayCurv lr5_conjA conjMat
  simp only [Matrix.of_apply]
  have hf1 := lr5_fderiv_conj_mpt_clm (fun y => A y l k) (LorentzWavePair.sigma x) v
  have hf2 := lr5_fderiv_conj_mpt_clm (fun y => A y l k) (LorentzWavePair.sigma x) w
  rw [LorentzWavePair.sigma_sigma] at hf1 hf2
  rw [hf1, hf2]
  change star (fderiv ℂ (fun y => A y l k) (LorentzWavePair.sigma x) (LorentzWavePair.sigma v)
        (LorentzWavePair.sigma w)) -
      star (fderiv ℂ (fun y => A y l k) (LorentzWavePair.sigma x) (LorentzWavePair.sigma w)
        (LorentzWavePair.sigma v)) +
      ∑ m : Fin 6,
        (star (A (LorentzWavePair.sigma x) l m (LorentzWavePair.sigma v)) *
          star (A (LorentzWavePair.sigma x) m k (LorentzWavePair.sigma w)) -
         star (A (LorentzWavePair.sigma x) l m (LorentzWavePair.sigma w)) *
          star (A (LorentzWavePair.sigma x) m k (LorentzWavePair.sigma v))) =
    star (fderiv ℂ (fun y => A y l k) (LorentzWavePair.sigma x) (LorentzWavePair.sigma v)
        (LorentzWavePair.sigma w) -
      fderiv ℂ (fun y => A y l k) (LorentzWavePair.sigma x) (LorentzWavePair.sigma w)
        (LorentzWavePair.sigma v) +
      ∑ m : Fin 6,
        (A (LorentzWavePair.sigma x) l m (LorentzWavePair.sigma v) *
          A (LorentzWavePair.sigma x) m k (LorentzWavePair.sigma w) -
         A (LorentzWavePair.sigma x) l m (LorentzWavePair.sigma w) *
          A (LorentzWavePair.sigma x) m k (LorentzWavePair.sigma v)))
  rw [star_add, star_sub, star_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [star_sub, star_mul, star_mul, mul_comm (star (A _ m k _)), mul_comm (star (A _ m k _))]

private lemma lr5_rayProj_conj (Λ : ℂ) (Hm : Matrix (Fin 6) (Fin 6) ℂ) (ιI ξ u : Fin 6 → ℂ) :
    rayProj (star Λ) (conjMat Hm) (conjVec ιI) (conjVec ξ) (conjVec u) =
      conjVec (rayProj Λ Hm ιI ξ u) := by
  unfold rayProj
  rw [lr5_bundleForm_conj, lr5_bundleForm_conj, lr5_conjVec_sub, lr5_conjVec_sub,
    lr5_conjVec_smul, lr5_conjVec_smul]
  have h3 : star (Λ / 3) = star Λ / 3 := by
    rw [star_div₀]; simp
  rw [star_add, star_mul, h3, mul_comm (star (bundleForm Hm ξ u))]

private lemma lr5_sigma_single (a : Index) :
    LorentzWavePair.sigma (Pi.single a (1 : ℂ)) = Pi.single a.swap (1 : ℂ) := by
  funext b
  change star ((Pi.single a (1 : ℂ) : MPt) b.swap) = (Pi.single a.swap (1 : ℂ) : MPt) b
  by_cases h : b = a.swap
  · subst h; simp
  · have h' : b.swap ≠ a := fun heq => h (by rw [← heq, Prod.swap_swap])
    simp [h, h']

private lemma lr5_rayMetric_conj (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) :
    rayMetric (lr5_conjA A) (lr5_conjVecMPt ξ) (lr5_conjMatMPt Hm) =
      conjMetric (rayMetric A ξ Hm) := by
  funext x
  ext a b
  unfold rayMetric conjMetric LorentzWavePair.sigmaMatrix lr5_conjMatMPt
  simp only [Matrix.of_apply, lr5_rayTheta_conj, lr5_sigma_single, lr5_bundleForm_conj]
  rfl

private lemma lr5_sigmaMatrix_metric :
    LorentzWavePair.sigmaMatrix FixedTangent.metric = FixedTangent.metric := by
  ext a b
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [LorentzWavePair.sigmaMatrix, FixedTangent.metric, epsilonLower]

private lemma lr5_rayKodModel_conj (lam π : Fin 2 → ℂ) (v : MPt) :
    star (rayKodModel lam π (LorentzWavePair.sigma v)) =
      rayKodModel (conjVec π) (conjVec lam) v := by
  unfold rayKodModel
  rw [star_sum]
  let e : Index ≃ Index := Equiv.prodComm (Fin 2) (Fin 2)
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro p _
  rw [star_sum, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro q _
  have hm : star (FixedTangent.metric (e p) (e q)) = FixedTangent.metric p q :=
    congrFun (congrFun lr5_sigmaMatrix_metric p) q
  have hv : star (LorentzWavePair.sigma v (e p)) = v p := by
    change star (star (v (e p).swap)) = v p
    rw [star_star]
    rfl
  change star (FixedTangent.metric (e p) (e q) * (lam (e q).1 * π (e q).2) *
      LorentzWavePair.sigma v (e p)) =
    FixedTangent.metric p q * (star (π q.1) * star (lam q.2)) * v p
  rw [star_mul, star_mul, star_mul, hm, hv]
  change v p * (star (π q.1) * star (lam q.2) * FixedTangent.metric p q) = _
  ring

private lemma lr5_rayFrameAt_conj {ι : Type}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    {A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)}
    {ιI ξ : MPt → (Fin 6 → ℂ)} {Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ} {x : MPt}
    (hFr : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) :
    IsRayFrameAt (fun i j => conjVec ⁻¹' O i j) (fun i j y => conjVec (φ i j (conjVec y)))
      (fun x' a b z => conjAtlasPt (Q (LorentzWavePair.sigma x') b a (conjAngular z)))
      (fun i j y => conjMat (G i j (conjVec y)))
      (fun i y => conjMat (H i (conjVec y)))
      (fun i y => conjVec (I i (conjVec y)))
      (fun i y => conjVec (Y i (conjVec y)))
      (fun i y => conjVec (T i (conjVec y)))
      (lr5_conjE E) (lr5_conjA A) (lr5_conjVecMPt ιI) (lr5_conjVecMPt ξ) (lr5_conjMatMPt Hm)
      (LorentzWavePair.sigma x) := by
  obtain ⟨hsec, hξd, hAd, hpt⟩ := hFr
  refine ⟨fun k => ?_, ?_, fun l k => ?_, fun a b z i hi => ?_⟩
  · have h := lr5_skyVecSection_conj (hsec k)
    have hfun : (fun a b z i => conjVec (E x k b a (conjAngular z) i)) =
        fun a b z i => lr5_conjE E (LorentzWavePair.sigma x) k a b z i := by
      funext a b z i; simp only [lr5_conjE, LorentzWavePair.sigma_sigma]
    have hQ : (fun a b z => conjAtlasPt (Q x b a (conjAngular z))) =
        fun a b z => conjAtlasPt (Q (LorentzWavePair.sigma (LorentzWavePair.sigma x)) b a (conjAngular z)) := by
      funext a b z; rw [LorentzWavePair.sigma_sigma]
    rwa [hfun, hQ] at h
  · exact lr5_diffAt_conj_mpt_vec hξd
  · exact lr5_diffAt_conj_mpt_clm (hAd l k)
  · dsimp only at hi
    rw [LorentzWavePair.sigma_sigma] at hi
    obtain ⟨hLI, hEd, hI, ⟨t, hX⟩, hHm, hDq⟩ := hpt b a (conjAngular z) i (lr5_atlasInChart_conj.mp hi)
    refine ⟨?_, fun k => ?_, ?_, ⟨star t, ?_⟩, fun k l => ?_, fun v w hker k => ?_⟩
    · simpa only [lr5_conjE, LorentzWavePair.sigma_sigma] using lr5_linearIndependent_conj hLI
    · have hd := lr5_diffAt_conj_inc_vec (hEd k)
      rw [lr5_conjAngular_inv] at hd
      exact hd
    · dsimp only
      rw [LorentzWavePair.sigma_sigma, lr5_atlasCoord_conj, lr5_conjVec_inv, hI, lr5_conjVec_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [lr5_conjVecMPt, lr5_conjE, LorentzWavePair.sigma_sigma, lr5_conjVec_smul, conjVec]
    · dsimp only
      rw [LorentzWavePair.sigma_sigma, lr5_atlasCoord_conj, lr5_conjVec_inv]
      have h1 := congrArg conjVec hX
      rw [lr5_conjVec_sum, lr5_conjVec_add, lr5_conjVec_smul] at h1
      convert h1 using 1
      apply Finset.sum_congr rfl; intro k _
      simp only [lr5_conjVecMPt, lr5_conjE, LorentzWavePair.sigma_sigma, lr5_conjVec_smul, conjVec]
    · dsimp only
      simp only [lr5_conjMatMPt, lr5_conjE, LorentzWavePair.sigma_sigma, lr5_atlasCoord_conj,
        lr5_conjVec_inv, lr5_bundleForm_conj]
      exact congrArg star (hHm k l)
    · have hfunQ : (fun y : MPt × (ℂ × ℂ) => atlasCoord (fun p q u => conjVec (φ p q (conjVec u)))
          (conjAtlasPt (Q (LorentzWavePair.sigma y.1) b a (conjAngular y.2))) i) =
          fun y => conjVec (atlasCoord φ (Q (LorentzWavePair.sigma y.1) b a (conjAngular y.2)) i) := by
        funext y; exact lr5_atlasCoord_conj _ i
      rw [hfunQ] at hker
      have hfQ := lr5_fderiv_conj_inc_vec
        (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) i) x v (conjAngular z) w
      rw [lr5_conjAngular_inv] at hfQ
      rw [hfQ] at hker
      have hker' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) i)
          (x, conjAngular z) (LorentzWavePair.sigma v, conjAngular w) = 0 := by
        have h1 := congrArg conjVec hker
        simpa only [lr5_conjVec_inv, lr5_conjVec_zero] using h1
      have hfE := lr5_fderiv_conj_inc_vec
        (fun y : MPt × (ℂ × ℂ) => E y.1 k b a y.2 i) x v (conjAngular z) w
      rw [lr5_conjAngular_inv] at hfE
      change fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
          conjVec (E (LorentzWavePair.sigma y.1) k b a (conjAngular y.2) i))
          (LorentzWavePair.sigma x, z) (v, w) = _
      rw [hfE, hDq (LorentzWavePair.sigma v) (conjAngular w) hker' k, lr5_conjVec_sum]
      apply Finset.sum_congr rfl; intro l _
      simp only [lr5_conjA, lr5_conjE, lr5_conjMPtCLM, AntiIso.conjOp_apply,
        LorentzWavePair.sigma_sigma, lr5_conjVec_smul]
      rfl

private lemma lr5_regularNormalAt_conj {Λ : ℂ}
    {A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)}
    {ιI ξ : MPt → (Fin 6 → ℂ)} {Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ} {x : MPt}
    (hRN : IsRegularNormalAt Λ A ιI ξ Hm x) :
    IsRegularNormalAt (star Λ) (lr5_conjA A) (lr5_conjVecMPt ιI) (lr5_conjVecMPt ξ)
      (lr5_conjMatMPt Hm) (LorentzWavePair.sigma x) := by
  obtain ⟨hinj, horth, hcurvX, hric⟩ := hRN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [lr5_rayTheta_conj, lr5_rayTheta_conj, LorentzWavePair.sigma_sigma] at huv
    have h1 := congrArg conjVec huv
    simp only [lr5_conjVec_inv] at h1
    have h2 := hinj h1
    have h3 := congrArg LorentzWavePair.sigma h2
    simpa only [LorentzWavePair.sigma_sigma] using h3
  · intro v
    simp only [lr5_rayTheta_conj, lr5_conjMatMPt, lr5_conjVecMPt, LorentzWavePair.sigma_sigma,
      lr5_bundleForm_conj]
    exact ⟨by rw [(horth (LorentzWavePair.sigma v)).1, star_zero],
      by rw [(horth (LorentzWavePair.sigma v)).2, star_zero]⟩
  · intro v w
    simp only [lr5_rayCurv_conj, lr5_conjVecMPt, LorentzWavePair.sigma_sigma, lr5_conjMat_mulVec,
      hcurvX (LorentzWavePair.sigma v) (LorentzWavePair.sigma w), lr5_conjVec_zero]
  · intro w u
    obtain ⟨M, hM, htr⟩ := hric (LorentzWavePair.sigma w) (LorentzWavePair.sigma u)
    refine ⟨LorentzWavePair.sigmaMatrix M, fun v => ?_, ?_⟩
    · have hmv : LorentzWavePair.sigma ((LorentzWavePair.sigmaMatrix M).mulVec v) =
          M.mulVec (LorentzWavePair.sigma v) := by
        funext a
        change star (∑ b : Index, star (M a.swap.swap b.swap) * v b) =
          ∑ b : Index, M a b * star (v b.swap)
        rw [Prod.swap_swap, star_sum]
        let e : Index ≃ Index := Equiv.prodComm (Fin 2) (Fin 2)
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl; intro b _
        rw [star_mul, star_star, mul_comm]
        rfl
      rw [lr5_rayTheta_conj, lr5_rayTheta_conj, lr5_rayCurv_conj,
        LorentzWavePair.sigma_sigma, hmv, hM (LorentzWavePair.sigma v),
        lr5_conjMat_mulVec]
      simp only [lr5_conjMatMPt, lr5_conjVecMPt, LorentzWavePair.sigma_sigma, lr5_rayProj_conj]
    · unfold Matrix.trace Matrix.diag LorentzWavePair.sigmaMatrix
      change ∑ a : Index, star (M a.swap a.swap) = 0
      let e : Index ≃ Index := Equiv.prodComm (Fin 2) (Fin 2)
      rw [← Equiv.sum_comp e]
      have hsum : (∑ a : Index, star (M (e a).swap (e a).swap)) = star (M.trace) := by
        unfold Matrix.trace Matrix.diag
        rw [star_sum]
        apply Finset.sum_congr rfl; intro a _; simp [e]
      rw [hsum, htr, star_zero]

private lemma lr5_rayObject_conj {Λ : ℂ} {ι : Type} {S : RayTuple ι}
    (hS : IsRayObjectT Λ S) : IsRayObjectT (star Λ) (conjRayTuple S) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨⟨hInc, hG, hH, hI, hAff, hII, hFib, ⟨E₀, hE₀sec, hE₀LI⟩, hTw⟩,
    ⟨E, A, ιI, ξ, Hm, hFrRN, hM0⟩, hRul1, hRul2⟩ := hS
  have hT0 := lr5_tendsto_sigma_zero
  refine ⟨⟨lr5_skyIncidence_conj hInc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨lr5_conjE E, lr5_conjA A, lr5_conjVecMPt ιI, lr5_conjVecMPt ξ, lr5_conjMatMPt Hm, ?_, ?_⟩,
    ?_, ?_⟩
  · obtain ⟨hGdiff, hGid, hGcoc⟩ := hG
    refine ⟨fun i j a b => lr5_diffOn_conj_vec_C (hGdiff i j a b),
      fun i x hx => by dsimp only; rw [hGid i (conjVec x) hx, lr5_conjMat_one],
      fun i j l x hx hjl => by
        change conjVec (conjVec (φ i j (conjVec x))) ∈ O j l at hjl
        rw [lr5_conjVec_inv] at hjl
        change conjMat (G j l (conjVec (conjVec (φ i j (conjVec x))))) * conjMat (G i j (conjVec x)) =
          conjMat (G i l (conjVec x))
        rw [lr5_conjVec_inv, ← lr5_conjMat_mul, hGcoc i j l (conjVec x) hx hjl]⟩
  · obtain ⟨hHdiff, hHsym, hHcomp⟩ := hH
    refine ⟨fun i a b => lr5_diffOn_conj_vec_C (hHdiff i a b),
      fun i x hx => ⟨by dsimp only; rw [lr5_conjMat_transpose, (hHsym i (conjVec x) hx).1],
        by dsimp only; rw [lr5_conjMat_det]; exact star_ne_zero.mpr (hHsym i (conjVec x) hx).2⟩,
      fun i j x hx => by
        change (conjMat (G i j (conjVec x))).transpose *
            conjMat (H j (conjVec (conjVec (φ i j (conjVec x))))) * conjMat (G i j (conjVec x)) =
          conjMat (H i (conjVec x))
        rw [lr5_conjVec_inv, lr5_conjMat_transpose, ← lr5_conjMat_mul, ← lr5_conjMat_mul,
          hHcomp i j (conjVec x) hx]⟩
  · obtain ⟨hIdiff, hItr⟩ := hI
    refine ⟨fun i => lr5_diffOn_conj_vec_vec (hIdiff i),
      fun i j x hx hxi hxj => by
        change conjVec (conjVec (φ i j (conjVec x))) ∈ U j at hxj
        rw [lr5_conjVec_inv] at hxj
        change conjVec (I j (conjVec (conjVec (φ i j (conjVec x))))) =
          (conjMat (G i j (conjVec x))).mulVec (conjVec (I i (conjVec x)))
        rw [lr5_conjVec_inv, lr5_conjMat_mulVec, hItr i j (conjVec x) hx hxi hxj]⟩
  · obtain ⟨hYTdiff, hTnz, hYTtr⟩ := hAff
    refine ⟨fun i => ⟨lr5_diffOn_conj_vec_vec (hYTdiff i).1,
        lr5_diffOn_conj_vec_vec (hYTdiff i).2⟩,
      fun i x hx hz => hTnz i (conjVec x) hx (by
        have h := congrArg conjVec hz; simpa only [lr5_conjVec_inv, lr5_conjVec_zero] using h),
      fun i j x hx => ?_⟩
    obtain ⟨a, d, hd, hTt, hYt⟩ := hYTtr i j (conjVec x) hx
    refine ⟨star a, star d, star_ne_zero.mpr hd, ?_, ?_⟩
    · change (conjMat (G i j (conjVec x))).mulVec (conjVec (T i (conjVec x))) =
        star d • conjVec (T j (conjVec (conjVec (φ i j (conjVec x)))))
      rw [lr5_conjVec_inv, lr5_conjMat_mulVec, hTt, lr5_conjVec_smul]
    · change (conjMat (G i j (conjVec x))).mulVec (conjVec (Y i (conjVec x))) =
        conjVec (Y j (conjVec (conjVec (φ i j (conjVec x))))) +
          star a • conjVec (T j (conjVec (conjVec (φ i j (conjVec x)))))
      rw [lr5_conjVec_inv, lr5_conjMat_mulVec, hYt, lr5_conjVec_add, lr5_conjVec_smul]
  · intro i y hy
    dsimp only
    rw [lr5_bundleForm_conj, hII i (conjVec y) hy, star_div₀, star_neg]
    simp
  · intro i y hy
    dsimp only
    obtain ⟨h1, h2, h3, h4, h5⟩ := hFib i (conjVec y) hy
    simp only [lr5_bundleForm_conj, h1, h2, h3, h4, h5, star_zero, star_one, and_self]
  · refine ⟨fun k a b z i => conjVec (E₀ k b a (conjAngular z) i),
      fun k => by
        have h := lr5_skyVecSection_conj (hE₀sec k)
        simpa only [lr5_sigma_zero] using h,
      fun a b z i hi => by
        dsimp only at hi ⊢
        rw [lr5_sigma_zero] at hi
        exact lr5_linearIndependent_conj (hE₀LI b a (conjAngular z) i (lr5_atlasInChart_conj.mp hi))⟩
  · filter_upwards [hT0.eventually hTw] with x ⟨t, htsec, htnz, htT⟩
    refine ⟨fun a b z i => conjVec (t b a (conjAngular z) i),
      lr5_skyVecSection_conj htsec,
      fun a b z i hi hz => htnz b a (conjAngular z) i (lr5_atlasInChart_conj.mp hi) (by
        have h := congrArg conjVec hz; simpa only [lr5_conjVec_inv, lr5_conjVec_zero] using h),
      fun a b z i hi => ?_⟩
    obtain ⟨u, hu⟩ := htT b a (conjAngular z) i (lr5_atlasInChart_conj.mp hi)
    refine ⟨star u, ?_⟩
    dsimp only
    rw [hu, lr5_conjVec_smul, lr5_atlasCoord_conj, lr5_conjVec_inv]
  · filter_upwards [hT0.eventually hFrRN] with x ⟨hFr, hRN⟩
    have h1 := lr5_rayFrameAt_conj hFr
    have h2 := lr5_regularNormalAt_conj hRN
    rw [LorentzWavePair.sigma_sigma] at h1 h2
    exact ⟨h1, h2⟩
  · rw [lr5_rayMetric_conj]
    change LorentzWavePair.sigmaMatrix (rayMetric A ξ Hm (LorentzWavePair.sigma 0)) = _
    rw [lr5_sigma_zero, hM0]
    exact lr5_sigmaMatrix_metric
  · intro b z₂
    obtain ⟨lam, hlam, h⟩ := hRul2 b (star z₂)
    refine ⟨conjVec lam, fun hz => hlam (by
      have h1 := congrArg conjVec hz; simpa only [lr5_conjVec_inv, lr5_conjVec_zero] using h1),
      fun a z₁ j hj => ?_⟩
    dsimp only at hj
    rw [lr5_sigma_zero] at hj
    obtain ⟨π, hπ⟩ := h a (star z₁) j (lr5_atlasInChart_conj.mp hj)
    refine ⟨conjVec π, fun v => ?_⟩
    rw [lr5_skyKod_conj, lr5_sigma_zero]
    change star (skyKod φ α Q 0 (LorentzWavePair.sigma v) b a (star z₂, star z₁) j) = _
    rw [hπ (LorentzWavePair.sigma v), lr5_rayKodModel_conj]
  · intro a z₁
    obtain ⟨π, hπ, h⟩ := hRul1 a (star z₁)
    refine ⟨conjVec π, fun hz => hπ (by
      have h1 := congrArg conjVec hz; simpa only [lr5_conjVec_inv, lr5_conjVec_zero] using h1),
      fun b z₂ j hj => ?_⟩
    dsimp only at hj
    rw [lr5_sigma_zero] at hj
    obtain ⟨lam, hlam⟩ := h b (star z₂) j (lr5_atlasInChart_conj.mp hj)
    refine ⟨conjVec lam, fun v => ?_⟩
    rw [lr5_skyKod_conj, lr5_sigma_zero]
    change star (skyKod φ α Q 0 (LorentzWavePair.sigma v) b a (star z₂, star z₁) j) = _
    rw [hlam (LorentzWavePair.sigma v), lr5_rayKodModel_conj]

private lemma lr5_rayRecovers_conj {ι : Type} {S : RayTuple ι} {g : MetricField}
    (hRec : RayRecoversT S g) : RayRecoversT (conjRayTuple S) (conjMetric g) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨E, A, ιI, ξ, Hm, hFr, hg⟩ := hRec
  have hT0 := lr5_tendsto_sigma_zero
  refine ⟨lr5_conjE E, lr5_conjA A, lr5_conjVecMPt ιI, lr5_conjVecMPt ξ, lr5_conjMatMPt Hm, ?_, ?_⟩
  · filter_upwards [hT0.eventually hFr] with x hx
    have h := lr5_rayFrameAt_conj hx
    rwa [LorentzWavePair.sigma_sigma] at h
  · rw [lr5_rayMetric_conj]
    filter_upwards [hT0.eventually hg] with x hx
    exact congrArg LorentzWavePair.sigmaMatrix hx

private lemma lr5_rayComparison_conj (hOsg : T_holo_osgood) {ι κ : Type}
    {S₁ : RayTuple ι} {S₂ : RayTuple κ} {h : RayHom ι κ}
    (hCmp : IsRayComparisonT S₁ S₂ h) :
    IsRayComparisonT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  obtain ⟨hψana, hψ0, hψd, hVnb, hV'nb, hfmap, hf'map, hmf, hmf', hcont, hsky, hBdiff, hBtr, hBfib⟩ := hCmp
  have hT0 := lr5_tendsto_sigma_zero
  have hc5 : Continuous (conjVec (N := 5)) := (lr5_antiVec 5).continuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := lr5_analyticAt_conj_MPt hOsg hψana
    rwa [lr5_sigma_zero] at h1
  · change LorentzWavePair.sigma (ψ (LorentzWavePair.sigma 0)) = 0
    rw [lr5_sigma_zero, hψ0, lr5_sigma_zero]
  · have h1 := lr5_hasFDerivAt_conj_mpt hψd
    rw [lr5_sigma_zero] at h1
    have hid : AntiIso.conjOp lr5_antiMPt lr5_antiMPt (ContinuousLinearMap.id ℂ MPt) =
        ContinuousLinearMap.id ℂ MPt := by
      apply ContinuousLinearMap.ext; intro v
      change LorentzWavePair.sigma (LorentzWavePair.sigma v) = v
      exact LorentzWavePair.sigma_sigma v
    rwa [hid] at h1
  · refine ⟨fun i => ⟨(hVnb.1 i).1.preimage hc5, fun y hy => (hVnb.1 i).2 hy⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    dsimp only
    rw [lr5_sigma_zero]
    exact lr5_atlasIn_conj.mpr (hVnb.2 _ ⟨b, a, conjAngular z, rfl⟩)
  · refine ⟨fun j => ⟨(hV'nb.1 j).1.preimage hc5, fun y hy => (hV'nb.1 j).2 hy⟩, ?_⟩
    rintro q ⟨a, b, z, rfl⟩
    dsimp only
    rw [lr5_sigma_zero]
    exact lr5_atlasIn_conj.mpr (hV'nb.2 _ ⟨b, a, conjAngular z, rfl⟩)
  · refine ⟨fun p q hp hq hsame => ?_, fun p hp => ?_⟩
    · have hs : AtlasSame O₁ φ₁ (conjAtlasPt p) (conjAtlasPt q) := by
        have h1 : AtlasSame (fun i k => conjVec ⁻¹' O₁ i k) (fun i k y => conjVec (φ₁ i k (conjVec y)))
            (conjAtlasPt (conjAtlasPt p)) (conjAtlasPt (conjAtlasPt q)) := by
          simpa only [lr5_conjAtlasPt_inv] using hsame
        exact lr5_atlasSame_conj.mp h1
      exact lr5_atlasSame_conj.mpr (hfmap.1 (conjAtlasPt p) (conjAtlasPt q) hp hq hs)
    · obtain ⟨j, hj1, hj2⟩ := hfmap.2 (conjAtlasPt p) hp
      refine ⟨j, ?_, ?_⟩
      · have hT := lr5_tendsto_conjVec (conjVec p.2)
        rw [lr5_conjVec_inv] at hT
        filter_upwards [hT.eventually hj1] with y hy
        exact lr5_atlasInChart_conj.mpr hy
      · have hd := lr5_diffAt_conj_vec_vec hj2
        dsimp only [conjAtlasPt] at hd
        rw [lr5_conjVec_inv] at hd
        have hfun : (fun y => conjVec (atlasCoord φ₂ (f (p.1, conjVec y)) j)) =
            fun y => atlasCoord (fun i k u => conjVec (φ₂ i k (conjVec u)))
              (conjAtlasPt (f (conjAtlasPt (p.1, y)))) j := by
          funext y; exact (lr5_atlasCoord_conj _ j).symm
        rwa [hfun] at hd
  · refine ⟨fun p q hp hq hsame => ?_, fun p hp => ?_⟩
    · have hs : AtlasSame O₂ φ₂ (conjAtlasPt p) (conjAtlasPt q) := by
        have h1 : AtlasSame (fun i k => conjVec ⁻¹' O₂ i k) (fun i k y => conjVec (φ₂ i k (conjVec y)))
            (conjAtlasPt (conjAtlasPt p)) (conjAtlasPt (conjAtlasPt q)) := by
          simpa only [lr5_conjAtlasPt_inv] using hsame
        exact lr5_atlasSame_conj.mp h1
      exact lr5_atlasSame_conj.mpr (hf'map.1 (conjAtlasPt p) (conjAtlasPt q) hp hq hs)
    · obtain ⟨j, hj1, hj2⟩ := hf'map.2 (conjAtlasPt p) hp
      refine ⟨j, ?_, ?_⟩
      · have hT := lr5_tendsto_conjVec (conjVec p.2)
        rw [lr5_conjVec_inv] at hT
        filter_upwards [hT.eventually hj1] with y hy
        exact lr5_atlasInChart_conj.mpr hy
      · have hd := lr5_diffAt_conj_vec_vec hj2
        dsimp only [conjAtlasPt] at hd
        rw [lr5_conjVec_inv] at hd
        have hfun : (fun y => conjVec (atlasCoord φ₁ (f' (p.1, conjVec y)) j)) =
            fun y => atlasCoord (fun i k u => conjVec (φ₁ i k (conjVec u)))
              (conjAtlasPt (f' (conjAtlasPt (p.1, y)))) j := by
          funext y; exact (lr5_atlasCoord_conj _ j).symm
        rwa [hfun] at hd
  · intro p q hpq
    have h1 := lr5_atlasMapsTo_conj.mp (by simpa only [lr5_conjAtlasPt_inv] using hpq :
      AtlasMapsTo _ _ _ _ _ _ (conjAtlasPt (conjAtlasPt p)) (conjAtlasPt (conjAtlasPt q)))
    have h2 := lr5_atlasMapsTo_conj.mpr (hmf _ _ h1)
    simpa only [lr5_conjAtlasPt_inv] using h2
  · intro p q hqp
    have h1 := lr5_atlasMapsTo_conj.mp (by simpa only [lr5_conjAtlasPt_inv] using hqp :
      AtlasMapsTo _ _ _ _ _ _ (conjAtlasPt (conjAtlasPt q)) (conjAtlasPt (conjAtlasPt p)))
    have h2 := lr5_atlasMapsTo_conj.mpr (hmf' _ _ h1)
    simpa only [lr5_conjAtlasPt_inv] using h2
  · intro i y j hy hj
    have hj' : AtlasInChart O₂ (f (i, conjVec y)) j := lr5_atlasInChart_conj.mp hj
    obtain ⟨μ, hμ, hα⟩ := hcont i (conjVec y) j hy hj'
    refine ⟨star μ, star_ne_zero.mpr hμ, fun w => ?_⟩
    dsimp only
    have hfun : (fun y' => atlasCoord (fun p q u => conjVec (φ₂ p q (conjVec u)))
        (conjAtlasPt (f (conjAtlasPt (i, y')))) j) =
        fun y' => conjVec (atlasCoord φ₂ (f (i, conjVec y')) j) := by
      funext y'; exact lr5_atlasCoord_conj_pair f i y' j
    rw [hfun]
    have hf := lr5_fderiv_conj_vec_vec (fun y' => atlasCoord φ₂ (f (i, y')) j) (conjVec y) w
    rw [lr5_conjVec_inv] at hf
    rw [lr5_atlasCoord_conj_pair, lr5_conjVec_inv, hf, lr5_conjCLM_apply, lr5_conjVec_inv,
      hα (conjVec w), star_mul, mul_comm, lr5_conjCLM_apply]
  · filter_upwards [hT0.eventually hsky] with x ⟨r₁, r₂, hr⟩
    refine ⟨fun a w => ((r₂ a (star w)).1, star (r₂ a (star w)).2),
      fun b w => ((r₁ b (star w)).1, star (r₁ b (star w)).2), fun a b z => ?_⟩
    have h1 := lr5_atlasMapsTo_conj.mpr (hr b a (conjAngular z))
    simpa only [conjBaseMap, LorentzWavePair.sigma_sigma, conjAngular, star_star] using h1
  · intro i j a b
    have hd := lr5_diffOn_conj_vec_C (hBdiff i j a b)
    have hset : conjVec ⁻¹' {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) j} =
        {y | y ∈ conjAtlasSets V i ∧
          AtlasInChart (fun p q => conjVec ⁻¹' O₂ p q) (conjAtlasPt (f (conjAtlasPt (i, y)))) j} := by
      ext y; exact and_congr Iff.rfl lr5_atlasInChart_conj.symm
    rwa [hset] at hd
  · intro i i₂ j j₂ y y₂ hy hy₂ hsame hij hi₂j₂
    dsimp only
    have hs : AtlasSame O₁ φ₁ (i, conjVec y) (i₂, conjVec y₂) := by
      have h1 : AtlasSame (fun p q => conjVec ⁻¹' O₁ p q) (fun p q u => conjVec (φ₁ p q (conjVec u)))
          (conjAtlasPt (i, conjVec y)) (conjAtlasPt (i₂, conjVec y₂)) := by
        simpa only [conjAtlasPt, lr5_conjVec_inv] using hsame
      exact lr5_atlasSame_conj.mp h1
    have h1 := hBtr i i₂ j j₂ (conjVec y) (conjVec y₂) hy hy₂ hs
      (lr5_atlasInChart_conj.mp hij) (lr5_atlasInChart_conj.mp hi₂j₂)
    rw [lr5_atlasCoord_conj_pair, lr5_conjVec_inv, ← lr5_conjMat_mul, ← lr5_conjMat_mul, h1]
  · intro i j y hy hij
    obtain ⟨h1, h2, h3, ⟨e, he, h4⟩, ⟨t, h5⟩⟩ := hBfib i j (conjVec y) hy (lr5_atlasInChart_conj.mp hij)
    refine ⟨?_, ?_, ?_, ⟨star e, star_ne_zero.mpr he, ?_⟩, ⟨star t, ?_⟩⟩
    · dsimp only
      rw [lr5_atlasCoord_conj_pair, lr5_conjVec_inv, lr5_conjMat_transpose,
        ← lr5_conjMat_mul, ← lr5_conjMat_mul, h1]
    · dsimp only
      rw [lr5_conjMat_det]; exact star_ne_zero.mpr h2
    · dsimp only
      rw [lr5_atlasCoord_conj_pair, lr5_conjVec_inv, lr5_conjMat_mulVec, h3]
    · dsimp only
      rw [lr5_atlasCoord_conj_pair, lr5_conjVec_inv, lr5_conjMat_mulVec, h4, lr5_conjVec_smul]
    · dsimp only
      rw [lr5_atlasCoord_conj_pair, lr5_conjVec_inv, lr5_conjMat_mulVec, h5, lr5_conjVec_add,
        lr5_conjVec_smul]

private lemma lr5_rayComparisonGermEq_conj {ι κ : Type}
    {S₁ : RayTuple ι} {S₂ : RayTuple κ} {h₁ h₂ : RayHom ι κ}
    (hEq : RayComparisonGermEqT S₁ S₂ h₁ h₂) :
    RayComparisonGermEqT (conjRayTuple S₁) (conjRayTuple S₂) (conjRayHom h₁) (conjRayHom h₂) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h₁ with ⟨ψ₁, V₁, V₁', f₁, f₁', B₁⟩
  rcases h₂ with ⟨ψ₂, V₂, V₂', f₂, f₂', B₂⟩
  obtain ⟨hψ, W, hWnb, hWin, hWmap, hWB⟩ := hEq
  have hT0 := lr5_tendsto_sigma_zero
  have hc5 : Continuous (conjVec (N := 5)) := (lr5_antiVec 5).continuous
  refine ⟨?_, conjAtlasSets W, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hT0.eventually hψ] with x hx
    exact congrArg LorentzWavePair.sigma hx
  · refine ⟨fun i => ⟨(hWnb.1 i).1.preimage hc5, fun y hy => (hWnb.1 i).2 hy⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    dsimp only
    rw [lr5_sigma_zero]
    exact lr5_atlasIn_conj.mpr (hWnb.2 _ ⟨b, a, conjAngular z, rfl⟩)
  · intro p hp
    have hp' : AtlasIn O₁ φ₁ W (conjAtlasPt p) := by
      have h1 : AtlasIn (fun i k => conjVec ⁻¹' O₁ i k) (fun i k y => conjVec (φ₁ i k (conjVec y)))
          (conjAtlasSets W) (conjAtlasPt (conjAtlasPt p)) := by
        rwa [lr5_conjAtlasPt_inv]
      exact lr5_atlasIn_conj.mp h1
    have ⟨h1, h2⟩ := hWin (conjAtlasPt p) hp'
    exact ⟨by simpa only [lr5_conjAtlasPt_inv] using lr5_atlasIn_conj.mpr h1,
      by simpa only [lr5_conjAtlasPt_inv] using lr5_atlasIn_conj.mpr h2⟩
  · intro p q hp
    have hp' : AtlasIn O₁ φ₁ W (conjAtlasPt p) := by
      have h1 : AtlasIn (fun i k => conjVec ⁻¹' O₁ i k) (fun i k y => conjVec (φ₁ i k (conjVec y)))
          (conjAtlasSets W) (conjAtlasPt (conjAtlasPt p)) := by
        rwa [lr5_conjAtlasPt_inv]
      exact lr5_atlasIn_conj.mp h1
    have hiff := hWmap (conjAtlasPt p) (conjAtlasPt q) hp'
    calc
      AtlasMapsTo _ _ _ _ (conjAtlasSets V₁) (fun r => conjAtlasPt (f₁ (conjAtlasPt r))) p q
        ↔ AtlasMapsTo O₁ φ₁ O₂ φ₂ V₁ f₁ (conjAtlasPt p) (conjAtlasPt q) := by
          simpa only [lr5_conjAtlasPt_inv] using (lr5_atlasMapsTo_conj (p := conjAtlasPt p) (q := conjAtlasPt q))
      _ ↔ AtlasMapsTo O₁ φ₁ O₂ φ₂ V₂ f₂ (conjAtlasPt p) (conjAtlasPt q) := hiff
      _ ↔ AtlasMapsTo _ _ _ _ (conjAtlasSets V₂) (fun r => conjAtlasPt (f₂ (conjAtlasPt r))) p q := by
          simpa only [lr5_conjAtlasPt_inv] using (lr5_atlasMapsTo_conj (p := conjAtlasPt p) (q := conjAtlasPt q)).symm
  · intro i i₂ j y y₂ hy hy₂ hW_in hsame hij
    dsimp only
    have hW' : AtlasIn O₁ φ₁ W (i, conjVec y) := by
      have h1 : AtlasIn (fun p q => conjVec ⁻¹' O₁ p q) (fun p q u => conjVec (φ₁ p q (conjVec u)))
          (conjAtlasSets W) (conjAtlasPt (i, conjVec y)) := by
        simpa only [conjAtlasPt, lr5_conjVec_inv] using hW_in
      exact lr5_atlasIn_conj.mp h1
    have hs' : AtlasSame O₁ φ₁ (i, conjVec y) (i₂, conjVec y₂) := by
      have h1 : AtlasSame (fun p q => conjVec ⁻¹' O₁ p q) (fun p q u => conjVec (φ₁ p q (conjVec u)))
          (conjAtlasPt (i, conjVec y)) (conjAtlasPt (i₂, conjVec y₂)) := by
        simpa only [conjAtlasPt, lr5_conjVec_inv] using hsame
      exact lr5_atlasSame_conj.mp h1
    rw [← lr5_conjMat_mul, hWB i i₂ j (conjVec y) (conjVec y₂) hy hy₂ hW' hs'
      (lr5_atlasInChart_conj.mp hij)]

private lemma lr5_contactDualTranslation_conj {ι : Type} {S : RayTuple ι}
    {V : ι → Set (Fin 5 → ℂ)} {Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    (hCal : IsContactDualTranslation S V Tcal) :
    IsContactDualTranslation (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨hVnb, ⟨r, hrdiff, hrspec⟩, hpair⟩ := hCal
  have hT0 := lr5_tendsto_sigma_zero
  have hc5 : Continuous (conjVec (N := 5)) := (lr5_antiVec 5).continuous
  refine ⟨⟨fun i => ⟨(hVnb.1 i).1.preimage hc5, fun y hy => (hVnb.1 i).2 hy⟩, ?_⟩,
    ⟨fun i y => star (r i (conjVec y)),
      fun i => lr5_diffOn_conj_vec_C (hrdiff i),
      fun i y hy => ⟨star_ne_zero.mpr (hrspec i (conjVec y) hy).1, by
        change conjVec (Tcal i (conjVec y)) = star (r i (conjVec y)) • conjVec (T i (conjVec y))
        rw [(hrspec i (conjVec y) hy).2, lr5_conjVec_smul]⟩⟩, ?_⟩
  · rintro p ⟨a, b, z, rfl⟩
    dsimp only
    rw [lr5_sigma_zero]
    exact lr5_atlasIn_conj.mpr (hVnb.2 _ ⟨b, a, conjAngular z, rfl⟩)
  · intro E A ιI ξ Hm hFr
    have hFr_orig : ∀ᶠ x in 𝓝 (0 : MPt),
        IsRayFrameAt O φ Q G H I Y T
          (lr5_conjE E) (lr5_conjA A) (lr5_conjVecMPt ιI) (lr5_conjVecMPt ξ) (lr5_conjMatMPt Hm) x := by
      filter_upwards [hT0.eventually hFr] with x hx
      have h1 := lr5_rayFrameAt_conj hx
      have hO : (fun i j => conjVec ⁻¹' (conjVec ⁻¹' O i j)) = O := by
        funext i j; exact (lr5_antiVec 5).preimage_preimage _
      have hφ : (fun i j y => conjVec (conjVec (φ i j (conjVec (conjVec y))))) = φ := by
        funext i j y; simp only [lr5_conjVec_inv]
      have hQ : (fun x' a b z => conjAtlasPt (conjAtlasPt (Q x' a b (conjAngular (conjAngular z))))) = Q := by
        funext x' a b z; simp only [lr5_conjAtlasPt_inv, lr5_conjAngular_inv]
      have hG : (fun i j y => conjMat (conjMat (G i j (conjVec (conjVec y))))) = G := by
        funext i j y; simp only [lr5_conjVec_inv, lr5_conjMat_inv]
      have hH : (fun i y => conjMat (conjMat (H i (conjVec (conjVec y))))) = H := by
        funext i y; simp only [lr5_conjVec_inv, lr5_conjMat_inv]
      have hI : (fun i y => conjVec (conjVec (I i (conjVec (conjVec y))))) = I := by
        funext i y; simp only [lr5_conjVec_inv]
      have hY : (fun i y => conjVec (conjVec (Y i (conjVec (conjVec y))))) = Y := by
        funext i y; simp only [lr5_conjVec_inv]
      have hT : (fun i y => conjVec (conjVec (T i (conjVec (conjVec y))))) = T := by
        funext i y; simp only [lr5_conjVec_inv]
      simpa only [hO, hφ, hQ, hG, hH, hI, hY, hT, LorentzWavePair.sigma_sigma] using h1
    filter_upwards [hT0.eventually (hpair _ _ _ _ _ hFr_orig)] with x hx a b z i hi hVi v
    have h1 := hx b a (conjAngular z) i (lr5_atlasInChart_conj.mp hi) (by
      simpa only [lr5_atlasCoord_conj, conjAtlasSets, mem_preimage, lr5_conjVec_inv] using hVi)
      (LorentzWavePair.sigma v)
    rw [lr5_skyKod_conj, ← h1, lr5_atlasCoord_conj, lr5_conjVec_inv]
    change bundleForm (conjMat (H i (atlasCoord φ (Q (LorentzWavePair.sigma x) b a (conjAngular z)) i)))
        (conjVec (Tcal i (conjVec (conjVec (atlasCoord φ (Q (LorentzWavePair.sigma x) b a (conjAngular z)) i)))))
        (∑ k, rayTheta A ξ x v k • E x k a b z i) = _
    rw [lr5_conjVec_inv]
    have hsum : (∑ k, rayTheta A ξ x v k • E x k a b z i) =
        conjVec (∑ k, rayTheta (lr5_conjA A) (lr5_conjVecMPt ξ) (LorentzWavePair.sigma x)
          (LorentzWavePair.sigma v) k • lr5_conjE E (LorentzWavePair.sigma x) k b a (conjAngular z) i) := by
      rw [lr5_conjVec_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [lr5_rayTheta_conj, LorentzWavePair.sigma_sigma, LorentzWavePair.sigma_sigma]
      simp only [lr5_conjE, LorentzWavePair.sigma_sigma, lr5_conjAngular_inv, lr5_conjVec_smul,
        lr5_conjVec_inv, conjVec, star_star]
    rw [hsum, lr5_bundleForm_conj]

private lemma lr5_calibratedChartTransition_conj (hOsg : T_holo_osgood) {ι : Type}
    {S : RayTuple ι} {V : ι → Set (Fin 5 → ℂ)} {Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {i i' : ι} {Φ : P81SourceComparison}
    (hTr : IsCalibratedChartTransition S V Tcal i i' Φ) :
    IsCalibratedChartTransition (conjRayTuple S) (conjAtlasSets V) (conjVecField Tcal)
      i i' (conjP81Comparison Φ) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨hCA, hAna, hpt⟩ := hTr
  refine ⟨lr5_conjP81Comparison_isContactAffine hOsg Φ (α i) (α i') hCA, ?_, ?_⟩
  · intro p hp
    have h1 := lr5_analyticAt_conj_Aff hOsg (hAna (conjAffinePt p) hp)
    have hinv : conjAffinePt (conjAffinePt p) = p := lr5_antiAff.inv_self p
    have hfun : (fun q => conjAffinePt (Φ.affine (conjAffinePt q))) = (conjP81Comparison Φ).affine := by
      funext q; exact (lr5_conjP81Comparison_affine Φ q).symm
    rw [hinv, hfun] at h1
    exact h1
  · intro y hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpt (conjVec y) hy
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
    · change conjVec (conjVec (Φ.ray (conjVec y))) ∈ V i'
      rw [lr5_conjVec_inv]; exact h3
    · change conjVec (Φ.ray (conjVec y)) = conjVec (φ i i' (conjVec y))
      rw [h4]
    · change star (Φ.unit (conjVec y)) = star (c i i' (conjVec y))
      rw [h5]
    · change (conjMat (G i i' (conjVec y))).mulVec (conjVec (Tcal i (conjVec y))) =
        (star (Φ.unit (conjVec y)))⁻¹ • conjVec (Tcal i' (conjVec (conjVec (Φ.ray (conjVec y)))))
      rw [lr5_conjVec_inv, lr5_conjMat_mulVec, h6, lr5_conjVec_smul, star_inv₀]
    · change (conjMat (G i i' (conjVec y))).mulVec (conjVec (Y i (conjVec y))) =
        conjVec (Y i' (conjVec (conjVec (Φ.ray (conjVec y))))) +
          star (Φ.shift (conjVec y)) • conjVec (Tcal i' (conjVec (conjVec (Φ.ray (conjVec y)))))
      rw [lr5_conjVec_inv, lr5_conjMat_mulVec, h7, lr5_conjVec_add, lr5_conjVec_smul]

private lemma lr5_prop81ChartComparison_conj (hOsg : T_holo_osgood) {ι κ : Type}
    {S₁ : RayTuple ι} {S₂ : RayTuple κ}
    {V₁ : ι → Set (Fin 5 → ℂ)} {Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V₂ : κ → Set (Fin 5 → ℂ)} {Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {h : RayHom ι κ} {i : ι} {j : κ} {A : P81SourceComparison}
    (hP : IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A) :
    IsProp81ChartComparison (conjRayTuple S₁) (conjRayTuple S₂)
      (conjAtlasSets V₁) (conjVecField Tcal₁) (conjAtlasSets V₂) (conjVecField Tcal₂)
      (conjRayHom h) i j (conjP81Comparison A) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  obtain ⟨hCA, hAna, hpt, hinc⟩ := hP
  have hT0 := lr5_tendsto_sigma_zero
  refine ⟨lr5_conjP81Comparison_isContactAffine hOsg A (α₁ i) (α₂ j) hCA, ?_, ?_, ?_⟩
  · intro p hp
    have h1 := lr5_analyticAt_conj_Aff hOsg (hAna (conjAffinePt p) hp)
    have hinv : conjAffinePt (conjAffinePt p) = p := lr5_antiAff.inv_self p
    have hfun : (fun q => conjAffinePt (A.affine (conjAffinePt q))) = (conjP81Comparison A).affine := by
      funext q; exact (lr5_conjP81Comparison_affine A q).symm
    rw [hinv, hfun] at h1
    exact h1
  · intro y hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hpt (conjVec y) hy
    refine ⟨h1, h2, lr5_atlasInChart_conj.mpr h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      change conjVec (A.ray (conjVec y)) = _
      rw [lr5_atlasCoord_conj_pair, h4]
    · change conjVec (conjVec (A.ray (conjVec y))) ∈ V' j
      rw [lr5_conjVec_inv]; exact h5
    · change conjVec (conjVec (A.ray (conjVec y))) ∈ V₂ j
      rw [lr5_conjVec_inv]; exact h6
    · change (conjMat (B i j (conjVec y))).mulVec (conjVec (I₁ i (conjVec y))) =
        conjVec (I₂ j (conjVec (conjVec (A.ray (conjVec y)))))
      rw [lr5_conjVec_inv, lr5_conjMat_mulVec, h7]
    · change bundleForm (conjMat (H₁ i (conjVec y))) (conjVec (I₁ i (conjVec y))) (conjVec (I₁ i (conjVec y))) =
        bundleForm (conjMat (H₂ j (conjVec (conjVec (A.ray (conjVec y))))))
          (conjVec (I₂ j (conjVec (conjVec (A.ray (conjVec y))))))
          (conjVec (I₂ j (conjVec (conjVec (A.ray (conjVec y))))))
      rw [lr5_conjVec_inv, lr5_bundleForm_conj, lr5_bundleForm_conj, h8]
    · change (conjMat (B i j (conjVec y))).mulVec (conjVec (Tcal₁ i (conjVec y))) =
        (star (A.unit (conjVec y)))⁻¹ • conjVec (Tcal₂ j (conjVec (conjVec (A.ray (conjVec y)))))
      rw [lr5_conjVec_inv, lr5_conjMat_mulVec, h9, lr5_conjVec_smul, star_inv₀]
    · change (conjMat (B i j (conjVec y))).mulVec (conjVec (Y₁ i (conjVec y))) =
        conjVec (Y₂ j (conjVec (conjVec (A.ray (conjVec y))))) +
          star (A.shift (conjVec y)) • conjVec (Tcal₂ j (conjVec (conjVec (A.ray (conjVec y)))))
      rw [lr5_conjVec_inv, lr5_conjMat_mulVec, h10, lr5_conjVec_add, lr5_conjVec_smul]
  · intro E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂
    have hFr₁_orig : ∀ᶠ x in 𝓝 (0 : MPt),
        IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁
          (lr5_conjE E₁) (lr5_conjA A₁) (lr5_conjVecMPt ιI₁) (lr5_conjVecMPt ξ₁) (lr5_conjMatMPt Hm₁) x := by
      filter_upwards [hT0.eventually hFr₁] with x hx
      have h1 := lr5_rayFrameAt_conj hx
      have hO : (fun p q => conjVec ⁻¹' (conjVec ⁻¹' O₁ p q)) = O₁ := by
        funext p q; exact (lr5_antiVec 5).preimage_preimage _
      have hφ : (fun p q u => conjVec (conjVec (φ₁ p q (conjVec (conjVec u))))) = φ₁ := by
        funext p q u; simp only [lr5_conjVec_inv]
      have hQ : (fun x' a b z => conjAtlasPt (conjAtlasPt (Q₁ x' a b (conjAngular (conjAngular z))))) = Q₁ := by
        funext x' a b z; simp only [lr5_conjAtlasPt_inv, lr5_conjAngular_inv]
      have hG : (fun p q u => conjMat (conjMat (G₁ p q (conjVec (conjVec u))))) = G₁ := by
        funext p q u; simp only [lr5_conjVec_inv, lr5_conjMat_inv]
      have hH : (fun p u => conjMat (conjMat (H₁ p (conjVec (conjVec u))))) = H₁ := by
        funext p u; simp only [lr5_conjVec_inv, lr5_conjMat_inv]
      have hI : (fun p u => conjVec (conjVec (I₁ p (conjVec (conjVec u))))) = I₁ := by
        funext p u; simp only [lr5_conjVec_inv]
      have hY : (fun p u => conjVec (conjVec (Y₁ p (conjVec (conjVec u))))) = Y₁ := by
        funext p u; simp only [lr5_conjVec_inv]
      have hT : (fun p u => conjVec (conjVec (T₁ p (conjVec (conjVec u))))) = T₁ := by
        funext p u; simp only [lr5_conjVec_inv]
      simpa only [hO, hφ, hQ, hG, hH, hI, hY, hT, LorentzWavePair.sigma_sigma] using h1
    have hFr₂_orig : ∀ᶠ x in 𝓝 (0 : MPt),
        IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂
          (lr5_conjE E₂) (lr5_conjA A₂) (lr5_conjVecMPt ιI₂) (lr5_conjVecMPt ξ₂) (lr5_conjMatMPt Hm₂) x := by
      filter_upwards [hT0.eventually hFr₂] with x hx
      have h1 := lr5_rayFrameAt_conj hx
      have hO : (fun p q => conjVec ⁻¹' (conjVec ⁻¹' O₂ p q)) = O₂ := by
        funext p q; exact (lr5_antiVec 5).preimage_preimage _
      have hφ : (fun p q u => conjVec (conjVec (φ₂ p q (conjVec (conjVec u))))) = φ₂ := by
        funext p q u; simp only [lr5_conjVec_inv]
      have hQ : (fun x' a b z => conjAtlasPt (conjAtlasPt (Q₂ x' a b (conjAngular (conjAngular z))))) = Q₂ := by
        funext x' a b z; simp only [lr5_conjAtlasPt_inv, lr5_conjAngular_inv]
      have hG : (fun p q u => conjMat (conjMat (G₂ p q (conjVec (conjVec u))))) = G₂ := by
        funext p q u; simp only [lr5_conjVec_inv, lr5_conjMat_inv]
      have hH : (fun p u => conjMat (conjMat (H₂ p (conjVec (conjVec u))))) = H₂ := by
        funext p u; simp only [lr5_conjVec_inv, lr5_conjMat_inv]
      have hI : (fun p u => conjVec (conjVec (I₂ p (conjVec (conjVec u))))) = I₂ := by
        funext p u; simp only [lr5_conjVec_inv]
      have hY : (fun p u => conjVec (conjVec (Y₂ p (conjVec (conjVec u))))) = Y₂ := by
        funext p u; simp only [lr5_conjVec_inv]
      have hT : (fun p u => conjVec (conjVec (T₂ p (conjVec (conjVec u))))) = T₂ := by
        funext p u; simp only [lr5_conjVec_inv]
      simpa only [hO, hφ, hQ, hG, hH, hI, hY, hT, LorentzWavePair.sigma_sigma] using h1
    filter_upwards [hT0.eventually (hinc _ _ _ _ _ _ _ _ _ _ hFr₁_orig hFr₂_orig)] with x hx a b z hi hy
    have hy' : atlasCoord φ₁ (Q₁ (LorentzWavePair.sigma x) b a (conjAngular z)) i ∈ A.ray.source := by
      simpa only [lr5_atlasCoord_conj, conjP81Comparison, conjP81Ray, mem_preimage,
        lr5_conjVec_inv] using hy
    obtain ⟨a', b', z', hs1, hs2, haff⟩ :=
      hx b a (conjAngular z) (lr5_atlasInChart_conj.mp hi) hy'
    refine ⟨b', a', conjAngular z', ?_, ?_, ?_⟩
    · rw [lr5_atlasCoord_conj]
      change AtlasSame _ _ (conjAtlasPt (f (i, conjVec (conjVec (atlasCoord φ₁ _ i)))))
        (conjAtlasPt (Q₂ (LorentzWavePair.sigma (LorentzWavePair.sigma (ψ (LorentzWavePair.sigma x))))
          a' b' (conjAngular (conjAngular z'))))
      rw [lr5_conjVec_inv, LorentzWavePair.sigma_sigma, lr5_conjAngular_inv]
      exact lr5_atlasSame_conj.mpr hs1
    · change AtlasInChart _ (conjAtlasPt (Q₂ (LorentzWavePair.sigma (LorentzWavePair.sigma (ψ (LorentzWavePair.sigma x))))
        a' b' (conjAngular (conjAngular z')))) j
      rw [LorentzWavePair.sigma_sigma, lr5_conjAngular_inv]
      exact lr5_atlasInChart_conj.mpr hs2
    · intro τ₁ τ₂ hτ₁ hτ₂
      have hτ₁' : (∑ k, lr5_conjVecMPt ξ₁ (LorentzWavePair.sigma x) k •
            lr5_conjE E₁ (LorentzWavePair.sigma x) k b a (conjAngular z) i) =
          Y₁ i (atlasCoord φ₁ (Q₁ (LorentzWavePair.sigma x) b a (conjAngular z)) i) +
            star τ₁ • Tcal₁ i (atlasCoord φ₁ (Q₁ (LorentzWavePair.sigma x) b a (conjAngular z)) i) := by
        have hc := congrArg conjVec hτ₁
        dsimp only [conjVecField] at hc
        rw [lr5_atlasCoord_conj, lr5_conjVec_sum, lr5_conjVec_add, lr5_conjVec_smul] at hc
        simp only [lr5_conjVec_inv] at hc
        convert hc using 1
        apply Finset.sum_congr rfl; intro k _
        simp only [lr5_conjVecMPt, lr5_conjE, LorentzWavePair.sigma_sigma, lr5_conjAngular_inv,
          conjVec, lr5_conjVec_smul]
      have hτ₂' : (∑ k, lr5_conjVecMPt ξ₂ (ψ (LorentzWavePair.sigma x)) k •
            lr5_conjE E₂ (ψ (LorentzWavePair.sigma x)) k a' b' z' j) =
          Y₂ j (A.ray (atlasCoord φ₁ (Q₁ (LorentzWavePair.sigma x) b a (conjAngular z)) i)) +
            star τ₂ • Tcal₂ j (A.ray (atlasCoord φ₁ (Q₁ (LorentzWavePair.sigma x) b a (conjAngular z)) i)) := by
        have hc := congrArg conjVec hτ₂
        rw [lr5_atlasCoord_conj] at hc
        change conjVec (∑ k, ξ₂ (LorentzWavePair.sigma (ψ (LorentzWavePair.sigma x))) k •
            E₂ (LorentzWavePair.sigma (ψ (LorentzWavePair.sigma x))) k b' a' (conjAngular z') j) =
          conjVec (conjVec (Y₂ j (conjVec (conjVec (A.ray (conjVec (conjVec (atlasCoord φ₁ _ i))))))) +
            τ₂ • conjVec (Tcal₂ j (conjVec (conjVec (A.ray (conjVec (conjVec (atlasCoord φ₁ _ i)))))))) at hc
        rw [lr5_conjVec_sum, lr5_conjVec_add, lr5_conjVec_smul] at hc
        simp only [lr5_conjVec_inv] at hc
        convert hc using 1
        apply Finset.sum_congr rfl; intro k _
        simp only [lr5_conjVecMPt, lr5_conjE, conjVec, lr5_conjVec_smul]
      have hres := haff (star τ₁) (star τ₂) hτ₁' hτ₂'
      rw [lr5_conjP81Comparison_affine, lr5_atlasCoord_conj]
      change conjAffinePt (A.affine (conjVec (conjVec (atlasCoord φ₁ _ i)), star τ₁)) =
        (conjVec (A.ray (conjVec (conjVec (atlasCoord φ₁ _ i)))), τ₂)
      rw [lr5_conjVec_inv, hres]
      simp only [conjAffinePt, star_star]

private lemma lr5_sqrt_conj (hOsg : T_holo_osgood) (A : P81SourceComparison)
    (y₀ : P81RayChart) (r : P81RayChart → ℂ) (r₀ : ℂ)
    (hr : AnalyticAt ℂ r y₀) (hr0 : r y₀ = r₀)
    (hsq : ∀ᶠ z in 𝓝 y₀, r z ≠ 0 ∧ r z ^ 2 = A.unit z) :
    let rc : P81RayChart → ℂ := fun z => star (r (conjVec z))
    AnalyticAt ℂ rc (conjVec y₀) ∧ rc (conjVec y₀) = star r₀ ∧
    (∀ᶠ z in 𝓝 (conjVec y₀), rc z ≠ 0 ∧ rc z ^ 2 = (conjP81Comparison A).unit z) := by
  intro rc
  refine ⟨lr5_analyticAt_conj_C_vec hOsg hr, ?_, ?_⟩
  · change star (r (conjVec (conjVec y₀))) = star r₀
    rw [lr5_conjVec_inv, hr0]
  · filter_upwards [(lr5_tendsto_conjVec y₀).eventually hsq] with z hz
    refine ⟨star_ne_zero.mpr hz.1, ?_⟩
    change star (r (conjVec z)) ^ 2 = star (A.unit (conjVec z))
    rw [← star_pow, hz.2]

/-! ### Main Theorem Assembly -/

theorem S_8_4_ray_reality_functor_v1_v1
    (hOsg : T_holo_osgood) :
    T_8_4_ray_reality_functor_v1 := by
  refine ⟨⟨fun _ S => lr5_conjRayTuple_inv S,
      fun _ _ h => lr5_conjRayHom_inv h,
      lr5_conjP81Comparison_inv,
      lr5_conjP81Comparison_affine,
      lr5_conjP81Comparison_comp,
      lr5_conjP81Comparison_inverse,
      lr5_conjP81Comparison_identity,
      lr5_conjP81Comparison_isContactAffine hOsg,
      lr5_conjP81_overlapSquare⟩,
    ⟨fun _ _ _ hS => lr5_rayObject_conj hS,
      fun _ _ _ hg => lr5_rayRecovers_conj hg,
      fun _ _ _ _ _ hh => lr5_rayComparison_conj hOsg hh,
      fun _ _ _ _ _ _ hEq => lr5_rayComparisonGermEq_conj hEq,
      fun _ _ _ _ hCal => lr5_contactDualTranslation_conj hCal,
      fun _ _ _ _ _ _ _ hTr => lr5_calibratedChartTransition_conj hOsg hTr,
      fun _ _ _ _ _ _ _ _ _ _ _ _ hP => lr5_prop81ChartComparison_conj hOsg hP,
      fun A y₀ r r₀ hr hr0 hsq => lr5_sqrt_conj hOsg A y₀ r r₀ hr hr0 hsq⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
