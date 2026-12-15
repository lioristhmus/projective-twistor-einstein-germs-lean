module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_sky_edge_tangent_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology

private theorem axis_form (q : G1Q) (t : ℂ) :
    h4ReferenceSkyPhaseV1 q t = (![0,q 0,q 1], ![t,0,0]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · change t * 0 = 0; exact mul_zero _
    · change t * 0 = 0; exact mul_zero _

private theorem axis_angle (q : G1Q) (t : ℂ) : h3BaseQ (h4ReferenceSkyPhaseV1 q t) = q := by
  funext i
  fin_cases i <;> rfl

private theorem axis_normal (q : G1Q) {t : ℂ} (ht : t ≠ 0) :
    h4ReferenceSkyPhaseV1 q t ∈ h3Lambda0Set := by
  rw [axis_form]
  exact ⟨rfl,rfl,rfl,ht⟩

private theorem axis_q_add (q : G1Q) (j : Fin 2) (s : ℂ) :
    h4ReferenceSkyPhaseV1 q 1 + s • (Pi.single j.succ 1,(0 : F1Coord)) =
      h4ReferenceSkyPhaseV1 (q + s • Pi.single j 1) 1 := by
  simp only [axis_form]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases j <;> fin_cases i <;> simp [Matrix.vecHead,Matrix.vecTail]
  · fin_cases i <;> simp

private theorem axis_t_add (q : G1Q) (s : ℂ) :
    h4ReferenceSkyPhaseV1 q 1 + s • ((0 : F1Coord),Pi.single 0 1) =
      h4ReferenceSkyPhaseV1 q (1+s) := by
  simp only [axis_form]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp
  · fin_cases i <;> simp [Matrix.vecHead,Matrix.vecTail]

private theorem axis_analytic (q : G1Q) : AnalyticAt ℂ (fun x : G1Q => h4ReferenceSkyPhaseV1 x 1) q := by
  let L : G1Q →L[ℂ] F1Coord := ContinuousLinearMap.pi (fun i : Fin 3 =>
    Fin.cases 0 (fun j : Fin 2 => ContinuousLinearMap.proj (R := ℂ) j) i)
  have he : (fun x : G1Q => h4ReferenceSkyPhaseV1 x 1) = fun x => (L x, (![1,0,0] : F1Coord)) := by
    funext x
    rw [axis_form]
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  rw [he]
  exact (L.analyticAt q).prod analyticAt_const

private theorem axis_scaled {W : Set F1PhasePt} (hW : f1IsConic W)
    {q : G1Q} {t : ℂ} (hq : h4ReferenceSkyPhaseV1 q 1 ∈ W) (ht : t ≠ 0) :
    h4ReferenceSkyPhaseV1 q t ∈ W := by
  have hs := hW _ hq t ht
  have hEq : h4ReferenceSkyPhaseV1 q t =
      ((h4ReferenceSkyPhaseV1 q 1).1,t • (h4ReferenceSkyPhaseV1 q 1).2) := by
    simp only [axis_form]
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp
  rwa [hEq]

private theorem line_derive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {x : E} (hF : DifferentiableAt ℂ F x) (v : E) :
    HasDerivAt (fun s : ℂ => F (x + s • v)) (fderiv ℂ F x v) 0 := by
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • v) := by
    simpa only [zero_smul,add_zero] using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hl

private theorem axis_read_derivatives {V : Set G1Q} (hV : IsOpen V) {q : G1Q} (hq : q ∈ V)
    {F : F1PhasePt → ℂ} {f c : G1Q → ℂ}
    (hF : DifferentiableAt ℂ F (h4ReferenceSkyPhaseV1 q 1)) (hf : DifferentiableAt ℂ f q)
    (hRead : ∀ x ∈ V, ∀ t : ℂ, t ≠ 0 → F (h4ReferenceSkyPhaseV1 x t) = f x + (t-1)*c x) :
    (∀ j : Fin 2, f1DY j.succ F (h4ReferenceSkyPhaseV1 q 1) = fderiv ℂ f q (Pi.single j 1)) ∧
    f1DP 0 F (h4ReferenceSkyPhaseV1 q 1) = c q := by
  constructor
  · intro j
    have hAng : ContinuousAt (fun s : ℂ => q + s • (Pi.single j 1 : G1Q)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hEq : (fun s : ℂ => F (h4ReferenceSkyPhaseV1 q 1 + s • (Pi.single j.succ 1, (0 : F1Coord))))
        =ᶠ[𝓝 (0 : ℂ)] fun s => f (q + s • Pi.single j 1) := by
      filter_upwards [hAng.preimage_mem_nhds (by simpa using hV.mem_nhds hq)] with s hs
      rw [axis_q_add,hRead _ hs 1 one_ne_zero]
      simp
    exact (line_derive hF (Pi.single j.succ 1,0)).unique
      ((line_derive hf (Pi.single j 1)).congr_of_eventuallyEq hEq)
  · have hEq : (fun s : ℂ => F (h4ReferenceSkyPhaseV1 q 1 + s • ((0 : F1Coord),Pi.single 0 1)))
        =ᶠ[𝓝 (0 : ℂ)] fun s => f q + s * c q := by
      filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
        (by norm_num : (1 : ℂ) + 0 ≠ 0)] with s hs
      rw [axis_t_add,hRead q hq (1+s) hs]
      ring
    have hlin : HasDerivAt (fun s : ℂ => f q + s * c q) (c q) 0 := by
      simpa only [one_mul,id_eq] using (((hasDerivAt_id (0 : ℂ)).mul_const (c q)).const_add (f q))
    exact (line_derive hF (0,Pi.single 0 1)).unique (hlin.congr_of_eventuallyEq hEq)

private theorem coeff_b (B : F1ZSym) (q : G1Q) :
    g2CoeffB B q = f1DY 0 (f1Principal 1 B) (h4ReferenceSkyPhaseV1 q 1) := by
  rw [axis_form]
  simp [g2CoeffB,g1SymTaylorCoeff]
  rfl

private theorem coeff_v (B : F1ZSym) (q : G1Q) (j : Fin 2) :
    g2CoeffV B j q = f1DP j.succ (f1Principal 1 B) (h4ReferenceSkyPhaseV1 q 1) := by
  rw [axis_form]
  fin_cases j <;> simp [g2CoeffV,g1SymTaylorCoeff] <;> rfl

private theorem axis_poisson {V : Set G1Q} (hV : IsOpen V) {q : G1Q} (hq : q ∈ V)
    {B : F1ZSym} {F : F1PhasePt → ℂ} {f c : G1Q → ℂ}
    (hB : DifferentiableAt ℂ (f1Principal 1 B) (h4ReferenceSkyPhaseV1 q 1))
    (hZero : ∀ x ∈ V, ∀ t : ℂ, t ≠ 0 → f1Principal 1 B (h4ReferenceSkyPhaseV1 x t) = 0)
    (hF : DifferentiableAt ℂ F (h4ReferenceSkyPhaseV1 q 1)) (hf : DifferentiableAt ℂ f q)
    (hRead : ∀ x ∈ V, ∀ t : ℂ, t ≠ 0 → F (h4ReferenceSkyPhaseV1 x t) = f x + (t-1)*c x) :
    f1Poisson (f1Principal 1 B) F (h4ReferenceSkyPhaseV1 q 1) =
      g2CoeffV B 0 q * fderiv ℂ f q (Pi.single 0 1) +
      g2CoeffV B 1 q * fderiv ℂ f q (Pi.single 1 1) - g2CoeffB B q * c q := by
  have hZ := axis_read_derivatives hV hq hB (f := fun _ => 0) (c := fun _ => 0)
    (differentiableAt_const (0 : ℂ)) (fun x hx t ht => by simpa using hZero x hx t ht)
  have hR := axis_read_derivatives hV hq hF hf hRead
  have hZ0 := hZ.1 0
  have hZ1 := hZ.1 1
  simp only [fderiv_const_apply] at hZ0 hZ1
  change f1DY 1 (f1Principal 1 B) _ = 0 at hZ0
  change f1DY 2 (f1Principal 1 B) _ = 0 at hZ1
  have hR0 := hR.1 0
  have hR1 := hR.1 1
  change f1DY 1 F _ = _ at hR0
  change f1DY 2 F _ = _ at hR1
  have hv0 := coeff_v B q 0
  have hv1 := coeff_v B q 1
  change _ = f1DP 1 _ _ at hv0
  change _ = f1DP 2 _ _ at hv1
  rw [f1Poisson,Fin.sum_univ_three,hZ.2,hZ0,hZ1,hR.2,hR0,hR1,← coeff_b,← hv0,← hv1]
  ring

private lemma coordY_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordY, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q => q.1 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt q.1).comp analyticAt_fst,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_fst)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.1 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity


private lemma coordP_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 1 U (f1ZCoordP i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordP, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0 = fun q => q.2 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt q.2).comp analyticAt_snd,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) r = fun _ => (0 : ℂ) := by
        ext q
        have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
        simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_snd)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.2 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
      have hto : ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hto, hr, norm_zero]
      positivity


private theorem principal_analytic {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : AnalyticOnNhd ℂ (f1Principal m P) U := by
  have h0 := (hP.2.2.2.1 0).1
  have he : f1Piece (f1ToDrop m P) 0 = f1Principal m P := by
    funext q
    simp [f1Piece,f1ToDrop,f1Principal]
  rwa [he] at h0

private lemma h2_analyticAt_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a := by
  have heq : (fun x => (f x, g x)) =
      (⇑(ContinuousLinearMap.inl ℂ F G) ∘ f) + (⇑(ContinuousLinearMap.inr ℂ F G) ∘ g) := by
    funext x; apply Prod.ext <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt (f a)).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt (g a)).comp hg)

private lemma h2_hasDerivAt_mk_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) (x : E) : HasDerivAt (fun u : ℂ => (u, x)) ((1 : ℂ), (0 : E)) a :=
  (hasDerivAt_id a).prodMk (hasDerivAt_const a x)

private lemma h2_hasDerivAt_mk_left_comp {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : ℂ × E → G} {a : ℂ} {x : E} (hf : DifferentiableAt ℂ f (a, x)) :
    HasDerivAt (fun τ : ℂ => f (τ, x)) (fderiv ℂ f (a, x) (1, 0)) a :=
  hf.hasFDerivAt.comp_hasDerivAt a (h2_hasDerivAt_mk_left a x)

private lemma h2_hasFDerivAt_mk_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (a : E) (x : F) :
    HasFDerivAt (fun y : F => (a, y)) (ContinuousLinearMap.inr ℂ E F) x :=
  (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)

private lemma h2_fderiv_mk_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {a : E} {x : F} (hf : DifferentiableAt ℂ f (a, x)) (v : F) :
    fderiv ℂ (fun y : F => f (a, y)) x v = fderiv ℂ f (a, x) (0, v) := by
  have hfd : HasFDerivAt (fun y : F => f (a, y))
      ((fderiv ℂ f (a, x)).comp (ContinuousLinearMap.inr ℂ E F)) x :=
    hf.hasFDerivAt.comp x (h2_hasFDerivAt_mk_right a x)
  rw [hfd.fderiv]; rfl

private theorem half_form_equation
    {D : Set ℂ} {V : Set G1Q} {B : ℂ → F1ZSym}
    {χ : ℂ → G1Q → G1Q} {J : ℂ → G1Q → ℂ}
    (hD : IsOpen D) (hV : IsOpen V)
    (hF_ana : ∀ k : Fin 2, AnalyticOnNhd ℂ (fun p : ℂ × G1Q => χ p.1 p.2 k) (D ×ˢ V))
    (hJ_ana : AnalyticOnNhd ℂ (fun p : ℂ × G1Q => J p.1 p.2) (D ×ˢ V))
    (hDet : ∀ t ∈ D, ∀ q ∈ V, J t q ≠ 0 ∧ (J t q)^2 = (g2JacQ (χ t) q).det)
    (hVana : ∀ t ∈ D, ∀ i : Fin 2, AnalyticOnNhd ℂ (g2CoeffV (B t) i) V)
    (hχ_ode : ∀ t ∈ D, ∀ q ∈ V, ∀ k : Fin 2,
        deriv (fun u => χ u q k) t =
          g2CoeffV (B t) 0 q * fderiv ℂ (fun x => χ t x k) q (Pi.single 0 1) +
          g2CoeffV (B t) 1 q * fderiv ℂ (fun x => χ t x k) q (Pi.single 1 1)) :
    ∀ t ∈ D, ∀ q ∈ V,
      deriv (fun u => J u q) t =
        g2CoeffV (B t) 0 q * fderiv ℂ (J t) q (Pi.single 0 1) +
        g2CoeffV (B t) 1 q * fderiv ℂ (J t) q (Pi.single 1 1) +
        (1 / 2 : ℂ) * g2DivV (B t) q * J t q := by
  intro t ht q hq
  let F : Fin 2 → ℂ × G1Q → ℂ := fun k p => χ p.1 p.2 k
  have hV_ana := hVana t ht
  have hdJac : ∀ k j : Fin 2,
      HasDerivAt (fun u => fderiv ℂ (fun x => χ u x k) q (Pi.single j 1))
        (fderiv ℂ (g2CoeffV (B t) 0) q (Pi.single j 1) * fderiv ℂ (fun x => χ t x k) q (Pi.single 0 1) +
         fderiv ℂ (g2CoeffV (B t) 1) q (Pi.single j 1) * fderiv ℂ (fun x => χ t x k) q (Pi.single 1 1) +
         g2CoeffV (B t) 0 q * fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single j 1)) q (Pi.single 0 1) +
         g2CoeffV (B t) 1 q * fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single j 1)) q (Pi.single 1 1)) t := by
    intro k j
    have hev_u : (fun u => fderiv ℂ (fun x => χ u x k) q (Pi.single j 1)) =ᶠ[𝓝 t]
        fun u => fderiv ℂ (F k) (u, q) (0, Pi.single j 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D, hD.mem_nhds ht, fun u hu =>
        h2_fderiv_mk_right (hF_ana k (u, q) ⟨hu, hq⟩).differentiableAt (Pi.single j 1)⟩
    have hd1 := (h2_hasDerivAt_mk_left_comp
      (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (0, Pi.single j 1)).differentiableAt).congr_of_eventuallyEq hev_u
    refine hd1.congr_deriv ?_
    change DirectionalDerivatives.directional (1, 0) (DirectionalDerivatives.directional (0, Pi.single j 1) (F k)) (t, q) = _
    rw [DirectionalDerivatives.directional_commute (hF_ana k (t, q) ⟨ht, hq⟩) (1, 0) (0, Pi.single j 1)]
    have hev_dt : (fun x : G1Q => fderiv ℂ (F k) (t, x) (1, 0)) =ᶠ[𝓝 q]
        fun x => g2CoeffV (B t) 0 x * fderiv ℂ (fun y => χ t y k) x (Pi.single 0 1) +
          g2CoeffV (B t) 1 x * fderiv ℂ (fun y => χ t y k) x (Pi.single 1 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hq, fun x hx => by
        dsimp only; rw [← (h2_hasDerivAt_mk_left_comp (hF_ana k (t, x) ⟨ht, hx⟩).differentiableAt).deriv]
        exact hχ_ode t ht x hx k⟩
    have hfd_lhs : HasFDerivAt (fun x : G1Q => fderiv ℂ (F k) (t, x) (1, 0))
        ((fderiv ℂ (fun p => fderiv ℂ (F k) p (1, 0)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ G1Q)) q :=
      (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (1, 0)).differentiableAt.hasFDerivAt.comp q
        (h2_hasFDerivAt_mk_right t q)
    have hDq_ana : ∀ a : Fin 2, AnalyticAt ℂ (fun x : G1Q => fderiv ℂ (fun y => χ t y k) x (Pi.single a 1)) q := fun a => by
      have hev_a : (fun x : G1Q => fderiv ℂ (F k) (t, x) (0, Pi.single a 1)) =ᶠ[𝓝 q]
          fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single a 1) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hq, fun x hx =>
          (h2_fderiv_mk_right (hF_ana k (t, x) ⟨ht, hx⟩).differentiableAt (Pi.single a 1)).symm⟩
      exact (AnalyticAt.comp (f := fun x : G1Q => (t, x))
        (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (0, Pi.single a 1))
        (h2_analyticAt_prod analyticAt_const analyticAt_id)).congr hev_a
    have hfd_rhs := (((hV_ana 0 q hq).differentiableAt.hasFDerivAt.fun_mul (hDq_ana 0).differentiableAt.hasFDerivAt).fun_add
      ((hV_ana 1 q hq).differentiableAt.hasFDerivAt.fun_mul (hDq_ana 1).differentiableAt.hasFDerivAt))
    have hEq_fd := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single j 1)) (hfd_lhs.unique (hfd_rhs.congr_of_eventuallyEq hev_dt))
    have hcomm_0 : fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single 0 1)) q (Pi.single j 1) =
        fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single j 1)) q (Pi.single 0 1) := by
      have hfk : AnalyticAt ℂ (fun y : G1Q => χ t y k) q :=
        AnalyticAt.comp (f := fun y : G1Q => (t, y)) (hF_ana k (t, q) ⟨ht, hq⟩)
          (h2_analyticAt_prod analyticAt_const analyticAt_id)
      exact DirectionalDerivatives.directional_commute hfk (Pi.single j 1) (Pi.single 0 1)
    have hcomm_1 : fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single 1 1)) q (Pi.single j 1) =
        fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single j 1)) q (Pi.single 1 1) := by
      have hfk : AnalyticAt ℂ (fun y : G1Q => χ t y k) q :=
        AnalyticAt.comp (f := fun y : G1Q => (t, y)) (hF_ana k (t, q) ⟨ht, hq⟩)
          (h2_analyticAt_prod analyticAt_const analyticAt_id)
      exact DirectionalDerivatives.directional_commute hfk (Pi.single j 1) (Pi.single 1 1)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul] at hEq_fd
    change fderiv ℂ (fun p => fderiv ℂ (F k) p (1, 0)) (t, q) (0, Pi.single j 1) = _
    rw [hEq_fd, hcomm_0, hcomm_1]; ring
  have hJt_a : AnalyticAt ℂ (fun u => J u q) t :=
    AnalyticAt.comp (f := fun u : ℂ => (u,q)) (hJ_ana (t,q) ⟨ht,hq⟩)
      (h2_analyticAt_prod analyticAt_id analyticAt_const)
  have hJq_a : AnalyticAt ℂ (J t) q :=
    AnalyticAt.comp (f := fun x : G1Q => (t,x)) (hJ_ana (t,q) ⟨ht,hq⟩)
      (h2_analyticAt_prod analyticAt_const analyticAt_id)
  have hdJ2_t : HasDerivAt (fun u => J u q * J u q) (2 * J t q * deriv (fun u => J u q) t) t := by
    convert hJt_a.differentiableAt.hasDerivAt.fun_mul hJt_a.differentiableAt.hasDerivAt using 1
    ring
  have hdet_ev_t : (fun u => J u q * J u q) =ᶠ[𝓝 t]
      fun u => fderiv ℂ (fun x => χ u x 0) q (Pi.single 0 1) * fderiv ℂ (fun x => χ u x 1) q (Pi.single 1 1) -
        fderiv ℂ (fun x => χ u x 0) q (Pi.single 1 1) * fderiv ℂ (fun x => χ u x 1) q (Pi.single 0 1) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨D, hD.mem_nhds ht, fun u hu => by
      dsimp only; rw [← pow_two, (hDet u hu q hq).2]; simp [g2JacQ, Matrix.det_fin_two]⟩
  have hdDet_t := ((hdJac 0 0).fun_mul (hdJac 1 1)).fun_sub ((hdJac 0 1).fun_mul (hdJac 1 0))
  have h2Jdt := hdJ2_t.unique (hdDet_t.congr_of_eventuallyEq hdet_ev_t)
  have hDq_ana_t : ∀ k j : Fin 2, AnalyticAt ℂ (fun x : G1Q => fderiv ℂ (fun y => χ t y k) x (Pi.single j 1)) q := fun k j => by
    have hev_a : (fun x : G1Q => fderiv ℂ (F k) (t, x) (0, Pi.single j 1)) =ᶠ[𝓝 q]
        fun x => fderiv ℂ (fun y => χ t y k) x (Pi.single j 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hq, fun x hx =>
        (h2_fderiv_mk_right (hF_ana k (t, x) ⟨ht, hx⟩).differentiableAt (Pi.single j 1)).symm⟩
    exact (AnalyticAt.comp (f := fun x : G1Q => (t, x))
      (DirectionalDerivatives.analyticAt_directional (hF_ana k (t, q) ⟨ht, hq⟩) (0, Pi.single j 1))
      (h2_analyticAt_prod analyticAt_const analyticAt_id)).congr hev_a
  have hdet_ev_q : (fun x => J t x * J t x) =ᶠ[𝓝 q]
      fun x => fderiv ℂ (fun y => χ t y 0) x (Pi.single 0 1) * fderiv ℂ (fun y => χ t y 1) x (Pi.single 1 1) -
        fderiv ℂ (fun y => χ t y 0) x (Pi.single 1 1) * fderiv ℂ (fun y => χ t y 1) x (Pi.single 0 1) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hq, fun x hx => by
      dsimp only; rw [← pow_two, (hDet t ht x hx).2]; simp [g2JacQ, Matrix.det_fin_two]⟩
  have hfd_J2 := hJq_a.differentiableAt.hasFDerivAt.fun_mul hJq_a.differentiableAt.hasFDerivAt
  have hfd_det := ((hDq_ana_t 0 0).differentiableAt.hasFDerivAt.fun_mul (hDq_ana_t 1 1).differentiableAt.hasFDerivAt).fun_sub
    ((hDq_ana_t 0 1).differentiableAt.hasFDerivAt.fun_mul (hDq_ana_t 1 0).differentiableAt.hasFDerivAt)
  have h2Jdq : ∀ i : Fin 2, 2 * J t q * fderiv ℂ (J t) q (Pi.single i 1) =
      fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y 0) x (Pi.single 0 1)) q (Pi.single i 1) *
        fderiv ℂ (fun x => χ t x 1) q (Pi.single 1 1) +
      fderiv ℂ (fun x => χ t x 0) q (Pi.single 0 1) *
        fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y 1) x (Pi.single 1 1)) q (Pi.single i 1) -
      (fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y 0) x (Pi.single 1 1)) q (Pi.single i 1) *
        fderiv ℂ (fun x => χ t x 1) q (Pi.single 0 1) +
      fderiv ℂ (fun x => χ t x 0) q (Pi.single 1 1) *
        fderiv ℂ (fun x => fderiv ℂ (fun y => χ t y 1) x (Pi.single 0 1)) q (Pi.single i 1)) := fun i => by
    have h := congrArg (fun L : G1Q →L[ℂ] ℂ => L (Pi.single i 1)) (hfd_J2.unique (hfd_det.congr_of_eventuallyEq hdet_ev_q))
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
    linear_combination h
  have hdiv_eq : g2DivV (B t) q =
      fderiv ℂ (g2CoeffV (B t) 0) q (Pi.single 0 1) +
      fderiv ℂ (g2CoeffV (B t) 1) q (Pi.single 1 1) := by
    have h1 : ∀ i : Fin 2, g1ModDq i (fun qt => g2CoeffV (B t) i qt.1) (q, 1) =
        fderiv ℂ (g2CoeffV (B t) i) q (Pi.single i 1) := fun i => by
      have hfd : HasFDerivAt (g2CoeffV (B t) i ∘ Prod.fst)
          ((fderiv ℂ (g2CoeffV (B t) i) q).comp (ContinuousLinearMap.fst ℂ G1Q ℂ)) (q, (1 : ℂ)) :=
        (hV_ana i q hq).differentiableAt.hasFDerivAt.comp (q, (1 : ℂ))
          (ContinuousLinearMap.fst ℂ G1Q ℂ).hasFDerivAt
      rw [g1ModDq, show (fun qt : G1ModPt => g2CoeffV (B t) i qt.1) = g2CoeffV (B t) i ∘ Prod.fst from rfl, hfd.fderiv]
      rfl
    simp [g2DivV, h1 0, h1 1]
  have hJne : J t q ≠ 0 := (hDet t ht q hq).1
  have hJsq : (J t q) ^ 2 =
      fderiv ℂ (fun x => χ t x 0) q (Pi.single 0 1) * fderiv ℂ (fun x => χ t x 1) q (Pi.single 1 1) -
      fderiv ℂ (fun x => χ t x 0) q (Pi.single 1 1) * fderiv ℂ (fun x => χ t x 1) q (Pi.single 0 1) := by
    rw [(hDet t ht q hq).2]; simp [g2JacQ, Matrix.det_fin_two]
  have hmul2 : 2 * J t q * deriv (fun u => J u q) t =
      2 * J t q * (g2CoeffV (B t) 0 q * fderiv ℂ (J t) q (Pi.single 0 1) +
        g2CoeffV (B t) 1 q * fderiv ℂ (J t) q (Pi.single 1 1) +
        (1 / 2 : ℂ) * g2DivV (B t) q * J t q) := by
    rw [hdiv_eq]
    linear_combination h2Jdt - g2CoeffV (B t) 0 q * h2Jdq 0 - g2CoeffV (B t) 1 q * h2Jdq 1 -
      (fderiv ℂ (g2CoeffV (B t) 0) q (Pi.single 0 1) + fderiv ℂ (g2CoeffV (B t) 1) q (Pi.single 1 1)) * hJsq
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hJne) hmul2

private theorem transport_scale_ratio {χ : ℂ → G1Q → G1Q} {k : ℂ → G1Q → ℂ}
    {k₀ : G1Q → ℂ} {v₀ v₁ b : ℂ} {a : ℂ} {q : G1Q}
    (hχt : AnalyticAt ℂ (fun s => χ s q) a) (hχq : AnalyticAt ℂ (χ a) q)
    (hkt : AnalyticAt ℂ (fun s => k s q) a) (hkq : AnalyticAt ℂ (k a) q)
    (hf : AnalyticAt ℂ k₀ (χ a q)) (hfne : k₀ (χ a q) ≠ 0)
    (hχeq : ∀ i : Fin 2, HasDerivAt (fun s => χ s q i)
      (v₀ * fderiv ℂ (fun x => χ a x i) q (Pi.single 0 1) +
       v₁ * fderiv ℂ (fun x => χ a x i) q (Pi.single 1 1)) a)
    (hkeq : HasDerivAt (fun s => k s q)
      (v₀ * fderiv ℂ (k a) q (Pi.single 0 1) +
       v₁ * fderiv ℂ (k a) q (Pi.single 1 1) - b*k a q) a) :
    let lam := fun s x => k s x / k₀ (χ s x)
    deriv (fun s => lam s q) a =
      v₀ * fderiv ℂ (lam a) q (Pi.single 0 1) +
      v₁ * fderiv ℂ (lam a) q (Pi.single 1 1) - b*lam a q := by
  intro lam
  let den := fun s x => k₀ (χ s x)
  let V : G1Q := v₀ • Pi.single 0 1 + v₁ • Pi.single 1 1
  have hχdt : HasDerivAt (fun s => χ s q) (fderiv ℂ (χ a) q V) a := by
    apply hχt.differentiableAt.hasDerivAt.congr_deriv
    funext i
    let pr : G1Q →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hd := (pr.hasFDerivAt (x := χ a q)).comp_hasDerivAt a hχt.differentiableAt.hasDerivAt
    have he := hd.unique (hχeq i)
    have hdq := (pr.hasFDerivAt (x := χ a q)).comp q hχq.differentiableAt.hasFDerivAt
    have hsp (w : G1Q) : fderiv ℂ (fun y => χ a y i) q w =
        pr (fderiv ℂ (χ a) q w) := congrArg (fun L : G1Q →L[ℂ] ℂ => L w) hdq.fderiv
    change pr (deriv (fun s => χ s q) a) = pr (fderiv ℂ (χ a) q V)
    rw [he]
    simp only [V,map_add,map_smul,smul_eq_mul]
    rw [← hsp (Pi.single 0 1),← hsp (Pi.single 1 1)]
  have hDenQ : HasFDerivAt (den a)
      ((fderiv ℂ k₀ (χ a q)).comp (fderiv ℂ (χ a) q)) q :=
    hf.differentiableAt.hasFDerivAt.comp q hχq.differentiableAt.hasFDerivAt
  have hDenD := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt a hχdt
  have hDenT : HasDerivAt (fun s => den s q) (fderiv ℂ (den a) q V) a := by
    rw [hDenQ.fderiv]
    exact hDenD
  have hDatT : AnalyticAt ℂ (fun s => den s q) a :=
    AnalyticAt.comp (f := fun s => χ s q) (g := k₀) hf hχt
  have hDatQ : AnalyticAt ℂ (den a) q := AnalyticAt.comp (f := χ a) (g := k₀) hf hχq
  have hLAtT : AnalyticAt ℂ (fun s => lam s q) a := hkt.fun_div hDatT hfne
  have hLAtQ : AnalyticAt ℂ (lam a) q := hkq.fun_div hDatQ hfne
  have hLamT := hLAtT.differentiableAt.hasDerivAt
  have hLamQ := hLAtQ.differentiableAt.hasFDerivAt
  have hDenNeT := hDatT.continuousAt.eventually_ne hfne
  have hDenNeQ := hDatQ.continuousAt.eventually_ne hfne
  have heT : (fun s => lam s q * den s q) =ᶠ[𝓝 a] fun s => k s q := by
    filter_upwards [hDenNeT] with s hs
    exact div_mul_cancel₀ _ hs
  have heQ : (fun x => lam a x * den a x) =ᶠ[𝓝 q] k a := by
    filter_upwards [hDenNeQ] with x hx
    exact div_mul_cancel₀ _ hx
  have hT := ((hLamT.fun_mul hDenT).congr_of_eventuallyEq heT.symm).unique hkeq
  have hQ := congrArg (fun L : G1Q →L[ℂ] ℂ => L V)
    (((hLamQ.fun_mul hDenQ).congr_of_eventuallyEq heQ.symm).unique hkq.differentiableAt.hasFDerivAt)
  have hQ' : lam a q * fderiv ℂ (den a) q V + den a q * fderiv ℂ (lam a) q V =
      fderiv ℂ (k a) q V := by
    rw [hDenQ.fderiv]
    simpa only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] using hQ
  have hK : lam a q * den a q = k a q := div_mul_cancel₀ _ hfne
  have hVeval (L : G1Q →L[ℂ] ℂ) : L V = v₀ * L (Pi.single 0 1) + v₁ * L (Pi.single 1 1) := by
    simp only [V,map_add,map_smul,smul_eq_mul]
  simp only [hVeval] at hT hQ'
  apply mul_right_cancel₀ hfne
  linear_combination hT - hQ' + b*hK

private theorem phase_tube_inside {W : Set F1PhasePt} (hW : IsOpen W) (hWc : f1IsConic W)
    (hp : h4ReferenceSkyPhaseV1 0 1 ∈ W) :
    ∃ r > 0, ∀ s, 0 < s → s ≤ r → g1Tube (ball (0 : G1Q) s) s s ⊆ W := by
  let lift := fun z : H2ContactPt => (![z.1,z.2.1 0,z.2.1 1], ![1,z.2.2 0,z.2.2 1])
  have hLift : Continuous lift := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
      · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)
    · apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
      · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  have hZero : lift 0 = h4ReferenceSkyPhaseV1 0 1 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> rfl
    · fin_cases i
      · rfl
      · change (0 : ℂ) = 1*0; simp
      · change (0 : ℂ) = 1*0; simp
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp ((hW.preimage hLift).mem_nhds
    (show (0 : H2ContactPt) ∈ lift ⁻¹' W from by rw [mem_preimage,hZero]; exact hp))
  refine ⟨r,hr,fun s hs hsr p hp' => ?_⟩
  obtain ⟨hne,hq,hz,hθ₁,hθ₂⟩ := hp'
  let z : H2ContactPt := (p.1 0,g1BaseQ p,g1Theta p)
  have hz' : z ∈ ball (0 : H2ContactPt) s := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def]
    refine max_lt hz (max_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hq) ?_)
    rw [pi_norm_lt_iff hs]
    intro i
    fin_cases i <;> assumption
  have hw := hrSub (ball_subset_ball hsr hz')
  have hm := hWc (lift z) hw (p.2 0) hne
  have he : ((lift z).1,p.2 0 • (lift z).2) = p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> rfl
    · fin_cases i
      · change p.2 0 * 1 = p.2 0; exact mul_one _
      · change p.2 0 * (p.2 1 / p.2 0) = p.2 1; field_simp
      · change p.2 0 * (p.2 2 / p.2 0) = p.2 2; field_simp
  rwa [he] at hm

private theorem product_ball {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {x : E} {q : F} {S : Set (E × F)} (hS : S ∈ 𝓝 (x,q)) :
    ∃ r > 0, ball x r ×ˢ ball q r ⊆ S := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r,hr,fun p hp => h ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨Metric.mem_ball.mp hp.1,Metric.mem_ball.mp hp.2⟩

private theorem nest_angle_balls {F I : MPt × G1Q → G1Q} {x₀ : MPt} {R : ℝ}
    (hR : 0 < R) (hcF : ContinuousAt F (x₀,0)) (hcI : ContinuousAt I (x₀,0))
    (hF : F (x₀,0) = 0) (hI : I (x₀,0) = 0) :
    ∃ r > 0, r < R ∧ ∀ p ∈ ball x₀ r ×ˢ ball (0 : G1Q) r,
      F p ∈ ball 0 R ∧ I p ∈ ball 0 R := by
  have h_nF : F ⁻¹' ball 0 R ∈ 𝓝 (x₀,0) := hcF.preimage_mem_nhds
    (by rw [hF]; exact Metric.ball_mem_nhds _ hR)
  have h_nI : I ⁻¹' ball 0 R ∈ 𝓝 (x₀,0) := hcI.preimage_mem_nhds
    (by rw [hI]; exact Metric.ball_mem_nhds _ hR)
  obtain ⟨r,hr,h⟩ := product_ball (Filter.inter_mem h_nF h_nI)
  let r' := min r (R/2)
  exact ⟨r',lt_min hr (half_pos hR),lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR),
    fun p hp => h ⟨ball_subset_ball (min_le_left _ _) hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩⟩

theorem S_h_4c2c_fixed_sky_edge_tangent_flow_v1_v1
    (hF1 : T_f_1_local_model_v1) (hRoot : T_7_1_holo_root_near_one) :
    T_h_4c2c_fixed_sky_edge_tangent_flow_v1 := by
  intro ι O x₀ b₁ b₂ u₀ i j G K R Ω Ωkeep Yj W Wkeep Akeep ψ Δ
    A g g' c' Φ Φi Ψj Γ p₀ hR hΩ h₀Ω hΩkeep h₀Ωkeep hYj hYjc hW hWc
    hWkeep hWkeepc hp₀ hkeepW hAkeep hAkeep0 hψE hDeriv hPsi
  let Va := (fun q : G1Q => h4ReferenceSkyPhaseV1 q 1) ⁻¹' W
  let h := fun a μ q => h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1))
  let k := fun a μ q => (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0
  have hVa : IsOpen Va := hW.preimage (continuous_iff_continuousAt.mpr fun q =>
    (axis_analytic q).continuousAt)
  have hAxis : ∀ q ∈ Va, ∀ t : ℂ, t ≠ 0 → h4ReferenceSkyPhaseV1 q t ∈ W :=
    fun _ hq _ ht => axis_scaled hWc hq ht
  have hOut : ∀ a ∈ A, ∀ μ ∈ Ω, ∀ q ∈ Va, k a μ q ≠ 0 ∧
      ∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
        h4ReferenceSkyPhaseV1 (h a μ q) (k a μ q * t) := by
    intro a ha μ hμ q hq
    let x := x₀ + a • μ
    let u := G.U (x,q)
    let w := (K.point x u).2.1
    let d := (c' (G.point x u))⁻¹
    have hRead (t : ℂ) (ht : t ≠ 0) :
        d*t ≠ 0 ∧ Γ a μ (h4ReferenceSkyPhaseV1 q t) = h4ReferenceSkyPhaseV1 w (d*t) := by
      have hOrig := (hPsi a ha μ hμ).2.2 _ ⟨hAxis q hq t ht,axis_normal q ht⟩
      have ht₀ : (h4ReferenceSkyPhaseV1 q t).2 0 = t := rfl
      simpa only [Γ,w,d,u,x,c',g',g,Φ,Φi,Ψj,axis_angle,ht₀] using hOrig.2.2
    have hUnit : Γ a μ (h4ReferenceSkyPhaseV1 q 1) = h4ReferenceSkyPhaseV1 w d := by
      simpa only [mul_one] using (hRead 1 one_ne_zero).2
    have hh : h a μ q = w := by
      change h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1)) = w
      rw [hUnit,axis_angle]
    have hk : k a μ q = d := by
      change (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0 = d
      rw [hUnit]; rfl
    refine ⟨by rw [hk]; simpa only [mul_one] using (hRead 1 one_ne_zero).1,?_⟩
    intro t ht
    rw [hh,hk]
    exact (hRead t ht).2
  have hAy (c : Fin 2) := coordY_analytic hYj hYjc c.succ
  have hAp := coordP_analytic hYj hYjc (0 : Fin 3)
  have hy (c : Fin 2) (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω)
      (q : G1Q) (hq : q ∈ Va) (t : ℂ) (ht : t ≠ 0) :
      f1Principal 0 (ψ a μ (f1ZCoordY c.succ)) (h4ReferenceSkyPhaseV1 q t) = h a μ q c := by
    have H := ((hPsi a ha μ hμ).1.2.2.2.2.1 0 _ (hAy c)).2 _ (hAxis q hq t ht)
    change f1Principal 0 (ψ a μ (f1ZCoordY c.succ)) (h4ReferenceSkyPhaseV1 q t) =
      f1Principal 0 (f1ZCoordY c.succ) (Γ a μ (h4ReferenceSkyPhaseV1 q t)) at H
    rw [H,(hOut a ha μ hμ q hq).2 t ht]
    fin_cases c <;> rfl
  have hp (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω)
      (q : G1Q) (hq : q ∈ Va) (t : ℂ) (ht : t ≠ 0) :
      f1Principal 1 (ψ a μ (f1ZCoordP 0)) (h4ReferenceSkyPhaseV1 q t) = k a μ q * t := by
    have H := ((hPsi a ha μ hμ).1.2.2.2.2.1 1 _ hAp).2 _ (hAxis q hq t ht)
    change f1Principal 1 (ψ a μ (f1ZCoordP 0)) (h4ReferenceSkyPhaseV1 q t) =
      f1Principal 1 (f1ZCoordP 0) (Γ a μ (h4ReferenceSkyPhaseV1 q t)) at H
    rw [H,(hOut a ha μ hμ q hq).2 t ht]
    rfl
  have hJointRead (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m Yj P) :
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q =>
        f1Principal m (ψ x.1.1 x.1.2 P) (h4ReferenceSkyPhaseV1 x.2 1)) ((A ×ˢ Ω) ×ˢ Va) := by
    have hFam : f4FamilyIsAnalytic m (A ×ˢ Ω) W (fun x : ℂ × MPt => ψ x.1 x.2 P) :=
      hψE m P hP
    intro x hx
    have h₁ := (hFam.1.2.2.2.2 0).1
      (x.1,h4ReferenceSkyPhaseV1 x.2 1) ⟨hx.1,hAxis _ hx.2 1 one_ne_zero⟩
    have h₂ : AnalyticAt ℂ (fun y : (ℂ × MPt) × G1Q => (y.1,h4ReferenceSkyPhaseV1 y.2 1)) x :=
      analyticAt_fst.prod ((axis_analytic x.2).comp analyticAt_snd)
    simpa only [Nat.cast_zero,sub_zero,f1Principal,Function.comp_def] using AnalyticAt.comp
      (f := fun y : (ℂ × MPt) × G1Q => (y.1,h4ReferenceSkyPhaseV1 y.2 1)) h₁ h₂
  have hha : ∀ c : Fin 2, AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => h x.1.1 x.1.2 x.2 c)
      ((A ×ˢ Ω) ×ˢ Va) := by
    intro c x hx
    apply (hJointRead 0 (f1ZCoordY c.succ) (hAy c) x hx).congr
    exact Filter.eventually_of_mem (((isOpen_ball.prod hΩ).prod hVa).mem_nhds hx)
      (fun y hy₀ => hy c y.1.1 hy₀.1.1 y.1.2 hy₀.1.2 y.2 hy₀.2 1 one_ne_zero)
  have hka : AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => k x.1.1 x.1.2 x.2)
      ((A ×ˢ Ω) ×ˢ Va) := by
    intro x hx
    apply (hJointRead 1 (f1ZCoordP 0) hAp x hx).congr
    exact Filter.eventually_of_mem (((isOpen_ball.prod hΩ).prod hVa).mem_nhds hx)
      (fun y hy₀ => by simpa only [mul_one] using hp y.1.1 hy₀.1.1 y.1.2 hy₀.1.2 y.2 hy₀.2 1 one_ne_zero)
  have hVa₀ : 0 ∈ Va := hkeepW hp₀
  have hInW := hAxis
  have hPDE : ∀ a ∈ A, ∀ μ ∈ Ω, ∀ q ∈ Va,
      k a μ q ≠ 0 ∧
      (∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
        h4ReferenceSkyPhaseV1 (h a μ q) (k a μ q * t)) ∧
      (∀ c : Fin 2, HasDerivAt (fun s => h s μ q c)
        (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 0 1) +
         g2CoeffV (Δ a μ) 1 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 1 1)) a) ∧
      HasDerivAt (fun s => k s μ q)
        (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (k a μ) q (Pi.single 0 1) +
         g2CoeffV (Δ a μ) 1 q * fderiv ℂ (k a μ) q (Pi.single 1 1) -
         g2CoeffB (Δ a μ) q * k a μ q) a := by
    intro a ha μ hμ q hq
    have hB := (hPsi a ha μ hμ).2.1
    have hZ : ∀ x ∈ Va, ∀ t : ℂ, t ≠ 0 → f1Principal 1 (Δ a μ) (h4ReferenceSkyPhaseV1 x t) = 0 :=
      fun _ hx _ ht => hB.2.2 _ ⟨hAxis _ hx _ ht,axis_normal _ ht⟩
    let pt := h4ReferenceSkyPhaseV1 q 1
    have hpt : pt ∈ W := hAxis q hq 1 one_ne_zero
    have hBD := (principal_analytic hB.1 pt hpt).differentiableAt
    have hSolve (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m Yj P)
        (f c : G1Q → ℂ) (hf : DifferentiableAt ℂ f q)
        (hRead : ∀ x ∈ Va, ∀ t : ℂ, t ≠ 0 →
          f1Principal m (ψ a μ P) (h4ReferenceSkyPhaseV1 x t) = f x + (t-1)*c x) :
        HasDerivAt (fun s => f1Principal m (ψ s μ P) pt)
          (g2CoeffV (Δ a μ) 0 q * fderiv ℂ f q (Pi.single 0 1) +
           g2CoeffV (Δ a μ) 1 q * fderiv ℂ f q (Pi.single 1 1) -
           g2CoeffB (Δ a μ) q * c q) a := by
      have hS := ((hPsi a ha μ hμ).1.2.2.2.2.1 m P hP).1
      have hComm := (hF1.2.1 W 1 1 m m (Δ a μ) (ψ a μ P) le_rfl le_rfl hB.1 hS).2.2.2 pt hpt
      have he : (1 : ℤ) + m - 1 = m := by omega
      rw [he] at hComm
      have hPoisson := axis_poisson hVa hq hBD hZ (principal_analytic hS pt hpt).differentiableAt hf hRead
      have hD := (hDeriv μ hμ m P hP).2 a ha pt hpt m
      change HasDerivAt (fun s => f1Principal m (ψ s μ P) pt)
        (f1Principal m (f1ZComm 1 m (Δ a μ) (ψ a μ P)) pt) a at hD
      rw [hComm,hPoisson] at hD
      exact hD
    refine ⟨(hOut a ha μ hμ q hq).1,(hOut a ha μ hμ q hq).2,?_,?_⟩
    · intro c
      have hf := ((hha c ((a,μ),q) ⟨⟨ha,hμ⟩,hq⟩).comp
        (f := fun x : G1Q => ((a,μ),x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hSol := hSolve 0 (f1ZCoordY c.succ) (hAy c) (fun x => h a μ x c) (fun _ => 0) hf
        (fun x hx t ht => by simpa only [mul_zero,add_zero] using hy c a ha μ hμ x hx t ht)
      have hEq : (fun s => f1Principal 0 (ψ s μ (f1ZCoordY c.succ)) pt) =ᶠ[𝓝 a] fun s => h s μ q c :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ha) fun s hs => hy c s hs μ hμ q hq 1 one_ne_zero
      rw [mul_zero,sub_zero] at hSol
      change HasDerivAt (fun s => h s μ q c)
        (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 0 1) +
         g2CoeffV (Δ a μ) 1 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 1 1)) a
      exact hSol.congr_of_eventuallyEq hEq.symm
    · have hf := ((hka ((a,μ),q) ⟨⟨ha,hμ⟩,hq⟩).comp
        (f := fun x : G1Q => ((a,μ),x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hSol := hSolve 1 (f1ZCoordP 0) hAp (k a μ) (k a μ) hf
        (fun x hx t ht => by rw [hp a ha μ hμ x hx t ht]; ring)
      have hEq : (fun s => f1Principal 1 (ψ s μ (f1ZCoordP 0)) pt) =ᶠ[𝓝 a] fun s => k s μ q :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ha) fun s hs => by
          simpa only [mul_one] using hp s hs μ hμ q hq 1 one_ne_zero
      change HasDerivAt (fun s => k s μ q)
        (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (k a μ) q (Pi.single 0 1) +
         g2CoeffV (Δ a μ) 1 q * fderiv ℂ (k a μ) q (Pi.single 1 1) -
         g2CoeffB (Δ a μ) q * k a μ q) a
      exact hSol.congr_of_eventuallyEq hEq.symm
  let F := fun p : MPt × G1Q => (K.point p.1 (G.U p)).2.1
  let I := fun p : MPt × G1Q => (G.point p.1 (K.U p)).2.1
  let Sbase := (G.W ∩ K.W) ×ˢ (G.VNew ∩ K.VNew ∩ Va)
  let S0 := (Sbase ∩ G.U ⁻¹' K.VOld) ∩ K.U ⁻¹' G.VOld
  have hSbase : IsOpen Sbase := (G.open_W.inter K.open_W).prod
    ((G.open_new.inter K.open_new).inter hVa)
  have hUG : AnalyticOnNhd ℂ G.U Sbase :=
    G.U_analytic.mono (fun _ hp => ⟨hp.1.1,hp.2.1.1⟩)
  have hUK : AnalyticOnNhd ℂ K.U Sbase :=
    K.U_analytic.mono (fun _ hp => ⟨hp.1.2,hp.2.1.2⟩)
  have hSG := hUG.continuousOn.isOpen_inter_preimage hSbase K.open_old
  have hS0 : IsOpen S0 := (hUK.continuousOn.mono (inter_subset_left : Sbase ∩ G.U ⁻¹' K.VOld ⊆ Sbase))
    |>.isOpen_inter_preimage hSG G.open_old
  have hCenterS : (x₀,(0 : G1Q)) ∈ S0 := by
    refine ⟨⟨⟨⟨G.center_W,K.center_W⟩,⟨⟨G.center_new,K.center_new⟩,hVa₀⟩⟩,?_⟩,?_⟩
    · change G.U (x₀,0) ∈ K.VOld
      rw [(G.flat 0 G.center_new).2,zero_add]
      exact K.center_old
    · change K.U (x₀,0) ∈ G.VOld
      rw [(K.flat 0 K.center_new).2,zero_add]
      exact G.center_old
  have hF : AnalyticOnNhd ℂ F S0 := by
    intro p hp
    exact AnalyticAt.comp (f := fun z : MPt × G1Q => (z.1,G.U z))
      (K.angle_analytic _ ⟨hp.1.1.1.2,hp.1.2⟩) (analyticAt_fst.prod (hUG p hp.1.1))
  have hI : AnalyticOnNhd ℂ I S0 := by
    intro p hp
    exact AnalyticAt.comp (f := fun z : MPt × G1Q => (z.1,K.U z))
      (G.angle_analytic _ ⟨hp.1.1.1.1,hp.2⟩) (analyticAt_fst.prod (hUK p hp.1.1))
  have hInit (q : G1Q) (hq : (x₀,q) ∈ S0) : F (x₀,q) = q ∧ I (x₀,q) = q := by
    have hGq := hq.1.1.2.1.1
    have hKq := hq.1.1.2.1.2
    have hu : G.U (x₀,q) = K.U (x₀,q) :=
      (G.flat q hGq).2.trans (K.flat q hKq).2.symm
    have hkq := (K.graph x₀ K.center_W q hKq).2.1
    have hgq := (G.graph x₀ G.center_W q hGq).2.1
    change (K.point x₀ (G.U (x₀,q))).2.1 = q ∧ (G.point x₀ (K.U (x₀,q))).2.1 = q
    constructor
    · rw [hu]; exact hkq
    · rw [← hu]; exact hgq
  have hInverses (x : MPt) (q : G1Q) (hq : (x,q) ∈ S0)
      (hFq : (x,F (x,q)) ∈ S0) (hIq : (x,I (x,q)) ∈ S0) :
      I (x,F (x,q)) = q ∧ F (x,I (x,q)) = q := by
    have hk := (K.graph_inv x hq.1.1.1.2 (G.U (x,q)) hq.1.2 hFq.1.1.2.1.2).1
    have hg := (G.graph_inv x hq.1.1.1.1 (K.U (x,q)) hq.2 hIq.1.1.2.1.1).1
    change (G.point x (K.U (x,F (x,q)))).2.1 = q ∧ (K.point x (G.U (x,I (x,q)))).2.1 = q
    change K.U (x,F (x,q)) = G.U (x,q) at hk
    change G.U (x,I (x,q)) = K.U (x,q) at hg
    rw [hk,hg]
    exact ⟨(G.graph x hq.1.1.1.1 q hq.1.1.2.1.1).2.1,
      (K.graph x hq.1.1.1.2 q hq.1.1.2.1.2).2.1⟩
  have hcF := (hF _ hCenterS).continuousAt
  have hcI := (hI _ hCenterS).continuousAt
  have hF₀ := (hInit 0 hCenterS).1
  have hI₀ := (hInit 0 hCenterS).2
  let jac := fun p : MPt × G1Q => g2JacQ (fun q => F (p.1,q)) p.2
  let detF := fun p => (jac p).det
  have hDetA : AnalyticOnNhd ℂ detF S0 := by
    have hA (c d : Fin 2) : AnalyticOnNhd ℂ (fun p => jac p c d) S0 := by
      intro p hp
      let Fc := fun z => F z c
      have hdiff (z : MPt × G1Q) (hz : z ∈ S0) : AnalyticAt ℂ Fc z :=
        let pc : G1Q →L[ℂ] ℂ := ContinuousLinearMap.proj c
        AnalyticAt.comp (f := F) (g := pc) (pc.analyticAt _) (hF z hz)
      have he : (fun z : MPt × G1Q => fderiv ℂ Fc z (0,Pi.single d 1)) =ᶠ[𝓝 p]
          fun z => jac z c d := Filter.eventually_of_mem (hS0.mem_nhds hp) fun z hz =>
        (h2_fderiv_mk_right (hdiff z hz).differentiableAt (Pi.single d 1)).symm
      exact (DirectionalDerivatives.analyticAt_directional (hdiff p hp) (0,Pi.single d 1)).congr he
    intro p hp
    change AnalyticAt ℂ (fun z => (jac z).det) p
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0 p hp).fun_mul (hA 1 1 p hp)).fun_sub ((hA 0 1 p hp).fun_mul (hA 1 0 p hp))
  have hDet0 (q : G1Q) (hq : (x₀,q) ∈ S0) : detF (x₀,q) = 1 := by
    have hOpen : IsOpen ((fun x : G1Q => (x₀,x)) ⁻¹' S0) :=
      hS0.preimage (continuous_const.prodMk continuous_id)
    have he : (fun x : G1Q => F (x₀,x)) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (hOpen.mem_nhds hq) fun x hx => (hInit x hx).1
    have hjac : jac (x₀,q) = 1 := by
      ext c d
      have he' : (fun x : G1Q => F (x₀,x) c) =ᶠ[𝓝 q] fun x => x c :=
        he.mono fun _ hx => congrArg (fun y : G1Q => y c) hx
      change fderiv ℂ (fun x : G1Q => F (x₀,x) c) q (Pi.single d 1) = (1 : Matrix (Fin 2) (Fin 2) ℂ) c d
      rw [he'.fderiv_eq]
      let pr : G1Q →L[ℂ] ℂ := ContinuousLinearMap.proj c
      change fderiv ℂ (⇑pr) q (Pi.single d 1) = _
      rw [(pr.hasFDerivAt (x := q)).fderiv]
      change (Pi.single d 1 : G1Q) c = _
      fin_cases c <;> fin_cases d <;> simp
    change (jac (x₀,q)).det = 1
    simp only [hjac,Matrix.det_one]
  obtain ⟨δ,root,hδ,_hδle,hroot⟩ := hRoot 2 (by norm_num) 1 zero_lt_one
  have hNearDet : detF ⁻¹' ball 1 δ ∈ 𝓝 (x₀,0) :=
    (hDetA _ hCenterS).continuousAt.preimage_mem_nhds (by rw [hDet0 0 hCenterS]; exact ball_mem_nhds (1 : ℂ) hδ)
  have hNearImage : F ⁻¹' Va ∈ 𝓝 (x₀,0) := hcF.preimage_mem_nhds (hF₀.symm ▸ hVa.mem_nhds hVa₀)
  obtain ⟨rT,hrT,hTube⟩ := phase_tube_inside hWkeep hWkeepc hp₀
  have hNearKeep : Prod.snd ⁻¹' Akeep ∈ 𝓝 (x₀,(0 : G1Q)) :=
    (hAkeep.preimage continuous_snd).mem_nhds hAkeep0
  obtain ⟨d,hd,hdsub⟩ := product_ball (Filter.inter_mem
    (Filter.inter_mem (hS0.mem_nhds hCenterS) (Filter.inter_mem hNearDet hNearImage)) hNearKeep)
  let rB := min d rT
  have hrB : 0 < rB := lt_min hd hrT
  obtain ⟨r₂,hr₂,hr₂B,h2B⟩ := nest_angle_balls hrB hcF hcI hF₀ hI₀
  obtain ⟨r₁,hr₁,hr₁₂,h12⟩ := nest_angle_balls hr₂ hcF hcI hF₀ hI₀
  obtain ⟨r₀,hr₀,hr₀₁,h01⟩ := nest_angle_balls hr₁ hcF hcI hF₀ hI₀
  obtain ⟨s₂,hs₂,hs₂₀,h20⟩ := nest_angle_balls hr₀ hcF hcI hF₀ hI₀
  obtain ⟨s₁,hs₁,hs₁₂,hs12⟩ := nest_angle_balls hs₂ hcF hcI hF₀ hI₀
  obtain ⟨s₀,hs₀,hs₀₁,hs01⟩ := nest_angle_balls hs₁ hcF hcI hF₀ hI₀
  let r := (1+R)/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrpos : 0 < r := zero_lt_one.trans hr
  let D := ball (0 : ℂ) r
  let Ω' := (Ω ∩ Ωkeep) ∩ ball (0 : MPt) (s₀/r)
  have hΩ' : IsOpen Ω' := (hΩ.inter hΩkeep).inter isOpen_ball
  have hμ₀ : 0 ∈ Ω' := ⟨⟨h₀Ω,h₀Ωkeep⟩,mem_ball_self (div_pos hs₀ hrpos)⟩
  have hA0 : (0 : ℂ) ∈ A := mem_ball_self (zero_lt_one.trans hR)
  have hDA : D ⊆ A := ball_subset_ball hrR.le
  let V_B := ball (0 : G1Q) rB
  let V₂ := ball (0 : G1Q) r₂
  let V₁ := ball (0 : G1Q) r₁
  let V₀ := ball (0 : G1Q) r₀
  let L₀ := ball (0 : G1Q) s₀
  let L₁ := ball (0 : G1Q) s₁
  let L₂ := ball (0 : G1Q) s₂
  let x := fun (a : ℂ) (μ : MPt) => x₀ + a • μ
  have hxSmall (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') : x a μ ∈ ball x₀ s₀ := by
    have ha' : ‖a‖ < r := by simpa only [dist_zero_right] using Metric.mem_ball.mp ha
    have hμ' : ‖μ‖ < s₀/r := by simpa only [dist_zero_right] using Metric.mem_ball.mp hμ.2
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖x₀ + a • μ - x₀‖ < s₀
    rw [add_sub_cancel_left,norm_smul]
    calc ‖a‖ * ‖μ‖ ≤ r * ‖μ‖ := mul_le_mul_of_nonneg_right ha'.le (norm_nonneg _)
      _ < s₀ := by nlinarith [(lt_div_iff₀ hrpos).mp hμ']
  have hsr : s₀ < r₀ := hs₀₁.trans (hs₁₂.trans hs₂₀)
  have hx (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') : x a μ ∈ ball x₀ r₀ :=
    ball_subset_ball hsr.le (hxSmall a ha μ hμ)
  have hKeep : V_B ⊆ Akeep := by
    intro q hq
    have hp : (x₀,q) ∈ ball x₀ d ×ˢ ball (0 : G1Q) d :=
      ⟨mem_ball_self hd,ball_subset_ball (min_le_left _ _) hq⟩
    exact (hdsub hp).2
  have hxB (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ V_B) :
      (x a μ,q) ∈ S0 ∩ (detF ⁻¹' ball 1 δ ∩ F ⁻¹' Va) := by
    exact (hdsub ⟨ball_subset_ball (le_trans (hr₀₁.le.trans (hr₁₂.le.trans hr₂B.le))
      (min_le_left _ _)) (hx a ha μ hμ),ball_subset_ball (min_le_left _ _) hq⟩).1
  let χ := fun a μ q => F (x a μ,q)
  let η := fun a μ q => I (x a μ,q)
  let lam := fun a μ q => k a μ q / k 0 μ (χ a μ q)
  let J := fun a μ q => root (detF (x a μ,q))
  have hMapX (p : (ℂ × MPt) × G1Q) :
      AnalyticAt ℂ (fun y : (ℂ × MPt) × G1Q => (x y.1.1 y.1.2,y.2)) p :=
    (analyticAt_const.add ((analyticAt_fst.comp analyticAt_fst).smul
      (analyticAt_snd.comp analyticAt_fst))).prod analyticAt_snd
  have hχA : AnalyticOnNhd ℂ (fun p : (ℂ × MPt) × G1Q => χ p.1.1 p.1.2 p.2)
      ((D ×ˢ Ω') ×ˢ V_B) := fun p hp =>
    AnalyticAt.comp (f := fun y : (ℂ × MPt) × G1Q => (x y.1.1 y.1.2,y.2))
      (hF _ (hxB _ hp.1.1 _ hp.1.2 _ hp.2).1) (hMapX p)
  have hηA : AnalyticOnNhd ℂ (fun p : (ℂ × MPt) × G1Q => η p.1.1 p.1.2 p.2)
      ((D ×ˢ Ω') ×ˢ V_B) := fun p hp =>
    AnalyticAt.comp (f := fun y : (ℂ × MPt) × G1Q => (x y.1.1 y.1.2,y.2))
      (hI _ (hxB _ hp.1.1 _ hp.1.2 _ hp.2).1) (hMapX p)
  have hχH (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ V_B) :
      χ a μ q = h a μ q := by
    have hqVa := (hxB a ha μ hμ q hq).1.1.1.2.2
    have hRead := (hPsi a (hDA ha) μ hμ.1.1).2.2 _ ⟨hInW _ hqVa 1 one_ne_zero,axis_normal q one_ne_zero⟩
    have he := congrArg h3BaseQ hRead.2.2.2
    simpa only [χ,F,x,h,Γ,Φ,Φi,Ψj,c',g',g,axis_angle] using he.symm
  have hBVa : V_B ⊆ Va := fun q hq => (hxB 0 (mem_ball_self hrpos) 0 hμ₀ q hq).1.1.1.2.2
  have hInit0 (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ V_B) : χ 0 μ q = q := by
    have hm := (hxB 0 (mem_ball_self hrpos) μ hμ q hq).1
    have hx0 : x 0 μ = x₀ := by simp [x]
    change F (x 0 μ,q) = q
    rw [hx0]
    exact (hInit q (by simpa only [hx0] using hm)).1
  have hχVa (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ V_B) :
      χ a μ q ∈ Va := (hxB a ha μ hμ q hq).2.2
  have hχC (c : Fin 2) :
      AnalyticOnNhd ℂ (fun p : (ℂ × MPt) × G1Q => χ p.1.1 p.1.2 p.2 c) ((D ×ˢ Ω') ×ˢ V_B) :=
    fun p hp =>
      let pr : G1Q →L[ℂ] ℂ := ContinuousLinearMap.proj c
      AnalyticAt.comp (f := fun y : (ℂ × MPt) × G1Q => χ y.1.1 y.1.2 y.2)
        (g := pr) (pr.analyticAt _) (hχA p hp)
  have hηC (c : Fin 2) :
      AnalyticOnNhd ℂ (fun p : (ℂ × MPt) × G1Q => η p.1.1 p.1.2 p.2 c) ((D ×ˢ Ω') ×ˢ V_B) :=
    fun p hp =>
      let pr : G1Q →L[ℂ] ℂ := ContinuousLinearMap.proj c
      AnalyticAt.comp (f := fun y : (ℂ × MPt) × G1Q => η y.1.1 y.1.2 y.2)
        (g := pr) (pr.analyticAt _) (hηA p hp)
  have hKN (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ V_B) :
      k 0 μ (χ a μ q) ≠ 0 := (hPDE 0 hA0 μ hμ.1.1 _ (hχVa a ha μ hμ q hq)).1
  have hKJoint (p : (ℂ × MPt) × G1Q) (hp : p ∈ (D ×ˢ Ω') ×ˢ V_B) :
      AnalyticAt ℂ (fun y : (ℂ × MPt) × G1Q => k y.1.1 y.1.2 y.2) p :=
    hka p ⟨⟨hDA hp.1.1,hp.1.2.1.1⟩,hBVa hp.2⟩
  have hK0 (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ Va) :
      AnalyticAt ℂ (k 0 μ) q :=
    AnalyticAt.comp (f := fun y : G1Q => (((0 : ℂ),μ),y))
      (hka ((0,μ),q) ⟨⟨hA0,hμ.1.1⟩,hq⟩) (analyticAt_const.prod analyticAt_id)
  have hlamA : AnalyticOnNhd ℂ (fun p : (ℂ × MPt) × G1Q => lam p.1.1 p.1.2 p.2)
      ((D ×ˢ Ω') ×ˢ V_B) := by
    intro p hp
    have hp0 := hka ((0,p.1.2),χ p.1.1 p.1.2 p.2)
      ⟨⟨hA0,hp.1.2.1.1⟩,hχVa _ hp.1.1 _ hp.1.2 _ hp.2⟩
    have hf : AnalyticAt ℂ (fun y : (ℂ × MPt) × G1Q =>
        (((0 : ℂ),y.1.2),χ y.1.1 y.1.2 y.2)) p :=
      (analyticAt_const.prod (analyticAt_snd.comp analyticAt_fst)).prod (hχA p hp)
    exact (hKJoint p hp).fun_div (AnalyticAt.comp
      (f := fun y : (ℂ × MPt) × G1Q => (((0 : ℂ),y.1.2),χ y.1.1 y.1.2 y.2)) hp0 hf)
      (hKN _ hp.1.1 _ hp.1.2 _ hp.2)
  have hJA : AnalyticOnNhd ℂ (fun p : (ℂ × MPt) × G1Q => J p.1.1 p.1.2 p.2)
      ((D ×ˢ Ω') ×ˢ V_B) := by
    intro p hp
    have hP := hxB _ hp.1.1 _ hp.1.2 _ hp.2
    exact AnalyticAt.comp (f := fun y : (ℂ × MPt) × G1Q => detF (x y.1.1 y.1.2,y.2))
      (g := root) (hroot.2.1 _ hP.2.1) (AnalyticAt.comp
        (f := fun y : (ℂ × MPt) × G1Q => (x y.1.1 y.1.2,y.2)) (g := detF)
        (hDetA _ hP.1) (hMapX p))
  have hJdet (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ V_B) :
      J a μ q ≠ 0 ∧ J a μ q ^ 2 = (g2JacQ (χ a μ) q).det := by
    have hSq := hroot.2.2 _ (hxB a ha μ hμ q hq).2.1
    refine ⟨?_,hSq.1⟩
    intro h0
    have hn := hSq.2
    change ‖J a μ q-1‖ < 1 at hn
    rw [h0,zero_sub,norm_neg,norm_one] at hn
    exact lt_irrefl _ hn
  have hPairs (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') :
      (∀ q ∈ V₀, χ a μ q ∈ V₁ ∧ η a μ q ∈ V₁) ∧
      (∀ q ∈ V₁, χ a μ q ∈ V₂ ∧ η a μ q ∈ V₂) ∧
      (∀ q ∈ V₂, χ a μ q ∈ V_B ∧ η a μ q ∈ V_B ∧
        η a μ (χ a μ q) = q ∧ χ a μ (η a μ q) = q) := by
    have hX := hx a ha μ hμ
    refine ⟨fun q hq => h01 _ ⟨hX,hq⟩,
      fun q hq => h12 _ ⟨ball_subset_ball hr₀₁.le hX,hq⟩,?_⟩
    intro q hq
    have hm := h2B (x a μ,q) ⟨ball_subset_ball (hr₀₁.le.trans hr₁₂.le) hX,hq⟩
    exact ⟨hm.1,hm.2,hInverses (x a μ) q (hxB a ha μ hμ q (ball_subset_ball hr₂B.le hq)).1
      (hxB a ha μ hμ (χ a μ q) hm.1).1 (hxB a ha μ hμ (η a μ q) hm.2).1⟩
  have hχPDE (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') (q : G1Q) (hq : q ∈ V_B) (c : Fin 2) :
      HasDerivAt (fun u => χ u μ q c)
        (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (fun z => χ a μ z c) q (Pi.single 0 1) +
         g2CoeffV (Δ a μ) 1 q * fderiv ℂ (fun z => χ a μ z c) q (Pi.single 1 1)) a := by
    have he : (fun s => χ s μ q c) =ᶠ[𝓝 a] fun s => h s μ q c :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ha) fun s hs => congrArg (fun w : G1Q => w c)
        (hχH s hs μ hμ q hq)
    have heq : (fun z => χ a μ z c) =ᶠ[𝓝 q] fun z => h a μ z c :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun z hz => congrArg (fun w : G1Q => w c)
        (hχH a ha μ hμ z hz)
    rw [heq.fderiv_eq]
    exact ((hPDE a (hDA ha) μ hμ.1.1 q (hBVa hq)).2.2.1 c).congr_of_eventuallyEq he
  have hDstar : ∀ a ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ)*a ∈ D := by
    intro a ha s hs
    rw [Metric.mem_ball,dist_zero_right] at ha ⊢
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (by nlinarith [hs.2,norm_nonneg a]) ha
  have hFlow (μ : MPt) (hμ : μ ∈ Ω') :
      g2IsTangentConeFlow D V₀ V₁ V₂ V_B (fun a => Δ a μ)
        (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ) := by
    have hRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        {f : (ℂ × MPt) × G1Q → E}
        (hf : AnalyticOnNhd ℂ f ((D ×ˢ Ω') ×ˢ V_B)) :
        AnalyticOnNhd ℂ (fun p : ℂ × G1Q => f ((p.1,μ),p.2)) (D ×ˢ V_B) := fun p hp =>
      AnalyticAt.comp (f := fun y : ℂ × G1Q => ((y.1,μ),y.2)) (hf ((p.1,μ),p.2) ⟨⟨hp.1,hμ⟩,hp.2⟩)
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    have hXs := hRestrict hχA
    have hJs := hRestrict hJA
    have hLs := hRestrict hlamA
    have hKs (p : ℂ × G1Q) (hp : p ∈ D ×ˢ V_B) :
        AnalyticAt ℂ (fun y : ℂ × G1Q => k y.1 μ y.2) p :=
      hRestrict hKJoint p hp
    have hV_ana (a : ℂ) (ha : a ∈ D) (c : Fin 2) : AnalyticOnNhd ℂ (g2CoeffV (Δ a μ) c) V_B := by
      intro q hq
      have hB := (hPsi a (hDA ha) μ hμ.1.1).2.1
      have hPa := principal_analytic hB.1 _ (hInW q (hBVa hq) 1 one_ne_zero)
      have hDer := DirectionalDerivatives.analyticAt_directional hPa (0,Pi.single c.succ 1)
      have he : (fun z : G1Q => f1DP c.succ (f1Principal 1 (Δ a μ)) (h4ReferenceSkyPhaseV1 z 1)) =
          g2CoeffV (Δ a μ) c := funext fun z => (coeff_v (Δ a μ) z c).symm
      rw [← he]
      exact AnalyticAt.comp (f := fun z : G1Q => h4ReferenceSkyPhaseV1 z 1) hDer (axis_analytic q)
    have hJp := half_form_equation isOpen_ball isOpen_ball (fun c => hRestrict (hχC c))
      hJs (fun a ha q hq => hJdet a ha μ hμ q hq) hV_ana
      (fun a ha q hq c => (hχPDE a ha μ hμ q hq c).deriv)
    refine ⟨isOpen_ball,mem_ball_self hrpos,hDstar,isOpen_ball,isOpen_ball,isOpen_ball,isOpen_ball,
      ball_subset_ball hr₀₁.le,ball_subset_ball hr₁₂.le,ball_subset_ball hr₂B.le,
      fun c => hRestrict (hχC c),fun c => hRestrict (hηC c),hLs,hJs,
      fun a ha => (hPairs a ha μ hμ).1,fun a ha => (hPairs a ha μ hμ).2.1,
      fun a ha => (hPairs a ha μ hμ).2.2,
      fun a ha q hq => ⟨div_ne_zero (hPDE a (hDA ha) μ hμ.1.1 q (hBVa hq)).1 (hKN a ha μ hμ q hq),
        hJdet a ha μ hμ q hq⟩,?_,?_⟩
    · intro q hq
      have hχ₀ := hInit0 μ hμ q hq
      have hS := (hxB 0 (mem_ball_self hrpos) μ hμ q hq).1
      have hx0 : x 0 μ = x₀ := by simp [x]
      have hD0 : detF (x 0 μ,q) = 1 := by
        rw [hx0]
        exact hDet0 q (by simpa only [hx0] using hS)
      refine ⟨hχ₀,?_,?_⟩
      · change k 0 μ q / k 0 μ (χ 0 μ q) = 1
        rw [hχ₀,div_self (hPDE 0 hA0 μ hμ.1.1 q (hBVa hq)).1]
      · change root (detF (x 0 μ,q)) = 1
        rw [hD0,hroot.1]
    · intro a ha q hq
      have hf (y : G1Q) (hy : y ∈ Va) := hK0 μ hμ y hy
      have hX := hXs (a,q) ⟨ha,hq⟩
      have hK := hKs (a,q) ⟨ha,hq⟩
      have hta : AnalyticAt ℂ (fun s : ℂ => (s,q)) a := analyticAt_id.prod analyticAt_const
      have hqa : AnalyticAt ℂ (fun z : G1Q => (a,z)) q := analyticAt_const.prod analyticAt_id
      refine ⟨fun c => (hχPDE a ha μ hμ q hq c).deriv,?_,hJp a ha q hq⟩
      exact transport_scale_ratio (hX.comp (f := fun s : ℂ => (s,q)) hta)
        (hX.comp (f := fun z : G1Q => (a,z)) hqa) (hK.comp (f := fun s : ℂ => (s,q)) hta)
        (hK.comp (f := fun z : G1Q => (a,z)) hqa)
        (hf _ (hχVa a ha μ hμ q hq)) (hKN a ha μ hμ q hq)
        (hχPDE a ha μ hμ q hq) (hPDE a (hDA ha) μ hμ.1.1 q (hBVa hq)).2.2.2
  have hCollar (a : ℂ) (ha : a ∈ D) (μ : MPt) (hμ : μ ∈ Ω') :
      ∀ q ∈ L₂, χ a μ q ∈ V₀ ∧ η a μ q ∈ V₀ := fun q hq =>
    h20 _ ⟨ball_subset_ball (hs₀₁.le.trans hs₁₂.le) (hxSmall a ha μ hμ),hq⟩
  have hSmall (μ : MPt) (hμ : μ ∈ Ω') :
      g2IsTangentConeFlow D L₀ L₁ L₂ V_B (fun a => Δ a μ)
        (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ) := by
    obtain ⟨hDo,hD0,hStar,_,_,_,hVBo,_,_,_,hχa,hηa,hla,hJa,_,_,hi,hNZ,hInit0,hODE⟩ :=
      hFlow μ hμ
    have hs₂₂ : s₂ ≤ r₂ := hs₂₀.le.trans (hr₀₁.le.trans hr₁₂.le)
    refine ⟨hDo,hD0,hStar,isOpen_ball,isOpen_ball,isOpen_ball,hVBo,ball_subset_ball hs₀₁.le,
      ball_subset_ball hs₁₂.le,ball_subset_ball (hs₂₂.trans hr₂B.le),hχa,hηa,hla,hJa,?_,?_,?_,
      hNZ,hInit0,hODE⟩
    · intro a ha q hq
      exact hs01 _ ⟨hxSmall a ha μ hμ,hq⟩
    · intro a ha q hq
      exact hs12 _ ⟨ball_subset_ball hs₀₁.le (hxSmall a ha μ hμ),hq⟩
    · intro a ha q hq
      exact hi a ha q (ball_subset_ball hs₂₂ hq)
  refine ⟨r,Ω',r₀,r₁,r₂,rB,s₀,s₁,s₂,χ,η,lam,J,hr,hrR,hΩ',hμ₀,fun _ h => h.1.1,
    fun _ h => h.1.2,hs₀,hs₀₁,hs₁₂,hs₂₀,hr₀₁,hr₁₂,hr₂B,
    hTube _ hrB (min_le_right _ _),hKeep,fun c => ⟨hχC c,hηC c⟩,hlamA,hJA,hFlow,hSmall,
    fun a ha μ hμ q hq => (hCollar a ha μ hμ q hq).1,?_⟩
  intro a ha μ hμ q hq
  have hc := hχH a ha μ hμ q hq
  have hP := hPDE a (hDA ha) μ hμ.1.1 q (hBVa hq)
  refine ⟨hP.1,?_,rfl⟩
  intro t ht
  rw [hc]
  exact hP.2.1 t ht

end ProjectiveTwistorEinsteinGerms.Cards
