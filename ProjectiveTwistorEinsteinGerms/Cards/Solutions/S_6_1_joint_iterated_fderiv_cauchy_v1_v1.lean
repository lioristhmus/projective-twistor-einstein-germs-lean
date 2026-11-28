module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_joint_iterated_fderiv_cauchy_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Topology
open scoped BigOperators

private theorem jifc_vectorCauchyFDerivBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} {r C : ℝ}
    (hr : 0 < r) (hd : DifferentiableOn ℂ f (Metric.closedBall x r))
    (hb : ∀ y ∈ Metric.closedBall x r, ‖f y‖ ≤ C) : ‖fderiv ℂ f x‖ ≤ C / r := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb x (Metric.mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hC hr.le) fun v hv => ?_
  have hv0 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let L : ℂ → E := fun z => x + z • v
  have hL (z : ℂ) : HasDerivAt L v z := by
    simpa only [L, one_smul] using (((hasDerivAt_id' z).smul_const v).const_add x)
  have hmaps : MapsTo L (Metric.closedBall 0 (r / ‖v‖)) (Metric.closedBall x r) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖x + z • v - x‖ ≤ r
    rw [add_sub_cancel_left, norm_smul]
    exact (le_div_iff₀ hv0).mp hz
  have hdiff : DifferentiableOn ℂ (f ∘ L) (Metric.closedBall 0 (r / ‖v‖)) :=
    hd.comp (fun z _ => (hL z).differentiableAt.differentiableWithinAt) hmaps
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hr hv0)
    (hdiff.diffContOnCl_ball subset_rfl) (fun z hz => hb _ (hmaps (Metric.sphere_subset_closedBall hz)))
  have hf := hd.differentiableAt (Metric.closedBall_mem_nhds x hr)
  have hderiv := (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hL 0) (by simp [L])).deriv
  rw [hderiv, div_div_eq_mul_div] at hbound
  calc
    ‖fderiv ℂ f x v‖ ≤ C * ‖v‖ / r := hbound
    _ = (C / r) * ‖v‖ := by ring

private theorem jifc_orderedCauchyBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M s : ℝ) (hs : 0 < s)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) :
    ∀ k : ℕ, ∀ y : E, dist y x ≤ R - k * s → ∀ v : Fin k → E,
      ‖iteratedFDeriv ℂ k f y v‖ ≤ M * (s⁻¹) ^ k * ∏ i, ‖v i‖ := by
  intro k
  induction k with
  | zero =>
    intro y hy v
    rw [iteratedFDeriv_zero_apply, pow_zero, mul_one, Fin.prod_univ_zero, mul_one]
    exact hM y (Metric.mem_closedBall.mpr (by simpa only [Nat.cast_zero, zero_mul, sub_zero] using hy))
  | succ k ih =>
    intro y hy v
    have hks : (0 : ℝ) ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
    rw [Nat.cast_succ] at hy
    have hyΩ : y ∈ Ω := hR (Metric.mem_closedBall.mpr (by nlinarith))
    have hdk : ∀ z ∈ Ω, DifferentiableAt ℂ (iteratedFDeriv ℂ k f) z := fun z hz =>
      ((hf.iteratedFDeriv k) z hz).differentiableAt
    have hdist : ∀ z ∈ Metric.closedBall y s, dist z x ≤ R - k * s := by
      intro z hz
      nlinarith [dist_triangle z y x, Metric.mem_closedBall.mp hz]
    have hsub : Metric.closedBall y s ⊆ Ω := fun z hz =>
      hR (Metric.mem_closedBall.mpr (by linarith [hdist z hz]))
    have hgd : DifferentiableOn ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v))
        (Metric.closedBall y s) := fun z hz =>
      ((hdk z (hsub hz)).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
    have hgb : ∀ z ∈ Metric.closedBall y s, ‖iteratedFDeriv ℂ k f z (Fin.tail v)‖ ≤
        M * (s⁻¹) ^ k * ∏ i, ‖Fin.tail v i‖ := fun z hz => ih z (hdist z hz) (Fin.tail v)
    have hnorm := jifc_vectorCauchyFDerivBound hs hgd hgb
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply (hdk y hyΩ)]
    calc
      _ ≤ ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y‖ * ‖v 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (s⁻¹) ^ k * (∏ i, ‖Fin.tail v i‖) / s * ‖v 0‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = M * (s⁻¹) ^ (k + 1) * ∏ i, ‖v i‖ := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.tail]
        rw [div_eq_mul_inv]
        ring

private theorem jifc_pointBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M : ℝ) (hR₀ : 0 < R) (hM₀ : 0 ≤ M)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) (d : ℕ) :
    ‖iteratedFDeriv ℂ d f x‖ ≤ M * (((d + 1 : ℕ) : ℝ) / R) ^ d := by
  let s : ℝ := R / ((d + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hinv : s⁻¹ = ((d + 1 : ℕ) : ℝ) / R := by dsimp [s]; rw [inv_div]
  rw [← hinv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v =>
    jifc_orderedCauchyBound hf x R M s hs hR hM d x ?_ v
  rw [dist_self, sub_nonneg]
  dsimp [s]
  rw [mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_succ]
  nlinarith

private theorem jifc_compactMargin {P : Type*} [NormedAddCommGroup P]
    {base retained : Set P} (hBase : IsOpen base) (hComp : IsCompact retained)
    (hSub : retained ⊆ base) :
    ∃ δP : ℝ, 0 < δP ∧ ∀ p ∈ retained, Metric.closedBall p δP ⊆ base := by
  have hBall : ∀ x : retained, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 (2 * r) ⊆ base := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hBase x.1 (hSub x.2)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsub
  choose r hrPos hrSub using hBall
  have hCover : retained ⊆ ⋃ x : retained, Metric.ball x.1 (r x) := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrPos ⟨p, hp⟩)⟩
  obtain ⟨t, ht⟩ := hComp.elim_finite_subcover (fun x : retained => Metric.ball x.1 (r x))
    (fun x => Metric.isOpen_ball) hCover
  by_cases hEmpty : t.Nonempty
  · let δ : ℝ := (t.image fun x => r x / 2).min' (hEmpty.image _)
    have hδPos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact half_pos (hrPos x)
    refine ⟨δ, hδPos, fun p hp z hz => ?_⟩
    rcases Set.mem_iUnion₂.mp (ht hp) with ⟨x, hxt, hpx⟩
    have hδle : δ ≤ r x / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxt)
    have hzx : dist z x.1 < 2 * r x := by
      have h1 : dist z p ≤ δ := Metric.mem_closedBall.mp hz
      have h2 : dist p x.1 < r x := Metric.mem_ball.mp hpx
      have h3 : dist z x.1 ≤ dist z p + dist p x.1 := dist_triangle z p x.1
      have hrx : 0 < r x := hrPos x
      linarith
    exact hrSub x (Metric.mem_ball.mpr hzx)
  · refine ⟨1, zero_lt_one, fun p hp => ?_⟩
    rcases Set.mem_iUnion₂.mp (ht hp) with ⟨x, hxt, _⟩
    exact (hEmpty ⟨x, hxt⟩).elim

theorem S_6_1_joint_iterated_fderiv_cauchy_v1_v1 : T_6_1_joint_iterated_fderiv_cauchy_v1 := by
  intro P Y F _ _ _ _ _ _ _ base retained Tb Tin V_outer V_inner δY M f
    hBase hComp hSub hTbTin hδY hM hMarginY hAn hBound d
  obtain ⟨δP, hδP, hMarginP⟩ := jifc_compactMargin hBase hComp hSub
  let δEps : ℝ := (Tin - Tb) / 2
  have hδEps : 0 < δEps := by dsimp [δEps]; linarith
  let δSlice : ℝ := min δEps δY
  have hδSlice : 0 < δSlice := lt_min hδEps hδY
  let δJoint : ℝ := min δP δSlice
  have hδJoint : 0 < δJoint := lt_min hδP hδSlice
  let Cd : ℝ := M * (((d + 1 : ℕ) : ℝ) / δJoint) ^ d
  have hCd0 : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hMono : (((d + 1 : ℕ) : ℝ) / δSlice) ^ d ≤ (((d + 1 : ℕ) : ℝ) / δJoint) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hδJoint (min_le_right _ _)
  refine ⟨Cd, hCd0, ?_, ?_⟩
  -- (1) Slice-uniform bound over base × closedBall 0 Tb × V_inner
  · intro p hp ε hε y hy
    let fp : ℂ × Y → F := fun v => f ((p, v.1), v.2)
    have hfpAn : AnalyticOnNhd ℂ fp (Metric.ball (0 : ℂ) Tin ×ˢ V_outer) := fun v hv =>
      AnalyticAt.comp (g := f) (f := fun w : ℂ × Y => ((p, w.1), w.2))
        (hAn ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩)
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
    have hClosedSub : Metric.closedBall (ε, y) δSlice ⊆ Metric.ball (0 : ℂ) Tin ×ˢ V_outer := by
      intro v hv
      have hdist : ‖v - (ε, y)‖ ≤ δSlice := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
      have h1 : ‖v.1 - ε‖ ≤ δEps := (norm_fst_le (v - (ε, y))).trans (hdist.trans (min_le_left _ _))
      have h2 : ‖v.2 - y‖ ≤ δY := (norm_snd_le (v - (ε, y))).trans (hdist.trans (min_le_right _ _))
      refine ⟨?_, hMarginY y hy (by simpa only [Metric.mem_closedBall, dist_eq_norm] using h2)⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hεN : ‖ε‖ ≤ Tb := by simpa only [Metric.mem_closedBall, dist_zero_right] using hε
      have htri := norm_add_le (v.1 - ε) ε
      rw [sub_add_cancel] at htri
      dsimp [δEps] at h1
      linarith
    have hEst := jifc_pointBound hfpAn (ε, y) δSlice M hδSlice hM hClosedSub
      (fun v hv => hBound p hp v.1 (hClosedSub hv).1 v.2 (hClosedSub hv).2) d
    exact hEst.trans (mul_le_mul_of_nonneg_left hMono hM)
  -- (2) Full joint bound over retained × closedBall 0 Tb × V_inner
  · intro q hq y hy
    have hClosedSub : Metric.closedBall (q, y) δJoint ⊆
        (base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ V_outer := by
      intro v hv
      have hdist : ‖v - (q, y)‖ ≤ δJoint := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
      have hqdist : ‖v.1 - q‖ ≤ δJoint := (norm_fst_le (v - (q, y))).trans hdist
      have hpdist : ‖v.1.1 - q.1‖ ≤ δP :=
        (norm_fst_le (v.1 - q)).trans (hqdist.trans (min_le_left _ _))
      have hed : ‖v.1.2 - q.2‖ ≤ δEps :=
        (norm_snd_le (v.1 - q)).trans (hqdist.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hyd : ‖v.2 - y‖ ≤ δY :=
        (norm_snd_le (v - (q, y))).trans (hdist.trans ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨⟨hMarginP q.1 hq.1 (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hpdist),
        ?_⟩, hMarginY y hy (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hyd)⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hεN : ‖q.2‖ ≤ Tb := by simpa only [Metric.mem_closedBall, dist_zero_right] using hq.2
      have htri := norm_add_le (v.1.2 - q.2) q.2
      rw [sub_add_cancel] at htri
      dsimp [δEps] at hed
      linarith
    exact jifc_pointBound hAn (q, y) δJoint M hδJoint hM hClosedSub
      (fun v hv => hBound v.1.1 (hClosedSub hv).1.1 v.1.2 (hClosedSub hv).1.2 v.2 (hClosedSub hv).2) d

end ProjectiveTwistorEinsteinGerms.Cards
