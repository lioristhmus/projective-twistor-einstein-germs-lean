module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft5_nine_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields FixedTangent Amplitude Filter Metric Matrix
open scoped Topology

private theorem ft5nd_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft5nd_unpack_transpose (u : Fin 10 → ℂ) : (trialUnpack u)ᵀ = trialUnpack u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private theorem ft5nd_aux_symm (f : ℂ → MPt → K5Dir → ℂ) (ε : ℂ) (x : MPt) (a b : Index) :
    trialMetricOfGraph f ε x a b = trialMetricOfGraph f ε x b a := by
  show (trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹ a b =
    (trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹ b a
  rw [← Matrix.transpose_apply ((trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹) b a,
    Matrix.transpose_nonsing_inv, ft5nd_unpack_transpose]

private theorem ft5nd_nineSystemSample {K : Type} [CommRing K] (ell : Fin 9 → Fin 4 → K)
    (j : Fin 9) :
    nineDirectionSystem ell j.castSucc = nineQuadRow (ell j) := by
  fin_cases j <;> rfl

private theorem ft5nd_nineSystemAtFlat (ell : Fin 9 → Fin 4 → ℂ)
    (h : ∀ k a, ell k a = algebraMap ℚ ℂ (nineFlatCovectors k a)) :
    nineDirectionSystem ell = (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
  funext i j
  change nineDirectionSystem ell i j = algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors i j)
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) j =
      algebraMap ℚ ℂ ((![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℚ) j)
    fin_cases j <;> norm_num
  · rw [ft5nd_nineSystemSample, ft5nd_nineSystemSample]
    fin_cases j <;> simp [nineQuadRow, h]

private def ft5ndFlatAnswer : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]

private theorem ft5nd_unpackFlat : trialUnpack ft5ndFlatAnswer = metric := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [trialUnpack, trialMetricSpinIndex, ft5ndFlatAnswer, metric, epsilonLower]

private theorem ft5nd_flatSolves :
    ((algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors)).mulVec ft5ndFlatAnswer =
      nineTraceRhs := by
  change Matrix.mulVec (fun i j => algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors i j))
    ft5ndFlatAnswer = nineTraceRhs
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, nineDirectionSystem, nineFlatCovectors,
    nineDirectionGrid, nineQuadRow, nineTraceRhs, ft5ndFlatAnswer, Fin.sum_univ_succ] <;> rfl

private theorem ft5nd_aux_flat (gridRight : T_5_2_nine_grid_right_inverse)
    (f : ℂ → MPt → K5Dir → ℂ) (x : MPt)
    (flat : ∀ j i, nineSpinEntries (nineGraphCovectors (f 0) x j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) :
    trialMetricOfGraph f 0 x = metric := by
  let b₀ : ℂ × MPt := (0, x)
  have atFlat : trialNineDirectionSystem f b₀ = _ := ft5nd_nineSystemAtFlat _ flat
  have unit : (trialNineDirectionSystem f b₀).det ≠ 0 := by
    rw [atFlat, ← RingHom.map_det]
    exact ((Matrix.isUnit_det_of_right_inverse gridRight).map (algebraMap ℚ ℂ)).ne_zero
  have flatS : trialNineDirectionCoefficients f b₀ = ft5ndFlatAnswer := by
    unfold trialNineDirectionCoefficients
    rw [← ft5nd_flatSolves, ← atFlat, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr unit), Matrix.one_mulVec]
  change (trialUnpack (trialNineDirectionCoefficients f b₀))⁻¹ = metric
  rw [flatS, ft5nd_unpackFlat]
  exact Matrix.inv_eq_right_inv metric_mul_self

private theorem ft5nd_jetLift_eq_sum (basic : T_5_jet_coeff_basic) (M : ℕ) (a : JetAlgebra M)
    (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact (basic M).2.2.1 a k hk

private theorem ft5nd_polyLift_analyticAt (basic : T_5_jet_coeff_basic) (osgood : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (0, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => ft5nd_jetLift_eq_sum basic M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    osgood E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => jetCoeff M (f p.2) l) (0, z) :=
    AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := fun p : ℂ × E => p.2) hc
      analyticAt_snd
  have h2 : AnalyticAt ℂ (fun p : ℂ × E => p.1 ^ l) (0, z) := analyticAt_fst.pow l
  exact h1.mul h2

private theorem ft5nd_jetTrunc_holomorphicOn (coeffForm : T_6_jet_coeff_trunc_formula)
    (ampDeriv : T_6_amp_coeff_spatial_deriv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (F : ℂ × E → ℂ) (hF : ∀ x ∈ U, AnalyticAt ℂ F (0, x)) (N : ℕ) :
    JetHolomorphicOn N (fun x => jetTrunc N (fun ε => F (ε, x))) U := by
  intro k x hx
  have hform : ∀ y, jetCoeff N (jetTrunc N (fun ε => F (ε, y))) k =
      if k ≤ N then ampTaylorCoeff (fun ε => F (ε, y)) k else 0 :=
    fun y => coeffForm N _ k
  by_cases hk : k ≤ N
  · have hfun : (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε, y))) k) =
        fun y => ampTaylorCoeff (fun ε => F (ε, y)) k :=
      funext fun y => by rw [hform y]; simp [hk]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hF x hx).eventually_analyticAt
    have hA : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball x δ) := by
      intro y hy
      rw [ball_prod_same] at hy
      exact hball hy
    have hc : AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x :=
      (ampDeriv E (Metric.ball x δ) δ F Metric.isOpen_ball hδ hA).1 k x
        (Metric.mem_ball_self hδ)
    show DifferentiableWithinAt ℂ (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε, y))) k) U x
    rw [hfun]
    exact hc.differentiableAt.differentiableWithinAt
  · have hfun : (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε, y))) k) = fun _ => (0 : ℂ) :=
      funext fun y => by rw [hform y]; simp [hk]
    show DifferentiableWithinAt ℂ (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε, y))) k) U x
    rw [hfun]
    exact differentiableWithinAt_const 0

theorem S_5_ft5_nine_density_v1_v1
    (trialMet : T_5_moser_trial_metric_v1)
    (gridRight : T_5_2_nine_grid_right_inverse)
    (liftJet : T_6_jet_trunc_lift)
    (osgood : T_holo_osgood)
    (basic : T_5_jet_coeff_basic)
    (jetLiftT : T_5_jet_lift)
    (coeffForm : T_6_jet_coeff_trunc_formula)
    (ampDeriv : T_6_amp_coeff_spatial_deriv) :
    T_5_ft5_nine_density_v1 := by
  have hPointClause : ∀ {M : ℕ} (C : GenerationStage M),
      (∀ i j, IsOpen (C.overlap i j)) →
      (∀ i j q, JetHolomorphicOn M (fun z => C.point i j z q) (C.overlap i j)) →
      ∀ i j, ∀ z ∈ C.overlap i j, ∀ q : Fin 5,
        AnalyticAt ℂ (fun p : ℂ × P9Pt => jetLift M (C.point i j p.2 q) p.1) (0, z) ∧
        C.point i j z q = jetTrunc M (fun ε => jetLift M (C.point i j z q) ε) :=
    fun C hopen hhol i j z hz q =>
      ⟨ft5nd_polyLift_analyticAt basic osgood (hopen i j) (fun w => C.point i j w q) (hhol i j q) hz,
       (liftJet _ (C.point i j z q)).symm⟩
  refine ⟨?_, ?_, hPointClause, ?_, ?_⟩
  · intro f d hol flat hd hd0
    apply Classical.epsilon_spec (p := fun r : ℝ => 0 < r ∧ ∀ ρ : ℝ, ρ ≤ r →
      (∀ᶠ e in 𝓝 (0 : ℂ), IsNineDirectionMetric ρ (f e) (trialMetricOfGraph f e)) ∧
      (∀ x ∈ ball (0 : MPt) ρ, ∀ (M : ℕ) (a b : Index),
        jetTrunc M (fun ε => trialMetricOfGraph f ε x a b) =
          jetTrunc M (fun ε => d ε x ^ 2 * ft5RawOfAux f d ε x a b)) ∧
      (∀ x ∈ ball (0 : MPt) ρ, ∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => ft5RawOfAux f d p.1 p.2 a b) (0, x)) ∧
      ∀ (ε : ℂ) (x : MPt) (a b : Index), ft5RawOfAux f d ε x a b = ft5RawOfAux f d ε x b a)
    obtain ⟨-, hA, r₁, hr₁, hnine⟩ := trialMet f hol flat
    have hAev : ∀ᶠ b in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a c : Index,
        AnalyticAt ℂ (fun b : ℂ × MPt => trialMetricOfGraph f b.1 b.2 a c) b :=
      eventually_all.2 fun a => eventually_all.2 fun c => (hA a c).eventually_analyticAt
    have hdev : ∀ᶠ b in 𝓝 ((0 : ℂ), (0 : MPt)),
        AnalyticAt ℂ (fun b : ℂ × MPt => d b.1 b.2) b ∧ d b.1 b.2 ≠ 0 :=
      hd.eventually_analyticAt.and (hd.continuousAt.eventually_ne hd0)
    obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhds_iff.1 (hAev.and hdev)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ρ hρ => ⟨?_, ?_, ?_, ?_⟩⟩
    · filter_upwards [hnine] with e he
      intro x hx
      exact he x (ball_subset_ball (hρ.trans (min_le_left _ _)) hx)
    · intro x hx M a b
      have hx2 : dist x 0 < r₂ := lt_of_lt_of_le (mem_ball.1 hx) (hρ.trans (min_le_right _ _))
      apply ft5nd_jetTrunc_congr
      filter_upwards [ball_mem_nhds (0 : ℂ) hr₂] with ε hε
      have hm : ((ε, x) : ℂ × MPt) ∈ ball ((0 : ℂ), (0 : MPt)) r₂ := by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt (mem_ball.1 hε) hx2
      have hne : d ε x ≠ 0 := (hball hm).2.2
      simp only [ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hne), one_mul]
    · intro x hx a b
      have hx2 : dist x 0 < r₂ := lt_of_lt_of_le (mem_ball.1 hx) (hρ.trans (min_le_right _ _))
      have hm : ((0 : ℂ), x) ∈ ball ((0 : ℂ), (0 : MPt)) r₂ := by
        rw [mem_ball, Prod.dist_eq, dist_self]
        exact max_lt hr₂ hx2
      obtain ⟨hAx, hdx, hne⟩ := hball hm
      have h : AnalyticAt ℂ (fun p : ℂ × MPt =>
          (d p.1 p.2 ^ 2)⁻¹ * trialMetricOfGraph f p.1 p.2 a b) (0, x) :=
        ((hdx.pow 2).inv (pow_ne_zero 2 hne)).mul (hAx a b)
      simpa only [ft5RawOfAux, Matrix.smul_apply, smul_eq_mul] using h
    · intro ε x a b
      simp only [ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]
      rw [ft5nd_aux_symm f ε x a b]
  · intro f d hflat hd
    filter_upwards [hflat, hd] with x hx hdx
    simp only [ft5RawOfAux, hdx, inv_one, one_smul]
    exact ft5nd_aux_flat gridRight f x hx
  · intro M C hopen hhol R h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro i j z hz q
    dsimp only [ft4PolyReadout, ft4SubstTransition, ft4PolyTransition]
    exact hPointClause C hopen hhol i j z hz q
  · intro N C R h x hx
    obtain ⟨_, _, hinc, hA, _⟩ := h
    obtain ⟨_, _, _, hden, _, _⟩ := hinc
    have hhol : JetHolomorphicOn N C.density (Metric.ball (0 : MPt) R.pointRadius) := by
      intro k
      have h0 := ft5nd_jetTrunc_holomorphicOn coeffForm ampDeriv
        (U := Metric.ball (0 : MPt) R.pointRadius)
        (fun p : ℂ × MPt => R.lift.density p.1 p.2) (fun y hy => (hA y hy).1) N k
      refine h0.congr fun y hy => ?_
      show jetCoeff N (C.density y) k = jetCoeff N (jetTrunc N (fun ε => R.lift.density ε y)) k
      rw [(hden y hy).1]
    exact ⟨ft5nd_polyLift_analyticAt basic osgood Metric.isOpen_ball
        (fun y => jetCoeffLift N (C.density y))
        ((jetLiftT N).2.2.2.2.2.2 MPt _ C.density hhol) hx,
      liftJet (N + 1) (jetCoeffLift N (C.density x))⟩

end ProjectiveTwistorEinsteinGerms.Cards
