module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_trial_schouten_zero_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft5_nine_density_v1
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter
open ActualMetricCovariantSlotCommutator MultiParameterNativeJets
open scoped Topology BigOperators

private theorem ft14sz_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft14sz_jetTrunc_const (ringJet : T_6_jet_trunc_ring_hom) (M : ℕ) (c : ℂ) :
    jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (ringJet M (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c

private theorem ft14sz_jetTrunc_add (ringJet : T_6_jet_trunc_ring_hom) (M : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  (ringJet M f g hf hg).1

private theorem ft14sz_jetTrunc_mul (ringJet : T_6_jet_trunc_ring_hom) (M : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (ringJet M f g hf hg).2.1

private theorem ft14sz_jetTrunc_neg (ringJet : T_6_jet_trunc_ring_hom) (M : ℕ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f := by
  have h1 : (fun ε => -f ε) = fun ε => (-1 : ℂ) * f ε := funext fun ε => by ring
  rw [h1, ft14sz_jetTrunc_mul ringJet M analyticAt_const hf, ft14sz_jetTrunc_const ringJet,
    map_neg, map_one, neg_one_mul]

private theorem ft14sz_jetTrunc_sub (ringJet : T_6_jet_trunc_ring_hom) (M : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have h1 : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun ε => sub_eq_add_neg _ _
  have hgn : AnalyticAt ℂ (fun ε => -g ε) 0 := hg.fun_neg
  rw [h1, ft14sz_jetTrunc_add ringJet M hf hgn, ft14sz_jetTrunc_neg ringJet M hg, sub_eq_add_neg]

private theorem ft14sz_jetTrunc_div_const (ringJet : T_6_jet_trunc_ring_hom) (M : ℕ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    jetTrunc M (fun ε => f ε / c) = jetTrunc M f * algebraMap ℂ (JetAlgebra M) c⁻¹ := by
  have h1 : (fun ε => f ε / c) = fun ε => f ε * c⁻¹ := funext fun ε => div_eq_mul_inv _ _
  rw [h1, ft14sz_jetTrunc_mul ringJet M hf analyticAt_const, ft14sz_jetTrunc_const ringJet]

private theorem ft14sz_jetTrunc_sum (ringJet : T_6_jet_trunc_ring_hom) (M : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    jetTrunc M (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc M (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [ft14sz_jetTrunc_const ringJet, map_zero]
  | insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : AnalyticAt ℂ (fun ε => ∑ i ∈ s, f i ε) 0 :=
      Finset.analyticAt_fun_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have e : (fun ε => ∑ i ∈ insert a s, f i ε) = fun ε => f a ε + ∑ i ∈ s, f i ε :=
      funext fun ε => Finset.sum_insert ha
    rw [e, ft14sz_jetTrunc_add ringJet M hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem ft14sz_geom_sum {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (1 - u) * ∑ k ∈ Finset.range m, u ^ k = 1 - u ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem ft14sz_isUnit_of_residue_ne_zero (basic : T_5_jet_coeff_basic) (N : ℕ)
    {a : JetAlgebra N} (h : residue N a ≠ 0) : IsUnit a := by
  have hpoly : coefficientPolynomial N a =
      ∑ l ∈ Finset.range (N + 1), Polynomial.C (jetCoeff N a l) * Polynomial.X ^ l := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < N + 1
    · rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
        rfl
      · intro l _ hlk
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hlk.symm, ↓reduceIte, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.2 hk) hmem
    · have hk' : N < k := by omega
      rw [Finset.sum_eq_zero]
      · exact (basic N).2.2.1 a k hk'
      · intro l hl
        have hlk : k ≠ l := by
          have := Finset.mem_range.1 hl
          omega
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hlk, ↓reduceIte, mul_zero]
  have ha_sum : a = ∑ l ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (jetCoeff N a l) * parameter N ^ l := by
    conv_lhs => rw [← coefficientPolynomial_represents N a, hpoly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow]
    rfl
  rw [Finset.sum_range_succ', pow_zero, mul_one] at ha_sum
  have hres0 : jetCoeff N a 0 = residue N a := by
    have hr := congrArg (residue N) ha_sum
    rw [map_add, map_sum] at hr
    have hz : ∑ x ∈ Finset.range N,
        residue N (algebraMap ℂ (JetAlgebra N) (jetCoeff N a (x + 1)) * parameter N ^ (x + 1)) =
        0 := Finset.sum_eq_zero fun x _ => by
      rw [map_mul, map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero x), mul_zero]
    rw [hz, zero_add] at hr
    have hc : residue N (algebraMap ℂ (JetAlgebra N) (jetCoeff N a 0)) = jetCoeff N a 0 := by
      simpa using (residue N).commutes (jetCoeff N a 0)
    exact (hr.trans hc).symm
  let c : ℂ := residue N a
  let rest : JetAlgebra N := ∑ x ∈ Finset.range N,
      algebraMap ℂ (JetAlgebra N) (jetCoeff N a (x + 1)) * parameter N ^ x
  have ha_decomp : a = algebraMap ℂ (JetAlgebra N) c + parameter N * rest := by
    rw [ha_sum, hres0, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ']
    ring
  let u : JetAlgebra N := -(algebraMap ℂ (JetAlgebra N) c⁻¹) * (parameter N * rest)
  have hu_pow : u ^ (N + 1) = 0 := by
    show (-(algebraMap ℂ (JetAlgebra N) c⁻¹) * (parameter N * rest)) ^ (N + 1) = 0
    rw [mul_pow, mul_pow, parameter_pow_succ, zero_mul, mul_zero]
  have ha_fac : a = algebraMap ℂ (JetAlgebra N) c * (1 - u) := by
    rw [ha_decomp]
    show algebraMap ℂ (JetAlgebra N) c + parameter N * rest =
      algebraMap ℂ (JetAlgebra N) c *
        (1 - -(algebraMap ℂ (JetAlgebra N) c⁻¹) * (parameter N * rest))
    have hc_inv : algebraMap ℂ (JetAlgebra N) c * algebraMap ℂ (JetAlgebra N) c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h, map_one]
    calc algebraMap ℂ (JetAlgebra N) c + parameter N * rest
        = algebraMap ℂ (JetAlgebra N) c +
            (algebraMap ℂ (JetAlgebra N) c * algebraMap ℂ (JetAlgebra N) c⁻¹) *
              (parameter N * rest) := by rw [hc_inv, one_mul]
      _ = algebraMap ℂ (JetAlgebra N) c *
            (1 - -(algebraMap ℂ (JetAlgebra N) c⁻¹) * (parameter N * rest)) := by ring
  refine isUnit_iff_exists_inv.2
    ⟨algebraMap ℂ (JetAlgebra N) c⁻¹ * ∑ k ∈ Finset.range (N + 1), u ^ k, ?_⟩
  have hgeom := ft14sz_geom_sum u (N + 1)
  rw [hu_pow, sub_zero] at hgeom
  have hc_inv : algebraMap ℂ (JetAlgebra N) c * algebraMap ℂ (JetAlgebra N) c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h, map_one]
  calc a * (algebraMap ℂ (JetAlgebra N) c⁻¹ * ∑ k ∈ Finset.range (N + 1), u ^ k)
      = (algebraMap ℂ (JetAlgebra N) c * algebraMap ℂ (JetAlgebra N) c⁻¹) *
          ((1 - u) * ∑ k ∈ Finset.range (N + 1), u ^ k) := by rw [ha_fac]; ring
    _ = 1 * 1 := by rw [hc_inv, hgeom]
    _ = 1 := one_mul 1

private theorem ft14sz_jetTrunc_mat_mul (ringJet : T_6_jet_trunc_ring_hom)
    {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0) :
    Matrix.of (fun i j => jetTrunc N (fun ε => (A ε * B ε) i j)) =
      Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc N (fun ε => B ε i j)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [ft14sz_jetTrunc_sum ringJet N Finset.univ (fun k ε => A ε i k * B ε k j)
    fun k _ => (hA i k).fun_mul (hB k j)]
  exact Finset.sum_congr rfl fun k _ => ft14sz_jetTrunc_mul ringJet N (hA i k) (hB k j)

private theorem ft14sz_jetTrunc_mat_one (ringJet : T_6_jet_trunc_ring_hom)
    {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ) :
    Matrix.of (fun i j : n => jetTrunc N (fun _ : ℂ => (1 : Matrix n n ℂ) i j)) =
      (1 : Matrix n n (JetAlgebra N)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply]
  rw [ft14sz_jetTrunc_const ringJet]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private theorem ft14sz_jetTrunc_mat_inv_mul (ringJet : T_6_jet_trunc_ring_hom)
    {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ)
    (A : ℂ → Matrix n n ℂ) (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hdet : (A 0).det ≠ 0) :
    Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) *
        Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)) = 1 ∧
      Matrix.of (fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)) *
        Matrix.of (fun i j => jetTrunc N (fun ε => A ε i j)) = 1 := by
  have hAi : ∀ i j, AnalyticAt ℂ (fun ε => (A ε)⁻¹ i j) 0 :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A hA).continuousAt.eventually_ne hdet
  refine ⟨?_, ?_⟩
  · rw [← ft14sz_jetTrunc_mat_mul ringJet N A (fun ε => (A ε)⁻¹) hA hAi,
      ← ft14sz_jetTrunc_mat_one ringJet N]
    ext i j
    simp only [Matrix.of_apply]
    exact ft14sz_jetTrunc_congr N (hdet_ev.mono fun ε hε => by
      dsimp only
      rw [Matrix.mul_nonsing_inv (A ε) (isUnit_iff_ne_zero.2 hε)])
  · rw [← ft14sz_jetTrunc_mat_mul ringJet N (fun ε => (A ε)⁻¹) A hAi hA,
      ← ft14sz_jetTrunc_mat_one ringJet N]
    ext i j
    simp only [Matrix.of_apply]
    exact ft14sz_jetTrunc_congr N (hdet_ev.mono fun ε hε => by
      dsimp only
      rw [Matrix.nonsing_inv_mul (A ε) (isUnit_iff_ne_zero.2 hε)])

private theorem ft14sz_jetTrunc_mat_inv_congr (ringJet : T_6_jet_trunc_ring_hom)
    {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ)
    (A B : ℂ → Matrix n n ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun ε => A ε i j) 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun ε => B ε i j) 0)
    (hdetA : (A 0).det ≠ 0) (hdetB : (B 0).det ≠ 0)
    (heq : ∀ i j, jetTrunc N (fun ε => A ε i j) = jetTrunc N (fun ε => B ε i j)) :
    ∀ i j, jetTrunc N (fun ε => (A ε)⁻¹ i j) = jetTrunc N (fun ε => (B ε)⁻¹ i j) := by
  let jA : Matrix n n (JetAlgebra N) := Matrix.of fun i j => jetTrunc N (fun ε => A ε i j)
  let jAi : Matrix n n (JetAlgebra N) := Matrix.of fun i j => jetTrunc N (fun ε => (A ε)⁻¹ i j)
  let jBi : Matrix n n (JetAlgebra N) := Matrix.of fun i j => jetTrunc N (fun ε => (B ε)⁻¹ i j)
  have hAB : Matrix.of (fun i j => jetTrunc N (fun ε => B ε i j)) = jA := by
    ext i j
    exact (heq i j).symm
  have h1 : jA * jAi = 1 := (ft14sz_jetTrunc_mat_inv_mul ringJet N A hA hdetA).1
  have h2 : jBi * jA = 1 := by
    rw [← hAB]
    exact (ft14sz_jetTrunc_mat_inv_mul ringJet N B hB hdetB).2
  have hinv : jAi = jBi := by
    calc jAi = 1 * jAi := (Matrix.one_mul jAi).symm
      _ = (jBi * jA) * jAi := by rw [h2]
      _ = jBi * (jA * jAi) := Matrix.mul_assoc jBi jA jAi
      _ = jBi * 1 := by rw [h1]
      _ = jBi := Matrix.mul_one jBi
  intro i j
  exact congrFun (congrFun hinv i) j

private theorem ft14sz_jetTrunc_fderiv_congr (ampDeriv : T_6_amp_coeff_spatial_deriv)
    (coeffForm : T_6_jet_coeff_trunc_formula) (N : ℕ) (F G : ℂ × MPt → ℂ) (x : MPt)
    (hF : AnalyticAt ℂ F (0, x)) (hG : AnalyticAt ℂ G (0, x))
    (heq : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y)))
    (w : MPt) :
    jetTrunc N (fun ε => fderiv ℂ (fun y => F (ε, y)) x w) =
      jetTrunc N (fun ε => fderiv ℂ (fun y => G (ε, y)) x w) := by
  have hev_eq : ∀ᶠ p : ℂ × MPt in 𝓝 ((0 : ℂ), x),
      jetTrunc N (fun ε => F (ε, p.2)) = jetTrunc N (fun ε => G (ε, p.2)) :=
    (continuous_snd : Continuous (Prod.snd : ℂ × MPt → MPt)).continuousAt.eventually
      (p := fun y : MPt => jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y))) heq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((hF.eventually_analyticAt.and hG.eventually_analyticAt).and hev_eq)
  have hFA : AnalyticOnNhd ℂ F (ball (0 : ℂ) δ ×ˢ ball x δ) := fun p hp =>
    (hball (by rw [← ball_prod_same]; exact hp)).1.1
  have hGA : AnalyticOnNhd ℂ G (ball (0 : ℂ) δ ×ˢ ball x δ) := fun p hp =>
    (hball (by rw [← ball_prod_same]; exact hp)).1.2
  have hDF := (ampDeriv MPt (ball x δ) δ F isOpen_ball hδ hFA).2
  have hDG := (ampDeriv MPt (ball x δ) δ G isOpen_ball hδ hGA).2
  have hc : ∀ k, k ≤ N →
      ampTaylorCoeff (fun ε => fderiv ℂ (fun y => F (ε, y)) x w) k =
        ampTaylorCoeff (fun ε => fderiv ℂ (fun y => G (ε, y)) x w) k := by
    intro k hk
    have hcoeff_eq : (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) =ᶠ[𝓝 x]
        fun y => ampTaylorCoeff (fun ε => G (ε, y)) k := by
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun y hy => ?_
      have hje := (hball (show ((0 : ℂ), y) ∈ ball ((0 : ℂ), x) δ by
        rw [← ball_prod_same]
        exact Set.mk_mem_prod (mem_ball_self hδ) hy)).2
      have h1 := coeffForm N (fun ε => F (ε, y)) k
      have h2 := coeffForm N (fun ε => G (ε, y)) k
      rw [hje] at h1
      have h12 := h1.symm.trans h2
      simpa only [hk, ↓reduceIte] using h12
    have hd1 := hDF k 1 x (mem_ball_self hδ) (fun _ => w)
    have hd2 := hDG k 1 x (mem_ball_self hδ) (fun _ => w)
    simp only [iteratedFDeriv_one_apply] at hd1 hd2
    have hfd_eq : fderiv ℂ (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) x w =
        fderiv ℂ (fun y => ampTaylorCoeff (fun ε => G (ε, y)) k) x w := by
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hcoeff_eq]
    exact hd1.symm.trans (hfd_eq.trans hd2)
  unfold jetTrunc jetTruncPoly
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [hc k (Nat.le_of_lt_succ (Finset.mem_range.1 hk))]

private theorem ft14sz_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt} (hf : DifferentiableAt ℂ f x)
    (a : Index) : coordPartial a f x = fderiv ℂ f x (Pi.single a 1) := by
  have he : (fun t : ℂ => shift x a t) = fun t => x + t • Pi.single a (1 : ℂ) := by
    funext t j
    by_cases hj : j = a
    · subst hj; simp [shift]
    · simp [shift, hj]
  have h0 : x + (0 : ℂ) • Pi.single a (1 : ℂ) = x := by simp
  have h1 := hf.hasFDerivAt
  rw [← h0] at h1
  have hcomp := h1.comp_hasDerivAt 0
    (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : MPt)).const_add x)
  simpa only [coordPartial, he, Function.comp_def, id_eq, h0, one_smul] using hcomp.deriv

private theorem ft14sz_jetTrunc_coordPartial_congr (ampDeriv : T_6_amp_coeff_spatial_deriv)
    (coeffForm : T_6_jet_coeff_trunc_formula) (N : ℕ) (F G : ℂ × MPt → ℂ) (x : MPt)
    (hF : AnalyticAt ℂ F (0, x)) (hG : AnalyticAt ℂ G (0, x))
    (heq : ∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y)))
    (a : Index) :
    jetTrunc N (fun ε => coordPartial a (fun y => F (ε, y)) x) =
      jetTrunc N (fun ε => coordPartial a (fun y => G (ε, y)) x) := by
  have hFε : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun y => F (ε, y)) x := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ F (ε, x) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hF.eventually_analyticAt
    exact h1.mono fun ε hε =>
      DifferentiableAt.comp (g := F) (f := fun y : MPt => (ε, y)) x hε.differentiableAt
        ((differentiableAt_const ε).prodMk differentiableAt_id)
  have hGε : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun y => G (ε, y)) x := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ G (ε, x) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hG.eventually_analyticAt
    exact h1.mono fun ε hε =>
      DifferentiableAt.comp (g := G) (f := fun y : MPt => (ε, y)) x hε.differentiableAt
        ((differentiableAt_const ε).prodMk differentiableAt_id)
  have h1 := ft14sz_jetTrunc_congr N (hFε.mono fun ε hε => ft14sz_coordPartial_eq_fderiv hε a)
  have h2 := ft14sz_jetTrunc_congr N (hGε.mono fun ε hε => ft14sz_coordPartial_eq_fderiv hε a)
  exact h1.trans
    ((ft14sz_jetTrunc_fderiv_congr ampDeriv coeffForm N F G x hF hG heq (Pi.single a 1)).trans
      h2.symm)

private theorem ft14sz_raised_joint (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point =>
      raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub
    (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem ft14sz_curvature_joint (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c d : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point =>
      curvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c d) u := by
  unfold curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun m _ =>
    (reg d m).fun_mul (ft14sz_raised_joint g u reg det a b c m)

private theorem ft14sz_ricci_joint (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b : Index) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationRicci (g y.1) y.2 a b) u := by
  unfold generationRicci WaveMetricGeometry.ricci
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det i j).fun_mul
        (ft14sz_curvature_joint g u reg det i a b j)

private theorem ft14sz_trace_joint (g : ℂ → MetricField) (u : ℂ × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0) :
    AnalyticAt ℂ (fun y : ℂ × Point => generationEinsteinTrace (g y.1) y.2) u := by
  unfold generationEinsteinTrace
  exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g reg det a b).fun_mul
        (ft14sz_ricci_joint g u reg det a b)).div_const

private theorem ft14sz_slice_analytic {F : ℂ × MPt → ℂ} {x : MPt}
    (h : AnalyticAt ℂ F (0, x)) : AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) h
    (analyticAt_id.prod analyticAt_const)

private theorem ft14sz_schouten_zero_of_einstein (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (g : ℂ → MetricField) (x : MPt) (Λ : ℂ)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hdet : (g 0 x).det ≠ 0)
    (hsym : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a b : Index, g ε x a b = g ε x b a)
    (hRic : ∀ b c : Index, jetTrunc N (fun ε => generationRicci (g ε) x b c) =
      jetTrunc N (fun ε => (ε * Λ) * g ε x b c)) :
    ∀ a b : Index, jetTrunc N (fun ε => generationTraceFreeSchouten (g ε) x a b) = 0 := by
  have hga : ∀ a b, AnalyticAt ℂ (fun ε => g ε x a b) 0 := fun a b =>
    ft14sz_slice_analytic (hg a b)
  have hia : ∀ a b, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g ε) x a b) 0 := fun a b =>
    ft14sz_slice_analytic (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a b)
  have hra : ∀ a b, AnalyticAt ℂ (fun ε => generationRicci (g ε) x a b) 0 := fun a b =>
    ft14sz_slice_analytic (ft14sz_ricci_joint g (0, x) hg hdet a b)
  have hta : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g ε) x) 0 :=
    ft14sz_slice_analytic (ft14sz_trace_joint g (0, x) hg hdet)
  have hΛa : AnalyticAt ℂ (fun ε : ℂ => ε * Λ) 0 := analyticAt_id.fun_mul analyticAt_const
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (g ε x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => g ε x) hga).continuousAt.eventually_ne hdet
  have htrace_id :
      (∑ a : Index, ∑ b : Index,
        jetTrunc N (fun ε => ordinaryMetricInverse (g ε) x a b) *
          jetTrunc N (fun ε => g ε x a b)) = algebraMap ℂ (JetAlgebra N) 4 := by
    have h1 : (∑ a : Index, ∑ b : Index,
          jetTrunc N (fun ε => ordinaryMetricInverse (g ε) x a b) *
            jetTrunc N (fun ε => g ε x a b)) =
        jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index,
          ordinaryMetricInverse (g ε) x a b * g ε x a b) := by
      rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hia a b).fun_mul (hga a b)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun b _ => (hia a b).fun_mul (hga a b)]
      exact Finset.sum_congr rfl fun b _ => (ft14sz_jetTrunc_mul ringJet N (hia a b) (hga a b)).symm
    rw [h1, ← ft14sz_jetTrunc_const ringJet N 4]
    refine ft14sz_jetTrunc_congr N ?_
    filter_upwards [hdet_ev, hsym] with ε hεdet hεsym
    have hmul : (g ε x)⁻¹ * g ε x = 1 :=
      Matrix.nonsing_inv_mul (g ε x) (isUnit_iff_ne_zero.2 hεdet)
    have hsum : (∑ a : Index, ∑ b : Index, ordinaryMetricInverse (g ε) x a b * g ε x a b) =
        ∑ a : Index, ((g ε x)⁻¹ * g ε x) a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      show (g ε x)⁻¹ a b * g ε x a b = (g ε x)⁻¹ a b * g ε x b a
      rw [hεsym a b]
    rw [hsum, hmul]
    simp
  have htr : jetTrunc N (fun ε => generationEinsteinTrace (g ε) x) =
      jetTrunc N (fun ε => ε * Λ) := by
    unfold generationEinsteinTrace
    rw [ft14sz_jetTrunc_div_const ringJet N
      (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hia a b).fun_mul (hra a b)) 4,
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hia a b).fun_mul (hra a b)]
    have hsum_eq : (∑ a : Index, jetTrunc N (fun ε =>
          ∑ b : Index, ordinaryMetricInverse (g ε) x a b * generationRicci (g ε) x a b)) =
        jetTrunc N (fun ε => ε * Λ) * algebraMap ℂ (JetAlgebra N) 4 := by
      rw [← htrace_id, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun b _ => (hia a b).fun_mul (hra a b),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ft14sz_jetTrunc_mul ringJet N (hia a b) (hra a b), hRic a b,
        ft14sz_jetTrunc_mul ringJet N hΛa (hga a b)]
      ring
    rw [hsum_eq, mul_assoc, ← map_mul]
    have h4 : (4 : ℂ) * (4 : ℂ)⁻¹ = 1 := by norm_num
    rw [h4, map_one, mul_one]
  intro a b
  unfold generationTraceFreeSchouten
  rw [ft14sz_jetTrunc_div_const ringJet N ((hra a b).fun_sub (hta.fun_mul (hga a b))) 2,
    ft14sz_jetTrunc_sub ringJet N (hra a b) (hta.fun_mul (hga a b)),
    ft14sz_jetTrunc_mul ringJet N hta (hga a b), htr, hRic a b,
    ft14sz_jetTrunc_mul ringJet N hΛa (hga a b), sub_self, zero_mul]

private theorem ft14sz_schouten_congr_of_metric_congr (ringJet : T_6_jet_trunc_ring_hom)
    (ampDeriv : T_6_amp_coeff_spatial_deriv) (coeffForm : T_6_jet_coeff_trunc_formula)
    (N : ℕ) (g₁ g₂ : ℂ → MetricField) (x : MPt)
    (hg₁ : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x))
    (hg₂ : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x))
    (hdet₁ : (g₁ 0 x).det ≠ 0) (hdet₂ : (g₂ 0 x).det ≠ 0)
    (heq : ∀ᶠ y in 𝓝 x, ∀ a b : Index,
      jetTrunc N (fun ε => g₁ ε y a b) = jetTrunc N (fun ε => g₂ ε y a b)) :
    ∀ a b : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g₁ ε) x a b) =
        jetTrunc N (fun ε => generationTraceFreeSchouten (g₂ ε) x a b) := by
  have hreg₁ : ∀ᶠ y in 𝓝 x,
      (∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, y)) ∧ (g₁ 0 y).det ≠ 0 := by
    have hA := eventually_all.2 fun a => eventually_all.2 fun b =>
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hg₁ a b).eventually_analyticAt
    have hD := (continuous_const.prodMk continuous_id).continuousAt.eventually
      ((AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => g₁ p.1 p.2) hg₁).continuousAt.eventually_ne hdet₁)
    exact hA.and hD
  have hreg₂ : ∀ᶠ y in 𝓝 x,
      (∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, y)) ∧ (g₂ 0 y).det ≠ 0 := by
    have hA := eventually_all.2 fun a => eventually_all.2 fun b =>
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hg₂ a b).eventually_analyticAt
    have hD := (continuous_const.prodMk continuous_id).continuousAt.eventually
      ((AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => g₂ p.1 p.2) hg₂).continuousAt.eventually_ne hdet₂)
    exact hA.and hD
  have hconn_ev : ∀ᶠ y in 𝓝 x, ∀ b c m : Index,
      jetTrunc N (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y b c m) =
        jetTrunc N (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y b c m) := by
    filter_upwards [heq.eventually_nhds, hreg₁, hreg₂] with y hy h1 h2 b c m
    have hinv : ∀ u v, jetTrunc N (fun ε => ordinaryMetricInverse (g₁ ε) y u v) =
        jetTrunc N (fun ε => ordinaryMetricInverse (g₂ ε) y u v) :=
      ft14sz_jetTrunc_mat_inv_congr ringJet N (fun ε => g₁ ε y) (fun ε => g₂ ε y)
        (fun u v => ft14sz_slice_analytic (h1.1 u v))
        (fun u v => ft14sz_slice_analytic (h2.1 u v))
        h1.2 h2.2 hy.self_of_nhds
    have hfirst : ∀ i u v,
        jetTrunc N (fun ε => metricFirst (g₁ ε) y i u v) =
          jetTrunc N (fun ε => metricFirst (g₂ ε) y i u v) := fun i u v =>
      ft14sz_jetTrunc_coordPartial_congr ampDeriv coeffForm N
        (fun p => g₁ p.1 p.2 u v) (fun p => g₂ p.1 p.2 u v) y
        (h1.1 u v) (h2.1 u v) (hy.mono fun y' hy' => hy' u v) i
    have ha1 : ∀ i u v, AnalyticAt ℂ (fun ε => metricFirst (g₁ ε) y i u v) 0 := fun i u v =>
      ft14sz_slice_analytic (analyticAt_coordinatePartial (h1.1 u v) i)
    have ha2 : ∀ i u v, AnalyticAt ℂ (fun ε => metricFirst (g₂ ε) y i u v) 0 := fun i u v =>
      ft14sz_slice_analytic (analyticAt_coordinatePartial (h2.1 u v) i)
    have hlow : ∀ n, jetTrunc N (fun ε => lowerConnection (metricFirst (g₁ ε) y) b c n) =
        jetTrunc N (fun ε => lowerConnection (metricFirst (g₂ ε) y) b c n) := fun n => by
      unfold lowerConnection
      rw [ft14sz_jetTrunc_div_const ringJet N (((ha1 b c n).fun_add (ha1 c b n)).fun_sub (ha1 n b c)) 2,
        ft14sz_jetTrunc_div_const ringJet N (((ha2 b c n).fun_add (ha2 c b n)).fun_sub (ha2 n b c)) 2,
        ft14sz_jetTrunc_sub ringJet N ((ha1 b c n).fun_add (ha1 c b n)) (ha1 n b c),
        ft14sz_jetTrunc_sub ringJet N ((ha2 b c n).fun_add (ha2 c b n)) (ha2 n b c),
        ft14sz_jetTrunc_add ringJet N (ha1 b c n) (ha1 c b n),
        ft14sz_jetTrunc_add ringJet N (ha2 b c n) (ha2 c b n),
        hfirst b c n, hfirst c b n, hfirst n b c]
    have hia1 : ∀ n, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₁ ε) y m n) 0 := fun n =>
      ft14sz_slice_analytic (GenericAnalyticGeodesic.analyticAt_inverse_component g₁ h1.1 h1.2 m n)
    have hia2 : ∀ n, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₂ ε) y m n) 0 := fun n =>
      ft14sz_slice_analytic (GenericAnalyticGeodesic.analyticAt_inverse_component g₂ h2.1 h2.2 m n)
    have hla1 : ∀ n, AnalyticAt ℂ (fun ε => lowerConnection (metricFirst (g₁ ε) y) b c n) 0 :=
      fun n => by
        unfold lowerConnection
        exact (((ha1 b c n).fun_add (ha1 c b n)).fun_sub (ha1 n b c)).div_const
    have hla2 : ∀ n, AnalyticAt ℂ (fun ε => lowerConnection (metricFirst (g₂ ε) y) b c n) 0 :=
      fun n => by
        unfold lowerConnection
        exact (((ha2 b c n).fun_add (ha2 c b n)).fun_sub (ha2 n b c)).div_const
    unfold connection Matrix.mulVec dotProduct
    dsimp only
    rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun n _ => (hia1 n).fun_mul (hla1 n),
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun n _ => (hia2 n).fun_mul (hla2 n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ft14sz_jetTrunc_mul ringJet N (hia1 n) (hla1 n),
      ft14sz_jetTrunc_mul ringJet N (hia2 n) (hla2 n), hinv m n, hlow n]
  have hinv_x : ∀ u v, jetTrunc N (fun ε => ordinaryMetricInverse (g₁ ε) x u v) =
      jetTrunc N (fun ε => ordinaryMetricInverse (g₂ ε) x u v) :=
    ft14sz_jetTrunc_mat_inv_congr ringJet N (fun ε => g₁ ε x) (fun ε => g₂ ε x)
      (fun u v => ft14sz_slice_analytic (hg₁ u v))
      (fun u v => ft14sz_slice_analytic (hg₂ u v))
      hdet₁ hdet₂ heq.self_of_nhds
  have hraised : ∀ a b c m,
      jetTrunc N (fun ε => raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m) =
        jetTrunc N (fun ε => raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m) := by
    intro a b c m
    have hc1 : ∀ u v w, AnalyticAt ℂ
        (fun p : ℂ × MPt => connection (g₁ p.1) (ordinaryMetricInverse (g₁ p.1)) p.2 u v w) (0, x) :=
      GenericAnalyticGeodesic.analyticAt_connection_joint g₁ hg₁ hdet₁
    have hc2 : ∀ u v w, AnalyticAt ℂ
        (fun p : ℂ × MPt => connection (g₂ p.1) (ordinaryMetricInverse (g₂ p.1)) p.2 u v w) (0, x) :=
      GenericAnalyticGeodesic.analyticAt_connection_joint g₂ hg₂ hdet₂
    have hc1s : ∀ u v w, AnalyticAt ℂ
        (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x u v w) 0 := fun u v w =>
      ft14sz_slice_analytic (hc1 u v w)
    have hc2s : ∀ u v w, AnalyticAt ℂ
        (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x u v w) 0 := fun u v w =>
      ft14sz_slice_analytic (hc2 u v w)
    have hpa1 : AnalyticAt ℂ (fun ε =>
        coordPartial a (fun y => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y b c m) x) 0 :=
      ft14sz_slice_analytic (analyticAt_coordinatePartial (hc1 b c m) a)
    have hpb1 : AnalyticAt ℂ (fun ε =>
        coordPartial b (fun y => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a c m) x) 0 :=
      ft14sz_slice_analytic (analyticAt_coordinatePartial (hc1 a c m) b)
    have hpa2 : AnalyticAt ℂ (fun ε =>
        coordPartial a (fun y => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y b c m) x) 0 :=
      ft14sz_slice_analytic (analyticAt_coordinatePartial (hc2 b c m) a)
    have hpb2 : AnalyticAt ℂ (fun ε =>
        coordPartial b (fun y => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a c m) x) 0 :=
      ft14sz_slice_analytic (analyticAt_coordinatePartial (hc2 a c m) b)
    have hs1 : AnalyticAt ℂ (fun ε => ∑ n : Index,
        (connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a n m *
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b c n -
          connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x b n m *
            connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a c n)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hc1s a n m).fun_mul (hc1s b c n)).fun_sub ((hc1s b n m).fun_mul (hc1s a c n))
    have hs2 : AnalyticAt ℂ (fun ε => ∑ n : Index,
        (connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a n m *
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b c n -
          connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x b n m *
            connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a c n)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hc2s a n m).fun_mul (hc2s b c n)).fun_sub ((hc2s b n m).fun_mul (hc2s a c n))
    unfold raisedCurvature
    rw [ft14sz_jetTrunc_add ringJet N (hpa1.fun_sub hpb1) hs1,
      ft14sz_jetTrunc_add ringJet N (hpa2.fun_sub hpb2) hs2,
      ft14sz_jetTrunc_sub ringJet N hpa1 hpb1, ft14sz_jetTrunc_sub ringJet N hpa2 hpb2,
      ft14sz_jetTrunc_coordPartial_congr ampDeriv coeffForm N
        (fun p : ℂ × MPt => connection (g₁ p.1) (ordinaryMetricInverse (g₁ p.1)) p.2 b c m)
        (fun p : ℂ × MPt => connection (g₂ p.1) (ordinaryMetricInverse (g₂ p.1)) p.2 b c m)
        x (hc1 b c m) (hc2 b c m) (hconn_ev.mono fun y hy => hy b c m) a,
      ft14sz_jetTrunc_coordPartial_congr ampDeriv coeffForm N
        (fun p : ℂ × MPt => connection (g₁ p.1) (ordinaryMetricInverse (g₁ p.1)) p.2 a c m)
        (fun p : ℂ × MPt => connection (g₂ p.1) (ordinaryMetricInverse (g₂ p.1)) p.2 a c m)
        x (hc1 a c m) (hc2 a c m) (hconn_ev.mono fun y hy => hy a c m) b,
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun n _ =>
        ((hc1s a n m).fun_mul (hc1s b c n)).fun_sub ((hc1s b n m).fun_mul (hc1s a c n)),
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun n _ =>
        ((hc2s a n m).fun_mul (hc2s b c n)).fun_sub ((hc2s b n m).fun_mul (hc2s a c n))]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ft14sz_jetTrunc_sub ringJet N ((hc1s a n m).fun_mul (hc1s b c n))
        ((hc1s b n m).fun_mul (hc1s a c n)),
      ft14sz_jetTrunc_sub ringJet N ((hc2s a n m).fun_mul (hc2s b c n))
        ((hc2s b n m).fun_mul (hc2s a c n)),
      ft14sz_jetTrunc_mul ringJet N (hc1s a n m) (hc1s b c n),
      ft14sz_jetTrunc_mul ringJet N (hc2s a n m) (hc2s b c n),
      ft14sz_jetTrunc_mul ringJet N (hc1s b n m) (hc1s a c n),
      ft14sz_jetTrunc_mul ringJet N (hc2s b n m) (hc2s a c n),
      hconn_ev.self_of_nhds a n m, hconn_ev.self_of_nhds b c n,
      hconn_ev.self_of_nhds b n m, hconn_ev.self_of_nhds a c n]
  have hcurv : ∀ a b c d,
      jetTrunc N (fun ε => curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) =
        jetTrunc N (fun ε => curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d) := by
    intro a b c d
    have hg1s : ∀ m, AnalyticAt ℂ (fun ε => g₁ ε x d m) 0 := fun m =>
      ft14sz_slice_analytic (hg₁ d m)
    have hg2s : ∀ m, AnalyticAt ℂ (fun ε => g₂ ε x d m) 0 := fun m =>
      ft14sz_slice_analytic (hg₂ d m)
    have hr1s : ∀ m, AnalyticAt ℂ
        (fun ε => raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m) 0 := fun m =>
      ft14sz_slice_analytic (ft14sz_raised_joint g₁ (0, x) hg₁ hdet₁ a b c m)
    have hr2s : ∀ m, AnalyticAt ℂ
        (fun ε => raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m) 0 := fun m =>
      ft14sz_slice_analytic (ft14sz_raised_joint g₂ (0, x) hg₂ hdet₂ a b c m)
    unfold curvature
    rw [ft14sz_jetTrunc_sum ringJet N Finset.univ
        (fun m ε => g₁ ε x d m * raisedCurvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c m)
        (fun m _ => (hg1s m).fun_mul (hr1s m)),
      ft14sz_jetTrunc_sum ringJet N Finset.univ
        (fun m ε => g₂ ε x d m * raisedCurvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c m)
        (fun m _ => (hg2s m).fun_mul (hr2s m))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ft14sz_jetTrunc_mul ringJet N (hg1s m) (hr1s m),
      ft14sz_jetTrunc_mul ringJet N (hg2s m) (hr2s m),
      heq.self_of_nhds d m, hraised a b c m]
  have hric : ∀ a b,
      jetTrunc N (fun ε => generationRicci (g₁ ε) x a b) =
        jetTrunc N (fun ε => generationRicci (g₂ ε) x a b) := by
    intro a b
    have hi1 : ∀ i j, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₁ ε) x i j) 0 := fun i j =>
      ft14sz_slice_analytic (GenericAnalyticGeodesic.analyticAt_inverse_component g₁ hg₁ hdet₁ i j)
    have hi2 : ∀ i j, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₂ ε) x i j) 0 := fun i j =>
      ft14sz_slice_analytic (GenericAnalyticGeodesic.analyticAt_inverse_component g₂ hg₂ hdet₂ i j)
    have hk1 : ∀ i j, AnalyticAt ℂ
        (fun ε => curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x i a b j) 0 := fun i j =>
      ft14sz_slice_analytic (ft14sz_curvature_joint g₁ (0, x) hg₁ hdet₁ i a b j)
    have hk2 : ∀ i j, AnalyticAt ℂ
        (fun ε => curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x i a b j) 0 := fun i j =>
      ft14sz_slice_analytic (ft14sz_curvature_joint g₂ (0, x) hg₂ hdet₂ i a b j)
    unfold generationRicci WaveMetricGeometry.ricci
    rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun i _ =>
        Finset.analyticAt_fun_sum Finset.univ fun j _ => (hi1 i j).fun_mul (hk1 i j),
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun i _ =>
        Finset.analyticAt_fun_sum Finset.univ fun j _ => (hi2 i j).fun_mul (hk2 i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun j _ => (hi1 i j).fun_mul (hk1 i j),
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun j _ => (hi2 i j).fun_mul (hk2 i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ft14sz_jetTrunc_mul ringJet N (hi1 i j) (hk1 i j),
      ft14sz_jetTrunc_mul ringJet N (hi2 i j) (hk2 i j), hinv_x i j, hcurv i a b j]
  have htr : jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) =
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) := by
    have hi1 : ∀ a b, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₁ ε) x a b) 0 := fun a b =>
      ft14sz_slice_analytic (GenericAnalyticGeodesic.analyticAt_inverse_component g₁ hg₁ hdet₁ a b)
    have hi2 : ∀ a b, AnalyticAt ℂ (fun ε => ordinaryMetricInverse (g₂ ε) x a b) 0 := fun a b =>
      ft14sz_slice_analytic (GenericAnalyticGeodesic.analyticAt_inverse_component g₂ hg₂ hdet₂ a b)
    have hr1 : ∀ a b, AnalyticAt ℂ (fun ε => generationRicci (g₁ ε) x a b) 0 := fun a b =>
      ft14sz_slice_analytic (ft14sz_ricci_joint g₁ (0, x) hg₁ hdet₁ a b)
    have hr2 : ∀ a b, AnalyticAt ℂ (fun ε => generationRicci (g₂ ε) x a b) 0 := fun a b =>
      ft14sz_slice_analytic (ft14sz_ricci_joint g₂ (0, x) hg₂ hdet₂ a b)
    unfold generationEinsteinTrace
    rw [ft14sz_jetTrunc_div_const ringJet N
        (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi1 a b).fun_mul (hr1 a b)) 4,
      ft14sz_jetTrunc_div_const ringJet N
        (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi2 a b).fun_mul (hr2 a b)) 4,
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi1 a b).fun_mul (hr1 a b),
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => (hi2 a b).fun_mul (hr2 a b)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun b _ => (hi1 a b).fun_mul (hr1 a b),
      ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun b _ => (hi2 a b).fun_mul (hr2 a b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ft14sz_jetTrunc_mul ringJet N (hi1 a b) (hr1 a b),
      ft14sz_jetTrunc_mul ringJet N (hi2 a b) (hr2 a b), hinv_x a b, hric a b]
  intro a b
  unfold generationTraceFreeSchouten
  have hr1 : AnalyticAt ℂ (fun ε => generationRicci (g₁ ε) x a b) 0 :=
    ft14sz_slice_analytic (ft14sz_ricci_joint g₁ (0, x) hg₁ hdet₁ a b)
  have hr2 : AnalyticAt ℂ (fun ε => generationRicci (g₂ ε) x a b) 0 :=
    ft14sz_slice_analytic (ft14sz_ricci_joint g₂ (0, x) hg₂ hdet₂ a b)
  have ht1 : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g₁ ε) x) 0 :=
    ft14sz_slice_analytic (ft14sz_trace_joint g₁ (0, x) hg₁ hdet₁)
  have ht2 : AnalyticAt ℂ (fun ε => generationEinsteinTrace (g₂ ε) x) 0 :=
    ft14sz_slice_analytic (ft14sz_trace_joint g₂ (0, x) hg₂ hdet₂)
  have ha1 : AnalyticAt ℂ (fun ε => g₁ ε x a b) 0 := ft14sz_slice_analytic (hg₁ a b)
  have ha2 : AnalyticAt ℂ (fun ε => g₂ ε x a b) 0 := ft14sz_slice_analytic (hg₂ a b)
  rw [ft14sz_jetTrunc_div_const ringJet N (hr1.fun_sub (ht1.fun_mul ha1)) 2,
    ft14sz_jetTrunc_div_const ringJet N (hr2.fun_sub (ht2.fun_mul ha2)) 2,
    ft14sz_jetTrunc_sub ringJet N hr1 (ht1.fun_mul ha1),
    ft14sz_jetTrunc_sub ringJet N hr2 (ht2.fun_mul ha2),
    ft14sz_jetTrunc_mul ringJet N ht1 ha1, ft14sz_jetTrunc_mul ringJet N ht2 ha2,
    hric a b, htr, heq.self_of_nhds a b]

private def ft14szUnpack {K : Type} [CommRing K] (u : Fin 10 → K) : Matrix Index Index K :=
  let m : Fin 4 → Fin 4 → K :=
    ![![u 0, u 1, u 2, u 3], ![u 1, u 4, u 5, u 6], ![u 2, u 5, u 7, u 8], ![u 3, u 6, u 8, u 9]]
  fun i j => m (trialMetricSpinIndex i) (trialMetricSpinIndex j)

private def ft14szPack {K : Type} [CommRing K] (A : Matrix Index Index K) : Fin 10 → K :=
  ![A (0, 0) (0, 0), A (0, 0) (1, 0), A (0, 0) (0, 1), A (0, 0) (1, 1), A (1, 0) (1, 0),
    A (1, 0) (0, 1), A (1, 0) (1, 1), A (0, 1) (0, 1), A (0, 1) (1, 1), A (1, 1) (1, 1)]

private theorem ft14sz_unpack_pack {K : Type} [CommRing K] (A : Matrix Index Index K)
    (hsym : ∀ a b : Index, A a b = A b a) : ft14szUnpack (ft14szPack A) = A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | rfl | exact hsym _ _

private theorem ft14sz_unpack_null {K : Type} [CommRing K] (u : Fin 10 → K) (v : Index → K) :
    dotProduct v ((ft14szUnpack u).mulVec v) =
      dotProduct (nineQuadRow ![v (0, 0), v (1, 0), v (0, 1), v (1, 1)]) u := by
  simp [ft14szUnpack, trialMetricSpinIndex, nineQuadRow, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

private theorem ft14sz_unpack_trace (N : ℕ) (u : Fin 10 → JetAlgebra N) :
    (∑ i : Index, ∑ j : Index,
      algebraMap ℂ (JetAlgebra N) (FixedTangent.metric i j) * ft14szUnpack u i j) =
      dotProduct (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → JetAlgebra N) u := by
  simp [ft14szUnpack, trialMetricSpinIndex, FixedTangent.metric, epsilonLower, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

private theorem ft14sz_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private theorem ft14sz_grid_mem_set (j : Fin 9) :
    (nineDirectionGrid (K := ℂ) j).1 ∈ ({-1, 0, 1} : Set ℂ) ∧
      (nineDirectionGrid (K := ℂ) j).2 ∈ ({-1, 0, 1} : Set ℂ) := by
  fin_cases j <;> simp [nineDirectionGrid]

private theorem ft14sz_liftedDensity_truncN (liftJet : T_6_jet_trunc_lift) (jetLiftT : T_5_jet_lift)
    {N : ℕ} (C : GenerationStage N) (x : MPt) :
    jetTrunc N (fun ε => ft4LiftedDensity C ε x) = C.density x := by
  have heq : (fun ε => ft4LiftedDensity C ε x) = fun ε => jetLift N (C.density x) ε := by
    funext ε
    have h1 : coefficientPolynomial (N + 1) (jetCoeffLift N (C.density x)) =
        coefficientPolynomial N (C.density x) := by
      ext k
      change jetCoeff (N + 1) (jetCoeffLift N (C.density x)) k = jetCoeff N (C.density x) k
      exact (jetLiftT N).2.1 (C.density x) k
    show (coefficientPolynomial (N + 1) (jetCoeffLift N (C.density x))).eval ε =
      (coefficientPolynomial N (C.density x)).eval ε
    rw [h1]
  rw [heq]
  exact liftJet N (C.density x)

private theorem ft14sz_fderiv_flat_ff (q : K5Dir) (x : MPt) :
    fderiv ℂ (fun y => ft2FlatScalar (false, false) y q) x = ft2ScalarCLM (false, false) q := by
  have e : (fun y => ft2FlatScalar (false, false) y q) = ⇑(ft2ScalarCLM (false, false) q) :=
    funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
  rw [e]
  exact (ft2ScalarCLM (false, false) q).fderiv

private theorem ft14sz_flat_covectors (x : MPt) (j : Fin 9) (i : Fin 4) :
    nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i) := by
  have hspin : ∀ u : ℂ × ℂ, nineSpinEntries (fun b =>
      fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u.1, u.2]) x (Pi.single b 1)) =
      ![1, u.1, u.2, u.1 * u.2] := by
    intro u
    simp only [ft14sz_fderiv_flat_ff]
    funext l
    fin_cases l <;> simp [nineSpinEntries, ft2ScalarCLM, p1Hat, p1Other]
  refine (congrFun (hspin (nineDirectionGrid j)) i).trans ?_
  fin_cases j <;> fin_cases i <;> simp [nineDirectionGrid, nineFlatCovectors]

private theorem ft14sz_nineSystem_det_ne_zero (gridRight : T_5_2_nine_grid_right_inverse)
    (ell : Fin 9 → Fin 4 → ℂ)
    (h : ∀ k a, ell k a = algebraMap ℚ ℂ (nineFlatCovectors k a)) :
    (nineDirectionSystem ell).det ≠ 0 := by
  have hmat : nineDirectionSystem ell =
      (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
    funext i j
    change nineDirectionSystem ell i j =
      algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors i j)
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) j =
        algebraMap ℚ ℂ ((![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℚ) j)
      fin_cases j <;> norm_num
    · have hs1 : nineDirectionSystem ell k.castSucc = nineQuadRow (ell k) := by
        fin_cases k <;> rfl
      have hs2 : nineDirectionSystem nineFlatCovectors k.castSucc =
          nineQuadRow (nineFlatCovectors k) := by
        fin_cases k <;> rfl
      rw [hs1, hs2]
      fin_cases j <;> simp [nineQuadRow, h]
  rw [hmat, ← RingHom.map_det]
  exact ((Matrix.isUnit_det_of_right_inverse gridRight).map (algebraMap ℚ ℂ)).ne_zero

private theorem ft14sz_trial_rawMetric_congr_prev
    (ringJet : T_6_jet_trunc_ring_hom)
    (resJet : T_6_jet_trunc_residue)
    (liftJet : T_6_jet_trunc_lift)
    (ampDeriv : T_6_amp_coeff_spatial_deriv)
    (coeffForm : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic)
    (jetLiftT : T_5_jet_lift)
    (gridRight : T_5_2_nine_grid_right_inverse)
    (trialMet : T_5_moser_trial_metric_v1)
    (nineDen : T_5_ft5_nine_density_v1)
    {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout)
    (f : ℂ → MPt → K5Dir → ℂ)
    (hSR : IsSourceStageReadout C R) (hAnR : IsAnalyticSourceReadout C R)
    (hSymR : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
      R.lift.rawMetric q.1 q.2 a b = R.lift.rawMetric q.1 q.2 b a)
    (hFlatDen : ∀ᶠ x in 𝓝 (0 : MPt), residue N (C.density x) = 1)
    (hFlatG : ∀ᶠ x in 𝓝 (0 : MPt), ∀ q : K5Dir,
      residue N (C.graph (false, false) x q) = ft2FlatScalar (false, false) x q)
    (hfA : ∀ j : Fin 9, AnalyticAt ℂ
      (fun p : ℂ × MPt => f p.1 p.2 ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) (0, 0))
    (hLiftN : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9,
      jetTrunc N (fun ε => f ε x ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) =
        C.graph (false, false) x ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index,
      jetTrunc N (fun ε => ft5RawOfAux f (ft4LiftedDensity C) ε x a b) =
        jetTrunc N (fun ε => R.lift.rawMetric ε x a b) := by
  obtain ⟨hrR, hdirR, hIncR, hAnRawR, -⟩ := id hSR
  obtain ⟨hGraphR, hNineR, -, hDenR, -, -⟩ := hIncR
  obtain ⟨hAnGraphR, -, hAnAuxR, -, -, -, -⟩ := hAnR
  have hSymX : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a b : Index,
      R.lift.rawMetric ε x a b = R.lift.rawMetric ε x b a := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hSymR
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun x hx => ?_
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun ε hε => ?_
    exact hball (show (ε, x) ∈ ball ((0 : ℂ), (0 : MPt)) δ by
      rw [← ball_prod_same]; exact Set.mk_mem_prod hε hx)
  have hfA_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9, AnalyticAt ℂ
      (fun p : ℂ × MPt => f p.1 p.2 ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) (0, x) :=
    eventually_all.2 fun j =>
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hfA j).eventually_analyticAt
  have hcovA : ∀ j : Fin 9, ∀ i : Fin 4, AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (f b.1) b.2 j) i) (0, 0) := by
    intro j i
    have hcov_coord : ∀ a : Index, AnalyticAt ℂ (fun b : ℂ × MPt =>
        fderiv ℂ (fun y => f b.1 y ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) b.2 (Pi.single a 1)) (0, 0) := by
      intro a
      have hcp := analyticAt_coordinatePartial (hfA j) a
      refine hcp.congr ?_
      filter_upwards [(hfA j).eventually_analyticAt] with p hp
      have hd : DifferentiableAt ℂ (fun y => f p.1 y ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) p.2 :=
        DifferentiableAt.comp
          (g := fun q : ℂ × MPt => f q.1 q.2 ![(nineDirectionGrid (K := ℂ) j).1,
            (nineDirectionGrid (K := ℂ) j).2])
          (f := fun y : MPt => (p.1, y)) p.2 hp.differentiableAt
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
      exact ft14sz_coordPartial_eq_fderiv hd a
    fin_cases i
    · exact hcov_coord (0, 0)
    · exact hcov_coord (1, 0)
    · exact hcov_coord (0, 1)
    · exact hcov_coord (1, 1)
  have hfFlat_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9,
      f 0 x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] =
        ft2FlatScalar (false, false) x
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
    filter_upwards [hLiftN, hFlatG] with x hxL hxF j
    have hres := congrArg (residue N) (hxL j)
    rw [resJet] at hres
    exact hres.trans (hxF _)
  have hflat0 : ∀ j i, nineSpinEntries (nineGraphCovectors (f 0) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i) := by
    intro j i
    have hxq : (fun y => f 0 y ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 (0 : MPt)]
        fun y => ft2FlatScalar (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
      hfFlat_ev.mono fun y hy => hy j
    have hcov_eq : nineGraphCovectors (f 0) 0 j =
        nineGraphCovectors (ft2FlatScalar (false, false)) 0 j := by
      funext a
      show fderiv ℂ (fun y => f 0 y _) 0 (Pi.single a 1) =
        fderiv ℂ (fun y => ft2FlatScalar (false, false) y _) 0 (Pi.single a 1)
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hxq]
    rw [hcov_eq]
    exact ft14sz_flat_covectors 0 j i
  have hd0A : AnalyticAt ℂ (fun p : ℂ × MPt => ft4LiftedDensity C p.1 p.2) (0, 0) :=
    (nineDen.2.2.2.2 hSR 0 (mem_ball_self hrR)).1
  have hd0ne : ft4LiftedDensity C 0 0 ≠ 0 := by
    have h0 : ft4LiftedDensity C 0 0 = residue N (C.density 0) := by
      have h1 := congrArg (residue N) (ft14sz_liftedDensity_truncN liftJet jetLiftT C 0)
      rw [resJet] at h1
      exact h1
    rw [h0, hFlatDen.self_of_nhds]
    exact one_ne_zero
  obtain ⟨hr9, hNine9⟩ := nineDen.1 f (ft4LiftedDensity C) hcovA hflat0 hd0A hd0ne
  obtain ⟨hNineExact, hAuxDen9, hRawA9, -⟩ := hNine9 _ le_rfl
  obtain ⟨-, hAuxA0, -, -⟩ := trialMet f hcovA hflat0
  have hAuxA_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => trialMetricOfGraph f p.1 p.2 a b) (0, x) :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (hAuxA0 a b).eventually_analyticAt
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrR),
    isOpen_ball.mem_nhds (mem_ball_self hr9), hSymX, hFlatDen, hFlatG.eventually_nhds,
    hLiftN.eventually_nhds, hfA_ev, hAuxA_ev, hfFlat_ev.eventually_nhds] with
      x hxR hx9 hsymx hden1 hflatGx hliftx hfAx hAuxAx hfFlatx
  have hAuxR_det : (R.lift.auxMetric 0 x).det ≠ 0 := (hNineR x hxR).1
  have hAuxT_det : (trialMetricOfGraph f 0 x).det ≠ 0 := (hNineExact.self_of_nhds x hx9).1
  have hAuxRA : ∀ a b, AnalyticAt ℂ (fun ε => R.lift.auxMetric ε x a b) 0 :=
    fun a b => ft14sz_slice_analytic (hAnAuxR x hxR a b)
  have hAuxTA : ∀ a b, AnalyticAt ℂ (fun ε => trialMetricOfGraph f ε x a b) 0 :=
    fun a b => ft14sz_slice_analytic (hAuxAx a b)
  have hAuxRInvA : ∀ a b, AnalyticAt ℂ (fun ε => (R.lift.auxMetric ε x)⁻¹ a b) 0 :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => R.lift.auxMetric ε x)
      hAuxRA hAuxR_det a b
  have hAuxTInvA : ∀ a b, AnalyticAt ℂ (fun ε => (trialMetricOfGraph f ε x)⁻¹ a b) 0 :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => trialMetricOfGraph f ε x)
      hAuxTA hAuxT_det a b
  have hDenRA : AnalyticAt ℂ (fun ε => R.lift.density ε x) 0 :=
    ft14sz_slice_analytic (hAnRawR x hxR).1
  have hRawRA : ∀ a b, AnalyticAt ℂ (fun ε => R.lift.rawMetric ε x a b) 0 :=
    fun a b => ft14sz_slice_analytic ((hAnRawR x hxR).2 a b)
  have hDenTA : AnalyticAt ℂ (fun ε => ft4LiftedDensity C ε x) 0 :=
    ft14sz_slice_analytic (nineDen.2.2.2.2 hSR x hxR).1
  have hRawTA : ∀ a b, AnalyticAt ℂ (fun ε => ft5RawOfAux f (ft4LiftedDensity C) ε x a b) 0 :=
    fun a b => ft14sz_slice_analytic (hRawA9 x hx9 a b)
  have hAuxR_symm : ∀ a b,
      jetTrunc N (fun ε => R.lift.auxMetric ε x a b) =
        jetTrunc N (fun ε => R.lift.auxMetric ε x b a) := by
    intro a b
    rw [(hDenR x hxR).2 a b, (hDenR x hxR).2 b a]
    exact ft14sz_jetTrunc_congr N (hsymx.mono fun ε hε => by dsimp only; rw [hε a b])
  have hAuxRInv_symm : ∀ a b,
      jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ a b) =
        jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ b a) := by
    let jA : Matrix Index Index (JetAlgebra N) :=
      Matrix.of fun a b => jetTrunc N (fun ε => R.lift.auxMetric ε x a b)
    let jAi : Matrix Index Index (JetAlgebra N) :=
      Matrix.of fun a b => jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ a b)
    have hAt : jAᵀ = jA := by ext a b; exact hAuxR_symm b a
    have h1 : jA * jAi = 1 := (ft14sz_jetTrunc_mat_inv_mul ringJet N _ hAuxRA hAuxR_det).1
    have h3 : jAiᵀ * jA = 1 := by
      have ht := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_one, hAt] at ht
      exact ht
    have hsym : jAiᵀ = jAi := by
      calc jAiᵀ = jAiᵀ * 1 := (Matrix.mul_one _).symm
        _ = jAiᵀ * (jA * jAi) := by rw [h1]
        _ = (jAiᵀ * jA) * jAi := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * jAi := by rw [h3]
        _ = jAi := Matrix.one_mul _
    intro a b
    exact congrFun (congrFun hsym b) a
  have hAuxTInv_symm : ∀ a b,
      jetTrunc N (fun ε => (trialMetricOfGraph f ε x)⁻¹ a b) =
        jetTrunc N (fun ε => (trialMetricOfGraph f ε x)⁻¹ b a) := by
    have hsymT : ∀ ε a b, (trialMetricOfGraph f ε x)⁻¹ a b = (trialMetricOfGraph f ε x)⁻¹ b a := by
      intro ε a b
      have hT : ∀ u : Fin 10 → ℂ, (trialUnpack u)ᵀ = trialUnpack u := fun u => by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> rfl
      show ((trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹)⁻¹ a b =
        ((trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹)⁻¹ b a
      have h1 : (((trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹)⁻¹)ᵀ =
          ((trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv, hT]
      exact congrFun (congrFun h1 b) a
    intro a b
    exact ft14sz_jetTrunc_congr N (Filter.Eventually.of_forall fun ε => hsymT ε a b)
  have hGraphR_A : ∀ j : Fin 9, AnalyticAt ℂ (fun p : ℂ × MPt =>
      R.lift.graph p.1 (false, false) p.2
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, x) := by
    intro j
    have hqj : ‖(![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ < R.directionRadius :=
      (ft14sz_grid_norm_le_one j).trans_lt hdirR
    exact AnalyticAt.comp
      (g := fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 (false, false) v.2.1 v.2.2)
      (f := fun p : ℂ × MPt => (p.1, p.2,
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]))
      (hAnGraphR (false, false) x hxR _ hqj)
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hCovEq : ∀ j : Fin 9, ∀ a : Index,
      jetTrunc N (fun ε => nineGraphCovectors (f ε) x j a) =
        jetTrunc N (fun ε => nineGraphCovectors (R.lift.graph ε (false, false)) x j a) := by
    intro j a
    have hqj : ‖(![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ < R.directionRadius :=
      (ft14sz_grid_norm_le_one j).trans_lt hdirR
    refine ft14sz_jetTrunc_fderiv_congr ampDeriv coeffForm N _ _ x (hfAx j) (hGraphR_A j) ?_
      (Pi.single a 1)
    filter_upwards [hliftx, isOpen_ball.mem_nhds hxR] with y hyL hyR
    exact (hyL j).trans (hGraphR (false, false) y hyR _ hqj)
  have hCovFA : ∀ j : Fin 9, ∀ a : Index, AnalyticAt ℂ
      (fun ε => nineGraphCovectors (f ε) x j a) 0 := by
    intro j a
    have hcp := analyticAt_coordinatePartial (hfAx j) a
    have hcp' : AnalyticAt ℂ (fun p : ℂ × MPt => nineGraphCovectors (f p.1) p.2 j a) (0, x) := by
      refine hcp.congr ?_
      filter_upwards [(hfAx j).eventually_analyticAt] with p hp
      have hd : DifferentiableAt ℂ (fun y => f p.1 y ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) p.2 :=
        DifferentiableAt.comp
          (g := fun q : ℂ × MPt => f q.1 q.2 ![(nineDirectionGrid (K := ℂ) j).1,
            (nineDirectionGrid (K := ℂ) j).2])
          (f := fun y : MPt => (p.1, y)) p.2 hp.differentiableAt
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
      exact ft14sz_coordPartial_eq_fderiv hd a
    exact ft14sz_slice_analytic hcp'
  have hCovRA : ∀ j : Fin 9, ∀ a : Index, AnalyticAt ℂ
      (fun ε => nineGraphCovectors (R.lift.graph ε (false, false)) x j a) 0 := by
    intro j a
    have hcp := analyticAt_coordinatePartial (hGraphR_A j) a
    have hcp' : AnalyticAt ℂ (fun p : ℂ × MPt =>
        nineGraphCovectors (R.lift.graph p.1 (false, false)) p.2 j a) (0, x) := by
      refine hcp.congr ?_
      filter_upwards [(hGraphR_A j).eventually_analyticAt] with p hp
      have hd : DifferentiableAt ℂ (fun y => R.lift.graph p.1 (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) p.2 :=
        DifferentiableAt.comp
          (g := fun q : ℂ × MPt => R.lift.graph q.1 (false, false) q.2
            ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
          (f := fun y : MPt => (p.1, y)) p.2 hp.differentiableAt
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
      exact ft14sz_coordPartial_eq_fderiv hd a
    exact ft14sz_slice_analytic hcp'
  let ellJ : Fin 9 → Fin 4 → JetAlgebra N := fun j =>
    ![jetTrunc N (fun ε => nineGraphCovectors (f ε) x j (0, 0)),
      jetTrunc N (fun ε => nineGraphCovectors (f ε) x j (1, 0)),
      jetTrunc N (fun ε => nineGraphCovectors (f ε) x j (0, 1)),
      jetTrunc N (fun ε => nineGraphCovectors (f ε) x j (1, 1))]
  let M : Matrix (Fin 10) (Fin 10) (JetAlgebra N) := nineDirectionSystem ellJ
  let jAiT : Matrix Index Index (JetAlgebra N) :=
    Matrix.of fun a b => jetTrunc N (fun ε => (trialMetricOfGraph f ε x)⁻¹ a b)
  let jAiR : Matrix Index Index (JetAlgebra N) :=
    Matrix.of fun a b => jetTrunc N (fun ε => (R.lift.auxMetric ε x)⁻¹ a b)
  let rhs : Fin 10 → JetAlgebra N := Fin.lastCases (algebraMap ℂ (JetAlgebra N) 4) (fun _ => 0)
  have hM_sol : ∀ (A : ℂ → Matrix Index Index ℂ)
      (hAiA : ∀ a b, AnalyticAt ℂ (fun ε => (A ε)⁻¹ a b) 0)
      (hsymA : ∀ a b, jetTrunc N (fun ε => (A ε)⁻¹ a b) = jetTrunc N (fun ε => (A ε)⁻¹ b a))
      (htrA : jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index,
          FixedTangent.metric a b * (A ε)⁻¹ a b) = jetTrunc N (fun _ => (4 : ℂ)))
      (hnullA : ∀ j : Fin 9,
        jetTrunc N (fun ε => dotProduct (nineGraphCovectors (f ε) x j)
          ((A ε)⁻¹.mulVec (nineGraphCovectors (f ε) x j))) = 0),
      M.mulVec (ft14szPack (Matrix.of fun a b => jetTrunc N (fun ε => (A ε)⁻¹ a b))) = rhs := by
    intro A hAiA hsymA htrA hnullA
    let jAi : Matrix Index Index (JetAlgebra N) :=
      Matrix.of fun a b => jetTrunc N (fun ε => (A ε)⁻¹ a b)
    have hpack : ft14szUnpack (ft14szPack jAi) = jAi := ft14sz_unpack_pack jAi hsymA
    have hmetConst : ∀ a b : Index, AnalyticAt ℂ (fun _ : ℂ => FixedTangent.metric a b) 0 :=
      fun _ _ => analyticAt_const
    funext row
    refine Fin.lastCases ?_ (fun k => ?_) row
    · show dotProduct (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → JetAlgebra N) (ft14szPack jAi) =
        algebraMap ℂ (JetAlgebra N) 4
      rw [← ft14sz_unpack_trace N (ft14szPack jAi), hpack]
      have hsum : (∑ a : Index, ∑ b : Index,
            algebraMap ℂ (JetAlgebra N) (FixedTangent.metric a b) * jAi a b) =
          jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (A ε)⁻¹ a b) := by
        rw [ft14sz_jetTrunc_sum ringJet N Finset.univ
            (fun a ε => ∑ b : Index, FixedTangent.metric a b * (A ε)⁻¹ a b)
            (fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
              (hmetConst a b).fun_mul (hAiA a b))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ft14sz_jetTrunc_sum ringJet N Finset.univ
            (fun b ε => FixedTangent.metric a b * (A ε)⁻¹ a b)
            (fun b _ => (hmetConst a b).fun_mul (hAiA a b))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ft14sz_jetTrunc_mul ringJet N (hmetConst a b) (hAiA a b),
          ft14sz_jetTrunc_const ringJet]
        rfl
      rw [hsum, htrA, ft14sz_jetTrunc_const ringJet]
    · simp only [rhs, Fin.lastCases_castSucc]
      have hrow : M k.castSucc = nineQuadRow (ellJ k) := by fin_cases k <;> rfl
      show dotProduct (M k.castSucc) (ft14szPack jAi) = 0
      rw [hrow, ← ft14sz_unpack_null (ft14szPack jAi)
        (fun a => jetTrunc N (fun ε => nineGraphCovectors (f ε) x k a)), hpack]
      have hdot : dotProduct (fun a => jetTrunc N (fun ε => nineGraphCovectors (f ε) x k a))
          (jAi.mulVec (fun a => jetTrunc N (fun ε => nineGraphCovectors (f ε) x k a))) =
          jetTrunc N (fun ε => dotProduct (nineGraphCovectors (f ε) x k)
            ((A ε)⁻¹.mulVec (nineGraphCovectors (f ε) x k))) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun a _ =>
          (hCovFA k a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAiA a b).fun_mul (hCovFA k b))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ft14sz_jetTrunc_mul ringJet N (hCovFA k a) (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hAiA a b).fun_mul (hCovFA k b)),
          ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun b _ => (hAiA a b).fun_mul (hCovFA k b)]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ft14sz_jetTrunc_mul ringJet N (hAiA a b) (hCovFA k b)]
        rfl
      rw [hdot, hnullA k]
  have hsolT : M.mulVec (ft14szPack jAiT) = rhs := by
    refine hM_sol (fun ε => trialMetricOfGraph f ε x) hAuxTInvA hAuxTInv_symm ?_ ?_
    · exact ft14sz_jetTrunc_congr N (hNineExact.mono fun ε hε => (hε x hx9).2.1)
    · intro j
      rw [← map_zero (algebraMap ℂ (JetAlgebra N)), ← ft14sz_jetTrunc_const ringJet N 0]
      refine ft14sz_jetTrunc_congr N (hNineExact.mono fun ε hε => ?_)
      obtain ⟨h1, h2⟩ := ft14sz_grid_mem_set j
      exact (hε x hx9).2.2 _ _ h1 h2
  have hsolR : M.mulVec (ft14szPack jAiR) = rhs := by
    refine hM_sol (fun ε => R.lift.auxMetric ε x) hAuxRInvA hAuxRInv_symm (hNineR x hxR).2.1 ?_
    intro j
    obtain ⟨h1, h2⟩ := ft14sz_grid_mem_set j
    have hR0 := (hNineR x hxR).2.2 _ _ h1 h2
    have hdot_eq :
        jetTrunc N (fun ε => dotProduct (nineGraphCovectors (f ε) x j)
          ((R.lift.auxMetric ε x)⁻¹.mulVec (nineGraphCovectors (f ε) x j))) =
        jetTrunc N (fun ε => dotProduct (nineGraphCovectors (R.lift.graph ε (false, false)) x j)
          ((R.lift.auxMetric ε x)⁻¹.mulVec
            (nineGraphCovectors (R.lift.graph ε (false, false)) x j))) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun a _ =>
          (hCovFA j a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAuxRInvA a b).fun_mul (hCovFA j b)),
        ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun a _ =>
          (hCovRA j a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAuxRInvA a b).fun_mul (hCovRA j b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ft14sz_jetTrunc_mul ringJet N (hCovFA j a) (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hAuxRInvA a b).fun_mul (hCovFA j b)),
        ft14sz_jetTrunc_mul ringJet N (hCovRA j a) (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hAuxRInvA a b).fun_mul (hCovRA j b)),
        ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun b _ => (hAuxRInvA a b).fun_mul (hCovFA j b),
        ft14sz_jetTrunc_sum ringJet N Finset.univ _ fun b _ => (hAuxRInvA a b).fun_mul (hCovRA j b),
        hCovEq j a]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ft14sz_jetTrunc_mul ringJet N (hAuxRInvA a b) (hCovFA j b),
        ft14sz_jetTrunc_mul ringJet N (hAuxRInvA a b) (hCovRA j b), hCovEq j b]
    exact hdot_eq.trans hR0
  have hMdet_unit : IsUnit M.det := by
    refine ft14sz_isUnit_of_residue_ne_zero basic N ?_
    have h2 : residue N (2 : JetAlgebra N) = 2 := by
      simpa using map_natCast (residue N) 2
    have hres_jt : ∀ g : ℂ → ℂ, residue N (jetTrunc N g) = g 0 := fun g => resJet N g
    let fRes : JetAlgebra N →+* ℂ := (residue N).toRingHom
    have hmapM : fRes.mapMatrix M =
        nineDirectionSystem (fun j i => nineSpinEntries (nineGraphCovectors (f 0) x j) i) := by
      ext r c
      change residue N (M r c) = _
      refine Fin.lastCases ?_ (fun k => ?_) r
      · change residue N ((![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → JetAlgebra N) c) =
          (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) c
        fin_cases c <;> simp [h2]
      · have hs1 : M k.castSucc = nineQuadRow (ellJ k) := by fin_cases k <;> rfl
        have hs2 : nineDirectionSystem (fun j i => nineSpinEntries (nineGraphCovectors (f 0) x j) i)
            k.castSucc = nineQuadRow (nineSpinEntries (nineGraphCovectors (f 0) x k)) := by
          fin_cases k <;> rfl
        rw [hs1, hs2]
        fin_cases c <;> simp [nineQuadRow, ellJ, nineSpinEntries, hres_jt, h2]
    change fRes M.det ≠ 0
    rw [RingHom.map_det fRes M, hmapM]
    refine ft14sz_nineSystem_det_ne_zero gridRight _ fun j i => ?_
    have hxq : (fun y => f 0 y ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 x]
        fun y => ft2FlatScalar (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
      hfFlatx.mono fun y hy => hy j
    have hcov_eq : nineGraphCovectors (f 0) x j =
        nineGraphCovectors (ft2FlatScalar (false, false)) x j := by
      funext a
      show fderiv ℂ (fun y => f 0 y _) x (Pi.single a 1) =
        fderiv ℂ (fun y => ft2FlatScalar (false, false) y _) x (Pi.single a 1)
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hxq]
    rw [hcov_eq]
    exact ft14sz_flat_covectors x j i
  have hpack_eq : ft14szPack jAiT = ft14szPack jAiR := by
    have hdiff := congrArg (M⁻¹.mulVec) (hsolT.trans hsolR.symm)
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet_unit,
      Matrix.one_mulVec, Matrix.one_mulVec] at hdiff
  have hjAi_eq : jAiT = jAiR := by
    rw [← ft14sz_unpack_pack jAiT hAuxTInv_symm, ← ft14sz_unpack_pack jAiR hAuxRInv_symm, hpack_eq]
  have hjA_eq : Matrix.of (fun a b => jetTrunc N (fun ε => trialMetricOfGraph f ε x a b)) =
      Matrix.of (fun a b => jetTrunc N (fun ε => R.lift.auxMetric ε x a b)) := by
    let jAT : Matrix Index Index (JetAlgebra N) :=
      Matrix.of fun a b => jetTrunc N (fun ε => trialMetricOfGraph f ε x a b)
    let jAR : Matrix Index Index (JetAlgebra N) :=
      Matrix.of fun a b => jetTrunc N (fun ε => R.lift.auxMetric ε x a b)
    have hT1 : jAT * jAiT = 1 := (ft14sz_jetTrunc_mat_inv_mul ringJet N _ hAuxTA hAuxT_det).1
    have hR2 : jAiR * jAR = 1 := (ft14sz_jetTrunc_mat_inv_mul ringJet N _ hAuxRA hAuxR_det).2
    calc jAT = jAT * 1 := (Matrix.mul_one _).symm
      _ = jAT * (jAiR * jAR) := by rw [hR2]
      _ = (jAT * jAiT) * jAR := by rw [hjAi_eq, Matrix.mul_assoc]
      _ = 1 * jAR := by rw [hT1]
      _ = jAR := Matrix.one_mul _
  have hDenEq : jetTrunc N (fun ε => ft4LiftedDensity C ε x) =
      jetTrunc N (fun ε => R.lift.density ε x) :=
    (ft14sz_liftedDensity_truncN liftJet jetLiftT C x).trans (hDenR x hxR).1
  have hDenSqUnit : IsUnit (jetTrunc N (fun ε => R.lift.density ε x) ^ 2) := by
    refine ft14sz_isUnit_of_residue_ne_zero basic N ?_
    rw [map_pow, ← (hDenR x hxR).1, hden1, one_pow]
    exact one_ne_zero
  have hDenTA2 : AnalyticAt ℂ (fun ε => ft4LiftedDensity C ε x ^ 2) 0 := by
    simpa only [sq] using hDenTA.fun_mul hDenTA
  have hDenRA2 : AnalyticAt ℂ (fun ε => R.lift.density ε x ^ 2) 0 := by
    simpa only [sq] using hDenRA.fun_mul hDenRA
  intro a b
  have hAux_ab : jetTrunc N (fun ε => trialMetricOfGraph f ε x a b) =
      jetTrunc N (fun ε => R.lift.auxMetric ε x a b) := congrFun (congrFun hjA_eq a) b
  rw [hAuxDen9 x hx9 N a b, (hDenR x hxR).2 a b,
    ft14sz_jetTrunc_mul ringJet N hDenTA2 (hRawTA a b),
    ft14sz_jetTrunc_mul ringJet N hDenRA2 (hRawRA a b)] at hAux_ab
  have hpowT : jetTrunc N (fun ε => ft4LiftedDensity C ε x ^ 2) =
      jetTrunc N (fun ε => ft4LiftedDensity C ε x) ^ 2 := by
    have e : (fun ε => ft4LiftedDensity C ε x ^ 2) =
        fun ε => ft4LiftedDensity C ε x * ft4LiftedDensity C ε x := funext fun ε => sq _
    rw [e, ft14sz_jetTrunc_mul ringJet N hDenTA hDenTA, sq]
  have hpowR : jetTrunc N (fun ε => R.lift.density ε x ^ 2) =
      jetTrunc N (fun ε => R.lift.density ε x) ^ 2 := by
    have e : (fun ε => R.lift.density ε x ^ 2) =
        fun ε => R.lift.density ε x * R.lift.density ε x := funext fun ε => sq _
    rw [e, ft14sz_jetTrunc_mul ringJet N hDenRA hDenRA, sq]
  rw [hpowT, hpowR, hDenEq] at hAux_ab
  exact hDenSqUnit.mul_left_cancel hAux_ab

theorem S_5_ft14_trial_schouten_zero_v1_v1
    (ringJet : T_6_jet_trunc_ring_hom)
    (resJet : T_6_jet_trunc_residue)
    (liftJet : T_6_jet_trunc_lift)
    (ampDeriv : T_6_amp_coeff_spatial_deriv)
    (coeffForm : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic)
    (jetLiftT : T_5_jet_lift)
    (gridRight : T_5_2_nine_grid_right_inverse)
    (trialMet : T_5_moser_trial_metric_v1)
    (nineDen : T_5_ft5_nine_density_v1) :
    T_5_ft14_trial_schouten_zero_v1 := by
  intro N Λ a_in C R f hCorr hAnR hSymR hFlatDen hFlatG hfA hLiftN
  obtain ⟨hSR, -, -, -, -, hRicR, -⟩ := hCorr
  have hCongr := ft14sz_trial_rawMetric_congr_prev ringJet resJet liftJet ampDeriv coeffForm basic
    jetLiftT gridRight trialMet nineDen C R f hSR hAnR hSymR hFlatDen hFlatG hfA hLiftN
  obtain ⟨hrR, -, hIncR, hAnRawR, -⟩ := id hSR
  have hSymX : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a b : Index,
      R.lift.rawMetric ε x a b = R.lift.rawMetric ε x b a := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hSymR
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun x hx => ?_
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun ε hε => ?_
    exact hball (show (ε, x) ∈ ball ((0 : ℂ), (0 : MPt)) δ by
      rw [← ball_prod_same]; exact Set.mk_mem_prod hε hx)
  have hcovA : ∀ j : Fin 9, ∀ i : Fin 4, AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (f b.1) b.2 j) i) (0, 0) := by
    intro j i
    have hcov_coord : ∀ a : Index, AnalyticAt ℂ (fun b : ℂ × MPt =>
        fderiv ℂ (fun y => f b.1 y ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) b.2 (Pi.single a 1)) (0, 0) := by
      intro a
      refine (analyticAt_coordinatePartial (hfA j) a).congr ?_
      filter_upwards [(hfA j).eventually_analyticAt] with p hp
      have hd : DifferentiableAt ℂ (fun y => f p.1 y ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) p.2 :=
        DifferentiableAt.comp
          (g := fun q : ℂ × MPt => f q.1 q.2 ![(nineDirectionGrid (K := ℂ) j).1,
            (nineDirectionGrid (K := ℂ) j).2])
          (f := fun y : MPt => (p.1, y)) p.2 hp.differentiableAt
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
      exact ft14sz_coordPartial_eq_fderiv hd a
    fin_cases i
    · exact hcov_coord (0, 0)
    · exact hcov_coord (1, 0)
    · exact hcov_coord (0, 1)
    · exact hcov_coord (1, 1)
  have hfFlat_ev : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9,
      f 0 x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] =
        ft2FlatScalar (false, false) x
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] := by
    filter_upwards [hLiftN, hFlatG] with x hxL hxF j
    have hres := congrArg (residue N) (hxL j)
    rw [resJet] at hres
    exact hres.trans (hxF _)
  have hflat0 : ∀ j i, nineSpinEntries (nineGraphCovectors (f 0) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i) := by
    intro j i
    have hxq : (fun y => f 0 y ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 (0 : MPt)]
        fun y => ft2FlatScalar (false, false) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
      hfFlat_ev.mono fun y hy => hy j
    have hcov_eq : nineGraphCovectors (f 0) 0 j =
        nineGraphCovectors (ft2FlatScalar (false, false)) 0 j := by
      funext a
      show fderiv ℂ (fun y => f 0 y _) 0 (Pi.single a 1) =
        fderiv ℂ (fun y => ft2FlatScalar (false, false) y _) 0 (Pi.single a 1)
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hxq]
    rw [hcov_eq]
    exact ft14sz_flat_covectors 0 j i
  have hd0A : AnalyticAt ℂ (fun p : ℂ × MPt => ft4LiftedDensity C p.1 p.2) (0, 0) :=
    (nineDen.2.2.2.2 hSR 0 (mem_ball_self hrR)).1
  have hd0ne : ft4LiftedDensity C 0 0 ≠ 0 := by
    have h0 : ft4LiftedDensity C 0 0 = residue N (C.density 0) := by
      have h1 := congrArg (residue N) (ft14sz_liftedDensity_truncN liftJet jetLiftT C 0)
      rw [resJet] at h1
      exact h1
    rw [h0, hFlatDen.self_of_nhds]
    exact one_ne_zero
  obtain ⟨hr9, hNine9⟩ := nineDen.1 f (ft4LiftedDensity C) hcovA hflat0 hd0A hd0ne
  obtain ⟨hNineExact, hAuxDen9, hRawA9, -⟩ := hNine9 _ le_rfl
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrR),
    isOpen_ball.mem_nhds (mem_ball_self hr9), hCongr.eventually_nhds, hSymX] with
      x hxR hx9 hCongrX hsymx a b
  have hdetR : (R.lift.rawMetric 0 x).det ≠ 0 := by
    have hmat : R.lift.auxMetric 0 x = (R.lift.density 0 x) ^ 2 • R.lift.rawMetric 0 x := by
      ext u v
      have h := congrArg (residue N) ((hIncR.2.2.2.1 x hxR).2 u v)
      exact (resJet N _).symm.trans (h.trans (resJet N _))
    intro h0
    exact (hIncR.2.1 x hxR).1 (by rw [hmat, Matrix.det_smul, h0, mul_zero])
  have hdetT : (ft5RawOfAux f (ft4LiftedDensity C) 0 x).det ≠ 0 := by
    have hmat : trialMetricOfGraph f 0 x =
        (ft4LiftedDensity C 0 x) ^ 2 • ft5RawOfAux f (ft4LiftedDensity C) 0 x := by
      ext u v
      have h := congrArg (residue N) (hAuxDen9 x hx9 N u v)
      exact (resJet N _).symm.trans (h.trans (resJet N _))
    intro h0
    exact (hNineExact.self_of_nhds x hx9).1 (by rw [hmat, Matrix.det_smul, h0, mul_zero])
  have h1 := ft14sz_schouten_congr_of_metric_congr ringJet ampDeriv coeffForm N
    (ft5RawOfAux f (ft4LiftedDensity C)) R.lift.rawMetric x (hRawA9 x hx9) (hAnRawR x hxR).2
    hdetT hdetR hCongrX a b
  have h2 := ft14sz_schouten_zero_of_einstein ringJet N R.lift.rawMetric x Λ
    (hAnRawR x hxR).2 hdetR hsymx (hRicR x hxR) a b
  exact h1.trans h2

end ProjectiveTwistorEinsteinGerms.Cards
