module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_complex_geodesic_endpoint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_christoffel_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_near_identity_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators

theorem S_4_2_family_geodesic_flow_v1 (hΓb : T_4_1_christoffel_cauchy_bound)
    (hEnd : T_4_1_uniform_geodesic_flow) (hCauchy : T_4_1_near_identity_cauchy)
    (hTime : T_4_2_complex_geodesic_endpoint) : T_4_2_family_geodesic_flow := by
  intro ρ₀ B K δ hρ hK hδ
  let R := ρ₀ / 4
  let C := 12 * B * B / ρ₀
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨r, hr, _, hFam⟩ := hEnd R C hR
  let A := (K + 1) / δ
  have hA : 0 < A := by dsimp [A]; positivity
  let B' := A * (R + r)
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  let r' := min (r / 4) (r ^ 2 / (64 * (B' + 1)))
  have hr' : 0 < r' := by dsimp [r']; positivity
  have hr'r : r' ≤ r := (min_le_left _ _).trans (by linarith)
  let T := r' / (K + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨R, T, hR, by dsimp [R]; linarith, hT, ?_⟩
  intro Q _ _ _ U g hU hg hb
  let U' := U ×ˢ Metric.ball (0 : Point) R
  let Γ : (Q × Point) × Point → Index → Index → Index → ℂ := fun p =>
    connection (fun y => g (p.1.1, y)) (ordinaryMetricInverse (fun y => g (p.1.1, y)))
      (p.1.2 + p.2)
  have hdomain (p : (Q × Point) × Point) (hp : p ∈ U' ×ˢ Metric.ball (0 : Point) R) :
      (p.1.1, p.1.2 + p.2) ∈ U ×ˢ Metric.ball (0 : Point) (ρ₀ / 2) := by
    refine ⟨hp.1.1, mem_ball_zero_iff.mpr ?_⟩
    have h1 := mem_ball_zero_iff.mp hp.1.2
    have h2 := mem_ball_zero_iff.mp hp.2
    exact (norm_add_le _ _).trans_lt (by dsimp [R] at h1 h2; linarith)
  have hG (q : Q) (hq : q ∈ U) (y : Point) (hy : y ∈ Metric.ball (0 : Point) ρ₀) (a b : Index) :
      AnalyticAt ℂ (fun z => g (q, z) a b) y :=
    AnalyticAt.comp (f := fun z : Point => (q, z)) (hg a b (q, y) ⟨hq, hy⟩)
      (analyticAt_const.prod analyticAt_id)
  have hΓAn : ∀ a b m, AnalyticOnNhd ℂ (fun p => Γ p a b m)
      (U' ×ˢ Metric.ball (0 : Point) R) := by
    intro a b m p hp
    have hmem := hdomain p hp
    have hdata : (p.1.1, p.1.2 + p.2) ∈ U ×ˢ Metric.ball (0 : Point) ρ₀ :=
      ⟨hmem.1, Metric.ball_subset_ball (half_le_self hρ.le) hmem.2⟩
    have hconn := GenericAnalyticGeodesic.analyticAt_connection_joint
      (fun (q : Q) (y : Point) => g (q, y)) (fun a' b' => hg a' b' _ hdata)
      (hb _ hdata).2.1 a b m
    exact AnalyticAt.comp (f := fun z : (Q × Point) × Point => (z.1.1, z.1.2 + z.2)) hconn
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd))
  have hΓBound : ∀ p ∈ U' ×ˢ Metric.ball (0 : Point) R,
      ∀ a b m, ‖Γ p a b m‖ ≤ C := by
    intro p hp a b m
    have hmem := hdomain p hp
    exact hΓb ρ₀ B (fun y => g (p.1.1, y)) hρ
      (fun y hy => hG p.1.1 hmem.1 y hy)
      (fun y hy => (hb (p.1.1, y) ⟨hmem.1, hy⟩).2.2)
      (p.1.2 + p.2) hmem.2 a b m
  obtain ⟨χ, hχ, hχData⟩ :=
    hFam (Q × Point) U' Γ (hU.prod Metric.isOpen_ball) hΓAn hΓBound
  let γ : Q × (Point × Point × ℂ) → Point := fun p =>
    p.2.1 + χ ((p.1, p.2.1), p.2.2.2 • p.2.2.1)
  have hsmall (k : Point) (t : ℂ) (hk : ‖k‖ < K) (ht : ‖t‖ < T) :
      t • k ∈ Metric.ball (0 : Point) r' := by
    rw [mem_ball_zero_iff, norm_smul]
    calc ‖t‖ * ‖k‖ ≤ ‖t‖ * (K + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < T * (K + 1) := mul_lt_mul_of_pos_right ht (by positivity)
      _ = r' := div_mul_cancel₀ _ (by positivity)
  have hγ : AnalyticOnNhd ℂ γ (U ×ˢ flowDom R K T) := by
    intro p hp
    have hp' : (p.1, p.2.1) ∈ U' := ⟨hp.1, mem_ball_zero_iff.mpr hp.2.1⟩
    have htk := Metric.ball_subset_ball hr'r (hsmall _ _ hp.2.2.1 hp.2.2.2)
    have hx : AnalyticAt ℂ (fun p : Q × (Point × Point × ℂ) => p.2.1) p :=
      analyticAt_fst.comp analyticAt_snd
    have hv : AnalyticAt ℂ (fun p : Q × (Point × Point × ℂ) => p.2.2.1) p :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have ht : AnalyticAt ℂ (fun p : Q × (Point × Point × ℂ) => p.2.2.2) p :=
      analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
    exact hx.add (AnalyticAt.comp
      (f := fun p : Q × (Point × Point × ℂ) => ((p.1, p.2.1), p.2.2.2 • p.2.2.1))
      (hχ _ ⟨hp', htk⟩) ((analyticAt_fst.prod hx).prod (ht.smul hv)))
  refine ⟨γ, hγ, ?_⟩
  intro q hq
  have hPt (x : Point) (hx : ‖x‖ < R) : (q, x) ∈ U' := ⟨hq, mem_ball_zero_iff.mpr hx⟩
  have hSlice (x : Point) (hx : ‖x‖ < R) :
      AnalyticOnNhd ℂ (fun u => χ ((q, x), u)) (Metric.ball (0 : Point) r) := by
    intro u hu
    exact AnalyticAt.comp (f := fun z : Point => ((q, x), z)) (hχ _ ⟨hPt x hx, hu⟩)
      (analyticAt_const.prod analyticAt_id)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    exact (AnalyticAt.comp (f := fun p : Point × Point × ℂ => (q, p))
      (hγ (q, p) ⟨hq, hp⟩) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  · intro x k hx hk
    let ψ := fun u : Point => χ ((q, x), u)
    obtain ⟨hz, hD, hχReal⟩ := hχData _ (hPt x hx)
    have hInit : HasDerivAt (fun t : ℂ => γ (q, x, k, t)) k 0 := by
      have hD₀ : HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) ((0 : ℂ) • k) := by
        simpa only [zero_smul] using hD
      have h := hD₀.comp_hasDerivAt 0 (ActualGeodesicAcceleration.radial_parameter_derivative k 0)
      have he : (fun s : ℂ => γ (q, x, k, s)) = fun s => x + (ψ ∘ fun z : ℂ => z • k) s := rfl
      rw [he]
      exact (h.congr_deriv (ContinuousLinearMap.id_apply k)).const_add x
    refine ⟨by simp only [γ, zero_smul, hz, add_zero], hInit.deriv, ?_⟩
    intro t ht
    have hΓ₀ (a b m : Index) : AnalyticAt ℂ (fun u => Γ ((q, x), u) a b m) (ψ 0) := by
      have he : ψ 0 = 0 := hz
      rw [he]
      exact AnalyticAt.comp (f := fun u : Point => ((q, x), u))
        (hΓAn a b m _ ⟨hPt x hx, Metric.mem_ball_self hR⟩)
        (analyticAt_const.prod analyticAt_id)
    have h := hTime ψ (fun u => Γ ((q, x), u)) r (hSlice x hx) hΓ₀
      (fun v hv => (hχReal v hv).2) k t (Metric.ball_subset_ball hr'r (hsmall k t hk ht))
    have hDv : deriv (fun z : ℂ => γ (q, x, k, z)) = deriv (fun z : ℂ => ψ (z • k)) :=
      deriv_const_add' x
    rw [hDv]
    exact h
  · intro x k t hx hk ht
    let ψ : Point → Point := fun u => χ ((q, x), u)
    let φ : Point → Point := (A : ℂ) • (ψ - id)
    have htk := hsmall k t hk ht
    have htk' := Metric.ball_subset_ball hr'r htk
    obtain ⟨_, hD₀, hχData'⟩ := hχData _ (hPt x hx)
    refine ⟨(norm_add_le _ _).trans_lt ?_, ?_⟩
    · have hξ := mem_ball_zero_iff.mp (hχData' _ htk').1
      change ‖x‖ + ‖ψ (t • k)‖ < ρ₀
      dsimp [R] at hx hξ
      exact by linarith
    have hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : Point) r) := by
      intro u hu
      change AnalyticAt ℂ ((A : ℂ) • (ψ - id)) u
      exact ((hSlice x hx u hu).sub analyticAt_id).const_smul
    have hφNorm : ∀ u ∈ Metric.ball (0 : Point) r, ‖φ u‖ ≤ B' := by
      intro u hu
      have hψNorm := mem_ball_zero_iff.mp (hχData' u hu).1
      have huNorm := mem_ball_zero_iff.mp hu
      rw [show φ u = (A : ℂ) • (ψ u - u) by rfl, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hA.le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hψNorm.le huNorm.le)) hA.le
    have hφHasD (u : Point) (L : Point →L[ℂ] Point) (hL : HasFDerivAt ψ L u) :
        HasFDerivAt φ ((A : ℂ) • (L - ContinuousLinearMap.id ℂ Point)) u :=
      (hL.sub (hasFDerivAt_id u)).const_smul (A : ℂ)
    have hφD₀ : fderiv ℂ φ 0 = 0 := by
      have h := (hφHasD 0 (ContinuousLinearMap.id ℂ Point) hD₀).fderiv
      simpa only [sub_self, smul_zero] using h
    have hBound := hCauchy r B' φ hr hφ hφNorm hφD₀ _ htk
    let D := fderiv ℂ ψ (t • k)
    have hD : HasFDerivAt ψ D (t • k) := (hSlice x hx _ htk').differentiableAt.hasFDerivAt
    have hγD : HasDerivAt (fun z : ℂ => γ (q, x, k, z)) (D k) t := by
      have h := hD.comp_hasDerivAt t (ActualGeodesicAcceleration.radial_parameter_derivative k t)
      have he : (fun s : ℂ => γ (q, x, k, s)) = fun s => x + (ψ ∘ fun z : ℂ => z • k) s := rfl
      rw [he]
      exact h.const_add x
    have hop := (fderiv ℂ φ (t • k)).le_opNorm k
    have hApply := congrArg (fun L : Point →L[ℂ] Point => L k) (hφHasD (t • k) D hD).fderiv
    change (fderiv ℂ φ (t • k)) k = ((A : ℂ) • (D - ContinuousLinearMap.id ℂ Point)) k at hApply
    rw [hApply] at hop
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hA.le] at hop
    have hAδ : A * δ = K + 1 := div_mul_cancel₀ _ hδ.ne'
    rw [hγD.deriv]
    apply le_of_mul_le_mul_left _ hA
    calc A * ‖D k - k‖ ≤ ‖fderiv ℂ φ (t • k)‖ * ‖k‖ := hop
      _ ≤ (1 / 2) * ‖k‖ := mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
      _ ≤ K + 1 := by linarith
      _ = A * δ := hAδ.symm

end ProjectiveTwistorEinsteinGerms.Cards
