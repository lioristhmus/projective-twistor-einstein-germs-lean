module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_selected_ray_test_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_connection_analytic_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem j6_hit_geo {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    IsGeodesicFlowOn g R K T γ := h.2.2.2.2.2.2.1

private theorem j6_hit_stay {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀ :=
  h.2.2.2.2.2.2.2.2.1

private theorem j6_frame_det_ne_zero {M F : Matrix Index Index ℂ}
    (hGram : Fᵀ * M * F = FixedTangent.metric) : F.det ≠ 0 := by
  have hmet : FixedTangent.metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  intro h0
  have hd := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
  exact hmet hd.symm


private theorem off_block (U V A θ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (h : ∀ i j : Fin 2,
      ((j1FullSpinConn U V A θ).transpose * i3InfinityCov c +
        i3InfinityCov c * j1FullSpinConn U V A θ)
          (Fin.castAdd 2 i) (Fin.natAdd 2 j) = 0) : A = c • θ := by
  have h₀₀ := h 0 0
  have h₀₁ := h 0 1
  have h₁₀ := h 1 0
  have h₁₁ := h 1 1
  have e₀ : Fin.castAdd 2 (0 : Fin 2) = (0 : Fin 4) := rfl
  have e₁ : Fin.castAdd 2 (1 : Fin 2) = (1 : Fin 4) := rfl
  have e₂ : Fin.natAdd 2 (0 : Fin 2) = (2 : Fin 4) := rfl
  have e₃ : Fin.natAdd 2 (1 : Fin 2) = (3 : Fin 4) := rfl
  simp [e₀,e₁,Matrix.mul_apply,Fin.sum_univ_four,j1FullSpinConn,j1SpinConnBlock,
    j1Block4,j1Adj2,i3InfinityCov,i3InfinityCovOver,i3Block4,i3SympJOver]
    at h₀₀ h₀₁ h₁₀ h₁₁
  ext i j
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show Complex.I * (A i j - (c • θ) i j) = 0 from ?_)).resolve_left
    Complex.I_ne_zero
  simp only [Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j
  · change Complex.I * (A 0 0 - c * θ 0 0) = 0
    linear_combination -h₁₀
  · change Complex.I * (A 0 1 - c * θ 0 1) = 0
    linear_combination -h₁₁
  · change Complex.I * (A 1 0 - c * θ 1 0) = 0
    linear_combination h₀₀
  · change Complex.I * (A 1 1 - c * θ 1 1) = 0
    linear_combination h₀₁

private theorem null_matrix_ext (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {B M : Matrix Index Index ℂ} {c : ℂ} {K : ℝ} (hK : 0 < K)
    (hs : ∀ i j, B i j = B j i) (hd : B.det ≠ 0)
    (h : ∀ v : Point, ‖v‖ < K → metricPair B v v = 0 → M.mulVec v = c • v) :
    M = c • (1 : Matrix Index Index ℂ) := by
  let A := Matrix.toLin' M - Matrix.toLin' (c • (1 : Matrix Index Index ℂ))
  have hk : Submodule.span ℂ {v : Point | metricPair B v v = 0} ≤ LinearMap.ker A := by
    rw [Submodule.span_le]
    intro v hv
    change metricPair B v v = 0 at hv
    let b := K / (‖v‖ + 1)
    have hb : 0 < b := by unfold b; positivity
    have hnb : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hsmall : ‖(b : ℂ) • v‖ < K := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
      change K / (‖v‖ + 1) * ‖v‖ < K
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖v‖ + 1)]
      linarith only [hK]
    have he := h ((b : ℂ) • v) hsmall (by
      unfold metricPair at hv ⊢
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hv, smul_zero, smul_zero])
    rw [Matrix.mulVec_smul, smul_comm c] at he
    have he' : M.mulVec v = c • v := smul_right_injective _ hnb he
    apply LinearMap.mem_ker.mpr
    simp [A,he']
  rw [hj2.2.2.1.1 B hs hd] at hk
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hk (show v ∈ (⊤ : Submodule ℂ Point) from trivial)))

private theorem parallel_test (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {Γ G Φ : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {c : ℂ → ℂ} {T : ℝ} (hT : 0 < T)
    (hode : J2IsRayMatrixODEOn (Metric.ball 0 T) Γ G)
    (htrace : ∀ t ∈ Metric.ball (0 : ℂ) T, (Γ t).trace = 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), Φ t = i3InfinityCov (c t))
    (hP : ∀ᶠ t in 𝓝 (0 : ℂ), Φ t = j3PullbackTwoForm (G t) (Φ 0)) :
    ∀ i j : Fin 2, ((Γ 0).transpose * i3InfinityCov (c 0) +
      i3InfinityCov (c 0) * Γ 0) (Fin.castAdd 2 i) (Fin.natAdd 2 j) = 0 := by
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds (0 : ℂ) hT) (show {t | Φ t =
      j3PullbackTwoForm (G t) (Φ 0)} ∈ 𝓝 (0 : ℂ) from hP))
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) d := Metric.mem_ball_self hd
  have ho : J2IsRayMatrixODEOn (Metric.ball 0 d) Γ G :=
    ⟨hz,hode.2.1,fun t ht => hode.2.2 t (hb ht).1⟩
  have hsol := hj2.1.2.1 (Metric.ball 0 d) Γ G Metric.isOpen_ball (convex_ball 0 d)
    ho (fun t ht => htrace t (hb ht).1)
  have hpar := (hsol.2.2.2.2.2.2.2.1 Φ).mpr fun _ ht => (hb ht).2
  intro i j
  have hentry := hpar 0 hz (Fin.castAdd 2 i) (Fin.natAdd 2 j)
  rw [hc.self_of_nhds] at hentry
  have hzero : HasDerivAt (fun t => Φ t (Fin.castAdd 2 i) (Fin.natAdd 2 j)) 0 0 := by
    refine (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hc] with t ht
    rw [ht]
    fin_cases i <;> fin_cases j <;> rfl
  exact hentry.unique hzero

theorem S_j_2_regular_selected_ray_test_v6_v1
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hLT : T_j_2_regular_connection_analytic_v6) : T_j_2_regular_selected_ray_test_v6 := by
  intro g F γ ρ r K Tm P hHit hRad hP ω L Φ
  have hT : 0 < Tm := by linarith only [hHit.1,hHit.2.1]
  have hreg := hHit.2.2.2.2.1
  constructor
  · intro hL hpar
    filter_upwards [hL.eventually_nhds, hpar, Metric.ball_mem_nhds (0 : Point) hHit.1] with x hnear hx hxr
    rw [Metric.mem_ball,dist_zero_right] at hxr
    have hxρ := hxr.trans hHit.2.2.1
    apply null_matrix_ext hj2 hHit.2.2.2.1 (hreg x hxρ).2.1 (hreg x hxρ).2.2
    intro k hk hn
    have hγ := ((j6_hit_geo hHit).2 x k hxr hk)
    have hγt : Tendsto (γ x k) (𝓝 (0 : ℂ)) (𝓝 x) := by
      have hh := hHit.2.2.2.2.2.2.2.2.2.1
      have h0 : (x,k,(0:ℂ)) ∈ flowDom r K Tm := ⟨hxr,hk,by simpa using hT⟩
      have ht : ContinuousAt (γ x k) 0 :=
        (hh (x,k,0) h0).continuousAt.comp (f := fun t : ℂ => (x,k,t)) (continuousAt_const.prodMk
          (continuousAt_const.prodMk continuousAt_id))
      simpa only [hγ.1] using ht.tendsto
    have htest := parallel_test hj2 (Φ := fun t => Φ (γ x k t))
      (c := fun t => L (γ x k t) / 6) hT (hP x k hxr hk)
      (fun t ht => (hLT.2.1 (j6_hit_stay hHit x k t hxr hk (by
        simpa only [Metric.mem_ball,dist_zero_right] using ht)) hreg hRad _).2.2.2.2)
      (hγt.eventually hnear) (by simpa only [hγ.1] using hx k hk hn)
    simp only [hγ.1,hγ.2.1,j2RegularLTConnV6] at htest
    have hs := off_block _ _ _ _ _ htest
    have he : (F x)⁻¹.mulVec ((normalSchoutenSharp g x).mulVec k) =
        (L x / 6) • (F x)⁻¹.mulVec k :=
      funext fun i => congrArg (fun U : Matrix (Fin 2) (Fin 2) ℂ => U i.1 i.2) hs
    have hd := j6_frame_det_ne_zero (hRad.2 x (by simpa using hxρ)).2.1
    have hh := congrArg (F x).mulVec he
    have hinv : ∀ v : Point, (F x).mulVec ((F x)⁻¹.mulVec v) = v := by
       intro v
       rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
    rwa [Matrix.mulVec_smul, hinv, hinv] at hh
  · intro Λ x k hx hk hyes t ht
    let U := fun s => SpinConnectionAlgebra.alpha (j6FrameConn g F (γ x k s) (deriv (γ x k) s))
    let V := fun s => SpinConnectionAlgebra.beta (j6FrameConn g F (γ x k s) (deriv (γ x k) s))
    let θ := fun s => i3SolderMat ((F (γ x k s))⁻¹.mulVec (deriv (γ x k) s))
    have htf : ∀ s ∈ Metric.ball (0 : ℂ) Tm,
        SpinConnectionAlgebra.TraceFree (U s) ∧ SpinConnectionAlgebra.TraceFree (V s) := by
      intro s hs
      have h := hLT.2.1 (j6_hit_stay hHit x k s hx hk (by
        simpa only [Metric.mem_ball,dist_zero_right] using hs)) hreg hRad (deriv (γ x k) s)
      exact ⟨h.2.1,h.2.2.1⟩
    have hode : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
        (fun s => j6EinsteinLTConn Λ g F (γ x k s) (deriv (γ x k) s)) (P x k) := by
      have h := hP x k hx hk
      refine ⟨h.1,h.2.1,fun s hs => ?_⟩
      intro i j
      dsimp only
      rw [← (hyes s (by simpa only [Metric.mem_ball,dist_zero_right] using hs)).2]
      exact h.2.2 s hs i j
    have h := ((hj2.2.2.2.1.1 Λ).2.2.2.2.2.2.2.2.2 (Metric.ball (0 : ℂ) Tm) U V θ
      (P x k) Metric.isOpen_ball (convex_ball 0 Tm) htf hode).2 t (by simpa using ht)
    have hz := (hyes 0 (by simpa using hT)).1
    rw [((j6_hit_geo hHit).2 x k hx hk).1] at hz
    refine ⟨?_,h⟩
    rw [(hyes t ht).1,hz]
    exact h.1.symm

end ProjectiveTwistorEinsteinGerms.Cards

end
