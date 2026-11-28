module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_pullback_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_partial_fderiv_apply
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tg_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Metric

open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback

open scoped Topology

private theorem jetTrunc_of_coeffs (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ k ≤ N, ampTaylorCoeff f k = ampTaylorCoeff g k) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private theorem coeffs_of_jetTrunc (reads : T_6_jet_coeff_trunc_formula) (N : ℕ) {f g : ℂ → ℂ}
    (h : jetTrunc N f = jetTrunc N g) (k : ℕ) (hk : k ≤ N) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  have e := congrArg (fun z => jetCoeff N z k) h
  simp only [reads N f k, reads N g k] at e
  simpa [hk] using e

private theorem ampTaylorCoeff_congr_germ {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

/-- The derivative of one coordinate. -/
private theorem coordFDeriv_apply (G : MPt → MPt) (x : MPt) (h : DifferentiableAt ℂ G x) (c : Index)
    (v : MPt) : fderiv ℂ (fun y => G y c) x v = fderiv ℂ G x v c := by
  have hc : HasFDerivAt (fun y => G y c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).comp (fderiv ℂ G x)) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).hasFDerivAt.comp x h.hasFDerivAt
  rw [hc.fderiv]
  rfl

/-- Jets of `Σ_d (Σ_c J_ca G_cd) J_db`. -/
private theorem jetTrunc_pullbackEntry (tgJetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_tg_jet_trunc_finset_sum) (ring : T_6_jet_trunc_ring_hom) (N : ℕ)
    (J G : ℂ → Matrix Index Index ℂ)
    (aJ : ∀ c a, AnalyticAt ℂ (fun ε => J ε c a) 0) (aG : ∀ c d, AnalyticAt ℂ (fun ε => G ε c d) 0)
    (a b : Index) :
    AnalyticAt ℂ (fun ε => ∑ d, (∑ c, J ε c a * G ε c d) * J ε d b) 0 ∧
    jetTrunc N (fun ε => ∑ d, (∑ c, J ε c a * G ε c d) * J ε d b) =
      ∑ d, (∑ c, jetTrunc N (fun ε => J ε c a) * jetTrunc N (fun ε => G ε c d)) *
        jetTrunc N (fun ε => J ε d b) := by
  have inner (d : Index) : AnalyticAt ℂ (fun ε => ∑ c, J ε c a * G ε c d) 0 :=
    Finset.analyticAt_fun_sum _ fun c _ => (aJ c a).mul (aG c d)
  have term (d : Index) : AnalyticAt ℂ (fun ε => (∑ c, J ε c a * G ε c d) * J ε d b) 0 :=
    (inner d).mul (aJ d b)
  refine ⟨Finset.analyticAt_fun_sum _ fun d _ => term d, ?_⟩
  have hs := tgJetTrunc_finset_sum ring N Finset.univ
    (fun d ε => (∑ c, J ε c a * G ε c d) * J ε d b) (fun d _ => term d)
  refine hs.trans (Finset.sum_congr rfl fun d _ => ?_)
  have hm := (ring N (fun ε => ∑ c, J ε c a * G ε c d) (fun ε => J ε d b) (inner d) (aJ d b)).2.1
  refine hm.trans ?_
  congr 1
  have hi := tgJetTrunc_finset_sum ring N Finset.univ
    (fun c ε => J ε c a * G ε c d) (fun c _ => (aJ c a).mul (aG c d))
  refine hi.trans (Finset.sum_congr rfl fun c _ => ?_)
  exact (ring N (fun ε => J ε c a) (fun ε => G ε c d) (aJ c a) (aG c d)).2.1

/-- One side: on a small ball around the mark, the Jacobian entries of the spatial slices
are the joint derivative applied to spatial vectors, and analytic in the amplitude. -/
private theorem jacobianSide (partialFDeriv_apply : T_6_3_partial_fderiv_apply) (Φ : ℂ × MPt → MPt) (hΦ : AnalyticAt ℂ Φ (0, 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ u ∈ ball ((0:ℂ), (0:MPt)) ρ, AnalyticAt ℂ Φ u) ∧
      ∀ x ∈ ball (0:MPt) (ρ / 2), ∀ c a : Index,
        AnalyticAt ℂ (fun ε => jacobian (fun y => Φ (ε, y)) x c a) 0 := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hΦ.eventually_analyticAt.and hΦ.fderiv.eventually_analyticAt)
  refine ⟨ρ, hρ, fun u hu => (hb u hu).1, ?_⟩
  intro x hx c a
  have mem (ε : ℂ) (he : ε ∈ ball (0:ℂ) (ρ / 2)) : (ε, x) ∈ ball ((0:ℂ), (0:MPt)) ρ := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (by linarith) he, ball_subset_ball (by linarith) hx⟩
  have eq : (fun ε => fderiv ℂ Φ (ε, x) (0, Pi.single a 1) c) =ᶠ[𝓝 (0:ℂ)]
      fun ε => jacobian (fun y => Φ (ε, y)) x c a := by
    filter_upwards [ball_mem_nhds (0:ℂ) (half_pos hρ)] with ε he
    rw [jacobian_apply, partialFDeriv_apply Φ ε x ((hb _ (mem ε he)).1.differentiableAt)]
  refine AnalyticAt.congr ?_ eq
  have h0 : AnalyticAt ℂ (fderiv ℂ Φ) ((0:ℂ), x) := (hb _ (mem 0 (mem_ball_self (half_pos hρ)))).2
  have hl := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).comp
    (ContinuousLinearMap.apply ℂ MPt ((0:ℂ), (Pi.single a 1 : MPt)))).analyticAt (fderiv ℂ Φ ((0:ℂ), x))
  exact (hl.comp h0).comp (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)

/-- Group 4, analytic part: the amplitude jets of the pulled-back physical metric agree
near the mark. -/
private theorem pullbackMetricJets (partialFDeriv_apply : T_6_3_partial_fderiv_apply) (tgJetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_tg_jet_trunc_finset_sum) (comp : T_6_jet_multivariate_comp_vec)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (ring : T_6_jet_trunc_ring_hom) (N : ℕ)
    (Ef Ec : ℂ × MPt → MPt) (hEf : AnalyticAt ℂ Ef (0, 0)) (hEc : AnalyticAt ℂ Ec (0, 0))
    (zf : Ef (0, 0) = 0) (zc : Ec (0, 0) = 0)
    (ej : ∀ᶠ y in 𝓝 (0:MPt), jetTruncVec N (fun ε => Ef (ε, y)) = jetTruncVec N (fun ε => Ec (ε, y)))
    (gf gc : ℂ → CoordinateFields.MetricField) (r : ℝ) (hr : 0 < r)
    (agf : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => gf u.1 u.2 a b) (ball 0 r ×ˢ ball 0 r))
    (agc : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => gc u.1 u.2 a b) (ball 0 r ×ˢ ball 0 r))
    (gj : ∀ y ∈ ball (0:PlaneWaves.Point) r, ∀ a b,
      jetTrunc N (fun ε => gf ε y a b) = jetTrunc N (fun ε => gc ε y a b)) :
    ∀ᶠ x in 𝓝 (0:MPt), ∀ a b,
      AnalyticAt ℂ (fun ε => pullback (fun y => Ef (ε, y)) (gf ε) x a b) 0 ∧
      AnalyticAt ℂ (fun ε => pullback (fun y => Ec (ε, y)) (gc ε) x a b) 0 ∧
      jetTrunc N (fun ε => pullback (fun y => Ef (ε, y)) (gf ε) x a b) =
        jetTrunc N (fun ε => pullback (fun y => Ec (ε, y)) (gc ε) x a b) := by
  obtain ⟨ρf, hρf, anf, jf⟩ := (jacobianSide partialFDeriv_apply) Ef hEf
  obtain ⟨ρc, hρc, anc, jc⟩ := (jacobianSide partialFDeriv_apply) Ec hEc
  let ρ := min ρf ρc
  have hρ : 0 < ρ := lt_min hρf hρc
  -- the stored inverse evaluation at amplitude zero stays in the metric ball
  have cf : ContinuousAt (fun x : MPt => Ef (0, x)) 0 :=
    hEf.continuousAt.comp (f := fun x : MPt => ((0:ℂ), x)) (continuousAt_const.prodMk continuousAt_id)
  have cc : ContinuousAt (fun x : MPt => Ec (0, x)) 0 :=
    hEc.continuousAt.comp (f := fun x : MPt => ((0:ℂ), x)) (continuousAt_const.prodMk continuousAt_id)
  have inf : ∀ᶠ x in 𝓝 (0:MPt), Ef (0, x) ∈ ball (0:PlaneWaves.Point) r := by
    have h := cf.tendsto
    simp only [zf] at h
    exact h.eventually (ball_mem_nhds _ hr)
  have inc : ∀ᶠ x in 𝓝 (0:MPt), Ec (0, x) ∈ ball (0:PlaneWaves.Point) r := by
    have h := cc.tendsto
    simp only [zc] at h
    exact h.eventually (ball_mem_nhds _ hr)
  filter_upwards [ball_mem_nhds (0:MPt) (half_pos hρ), ej.eventually_nhds, ej, inf, inc]
    with x hx near at0 xf xc
  have hρ1 : ρ ≤ ρf := min_le_left _ _
  have hρ2 : ρ ≤ ρc := min_le_right _ _
  have hxf : x ∈ ball (0:MPt) (ρf / 2) := ball_subset_ball (by linarith [hρ1]) hx
  have hxc : x ∈ ball (0:MPt) (ρc / 2) := ball_subset_ball (by linarith [hρ2]) hx
  -- spatial slices are analytic in the amplitude
  have slice {Φ : ℂ × MPt → MPt} (ρ' : ℝ) (hΦ : ∀ u ∈ ball ((0:ℂ), (0:MPt)) ρ', AnalyticAt ℂ Φ u)
      (hx' : x ∈ ball (0:MPt) (ρ' / 2)) (hρ' : 0 < ρ') : AnalyticAt ℂ (fun ε => Φ (ε, x)) 0 := by
    have m : ((0:ℂ), x) ∈ ball ((0:ℂ), (0:MPt)) ρ' := by
      rw [← ball_prod_same]
      exact ⟨mem_ball_self hρ', ball_subset_ball (by linarith) hx'⟩
    exact (hΦ _ m).comp (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const)
  have yf := slice ρf anf hxf hρf
  have yc := slice ρc anc hxc hρc
  -- jets of the Jacobian entries
  have jac (c a : Index) : jetTrunc N (fun ε => jacobian (fun y => Ef (ε, y)) x c a) =
      jetTrunc N (fun ε => jacobian (fun y => Ec (ε, y)) x c a) := by
    let U : Set MPt := ball 0 (ρ / 2)
    have side {Φ : ℂ × MPt → MPt} (ρ' : ℝ) (hρ' : ρ ≤ ρ')
        (hΦ : ∀ u ∈ ball ((0:ℂ), (0:MPt)) ρ', AnalyticAt ℂ Φ u) (k : ℕ) :
        ampTaylorCoeff (fun ε => jacobian (fun y => Φ (ε, y)) x c a) k =
          fderiv ℂ (fun y => ampTaylorCoeff (fun ε => Φ (ε, y) c) k) x (Pi.single a 1) := by
      have box : ∀ u ∈ ball (0:ℂ) (ρ / 2) ×ˢ U, AnalyticAt ℂ Φ u := by
        intro u hu
        apply hΦ
        rw [← ball_prod_same]
        exact ⟨ball_subset_ball (by linarith [hρ']) hu.1, ball_subset_ball (by linarith [hρ']) hu.2⟩
      have an : AnalyticOnNhd ℂ (fun u : ℂ × MPt => Φ u c) (ball (0:ℂ) (ρ / 2) ×ˢ U) := by
        intro u hu
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _
          |>.comp (box u hu)
      have card := (commute MPt U (ρ / 2) (fun u => Φ u c) isOpen_ball (half_pos hρ) an).2
        k 1 x hx (fun _ => Pi.single a 1)
      simp only [iteratedFDeriv_one_apply] at card
      rw [card]
      apply ampTaylorCoeff_congr_germ
      filter_upwards [ball_mem_nhds (0:ℂ) (half_pos hρ)] with ε he
      rw [jacobian_apply]
      exact (coordFDeriv_apply (fun y => Φ (ε, y)) x
        (((box (ε, x) ⟨he, hx⟩).differentiableAt).comp x
          ((differentiableAt_const ε).prodMk differentiableAt_id)) c (Pi.single a 1)).symm
    apply jetTrunc_of_coeffs
    intro k hk
    rw [side ρf hρ1 anf k, side ρc hρ2 anc k]
    have e : (fun y => ampTaylorCoeff (fun ε => Ef (ε, y) c) k) =ᶠ[𝓝 x]
        fun y => ampTaylorCoeff (fun ε => Ec (ε, y) c) k := by
      filter_upwards [near] with y hy
      exact coeffs_of_jetTrunc reads N (congrFun hy c) k hk
    rw [e.fderiv_eq]
  -- jets of the metric read at the moving point
  have met (c d : Index) : jetTrunc N (fun ε => gf ε (Ef (ε, x)) c d) =
      jetTrunc N (fun ε => gc ε (Ec (ε, x)) c d) := by
    let F : ℂ × (Index → ℂ) → Unit → ℂ := fun u _ => gf u.1 u.2 c d
    let G : ℂ × (Index → ℂ) → Unit → ℂ := fun u _ => gc u.1 u.2 c d
    have aF : AnalyticAt ℂ F (0, Ef (0, x)) :=
      analyticAt_pi_iff.mpr fun _ => agf c d _ ⟨mem_ball_self hr, xf⟩
    have aG : AnalyticAt ℂ G (0, Ef (0, x)) :=
      analyticAt_pi_iff.mpr fun _ => agc c d _ ⟨mem_ball_self hr, xf⟩
    have same : ∀ᶠ y in 𝓝 (Ef (0, x)),
        jetTruncVec N (fun ε => F (ε, y)) = jetTruncVec N (fun ε => G (ε, y)) := by
      filter_upwards [isOpen_ball.mem_nhds xf] with y hy
      funext u
      exact gj y hy c d
    have h := comp Index Unit N F G (fun ε => Ef (ε, x)) (fun ε => Ec (ε, x)) yf yc aF aG same at0
    exact congrFun h ()
  -- analyticity of the factors
  have aJf (c a : Index) := jf x hxf c a
  have aJc (c a : Index) := jc x hxc c a
  have aGf (c d : Index) : AnalyticAt ℂ (fun ε => gf ε (Ef (ε, x)) c d) 0 :=
    (agf c d _ ⟨mem_ball_self hr, xf⟩).comp (f := fun ε : ℂ => (ε, Ef (ε, x)))
      (g := fun u : ℂ × PlaneWaves.Point => gf u.1 u.2 c d) (analyticAt_id.prod yf)
  have aGc (c d : Index) : AnalyticAt ℂ (fun ε => gc ε (Ec (ε, x)) c d) 0 :=
    (agc c d _ ⟨mem_ball_self hr, xc⟩).comp (f := fun ε : ℂ => (ε, Ec (ε, x)))
      (g := fun u : ℂ × PlaneWaves.Point => gc u.1 u.2 c d) (analyticAt_id.prod yc)
  intro a b
  have ef := (jetTrunc_pullbackEntry tgJetTrunc_finset_sum) ring N (fun ε => jacobian (fun y => Ef (ε, y)) x)
    (fun ε => gf ε (Ef (ε, x))) aJf aGf a b
  have ec := (jetTrunc_pullbackEntry tgJetTrunc_finset_sum) ring N (fun ε => jacobian (fun y => Ec (ε, y)) x)
    (fun ε => gc ε (Ec (ε, x))) aJc aGc a b
  have unfoldF : (fun ε => pullback (fun y => Ef (ε, y)) (gf ε) x a b) =
      fun ε => ∑ d, (∑ c, jacobian (fun y => Ef (ε, y)) x c a * gf ε (Ef (ε, x)) c d) *
        jacobian (fun y => Ef (ε, y)) x d b := by
    funext ε
    simp only [pullback, Matrix.mul_apply, Matrix.transpose_apply]
  have unfoldC : (fun ε => pullback (fun y => Ec (ε, y)) (gc ε) x a b) =
      fun ε => ∑ d, (∑ c, jacobian (fun y => Ec (ε, y)) x c a * gc ε (Ec (ε, x)) c d) *
        jacobian (fun y => Ec (ε, y)) x d b := by
    funext ε
    simp only [pullback, Matrix.mul_apply, Matrix.transpose_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [unfoldF]
    exact ef.1
  · rw [unfoldC]
    exact ec.1
  · rw [unfoldF, unfoldC, ef.2, ec.2]
    simp only [jac, met]

/-- The card `T_6_3_pullback_metric_jets`. -/
theorem S_6_3_pullback_metric_jets_v1
    (h1 : T_6_3_partial_fderiv_apply)
    (h2 : T_6_3_tg_jet_trunc_finset_sum)
    (h3 : T_6_jet_multivariate_comp_vec)
    (h4 : T_6_amp_coeff_spatial_deriv)
    (h5 : T_6_jet_coeff_trunc_formula)
    (h6 : T_6_jet_trunc_ring_hom) :
    T_6_3_pullback_metric_jets := by
  unfold T_6_3_pullback_metric_jets
  intro N Ef Ec hEf hEc zf zc ej gf gc r hr agf agc gj
  exact @pullbackMetricJets h1 (fun _ => h2) h3 h4 h5 h6 N Ef Ec hEf hEc zf zc ej gf gc r hr agf agc gj

end ProjectiveTwistorEinsteinGerms.Cards
