module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_field_jets_near_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_hilbert_gap_first_jet_on_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_gap_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_negate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology BigOperators

private def SameJet (N : ℕ) (f g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧ jetTrunc N f = jetTrunc N g

private theorem SameJet.const (N : ℕ) (c : ℂ) : SameJet N (fun _ => c) (fun _ => c) :=
  ⟨analyticAt_const, analyticAt_const, rfl⟩

private theorem SameJet.mul (ringJet : T_6_jet_trunc_ring_hom) {N : ℕ}
    {f g h k : ℂ → ℂ} (a : SameJet N f g) (b : SameJet N h k) :
    SameJet N (fun ε => f ε * h ε) (fun ε => g ε * k ε) := by
  refine ⟨a.1.fun_mul b.1, a.2.1.fun_mul b.2.1, ?_⟩
  rw [(ringJet N f h a.1 b.1).2.1, (ringJet N g k a.2.1 b.2.1).2.1, a.2.2, b.2.2]

private theorem SameJet.sum (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) {ι : Type} [Fintype ι] (ringJet : T_6_jet_trunc_ring_hom)
    {N : ℕ} {f g : ι → ℂ → ℂ} (h : ∀ i, SameJet N (f i) (g i)) :
    SameJet N (fun ε => ∑ i, f i ε) (fun ε => ∑ i, g i ε) := by
  refine ⟨Finset.univ.analyticAt_fun_sum (fun i _ => (h i).1),
    Finset.univ.analyticAt_fun_sum (fun i _ => (h i).2.1), ?_⟩
  rw [jetTrunc_finset_sum ringJet N Finset.univ f (fun i _ => (h i).1),
    jetTrunc_finset_sum ringJet N Finset.univ g (fun i _ => (h i).2.1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2

private theorem SameJet.sub (jetTrunc_negate : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_negate) (ringJet : T_6_jet_trunc_ring_hom) {N : ℕ}
    {f g h k : ℂ → ℂ} (a : SameJet N f g) (b : SameJet N h k) :
    SameJet N (fun ε => f ε - h ε) (fun ε => g ε - k ε) := by
  refine ⟨a.1.fun_sub b.1, a.2.1.fun_sub b.2.1, ?_⟩
  simp only [sub_eq_add_neg]
  rw [(ringJet N _ _ a.1 b.1.fun_neg).1, (ringJet N _ _ a.2.1 b.2.1.fun_neg).1,
    jetTrunc_negate ringJet N h b.1, jetTrunc_negate ringJet N k b.2.1, a.2.2, b.2.2]

/-- At each fixed model point the signed pulled-back Hilbert gap used by the
prescribed Moser equation has the same amplitude jet. Only the metric and
radial frame at the actual physical hit base are compared. -/
private theorem actualHilbertGapJets_from_metric_frame (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (jetTrunc_negate : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_negate) (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ)
    (P : GenerationPresentation) (i : K5Chart) (z v : P9Pt)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ) :
    let x := hitBase (P.physicalChart i) (P.toPhysical i z)
    (∀ p q, AnalyticAt ℂ (fun ε => g ε x p q) 0 ∧ AnalyticAt ℂ (fun ε => h ε x p q) 0 ∧
      jetTrunc N (fun ε => g ε x p q) = jetTrunc N (fun ε => h ε x p q)) →
    (∀ p q, AnalyticAt ℂ (fun ε => F ε x p q) 0 ∧ AnalyticAt ℂ (fun ε => G ε x p q) 0 ∧
      jetTrunc N (fun ε => F ε x p q) = jetTrunc N (fun ε => G ε x p q)) →
    jetTrunc N (fun ε => actualHilbertGap P (g ε) (F ε) i z v) =
      jetTrunc N (fun ε => actualHilbertGap P (h ε) (G ε) i z v) := by
  intro x metric frame
  let c := P.physicalChart i
  let y := P.toPhysical i z
  let d := fderiv ℂ (P.toPhysical i) z v
  have dir (p : Index) : SameJet N (fun ε => canonDir (F ε) c y p) (fun ε => canonDir (G ε) c y p) := by
    exact (SameJet.sum jetTrunc_finset_sum) ringJet (fun j : Index => SameJet.mul ringJet (frame p j) (SameJet.const N (nullDir c (hitDir y) j)))
  have covec (q : Index) : SameJet N (fun ε => hilbertCovec (g ε) (F ε) c y q)
      (fun ε => hilbertCovec (h ε) (G ε) c y q) :=
    (SameJet.sum jetTrunc_finset_sum) ringJet fun j => SameJet.mul ringJet (dir j) (metric j q)
  have form : SameJet N (fun ε => hilbertForm (g ε) (F ε) P.physicalChart i y d)
      (fun ε => hilbertForm (h ε) (G ε) P.physicalChart i y d) := by
    simp only [hilbertForm, sum_apply, smul_apply, smul_eq_mul]
    exact (SameJet.sum jetTrunc_finset_sum) ringJet fun j => SameJet.mul ringJet (covec j) (SameJet.const N (hitCoordCLM c j d))
  exact ((SameJet.sub jetTrunc_negate) ringJet (SameJet.mul ringJet (SameJet.const N (generationHilbertFrameSign i)) form)
    (SameJet.const N (k5AlphaCLM z v))).2.2

private theorem scalarSpatialDerivativeJet (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (basic : T_5_jet_coeff_basic)
    (N : ℕ) {U : Set P9Pt} {r : ℝ} (op : IsOpen U) (hr : 0 < r)
    (f h : ℂ × P9Pt → ℂ) (af : AnalyticOnNhd ℂ f (Metric.ball 0 r ×ˢ U))
    (ah : AnalyticOnNhd ℂ h (Metric.ball 0 r ×ˢ U)) {z : P9Pt} (hz : z ∈ U)
    (eqn : ∀ᶠ y in 𝓝 z, jetTrunc N (fun ε => f (ε,y)) = jetTrunc N (fun ε => h (ε,y)))
    (u : P9Pt) :
    jetTrunc N (fun ε => fderiv ℂ (fun y => f (ε,y)) z u) =
      jetTrunc N (fun ε => fderiv ℂ (fun y => h (ε,y)) z u) := by
  apply (basic N).2.2.2.2.2
  intro n hn
  have same : (fun y => ampTaylorCoeff (fun ε => f (ε,y)) n) =ᶠ[𝓝 z]
      (fun y => ampTaylorCoeff (fun ε => h (ε,y)) n) := by
    filter_upwards [eqn] with y hy
    have hn' := congrArg (fun s => jetCoeff N s n) hy
    rwa [reads, reads, ite_eq_left hn, ite_eq_left hn] at hn'
  have df := (commute P9Pt U r f op hr af).2 n 1 z hz (fun _ => u)
  have dh := (commute P9Pt U r h op hr ah).2 n 1 z hz (fun _ => u)
  simp only [iteratedFDeriv_one_apply] at df dh
  rw [reads, reads, ite_eq_left hn, ite_eq_left hn, ← df, ← dh, same.fderiv_eq (𝕜 := ℂ)]

private theorem actualFormDerivativeAtAmplitude (α : ℂ × P9Pt → P9Pt →L[ℂ] ℂ)
    {z : P9Pt} {ε : ℂ} (h : AnalyticAt ℂ α (ε,z)) (u v : P9Pt) :
    fderiv ℂ (fun y => α (ε,y) v) z u = fderiv ℂ (fun y => α (ε,y)) z u v ∧
    fderiv ℂ (fun y => α (ε,y)) z u v = fderiv ℂ α (ε,z) (0,u) v := by
  have slice := (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z)
  have der := h.differentiableAt.hasFDerivAt.comp z slice
  let eval := ContinuousLinearMap.apply ℂ ℂ v
  have he := eval.hasFDerivAt.comp z der
  exact ⟨by rw [show fderiv ℂ (fun y => α (ε,y) v) z = _ from he.fderiv,
    show fderiv ℂ (fun y => α (ε,y)) z = _ from der.fderiv]; rfl,
    by rw [show fderiv ℂ (fun y => α (ε,y)) z = _ from der.fderiv]; rfl⟩

private theorem exteriorJetsFromGerms (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (jetTrunc_negate : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_negate) (ringJet : T_6_jet_trunc_ring_hom)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (N : ℕ) {U : Set P9Pt} {r : ℝ} (op : IsOpen U) (hr : 0 < r)
    (α β : ℂ × P9Pt → P9Pt →L[ℂ] ℂ) (a : AnalyticOnNhd ℂ α (Metric.ball 0 r ×ˢ U))
    (b : AnalyticOnNhd ℂ β (Metric.ball 0 r ×ˢ U)) {z : P9Pt} (hz : z ∈ U)
    (eqn : ∀ v, ∀ᶠ y in 𝓝 z, jetTrunc N (fun ε => α (ε,y) v) = jetTrunc N (fun ε => β (ε,y) v))
    (u v : P9Pt) :
    SameJet N (fun ε => formDeriv (fun y => α (ε,y)) z u v)
      (fun ε => formDeriv (fun y => β (ε,y)) z u v) := by
  have one (u v : P9Pt) : SameJet N (fun ε => fderiv ℂ (fun y => α (ε,y)) z u v)
      (fun ε => fderiv ℂ (fun y => β (ε,y)) z u v) := by
    have an (γ : ℂ × P9Pt → P9Pt →L[ℂ] ℂ) (ac : AnalyticOnNhd ℂ γ (Metric.ball 0 r ×ˢ U)) :
        AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => γ (ε,y)) z u v) 0 := by
      have ac0 := ac (0,z) ⟨Metric.mem_ball_self hr,hz⟩
      have joint := ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
        (((ContinuousLinearMap.apply ℂ (P9Pt →L[ℂ] ℂ) ((0:ℂ),u)).analyticAt _).comp ac0.fderiv)
      apply (analyticAt_amplitude_slice joint).congr
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with ε hε
      exact (actualFormDerivativeAtAmplitude γ (ac (ε,z) ⟨hε,hz⟩) u v).2.symm
    have eq' := scalarSpatialDerivativeJet commute reads basic N op hr
      (fun q => α q v) (fun q => β q v)
      (fun q hq => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (a q hq))
      (fun q hq => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (b q hq)) hz (eqn v) u
    refine ⟨an α a,an β b,?_⟩
    have canon (γ : ℂ × P9Pt → P9Pt →L[ℂ] ℂ) (ac : AnalyticOnNhd ℂ γ (Metric.ball 0 r ×ˢ U)) :
        jetTrunc N (fun ε => fderiv ℂ (fun y => γ (ε,y) v) z u) =
          jetTrunc N (fun ε => fderiv ℂ (fun y => γ (ε,y)) z u v) := by
      apply jetTrunc_congr_germ
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with ε hε
      exact (actualFormDerivativeAtAmplitude γ (ac (ε,z) ⟨hε,hz⟩) u v).1
    exact (canon α a).symm.trans (eq'.trans (canon β b))
  exact (SameJet.sub jetTrunc_negate) ringJet (one u v) (one v u)

open PrescribedMoserField

private theorem flatRowsUnit (r s : ℂ) : (flatRows r s).det ≠ 0 := by
  let B : Matrix Basis5 Basis5 ℂ :=
    ![![1,0,r,s,0], ![0,0,-1,0,0], ![0,1,0,0,0], ![0,0,0,0,1], ![0,0,0,-1,0]]
  have inv : flatRows r s * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [flatRows, B, Fin.sum_univ_succ]
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem systemOnMarkedSky (α : P9Pt → P9Pt →L[ℂ] ℂ) (x : P9Pt)
    (value : α x = k5AlphaCLM x)
    (derivative : fderiv ℂ α x = fderiv ℂ k5AlphaCLM x) :
    system (fun i => α x (basis i)) (fun j i => formDeriv α x (basis j) (basis i)) =
      flatRows (x 2) (x 3) := by
  have hd : HasFDerivAt k5AlphaCLM
      (((0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) x :=
    ((hasFDerivAt_const (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) x).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ))).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ))
  have eval (v w : P9Pt) : formDeriv α x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := by
    unfold formDeriv
    rw [derivative, hd.fderiv]
    change (0 + v 2 * w 1 + v 3 * w 4) - (0 + w 2 * v 1 + w 3 * v 4) = _
    simp
  ext i j
  refine Fin.cases ?_ (fun r => ?_) i
  · fin_cases j <;> norm_num [system, flatRows, value, k5AlphaCLM, basis, Pi.single_apply]
  · simp only [system, Fin.cases_succ]
    fin_cases r <;> fin_cases j <;> norm_num [flatRows, value, k5AlphaCLM, eval, basis, Pi.single_apply]

private abbrev ContactIndex := Fin 5 ⊕ ((Fin 5 × Fin 5) ⊕ Fin 5)

private def contactSolve (s : ContactIndex → ℂ) : P9Pt :=
  ((system (fun j => s (.inl j)) (fun j i => s (.inr (.inl (j,i)))))⁻¹).mulVec
    (rhs (fun j => s (.inl j)) (fun j => s (.inr (.inr j))))

private theorem analyticAt_contactSolve (s : ContactIndex → ℂ)
    (hd : (system (fun j => s (.inl j)) (fun j i => s (.inr (.inl (j,i))))).det ≠ 0) :
    AnalyticAt ℂ contactSolve s := by
  let a := fun (x : ContactIndex → ℂ) (i : Fin 5) => x (.inl i)
  let d := fun (x : ContactIndex → ℂ) (i : Fin 5) => x (.inr (.inr i))
  let w := fun (x : ContactIndex → ℂ) (i j : Fin 5) => x (.inr (.inl (i,j)))
  let A := fun x => system (a x) (w x)
  let b := fun x => rhs (a x) (d x)
  have proj (j : ContactIndex) : AnalyticAt ℂ (fun x : ContactIndex → ℂ => x j) s :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ContactIndex => ℂ) j).analyticAt _
  have hA (i j : Fin 5) : AnalyticAt ℂ (fun x => A x i j) s := by
    refine Fin.cases (proj (.inl j)) (fun r => ?_) i
    exact ((proj (.inl 0)).fun_mul (proj (.inr (.inl (j,r.succ))))).fun_sub
      ((proj (.inl r.succ)).fun_mul (proj (.inr (.inl (j,0)))))
  have hb (i : Fin 5) : AnalyticAt ℂ (fun x => b x i) s := by
    refine Fin.cases analyticAt_const (fun r => ?_) i
    exact (((proj (.inl 0)).fun_mul (proj (.inr (.inr r.succ)))).fun_sub
      ((proj (.inl r.succ)).fun_mul (proj (.inr (.inr 0))))).fun_neg
  apply analyticAt_pi_iff.mpr
  intro i
  exact Finset.univ.analyticAt_fun_sum fun j _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component A hA hd i j).fun_mul (hb j)

/-- Compare the actual prescribed horizontal vector fields, at a fixed
homotopy time on the open chart. The contact matrix is required to be
invertible only at the amplitude-zero point of the first family. -/
private theorem actualMoserFieldJets_of_HilbertGerms (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (jetTrunc_negate : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_negate) (ringJet : T_6_jet_trunc_ring_hom)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (comp : T_6_jet_multivariate_comp_vec)
    (N : ℕ) (P : GenerationPresentation) (i : K5Chart) (t : ℂ)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ)
    {U : Set P9Pt} {r : ℝ} (op : IsOpen U) (hr : 0 < r) {z : P9Pt} (hz : z ∈ U) :
    let α := fun q : ℂ × P9Pt => actualHilbertGap P (g q.1) (F q.1) i q.2
    let β := fun q : ℂ × P9Pt => actualHilbertGap P (h q.1) (G q.1) i q.2
    let form := generationMoserPathForm (fun y => α (0,y)) t
    AnalyticOnNhd ℂ α (Metric.ball 0 r ×ˢ U) → AnalyticOnNhd ℂ β (Metric.ball 0 r ×ˢ U) →
    (∀ v, ∀ᶠ y in 𝓝 z, jetTrunc N (fun ε => α (ε,y) v) = jetTrunc N (fun ε => β (ε,y) v)) →
    (system (fun j => form z (basis j)) (fun j l => formDeriv form z (basis j) (basis l))).det ≠ 0 →
    jetTruncVec N (fun ε => actualGenerationMoserField P i g F (ε,t,z)) =
      jetTruncVec N (fun ε => actualGenerationMoserField P i h G (ε,t,z)) := by
  intro α β form aa ab eqn hd
  let path := fun (γ : ℂ × P9Pt → P9Pt →L[ℂ] ℂ) (q : ℂ × P9Pt) =>
    generationMoserPathForm (fun y => γ (q.1,y)) t q.2
  have joint (γ : ℂ × P9Pt → P9Pt →L[ℂ] ℂ) (a : AnalyticOnNhd ℂ γ (Metric.ball 0 r ×ˢ U)) :
      AnalyticOnNhd ℂ (path γ) (Metric.ball 0 r ×ˢ U) := fun q hq =>
    ((analyticAt_generationFlatModelForm q.2).comp analyticAt_snd).fun_add ((a q hq).fun_const_smul (c := t))
  have amp (γ : ℂ × P9Pt → P9Pt →L[ℂ] ℂ) (a : AnalyticOnNhd ℂ γ (Metric.ball 0 r ×ˢ U))
      (y : P9Pt) (hy : y ∈ U) (v : P9Pt) : AnalyticAt ℂ (fun ε => γ (ε,y) v) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
      (analyticAt_amplitude_slice (a (0,y) ⟨Metric.mem_ball_self hr,hy⟩))
  have pathEq (v : P9Pt) : ∀ᶠ y in 𝓝 z,
      jetTrunc N (fun ε => path α (ε,y) v) = jetTrunc N (fun ε => path β (ε,y) v) := by
    filter_upwards [op.mem_nhds hz,eqn v] with y hy he
    have val : SameJet N (fun ε => α (ε,y) v) (fun ε => β (ε,y) v) :=
      ⟨amp α aa y hy v,amp β ab y hy v,he⟩
    have h := SameJet.mul ringJet (SameJet.const N t) val
    change jetTrunc N (fun ε => k5AlphaCLM y v + t * α (ε,y) v) =
      jetTrunc N (fun ε => k5AlphaCLM y v + t * β (ε,y) v)
    rw [(ringJet N _ _ analyticAt_const h.1).1,(ringJet N _ _ analyticAt_const h.2.1).1,h.2.2]
  let packed := fun (γ : ℂ × P9Pt → P9Pt →L[ℂ] ℂ) (ε : ℂ) (j : ContactIndex) =>
    match j with
    | .inl l => path γ (ε,z) (basis l)
    | .inr (.inl (l,m)) => formDeriv (fun y => path γ (ε,y)) z (basis l) (basis m)
    | .inr (.inr l) => γ (ε,z) (basis l)
  have one (j : ContactIndex) : SameJet N (fun ε => packed α ε j) (fun ε => packed β ε j) := by
    rcases j with l | (⟨l,m⟩ | l)
    · exact ⟨amp _ (joint α aa) z hz _,amp _ (joint β ab) z hz _,(pathEq _).self_of_nhds⟩
    · exact (exteriorJetsFromGerms analyticAt_amplitude_slice jetTrunc_congr_germ jetTrunc_negate) ringJet commute reads basic N op hr _ _ (joint α aa) (joint β ab) hz pathEq _ _
    · exact ⟨amp α aa z hz _,amp β ab z hz _,(eqn _).self_of_nhds⟩
  have solve : AnalyticAt ℂ (fun q : ℂ × (ContactIndex → ℂ) => contactSolve q.2) (0,packed α 0) :=
    (analyticAt_contactSolve (packed α 0) hd).comp (f := @Prod.snd ℂ (ContactIndex → ℂ)) (x := (0,packed α 0))
    (analyticAt_snd : AnalyticAt ℂ (@Prod.snd ℂ (ContactIndex → ℂ)) (0,packed α 0))
  exact comp ContactIndex (Fin 5) N (fun q => contactSolve q.2) (fun q => contactSolve q.2)
    (packed α) (packed β) (AnalyticAt.pi fun j => (one j).1) (AnalyticAt.pi fun j => (one j).2.1)
    solve solve (Eventually.of_forall fun _ => rfl) (funext fun j => (one j).2.2)

/-- The contact matrix stays a unit for all nearby times and model-chart
points. At the marked sky its value is the actual flat contact matrix. -/
private theorem moserSystemUnitNear (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) (γ : P9Pt → P9Pt →L[ℂ] ℂ) (t : ℂ) (z : P9Pt)
    (an : AnalyticAt ℂ γ z) (zero : γ z = 0)
    (first : HasFDerivAt γ (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) z) :
    ∀ᶠ q : ℂ × P9Pt in 𝓝 (t,z),
      let form := generationMoserPathForm γ q.1
      (system (fun j => form q.2 (basis j))
        (fun j l => formDeriv form q.2 (basis j) (basis l))).det ≠ 0 := by
  let α := fun q : ℂ × P9Pt => generationMoserPathForm γ q.1
  let A := fun q : ℂ × P9Pt => system (fun j => α q q.2 (basis j))
    (fun j l => formDeriv (α q) q.2 (basis j) (basis l))
  have diff (s : ℂ) (y : P9Pt) (h : DifferentiableAt ℂ γ y) :
      fderiv ℂ (generationMoserPathForm γ s) y = fderiv ℂ k5AlphaCLM y + s • fderiv ℂ γ y :=
    (((analyticAt_generationFlatModelForm y).differentiableAt.hasFDerivAt).fun_add
      (h.hasFDerivAt.fun_const_smul (c := s))).fderiv
  have flatA : AnalyticAt ℂ (fun q : ℂ × P9Pt => k5AlphaCLM q.2) (t,z) :=
    (analyticAt_generationFlatModelForm z).comp (f := @Prod.snd ℂ P9Pt) (x := (t,z)) analyticAt_snd
  have gapA : AnalyticAt ℂ (fun q : ℂ × P9Pt => γ q.2) (t,z) :=
    an.comp (f := @Prod.snd ℂ P9Pt) (x := (t,z)) analyticAt_snd
  have af : AnalyticAt ℂ (fun q => α q q.2) (t,z) :=
    flatA.fun_add ((analyticAt_fst : AnalyticAt ℂ (@Prod.fst ℂ P9Pt) (t,z)).fun_smul gapA)
  have aD : AnalyticAt ℂ (fun q => fderiv ℂ (α q) q.2) (t,z) := by
    have jac := (((analyticAt_generationFlatModelForm z).fderiv).comp (f := @Prod.snd ℂ P9Pt) (x := (t,z))
      (analyticAt_snd : AnalyticAt ℂ (@Prod.snd ℂ P9Pt) (t,z))).fun_add
      (analyticAt_fst.fun_smul (an.fderiv.comp (f := @Prod.snd ℂ P9Pt) (x := (t,z)) analyticAt_snd))
    apply jac.congr
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually an.eventually_analyticAt] with q h
    exact (diff q.1 q.2 h.differentiableAt).symm
  have ac (j : Fin 5) := ((ContinuousLinearMap.apply ℂ ℂ (basis j)).analyticAt _).comp af
  have jac (u v : P9Pt) := ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
    (((ContinuousLinearMap.apply ℂ (P9Pt →L[ℂ] ℂ) u).analyticAt _).comp aD)
  have extd (u v : P9Pt) : AnalyticAt ℂ (fun q => formDeriv (α q) q.2 u v) (t,z) :=
    (jac u v).fun_sub (jac v u)
  have mat (j l : Fin 5) : AnalyticAt ℂ (fun q => A q j l) (t,z) := by
    refine Fin.cases (ac l) (fun m => ?_) j
    exact ((ac 0).fun_mul (extd (basis l) (basis m.succ))).fun_sub
      ((ac m.succ).fun_mul (extd (basis l) (basis 0)))
  have val : α (t,z) z = k5AlphaCLM z := by
    change k5AlphaCLM z + t • γ z = _
    rw [zero]
    ext v
    simp
  have der : fderiv ℂ (α (t,z)) z = fderiv ℂ k5AlphaCLM z := by
    rw [show fderiv ℂ (α (t,z)) z = _ from diff t z an.differentiableAt,first.fderiv]
    ext u v
    simp
  have flat : A (t,z) = flatRows (z 2) (z 3) := systemOnMarkedSky _ _ val der
  have det : (A (t,z)).det ≠ 0 := flat ▸ flatRowsUnit _ _
  exact (AnalyticMatrixInverse.analyticAt_det A mat).continuousAt.eventually_ne det

/-- At every retained model-sky point (including its angular boundary)
the actual two Moser vector fields have identical amplitude jets on a
neighborhood in complex homotopy time and model position. The analytic
metric/frame data and their jets are required only near the physical mark. -/
private theorem actualMoserFieldJetsNearCompactSky (actualHilbertGap_firstJet_on_compactSky : T_6_3_actual_hilbert_gap_first_jet_on_compact_sky) (analyticAt_actualHilbertGap_joint : T_6_3_analytic_at_actual_hilbert_gap_joint) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (jetTrunc_negate : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_negate) (ringJet : T_6_jet_trunc_ring_hom)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (comp : T_6_jet_multivariate_comp_vec)
    (N : ℕ) (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (i : K5Chart) (t : ℂ) (z : P9Pt) (hz : CompactModelSky z)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ)
    {Λ : ℂ} {ρ R : ℝ} (normal : IsMarkedNormalEinsteinOn Λ (g 0) ρ)
    (hR : 0 < R) (radial : IsRadialFrameOn (g 0) R (F 0))
    (joint : ∀ j l, AnalyticAt ℂ (fun q : ℂ × Point => g q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => h q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => F q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => G q.1 q.2 j l) (0,0))
    (phys : ∀ᶠ x in 𝓝 (0:Point), ∀ j l, jetTrunc N (fun ε => g ε x j l) = jetTrunc N (fun ε => h ε x j l) ∧
      jetTrunc N (fun ε => F ε x j l) = jetTrunc N (fun ε => G ε x j l)) :
    ∀ᶠ q : ℂ × P9Pt in 𝓝 (t,z),
      jetTruncVec N (fun ε => actualGenerationMoserField P i g F (ε,q)) =
        jetTruncVec N (fun ε => actualGenerationMoserField P i h G (ε,q)) := by
  let x := fun y => hitBase (P.physicalChart i) (P.toPhysical i y)
  have presentation := hP
  obtain ⟨_,_,_,_,toPhys,_,δ,D,hδ,hD,charts⟩ := presentation
  have compact := hz
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := compact
  have ht : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ,by simpa [hz1] using hδ,by simpa [hz3] using hδ,hz2.trans_lt hD,hz4.trans_lt hD⟩
  have x0 : x z = 0 := by
    change hitBase _ (P.toPhysical i z) = _
    rw [toPhys]
    funext l
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical,hz0,hz1,hz3]
  have cx : ContinuousAt x z := by
    have hb : Continuous (hitBase (P.physicalChart i)) := by
      apply continuous_pi
      intro l
      unfold hitBase
      split_ifs <;> first | apply continuous_const | apply continuous_apply
    exact hb.continuousAt.comp ((charts i).1 z ht).continuousAt
  have tx : Tendsto x (𝓝 z) (𝓝 (0:Point)) := x0 ▸ cx
  let α := fun q : ℂ × P9Pt => actualHilbertGap P (g q.1) (F q.1) i q.2
  let β := fun q : ℂ × P9Pt => actualHilbertGap P (h q.1) (G q.1) i q.2
  have a : AnalyticAt ℂ α (0,z) := analyticAt_actualHilbertGap_joint P i g F (0,z) ((charts i).1 z ht)
    (fun j l => (show AnalyticAt ℂ (fun q : ℂ × Point => g q.1 q.2 j l) (0,x z) by simpa only [x0] using (joint j l).1)) (fun j l => (show AnalyticAt ℂ (fun q : ℂ × Point => F q.1 q.2 j l) (0,x z) by simpa only [x0] using (joint j l).2.2.1))
  have b : AnalyticAt ℂ β (0,z) := analyticAt_actualHilbertGap_joint P i h G (0,z) ((charts i).1 z ht)
    (fun j l => (show AnalyticAt ℂ (fun q : ℂ × Point => h q.1 q.2 j l) (0,x z) by simpa only [x0] using (joint j l).2.1)) (fun j l => (show AnalyticAt ℂ (fun q : ℂ × Point => G q.1 q.2 j l) (0,x z) by simpa only [x0] using (joint j l).2.2.2))
  obtain ⟨r,hr,ab⟩ := Metric.eventually_nhds_iff.mp (a.eventually_analyticAt.and b.eventually_analyticAt)
  let U := Metric.ball z r
  have box (q : ℂ × P9Pt) (hq : q ∈ Metric.ball 0 r ×ˢ U) := ab
    (show dist q (0,z) < r by rw [Prod.dist_eq,max_lt_iff]; exact hq)
  have near (j l : Index) := (((joint j l).1.eventually_analyticAt).and
    (((joint j l).2.1.eventually_analyticAt).and
      (((joint j l).2.2.1.eventually_analyticAt).and ((joint j l).2.2.2.eventually_analyticAt))))
  have lift : Tendsto (fun y => ((0:ℂ),x y)) (𝓝 z) (𝓝 (0,0)) := tendsto_const_nhds.prodMk_nhds tx
  have atPoint : ∀ᶠ q : ℂ × Point in 𝓝 (0,0), ∀ j l : Index,
      AnalyticAt ℂ (fun t : ℂ × Point => g t.1 t.2 j l) q ∧ AnalyticAt ℂ (fun t : ℂ × Point => h t.1 t.2 j l) q ∧
      AnalyticAt ℂ (fun t : ℂ × Point => F t.1 t.2 j l) q ∧ AnalyticAt ℂ (fun t : ℂ × Point => G t.1 t.2 j l) q :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => near j l
  have metric := lift.eventually atPoint
  have values : ∀ᶠ y in 𝓝 z, ∀ v, jetTrunc N (fun ε => α (ε,y) v) = jetTrunc N (fun ε => β (ε,y) v) := by
    filter_upwards [metric,tx.eventually phys] with y analytic equal
    intro v
    exact (actualHilbertGapJets_from_metric_frame jetTrunc_finset_sum jetTrunc_negate) ringJet N P i y v g h F G
      (fun j l => ⟨analyticAt_amplitude_slice (analytic j l).1,analyticAt_amplitude_slice (analytic j l).2.1,(equal j l).1⟩)
      (fun j l => ⟨analyticAt_amplitude_slice (analytic j l).2.2.1,analyticAt_amplitude_slice (analytic j l).2.2.2,(equal j l).2⟩)
  have ag : AnalyticAt ℂ (fun y => α (0,y)) z :=
    a.comp (f := fun y => ((0:ℂ),y)) (analyticAt_const.prod analyticAt_id)
  have ⟨zero,first⟩ := actualHilbertGap_firstJet_on_compactSky hP normal hR radial i z hz
  have unit := (moserSystemUnitNear analyticAt_generationFlatModelForm) _ t z ag zero first
  have sndT : Tendsto (@Prod.snd ℂ P9Pt) (𝓝 (t,z)) (𝓝 z) := continuous_snd.continuousAt
  filter_upwards [unit,sndT.eventually values.eventually_nhds,sndT.eventually (Metric.ball_mem_nhds z hr)]
    with q det val hy
  exact actualMoserFieldJets_of_HilbertGerms analyticAt_amplitude_slice analyticAt_generationFlatModelForm jetTrunc_congr_germ jetTrunc_negate ringJet commute reads basic comp N P i q.1 g h F G
    (U := U) (r := r) Metric.isOpen_ball hr hy (fun u hu => (box u hu).1)
    (fun u hu => (box u hu).2) (fun v => val.mono fun _ e => e v) det

/-- The card `T_6_3_actual_moser_field_jets_near_compact_sky`. -/
theorem S_6_3_actual_moser_field_jets_near_compact_sky_v1
    (card_h1 : T_6_3_actual_hilbert_gap_first_jet_on_compact_sky)
    (card_h2 : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (card_h3 : T_6_3_analytic_at_amplitude_slice)
    (card_h4 : T_6_3_analytic_at_generation_flat_model_form)
    (card_h5 : T_6_3_jet_trunc_congr_germ)
    (card_h6 : T_6_3_jet_trunc_finset_sum)
    (card_h7 : T_6_3_jet_trunc_negate)
    (card_h8 : T_6_jet_trunc_ring_hom)
    (card_h9 : T_6_amp_coeff_spatial_deriv)
    (card_h10 : T_6_jet_coeff_trunc_formula)
    (card_h11 : T_5_jet_coeff_basic)
    (card_h12 : T_6_jet_multivariate_comp_vec) :
    T_6_3_actual_moser_field_jets_near_compact_sky := by
  unfold T_6_3_actual_moser_field_jets_near_compact_sky
  intro N P hP i t z hz g h F G Λ ρ R normal hR radial joint phys
  exact @actualMoserFieldJetsNearCompactSky card_h1 card_h2 card_h3 card_h4 card_h5 (fun _ => card_h6) (fun _ => card_h7) card_h8 card_h9 card_h10 card_h11 card_h12 N P hP i t z hz g h F G Λ ρ R normal hR radial joint phys

end ProjectiveTwistorEinsteinGerms.Cards
