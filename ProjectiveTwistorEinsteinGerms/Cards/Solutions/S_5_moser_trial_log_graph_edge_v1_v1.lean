module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_log_graph_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_moving_contact_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude FixedTangent
open scoped Topology

private theorem moserTrialEdge_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

private def moserTrialEdge_tangent (G : ℂ × K5Dir → P9Pt) (q v : K5Dir) (t : ℂ) : P9Pt :=
  fderiv ℂ (fun b => G (t, b)) q v

private def moserTrialEdge_jacobian (G : ℂ × K5Dir → P9Pt) (q : K5Dir) : ℂ :=
  let A := moserTrialEdge_tangent G q (Pi.single 0 1) 0
  let B := moserTrialEdge_tangent G q (Pi.single 1 1) 0
  A 2 * B 4 - B 2 * A 4

private def moserTrialEdge_rechartSlope (s t : Bool) (z : ℂ) : ℂ :=
  if s = t then 1 else -(z ^ 2)⁻¹

private theorem moserTrialEdge_angularPartial (s t : Bool) (j : Fin 2) (q : K5Dir)
    (h : s ≠ t → q j ≠ 0) (v : K5Dir) :
    fderiv ℂ (fun u : K5Dir => p1FactorCoord s t (u j)) q v = moserTrialEdge_rechartSlope s t (q j) * v j := by
  by_cases same : s = t
  · simp only [p1FactorCoord, moserTrialEdge_rechartSlope, ite_eq_left same, one_mul,
      (hasFDerivAt_apply (𝕜 := ℂ) j q).fderiv]
    rfl
  · simp only [p1FactorCoord, moserTrialEdge_rechartSlope, ite_eq_right same]
    have L := (hasFDerivAt_inv (h same)).comp q (hasFDerivAt_apply (𝕜 := ℂ) j q)
    change fderiv ℂ ((fun z : ℂ => z⁻¹) ∘ (fun u : K5Dir => u j)) q v = _
    rw [L.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact mul_comm _ _

private theorem moserTrialEdge_flatJacobian (G : ℂ × K5Dir → P9Pt) (q : K5Dir) (σ τ : P1P1Chart)
    (smooth : DifferentiableAt ℂ (fun b => G (0, b)) q)
    (nz₀ : σ.1 ≠ τ.1 → q 0 ≠ 0) (nz₁ : σ.2 ≠ τ.2 → q 1 ≠ 0)
    (angle : ∀ᶠ b in 𝓝 q, G (0, b) 2 = p1FactorCoord σ.1 τ.1 (b 0) ∧
      G (0, b) 4 = p1FactorCoord σ.2 τ.2 (b 1)) :
    moserTrialEdge_jacobian G q ≠ 0 := by
  have col₀ (j : Fin 2) : moserTrialEdge_tangent G q (Pi.single j 1) 0 2 =
      moserTrialEdge_rechartSlope σ.1 τ.1 (q 0) * (Pi.single j (1 : ℂ) : K5Dir) 0 := by
    have germ : (fun b => G (0, b) 2) =ᶠ[𝓝 q] fun b => p1FactorCoord σ.1 τ.1 (b 0) := angle.mono fun _ h => h.1
    change fderiv ℂ (fun b => G (0, b)) q (Pi.single j 1) 2 = _
    have eq := congrArg (fun B : K5Dir →L[ℂ] ℂ => B (Pi.single j 1)) germ.fderiv_eq
    rw [fderiv_apply smooth 2] at eq
    exact eq.trans (moserTrialEdge_angularPartial _ _ _ _ nz₀ _)
  have col₁ (j : Fin 2) : moserTrialEdge_tangent G q (Pi.single j 1) 0 4 =
      moserTrialEdge_rechartSlope σ.2 τ.2 (q 1) * (Pi.single j (1 : ℂ) : K5Dir) 1 := by
    have germ : (fun b => G (0, b) 4) =ᶠ[𝓝 q] fun b => p1FactorCoord σ.2 τ.2 (b 1) := angle.mono fun _ h => h.2
    change fderiv ℂ (fun b => G (0, b)) q (Pi.single j 1) 4 = _
    have eq := congrArg (fun B : K5Dir →L[ℂ] ℂ => B (Pi.single j 1)) germ.fderiv_eq
    rw [fderiv_apply smooth 4] at eq
    exact eq.trans (moserTrialEdge_angularPartial _ _ _ _ nz₁ _)
  have unit (s t : Bool) (z : ℂ) (h : s ≠ t → z ≠ 0) : moserTrialEdge_rechartSlope s t z ≠ 0 := by
    by_cases e : s = t
    · simp [moserTrialEdge_rechartSlope, e]
    · simp [moserTrialEdge_rechartSlope, e, h e]
  simpa [moserTrialEdge_jacobian, col₀, col₁, Pi.single_apply] using
    mul_ne_zero (unit _ _ _ nz₀) (unit _ _ _ nz₁)

private theorem moserTrialEdge_angularJetSub (hRing : T_6_jet_trunc_ring_hom) (N : ℕ)
    (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g := by
  have hadd := (hRing N (fun ε => f ε - g ε) g (hf.sub hg) hg).1
  rw [show (fun ε => f ε - g ε + g ε) = f from funext fun _ => sub_add_cancel _ _] at hadd
  exact eq_sub_iff_add_eq.mpr hadd.symm

private theorem moserTrialEdge_jacobianCancel (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ)
    (p q a b c d : ℂ → ℂ)
    (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0)
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hc : AnalyticAt ℂ c 0) (hd : AnalyticAt ℂ d 0)
    (nz : a 0 * d 0 - b 0 * c 0 ≠ 0)
    (col0 : jetTrunc N (fun t => p t * a t + q t * c t) = 0)
    (col1 : jetTrunc N (fun t => p t * b t + q t * d t) = 0) :
    jetTrunc N p = 0 ∧ jetTrunc N q = 0 := by
  let det := fun t => a t * d t - b t * c t
  have h : AnalyticAt ℂ det 0 := (ha.fun_mul hd).fun_sub (hb.fun_mul hc)
  have hn : det 0 ≠ 0 := nz
  have nonzero := h.continuousAt.eventually_ne hn
  have unit : jetTrunc N (fun t => (det t)⁻¹) * jetTrunc N det = 1 := by
    rw [← (ringJet N (fun t => (det t)⁻¹) det (h.inv hn) h).2.1]
    have one : (fun t => (det t)⁻¹ * det t) =ᶠ[𝓝 (0 : ℂ)] (fun _ => 1) :=
      nonzero.mono fun t ht => inv_mul_cancel₀ ht
    rw [moserTrialEdge_jetTrunc_congr N one, (ringJet N _ _ h h).2.2, map_one]
  have value : jetTrunc N det = jetTrunc N a * jetTrunc N d - jetTrunc N b * jetTrunc N c := by
    rw [show det = (fun t => a t * d t - b t * c t) from rfl,
      moserTrialEdge_angularJetSub ringJet N _ _ (ha.fun_mul hd) (hb.fun_mul hc),
      (ringJet N a d ha hd).2.1, (ringJet N b c hb hc).2.1]
  rw [value] at unit
  rw [(ringJet N _ _ (hp.fun_mul ha) (hq.fun_mul hc)).1, (ringJet N p a hp ha).2.1, (ringJet N q c hq hc).2.1] at col0
  rw [(ringJet N _ _ (hp.fun_mul hb) (hq.fun_mul hd)).1, (ringJet N p b hp hb).2.1, (ringJet N q d hq hd).2.1] at col1
  let I := jetTrunc N (fun t => (det t)⁻¹)
  change I * _ = 1 at unit
  constructor
  · linear_combination I * (jetTrunc N d * col0 - jetTrunc N c * col1) - jetTrunc N p * unit
  · linear_combination I * (jetTrunc N a * col1 - jetTrunc N b * col0) - jetTrunc N q * unit

private theorem moserTrialEdge_angularLinearEval (L : K5Dir →L[ℂ] ℂ) (v : K5Dir) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) := by
  have hv : v = v 0 • (Pi.single 0 1 : K5Dir) + v 1 • Pi.single 1 1 := by
    funext j; fin_cases j <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  rfl

private theorem moserTrialEdge_slopeIdentity (G : K5Dir → P9Pt) (F : K5Dir → ℂ) (q v : K5Dir)
    (g : DifferentiableAt ℂ G q) (f : DifferentiableAt ℂ F (k5GraphQ (G q))) :
    let w := G q
    let V := fderiv ℂ G q v
    let L := fderiv ℂ F (k5GraphQ w)
    (L (Pi.single 0 1) - w 1) * V 2 + (L (Pi.single 1 1) + w 3) * V 4 =
      fderiv ℂ (fun b => F (k5GraphQ (G b))) q v -
        fderiv ℂ (fun b => k5GraphU (G b)) q v + k5Alpha w V := by
  intro w V L
  have row (j : Fin 5) := (hasFDerivAt_apply (𝕜 := ℂ) j (G q)).comp q g.hasFDerivAt
  let Q : P9Pt →L[ℂ] K5Dir := ContinuousLinearMap.pi fun j : Fin 2 =>
    if j = 0 then (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) else ContinuousLinearMap.proj 4
  have act (z : P9Pt) : Q z = k5GraphQ z := by funext j; fin_cases j <;> simp [Q, k5GraphQ]
  have angle : fderiv ℂ (fun b => F (k5GraphQ (G b))) q v = L (Q V) := by
    have outer : HasFDerivAt F L (Q (G q)) := (act (G q)).symm ▸ f.hasFDerivAt
    have chain := outer.comp q (Q.hasFDerivAt.comp q g.hasFDerivAt)
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def, V, act] using
      congrArg (fun B : K5Dir →L[ℂ] ℂ => B v) chain.fderiv
  have value : fderiv ℂ (fun b => k5GraphU (G b)) q v = V 0 + w 2 * V 1 + w 1 * V 2 := by
    have h := (row 0).fun_add ((row 2).fun_mul (row 1))
    have ev := congrArg (fun B : K5Dir →L[ℂ] ℂ => B v) h.fderiv
    simpa [Function.comp_def, k5GraphU, V, w, add_assoc, add_comm, add_left_comm, smul_eq_mul, mul_comm] using ev
  rw [angle, value, act, moserTrialEdge_angularLinearEval L (k5GraphQ V)]
  change (_ - _) * _ + (_ + _) * _ = V 2 * _ + V 4 * _ - _ + (V 0 + w 2 * V 1 + w 3 * V 4)
  ring

private theorem moserTrialEdge_partialAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {z : ℂ × E} (hF : AnalyticAt ℂ F z) (v : E) :
    AnalyticAt ℂ (fun w : ℂ × E => fderiv ℂ (fun p => F (w.1, p)) w.2 v) z := by
  have joint : AnalyticAt ℂ (fun w => fderiv ℂ F w ((0 : ℂ), v)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hF.fderiv
  refine joint.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  have spatialDerivative := hw.differentiableAt.hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) w.1 w.2)
  exact (congrArg (fun L : E →L[ℂ] ℂ => L v) spatialDerivative.fderiv).symm

private theorem moserTrialEdge_graphScalarDerivs
    (spatial : T_6_amp_coeff_spatial_deriv) (coeff : T_6_jet_coeff_trunc_formula)
    (comp : T_6_jet_multivariate_comp_outer)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : ℕ) (F G : ℂ × E → ℂ) (Y : ℂ → E) (aY : AnalyticAt ℂ Y 0)
    (aF : AnalyticAt ℂ F (0, Y 0)) (aG : AnalyticAt ℂ G (0, Y 0))
    (equal : ∀ᶠ p in 𝓝 (Y 0), jetTrunc N (fun ε => F (ε, p)) = jetTrunc N (fun ε => G (ε, p))) :
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => G (ε, Y ε)) ∧
      ∀ v : E, jetTrunc N (fun ε => fderiv ℂ (fun p => F (ε, p)) (Y ε) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun p => G (ε, p)) (Y ε) v) := by
  have fixed (p : E) (hp : jetTrunc N (fun ε => F (ε, p)) = jetTrunc N (fun ε => G (ε, p)))
      (k : ℕ) (hk : k ≤ N) :
      ampTaylorCoeff (fun ε => F (ε, p)) k = ampTaylorCoeff (fun ε => G (ε, p)) k := by
    have h := congrArg (fun a => jetCoeff N a k) hp
    change jetCoeff N (jetTrunc N (fun ε => F (ε, p))) k =
      jetCoeff N (jetTrunc N (fun ε => G (ε, p))) k at h
    rw [coeff N (fun ε => F (ε, p)) k, coeff N (fun ε => G (ε, p)) k] at h
    simpa only [ite_eq_left hk] using h
  refine ⟨comp E N F G Y aY aF aG (equal.mono fun p hp k hk => fixed p hp k hk), ?_⟩
  intro v
  let DF : ℂ × E → ℂ := fun w => fderiv ℂ (fun p => F (w.1, p)) w.2 v
  let DG : ℂ × E → ℂ := fun w => fderiv ℂ (fun p => G (w.1, p)) w.2 v
  have aDF : AnalyticAt ℂ DF (0, Y 0) := moserTrialEdge_partialAnalytic aF v
  have aDG : AnalyticAt ℂ DG (0, Y 0) := moserTrialEdge_partialAnalytic aG v
  obtain ⟨R, hR, nearF⟩ := aF.exists_ball_analyticOnNhd
  obtain ⟨S, hS, nearG⟩ := aG.exists_ball_analyticOnNhd
  obtain ⟨r, hr, nearEq⟩ := Metric.mem_nhds_iff.mp equal
  have prodF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (Y 0) R) := by
    apply nearF.mono
    intro w hw
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hw.1) (Metric.mem_ball.mp hw.2)
  have prodG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) S ×ˢ Metric.ball (Y 0) S) := by
    apply nearG.mono
    intro w hw
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hw.1) (Metric.mem_ball.mp hw.2)
  have hMove : ∀ᶠ p in 𝓝 (Y 0), ∀ k ≤ N,
      ampTaylorCoeff (fun ε => DF (ε, p)) k = ampTaylorCoeff (fun ε => DG (ε, p)) k := by
    filter_upwards [Metric.ball_mem_nhds _ hR, Metric.ball_mem_nhds _ hS,
      Metric.ball_mem_nhds _ hr] with p hpF hpG hpEq
    intro k hk
    have g : (fun u => ampTaylorCoeff (fun ε => F (ε, u)) k) =ᶠ[𝓝 p]
        (fun u => ampTaylorCoeff (fun ε => G (ε, u)) k) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hpEq] with u hu
      exact fixed u (nearEq hu) k hk
    have df := (spatial E (Metric.ball (Y 0) R) R F Metric.isOpen_ball hR prodF).2
      k 1 p hpF (fun _ => v)
    have dg := (spatial E (Metric.ball (Y 0) S) S G Metric.isOpen_ball hS prodG).2
      k 1 p hpG (fun _ => v)
    simp only [iteratedFDeriv_one_apply] at df dg
    have derEq := congrArg (fun L : E →L[ℂ] ℂ => L v) g.fderiv_eq
    exact df.symm.trans (derEq.trans dg)
  exact comp E N DF DG Y aY aDF aDG hMove

private theorem moserTrialEdge_legendrianImage (ringJet : T_6_jet_trunc_ring_hom)
    (spatial : T_6_amp_coeff_spatial_deriv) (coeff : T_6_jet_coeff_trunc_formula)
    (comp : T_6_jet_multivariate_comp_outer) (N : ℕ) (G : ℂ × K5Dir → P9Pt) (F : ℂ × K5Dir → ℂ) (q : K5Dir)
    (ag : AnalyticAt ℂ G (0, q)) (af : AnalyticAt ℂ F (0, k5GraphQ (G (0, q))))
    (val : ∀ᶠ b in 𝓝 q, jetTrunc N (fun t => F (t, k5GraphQ (G (t, b)))) = jetTrunc N (fun t => k5GraphU (G (t, b))))
    (nz : moserTrialEdge_jacobian G q ≠ 0)
    (contact : ∀ j : Fin 2, jetTrunc N (fun t => k5Alpha (G (t, q)) (moserTrialEdge_tangent G q (Pi.single j 1) t)) = 0) :
    jetTruncVec N (fun t => G (t, q)) =
      jetTruncVec N (fun t => k5Jet1 (fun b => F (t, b)) (k5GraphQ (G (t, q)))) := by
  let Q := fun (z : ℂ × K5Dir) => k5GraphQ (G z)
  let H := fun (z : ℂ × K5Dir) => F (z.1, Q z)
  let U := fun (z : ℂ × K5Dir) => k5GraphU (G z)
  let A := fun (j : Fin 5) (z : ℂ × K5Dir) => G z j
  let line := fun t : ℂ => (t, q)
  have al : AnalyticAt ℂ line 0 := analyticAt_id.prod analyticAt_const
  have ai (j : Fin 5) : AnalyticAt ℂ (A j) (0, q) := (analyticAt_pi_iff.mp ag) j
  have aq : AnalyticAt ℂ Q (0, q) := by
    apply AnalyticAt.pi
    intro j; fin_cases j
    · exact ai 2
    · exact ai 4
  have pair : AnalyticAt ℂ (fun z : ℂ × K5Dir => (z.1, Q z)) (0, q) := analyticAt_fst.prod aq
  have ah : AnalyticAt ℂ H (0, q) := af.comp (f := fun z : ℂ × K5Dir => (z.1, Q z)) pair
  have au : AnalyticAt ℂ U (0, q) := (ai 0).fun_add ((ai 2).fun_mul (ai 1))
  have diff := moserTrialEdge_graphScalarDerivs spatial coeff comp N H U (fun _ => q) analyticAt_const ah au val
  let T := fun j => moserTrialEdge_tangent G q (Pi.single j 1)
  let P := fun (j : Fin 2) t => fderiv ℂ (fun b => F (t, b)) (Q (line t)) (Pi.single j 1)
  have ap (j : Fin 2) : AnalyticAt ℂ (P j) 0 := by
    let d := fun w : ℂ × K5Dir => fderiv ℂ (fun b => F (w.1, b)) w.2 (Pi.single j 1)
    let into := fun t : ℂ => (t, Q (line t))
    have hin : AnalyticAt ℂ into 0 := analyticAt_id.prod (aq.comp (f := line) al)
    exact AnalyticAt.comp (g := d) (f := into) (x := (0 : ℂ)) (moserTrialEdge_partialAnalytic af (Pi.single j 1)) hin
  have ac (j : Fin 5) : AnalyticAt ℂ (fun t => G (t, q) j) 0 := (ai j).comp (f := line) al
  have nearby := al.continuousAt.tendsto.eventually ag.eventually_analyticAt
  have tang (j : Fin 2) (i : Fin 5) : AnalyticAt ℂ (fun t => T j t i) 0 := by
    apply ((moserTrialEdge_partialAnalytic (ai i) (Pi.single j 1)).comp (f := line) al).congr
    filter_upwards [nearby] with t ht
    have s : DifferentiableAt ℂ (fun b => G (t, b)) q :=
      (ht.comp (f := fun b => (t, b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    change fderiv ℂ (fun b => G (t, b) i) q (Pi.single j 1) = fderiv ℂ (fun b => G (t, b)) q (Pi.single j 1) i
    rw [fderiv_apply s i]; rfl
  let X := fun t => P 0 t - G (t, q) 1
  let Y := fun t => P 1 t + G (t, q) 3
  have eqcol (j : Fin 2) : jetTrunc N (fun t => X t * T j t 2 + Y t * T j t 4) = 0 := by
    let v : K5Dir := Pi.single j 1
    let B := fun t => fderiv ℂ (fun b => H (t, b)) q v
    let C := fun t => fderiv ℂ (fun b => U (t, b)) q v
    let D := fun t => k5Alpha (G (t, q)) (T j t)
    have bHol : AnalyticAt ℂ B 0 := (moserTrialEdge_partialAnalytic ah v).comp (f := line) al
    have cHol : AnalyticAt ℂ C 0 := (moserTrialEdge_partialAnalytic au v).comp (f := line) al
    have dHol : AnalyticAt ℂ D 0 := ((tang j 0).fun_add ((ac 2).fun_mul (tang j 1))).fun_add ((ac 3).fun_mul (tang j 4))
    have germ : (fun t => X t * T j t 2 + Y t * T j t 4) =ᶠ[𝓝 (0 : ℂ)] (fun t => B t - C t + D t) := by
      filter_upwards [nearby, (pair.comp (f := line) al).continuousAt.tendsto.eventually af.eventually_analyticAt] with t gt ft
      apply moserTrialEdge_slopeIdentity (fun b => G (t, b)) (fun b => F (t, b)) q v
      · exact (gt.comp (f := fun b => (t, b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      · exact (ft.comp (f := fun b => (t, b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have bc : jetTrunc N B = jetTrunc N C := diff.2 v
    have dz : jetTrunc N D = 0 := contact j
    rw [moserTrialEdge_jetTrunc_congr N germ, (ringJet N _ _ (bHol.fun_sub cHol) dHol).1,
      moserTrialEdge_angularJetSub ringJet N B C bHol cHol, bc, dz, sub_self, add_zero]
  obtain ⟨s₀, s₁⟩ := moserTrialEdge_jacobianCancel ringJet N X Y _ _ _ _ ((ap 0).fun_sub (ac 1))
    ((ap 1).fun_add (ac 3)) (tang 0 2) (tang 1 2) (tang 0 4) (tang 1 4) nz (eqcol 0) (eqcol 1)
  have d0 : jetTrunc N (P 0) = jetTrunc N (fun t => G (t, q) 1) := by
    change jetTrunc N (fun t => P 0 t - G (t, q) 1) = 0 at s₀
    rw [moserTrialEdge_angularJetSub ringJet N _ _ (ap 0) (ac 1)] at s₀
    exact sub_eq_zero.mp s₀
  have d1 : jetTrunc N (fun t => G (t, q) 3) = -jetTrunc N (P 1) := by
    change jetTrunc N (fun t => P 1 t + G (t, q) 3) = 0 at s₁
    rw [(ringJet N _ _ (ap 1) (ac 3)).1] at s₁
    linear_combination s₁
  have value : jetTrunc N (fun t => H (t, q)) = jetTrunc N (fun t => G (t, q) 0) +
      jetTrunc N (fun t => G (t, q) 2) * jetTrunc N (fun t => G (t, q) 1) := by
    have h := diff.1
    change jetTrunc N (fun t => H (t, q)) = jetTrunc N (fun t => G (t, q) 0 + G (t, q) 2 * G (t, q) 1) at h
    rwa [(ringJet N _ _ (ac 0) ((ac 2).fun_mul (ac 1))).1, (ringJet N _ _ (ac 2) (ac 1)).2.1] at h
  funext i
  fin_cases i
  · change jetTrunc N (fun t => G (t, q) 0) = jetTrunc N (fun t => H (t, q) - G (t, q) 2 * P 0 t)
    rw [moserTrialEdge_angularJetSub ringJet N (fun t => H (t, q)) (fun t => G (t, q) 2 * P 0 t)
      (ah.comp (f := line) al) ((ac 2).fun_mul (ap 0)), (ringJet N _ _ (ac 2) (ap 0)).2.1, d0, value]
    ring
  · exact d0.symm
  · rfl
  · change jetTrunc N (fun t => G (t, q) 3) = jetTrunc N (fun t => -P 1 t)
    have neg := moserTrialEdge_angularJetSub ringJet N (fun _ => 0) (P 1) analyticAt_const (ap 1)
    have negJet : jetTrunc N (fun t => -P 1 t) = -jetTrunc N (P 1) := by
      simpa only [zero_sub, (ringJet N _ _ (ap 1) (ap 1)).2.2, map_zero] using neg
    exact d1.trans negJet.symm
  · rfl

private theorem moserTrialEdge_kernel (f : K5Dir → ℂ) (q v : K5Dir)
    (af : DifferentiableAt ℂ f q) (ag : DifferentiableAt ℂ (k5Jet1 f) q) :
    k5Alpha (k5Jet1 f q) (fderiv ℂ (k5Jet1 f) q v) = 0 := by
  have dir (b : K5Dir) : k5GraphQ (k5Jet1 f b) = b := by funext d; fin_cases d <;> rfl
  have val (b : K5Dir) : k5GraphU (k5Jet1 f b) = f b := by simp [k5GraphU, k5Jet1]
  have df : DifferentiableAt ℂ f (k5GraphQ (k5Jet1 f q)) := (dir q).symm ▸ af
  have h := moserTrialEdge_slopeIdentity (k5Jet1 f) f q v ag df
  have s0 : k5Jet1 f q 1 = fderiv ℂ f q (Pi.single 0 1) := rfl
  have s1 : k5Jet1 f q 3 = -fderiv ℂ f q (Pi.single 1 1) := rfl
  dsimp only at h
  simpa only [dir, val, s0, s1, sub_self, add_neg_cancel, zero_mul, zero_add] using h.symm

theorem S_5_moser_trial_log_graph_edge_v1_v1
    (ringJet : T_6_jet_trunc_ring_hom)
    (spatial : T_6_amp_coeff_spatial_deriv)
    (coeff : T_6_jet_coeff_trunc_formula)
    (outer : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (movContact : T_5_moser_local_moving_contact_v1) :
    T_5_moser_trial_log_graph_edge_v1 := by
  intro N C st σ τ U op hol pointLaw F K q S T G af here reg inside ak act
  let line := fun t : ℂ => (t, q)
  have al : AnalyticAt ℂ line 0 := analyticAt_id.prod analyticAt_const
  have asrc : AnalyticAt ℂ S (0, q) := adjRest.2.2.2.2.2.2.2.1 F af
  have atgt : AnalyticAt ℂ T (0, S (0, q)) := (movContact.1 C st).1 σ.swap τ.swap 0 _ here
  have pair : AnalyticAt ℂ (fun u : ℂ × K5Dir => (u.1, S u)) (0, q) := analyticAt_fst.prod asrc
  have ag : AnalyticAt ℂ G (0, q) := AnalyticAt.comp (g := T) (f := fun u : ℂ × K5Dir => (u.1, S u)) atgt pair
  let embed := fun b : K5Dir => ((0 : ℂ), b)
  have ae : AnalyticAt ℂ embed q := analyticAt_const.prod analyticAt_id
  have ce := (asrc.comp (f := embed) ae).continuousAt.tendsto
  have ang : moserTrialEdge_jacobian G q ≠ 0 := by
    apply moserTrialEdge_flatJacobian G q σ τ (ag.comp (f := embed) ae).differentiableAt reg.2 reg.1
    filter_upwards [ce.eventually ((st.2.1 σ.swap τ.swap).1.mem_nhds here)] with b hb
    have body : G (0, b) = k5Transition σ.swap τ.swap (S (0, b)) := by
      funext d
      change jetLift N (C.point σ.swap τ.swap (S (0, b)) d) 0 = _
      rw [pointLaw (S (0, b)) hb]
      let value := generationPointFromLog N (C.logCoeff σ.swap τ.swap) σ.swap τ.swap (S (0, b)) d
      have r0 : jetLift N value 0 = residue N value :=
        (res N (jetLift N value)).symm.trans (congrArg (residue N) (liftJet N value))
      exact r0.trans (adjRest.2.2.1 N _ _ _ _ _)
    rw [body]
    have a0 : S (0, b) 2 = b 0 := rfl
    have a1 : S (0, b) 4 = b 1 := rfl
    by_cases s : σ.1 = τ.1 <;> by_cases t : σ.2 = τ.2 <;>
      simp [k5Transition, k5FlipKappa, k5FlipPi, Prod.swap, p1FactorCoord, s, t, a0, a1]
  apply moserTrialEdge_legendrianImage ringJet spatial coeff outer N G K q ag ak act ang
  intro j
  let v := (Pi.single j (1 : ℂ) : K5Dir)
  let Z := fun t : ℂ => S (t, q)
  let V := fun t : ℂ => fderiv ℂ (fun b => S (t, b)) q v
  have az : AnalyticAt ℂ Z 0 := asrc.comp (f := line) al
  have around := al.continuousAt.tendsto.eventually asrc.eventually_analyticAt
  have av : AnalyticAt ℂ V 0 := by
    apply AnalyticAt.pi
    intro d
    have h := (moserTrialEdge_partialAnalytic (analyticAt_pi_iff.mp asrc d) v).comp (f := line) al
    apply h.congr
    filter_upwards [around] with t ht
    have ds : DifferentiableAt ℂ (fun b => S (t, b)) q :=
      (ht.comp (f := fun b : K5Dir => (t, b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    change fderiv ℂ (fun b => S (t, b) d) q v = fderiv ℂ (fun b => S (t, b)) q v d
    rw [fderiv_apply ds]; rfl
  have null : ∀ᶠ t in 𝓝 0, k5Alpha (Z t) (V t) = 0 := by
    filter_upwards [around, al.continuousAt.tendsto.eventually af.eventually_analyticAt] with t ht ft
    exact moserTrialEdge_kernel (fun b => F (t, b)) q v
      (ft.comp (f := fun b : K5Dir => (t, b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      (ht.comp (f := fun b : K5Dir => (t, b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have c := (movContact.2.2 C st σ.swap τ.swap U op Z az here reg inside hol pointLaw).2.2 V av
  have zero : jetTrunc N (fun _ : ℂ => (0 : ℂ)) = 0 := by
    rw [(ringJet N (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const analyticAt_const).2.2, map_zero]
  change jetTrunc N (fun e => k5Alpha (T (e, Z e)) (fderiv ℂ (fun y => T (e, y)) (Z e) (V e))) =
    _ * jetTrunc N (fun t => k5Alpha (Z t) (V t)) at c
  rw [moserTrialEdge_jetTrunc_congr N null, zero, mul_zero] at c
  apply Eq.trans _ c
  apply moserTrialEdge_jetTrunc_congr
  filter_upwards [around, ((pair.comp (f := line) al).continuousAt.tendsto.eventually atgt.eventually_analyticAt)] with t hs ht
  have ds := (hs.comp (f := fun b : K5Dir => (t, b)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have dt := (ht.comp (f := fun y : P9Pt => (t, y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  apply congrArg (k5Alpha (G (t, q)))
  exact congrArg (fun L : K5Dir →L[ℂ] P9Pt => L v) (dt.hasFDerivAt.comp q ds.hasFDerivAt).fderiv

end ProjectiveTwistorEinsteinGerms.Cards
