module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_normalized_trial_all_graph_laws_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_log_graph_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_graph_reversal_v1
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set FixedTangent
open scoped Topology BigOperators

private theorem moserAllGraph_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

private theorem moserAllGraph_liftSum (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ k ∈ Finset.range (N + 1), jetCoeff N a k * ε ^ k := by
  apply Polynomial.eval_eq_sum_range'
  by_cases eq : coefficientPolynomial N a = 0
  · simp [eq]
  · exact (Polynomial.natDegree_lt_iff_degree_lt eq).mpr (coefficientPolynomial_degree_lt N a)

private theorem moserAllGraph_dirDomain_open (R : ℝ) : IsOpen (finiteScalarDirectionDomain R) :=
  (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const)

private theorem moserAllGraph_scalarPoly_analytic (osgood : T_holo_osgood)
    (N : ℕ) (f : K5Dir → JetAlgebra N) {U : Set K5Dir} (op : IsOpen U)
    (hol : JetHolomorphicOn N f U) (q₀ : K5Dir) (hq : q₀ ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, q₀) := by
  have eq : (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) =
      fun w => ∑ k ∈ Finset.range (N + 1), jetCoeff N (f w.2) k * w.1 ^ k :=
    funext fun w => moserAllGraph_liftSum N (f w.2) w.1
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro k _
  have ac : AnalyticAt ℂ (fun q => jetCoeff N (f q) k) q₀ :=
    osgood K5Dir U (fun q => jetCoeff N (f q) k) op (hol k) q₀ hq
  exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × K5Dir → K5Dir)) ac analyticAt_snd rfl).fun_mul
    (analyticAt_fst.pow k)

private theorem moserAllGraph_angles_analytic {N : ℕ} (α β : JetAlgebra N) :
    AnalyticAt ℂ (fun ε => (![jetLift N α ε, jetLift N β ε] : K5Dir)) 0 := by
  have poly (u : JetAlgebra N) : AnalyticAt ℂ (jetLift N u) 0 := by
    unfold jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  apply analyticAt_pi_iff.mpr
  intro d
  fin_cases d
  · exact poly α
  · exact poly β

private theorem moserAllGraph_eval_read_at_path
    (compInner : T_6_jet_multivariate_comp_inner) (liftJet : T_6_jet_trunc_lift)
    {N : ℕ} (f : K5Dir → JetAlgebra N) (Y : ℂ → K5Dir)
    (aY : AnalyticAt ℂ Y 0)
    (aF : AnalyticAt ℂ (fun w : ℂ × K5Dir => jetLift N (f w.2) w.1) (0, Y 0))
    (α β : JetAlgebra N) (angle : jetTruncVec N Y = ![α, β]) :
    jetTrunc N (fun ε => jetLift N (f (Y ε)) ε) = finiteScalarEval f α β := by
  let W := fun ε => (![jetLift N α ε, jetLift N β ε] : K5Dir)
  have jets : jetTruncVec N W = ![α, β] := by
    funext d
    fin_cases d
    · exact liftJet N α
    · exact liftJet N β
  exact compInner (Fin 2) N (fun w => jetLift N (f w.2) w.1) Y W aY
    (moserAllGraph_angles_analytic α β) aF (angle.trans jets.symm)

private theorem moserAllGraph_normalizedScalarOnActualImage
    (osgood : T_holo_osgood) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    (scalarFam : T_5_moser_scalar_family_v1) (trialScalar : T_5_moser_trial_scalar_v1)
    {N : ℕ} (C : GenerationStage N) (st : IsFiniteContactStage C)
    (f : FiniteScalarFamily N) (x : MPt) (R : ℝ) (big : 1 < R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (s : IsNormalizedFiniteScalarFamilyOn C f x R) (σ τ : P1P1Chart) (u : ℂ × ℂ) (hu : u ∈ p1p1Overlap R σ τ) :
    let F := finiteTrialScalarOfLower f
    let q := trialDirection u
    let G := finiteTrialScalarImage C F σ.swap τ.swap
    finiteTrialScalarGraph F σ.swap (0, q) ∈ C.overlap σ.swap τ.swap ∧
      AnalyticAt ℂ (F σ.swap) (0, q) ∧
      AnalyticAt ℂ (F τ.swap) (0, k5GraphQ (G (0, q))) ∧
      jetTrunc N (fun t => F τ.swap (t, k5GraphQ (G (t, q)))) = jetTrunc N (fun t => k5GraphU (G (t, q))) := by
  intro F q G
  let Z := finiteScalarFamilyGraphPoint (f σ.swap) u
  let W := stagePointJetEval N (C.point σ.swap τ.swap) Z
  have action := s.action σ τ u hu
  have z0 : stagePointJetBody N Z = finiteTrialScalarGraph F σ.swap (0, q) :=
    funext fun d => res N _
  have fit : finiteTrialScalarGraph F σ.swap (0, q) ∈ C.overlap σ.swap τ.swap := z0 ▸ action.1
  have hol (i : K5Chart) (b : K5Dir) (hb : b ∈ finiteScalarDirectionDomain R) : AnalyticAt ℂ (F i) (0, b) :=
    moserAllGraph_scalarPoly_analytic osgood N (f i) (moserAllGraph_dirDomain_open R) (s.hol i) b hb
  have src := hol σ.swap q (scalarFam.2.2.1 hu)
  have angle := trialScalar.2.2.2.2.2.2.2.2.2.1 C F R big flat σ τ u hu fit
  have dst := hol τ.swap _ angle.2.2
  let curve := fun t : ℂ => G (t, q)
  have ac : AnalyticAt ℂ curve 0 := (trialScalar.2.1 C st F _ _ q src fit).comp
    (f := fun t : ℂ => (t, q)) (analyticAt_id.prod analyticAt_const)
  have read : jetTruncVec N curve = W :=
    trialScalar.2.2.2.2.2.1 C st F _ _ (fun _ => q) analyticAt_const src fit
  have angles : jetTruncVec N (fun t => k5GraphQ (curve t)) = ![W 2, W 4] := by
    funext d
    fin_cases d
    · exact congrFun read 2
    · exact congrFun read 4
  refine ⟨fit, src, dst, ?_⟩
  calc
    _ = finiteScalarEval (f τ.swap) (W 2) (W 4) :=
      moserAllGraph_eval_read_at_path compInner liftJet _ _ (trialScalar.1 ac) dst _ _ angles
    _ = finitePointU W := action.2
    _ = _ := (congrArg finitePointU read.symm).trans (trialScalar.2.2.2.2.2.2.1 N curve ac).symm

private theorem moserAllGraph_diagonalImage (basic : T_5_jet_coeff_basic) {N : ℕ} (C : GenerationStage N)
    (st : IsFiniteContactStage C) (i : K5Chart) (F : ℂ × K5Dir → ℂ) (q : K5Dir) :
    let S := fun t => k5Jet1 (fun b => F (t, b)) q
    let G := fun t => finitePointPolynomial C i i (t, S t)
    ContinuousAt S 0 → S 0 ∈ C.overlap i i →
    jetTruncVec N G = jetTruncVec N (fun t => k5Jet1 (fun b => F (t, b)) (k5GraphQ (G t))) := by
  intro S G cont inside
  have constLift (c t : ℂ) : jetLift N (algebraMap ℂ _ c) t = c := by
    have polynomial : coefficientPolynomial N (algebraMap ℂ _ c) = Polynomial.C c := by
      ext b
      change jetCoeff N (algebraMap ℂ _ c) b = _
      rw [(basic N).2.2.2.1]
      simp [Polynomial.coeff_C]
    change (coefficientPolynomial N (algebraMap ℂ _ c)).eval t = c
    rw [polynomial, Polynomial.eval_C]
  obtain ⟨dom, idpt⟩ := st.2.2.1 i
  have stay := cont.tendsto.eventually ((st.2.1 i i).1.mem_nhds inside)
  have eq : G =ᶠ[𝓝 (0 : ℂ)] S := by
    filter_upwards [stay] with t ht
    funext d
    change jetLift N (C.point i i (S t) d) t = S t d
    rw [idpt _ (dom ▸ ht) d, constLift]
  have dirs (t : ℂ) : k5GraphQ (S t) = q := by funext j; fin_cases j <;> rfl
  funext d
  apply moserAllGraph_jetTrunc_congr
  filter_upwards [eq] with t ht
  rw [ht, dirs]

private theorem moserAllGraph_opposite
    (cover : T_5_cech_overlap_transport)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (trialScalar : T_5_moser_trial_scalar_v1)
    (graphRev : T_5_moser_graph_reversal_v1)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C) (F : FiniteTrialScalar)
    (r : ℝ) (hr : 1 < r) (σ τ : P1P1Chart)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (hol : ∀ i q, q ∈ finiteScalarDirectionDomain r → AnalyticAt ℂ (F i) (0, q)) :
    let S := fun (i : P1P1Chart) => finiteTrialScalarGraph F i.swap
    let G := fun (i j : P1P1Chart) => finiteTrialScalarImage C F i.swap j.swap
    let fits := fun (i j : P1P1Chart) (q : K5Dir) =>
      jetTruncVec N (fun t => G i j (t, q)) = jetTruncVec N (fun t => S j (t, k5GraphQ (G i j (t, q))))
    (∀ p ∈ p1p1Overlap r τ σ, S τ (0, trialDirection p) ∈ C.overlap τ.swap σ.swap) →
    (∀ b : K5Dir, (b 0, b 1) ∈ p1p1Overlap r τ σ → fits τ σ b) →
    ∀ q : K5Dir, (q 0, q 1) ∈ p1p1Overlap r σ τ → fits σ τ q := by
  intro S G fits retained forward q hq
  let u := (q 0, q 1)
  let v := p1p1Coord σ τ u
  let b := trialDirection v
  have keep : u ∈ p1p1Overlap r σ σ :=
    ⟨⟨hq.1.1, fun h => (h rfl).elim⟩, ⟨hq.2.1, fun h => (h rfl).elim⟩⟩
  obtain ⟨back, twice⟩ := cover r σ τ σ u hr hq keep
  have bv : (b 0, b 1) = v := Prod.eta v
  have hb : (b 0, b 1) ∈ p1p1Overlap r τ σ := bv.symm ▸ back
  have twice' : p1p1Coord τ σ (b 0, b 1) = u := by
    rw [bv]; simpa [v, p1p1Coord, p1FactorCoord] using twice
  let Q := fun w => k5GraphQ (G τ σ w)
  have shape (d : K5Dir) (hd : (d 0, d 1) ∈ p1p1Overlap r τ σ) :
      Q (0, d) = trialDirection (p1p1Coord τ σ (d 0, d 1)) := by
    simpa only [trialScalar.2.2.2.2.2.2.2.2.2.2.1] using
      (trialScalar.2.2.2.2.2.2.2.2.2.1 C F r hr flat τ σ (d 0, d 1) hd (retained _ hd)).2.1
  have q0 : Q (0, b) = q := by rw [shape b hb, twice']; exact trialScalar.2.2.2.2.2.2.2.2.2.2.1 q
  have regular (i : P1P1Chart) (a : K5Dir) (ha : a ∈ finiteScalarDirectionDomain r) : AnalyticAt ℂ (S i) (0, a) :=
    adjRest.2.2.2.2.2.2.2.1 (F i.swap) (hol _ _ ha)
  have left := regular τ b ⟨hb.1.1, hb.2.1⟩
  have right : AnalyticAt ℂ (S σ) (0, Q (0, b)) := q0.symm ▸ regular σ q ⟨hq.1.1, hq.2.1⟩
  have inside : S τ (0, b) ∈ C.overlap τ.swap σ.swap := by
    simpa only [trialScalar.2.2.2.2.2.2.2.2.2.2.1] using retained _ hb
  have ang : ∀ᶠ d in 𝓝 b, Q (0, d) 0 = p1FactorCoord τ.1 σ.1 (d 0) ∧ Q (0, d) 1 = p1FactorCoord τ.2 σ.2 (d 1) := by
    filter_upwards [(trialScalar.2.2.2.2.2.2.2.2.2.2.2.1 r τ σ).mem_nhds hb] with d hd
    rw [shape d hd]; exact ⟨rfl, rfl⟩
  have valid : S τ (0, b) ∈ k5Overlap τ.swap σ.swap := by
    simpa only [trialScalar.2.2.2.2.2.2.2.2.2.2.1] using
      (trialScalar.2.2.2.2.2.2.2.2.2.1 C F r hr flat τ σ (b 0, b 1) hb (retained _ hb)).1
  have dirs (t : ℂ) (d : K5Dir) : k5GraphQ (S τ (t, d)) = d := by funext j; fin_cases j <;> rfl
  have neighborhood : ∀ᶠ d in 𝓝 b, (d 0, d 1) ∈ p1p1Overlap r τ σ :=
    (trialScalar.2.2.2.2.2.2.2.2.2.2.2.1 r τ σ).mem_nhds hb
  have near := neighborhood.mono fun d hd => forward d hd
  have full := graphRev N C stage τ σ (S τ) (S σ) b left right inside dirs valid.2 valid.1 ang near
  change fits σ τ (Q (0, b)) at full
  simpa only [q0] using full

theorem S_5_moser_normalized_trial_all_graph_laws_v1_v1
    (osgood : T_holo_osgood)
    (basic : T_5_jet_coeff_basic)
    (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (cover : T_5_cech_overlap_transport)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (scalarFam : T_5_moser_scalar_family_v1)
    (trialScalar : T_5_moser_trial_scalar_v1)
    (flatRef : T_5_moser_flat_reference_cover_v1)
    (trialEdge : T_5_moser_trial_log_graph_edge_v1)
    (graphRev : T_5_moser_graph_reversal_v1) :
    T_5_moser_normalized_trial_all_graph_laws_v1 := by
  intro N C st P oriented body logs points f x r hr s F
  have hol (i : K5Chart) (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain r) : AnalyticAt ℂ (F i) (0, q) :=
    moserAllGraph_scalarPoly_analytic osgood N (f i) (moserAllGraph_dirDomain_open r) (s.hol i) q hq
  have dom := flatRef.2.2.2.2.2 C f x r hr body s
  have sing := moserAllGraph_normalizedScalarOnActualImage osgood compInner liftJet res scalarFam trialScalar
    C st f x r hr body s
  have direct (σ τ : P1P1Chart) (ind : P.independent σ.swap τ.swap) (q : K5Dir)
      (hq : (q 0, q 1) ∈ p1p1Overlap r σ τ) :
      jetTruncVec N (fun t => finiteTrialScalarImage C F σ.swap τ.swap (t, q)) =
        jetTruncVec N (fun t => finiteTrialScalarTarget C F σ.swap τ.swap (t, q)) := by
    have here := dom σ τ (q 0, q 1) hq
    have info := sing σ τ (q 0, q 1) hq
    simp only [trialScalar.2.2.2.2.2.2.2.2.2.2.1] at here info
    apply trialEdge C st σ τ
      (C.overlap τ.swap σ.swap) (st.2.1 τ.swap σ.swap).1 (logs _ _ ind) (points _ _ ind)
      (F σ.swap) (F τ.swap) q info.2.1 here.2.1 here.2.2.1 here.2.2.2 info.2.2.1
    filter_upwards [(trialScalar.2.2.2.2.2.2.2.2.2.2.2.1 r σ τ).mem_nhds hq] with d hd
    have eqn := (sing σ τ (d 0, d 1) hd).2.2.2
    change jetTrunc N (fun t => F τ.swap (t, k5GraphQ (finiteTrialScalarImage C F σ.swap τ.swap (t, trialDirection (d 0, d 1))))) =
      jetTrunc N (fun t => k5GraphU (finiteTrialScalarImage C F σ.swap τ.swap (t, trialDirection (d 0, d 1)))) at eqn
    rw [trialScalar.2.2.2.2.2.2.2.2.2.2.1] at eqn
    exact eqn
  intro σ τ q hq
  by_cases same : σ = τ
  · subst τ
    have ds := adjRest.2.2.2.2.2.2.2.1 (F σ.swap) (hol _ q ⟨hq.1.1, hq.2.1⟩)
    have cont := (ds.comp (f := fun t : ℂ => (t, q)) (analyticAt_id.prod analyticAt_const)).continuousAt
    exact moserAllGraph_diagonalImage basic C st σ.swap (F σ.swap) q cont
      (by simpa only [trialScalar.2.2.2.2.2.2.2.2.2.2.1, finiteTrialScalarGraph] using (dom σ σ _ hq).2.1)
  by_cases directEdge : P.independent σ.swap τ.swap
  · exact direct σ τ directEdge q hq
  have distinct : τ.swap ≠ σ.swap := fun e => same (congrArg Prod.swap e).symm
  exact moserAllGraph_opposite cover adjRest trialScalar graphRev
    C st F r hr σ τ body hol (fun p hp => (dom τ σ p hp).2.1)
    (direct τ σ ((oriented _ _ distinct).mpr directEdge)) q hq

end ProjectiveTwistorEinsteinGerms.Cards
