module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_projection_polynomial_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

private theorem mts_finiteTrialAngle_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E → P9Pt} {x : E} (h : AnalyticAt ℂ G x) :
    AnalyticAt ℂ (fun v => k5GraphQ (G v)) x := by
  apply analyticAt_pi_iff.mpr
  intro d
  fin_cases d
  · exact (analyticAt_pi_iff.mp h) 2
  · exact (analyticAt_pi_iff.mp h) 4

private theorem mts_finiteTrialScalarImage_analytic
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C)
    (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir)
    (hol : AnalyticAt ℂ (F i) (0, q))
    (retained : finiteTrialScalarGraph F i (0, q) ∈ C.overlap i j) :
    AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, q) := by
  have p := projAnalytic N (C.point i j) (stage.2.1 i j).1 (stage.2.2.2.2.1 i j) _ retained 0
  exact p.comp (f := fun v => (v.1, finiteTrialScalarGraph F i v))
    (analyticAt_fst.prod (adj.2.2.2.2.2.2.2.1 (F i) hol))

private theorem mts_finiteTrialScalarImage_body
    (moving : T_5_moser_stage_moving_point_v1)
    (res : T_6_jet_trunc_residue)
    {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir) :
    finiteTrialScalarImage C F i j (0, q) =
      stagePointJetBody N (stagePointJetEval N (C.point i j)
        (jetTruncVec N (fun ε => finiteTrialScalarGraph F i (ε, q)))) := by
  rw [moving.2.2.1]
  have source : stagePointJetBody N (jetTruncVec N (fun ε => finiteTrialScalarGraph F i (ε, q))) =
      finiteTrialScalarGraph F i (0, q) := funext fun d => res N _
  rw [source]
  funext d
  exact moving.1 N _

private theorem mts_finiteTrialScalarDefect_analytic {N : ℕ} (C : GenerationStage N)
    (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir)
    (holImage : AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, q))
    (holTarget : AnalyticAt ℂ (F j) (0, k5GraphQ (finiteTrialScalarImage C F i j (0, q)))) :
    AnalyticAt ℂ (finiteTrialScalarDefect C F i j) (0, q) := by
  have t := holTarget.comp (f := fun v : ℂ × K5Dir => (v.1, k5GraphQ (finiteTrialScalarImage C F i j v)))
    (analyticAt_fst.prod (mts_finiteTrialAngle_analytic holImage))
  have a := analyticAt_pi_iff.mp holImage
  exact ((a 0).fun_add ((a 2).fun_mul (a 1))).fun_sub t

private theorem mts_finiteTrialScalarTarget_analytic
    (adj : T_5_moser_adjacent_point_restriction_v1)
    {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir)
    (image : AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, q))
    (target : AnalyticAt ℂ (F j) (0, k5GraphQ (finiteTrialScalarImage C F i j (0, q)))) :
    AnalyticAt ℂ (finiteTrialScalarTarget C F i j) (0, q) :=
  (adj.2.2.2.2.2.2.2.1 (F j) target).comp
    (f := fun v => (v.1, k5GraphQ (finiteTrialScalarImage C F i j v)))
    (analyticAt_fst.prod (mts_finiteTrialAngle_analytic image))

private theorem mts_finiteTrialPointPolynomial_read
    (compLift : T_6_jet_multivariate_comp_lift) (liftJet : T_6_jet_trunc_lift)
    (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N) (X : ℂ → P9Pt)
    (aX : AnalyticAt ℂ X 0)
    (aP : AnalyticAt ℂ (finiteProjectionPolynomial N f) (0, X 0)) :
    jetTruncVec N (fun ε => finiteProjectionPolynomial N f (ε, X ε)) =
      stagePointJetEval N f (jetTruncVec N X) := by
  let P := finiteProjectionPolynomial N f
  let W := jetTruncVec N X
  funext d
  have ad : AnalyticAt ℂ (fun v : ℂ × P9Pt => P v d) (0, X 0) := (analyticAt_pi_iff.mp aP) d
  have read := compLift (Fin 5) N (fun v => P v d) X aX ad
  have fixed (ε : ℂ) : jetTrunc N (fun δ => P (δ, fun s => jetLift N (W s) ε) d) =
      f (fun s => jetLift N (W s) ε) d := by
    change jetTrunc N (jetLift N (f (fun s => jetLift N (W s) ε) d)) = _
    exact liftJet N _
  change jetTrunc N (fun ε => P (ε, X ε) d) = jetTrunc N (fun ε =>
    jetLift N (jetTrunc N (fun δ => P (δ, fun s => jetLift N (W s) ε) d)) ε) at read
  simp only [fixed] at read
  exact read

private theorem mts_finiteTrialScalarImage_read
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (compLift : T_6_jet_multivariate_comp_lift) (liftJet : T_6_jet_trunc_lift)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C)
    (F : FiniteTrialScalar) (i j : K5Chart) (Y : ℂ → K5Dir)
    (aY : AnalyticAt ℂ Y 0) (hol : AnalyticAt ℂ (F i) (0, Y 0))
    (retained : finiteTrialScalarGraph F i (0, Y 0) ∈ C.overlap i j) :
    jetTruncVec N (fun ε => finiteTrialScalarImage C F i j (ε, Y ε)) =
      stagePointJetEval N (C.point i j) (jetTruncVec N (fun ε => finiteTrialScalarGraph F i (ε, Y ε))) := by
  let X := fun ε => finiteTrialScalarGraph F i (ε, Y ε)
  have aX : AnalyticAt ℂ X 0 := (adj.2.2.2.2.2.2.2.1 (F i) hol).comp
    (f := fun ε : ℂ => (ε, Y ε)) (analyticAt_id.prod aY)
  have aP : AnalyticAt ℂ (finiteProjectionPolynomial N (C.point i j)) (0, X 0) :=
    projAnalytic N (C.point i j) (stage.2.1 i j).1 (stage.2.2.2.2.1 i j) _ retained 0
  exact mts_finiteTrialPointPolynomial_read compLift liftJet N (C.point i j) X aX aP

private theorem mts_finitePointU_trunc (ringJet : T_6_jet_trunc_ring_hom)
    (m : ℕ) (Z : ℂ → P9Pt) (aZ : AnalyticAt ℂ Z 0) :
    jetTrunc m (fun ε => k5GraphU (Z ε)) = finitePointU (jetTruncVec m Z) := by
  have a := analyticAt_pi_iff.mp aZ
  change jetTrunc m (fun ε => Z ε 0 + Z ε 2 * Z ε 1) =
    jetTrunc m (fun ε => Z ε 0) + jetTrunc m (fun ε => Z ε 2) * jetTrunc m (fun ε => Z ε 1)
  rw [(ringJet m _ _ (a 0) ((a 2).fun_mul (a 1))).1, (ringJet m _ _ (a 2) (a 1)).2.1]

private theorem mts_trialDefect_sub (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (a b : ℂ → ℂ) (aA : AnalyticAt ℂ a 0) (aB : AnalyticAt ℂ b 0) :
    jetTrunc N (fun ε => a ε - b ε) = jetTrunc N a - jetTrunc N b := by
  have minus := ringJet N (fun _ => (-1 : ℂ)) b analyticAt_const aB
  have neg : jetTrunc N (fun ε => -b ε) = -jetTrunc N b := by
    simpa only [minus.2.2, map_neg, map_one, neg_one_mul] using minus.2.1
  simp only [sub_eq_add_neg]
  rw [(ringJet N a (fun ε => -b ε) aA aB.fun_neg).1, neg]

private theorem mts_finiteTrialScalarDefect_read
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (ringJet : T_6_jet_trunc_ring_hom)
    (m : ℕ) {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (i j : K5Chart)
    (Y : ℂ → K5Dir) (aY : AnalyticAt ℂ Y 0)
    (aImage : AnalyticAt ℂ (finiteTrialScalarImage C F i j) (0, Y 0))
    (aTarget : AnalyticAt ℂ (F j) (0, k5GraphQ (finiteTrialScalarImage C F i j (0, Y 0)))) :
    jetTrunc m (fun ε => finiteTrialScalarDefect C F i j (ε, Y ε)) =
      finitePointU (jetTruncVec m (fun ε => finiteTrialScalarImage C F i j (ε, Y ε))) -
      finitePointU (jetTruncVec m (fun ε => finiteTrialScalarTarget C F i j (ε, Y ε))) := by
  let X := fun ε => finiteTrialScalarImage C F i j (ε, Y ε)
  let Q := fun ε => k5GraphQ (X ε)
  let W := fun ε => k5Jet1 (fun p => F j (ε, p)) (Q ε)
  have aX : AnalyticAt ℂ X 0 := aImage.comp (f := fun ε : ℂ => (ε, Y ε)) (analyticAt_id.prod aY)
  have aW : AnalyticAt ℂ W 0 :=
    (mts_finiteTrialScalarTarget_analytic adj C F i j (Y 0) aImage aTarget).comp
      (f := fun ε : ℂ => (ε, Y ε)) (analyticAt_id.prod aY)
  have aU (Z : ℂ → P9Pt) (aZ : AnalyticAt ℂ Z 0) : AnalyticAt ℂ (fun ε => k5GraphU (Z ε)) 0 := by
    have a := analyticAt_pi_iff.mp aZ
    exact (a 0).fun_add ((a 2).fun_mul (a 1))
  have eq (ε : ℂ) : F j (ε, Q ε) = k5GraphU (W ε) := by
    simp [W, k5Jet1, k5GraphU]
  change jetTrunc m (fun ε => k5GraphU (X ε) - F j (ε, Q ε)) =
    finitePointU (jetTruncVec m X) - finitePointU (jetTruncVec m W)
  simp only [eq]
  rw [mts_trialDefect_sub ringJet m _ _ (aU X aX) (aU W aW),
    mts_finitePointU_trunc ringJet m X aX, mts_finitePointU_trunc ringJet m W aW]

private theorem mts_isOpen_finiteTrialOverlap (R : ℝ) (σ τ : P1P1Chart) :
    IsOpen (p1p1Overlap R σ τ) := by
  have cut (f : ℂ × ℂ → ℝ) (hf : Continuous f) (h : Prop) :
      IsOpen {p | f p < R ∧ (h → R⁻¹ < f p)} := by
    by_cases hh : h
    · have sets : {p | f p < R ∧ (h → R⁻¹ < f p)} =
          {p | f p < R} ∩ {p | R⁻¹ < f p} := by
        ext p
        simp [hh]
      rw [sets]
      exact (isOpen_lt hf continuous_const).inter (isOpen_lt continuous_const hf)
    · simpa [hh] using isOpen_lt hf continuous_const
  exact (cut (fun p => ‖p.1‖) continuous_fst.norm (σ.1 ≠ τ.1)).inter
    (cut (fun p => ‖p.2‖) continuous_snd.norm (σ.2 ≠ τ.2))

private theorem mts_finiteTrialScalarReferenceAngle
    (moving : T_5_moser_stage_moving_point_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (fam : T_5_moser_scalar_family_v1)
    (transport : T_5_cech_overlap_transport)
    {N : ℕ} (C : GenerationStage N) (F : FiniteTrialScalar) (R : ℝ) (hr : 1 < R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ)
    (retained : finiteTrialScalarGraph F σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap) :
    let z := finiteTrialScalarGraph F σ.swap (0, trialDirection p)
    let image := finiteTrialScalarImage C F σ.swap τ.swap (0, trialDirection p)
    z ∈ k5Overlap σ.swap τ.swap ∧
      k5GraphQ image = trialDirection (p1p1Coord σ τ p) ∧
      k5GraphQ image ∈ finiteScalarDirectionDomain R := by
  intro z y
  have angle : (z 2, z 4) = p := rfl
  have z2 : z 2 = p.1 := congrArg Prod.fst angle
  have z4 : z 4 = p.2 := congrArg Prod.snd angle
  have valid : z ∈ k5Overlap σ.swap τ.swap := by
    have pos : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [z4]
      exact norm_pos_iff.mp (pos.trans (hp.2.2 h))
    · rw [z2]
      exact norm_pos_iff.mp (pos.trans (hp.1.2 h))
  have body : y = stagePointJetBody N (C.point σ.swap τ.swap z) :=
    funext fun d => moving.1 N _
  have pair : (y 2, y 4) = p1p1Coord σ τ p := by
    rw [body, flat _ _ z retained]
    exact (scalarRes.2.1 σ τ z valid).1.trans (congrArg (p1p1Coord σ τ) angle)
  have coords : k5GraphQ y = trialDirection (p1p1Coord σ τ p) :=
    congrArg trialDirection pair
  refine ⟨valid, coords, ?_⟩
  rw [coords]
  exact fam.2.2.1 (transport R σ τ τ p hr hp hp).1

private theorem mts_finiteTrialDirectionPair (q : K5Dir) : trialDirection (q 0, q 1) = q := by
  funext d
  fin_cases d <;> rfl

private theorem mts_isOpen_finiteTrialDirectionOverlap (R : ℝ) (σ τ : P1P1Chart) :
    IsOpen {q : K5Dir | (q 0, q 1) ∈ p1p1Overlap R σ τ} :=
  (mts_isOpen_finiteTrialOverlap R σ τ).preimage ((continuous_apply 0).prodMk (continuous_apply 1))

private theorem mts_finiteTrialScalarOfLower_read
    (lift : T_5_jet_lift) (liftJet : T_6_jet_trunc_lift)
    {n : ℕ} (f : FiniteScalarFamily n) (i : K5Chart) (q : K5Dir) :
    jetTrunc (n + 1) (fun ε => finiteTrialScalarOfLower f i (ε, q)) = jetCoeffLift n (f i q) := by
  have eq : coefficientPolynomial (n + 1) (jetCoeffLift n (f i q)) = coefficientPolynomial n (f i q) := by
    ext k
    exact (lift n).2.1 (f i q) k
  change jetTrunc (n + 1) (jetLift n (f i q)) = _
  have poly : jetLift (n + 1) (jetCoeffLift n (f i q)) = jetLift n (f i q) := by
    unfold jetLift
    rw [eq]
  rw [← poly]
  exact liftJet (n + 1) _

private theorem mts_finiteTrialImage_restrict_of_point
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (compVec : T_6_jet_multivariate_comp_vec) (liftJet : T_6_jet_trunc_lift)
    (reduce : T_6_jet_trunc_truncate) (n : ℕ)
    (C : GenerationStage (n + 1)) (B : GenerationStage n)
    (high : IsFiniteContactStage C) (old : IsFiniteContactStage B)
    (nested : ∀ i j, C.overlap i j ⊆ B.overlap i j)
    (point : ∀ i j z, z ∈ C.overlap i j → ∀ d, restriction n (C.point i j z d) = B.point i j z d)
    (F : FiniteTrialScalar) (i j : K5Chart) (q : K5Dir)
    (hol : AnalyticAt ℂ (F i) (0, q))
    (retained : finiteTrialScalarGraph F i (0, q) ∈ C.overlap i j) :
    jetTruncVec n (fun ε => finiteTrialScalarImage C F i j (ε, q)) =
      jetTruncVec n (fun ε => finiteTrialScalarImage B F i j (ε, q)) := by
  let X := fun ε => finiteTrialScalarGraph F i (ε, q)
  let A := finiteProjectionPolynomial (n + 1) (C.point i j)
  let D := finiteProjectionPolynomial n (B.point i j)
  have aX : AnalyticAt ℂ X 0 := (adj.2.2.2.2.2.2.2.1 (F i) hol).comp
    (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have aA : AnalyticAt ℂ A (0, X 0) := projAnalytic (n + 1) (C.point i j)
    (high.2.1 i j).1 (high.2.2.2.2.1 i j) _ retained 0
  have aD : AnalyticAt ℂ D (0, X 0) := projAnalytic n (B.point i j)
    (old.2.1 i j).1 (old.2.2.2.2.1 i j) _ (nested i j retained) 0
  have fixed : ∀ᶠ z in 𝓝 (X 0),
      jetTruncVec n (fun ε => A (ε, z)) = jetTruncVec n (fun ε => D (ε, z)) := by
    filter_upwards [(high.2.1 i j).1.mem_nhds retained] with z hz
    funext d
    change jetTrunc n (jetLift (n + 1) (C.point i j z d)) = jetTrunc n (jetLift n (B.point i j z d))
    rw [← reduce n (n + 1) (Nat.le_succ n), liftJet (n + 1), point i j z hz d, liftJet n]
  exact compVec (Fin 5) (Fin 5) n A D X X aX aX aA aD fixed rfl

private theorem mts_finiteTrialScalarOn_of_previous
    (moving : T_5_moser_stage_moving_point_v1)
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (fam : T_5_moser_scalar_family_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (transport : T_5_cech_overlap_transport)
    (compVec : T_6_jet_multivariate_comp_vec) (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift) (reduce : T_6_jet_trunc_truncate)
    (n : ℕ) (C : GenerationStage (n + 1)) (B : GenerationStage n)
    (high : IsFiniteContactStage C) (old : IsFiniteContactStage B)
    (nested : ∀ i j, C.overlap i j ⊆ B.overlap i j)
    (point : ∀ i j z, z ∈ C.overlap i j → ∀ d, restriction n (C.point i j z d) = B.point i j z d)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (f : FiniteScalarFamily n) (R : ℝ) (hr : 1 < R)
    (hol : ∀ i, JetHolomorphicOn n (f i) (finiteScalarDirectionDomain R))
    (retained : ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap)
    (previous : ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      jetTruncVec n (fun ε => finiteTrialScalarImage B (finiteTrialScalarOfLower f) σ.swap τ.swap (ε, trialDirection p)) =
      jetTruncVec n (fun ε => finiteTrialScalarTarget B (finiteTrialScalarOfLower f) σ.swap τ.swap (ε, trialDirection p))) :
    IsFiniteTrialScalarOn n C (finiteTrialScalarOfLower f) R := by
  let F := finiteTrialScalarOfLower f
  have holF (i : K5Chart) (q : K5Dir) (hq : q ∈ finiteScalarDirectionDomain R) :
      AnalyticAt ℂ (F i) (0, q) :=
    scalarRes.2.2.2.2.2.2.2.1 (f i) (scalarRes.1 R) (hol i) q hq
  refine ⟨holF, retained, ?_⟩
  intro σ τ p hp
  let i := σ.swap
  let j := τ.swap
  let q := trialDirection p
  let X := fun ε => finiteTrialScalarImage C F i j (ε, q)
  let Y := fun ε => finiteTrialScalarImage B F i j (ε, q)
  let Q := fun ε => k5GraphQ (X ε)
  let W := fun ε => k5GraphQ (Y ε)
  have oldBody : finiteTrialScalarGraph F i (0, q) ∈ B.overlap i j := nested i j (retained σ τ p hp)
  have sourceHol := holF i q (fam.2.2.1 hp)
  have ident : jetTruncVec n X = jetTruncVec n Y :=
    mts_finiteTrialImage_restrict_of_point adj projAnalytic compVec liftJet reduce n C B high old
      nested point F i j q sourceHol (retained σ τ p hp)
  have anaX : AnalyticAt ℂ X 0 :=
    (mts_finiteTrialScalarImage_analytic adj projAnalytic C high F i j q sourceHol
      (retained σ τ p hp)).comp (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have anaY : AnalyticAt ℂ Y 0 :=
    (mts_finiteTrialScalarImage_analytic adj projAnalytic B old F i j q sourceHol oldBody).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have same : jetTruncVec n Q = jetTruncVec n W := by
    funext d
    fin_cases d
    · exact congrFun ident 2
    · exact congrFun ident 4
  have target := (mts_finiteTrialScalarReferenceAngle moving scalarRes fam transport C F R hr flat
    σ τ p hp (retained σ τ p hp)).2.2
  have angHol := adj.2.2.2.2.2.2.2.1 (F j) (holF j (Q 0) target)
  have fixed : jetTruncVec n (fun ε => finiteTrialScalarTarget C F i j (ε, q)) =
      jetTruncVec n (fun ε => finiteTrialScalarTarget B F i j (ε, q)) := by
    funext d
    exact compInner (Fin 2) n (fun v => finiteTrialScalarGraph F j v d) Q W
      (mts_finiteTrialAngle_analytic anaX) (mts_finiteTrialAngle_analytic anaY)
      ((analyticAt_pi_iff.mp angHol) d) same
  exact ident.trans ((previous σ τ p hp).trans fixed.symm)

theorem S_5_moser_trial_scalar_v1_v1
    (moving : T_5_moser_stage_moving_point_v1)
    (adj : T_5_moser_adjacent_point_restriction_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (fam : T_5_moser_scalar_family_v1)
    (projAnalytic : T_6_3_finite_projection_polynomial_analytic)
    (transport : T_5_cech_overlap_transport)
    (lift : T_5_jet_lift)
    (compVec : T_6_jet_multivariate_comp_vec)
    (compLift : T_6_jet_multivariate_comp_lift)
    (compInner : T_6_jet_multivariate_comp_inner)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom)
    (reduce : T_6_jet_trunc_truncate) :
    T_5_moser_trial_scalar_v1 :=
  ⟨mts_finiteTrialAngle_analytic,
    mts_finiteTrialScalarImage_analytic adj projAnalytic,
    mts_finiteTrialScalarImage_body moving res,
    mts_finiteTrialScalarDefect_analytic,
    mts_finiteTrialScalarTarget_analytic adj,
    mts_finiteTrialScalarImage_read adj projAnalytic compLift liftJet,
    mts_finitePointU_trunc ringJet,
    mts_finiteTrialScalarDefect_read adj ringJet,
    mts_isOpen_finiteTrialOverlap,
    mts_finiteTrialScalarReferenceAngle moving scalarRes fam transport,
    mts_finiteTrialDirectionPair,
    mts_isOpen_finiteTrialDirectionOverlap,
    mts_finiteTrialScalarOfLower_read lift liftJet,
    mts_finiteTrialScalarOn_of_previous moving adj scalarRes fam projAnalytic transport
      compVec compInner liftJet reduce⟩

end ProjectiveTwistorEinsteinGerms.Cards
