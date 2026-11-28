module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_moving_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_directional_exp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_target_hamiltonian_kernel_v1
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

private theorem moserMovContact_liftSum (N : ℕ) (a : JetAlgebra N) (t : ℂ) :
    jetLift N a t = ∑ m ∈ Finset.range (N + 1), jetCoeff N a m * t ^ m := by
  apply Polynomial.eval_eq_sum_range'
  by_cases eq : coefficientPolynomial N a = 0
  · simp [eq]
  · exact (Polynomial.natDegree_lt_iff_degree_lt eq).mpr (coefficientPolynomial_degree_lt N a)

private theorem moserMovContact_jetLift_analytic (N : ℕ) (a : JetAlgebra N) (z : ℂ) :
    AnalyticAt ℂ (jetLift N a) z := by
  unfold jetLift
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

private theorem moserMovContact_flatOverlap_isOpen (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have h1 : IsOpen {z : P9Pt | i.1 ≠ j.1 → z 4 ≠ 0} := by
    by_cases h : i.1 = j.1
    · simp [h]
    · simpa [h] using isOpen_ne.preimage (continuous_apply (4 : Fin 5))
  have h2 : IsOpen {z : P9Pt | i.2 ≠ j.2 → z 2 ≠ 0} := by
    by_cases h : i.2 = j.2
    · simp [h]
    · simpa [h] using isOpen_ne.preimage (continuous_apply (2 : Fin 5))
  exact h1.inter h2

private theorem moserMovContact_pointPolyPresentation
    (osgood : T_holo_osgood) (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C) :
    let Φ := finitePointPolynomial C
    (∀ i j ε z, z ∈ C.overlap i j → AnalyticAt ℂ (Φ i j) (ε, z)) ∧
    (∀ i j z, z ∈ C.overlap i j →
      Φ i j (0, z) ∈ C.overlap j i ∧
      ∀ d, jetTrunc N (fun ε => Φ j i (ε, Φ i j (ε, z)) d) = algebraMap ℂ _ (z d)) ∧
    (∀ i j l z, z ∈ C.overlap i j → Φ i j (0, z) ∈ C.overlap j l →
      z ∈ C.overlap i l ∧ jetTruncVec N (fun ε => Φ j l (ε, Φ i j (ε, z))) =
        jetTruncVec N (fun ε => Φ i l (ε, z))) := by
  intro Φ
  have body (i j : K5Chart) (z : P9Pt) : Φ i j (0, z) = fun d => residue N (C.point i j z d) := by
    funext d
    exact (res N (jetLift N (C.point i j z d))).symm.trans (congrArg (residue N) (liftJet N _))
  refine ⟨?_, ?_, ?_⟩
  · intro i j ε z hz
    apply AnalyticAt.pi
    intro d
    change AnalyticAt ℂ (fun u : ℂ × P9Pt => jetLift N (C.point i j u.2 d) u.1) (ε, z)
    simp only [moserMovContact_liftSum]
    apply Finset.analyticAt_fun_sum
    intro m _
    have atZ := osgood _ _ _ (stage.2.1 i j).1 (stage.2.2.2.2.1 i j d m) z hz
    have a : AnalyticAt ℂ (fun v : ℂ × P9Pt => jetCoeff N (C.point i j v.2 d) m) (ε, z) :=
      AnalyticAt.comp (g := fun v : P9Pt => jetCoeff N (C.point i j v d) m)
        (f := @Prod.snd ℂ P9Pt) (x := (ε, z)) atZ analyticAt_snd
    exact a.fun_mul (analyticAt_fst.pow m)
  · intro i j z hz
    obtain ⟨back, inverse⟩ := stage.2.2.2.2.2.1 i j z hz
    exact ⟨body i j z ▸ back, inverse⟩
  · intro i j l z hz mid
    rw [body] at mid
    obtain ⟨direct, compose⟩ := stage.2.2.2.2.2.2 i j l z hz mid
    refine ⟨direct, funext fun d => ?_⟩
    exact (compose d).trans (liftJet N (C.point i l z d)).symm

private theorem moserMovContact_pointInverseAlongPath
    (osgood : T_holo_osgood) (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue) (ringJet : T_6_jet_trunc_ring_hom)
    (outer : T_6_jet_multivariate_comp_outer) (coeff : T_6_jet_coeff_trunc_formula)
    {N : ℕ} (C : GenerationStage N) (st : IsFiniteContactStage C)
    (i j : K5Chart) (Z : ℂ → P9Pt) (az : AnalyticAt ℂ Z 0) (here : Z 0 ∈ C.overlap i j) :
    let T := finitePointPolynomial C i j
    let U := finitePointPolynomial C j i
    jetTruncVec N (fun t => U (t, T (t, Z t))) = jetTruncVec N Z := by
  intro T U
  obtain ⟨hol, inv, _⟩ := moserMovContact_pointPolyPresentation osgood liftJet res C st
  have fwd := hol i j 0 (Z 0) here
  have rev := hol j i 0 _ (inv i j (Z 0) here).1
  let W := fun s : ℂ × P9Pt => U (s.1, T s)
  have analytic : AnalyticAt ℂ W (0, Z 0) :=
    AnalyticAt.comp (g := U) (f := fun s : ℂ × P9Pt => (s.1, T s)) (x := ((0 : ℂ), Z 0)) rev
      (analyticAt_fst.prod fwd)
  funext d
  let A := fun s : ℂ × P9Pt => W s d
  let B := fun s : ℂ × P9Pt => s.2 d
  have ab : AnalyticAt ℂ B (0, Z 0) := ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
  apply outer P9Pt N A B Z az (analyticAt_pi_iff.mp analytic d) ab
  filter_upwards [(st.2.1 i j).1.mem_nhds here] with z hz
  have eq : jetTrunc N (fun t => A (t, z)) = jetTrunc N (fun t => B (t, z)) :=
    ((inv i j z hz).2 d).trans ((ringJet N (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const analyticAt_const).2.2 (z d)).symm
  intro m hm
  calc
    _ = jetCoeff N (jetTrunc N (fun t => A (t, z))) m := ((coeff N _ m).trans (ite_eq_left hm)).symm
    _ = jetCoeff N (jetTrunc N (fun t => B (t, z))) m := congrArg (fun a => jetCoeff N a m) eq
    _ = _ := (coeff N _ m).trans (ite_eq_left hm)

private theorem moserMovContact_localPointDiffLift (dirExp : T_5_moser_directional_exp_v1)
    (N : ℕ) (f : P9Pt → JetAlgebra N) (z v : P9Pt) (t : ℂ)
    (df : ∀ m ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (f y) m) z) :
    fderiv ℂ (fun y => jetLift N (f y) t) z v =
      jetLift N (generatedPointDifferential N f z v) t := by
  simp only [moserMovContact_liftSum]
  have D := (HasFDerivAt.fun_sum (u := Finset.range (N + 1)) (fun m hm =>
    (df m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).hasFDerivAt.mul_const (t ^ m))).fderiv
  rw [D, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro m hm
  have h := dirExp.1 N f z v m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  change jetCoeff N (generatedPointDifferential N f z v) m = _ at h
  rw [h]
  simp [smul_eq_mul, mul_comm]

private theorem moserMovContact_tangentFormAnalytic (T : ℂ × P9Pt → P9Pt) (Z V : ℂ → P9Pt)
    (az : AnalyticAt ℂ Z 0) (av : AnalyticAt ℂ V 0) (atT : AnalyticAt ℂ T (0, Z 0)) :
    AnalyticAt ℂ (fun s : ℂ × ℂ => k5Alpha (T (s.1, Z s.2))
      (fderiv ℂ (fun y => T (s.1, y)) (Z s.2) (V s.2))) (0, 0) := by
  let X := fun (s : ℂ × ℂ) => T (s.1, Z s.2)
  let B := fun (s : ℂ × ℂ) => fderiv ℂ (fun y => T (s.1, y)) (Z s.2) (V s.2)
  let H := fun (s : ℂ × ℂ) => k5Alpha (X s) (B s)
  let line := fun (s : ℂ × ℂ) => (s.1, Z s.2)
  have al : AnalyticAt ℂ line (0, 0) :=
    analyticAt_fst.prod (az.comp (f := fun s : ℂ × ℂ => s.2) (x := ((0, 0) : ℂ × ℂ)) analyticAt_snd)
  have ax : AnalyticAt ℂ X (0, 0) := by
    change AnalyticAt ℂ (T ∘ line) ((0, 0) : ℂ × ℂ)
    exact AnalyticAt.comp (g := T) (f := line) (x := ((0, 0) : ℂ × ℂ)) atT al
  have avv : AnalyticAt ℂ (fun s : ℂ × ℂ => ((0 : ℂ), V s.2)) (0, 0) :=
    analyticAt_const.prod (av.comp (f := fun s : ℂ × ℂ => s.2) (x := ((0, 0) : ℂ × ℂ)) analyticAt_snd)
  have full := ((ContinuousLinearMap.id ℂ ((ℂ × P9Pt) →L[ℂ] P9Pt)).analyticAt_bilinear _).comp
    ((atT.fderiv.comp (f := line) al).prod avv)
  have ab : AnalyticAt ℂ B (0, 0) := by
    apply full.congr
    filter_upwards [al.continuousAt.tendsto.eventually atT.eventually_analyticAt] with s hs
    have pair := (hasFDerivAt_const (𝕜 := ℂ) s.1 (Z s.2)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (Z s.2))
    exact (congrArg (fun L : P9Pt →L[ℂ] P9Pt => L (V s.2)) (hs.differentiableAt.hasFDerivAt.comp (Z s.2) pair).fderiv).symm
  exact (((analyticAt_pi_iff.mp ab) 0).fun_add (((analyticAt_pi_iff.mp ax) 2).fun_mul ((analyticAt_pi_iff.mp ab) 1))).fun_add
    (((analyticAt_pi_iff.mp ax) 3).fun_mul ((analyticAt_pi_iff.mp ab) 4))

private theorem moserMovContact_truncateContactForm (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ)
    (X B : ℂ → P9Pt) (aa : ∀ d : Fin 5, AnalyticAt ℂ (fun t => X t d) 0)
    (ba : ∀ d : Fin 5, AnalyticAt ℂ (fun t => B t d) 0) :
    jetTrunc N (fun t => k5Alpha (X t) (B t)) =
      jetTrunc N (fun t => B t 0) + jetTrunc N (fun t => X t 2) * jetTrunc N (fun t => B t 1) +
      jetTrunc N (fun t => X t 3) * jetTrunc N (fun t => B t 4) := by
  change jetTrunc N (fun t => B t 0 + X t 2 * B t 1 + X t 3 * B t 4) = _
  rw [(ringJet N _ _ ((ba 0).fun_add ((aa 2).fun_mul (ba 1))) ((aa 3).fun_mul (ba 4))).1,
    (ringJet N _ _ (ba 0) ((aa 2).fun_mul (ba 1))).1, (ringJet N _ _ (aa 2) (ba 1)).2.1,
    (ringJet N _ _ (aa 3) (ba 4)).2.1]

private theorem moserMovContact_finiteStageTangentValue
    (osgood : T_holo_osgood) (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    (dirExp : T_5_moser_directional_exp_v1)
    {N : ℕ} (C : GenerationStage N) (st : IsFiniteContactStage C) (i j : K5Chart)
    (z v : P9Pt) (hz : z ∈ C.overlap i j) (t : ℂ) (d : Fin 5) :
    fderiv ℂ (fun y => finitePointPolynomial C i j (t, y)) z v d =
      jetLift N (generatedPointDifferential N (fun y => C.point i j y d) z v) t := by
  let T := finitePointPolynomial C i j
  have atU := (moserMovContact_pointPolyPresentation osgood liftJet res C st).1 i j t z hz
  have dx : DifferentiableAt ℂ (fun y => T (t, y)) z :=
    (atU.comp (f := fun y : P9Pt => (t, y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have entry : fderiv ℂ (fun y => T (t, y) d) z v = fderiv ℂ (fun y => T (t, y)) z v d := by
    rw [fderiv_apply dx]
    rfl
  exact entry.symm.trans (moserMovContact_localPointDiffLift dirExp N (fun y => C.point i j y d) z v t
    (fun m _ => (osgood _ _ _ (st.2.1 i j).1 (st.2.2.2.2.1 i j d m) _ hz).differentiableAt))

private theorem moserMovContact_darbouxPairOfLifts (ringJet : T_6_jet_trunc_ring_hom)
    (liftJet : T_6_jet_trunc_lift) (N : ℕ) (a b : Fin 5 → JetAlgebra N) :
    jetTrunc N (fun t => k5Alpha (fun d => jetLift N (a d) t) (fun d => jetLift N (b d) t)) =
      b 0 + a 2 * b 1 + a 3 * b 4 := by
  have h := moserMovContact_truncateContactForm ringJet N
    (fun t d => jetLift N (a d) t) (fun t d => jetLift N (b d) t)
    (fun d => moserMovContact_jetLift_analytic N (a d) _)
    (fun d => moserMovContact_jetLift_analytic N (b d) _)
  simpa only [liftJet N] using h

private theorem moserMovContact_readFixedPullback
    (osgood : T_holo_osgood) (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (dirExp : T_5_moser_directional_exp_v1)
    {N : ℕ} (C : GenerationStage N) (st : IsFiniteContactStage C) (i j : K5Chart)
    (z v : P9Pt) (hu : z ∈ C.overlap i j) :
    jetTrunc N (fun t => k5Alpha (finitePointPolynomial C i j (t, z))
      (fderiv ℂ (fun y => finitePointPolynomial C i j (t, y)) z v)) = generatedContactPullback C i j z v := by
  let b := fun d => generatedPointDifferential N (fun y => C.point i j y d) z v
  have tangent (t : ℂ) : fderiv ℂ (fun y => finitePointPolynomial C i j (t, y)) z v =
      fun d => jetLift N (b d) t :=
    funext (moserMovContact_finiteStageTangentValue osgood liftJet res dirExp C st i j z v hu t)
  have same := congrArg (jetTrunc N) (funext fun t =>
    congrArg (k5Alpha (finitePointPolynomial C i j (t, z))) (tangent t))
  exact same.trans (moserMovContact_darbouxPairOfLifts ringJet liftJet N (C.point i j z) b)

private theorem moserMovContact_ofTrialLog
    (osgood : T_holo_osgood) (flat : T_5_flat_charts_contact)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (outer : T_6_jet_multivariate_comp_outer)
    (coeff : T_6_jet_coeff_trunc_formula)
    (dirExp : T_5_moser_directional_exp_v1)
    (targetKer : T_5_moser_target_hamiltonian_kernel_v1)
    {N : ℕ} (C : GenerationStage N) (st : IsFiniteContactStage C)
    (i j : K5Chart) (U : Set P9Pt) (op : IsOpen U)
    (Z : ℂ → P9Pt) (az : AnalyticAt ℂ Z 0) (here : Z 0 ∈ C.overlap i j)
    (edge : Z 0 ∈ k5Overlap i j) (inside : k5Transition i j (Z 0) ∈ U)
    (hol : ∀ m < N, ∀ y ∈ U, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (pointLaw : ∀ y ∈ C.overlap i j, C.point i j y =
      generationPointFromLog N (C.logCoeff i j) i j y) :
    let T := finitePointPolynomial C i j
    let dst := fun (V : ℂ → P9Pt) => jetTrunc N (fun e => k5Alpha (T (e, Z e))
      (fderiv ℂ (fun y => T (e, y)) (Z e) (V e)))
    let c := dst (fun _ => Pi.single 0 1)
    IsUnit c ∧ residue N c = k5Multiplier i j (Z 0) ∧ ∀ (V : ℂ → P9Pt),
      AnalyticAt ℂ V 0 → dst V = c * jetTrunc N (fun t => k5Alpha (Z t) (V t)) := by
  intro T dst c
  let b : P9Pt := Pi.single 0 1
  let ee := fun _ : ℂ => b
  let A := fun (V : ℂ → P9Pt) (s : ℂ × ℂ) => k5Alpha (T (s.1, Z s.2))
    (fderiv ℂ (fun y => T (s.1, y)) (Z s.2) (V s.2))
  let L := fun z => generatedContactPullback C i j z
  have same (z : P9Pt) (hz : z ∈ C.overlap i j) :
      L z = singleLogContactForm N (C.logCoeff i j) i j z := by
    let φ := generationPointFromLog N (C.logCoeff i j) i j
    have eqn (d : Fin 5) : (fun x => C.point i j x d) =ᶠ[𝓝 z] fun x => φ x d := by
      filter_upwards [(st.2.1 i j).1.mem_nhds hz] with x hx
      exact congrFun (pointLaw x hx) d
    have diff (d : Fin 5) : generatedPointDifferential N (fun x => C.point i j x d) z =
        generatedPointDifferential N (fun x => φ x d) z := by
      apply LinearMap.ext
      intro v
      change (∑ m ∈ Finset.range (N + 1), fderiv ℂ (fun y => jetCoeff N (C.point i j y d) m) z v • parameter N ^ m) = _
      apply Finset.sum_congr rfl
      intro m _
      have germ : (fun x => jetCoeff N (C.point i j x d) m) =ᶠ[𝓝 z] (fun x => jetCoeff N (φ x d) m) :=
        (eqn d).mono fun x hx => congrArg (fun t => jetCoeff N t m) hx
      rw [germ.fderiv_eq]
    change generatedContactPullback C i j z = singleLogContactForm N (C.logCoeff i j) i j z
    unfold generatedContactPullback singleLogContactForm
    dsimp only
    rw [diff 0, diff 1, diff 4, pointLaw z hz]
  have read (z : P9Pt) (hz : z ∈ C.overlap i j) (rz : z ∈ k5Overlap i j)
      (iz : k5Transition i j z ∈ U) :
      IsUnit (L z b) ∧ residue N (L z b) = k5Multiplier i j z ∧
        ∀ v, L z v = k5Alpha z v • L z b := by
    rw [same z hz]
    exact targetKer.2 N _ i j z rz U op iz hol
  have fixed (V : ℂ → P9Pt) (u : ℂ) (hu : Z u ∈ C.overlap i j) :
      jetTrunc N (fun t => A V (t, u)) = L (Z u) (V u) :=
    moserMovContact_readFixedPullback osgood liftJet res ringJet dirExp C st i j (Z u) (V u) hu
  have r₀ : residue N c = residue N (L (Z 0) b) := by
    rw [← fixed ee 0 here]
    change residue N (jetTrunc N (fun e => A ee (e, e))) = _
    rw [res, res]
  obtain ⟨unit, body, law⟩ := read _ here edge inside
  have live : IsUnit c := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← IsLocalRing.eq_maximalIdeal (parameterIdeal_isMaximal N), ← residue_kernel]
    exact r₀.trans_ne (unit.map (residue N).toRingHom).ne_zero
  refine ⟨live, r₀.trans body, ?_⟩
  intro V av
  let s := fun u => k5Alpha (Z u) (V u)
  have asrc : AnalyticAt ℂ s 0 :=
    (((analyticAt_pi_iff.mp av) 0).fun_add (((analyticAt_pi_iff.mp az) 2).fun_mul ((analyticAt_pi_iff.mp av) 1))).fun_add
      (((analyticAt_pi_iff.mp az) 3).fun_mul ((analyticAt_pi_iff.mp av) 4))
  have atT := (moserMovContact_pointPolyPresentation osgood liftJet res C st).1 i j 0 _ here
  have aA := moserMovContact_tangentFormAnalytic T Z V az av atT
  have aB := moserMovContact_tangentFormAnalytic T Z ee az analyticAt_const atT
  let B := fun t : ℂ × ℂ => A ee t * s t.2
  have lifted := AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × ℂ → ℂ)) (g := s) asrc (analyticAt_snd (p := ((0 : ℂ), (0 : ℂ)))) rfl
  have aB' : AnalyticAt ℂ B (0, 0) := aB.fun_mul lifted
  have diag : jetTrunc N (fun t => A V (t, t)) = jetTrunc N (fun t => B (t, t)) := by
    apply outer ℂ N (A V) B id analyticAt_id aA aB'
    have admiss := ((flat.1 i j (Z 0) edge).1.continuousAt.tendsto.comp az.continuousAt.tendsto).eventually (op.mem_nhds inside)
    filter_upwards [az.continuousAt.tendsto.eventually ((st.2.1 i j).1.mem_nhds here),
      az.continuousAt.tendsto.eventually ((moserMovContact_flatOverlap_isOpen i j).mem_nhds edge),
      admiss, ((analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun t : ℂ => ((0 : ℂ), t)) 0).continuousAt.tendsto.eventually aB.eventually_analyticAt)]
      with u hu ru iu au
    have areeb : AnalyticAt ℂ (fun e => A ee (e, u)) 0 :=
      au.comp (f := fun e : ℂ => (e, u)) (analyticAt_id.prod analyticAt_const)
    have equal : jetTrunc N (fun t => A V (t, u)) = jetTrunc N (fun t => B (t, u)) := by
      change _ = jetTrunc N (fun e => A ee (e, u) * s u)
      have productJet := (ringJet N (fun e => A ee (e, u)) (fun _ => s u)
        areeb analyticAt_const).2.1
      have constantJet := (ringJet N (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ))
        analyticAt_const analyticAt_const).2.2 (s u)
      rw [productJet, constantJet, fixed V u hu, fixed ee u hu]
      change L (Z u) (V u) = L (Z u) b * algebraMap ℂ (JetAlgebra N) (s u)
      rw [(read _ hu ru iu).2.2 (V u)]
      simp only [s, Algebra.smul_def, mul_comm]
    intro m hm
    have he := congrArg (fun w => jetCoeff N w m) equal
    simpa only [coeff N _ m, hm, ↓reduceIte] using he
  exact diag.trans ((ringJet N (fun t => A ee (t, t)) s
    (aB.comp (f := fun t : ℂ => (t, t)) (analyticAt_id.prod analyticAt_id)) asrc).2.1)

theorem S_5_moser_local_moving_contact_v1_v1
    (osgood : T_holo_osgood)
    (flat : T_5_flat_charts_contact)
    (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom)
    (outer : T_6_jet_multivariate_comp_outer)
    (coeff : T_6_jet_coeff_trunc_formula)
    (dirExp : T_5_moser_directional_exp_v1)
    (targetKer : T_5_moser_target_hamiltonian_kernel_v1) :
    T_5_moser_local_moving_contact_v1 :=
  ⟨moserMovContact_pointPolyPresentation osgood liftJet res,
   moserMovContact_pointInverseAlongPath osgood liftJet res ringJet outer coeff,
   moserMovContact_ofTrialLog osgood flat liftJet res ringJet outer coeff dirExp targetKer⟩

end ProjectiveTwistorEinsteinGerms.Cards
