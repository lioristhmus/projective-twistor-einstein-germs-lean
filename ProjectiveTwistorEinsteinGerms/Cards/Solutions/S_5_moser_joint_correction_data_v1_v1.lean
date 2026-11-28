module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_joint_correction_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_cech_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_lifted_correction_v1
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology BigOperators

private theorem moserJoint_liftSum (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ l ∈ Finset.range (N + 1), jetCoeff N a l * ε ^ l := by
  apply Polynomial.eval_eq_sum_range'
  by_cases eq : coefficientPolynomial N a = 0
  · simp [eq]
  · exact (Polynomial.natDegree_lt_iff_degree_lt eq).mpr (coefficientPolynomial_degree_lt N a)

private theorem moserJoint_dirDomain_open (R : ℝ) : IsOpen (finiteScalarDirectionDomain R) :=
  (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const)

private theorem moserJoint_graphFamilyAnalytic (osgood : T_holo_osgood) {N : ℕ} (C : GenerationStage N)
    (i : K5Chart) (U : Set (MPt × K5Dir)) (op : IsOpen U)
    (hol : JetHolomorphicOn N (fun b : MPt × K5Dir => C.graph i b.1 b.2) U)
    (y : ℂ × (MPt × K5Dir)) (inside : y.2 ∈ U) :
    AnalyticAt ℂ (generationGraphFamily C i) y := by
  let F := fun z : ℂ × (MPt × K5Dir) => jetLift N (C.graph i z.2.1 z.2.2) z.1
  have af : AnalyticAt ℂ F y := by
    simp only [F, moserJoint_liftSum]
    apply Finset.analyticAt_fun_sum
    intro l _
    exact ((osgood _ U _ op (hol l) _ inside).comp (f := Prod.snd) analyticAt_snd).fun_mul (analyticAt_fst.pow l)
  have angularDerivative (l : Fin 2) : AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) =>
      fderiv ℂ (fun q => jetLift N (C.graph i z.2.1 q) z.1) z.2.2 (Pi.single l 1)) y := by
    let v : ℂ × (MPt × K5Dir) := (0, 0, Pi.single l 1)
    have a := ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp af.fderiv
    apply a.congr
    filter_upwards [af.eventually_analyticAt] with z az
    have emb := (hasFDerivAt_const (𝕜 := ℂ) z.1 z.2.2).prodMk
      ((hasFDerivAt_const (𝕜 := ℂ) z.2.1 z.2.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) z.2.2))
    have read := (az.differentiableAt.hasFDerivAt.comp z.2.2 emb).fderiv
    exact (congrArg (fun B : K5Dir →L[ℂ] ℂ => B (Pi.single l 1)) read).symm
  have angle (l : Fin 2) : AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) => z.2.2 l) y :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) l).analyticAt _).comp
      (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd)
  apply AnalyticAt.pi
  intro d
  fin_cases d
  · exact af.fun_sub ((angle 0).fun_mul (angularDerivative 0))
  · exact angularDerivative 0
  · exact angle 0
  · exact (angularDerivative 1).fun_neg
  · exact angle 1

private def moserJoint_spatialImage {n : ℕ} (C : GenerationStage (n + 1))
    (f : SpatialFiniteScalarFamily n) (i j : K5Chart) (v : ℂ × (MPt × K5Dir)) : P9Pt :=
  finiteTrialScalarImage C (finiteTrialScalarOfLower (fun l => f l v.2.1)) i j (v.1, v.2.2)

private def moserJoint_spatialDefect {n : ℕ} (C : GenerationStage (n + 1))
    (f : SpatialFiniteScalarFamily n) (i j : K5Chart) (v : ℂ × (MPt × K5Dir)) : ℂ :=
  finiteTrialScalarDefect C (finiteTrialScalarOfLower (fun l => f l v.2.1)) i j (v.1, v.2.2)

private theorem moserJoint_spatialPoly_analytic
    (osgood : T_holo_osgood) {n : ℕ} (f : SpatialFiniteScalarFamily n) (i : K5Chart)
    {U : Set (MPt × K5Dir)} (op : IsOpen U)
    (hol : JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2) U)
    (y : MPt × K5Dir) (mem : y ∈ U) :
    AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => jetLift n (f i v.2.1 v.2.2) v.1) (0, y) := by
  have eq : (fun v : ℂ × (MPt × K5Dir) => jetLift n (f i v.2.1 v.2.2) v.1) =
      fun v => ∑ l ∈ Finset.range (n + 1), jetCoeff n (f i v.2.1 v.2.2) l * v.1 ^ l :=
    funext fun v => moserJoint_liftSum n (f i v.2.1 v.2.2) v.1
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × (MPt × K5Dir) → MPt × K5Dir))
    (osgood _ U _ op (hol l) y mem) analyticAt_snd rfl).fun_mul (analyticAt_fst.pow l)

private theorem moserJoint_pointPoly_analytic
    (osgood : T_holo_osgood) (N : ℕ) (g : P9Pt → Fin 5 → JetAlgebra N)
    {U : Set P9Pt} (op : IsOpen U) (hol : ∀ d, JetHolomorphicOn N (fun z => g z d) U)
    (z₀ : P9Pt) (hz : z₀ ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × P9Pt => fun d => jetLift N (g w.2 d) w.1) (0, z₀) := by
  apply analyticAt_pi_iff.mpr
  intro d
  have eq : (fun w : ℂ × P9Pt => jetLift N (g w.2 d) w.1) =
      fun w => ∑ l ∈ Finset.range (N + 1), jetCoeff N (g w.2 d) l * w.1 ^ l :=
    funext fun w => moserJoint_liftSum N (g w.2 d) w.1
  rw [eq]
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × P9Pt → P9Pt))
    (osgood P9Pt U _ op (hol d l) z₀ hz) analyticAt_snd rfl).fun_mul
    (analyticAt_fst.pow l)

private theorem moserJoint_spatialImage_analytic
    (osgood : T_holo_osgood) {n : ℕ} (B : GenerationStage n) (C : GenerationStage (n + 1))
    (stage : IsFiniteContactStage C) (f : SpatialFiniteScalarFamily n) (i j : K5Chart)
    {U : Set (MPt × K5Dir)} (op : IsOpen U)
    (hol : JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2) U)
    (x : MPt) (q : K5Dir) (mem : (x, q) ∈ U)
    (retained : finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => f l x)) i (0, q) ∈ C.overlap i j) :
    AnalyticAt ℂ (moserJoint_spatialImage C f i j) (0, x, q) := by
  let D : GenerationStage n := { B with graph := f }
  let G := generationGraphFamily D i
  have aG : AnalyticAt ℂ G (0, x, q) := moserJoint_graphFamilyAnalytic osgood D i U op hol (0, x, q) mem
  have here : G (0, x, q) ∈ C.overlap i j := retained
  have aC := moserJoint_pointPoly_analytic osgood (n + 1) (C.point i j)
    (stage.2.1 i j).1 (stage.2.2.2.2.1 i j) (G (0, x, q)) here
  exact aC.comp (f := fun v : ℂ × (MPt × K5Dir) => (v.1, G v)) (analyticAt_fst.prod aG)

private theorem moserJoint_spatialDefect_analytic
    (osgood : T_holo_osgood) (trialScalar : T_5_moser_trial_scalar_v1) {n : ℕ}
    (C : GenerationStage (n + 1)) (f : SpatialFiniteScalarFamily n) (i j : K5Chart)
    {U : Set (MPt × K5Dir)} (op : IsOpen U)
    (hol : JetHolomorphicOn n (fun y : MPt × K5Dir => f j y.1 y.2) U)
    (x : MPt) (q : K5Dir) (aI : AnalyticAt ℂ (moserJoint_spatialImage C f i j) (0, x, q))
    (target : (x, k5GraphQ (moserJoint_spatialImage C f i j (0, x, q))) ∈ U) :
    AnalyticAt ℂ (moserJoint_spatialDefect C f i j) (0, x, q) := by
  let X := moserJoint_spatialImage C f i j
  let Q := fun v : ℂ × (MPt × K5Dir) => k5GraphQ (X v)
  let ins := fun v : ℂ × (MPt × K5Dir) => (v.1, v.2.1, Q v)
  let F := fun v : ℂ × (MPt × K5Dir) => jetLift n (f j v.2.1 v.2.2) v.1
  have ax : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => v.2.1) (0, x, q) :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have aQ : AnalyticAt ℂ Q (0, x, q) := trialScalar.1 aI
  have ai : AnalyticAt ℂ ins (0, x, q) := analyticAt_fst.prod (ax.prod aQ)
  have scalar : AnalyticAt ℂ F (0, x, Q (0, x, q)) :=
    moserJoint_spatialPoly_analytic osgood f j op hol (x, Q (0, x, q)) target
  have targetValue : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => jetLift n (f j v.2.1 (Q v)) v.1)
      (0, x, q) := by
    change AnalyticAt ℂ (F ∘ ins) (0, x, q)
    exact AnalyticAt.comp_of_eq (g := F) (f := ins) scalar ai rfl
  have l := analyticAt_pi_iff.mp aI
  exact ((l 0).fun_add ((l 2).fun_mul (l 1))).fun_sub targetValue

private theorem moserJoint_chartLine_analytic (σ τ : P1P1Chart) (p : ℂ × ℂ) :
    AnalyticAt ℂ (p1p1Mult 1 1 σ τ) p := by
  have first : AnalyticAt ℂ (fun v : ℂ × ℂ => p1FactorMult 1 σ.1 τ.1 v.1) p := by
    by_cases eq : σ.1 = τ.1
    · simp only [p1FactorMult, ite_eq_left eq]
      exact analyticAt_const
    · simp only [p1FactorMult, ite_eq_right eq, zpow_one]
      exact analyticAt_fst
  have second : AnalyticAt ℂ (fun v : ℂ × ℂ => p1FactorMult 1 σ.2 τ.2 v.2) p := by
    by_cases eq : σ.2 = τ.2
    · simp only [p1FactorMult, ite_eq_left eq]
      exact analyticAt_const
    · simp only [p1FactorMult, ite_eq_right eq, zpow_one]
      exact analyticAt_snd
  exact first.fun_mul second

private theorem moserJoint_residual_jointHolomorphic
    (osgood : T_holo_osgood) (scalarFam : T_5_moser_scalar_family_v1)
    (trialScalar : T_5_moser_trial_scalar_v1) (trialCech : T_5_moser_trial_scalar_cech_v1)
    {n : ℕ} (B : GenerationStage n) (C : GenerationStage (n + 1)) (stage : IsFiniteContactStage C)
    (f : SpatialFiniteScalarFamily n) (P : Set MPt) (openP : IsOpen P) (R : ℝ) (hr : 1 < R)
    (hol : ∀ l, JetHolomorphicOn n (fun y : MPt × K5Dir => f l y.1 y.2) (P ×ˢ finiteScalarDirectionDomain R))
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z)
    (keep : ∀ x ∈ P, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => f l x)) σ.swap (0, trialDirection p) ∈
        C.overlap σ.swap τ.swap) :
    IsP1P1Family1 P R (fun σ τ x p => finiteTrialScalarResidual n C
      (finiteTrialScalarOfLower (fun l => f l x)) σ τ p) := by
  intro σ τ t ht
  let x := t.1
  let p := t.2
  let q := trialDirection p
  let i := σ.swap
  let j := τ.swap
  let U := P ×ˢ finiteScalarDirectionDomain R
  have op : IsOpen U := openP.prod (moserJoint_dirDomain_open R)
  have mem : (x, q) ∈ U := ⟨ht.1, scalarFam.2.2.1 ht.2⟩
  have retained := keep x ht.1 σ τ p ht.2
  have aI := moserJoint_spatialImage_analytic osgood B C stage f i j op (hol i) x q mem retained
  have reference := trialScalar.2.2.2.2.2.2.2.2.2.1 C (finiteTrialScalarOfLower (fun l => f l x))
    R hr flat σ τ p ht.2 retained
  have dest : (x, k5GraphQ (moserJoint_spatialImage C f i j (0, x, q))) ∈ U := ⟨ht.1, reference.2.2⟩
  have joint := moserJoint_spatialDefect_analytic osgood trialScalar C f i j op (hol j) x q aI dest
  have read := trialCech.2.1 (n + 1) (moserJoint_spatialDefect C f i j) (x, q) joint
  have aDir : AnalyticAt ℂ trialDirection p := by
    apply analyticAt_pi_iff.mpr
    intro d
    fin_cases d
    · exact analyticAt_fst
    · exact analyticAt_snd
  let ins := fun u : MPt × (ℂ × ℂ) => (u.1, trialDirection u.2)
  have aIns : AnalyticAt ℂ ins t :=
    analyticAt_fst.prod (aDir.comp (f := Prod.snd) analyticAt_snd)
  have line : AnalyticAt ℂ (fun u : MPt × (ℂ × ℂ) => p1p1Mult 1 1 σ τ u.2) t :=
    (moserJoint_chartLine_analytic σ τ p).comp (f := Prod.snd) analyticAt_snd
  exact (line.fun_mul (read.comp (f := ins) aIns)).differentiableAt.differentiableWithinAt

private theorem moserJoint_primitive_at {P : Set MPt} {r : ℝ}
    (g : P1P1Chart → MPt → ℂ × ℂ → ℂ) (hol : IsP1P1Family0 P r g) {x : MPt} (hx : x ∈ P) :
    IsP1P1Cochain0 r (fun σ => g σ x) := by
  intro σ
  let s := fun p : ℂ × ℂ => (x, p)
  have ds : Differentiable ℂ s := (differentiable_const x).prodMk differentiable_id
  exact (hol σ).comp ds.differentiableOn (fun _ hp => ⟨hx, hp⟩)

private theorem moserJoint_correctHighest_hol (basic : T_5_jet_coeff_basic) (lift : T_5_jet_lift)
    (liftedCorr : T_5_moser_lifted_correction_v1)
    {n : ℕ} (f : SpatialFiniteScalarFamily n) (g : P1P1Chart → MPt → ℂ × ℂ → ℂ)
    (P : Set MPt) {r R : ℝ} (shrink : r ≤ R)
    (holF : ∀ i, JetHolomorphicOn n (fun u : MPt × K5Dir => f i u.1 u.2)
      (P ×ˢ finiteScalarDirectionDomain R))
    (holG : IsP1P1Family0 P r g) (i : K5Chart) :
    JetHolomorphicOn (n + 1) (fun u : MPt × K5Dir => finiteJointScalarCorrectHighest f g i u.1 u.2)
      (P ×ˢ finiteScalarDirectionDomain r) := by
  let U := P ×ˢ finiteScalarDirectionDomain r
  let A := fun u : MPt × K5Dir => (u.1, u.2 0, u.2 1)
  have d (s : Fin 2) : Differentiable ℂ (fun u : MPt × K5Dir => u.2 s) := by
    have ev : Differentiable ℂ (fun q : K5Dir => q s) := differentiable_apply s
    exact ev.comp (f := (Prod.snd : MPt × K5Dir → K5Dir)) differentiable_snd
  have aA : Differentiable ℂ A := differentiable_fst.prodMk ((d 0).prodMk (d 1))
  have maps : Set.MapsTo A U (P ×ˢ p1p1ChartDomain r) :=
    fun _ hu => ⟨hu.1, ⟨⟨hu.2.1, False.elim⟩, ⟨hu.2.2, False.elim⟩⟩⟩
  have normal : DifferentiableOn ℂ (fun u : MPt × K5Dir => g i.swap (A u).1 (A u).2) U :=
    (holG i.swap).comp aA.differentiableOn maps
  have holOld : JetHolomorphicOn n (fun v : MPt × K5Dir => f i v.1 v.2) U :=
    fun k => (holF i k).mono (fun _ h => ⟨h.1, liftedCorr.1 shrink h.2⟩)
  have lifted := (lift n).2.2.2.2.2.2 (MPt × K5Dir) U (fun v => f i v.1 v.2) holOld
  intro k
  have coeff : (fun u : MPt × K5Dir => jetCoeff (n + 1) (finiteJointScalarCorrectHighest f g i u.1 u.2) k) =
      (fun u => jetCoeff (n + 1) (jetCoeffLift n (f i u.1 u.2)) k +
        g i.swap (A u).1 (A u).2 * jetCoeff (n + 1) (highestGenerator n) k) := by
    funext u
    simp only [finiteJointScalarCorrectHighest, finiteScalarCorrectHighest, A,
      (basic (n + 1)).1, (basic (n + 1)).2.1]
  rw [coeff]
  exact (lifted k).add (normal.mul (differentiableOn_const _))

theorem S_5_moser_joint_correction_data_v1_v1
    (osgood : T_holo_osgood)
    (basic : T_5_jet_coeff_basic)
    (lift : T_5_jet_lift)
    (scalarFam : T_5_moser_scalar_family_v1)
    (trialScalar : T_5_moser_trial_scalar_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    (liftedCorr : T_5_moser_lifted_correction_v1) :
    T_5_moser_joint_correction_data_v1 :=
  ⟨moserJoint_graphFamilyAnalytic osgood,
   moserJoint_residual_jointHolomorphic osgood scalarFam trialScalar trialCech,
   moserJoint_primitive_at,
   moserJoint_correctHighest_hol basic lift liftedCorr⟩

end ProjectiveTwistorEinsteinGerms.Cards
