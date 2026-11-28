module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_native_stage_conormal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_moving_contact_v1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Metric FixedTangent CoordinateFields Amplitude
open scoped Topology

private theorem moserConormal_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, h.iteratedDeriv_eq k]

private theorem moserConormal_contactGraphBaseVariation (f : MPt → K5Dir → ℂ) (q : K5Dir) (x : MPt)
    (B : MPt → P9Pt) (graph : ∀ᶠ y in 𝓝 x, B y = k5Jet1 (f y) q)
    (reg : DifferentiableAt ℂ B x) (rf : DifferentiableAt ℂ (fun y => f y q) x) (v : MPt) :
    k5AlphaCLM (B x) (fderiv ℂ B x v) = fderiv ℂ (fun y => f y q) x v := by
  let α := k5AlphaCLM (B x)
  let c := (B x) 3 * q 1
  have angle : B x 2 = q 0 := by rw [graph.self_of_nhds]; rfl
  have eq : (α ∘ B) =ᶠ[𝓝 x] (fun y => f y q + c) := by
    filter_upwards [graph] with y hy
    change k5AlphaCLM (B x) (B y) = f y q + (B x) 3 * q 1
    rw [hy]
    simp [k5AlphaCLM, k5Jet1, angle]
  have derivative := eq.fderiv_eq (𝕜 := ℂ)
  have dc : HasFDerivAt (fun y : MPt => f y q + c) (fderiv ℂ (fun y => f y q) x) x :=
    (hasFDerivAt_add_const_iff c).2 rf.hasFDerivAt
  rw [fderiv_comp x α.differentiableAt reg, α.fderiv, dc.fderiv] at derivative
  exact congrArg (fun h : MPt →L[ℂ] ℂ => h v) derivative

private theorem moserConormal_angularLinearEval (L : K5Dir →L[ℂ] ℂ) (v : K5Dir) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) := by
  have hv : v = v 0 • (Pi.single 0 1 : K5Dir) + v 1 • Pi.single 1 1 := by
    funext j; fin_cases j <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  rfl

private theorem moserConormal_scalarContactSlopeIdentity (G : K5Dir → P9Pt) (F : K5Dir → ℂ) (q v : K5Dir)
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
    have chain := outer.comp q ((Q.hasFDerivAt.comp q g.hasFDerivAt))
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def, V, act] using
      congrArg (fun B : K5Dir →L[ℂ] ℂ => B v) chain.fderiv
  have value : fderiv ℂ (fun b => k5GraphU (G b)) q v = V 0 + w 2 * V 1 + w 1 * V 2 := by
    have h := (row 0).fun_add ((row 2).fun_mul (row 1))
    have ev := congrArg (fun B : K5Dir →L[ℂ] ℂ => B v) h.fderiv
    simpa [Function.comp_def, k5GraphU, V, w, add_assoc, add_comm, add_left_comm, smul_eq_mul, mul_comm] using ev
  rw [angle, value, act, moserConormal_angularLinearEval L (k5GraphQ V)]
  change (_ - _) * _ + (_ + _) * _ = V 2 * _ + V 4 * _ - _ + (V 0 + w 2 * V 1 + w 3 * V 4)
  ring

private theorem moserConormal_partialAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {z : ℂ × E} (hF : AnalyticAt ℂ F z) (v : E) :
    AnalyticAt ℂ (fun w : ℂ × E => fderiv ℂ (fun p => F (w.1, p)) w.2 v) z := by
  have joint : AnalyticAt ℂ (fun w => fderiv ℂ F w ((0 : ℂ), v)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hF.fderiv
  refine joint.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  have spatialDerivative := hw.differentiableAt.hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) w.1 w.2)
  exact (congrArg (fun L : E →L[ℂ] ℂ => L v) spatialDerivative.fderiv).symm

private theorem moserConormal_derivCongr
    (spatial : T_6_jet_coeff_spatial_deriv) (basic : T_5_jet_coeff_basic)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (r : ℝ) (F G : ℂ × E → ℂ) (N : ℕ)
    (openU : IsOpen U) (positive : 0 < r)
    (analyticF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U))
    (analyticG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ U))
    (sameJet : ∀ x ∈ U, jetTrunc N (fun ε => F (ε, x)) = jetTrunc N (fun ε => G (ε, x)))
    (m : ℕ) (x : E) (hx : x ∈ U) (v : Fin m → E) :
    jetTrunc N (fun ε => iteratedFDeriv ℂ m (fun y => F (ε, y)) x v) =
      jetTrunc N (fun ε => iteratedFDeriv ℂ m (fun y => G (ε, y)) x v) := by
  apply (basic N).2.2.2.2.2
  intro k hk
  rw [← (spatial E U r F N openU positive analyticF).2 m x hx v k,
      ← (spatial E U r G N openU positive analyticG).2 m x hx v k]
  have eq : (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε, y))) k) =ᶠ[𝓝 x]
      (fun y => jetCoeff N (jetTrunc N (fun ε => G (ε, y))) k) := by
    filter_upwards [openU.mem_nhds hx] with y hy
    rw [sameJet y hy]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℂ eq m).eq_of_nhds]

private theorem moserConormal_movingTargetSpatialRow (g : MPt → K5Dir → ℂ) (q : MPt → K5Dir) (x v : MPt)
    (df : DifferentiableAt ℂ (fun b : MPt × K5Dir => g b.1 b.2) (x, q x))
    (dJ : DifferentiableAt ℂ (fun b : MPt × K5Dir => k5Jet1 (g b.1) b.2) (x, q x))
    (dq : DifferentiableAt ℂ q x) :
    k5Alpha (k5Jet1 (g x) (q x)) (fderiv ℂ (fun y => k5Jet1 (g y) (q y)) x v) =
      fderiv ℂ (fun y => g y (q x)) x v := by
  let J := fun b : MPt × K5Dir => k5Jet1 (g b.1) b.2
  let L := fderiv ℂ J (x, q x)
  let α := k5AlphaCLM (J (x, q x))
  let w := fderiv ℂ q x v
  have hx := (hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const (𝕜 := ℂ) (q x) x)
  have hu := (hasFDerivAt_const (𝕜 := ℂ) x (q x)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (q x))
  have hj := (hasFDerivAt_id (𝕜 := ℂ) x).prodMk dq.hasFDerivAt
  have dJ' : HasFDerivAt J L (x, q x) := dJ.hasFDerivAt
  have dF' : HasFDerivAt (fun b : MPt × K5Dir => g b.1 b.2)
      (fderiv ℂ (fun b : MPt × K5Dir => g b.1 b.2) (x, q x)) (x, q x) := df.hasFDerivAt
  have base : α (L (v, 0)) = fderiv ℂ (fun y => g y (q x)) x v := by
    have dx := dJ'.comp x hx
    have fx := dF'.comp x hx
    have dbase : DifferentiableAt ℂ (fun y => J (y, q x)) x := dx.differentiableAt
    have fbase : DifferentiableAt ℂ (fun y => g y (q x)) x := fx.differentiableAt
    have da := congrArg (fun A : MPt →L[ℂ] P9Pt => A v) dx.fderiv
    change fderiv ℂ (fun y => J (y, q x)) x v = L (v, 0) at da
    rw [← da]
    exact moserConormal_contactGraphBaseVariation g (q x) x _ (Eventually.of_forall fun _ => rfl) dbase fbase v
  have angular : α (L (0, w)) = 0 := by
    let F := g x
    let B := k5Jet1 F
    have qid (b : K5Dir) : k5GraphQ (B b) = b := by funext i; fin_cases i <;> rfl
    have val (b : K5Dir) : k5GraphU (B b) = F b := by simp [B, k5GraphU, k5Jet1]
    have dg : DifferentiableAt ℂ F (k5GraphQ (B (q x))) := (qid (q x)).symm ▸ (dF'.comp _ hu).differentiableAt
    have h := moserConormal_scalarContactSlopeIdentity B F (q x) w (dJ'.comp _ hu).differentiableAt dg
    dsimp only at h
    have s₀ : B (q x) 1 = fderiv ℂ F (q x) (Pi.single 0 1) := rfl
    have s₁ : B (q x) 3 = -fderiv ℂ F (q x) (Pi.single 1 1) := rfl
    have z : k5Alpha (B (q x)) (fderiv ℂ B (q x) w) = 0 := by
      simpa only [qid, val, s₀, s₁, sub_self, add_neg_cancel, zero_mul, zero_add] using h.symm
    change α (fderiv ℂ B (q x) w) = 0 at z
    have da := congrArg (fun A : K5Dir →L[ℂ] P9Pt => A w) (dJ'.comp _ hu).fderiv
    change fderiv ℂ B (q x) w = L (0, w) at da
    exact (congrArg α da).symm.trans z
  change α (fderiv ℂ (fun y => J (y, q y)) x v) = _
  have chain := congrArg (fun A : MPt →L[ℂ] P9Pt => A v) (dJ'.comp x hj).fderiv
  change fderiv ℂ (fun y => J (y, q y)) x v = L (v, w) at chain
  rw [chain, show (v, w) = (v, (0 : K5Dir)) + ((0 : MPt), w) by simp, map_add, map_add, angular, add_zero, base]

private theorem moserConormal_spatialContactCongruence (basic : T_5_jet_coeff_basic)
    (spatial : T_6_jet_coeff_spatial_deriv) (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (B C : ℂ × MPt → P9Pt) (U : Set MPt) (r : ℝ) (op : IsOpen U) (pos : 0 < r)
    (regB : AnalyticOnNhd ℂ B (ball 0 r ×ˢ U)) (regC : AnalyticOnNhd ℂ C (ball 0 r ×ˢ U))
    (same : ∀ y ∈ U, jetTruncVec N (fun e => B (e, y)) = jetTruncVec N (fun e => C (e, y)))
    (x : MPt) (hx : x ∈ U) (v : MPt) :
    jetTrunc N (spatialContact B x v) = jetTrunc N (spatialContact C x v) := by
  let val := fun (F : ℂ × MPt → P9Pt) (i : Fin 5) e => F (e, x) i
  let row := fun (F : ℂ × MPt → P9Pt) (i : Fin 5) e => fderiv ℂ (fun y => F (e, y) i) x v
  have mem : ((0 : ℂ), x) ∈ ball (0 : ℂ) r ×ˢ U := ⟨mem_ball_self pos, hx⟩
  have vals (i : Fin 5) : jetTrunc N (val B i) = jetTrunc N (val C i) := congrFun (same x hx) i
  have rows (i : Fin 5) : jetTrunc N (row B i) = jetTrunc N (row C i) := by
    have h := moserConormal_derivCongr spatial basic MPt U r
      (fun p => B p i) (fun p => C p i) N op pos (fun y hy => (analyticAt_pi_iff.mp (regB y hy)) i)
      (fun y hy => (analyticAt_pi_iff.mp (regC y hy)) i) (fun y hy => congrFun (same y hy) i)
      1 x hx (fun _ => v)
    simpa only [row, iteratedFDeriv_one_apply] using h
  have expand (F : ℂ × MPt → P9Pt) (hF : AnalyticOnNhd ℂ F (ball 0 r ×ˢ U)) :
      jetTrunc N (spatialContact F x v) = jetTrunc N (row F 0) +
        jetTrunc N (val F 2) * jetTrunc N (row F 1) + jetTrunc N (val F 3) * jetTrunc N (row F 4) := by
    have h (i : Fin 5) := (analyticAt_pi_iff.mp (hF _ mem)) i
    have ha (i : Fin 5) : AnalyticAt ℂ (val F i) 0 :=
      (h i).comp (f := fun e : ℂ => (e, x)) (analyticAt_id.prod analyticAt_const)
    have hd (i : Fin 5) : AnalyticAt ℂ (row F i) 0 :=
      (moserConormal_partialAnalytic (h i) v).comp (f := fun e : ℂ => (e, x)) (analyticAt_id.prod analyticAt_const)
    change jetTrunc N (fun e => row F 0 e + val F 2 e * row F 1 e + val F 3 e * row F 4 e) = _
    rw [(ringJet N _ _ ((hd 0).fun_add ((ha 2).fun_mul (hd 1))) ((ha 3).fun_mul (hd 4))).1,
      (ringJet N _ _ (hd 0) ((ha 2).fun_mul (hd 1))).1, (ringJet N _ _ (ha 2) (hd 1)).2.1,
      (ringJet N _ _ (ha 3) (hd 4)).2.1]
  rw [expand B regB, expand C regC, vals 2, vals 3, rows 0, rows 1, rows 4]

private theorem moserConormal_finiteMovingTargetRow (basic : T_5_jet_coeff_basic)
    (spatial : T_6_jet_coeff_spatial_deriv) (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (B : ℂ × MPt → P9Pt) (g : ℂ → MPt → K5Dir → ℂ)
    (U : Set MPt) (r : ℝ) (op : IsOpen U) (pos : 0 < r) (x : MPt) (hx : x ∈ U) (v : MPt) :
    let Q := fun e y => k5GraphQ (B (e, y))
    let J := fun p : ℂ × MPt => k5Jet1 (g p.1 p.2) (Q p.1 p.2)
    AnalyticOnNhd ℂ B (ball 0 r ×ˢ U) → AnalyticOnNhd ℂ J (ball 0 r ×ˢ U) →
    (∀ y ∈ U, jetTruncVec N (fun e => B (e, y)) = jetTruncVec N (fun e => J (e, y))) →
    (∀ᶠ e in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun u : MPt × K5Dir => g e u.1 u.2) (x, Q e x) ∧
      DifferentiableAt ℂ (fun u : MPt × K5Dir => k5Jet1 (g e u.1) u.2) (x, Q e x)) →
    jetTrunc N (spatialContact B x v) =
      jetTrunc N (fun e => fderiv ℂ (fun y => g e y (Q e x)) x v) := by
  intro Q J hB hJ same diff
  rw [moserConormal_spatialContactCongruence basic spatial ringJet N B J U r op pos hB hJ same x hx v]
  have eq : spatialContact J x v =ᶠ[𝓝 0] (fun e => fderiv ℂ (fun y => g e y (Q e x)) x v) := by
    filter_upwards [diff, ball_mem_nhds (0 : ℂ) pos] with e he her
    have pair := hasFDerivAt_prodMk_right (𝕜 := ℂ) e x
    have b := (hB (e, x) ⟨her, hx⟩).differentiableAt.comp x pair.differentiableAt
    have j := (hJ (e, x) ⟨her, hx⟩).differentiableAt.comp x pair.differentiableAt
    have q : DifferentiableAt ℂ (Q e) x := by
      apply differentiableAt_pi.mpr; intro i
      fin_cases i
      · exact (differentiableAt_pi.mp b) 2
      · exact (differentiableAt_pi.mp b) 4
    have tangent : (fun i => fderiv ℂ (fun y => J (e, y) i) x v) = fderiv ℂ (fun y => J (e, y)) x v := by
      funext i
      change DifferentiableAt ℂ (fun y => J (e, y)) x at j
      rw [fderiv_apply j i]
      rfl
    change k5Alpha (J (e, x)) _ = _
    rw [tangent]
    exact moserConormal_movingTargetSpatialRow (g e) (Q e) x v he.1 he.2 q
  exact moserConormal_jetTrunc_congr N eq

private theorem moserConormal_rawJetAnalytic (F : ((ℂ × MPt) × K5Dir) → ℂ)
    (v : ((ℂ × MPt) × K5Dir)) (hf : AnalyticAt ℂ F v) :
    AnalyticAt ℂ (fun p : ((ℂ × MPt) × K5Dir) => k5Jet1 (fun q => F (p.1, q)) p.2) v := by
  let g := fun (i : Fin 2) (p : ((ℂ × MPt) × K5Dir)) =>
    fderiv ℂ (fun q => F (p.1, q)) p.2 (Pi.single i 1)
  have angularPartial (i : Fin 2) : AnalyticAt ℂ (g i) v := by
    let w : ((ℂ × MPt) × K5Dir) := (0, Pi.single i 1)
    have ha := ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp (f := fderiv ℂ F) hf.fderiv
    apply ha.congr
    filter_upwards [hf.eventually_analyticAt] with p hp
    have hd := hp.differentiableAt.hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2)
    exact (congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single i 1)) hd.fderiv).symm
  have coord (i : Fin 2) : AnalyticAt ℂ (fun p : ((ℂ × MPt) × K5Dir) => p.2 i) v :=
    analyticAt_pi_iff.mp (analyticAt_snd : AnalyticAt ℂ (@Prod.snd (ℂ × MPt) K5Dir) v) i
  apply AnalyticAt.pi; intro j
  fin_cases j
  · exact hf.sub ((coord 0).mul (angularPartial 0))
  · exact angularPartial 0
  · change AnalyticAt ℂ (fun p : ((ℂ × MPt) × K5Dir) => p.2 0) v
    exact coord 0
  · exact (angularPartial 1).neg
  · change AnalyticAt ℂ (fun p : ((ℂ × MPt) × K5Dir) => p.2 1) v
    exact coord 1

private theorem moserConormal_trialConormalWeight
    (basic : T_5_jet_coeff_basic) (spatial : T_6_jet_coeff_spatial_deriv)
    (ringJet : T_6_jet_trunc_ring_hom) (movContact : T_5_moser_local_moving_contact_v1)
    {N : ℕ} (C : GenerationStage N) (stage : IsFiniteContactStage C) (i j : K5Chart)
    (logs : ∀ m < N, ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (points : ∀ z ∈ C.overlap i j, C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z)
    (q : K5Dir) (U : Set MPt) (r : ℝ) (op : IsOpen U) (pos : 0 < r)
    (x : MPt) (hx : x ∈ U) :
    let g := fun s e y b => jetLift N (C.graph s y b) e
    let S := fun z : ℂ × MPt => k5Jet1 (g i z.1 z.2) q
    let T := finitePointPolynomial C i j
    let B := fun z : ℂ × MPt => T (z.1, S z)
    let Q := fun z : ℂ × MPt => k5GraphQ (B z)
    let J := fun z : ℂ × MPt => k5Jet1 (g j z.1 z.2) (Q z)
    let A := fun u => jetTrunc N (fun e => fderiv ℂ (fun y => g i e y q) x u)
    let H := fun u => jetTrunc N (fun e => fderiv ℂ (fun y => g j e y (Q (e, x))) x u)
    let reeb := jetTrunc N (fun e => k5Alpha (B (e, x))
      (fderiv ℂ (fun y => T (e, y)) (S (e, x)) (Pi.single 0 1)))
    S (0, x) ∈ C.overlap i j → S (0, x) ∈ k5Overlap i j →
    k5Transition i j (S (0, x)) ∈ C.overlap j i →
    (∀ y ∈ U, jetTruncVec N (fun e => B (e, y)) = jetTruncVec N (fun e => J (e, y))) →
    AnalyticOnNhd ℂ S (ball 0 r ×ˢ U) → AnalyticOnNhd ℂ B (ball 0 r ×ˢ U) →
    AnalyticOnNhd ℂ J (ball 0 r ×ˢ U) →
    (∀ᶠ e in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun y => g i e y q) x ∧
      DifferentiableAt ℂ (fun z : MPt × K5Dir => g j e z.1 z.2) (x, Q (e, x)) ∧
      DifferentiableAt ℂ (fun z : MPt × K5Dir => k5Jet1 (g j e z.1) z.2) (x, Q (e, x))) →
    IsUnit reeb ∧ residue N reeb = k5Multiplier i j (S (0, x)) ∧
    (∀ v, H v = reeb * A v) := by
  intro g S T B Q J A H reeb here reg back image hS hB hJ graphs
  let Z := fun e : ℂ => S (e, x)
  let V := fun (u : MPt) (e : ℂ) => fderiv ℂ (fun y => S (e, y)) x u
  let src := fun u e => k5Alpha (Z e) (V u e)
  let dst := fun u e => k5Alpha (B (e, x)) (fderiv ℂ (fun y => T (e, y)) (Z e) (V u e))
  have ax := hS (0, x) ⟨mem_ball_self pos, hx⟩
  have line : AnalyticAt ℂ (fun e : ℂ => (e, x)) 0 := analyticAt_id.prod analyticAt_const
  have az : AnalyticAt ℂ Z 0 := ax.comp (f := fun e : ℂ => (e, x)) line
  have ds (e : ℂ) (he : e ∈ ball (0 : ℂ) r) : DifferentiableAt ℂ (fun y => S (e, y)) x :=
    ((hS (e, x) ⟨he, hx⟩).comp (f := fun y : MPt => (e, y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have av (u : MPt) : AnalyticAt ℂ (V u) 0 := by
    apply AnalyticAt.pi
    intro d
    apply ((moserConormal_partialAnalytic (analyticAt_pi_iff.mp ax d) u).comp (f := fun e : ℂ => (e, x)) line).congr
    filter_upwards [ball_mem_nhds (0 : ℂ) pos] with e he
    change fderiv ℂ (fun y => S (e, y) d) x u = fderiv ℂ (fun y => S (e, y)) x u d
    rw [fderiv_apply (ds e he)]; rfl
  have source (u : MPt) : jetTrunc N (src u) = A u := by
    apply moserConormal_jetTrunc_congr
    filter_upwards [ball_mem_nhds (0 : ℂ) pos, graphs] with e he hd
    exact moserConormal_contactGraphBaseVariation (g i e) q x (fun y => S (e, y))
      (Eventually.of_forall fun _ => rfl) (ds e he) hd.1 u
  have atT := (movContact.1 C stage).1 i j 0 (Z 0) here
  have lifted : AnalyticAt ℂ (fun e : ℂ => (e, Z e)) 0 := analyticAt_id.prod az
  have target (u : MPt) : jetTrunc N (dst u) = H u := by
    apply Eq.trans _ (moserConormal_finiteMovingTargetRow basic spatial ringJet N B (g j) U r op pos x hx u hB hJ image
      (graphs.mono fun _ h => h.2))
    apply moserConormal_jetTrunc_congr
    filter_upwards [ball_mem_nhds (0 : ℂ) pos, lifted.continuousAt.tendsto.eventually atT.eventually_analyticAt] with e he ht
    have dt := (ht.comp (f := fun y : P9Pt => (e, y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have chain := dt.hasFDerivAt.comp x (ds e he).hasFDerivAt
    have db : DifferentiableAt ℂ (fun y => B (e, y)) x := chain.differentiableAt
    apply congrArg (k5Alpha (B (e, x)))
    funext d
    rw [fderiv_apply db]
    have h := congrArg (fun L : MPt →L[ℂ] P9Pt => L u d) chain.fderiv
    exact h.symm
  have law := movContact.2.2 C stage i j (C.overlap j i) (stage.2.1 j i).1 Z az here reg back logs points
  refine ⟨law.1, law.2.1, ?_⟩
  intro v
  rw [← target v, ← source v]
  exact law.2.2 (V v) (av v)

theorem S_5_moser_native_stage_conormal_v1_v1
    (basic : T_5_jet_coeff_basic)
    (spatial : T_6_jet_coeff_spatial_deriv)
    (ringJet : T_6_jet_trunc_ring_hom)
    (movContact : T_5_moser_local_moving_contact_v1) :
    T_5_moser_native_stage_conormal_v1 := by
  intro N C stage i j logs points q x g S T B Q J A H here reg back src dst image
  let D := fun (s : K5Chart) (z : (ℂ × MPt) × K5Dir) => g s z.1.1 z.1.2 z.2
  have sHol := (moserConormal_rawJetAnalytic (D i) _ src).comp
    (f := fun z : ℂ × MPt => (z, q)) (analyticAt_id.prod analyticAt_const)
  have aT : AnalyticAt ℂ T (0, S (0, x)) := (movContact.1 C stage).1 i j 0 _ here
  have bHol : AnalyticAt ℂ B (0, x) :=
    AnalyticAt.comp (g := T) (f := fun z : ℂ × MPt => (z.1, S z)) aT (analyticAt_fst.prod sHol)
  have aQ : AnalyticAt ℂ Q (0, x) := by
    apply AnalyticAt.pi
    intro l
    fin_cases l
    · exact analyticAt_pi_iff.mp bHol 2
    · exact analyticAt_pi_iff.mp bHol 4
  have yHol := moserConormal_rawJetAnalytic (D j) _ dst
  have jHol : AnalyticAt ℂ J (0, x) := yHol.comp (f := fun z : ℂ × MPt => (z, Q z)) (analyticAt_id.prod aQ)
  have germ : ∀ᶠ z : ℂ × MPt in 𝓝 (0, x), AnalyticAt ℂ S z ∧ AnalyticAt ℂ B z ∧ AnalyticAt ℂ J z :=
    sHol.eventually_analyticAt.and (bHol.eventually_analyticAt.and jHol.eventually_analyticAt)
  obtain ⟨r, pos, small⟩ := Metric.mem_nhds_iff.mp germ
  obtain ⟨d, dp, stored⟩ := Metric.mem_nhds_iff.mp image
  let U := ball x (min r d)
  have hx : x ∈ U := mem_ball_self (lt_min pos dp)
  have pair : ball (0 : ℂ) r ×ˢ U ⊆ ball ((0 : ℂ), x) r := by
    intro z hz
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hz.1) (lt_of_lt_of_le (mem_ball.mp hz.2) (min_le_left _ _))
  have h := moserConormal_trialConormalWeight basic spatial ringJet movContact
    C stage i j logs points q U r isOpen_ball pos x hx here reg back
    (fun y hy => stored ((ball_subset_ball (min_le_right _ _)) hy))
    (fun z hz => (small (pair hz)).1) (fun z hz => (small (pair hz)).2.1) (fun z hz => (small (pair hz)).2.2) (by
      have line : AnalyticAt ℂ (fun e : ℂ => (e, x)) 0 := analyticAt_id.prod analyticAt_const
      have st : AnalyticAt ℂ (fun e : ℂ => ((e, x), q)) 0 := line.prod analyticAt_const
      have tt : AnalyticAt ℂ (fun e : ℂ => ((e, x), Q (e, x))) 0 := line.prod (aQ.comp (f := fun e : ℂ => (e, x)) line)
      filter_upwards [st.continuousAt.tendsto.eventually src.eventually_analyticAt,
        tt.continuousAt.tendsto.eventually dst.eventually_analyticAt,
        tt.continuousAt.tendsto.eventually yHol.eventually_analyticAt] with e hs hd hj
      have vary : AnalyticAt ℂ (fun z : MPt × K5Dir => ((e, z.1), z.2)) (x, Q (e, x)) :=
        (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
      exact ⟨(hs.comp (f := fun y : MPt => ((e, y), q)) ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)).differentiableAt,
        (AnalyticAt.comp (g := D j) (f := fun z : MPt × K5Dir => ((e, z.1), z.2)) hd vary).differentiableAt,
        (AnalyticAt.comp (g := fun z : (ℂ × MPt) × K5Dir => k5Jet1 (fun b => D j (z.1, b)) z.2)
          (f := fun z : MPt × K5Dir => ((e, z.1), z.2)) hj vary).differentiableAt⟩)
  exact ⟨_, h.1, h.2.1, h.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
