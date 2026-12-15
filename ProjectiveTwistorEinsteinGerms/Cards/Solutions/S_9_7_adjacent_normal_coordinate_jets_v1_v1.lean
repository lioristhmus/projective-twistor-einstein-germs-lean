module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_normal_coordinate_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_marked_flat_killing_zero_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_top_order_flat_pullback_linearization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_normal_metric_composition_jet_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_partial_fderiv_apply
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMapRigidity
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalMetricPairCalculus

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open ActualNonlinearMetricPullback ActualMetricCovariantSlotCommutator ActualIsometryGeodesicLaw
open scoped Topology BigOperators

private theorem markedFlatNormalIdentity
    (χ : MPt → MPt)
    (hχ : AnalyticAt ℂ χ 0) (hMark : χ 0 = 0)
    (hDer : fderiv ℂ χ 0 = ContinuousLinearMap.id ℂ MPt)
    (hPull : pullback χ (fun _ => FixedTangent.metric) =ᶠ[𝓝 (0 : MPt)]
      (fun _ => FixedTangent.metric)) :
    χ =ᶠ[𝓝 (0 : MPt)] id := by
  let η : MetricField := fun _ => FixedTangent.metric
  have hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0 :=
    hDer ▸ hχ.differentiableAt.hasFDerivAt
  have hDet : (η 0).det ≠ 0 := by
    have h := congrArg Matrix.det metric_mul_self
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact fun h0 => by
      change FixedTangent.metric.det = 0 at h0
      rw [h0, zero_mul] at h
      exact zero_ne_one h
  have hLC (x : MPt) (a b c : Index) :
      connection η (ordinaryMetricInverse η) x a b c = 0 := by
    simp [η, connection, metricFirst, CoordinateCurvature.lowerConnection, coordPartial,
      Matrix.mulVec, dotProduct]
  have hRad : ∀ᶠ x in 𝓝 (0 : MPt), connectionAcceleration η x x = 0 :=
    Filter.Eventually.of_forall fun x => by ext c; simp [connectionAcceleration, hLC]
  exact ActualNormalMapRigidity.normal_map_identity χ η η hχ hMark hD (fun _ _ => analyticAt_const)
    (fun _ _ => analyticAt_const) hDet hDet (Filter.Eventually.of_forall fun _ => metric_symmetric)
    (hLC 0) (hLC 0) hRad hRad hPull.symm

private theorem sourceDerivativeCoordinate (f : MPt → MPt) (x v : MPt) (a : Index)
    (hf : DifferentiableAt ℂ f x) :
    fderiv ℂ (fun y => f y a) x v = fderiv ℂ f x v a := by
  have hproj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp x
      hf.hasFDerivAt
  exact congrArg (fun D : MPt →L[ℂ] ℂ => D v) hproj.fderiv

private theorem sourcePair (M : Matrix Index Index ℂ) (u v : MPt) :
    OriginalMetricPairCalculus.constantPair M u v = dotProduct u (M.mulVec v) := by
  rw [OriginalMetricPairCalculus.constantPair_apply]
  simp only [MetricFrameOperations.pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem sourceBasisSum (u : MPt) : (∑ a : Index, u a • (Pi.single a 1 : MPt)) = u := by
  ext a
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem sourceKillingOfBasis (D : MPt →L[ℂ] MPt)
    (h : ∀ a b : Index,
      dotProduct (D (Pi.single a 1)) (FixedTangent.metric.mulVec (Pi.single b 1)) +
        dotProduct (Pi.single a 1) (FixedTangent.metric.mulVec (D (Pi.single b 1))) = 0) :
    let B := OriginalMetricPairCalculus.constantPair FixedTangent.metric
    ∀ u v, B (D u) v + B u (D v) = 0 := by
  intro B u v
  have hBasis (a b : Index) :
      B (D (Pi.single a 1)) (Pi.single b 1) + B (Pi.single a 1) (D (Pi.single b 1)) = 0 :=
    by simpa only [B, sourcePair] using h a b
  have hOne (a : Index) : B (D (Pi.single a 1)) v + B (Pi.single a 1) (D v) = 0 := by
    rw [← sourceBasisSum v, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ => by
      simp only [map_smul, smul_eq_mul, ← mul_add, hBasis, mul_zero]
  rw [← sourceBasisSum u, map_sum, map_sum, map_sum]
  simp only [sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ => by
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_add, hOne, mul_zero]

theorem S_9_7_adjacent_normal_coordinate_jets_v1_v1
    (hKilling : T_9_7_marked_flat_killing_zero_v1)
    (hLinear : T_9_7_top_order_flat_pullback_linearization_v1)
    (hCompose : T_9_7_flat_normal_metric_composition_jet_v1)
    (hPartial : T_6_3_partial_fderiv_apply)
    (hCommute : T_6_amp_coeff_spatial_deriv)
    (hCoeff : T_6_jet_coeff_trunc_formula)
    (hRes : T_6_jet_trunc_residue)
    (hTrunc : T_6_jet_trunc_truncate)
    (hCal : T_5_ft14_step_jet_calculus_v1)
    (hLift : T_5_jet_lift)
    (hBasic : T_5_jet_coeff_basic) : T_9_7_adjacent_normal_coordinate_jets_v1 := by
  intro N P Λ C C' D D' R R' L L' A A' r U V χ χ' hr hRadius hRadius' hT hT'
    hAn hAn' hg hFlat hMetrics
  have hMarkData {n : ℕ} {Cₙ : GenerationStage n} {Dₙ : GenerationDomains} {Rₙ : SourceStageReadout}
      {Lₙ : FiniteSourceMetricLift} {Aₙ : FinitePhysicalRayFlow}
      (ht : IsFinitePhysicalRayTransport P Λ Cₙ Dₙ Lₙ Aₙ Rₙ) :
      (∀ c : Index, jetTrunc n (fun ε => Lₙ.toNormal ε 0 c) = 0) ∧
      ∀ v : MPt, ∀ c : Index,
        jetTrunc n (fun ε => fderiv ℂ (Lₙ.toNormal ε) 0 v c) =
          algebraMap ℂ _ (v c) := by
    obtain ⟨_, _, _, _, _, _, _, _, hv, hd⟩ := ht.2.1
    exact ⟨fun c => (hv c).2, fun v c => (hd v c).2⟩
  have hZeroMap {n : ℕ} {Cₙ : GenerationStage n} {Dₙ : GenerationDomains} {Rₙ : SourceStageReadout}
      {Lₙ : FiniteSourceMetricLift} {Aₙ : FinitePhysicalRayFlow}
      (ht : IsFinitePhysicalRayTransport P Λ Cₙ Dₙ Lₙ Aₙ Rₙ)
      (hD : r ≤ Dₙ.pointRadius)
      (ha : AnalyticOnNhd ℂ (fun w : ℂ × MPt => Lₙ.toNormal w.1 w.2) V)
      (hη : ∀ x ∈ U, Lₙ.rawMetric 0 x = FixedTangent.metric ∧
        Lₙ.metric 0 x = FixedTangent.metric) :
      Lₙ.toNormal 0 =ᶠ[𝓝 (0 : MPt)] id := by
    have hOrigin : (0 : MPt) ∈ U := mem_ball_self hr
    have ha₀ : AnalyticAt ℂ (Lₙ.toNormal 0) 0 :=
      (ha (0, 0) ⟨mem_ball_self hr, hOrigin⟩).comp (f := fun x : MPt => ((0 : ℂ), x))
        (analyticAt_const.prod analyticAt_id)
    obtain ⟨hv, hd⟩ := hMarkData ht
    have hMark : Lₙ.toNormal 0 0 = 0 := by
      ext c
      change Lₙ.toNormal 0 0 c = 0
      simpa only [hRes n, map_zero] using congrArg (residue n) (hv c)
    have hD₀ : fderiv ℂ (Lₙ.toNormal 0) 0 = ContinuousLinearMap.id ℂ MPt := by
      apply ContinuousLinearMap.ext
      intro v
      funext c
      have h := congrArg (residue n) (hd v c)
      change fderiv ℂ (Lₙ.toNormal 0) 0 v c = v c
      rw [hRes n, (residue n).commutes] at h
      exact h
    have hX : Tendsto (Lₙ.toNormal 0) (𝓝 0) (𝓝 (0 : MPt)) := by
      simpa only [hMark] using ha₀.continuousAt.tendsto
    refine markedFlatNormalIdentity _ ha₀ hMark hD₀ ?_
    filter_upwards [isOpen_ball.mem_nhds hOrigin,
      hX.eventually (isOpen_ball.mem_nhds hOrigin)] with x hx hxχ
    ext b c
    have hPull := congrArg (residue n) (ht.2.2.1 x (ball_subset_ball hD hx) b c)
    rw [hRes n, hRes n] at hPull
    change (pullback (Lₙ.toNormal 0) (fun _ => FixedTangent.metric) x) b c = _
    simpa only [pullback, (hη x hx).1, (hη (Lₙ.toNormal 0 x) hxχ).2] using hPull.symm
  have hFlatχ := hZeroMap hT hRadius hAn
    (fun x hx => ⟨(hFlat x hx).1, (hFlat x hx).2.2.1⟩)
  have hFlatχ' := hZeroMap hT' hRadius' hAn'
    (fun x hx => ⟨(hFlat x hx).2.1, (hFlat x hx).2.2.2⟩)
  obtain ⟨ρ, hρ, hBox⟩ := Metric.eventually_nhds_iff_ball.mp (hFlatχ.and hFlatχ')
  let s := min ρ r
  let B := OriginalMetricPairCalculus.constantPair FixedTangent.metric
  let Uₛ := ball (0 : MPt) s
  have hs : 0 < s := lt_min hρ hr
  have hSmall : Uₛ ⊆ U := ball_subset_ball (min_le_right _ _)
  have hId (x : MPt) (hx : x ∈ Uₛ) : χ (0,x) = x ∧ χ' (0,x) = x :=
    hBox x (ball_subset_ball (min_le_left _ _) hx)
  have hOrigin : (0 : MPt) ∈ Uₛ := mem_ball_self hs
  have reduce {n m : ℕ} (hnm : n ≤ m) {f g : ℂ → ℂ}
      (h : jetTrunc m f = jetTrunc m g) : jetTrunc n f = jetTrunc n g :=
    ((hTrunc n m hnm f).symm.trans (congrArg (truncate hnm) h)).trans (hTrunc n m hnm g)
  have coeffRead (n : ℕ) (f : ℂ → ℂ) (j : ℕ) (hj : j ≤ n) :
      jetCoeff n (jetTrunc n f) j = ampTaylorCoeff f j :=
    (hCoeff n f j).trans (ite_eq_left hj)
  have coeffEq {n j : ℕ} {f g : ℂ → ℂ}
      (hj : j ≤ n) (hh : jetTrunc n f = jetTrunc n g) : ampTaylorCoeff f j = ampTaylorCoeff g j :=
    (coeffRead n f j hj).symm.trans ((congrArg (fun a => jetCoeff n a j) hh).trans (coeffRead n g j hj))
  have topDifference {m : ℕ} {f g : ℂ → ℂ} (h : jetTrunc m g = jetTrunc m f) :
      jetTrunc (m + 1) g = jetTrunc (m + 1) f +
        (ampTaylorCoeff g (m + 1) - ampTaylorCoeff f (m + 1)) • highestGenerator m := by
    obtain ⟨u, hu, _⟩ := ((hLift m).2.2.2.2.1 _ _).mp (hTrunc m (m + 1) (Nat.le_succ m) f)
    obtain ⟨v, hv, _⟩ := ((hLift m).2.2.2.2.1 _ _).mp
      ((hTrunc m (m + 1) (Nat.le_succ m) g).trans h)
    have hHi : jetCoeff (m + 1) (highestGenerator m) (m + 1) = 1 := by
      rw [highestGenerator, (hBasic (m + 1)).2.2.2.2.1 _ _ le_rfl, ite_eq_left rfl]
    have hCoeffLift : jetCoeff (m + 1) (jetCoeffLift m (jetTrunc m f)) (m + 1) = 0 := by
      rw [(hLift m).2.1, (hBasic m).2.2.1 _ _ (Nat.lt_succ_self m)]
    have hHighest (p : ℂ) :
        jetCoeff (m + 1) (jetCoeffLift m (jetTrunc m f) + p • highestGenerator m) (m + 1) = p := by
      rw [(hBasic (m + 1)).1, (hBasic (m + 1)).2.1, hHi, hCoeffLift, zero_add, mul_one]
    have hFu := (coeffRead (m + 1) f (m + 1) le_rfl).symm.trans
      ((congrArg (fun J => jetCoeff (m + 1) J (m + 1)) hu).trans (hHighest u))
    have hGv := (coeffRead (m + 1) g (m + 1) le_rfl).symm.trans
      ((congrArg (fun J => jetCoeff (m + 1) J (m + 1)) hv).trans (hHighest v))
    rw [hu, hv, hFu, hGv, add_assoc, ← add_smul]
    congr 1
    ring
  have hχA (Φ : ℂ × MPt → MPt) (ha : AnalyticOnNhd ℂ Φ V)
      (x : MPt) (hx : x ∈ Uₛ) : AnalyticAt ℂ (fun ε => Φ (ε,x)) 0 :=
    (ha (0,x) ⟨mem_ball_self hr, hSmall hx⟩).comp (f := fun ε : ℂ => (ε,x))
      (analyticAt_id.prod analyticAt_const)
  have hχEntry (Φ : ℂ × MPt → MPt) (ha : AnalyticOnNhd ℂ Φ V) (c : Index) :
      AnalyticOnNhd ℂ (fun w => Φ w c) (ball (0 : ℂ) r ×ˢ Uₛ) := by
    intro w hw
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _).comp
      (ha w ⟨hw.1, hSmall hw.2⟩)
  let tangent := fun (Φ : ℂ × MPt → MPt) (ε : ℂ) (x v : MPt) (c : Index) =>
    fderiv ℂ (fun y => Φ (ε,y)) x v c
  have hTangA (Φ : ℂ × MPt → MPt) (ha : AnalyticOnNhd ℂ Φ V)
      (x : MPt) (hx : x ∈ Uₛ) (v : MPt) (c : Index) :
      AnalyticAt ℂ (fun ε => tangent Φ ε x v c) 0 := by
    have hf := ha (0,x) ⟨mem_ball_self hr, hSmall hx⟩
    have hD : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ Φ p (0,v) c) (0,x) :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).comp
        (ContinuousLinearMap.apply ℂ MPt ((0 : ℂ), v))).analyticAt _).comp hf.fderiv
    have hPath : AnalyticAt ℂ (fun ε : ℂ => (ε,x)) 0 := analyticAt_id.prod analyticAt_const
    refine ((hD.comp (f := fun ε : ℂ => (ε,x)) hPath).congr ?_)
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
    exact (congrFun (hPartial Φ ε x (ha (ε,x) ⟨hε, hSmall hx⟩).differentiableAt v) c).symm
  have hTangC (Φ : ℂ × MPt → MPt) (ha : AnalyticOnNhd ℂ Φ V)
      (x : MPt) (hx : x ∈ Uₛ) (v : MPt) (c : Index) (j : ℕ) :
      ampTaylorCoeff (fun ε => tangent Φ ε x v c) j =
        fderiv ℂ (fun y => ampTaylorCoeff (fun ε => Φ (ε,y) c) j) x v := by
    have h := (hCommute MPt Uₛ r (fun w => Φ w c) isOpen_ball hr (hχEntry Φ ha c)).2
      j 1 x hx (fun _ => v)
    simp only [iteratedFDeriv_one_apply] at h
    rw [h]
    have he : (fun ε => tangent Φ ε x v c) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => fderiv ℂ (fun y => Φ (ε,y) c) x v := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
      exact (sourceDerivativeCoordinate (fun y => Φ (ε,y)) x
        v c ((ha (ε,x) ⟨hε, hSmall hx⟩).differentiableAt.comp x
          ((differentiableAt_const ε).prodMk differentiableAt_id))).symm
    simp only [ampTaylorCoeff, he.iteratedDeriv_eq]
  have hBsym (u v : MPt) : B u v = B v u := by
    simp only [B, sourcePair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [metric_symmetric a b]
      ring
  have hBnon (u : MPt) (hu : ∀ v : MPt, B u v = 0) : u = 0 := by
    have h : FixedTangent.metric.mulVec u = 0 := by
      ext c
      have hon := hu (Pi.single c 1)
      rw [hBsym u (Pi.single c 1)] at hon
      change OriginalMetricPairCalculus.constantPair FixedTangent.metric (Pi.single c 1) u = 0 at hon
      rw [sourcePair] at hon
      simpa [dotProduct, Pi.single_apply] using hon
    have h' := congrArg (FixedTangent.metric.mulVec) h
    simpa [Matrix.mulVec_mulVec, metric_mul_self] using h'
  have hPullDot (Φ : ℂ × MPt → MPt) (G : ℂ → MetricField) (m : ℕ) (x : MPt) (a b : Index)
      (hJ : ∀ c d : Index, AnalyticAt ℂ (fun ε => tangent Φ ε x (Pi.single d 1) c) 0)
      (hG : ∀ c d : Index, AnalyticAt ℂ (fun ε => G ε (Φ (ε,x)) c d) 0) :
      jetTrunc m (fun ε => pullback (fun y => Φ (ε,y)) (G ε) x a b) =
        dotProduct (fun c => jetTrunc m (fun ε => tangent Φ ε x (Pi.single a 1) c))
          (Matrix.mulVec (Matrix.of (fun c d : Index => jetTrunc m (fun ε => G ε (Φ (ε,x)) c d)))
            (fun d => jetTrunc m (fun ε => tangent Φ ε x (Pi.single b 1) d))) := by
    obtain ⟨_, _, _, _, _, _, hMul, _, _, hSum, _⟩ := hCal.1
    let J := fun ε c d => tangent Φ ε x (Pi.single d 1) c
    let Gₘ := fun ε c d => G ε (Φ (ε,x)) c d
    have hInner (d : Index) : AnalyticAt ℂ (fun ε => ∑ c : Index, J ε c a * Gₘ ε c d) 0 :=
      Finset.analyticAt_fun_sum _ fun c _ => (hJ c a).fun_mul (hG c d)
    change jetTrunc m (fun ε => ∑ d : Index, (∑ c : Index, J ε c a * Gₘ ε c d) * J ε d b) = _
    rw [hSum m Finset.univ _ (fun d _ => (hInner d).fun_mul (hJ d b))]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hMul m (hInner d) (hJ d b), hSum m Finset.univ _ (fun c _ => (hJ c a).fun_mul (hG c d)),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by
      rw [hMul m (hJ c a) (hG c d)]
      ring
  have hAll (n : ℕ) (hn : n ≤ N) : ∀ x ∈ Uₛ,
      jetTruncVec n (fun ε => χ (ε,x)) = jetTruncVec n (fun ε => χ' (ε,x)) := by
    induction n with
    | zero =>
      intro x hx
      funext c
      change jetTrunc 0 (fun ε => χ (ε,x) c) = jetTrunc 0 (fun ε => χ' (ε,x) c)
      apply (hBasic 0).2.2.2.2.2
      intro j hj
      have h0 : j = 0 := Nat.le_zero.mp hj
      subst j
      change jetCoeff 0 (jetTrunc 0 (fun ε => χ (ε,x) c)) 0 =
        jetCoeff 0 (jetTrunc 0 (fun ε => χ' (ε,x) c)) 0
      rw [coeffRead 0 _ 0 le_rfl, coeffRead 0 _ 0 le_rfl]
      simp [ampTaylorCoeff, (hId x hx).1, (hId x hx).2]
    | succ m ih =>
      have hLow := ih (Nat.le_of_succ_le hn)
      have hn' := hn.trans (Nat.le_succ N)
      let W := fun x c => ampTaylorCoeff (fun ε => χ' (ε,x) c) (m + 1) -
        ampTaylorCoeff (fun ε => χ (ε,x) c) (m + 1)
      let W₁ := fun x c => ampTaylorCoeff (fun ε => χ (ε,x) c) (m + 1)
      let W₂ := fun x c => ampTaylorCoeff (fun ε => χ' (ε,x) c) (m + 1)
      have hW₁ (x : MPt) (hx : x ∈ Uₛ) : AnalyticAt ℂ W₁ x :=
        AnalyticAt.pi fun c => (hCommute _ _ r _ isOpen_ball hr (hχEntry χ hAn c)).1 (m+1) x hx
      have hW₂ (x : MPt) (hx : x ∈ Uₛ) : AnalyticAt ℂ W₂ x :=
        AnalyticAt.pi fun c => (hCommute _ _ r _ isOpen_ball hr (hχEntry χ' hAn' c)).1 (m+1) x hx
      have hW (x : MPt) (hx : x ∈ Uₛ) : AnalyticAt ℂ W x := (hW₂ x hx).fun_sub (hW₁ x hx)
      have hWTang (x : MPt) (hx : x ∈ Uₛ) (v : MPt) (c : Index) :
          ampTaylorCoeff (fun ε => tangent χ' ε x v c) (m + 1) -
            ampTaylorCoeff (fun ε => tangent χ ε x v c) (m + 1) = fderiv ℂ W x v c := by
        rw [hTangC χ' hAn' x hx v c, hTangC χ hAn x hx v c,
          sourceDerivativeCoordinate W₂ x v c (hW₂ x hx).differentiableAt,
          sourceDerivativeCoordinate W₁ x v c (hW₁ x hx).differentiableAt]
        have he : W = fun y => W₂ y - W₁ y := rfl
        rw [he, fderiv_fun_sub (hW₂ x hx).differentiableAt (hW₁ x hx).differentiableAt]
        rfl
      have hTLow (x : MPt) (hx : x ∈ Uₛ) (v : MPt) (c : Index) :
          jetTrunc m (fun ε => tangent χ' ε x v c) = jetTrunc m (fun ε => tangent χ ε x v c) := by
        apply (hBasic m).2.2.2.2.2
        intro j hj
        rw [coeffRead m _ j hj, coeffRead m _ j hj, hTangC χ' hAn' x hx v c, hTangC χ hAn x hx v c]
        have he : (fun y => ampTaylorCoeff (fun ε => χ' (ε,y) c) j) =ᶠ[𝓝 x]
            fun y => ampTaylorCoeff (fun ε => χ (ε,y) c) j := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          exact coeffEq hj (congrFun (hLow y hy) c).symm
        rw [he.fderiv_eq (𝕜 := ℂ)]
      have hW₀ : W 0 = 0 := by
        ext c
        have hv := (hMarkData hT).1 c
        have hv' := (hMarkData hT').1 c
        rw [← hCal.1.2.2.2.1 N] at hv
        rw [← hCal.1.2.2.2.1 (N + 1)] at hv'
        have he := (reduce hn' hv').trans (reduce hn hv).symm
        change ampTaylorCoeff (fun ε => χ' (ε,0) c) (m + 1) -
          ampTaylorCoeff (fun ε => χ (ε,0) c) (m + 1) = 0
        exact sub_eq_zero.mpr (coeffEq le_rfl he)
      have hDW₀ : fderiv ℂ W 0 = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        funext c
        have hSmallD := (hMarkData hT).2 v c
        have hLargeD := (hMarkData hT').2 v c
        have hConst := hCal.1.2.2.1
        rw [← hConst N] at hSmallD
        rw [← hConst (N + 1)] at hLargeD
        have he := (reduce hn' hLargeD).trans (reduce hn hSmallD).symm
        change fderiv ℂ W 0 v c = 0
        exact (hWTang 0 hOrigin v c).symm.trans (sub_eq_zero.mpr (coeffEq le_rfl he))
      have hLocalKilling (x : MPt) (hx : x ∈ Uₛ) :
          ∀ u v, B (fderiv ℂ W x u) v + B u (fderiv ℂ W x v) = 0 := by
        apply sourceKillingOfBasis (fderiv ℂ W x)
        intro a b
        let u : MPt := Pi.single a 1
        let v : MPt := Pi.single b 1
        let J := fun w c => jetTrunc (m + 1) (fun ε => tangent χ ε x w c)
        let J' := fun w c => jetTrunc (m + 1) (fun ε => tangent χ' ε x w c)
        let M : Matrix Index Index (JetAlgebra (m + 1)) := fun c d =>
          jetTrunc (m + 1) (fun ε => L.metric ε (χ (ε,x)) c d)
        let M' : Matrix Index Index (JetAlgebra (m + 1)) := fun c d =>
          jetTrunc (m + 1) (fun ε => L'.metric ε (χ' (ε,x)) c d)
        have hM : M = M' := by
          ext c d
          have hFlatG : ∀ᶠ y in 𝓝 x, L.metric 0 y c d = L.metric 0 x c d := by
            filter_upwards [isOpen_ball.mem_nhds (hSmall hx)] with y hy
            rw [(hFlat y hy).2.2.1, (hFlat x (hSmall hx)).2.2.1]
          have hSameG : ∀ᶠ y in 𝓝 x,
              jetTrunc (m + 1) (fun ε => L.metric ε y c d) =
                jetTrunc (m + 1) (fun ε => L'.metric ε y c d) := by
            filter_upwards [isOpen_ball.mem_nhds (hSmall hx)] with y hy
            exact reduce hn (hMetrics y hy c d).2
          exact hCompose Index m (fun w => L.metric w.1 w.2 c d) (fun w => L'.metric w.1 w.2 c d)
            (fun ε => χ (ε,x)) (fun ε => χ' (ε,x)) (hχA χ hAn x hx) (hχA χ' hAn' x hx)
            (by rw [(hId x hx).1]; exact (hg c d).1 (0,x) ⟨mem_ball_self hr, hSmall hx⟩)
            (by rw [(hId x hx).1]; exact (hg c d).2 (0,x) ⟨mem_ball_self hr, hSmall hx⟩)
            (by rwa [(hId x hx).1]) (by rwa [(hId x hx).1]) (hLow x hx)
        have hM₀ (c d : Index) : residue (m + 1) (M c d) = FixedTangent.metric c d := by
          change residue (m + 1) (jetTrunc (m + 1) (fun ε => L.metric ε (χ (ε,x)) c d)) = _
          rw [hRes (m + 1), (hId x hx).1, (hFlat x (hSmall hx)).2.2.1]
        have hJ₀ (Φ : ℂ × MPt → MPt) (hΦ : ∀ y ∈ Uₛ, Φ (0,y) = y) (w : MPt) (c : Index) :
            residue (m + 1) (jetTrunc (m + 1) (fun ε => tangent Φ ε x w c)) = w c := by
          have he : (fun y => Φ (0,y)) =ᶠ[𝓝 x] id := by
            filter_upwards [isOpen_ball.mem_nhds hx] with y hy
            exact hΦ y hy
          rw [hRes (m + 1)]
          change fderiv ℂ (fun y => Φ (0,y)) x w c = _
          rw [he.fderiv_eq (𝕜 := ℂ), (hasFDerivAt_id x).fderiv]
          rfl
        have hShift (w : MPt) (c : Index) : J' w c = J w c + fderiv ℂ W x w c • highestGenerator m := by
          rw [← hWTang x hx w c]
          exact topDifference (hTLow x hx w c)
        have hA (Φ : ℂ × MPt → MPt) (G : ℂ → MetricField)
            (hΦ : AnalyticOnNhd ℂ Φ V) (h0 : Φ (0,x) = x)
            (hG : ∀ c d : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => G w.1 w.2 c d) V)
            (c d : Index) : AnalyticAt ℂ (fun ε => G ε (Φ (ε,x)) c d) 0 := by
          let e := fun ε : ℂ => (ε, Φ (ε,x))
          have he : AnalyticAt ℂ e 0 := analyticAt_id.prod (hχA Φ hΦ x hx)
          have hf : AnalyticAt ℂ (fun w : ℂ × MPt => G w.1 w.2 c d) (e 0) := by
            apply hG c d (e 0)
            refine ⟨mem_ball_self hr, ?_⟩
            change Φ (0,x) ∈ U
            rw [h0]
            exact hSmall hx
          exact hf.comp he
        have hLeft := hPullDot χ L.metric (m + 1) x a b (fun c d => hTangA χ hAn x hx _ c)
          (hA χ L.metric hAn (hId x hx).1 (fun c d => (hg c d).1))
        have hRight := hPullDot χ' L'.metric (m + 1) x a b (fun c d => hTangA χ' hAn' x hx _ c)
          (hA χ' L'.metric hAn' (hId x hx).2 (fun c d => (hg c d).2))
        have hAgreement := (reduce hn (hT.2.2.1 x (ball_subset_ball hRadius (hSmall hx)) a b)).symm.trans
          ((reduce hn (hMetrics x (hSmall hx) a b).1).trans
            (reduce hn' (hT'.2.2.1 x (ball_subset_ball hRadius' (hSmall hx)) a b)))
        have hEq : dotProduct (J' u) (M.mulVec (J' v)) = dotProduct (J u) (M.mulVec (J v)) := by
          change _ = dotProduct (J u) (M.mulVec (J v)) at hLeft
          change _ = dotProduct (J' u) (M'.mulVec (J' v)) at hRight
          rw [← hM] at hRight
          exact hRight.symm.trans (hAgreement.symm.trans hLeft)
        exact hLinear Index m M FixedTangent.metric (J u) (J' u) (J v) (J' v) u v
          (fderiv ℂ W x u) (fderiv ℂ W x v) hM₀
          (hJ₀ χ (fun y hy => (hId y hy).1) u) (hJ₀ χ' (fun y hy => (hId y hy).2) v)
          (hShift u) (hShift v) hEq
      have hWZero := hKilling MPt B W s hs hBsym hBnon (fun x hx => (hW x hx).differentiableAt)
        hLocalKilling hW₀ hDW₀
      intro x hx
      funext c
      have hTop := topDifference (congrFun (hLow x hx) c).symm
      have hZero : W x c = 0 := congrFun (hWZero x hx) c
      change ampTaylorCoeff (fun ε => χ' (ε,x) c) (m + 1) -
        ampTaylorCoeff (fun ε => χ (ε,x) c) (m + 1) = 0 at hZero
      rw [hZero, zero_smul, add_zero] at hTop
      exact hTop.symm
  exact ⟨s, hs, min_le_right _ _, fun x hx => ⟨(hId x hx).1, (hId x hx).2, hAll N le_rfl x hx⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
