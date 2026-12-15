module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_local_marked_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_designated_path_naturality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

open ActualNonlinearMetricPullback

private theorem gr_hasFDerivAt_jacobian (F : Point → Point) (x : Point)
    (hF : DifferentiableAt ℂ F x) :
    HasFDerivAt F (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap
      x := by
  have hclm : (Matrix.toLin' (ActualNonlinearMetricPullback.jacobian F x)).toContinuousLinearMap =
      fderiv ℂ F x := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap).mulVec v = fderiv ℂ F x v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
  rw [hclm]
  exact hF.hasFDerivAt

private theorem conjugateJet {ι κ : Type} {h : CalibratedAffineHom ι κ} {x y : MPt}
    (e f : MPt ≃L[ℂ] MPt)
    {J L V : Matrix Index Index ℂ}
    (he : (e : MPt →L[ℂ] MPt) = (Matrix.toLin' J).toContinuousLinearMap)
    (hf : (f : MPt →L[ℂ] MPt) = (Matrix.toLin' L).toContinuousLinearMap)
    (ha : AnalyticAt ℂ h.base x) (hj : jacobian h.base x * J = L * V) :
    AnalyticAt ℂ (thm912MarkedHomV1 x y e f h).base 0 ∧
    HasFDerivAt (thm912MarkedHomV1 x y e f h).base (Matrix.toLin' V).toContinuousLinearMap 0 := by
  let P := thm912MarkInV1 x e
  let W := thm912MarkOutV1 y f
  have h0 : P 0 = x := by simp [P, thm912MarkInV1]
  have hP : AnalyticAt ℂ P 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hW : AnalyticAt ℂ W (h.base (P 0)) :=
    (f.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hp : HasFDerivAt P e.toContinuousLinearMap 0 := e.toContinuousLinearMap.hasFDerivAt.const_add x
  have hd : HasFDerivAt h.base (Matrix.toLin' (jacobian h.base x)).toContinuousLinearMap (P 0) := by
    rw [h0]
    exact gr_hasFDerivAt_jacobian _ _ ha.differentiableAt
  have hjet := f.symm.toContinuousLinearMap.hasFDerivAt.comp 0 ((hd.comp 0 hp).sub_const y)
  have heq : f.symm.toContinuousLinearMap.comp
      ((Matrix.toLin' (jacobian h.base x)).toContinuousLinearMap.comp e.toContinuousLinearMap) =
      (Matrix.toLin' V).toContinuousLinearMap := by
    ext v : 1
    apply f.injective
    change f (f.symm ((jacobian h.base x).mulVec (e v))) = f (V.mulVec v)
    rw [f.apply_symm_apply]
    have hv : e v = J.mulVec v := DFunLike.congr_fun he v
    have hw : f (V.mulVec v) = L.mulVec (V.mulVec v) := DFunLike.congr_fun hf _
    rw [hv, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hj]
  rw [heq] at hjet
  have hx : AnalyticAt ℂ h.base (P 0) := by rw [h0]; exact ha
  have hxa : AnalyticAt ℂ (h.base ∘ P) 0 := hx.comp hP
  exact ⟨hW.comp (f := h.base ∘ P) hxa, hjet⟩

private theorem frameRead (e : MPt ≃L[ℂ] MPt) :
    (e : MPt →L[ℂ] MPt) =
    (Matrix.toLin' (LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap)).toContinuousLinearMap := by
  ext v : 1
  exact (LinearMap.toMatrix'_mulVec (e : MPt →L[ℂ] MPt).toLinearMap v).symm

private theorem recenterEdge : ∀ {ι κ : Type} (O : IndependentOperatorTuple ι) (Q : IndependentOperatorTuple κ)
      (x y : MPt) (e f : MPt ≃L[ℂ] MPt) (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    Thm912LocalStepV1 O Q x y e f h A →
    let P := thm912MarkInV1 x e
    let R := thm912MarkInV1 y f
    let l := thm912MarkedHomV1 x y e f h
    let C := opToCalibratedAffine (h4ReindexPointV1 O P)
    let D := opToCalibratedAffine (h4ReindexPointV1 Q R)
    l.base 0 = 0 ∧ (∀ z, R (l.base z) = h.base (P z)) ∧
    HasFDerivAt l.base (Matrix.toLin' (FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
    ∀ (Λ : ℂ) (g hN : MetricField) (r : ℝ) (E : Point → Matrix Index Index ℂ)
      (φ ψ : Point → Point), IsCanonicalNormalChartOf Λ g hN r E φ ψ →
      IsCalibratedAffinePhysicalArrow C D r E φ ψ l A := by
  intro ι κ O Q x y e f h A hs P R l C D
  obtain ⟨hxy, ha, hj, hsrc, htgt, hmap, hinv, h1, h2, hu, hc', htr, hw, hback⟩ := hs
  have hz : l.base 0 = 0 := by
    simp [l, thm912MarkedHomV1, thm912MarkInV1, thm912MarkOutV1, hxy]
  have hr : ∀ z, R (l.base z) = h.base (P z) := by
    intro z
    simp [l, P, R, thm912MarkedHomV1, thm912MarkInV1, thm912MarkOutV1]
  have jet := conjugateJet (y := y) e f (frameRead e) (frameRead f) ha hj
  refine ⟨hz, hr, jet.2, ?_⟩
  intro Λ g hN' r E φ ψ hchart
  have h0 : P 0 = x := by simp [P, thm912MarkInV1]
  have hpa : AnalyticAt ℂ P 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hnear : ∀ᶠ z in 𝓝 (0 : MPt),
      h4c2c_affineSkyMapAt (opToCalibratedAffine O) (opToCalibratedAffine Q) h (P z) :=
    hpa.continuousAt.eventually (by rw [h0]; exact hw)
  refine ⟨jet.1, ?_, ?_, ?_, ⟨hsrc, ?_⟩, ⟨htgt, ?_⟩,
    hmap, hinv, h1, h2, hu, hc', htr, ?_⟩
  · rw [hz, hchart.2.2.2.2.2.2.1]
    exact Metric.mem_ball_self hchart.1.1
  · rw [hz, hchart.2.2.2.2.2.2.1, hchart.2.2.2.1]
  · have hJ : jacobian φ 0 = 1 := by
      ext i j
      simp [jacobian, hchart.2.2.2.2.1.fderiv, Matrix.one_apply, Pi.single_apply]
    rw [hz, hchart.2.2.2.2.2.2.1, hJ, hchart.2.1.1, one_mul, one_mul]
    exact jet.2
  · rintro _ ⟨a,b,z,rfl⟩
    obtain ⟨_, _, hforw⟩ := hnear.self_of_nhds
    obtain ⟨q,hq,hv,_⟩ := (hforw a b z).1
    exact ⟨q,hq,hv⟩
  · rintro _ ⟨a,b,z,rfl⟩
    change AtlasIn Q.OY Q.phiY h.Vtgt (Q.Q (R (l.base 0)) a b z)
    rw [hr, h0]
    obtain ⟨_, _, _, q, hq, hv, _⟩ := hback a b z
    exact ⟨q, hq, hv⟩
  · filter_upwards [hnear] with z ht
    change h4c2c_affineSkyMapAt C D l z
    unfold h4c2c_affineSkyMapAt at ht ⊢
    simp only [C, D, opToCalibratedAffine, h4ReindexPointV1, Function.comp_apply, hr] at ht ⊢
    exact ht

private theorem retainedBeta {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {B : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can B) :
    let M := Can Λ B.gE B.hgE
    (∀ x ∈ B.data.W_beta, h4HasLocalSkyModuleDataV1 O x) ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine O) B.gE M.hN_can B.data.ρ_O
      M.E_can M.φ_can M.ψ_can := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨fun x hx => (hT.2.2.2.2.1 x hx).1, hT.2.2.2.2.2.2.2.1⟩

private theorem markedParent
    (spin : T_8_3_spin_transport_and_lift_v1)
    {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {M N : J6eCanonicalModelData Λ} {r t : ℝ} {g g' : MetricField}
    (hm : IsCanonicalNormalChartOf Λ g M.hN_can r M.E_can M.φ_can M.ψ_can)
    (hn : IsCanonicalNormalChartOf Λ g' N.hN_can t N.E_can N.φ_can N.ψ_can)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (hz : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C D t N.E_can N.φ_can N.ψ_can h A) :
    j6ePathParent C D M N r t h A 0 := by
  obtain ⟨ha, hb, he, _, hs, ht, _, _, _, _, _, _, _, hh⟩ := hp
  have hφ0 := hm.2.2.2.1
  have hψ0 := hm.2.2.2.2.2.2.1
  have hψ : AnalyticAt ℂ N.ψ_can (h.base 0) := by rw [hz]; exact hn.2.2.2.2.2.1
  let G := fun u => N.ψ_can (h.base (M.φ_can u))
  have hG : AnalyticAt ℂ G 0 := (hψ.comp ha).comp_of_eq hm.2.2.1 hφ0
  have hG0 : G 0 ∈ Metric.ball (0 : Point) t := by
    dsimp only [G]
    rw [hφ0]
    exact hb
  have hgood : ∀ᶠ u in 𝓝 (0 : Point),
      u ∈ Metric.ball (0 : Point) r ∧ AnalyticAt ℂ G u ∧ G u ∈ Metric.ball (0 : Point) t := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hm.1.1, hG.eventually_analyticAt,
      hG.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hG0)] with u hu ha' hb'
    exact ⟨hu, ha', hb'⟩
  obtain ⟨s, hs0, hsmall⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨ha, he, hs, ht, hh, ?_, ?_⟩
  · refine ⟨Metric.ball (0 : Point) s, Metric.isOpen_ball,
      (convex_ball (0 : Point) s).isPreconnected, ?_,
      fun _ hu => (hsmall hu).1, fun _ hu => (hsmall hu).2.1,
      fun _ hu => (hsmall hu).2.2⟩
    intro l _
    rw [hψ0, smul_zero]
    exact Metric.mem_ball_self hs0
  · have hA0 : FullSpinGroup.vectorAction A 0 = 0 := (FullSpinGroup.vectorAction A).map_zero
    rw [hψ0, hA0]
    exact ⟨_, _, (spin.2.2.2.2.1 Λ N.hN_can t N.E_can _ hn.1 hn.2.1 hb).2.2.2.2.2.2.2⟩

private theorem fixedSpin
    (spin : T_8_3_spin_transport_and_lift_v1)
    {Λ : ℂ} {h : MetricField} {r : ℝ} {E : Point → Matrix Index Index ℂ}
    (hh : IsMarkedNormalEinsteinOn Λ h r) (he : IsRadialFrameOn h r E)
    {A B C : FullSpinGroup.Spin}
    (hc : IsArrowComposite h r E 0 A 0 B 0 C) : C = A * B := by
  obtain ⟨K, hK, eq⟩ := hc
  have hA0 : FullSpinGroup.vectorAction A 0 = 0 := (FullSpinGroup.vectorAction A).map_zero
  rw [hA0] at hK
  have h0 := (spin.2.2.2.2.1 Λ h r E 0 hh he (Metric.mem_ball_self hh.1)).2.2.2.1
  have hu := (spin.2.2.2.2.2.1 Λ h r E hh he).1 _ _ _ _ _ _ hK h0
  rw [eq, hu.2, one_mul]

private theorem spinAnalytic {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {n : ℕ} (u : U) (A : U → Fin n → FullSpinGroup.Spin)
    (ha : ∀ i a b, AnalyticAt ℂ (fun p => (A p i).1 a b) u ∧
      AnalyticAt ℂ (fun p => (A p i).2 a b) u) :
    ∀ i a b, AnalyticAt ℂ (fun p => (thm912SpinPrefixV1 (A p) i).1 a b) u ∧
      AnalyticAt ℂ (fun p => (thm912SpinPrefixV1 (A p) i).2 a b) u := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro a b
    change AnalyticAt ℂ (fun _ : U => (1 : FullSpinGroup.Spin).1 a b) u ∧
      AnalyticAt ℂ (fun _ : U => (1 : FullSpinGroup.Spin).2 a b) u
    exact ⟨analyticAt_const, analyticAt_const⟩
  | succ i ih =>
    intro a b
    change AnalyticAt ℂ (fun p => ∑ c, (A p i).1 a c *
        (thm912SpinPrefixV1 (A p) i.castSucc).1 c b) u ∧
      AnalyticAt ℂ (fun p => ∑ c, (A p i).2 a c *
        (thm912SpinPrefixV1 (A p) i.castSucc).2 c b) u
    exact ⟨Finset.analyticAt_fun_sum Finset.univ fun c _ => (ha i a c).1.mul (ih c b).1,
      Finset.analyticAt_fun_sum Finset.univ fun c _ => (ha i a c).2.mul (ih c b).2⟩

private theorem readJet {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {f g : U → ℂ} {u : U} (N : ℕ) (hg : AnalyticAt ℂ g u) (he : f =ᶠ[𝓝 u] g) :
    h5JetEq N u f g :=
  ⟨hg.congr he.symm, hg, fun j _ => (Filter.EventuallyEq.iteratedFDeriv ℂ he j).eq_of_nhds⟩

/- Conjugate the given arrows, use the shared path theorem at zero,
and identify the products before taking parameter derivatives. -/
set_option maxHeartbeats 750000 in
theorem S_9_12_local_marked_paths_v1_v1
    (spin : T_8_3_spin_transport_and_lift_v1)
    (path : T_j_6e_designated_path_naturality_v1) :
    T_9_12_local_marked_paths_v1 := by
  refine ⟨recenterEdge, ?_, ?_⟩
  · intro Can β hAll V ι α _ _ Λ O x e P Q hQ root B N r C
    have hv := fun w => hAll.1.2.2 Λ (Q w) (root w) (hQ w)
    have hc := fun w => (retainedBeta (hv w)).2.1
    refine ⟨hv, ?_⟩
    intro n v h A hh l X
    have step := fun i : Fin n => recenterEdge _ _ _ _ _ _ (h i) (A i) (hh i)
    have hp : ∀ i : Fin n,
        IsCalibratedAffinePhysicalArrow (C (v i.castSucc)) (C (v i.succ)) (r (v i.succ))
          (N (v i.succ)).E_can (N (v i.succ)).φ_can (N (v i.succ)).ψ_can (l i) (A i) :=
      fun i => (step i).2.2.2 Λ _ _ _ _ _ _ (hc (v i.succ))
    let Y := j6ePathBase (fun i => (l i).base)
    have zero : ∀ i, Y i 0 = 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        change (l i).base (Y i.castSucc 0) = 0
        rw [ih]
        exact (step i).1
    have raw : ∀ i z, P (v i) (Y i z) = X i (P (v 0) z) := by
      intro i
      induction i using Fin.induction with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro z
        change P (v i.succ) ((l i).base (Y i.castSucc z)) = (h i).base (X i.castSucc (P (v 0) z))
        rw [← ih z]
        exact (step i).2.1 _
    have hp0 : ∀ i : Fin n, j6ePathParent (C (v i.castSucc)) (C (v i.succ))
        (N (v i.castSucc)) (N (v i.succ)) (r (v i.castSucc)) (r (v i.succ))
        (l i) (A i) (Y i.castSucc 0) := by
      intro i
      rw [zero]
      exact markedParent spin (M := N (v i.castSucc)) (N := N (v i.succ))
        (hc _) (hc _) _ _ (step i).1 (hp i)
    obtain ⟨δ, hδ, use⟩ := path Can β hAll Λ (V := Fin (n+1)) (fun i => ι (v i))
      (fun i => α (v i)) (fun i => Q (v i)) (fun i => root (v i)) (fun i => hQ (v i))
    obtain ⟨H, S, hcomp, hsquare⟩ := use n id l A hp hp0
    have hb : ∀ i, (H i).base = Y i := fun i => (hcomp.2.2.1 i).1
    have hz : ∀ i, (H i).base 0 = 0 := fun i => by rw [hb, zero]
    have hψ : ∀ w, (N w).ψ_can 0 = 0 := fun w => (hc w).2.2.2.2.2.2.1
    have hs : ∀ i : Fin n, S i.succ = A i * S i.castSucc := by
      intro i
      have hspin : IsArrowComposite (N (v i.succ)).hN_can (r (v i.succ)) (N (v i.succ)).E_can
          ((N (v i.succ)).ψ_can ((l i).base 0)) (A i)
          ((N (v i.castSucc)).ψ_can (Y i.castSucc 0)) (S i.castSucc)
          ((N (v i.succ)).ψ_can (Y i.succ 0)) (S i.succ) := (hcomp.2.2.2 i).2.2
      have h0 : (l i).base 0 = 0 := (step i).1
      rw [h0, zero, zero, hψ, hψ] at hspin
      exact fixedSpin spin (hc (v i.succ)).1 (hc (v i.succ)).2.1 hspin
    refine ⟨H, S, hcomp, hs, ?_, ?_, ?_⟩
    · funext i
      induction i using Fin.induction with
      | zero => exact hcomp.2.1
      | succ i ih =>
        exact (hs i).trans (congrArg (fun z => A i * z) ih)
    · intro i
      refine ⟨(S i).1.det_coe, (S i).2.det_coe, ?_, ?_⟩
      · intro he
        exact FullSpinGroup.central_ne_one (mul_right_cancel (he.trans (one_mul (S i)).symm))
      · rw [FullSpinGroup.vectorMatrix_mul, FullSpinGroup.vectorMatrix_central, one_mul]
    · intro i
      have h0 : ∀ w, P w 0 = x w := fun w => by simp [P, thm912MarkInV1]
      have hraw := raw i 0
      rw [zero, h0, h0] at hraw
      refine ⟨hz i, hraw.symm, by rw [hb]; exact raw i, hsquare i ?_⟩
      change (N (v i)).ψ_can ((H i).base 0) ∈ Metric.ball (0 : Point) (δ i)
      rw [hz, hψ]
      exact Metric.mem_ball_self (hδ i).1
  · intro U _ _ n u A S he ha i a b N
    have hprod := spinAnalytic u A ha i a b
    refine ⟨readJet N hprod.1 ?_, readJet N hprod.2 ?_⟩
    · exact he.mono fun _ hp => congrArg (fun s : Fin (n+1) → FullSpinGroup.Spin => (s i).1 a b) hp
    · exact he.mono fun _ hp => congrArg (fun s : Fin (n+1) → FullSpinGroup.Spin => (s i).2 a b) hp

end ProjectiveTwistorEinsteinGerms.Cards
end
