module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_moving_rho_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_moving_endpoint_roots_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_whole_sky_atlas_neighbourhood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_same_calibrated_object_moving_admissibility_thin_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b_guarded_common_ref_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

-- Cast only the target marking, leaving the actual slit domain unchanged.
private lemma rhoMoving_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma rhoMoving_anc_motive {ι α₀ : Type} [Fintype α₀] {n k : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin n)} {r : Fin n → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0} {y : MPt} (hy : y = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O') (fun _ => y)
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b))
    (hA : j6eRefRootSliceAnchoredTo r old (hy ▸ N)) :
    j6eRefRootSliceAnchoredTo r old
      (@Eq.rec MPt y (fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O')
        (fun _ => x) (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b))
        N 0 hy) := by
  subst hy; exact hA

private lemma rhoMoving_anc_cast {ι α₀ : Type} [Fintype α₀] {n k : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin n)} {r : Fin n → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O') (fun _ => (0 : MPt))
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 b))
    {y : MPt} (hy : y = 0) (hA : j6eRefRootSliceAnchoredTo r old N) :
    j6eRefRootSliceAnchoredTo r old (hy ▸ (hy.symm ▸ N)) := by
  subst hy; exact hA

-- The same saturated atlas neighborhoods work for a whole nearby sky.
-- The inverse and both contact cocycles are literally the old ones.
private lemma rhoMoving_comparison
    (whole : T_4_3_whole_sky_atlas_neighbourhood)
    {Λ : ℂ} {ι κ : Type} {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hQ : IsIndependentOperatorObjectV2 Λ Q)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q) h)
    (hb : h.base = id) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ F : MPt → MPt, F 0 = x → ContinuousAt F 0 →
      IsCalibratedAffineComparison (opToCalibratedAffine (h4ReindexPointV1 O F))
        (opToCalibratedAffine (h4ReindexPointV1 Q F)) h := by
  obtain ⟨ha,h0,hd,U,V,u,v,iu,iv,d,r,c,t⟩ := hh
  have hs := whole _ _ _ _ _ _ _ _ (rhoMoving_cal hO).1 U
  have ht := whole _ _ _ _ _ _ _ _ (rhoMoving_cal hQ).1 V
  filter_upwards [hs,ht,t.eventually_nhds] with x hx hy hw
  intro F he hf
  subst x
  refine ⟨ha,h0,hd,⟨U.1,?_⟩,⟨V.1,?_⟩,u,v,iu,iv,d,r,c,?_⟩
  · rintro _ ⟨a,b,z,rfl⟩
    exact hx a b z
  · rintro _ ⟨a,b,z,rfl⟩
    exact hy a b z
  · filter_upwards [hf.tendsto.eventually hw] with y hsky
    rw [hb] at hsky ⊢
    exact hsky

-- An affine change with the normalized radial jet, used in all three tuples.
private lemma rhoMoving_coordinates {Λ : ℂ} {g hN : MetricField} {ρ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hn : IsCanonicalNormalChartOf Λ g hN ρ E φ ψ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ F : MPt → MPt → MPt, F 0 = id ∧
      ∀ᶠ x in 𝓝 (0 : MPt), F x 0 = x ∧ AnalyticAt ℂ (F x) 0 ∧
        HasFDerivAt (F x)
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ x) *
            E (ψ x)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 ∧
        ψ x ∈ Metric.ball (0 : MPt) σ ∧ φ (ψ x) = x := by
  let J := fun x => (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ x) *
      E (ψ x)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap
  let F := fun x y => x + J x y
  have hψ : ψ 0 = 0 := hn.2.2.2.2.2.2.1
  have hφ : HasFDerivAt φ (ContinuousLinearMap.id ℂ Point) 0 := hn.2.2.2.2.1
  have hE : E 0 = 1 := hn.2.1.1
  have hJac : ActualNonlinearMetricPullback.jacobian φ 0 = 1 := by
    ext i j
    simp [ActualNonlinearMetricPullback.jacobian, hφ.fderiv, Matrix.one_apply, Pi.single_apply]
  have hJ : J 0 = ContinuousLinearMap.id ℂ Point := by
    unfold J
    rw [hψ, hJac, hE, FullSpinGroup.vectorMatrix_one, mul_one, mul_one]
    ext x i
    simp
  refine ⟨F, ?_, ?_⟩
  · funext y
    simp [F,hJ]
  · have hBall : ∀ᶠ x in 𝓝 (0 : Point), ψ x ∈ Metric.ball (0 : MPt) σ :=
      hn.2.2.2.2.2.1.continuousAt.tendsto.eventually
        (Metric.isOpen_ball.mem_nhds (by rw [hψ]; exact Metric.mem_ball_self hσ))
    filter_upwards [hBall, hn.2.2.2.2.2.2.2.2.2.1] with x hx hk
    exact ⟨by simp [F], analyticAt_const.add ((J x).analyticAt _),
      (J x).hasFDerivAt.const_add x, hx, hk⟩

private lemma rhoMoving_lift
    (hLeg : T_j_6e_h2a2_fixed_mark_leg_v1)
    {Λ : ℂ} {ι κ α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (s : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (t : H4OriginalRootAtEndpointV1 (α := γ) Q 0)
    (hO : IsIndependentOperatorObjectV2 Λ O) (hQ : IsIndependentOperatorObjectV2 Λ Q)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q) h)
    (hg : IsCalibratedAffineComparison (opToCalibratedAffine Q) (opToCalibratedAffine O) g)
    (h0 : h.base = id) (g0 : g.base = id) :
    ∃ L : J6eFixedMarkLegData Λ O Q, IsValidJ6eFixedMarkLegData Λ O Q h g s t L := by
  obtain ⟨L,hL,_⟩ := hLeg.1 Λ O Q h g s t hO hQ hh hg
    (by rw [g0,h0]; exact EventuallyEq.rfl) (by rw [h0,g0]; exact EventuallyEq.rfl)
  exact ⟨L,hL⟩

theorem S_j_6e_moving_rho_v6_v1
    (hRoot : T_h_4_moving_endpoint_roots_v6)
    (whole : T_4_3_whole_sky_atlas_neighbourhood)
    (hThin : T_h_4c2c_same_calibrated_object_moving_admissibility_thin_v1)
    (hRe : T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1)
    (hLeg : T_j_6e_h2a2_fixed_mark_leg_v1)
    (hGuard : T_j_6e_h2b_guarded_common_ref_v1)
    (hComp : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1) :
    T_j_6e_moving_rho_v6 := by
  unfold T_j_6e_moving_rho_v6
  intro face triangle
  -- Compare with an unrelated choice of finite chart families.
  have lock : ∀ {Λ : ℂ} {ι κ α γ : Type} [Fintype α] [Fintype γ]
      {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
      {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
      {s : H4OriginalRootAtEndpointV1 (α := α) O 0}
      {t : H4OriginalRootAtEndpointV1 (α := γ) Q 0}
      {A : J6eFixedMarkLegData Λ O Q},
      IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ Q →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q) h →
      IsValidJ6eFixedMarkLegData Λ O Q h g s t A → face h g s t A := by
    intro Λ ι κ α γ _ _ O Q h g s t A hO hQ hh hA
    refine ⟨hA, ?_⟩
    intro h' g' B hh' he hB
    have a1 := hA.2.2.2.2.2.2.2.2.2.2
    have a2 := a1.2.2.2.2.2.2.2.2.2
    have a3 := a2.2.2.2.2.2.2.2.2.2
    have a4 := a3.2.2.2.2.2.2.2.2.2.2
    rcases a4.2.2.2.2 with ⟨a0, _, rA, _⟩
    have b1 := hB.2.2.2.2.2.2.2.2.2.2
    have b2 := b1.2.2.2.2.2.2.2.2.2
    have b3 := b2.2.2.2.2.2.2.2.2.2
    have b4 := b3.2.2.2.2.2.2.2.2.2.2
    rcases b4.2.2.2.2 with ⟨b0, _, rB, _⟩
    exact hGuard Λ O Q A.srcObj A.tgtObj B.srcObj B.tgtObj A.srcRef A.tgtRef B.srcRef B.tgtRef
      A.h_from_src A.h_to_tgt B.h_from_src B.h_to_tgt h h' A.cTo B.cTo s t
      A.N1 (a0.symm ▸ A.N2) B.N1 (b0.symm ▸ B.N2) a0 b0
      hO hQ hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hA.2.2.2.1 hB.2.2.1 hB.2.2.2.1
      a1.1 a1.2.1 a1.2.2.1 a1.2.2.2.1 a2.2.2.2.2.1 a2.2.2.2.2.2.1 a2.2.2.2.2.2.2.1 a2.2.2.2.2.2.2.2.1
      b1.1 b1.2.1 b1.2.2.1 b1.2.2.2.1 b2.2.2.2.2.1 b2.2.2.2.2.2.1 b2.2.2.2.2.2.2.1 b2.2.2.2.2.2.2.2.1
      hh hh' he a3.2.2.2.2.1 b3.2.2.2.2.1 a4.1 b4.1
      a3.2.2.1 (rhoMoving_anc_motive a0 (a0.symm ▸ A.N2) (rhoMoving_anc_cast A.N2 a0 a3.2.2.2.1))
      b3.2.2.1 (rhoMoving_anc_motive b0 (b0.symm ▸ B.N2) (rhoMoving_anc_cast B.N2 b0 b3.2.2.2.1))
      rA rB
  -- The same rule applies to the assigned central representatives and the
  -- reindexed ones. In particular reversing the triangle changes the order.
  have complete : ∀ {Λ : ℂ} {ι κ ν α γ δ : Type} [Fintype α] [Fintype γ] [Fintype δ]
      {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
      {P : IndependentOperatorTuple ν}
      {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
      {q : CalibratedAffineHom κ ν} {r : CalibratedAffineHom ν κ}
      {b : CalibratedAffineHom ι ν} {c : CalibratedAffineHom ν ι}
      {s : H4OriginalRootAtEndpointV1 (α := α) O 0}
      {t : H4OriginalRootAtEndpointV1 (α := γ) Q 0}
      {u : H4OriginalRootAtEndpointV1 (α := δ) P 0}
      {L : J6eFixedMarkLegData Λ O Q} {K : J6eFixedMarkLegData Λ Q P}
      {G : J6eFixedMarkLegData Λ O P},
      IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ Q →
      IsIndependentOperatorObjectV2 Λ P →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q) h →
      IsCalibratedAffineComparison (opToCalibratedAffine Q) (opToCalibratedAffine O) g →
      IsCalibratedAffineComparison (opToCalibratedAffine Q) (opToCalibratedAffine P) q →
      IsCalibratedAffineComparison (opToCalibratedAffine P) (opToCalibratedAffine Q) r →
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine P) b →
      IsCalibratedAffineComparison (opToCalibratedAffine P) (opToCalibratedAffine O) c →
      h.base = id → g.base = id → q.base = id → r.base = id → b.base = id → c.base = id →
      IsValidJ6eFixedMarkLegData Λ O Q h g s t L →
      IsValidJ6eFixedMarkLegData Λ Q P q r t u K →
      IsValidJ6eFixedMarkLegData Λ O P b c s u G →
      triangle h g q r b c s t u L K G := by
    intro Λ ι κ ν α γ δ _ _ _ O Q P h g q r b c s t u L K G
      hO hQ hP hh hg hq hr hb hc h0 g0 q0 r0 b0 c0 hL hK hG
    have iL := hLeg.2 Λ O Q h g s t L hL
    have iK := hLeg.2 Λ Q P q r t u K hK
    have iG := hLeg.2 Λ O P b c s u G hG
    exact ⟨lock hO hQ hh hL, lock hQ hO hg iL, lock hQ hP hq hK,
      lock hP hQ hr iK, lock hO hP hb hG, lock hP hO hc iG,
      hComp.1 Λ O Q P h g q r b c s t u L K G hO hQ hP hh hg hq hr hb hc
        (by rw [h0,q0,b0]; exact EventuallyEq.rfl) hL hK hG,
      hComp.1 Λ P Q O r q g h c b u t s K.symm L.symm G.symm hP hQ hO hr hq hg hh hc hb
        (by rw [r0,g0,c0]; exact EventuallyEq.rfl) iK iL iG⟩
  intro Λ ι α _ O root Can B hB hM D M Q P
  have hP : IsIndependentOperatorObjectV2 Λ P := hM.2.2.1.2.2.2.2.2.2.1
  rcases hB with ⟨_, _, hDiagram, _, hQ, hOrd, _, _, hRec, _,
    hh, h0, hg, g0, _, _, _, _, _, _, _, _, _, hq, q0, hr, r0, _, _,
    hβ, hb, b0, hc, c0, _, _, _, _, _, _, hL, ⟨hz, hK, hG, _⟩,
    hWo, hW0, hSub, _, _, _, _, admO, _, admP, _⟩
  have hO : IsIndependentOperatorObjectV2 Λ O := hDiagram.1
  refine ⟨⟨hz, complete hO hQ hP hh hg hq hr hb hc h0 g0 q0 r0 b0 c0 hL hK hG⟩, ?_⟩
  -- Use the very same normal chart for QF. Only its admissible radius shrinks.
  obtain ⟨σ,hσ,hσle,admQ⟩ :=
    (hThin Q hQ).2 B.gE M.hN_can D.ρ_O M.E_can M.φ_can M.ψ_can hRec admO.1
  obtain ⟨F,hF0,hFn⟩ := rhoMoving_coordinates admO.1 hσ
  obtain ⟨WO,wo,o0,_,reO,_⟩ := hRe.1 O hO
  obtain ⟨WQ,wq,j0,_,reQ,_⟩ := hRe.1 Q hQ
  obtain ⟨WP,wp,p0,_,reP,_⟩ := hRe.1 P hP
  have rootsO := hRoot.1 O D.rhoLeg.srcObj D.rhoLeg.srcRef hO hL.1 hL.2.2.1
  have rootsQ := hRoot.1 Q D.rhoLeg.tgtObj D.rhoLeg.tgtRef hQ hL.2.1 hL.2.2.2.1
  have maps := ((rhoMoving_comparison whole hO hQ hh h0).and
    (rhoMoving_comparison whole hQ hO hg g0)).and
    (((rhoMoving_comparison whole hQ hP hq q0).and
      (rhoMoving_comparison whole hP hQ hr r0)).and
     ((rhoMoving_comparison whole hO hP hb b0).and
      (rhoMoving_comparison whole hP hO hc c0)))
  have near : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ D.W_beta ∧
        let S := h4ReindexPointV1 O (F x)
        let T := h4ReindexPointV1 Q (F x)
        let U := h4ReindexPointV1 P (F x)
        let X := opToCalibratedAffine S
        let Y := opToCalibratedAffine T
        let Z := opToCalibratedAffine U
        let g := ActualNonlinearMetricPullback.pullback (F x) B.gE
        F x 0 = x ∧ AnalyticAt ℂ (F x) 0 ∧
        HasFDerivAt (F x)
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian M.φ_can (M.ψ_can x) *
            M.E_can (M.ψ_can x)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 ∧
        IsIndependentOperatorObjectV2 Λ S ∧ IsIndependentOperatorObjectV2 Λ T ∧
        IsIndependentOperatorObjectV2 Λ U ∧
        CalibratedAffineRecovers X g ∧ CalibratedAffineRecovers Y g ∧ CalibratedAffineRecovers Z g ∧
        IsCalibratedAffineComparison X Y D.h_FO_to ∧
        IsCalibratedAffineComparison Y X D.h_FO_from ∧
        IsCalibratedAffineComparison Y Z D.h_Qtheta ∧
        IsCalibratedAffineComparison Z Y D.h_QthetaInv ∧
        IsCalibratedAffineComparison X Z D.h_beta ∧
        IsCalibratedAffineComparison Z X D.h_betaInv ∧
        D.h_beta = h4CompAffHom Y D.h_FO_to D.h_Qtheta ∧
        Nonempty (H4OriginalRootAtEndpointV1 (α := Fin D.rhoLeg.n) Q x) ∧
        (h4HasOrder0SymbolLawAt O x →
          Nonempty (H4OriginalRootAtEndpointV1 (α := Fin D.rhoLeg.m) O x)) := by
    filter_upwards [hWo.mem_nhds hW0, hFn, wo.mem_nhds o0, wq.mem_nhds j0, wp.mem_nhds p0,
      rootsO, rootsQ, hOrd, maps] with x hw hf xo xq xp so sq ord hm
    obtain ⟨fx,fa,fd,ball,back⟩ := hf
    have d : HasFDerivAt (F x)
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian M.φ_can (M.ψ_can (F x 0)) *
            M.E_can (M.ψ_can (F x 0))) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 :=
      by rw [fx]; exact fd
    have bs : M.ψ_can (F x 0) ∈ Metric.ball (0 : MPt) σ := by rw [fx]; exact ball
    have bl := Metric.ball_subset_ball hσle bs
    have bk : M.φ_can (M.ψ_can (F x 0)) = F x 0 := by rw [fx]; exact back
    have co := admO.2 (F x) 1 fa bl bk d
    have cq := admQ.2 (F x) 1 fa bs bk d
    have cp := admP.2 (F x) 1 fa bl bk d
    have ho' := (reO (F x) fa (by rw [fx]; exact xo) co.1).1
    have hq' := (reQ (F x) fa (by rw [fx]; exact xq) cq.1).1
    have hp' := (reP (F x) fa (by rw [fx]; exact xp) cp.1).1
    exact ⟨hw, fx, fa, fd, ho', hq', hp', co.2, cq.2, cp.2,
      hm.1.1 (F x) fx fa.continuousAt, hm.1.2 (F x) fx fa.continuousAt,
      hm.2.1.1 (F x) fx fa.continuousAt, hm.2.1.2 (F x) fx fa.continuousAt,
      hm.2.2.1 (F x) fx fa.continuousAt, hm.2.2.2 (F x) fx fa.continuousAt,
      hβ, ⟨(sq ord).choose⟩, fun a => ⟨(so a).choose⟩⟩
  obtain ⟨W,hw,ho,hz⟩ := mem_nhds_iff.mp near
  refine ⟨W, F, ho, hz, fun _ h => (hw h).1, hF0, fun _ h => (hw h).2, ?_⟩
  intro I x hx γ δ _ _ s t
  have z : ∀ i, F (x i) 0 ∈ M.W_can := by
    intro i
    rw [(hw (hx i)).2.1]
    exact hSub (hw (hx i)).1
  choose s' hs using fun i => hRoot.2 (F (x i)) (s i)
  choose t' ht using fun i => hRoot.2 (F (x i)) (t i)
  choose u' hu using fun i => hRoot.2 (F (x i)) (M.oldQ_can _ (z i))
  have obj := fun i => (hw (hx i)).2.2.2.2
  have hom := fun i => (obj i).2.2.2.2.2.2
  choose L l using fun i => rhoMoving_lift hLeg D.h_FO_to D.h_FO_from (s' i) (t' i)
    (obj i).1 (obj i).2.1 (hom i).1 (hom i).2.1 h0 g0
  choose K k using fun i => rhoMoving_lift hLeg D.h_Qtheta D.h_QthetaInv (t' i) (u' i)
    (obj i).2.1 (obj i).2.2.1 (hom i).2.2.1 (hom i).2.2.2.1 q0 r0
  choose G a using fun i => rhoMoving_lift hLeg D.h_beta D.h_betaInv (s' i) (u' i)
    (obj i).1 (obj i).2.2.1 (hom i).2.2.2.2.1 (hom i).2.2.2.2.2.1 b0 c0
  refine ⟨z,s',t',u',L,K,G,?_⟩
  intro i
  refine ⟨(hs i).1, (ht i).1, (hu i).1, ?_,
    complete (obj i).1 (obj i).2.1 (obj i).2.2.1
      (hom i).1 (hom i).2.1 (hom i).2.2.1 (hom i).2.2.2.1
      (hom i).2.2.2.2.1 (hom i).2.2.2.2.2.1
      h0 g0 q0 r0 b0 c0 (l i) (k i) (a i)⟩
  intro e
  have eq : F (x i) = id := by rw [e]; exact hF0
  exact ⟨(hs i).2 eq, (ht i).2 eq, (hu i).2 eq⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
