module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_sky_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_sky_kodaira_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_affine_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_kodaira_injective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_sky_family_hit_base_hit_dir
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_ray_germ_v1
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix BigOperators

private theorem mskBack {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm, he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

private theorem mskJoin {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q r}
    (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hn,hf⟩ := h'
  obtain ⟨ho,hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho,hc.symm.trans (by rwa [he])⟩

private theorem mskAnalytic {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Set (GenerationParam k)} {Tc : ℝ} {V : Set E}
    {f : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn I Tc V f)
    {p : GenerationParam k} {ε : ℂ} {z : E}
    (hp : p ∈ I) (hε : ε ∈ closedBall (0 : ℂ) Tc) (hz : z ∈ V) :
    AnalyticAt ℂ (f p ε) z := by
  let r := fun x : E => (p,ε,x)
  have ht : AnalyticAt ℂ r z :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (h (r z) ⟨hp,hε,hz⟩).comp ht

private theorem mskSurj (ψ : MPt → MPt)
    (hA : AnalyticAt ℂ ψ 0) (hD : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0) :
    ∀ᶠ x in 𝓝 (0 : MPt), Function.Surjective (fderiv ℂ ψ x) := by
  have hc : ContDiffAt ℂ 1 ψ 0 := hA.contDiffAt
  have hd := hc.continuousAt_fderiv (by decide)
  have h0 : fderiv ℂ ψ (0 : MPt) ∈ ball (ContinuousLinearMap.id ℂ MPt) 1 := by
    rw [hD.fderiv]
    exact mem_ball_self zero_lt_one
  have hN : ∀ᶠ x in 𝓝 (0 : MPt), fderiv ℂ ψ x ∈ ball (ContinuousLinearMap.id ℂ MPt) 1 :=
    hd.tendsto.eventually (isOpen_ball.mem_nhds h0)
  filter_upwards [hN] with x hx
  let D := fderiv ℂ ψ x
  change Function.Surjective D.toLinearMap
  apply LinearMap.surjective_of_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv₀ : D v = 0 := hv
  by_contra hne
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have hn : ‖D - ContinuousLinearMap.id ℂ MPt‖ < 1 := mem_ball_iff_norm.mp hx
  have hOp := (D - ContinuousLinearMap.id ℂ MPt).le_opNorm v
  change ‖D v - v‖ ≤ ‖D - ContinuousLinearMap.id ℂ MPt‖ * ‖v‖ at hOp
  rw [hv₀,zero_sub,norm_neg] at hOp
  exact (not_lt_of_ge hOp) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hn hp)

private theorem mskHitBase (c : Bool × Bool) (z : P9Pt) : AnalyticAt ℂ (hitBase c) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_pi_iff.mp analyticAt_id (0 : Fin 5)
  · exact analyticAt_pi_iff.mp analyticAt_id (1 : Fin 5)
  · exact analyticAt_pi_iff.mp analyticAt_id (2 : Fin 5)


private theorem mskPair (φ : MPt → MPt) (G gN : MetricField) (x : MPt)
    (he : ActualNonlinearMetricPullback.pullback φ G x = gN x) (u v : MPt) :
    metricPair (G (φ x)) (fderiv ℂ φ x u) (fderiv ℂ φ x v) = metricPair (gN x) u v := by
  have hJ : ∀ w : Point, fderiv ℂ φ x w = (ActualNonlinearMetricPullback.jacobian φ x).mulVec w := by
    intro w; ext i
    have hw : w = ∑ j : Index, w j • (Pi.single j (1 : ℂ) : Point) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, ActualNonlinearMetricPullback.jacobian]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hJ u, hJ v]
  have hmat : (ActualNonlinearMetricPullback.jacobian φ x)ᵀ * G (φ x) *
      ActualNonlinearMetricPullback.jacobian φ x = gN x := by
    exact he
  unfold metricPair
  conv_rhs =>
    rw [← hmat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem mskRead {ι : Type} {U O φ}
    (hA : IsHoloAtlas (ι := ι) 5 U O φ) {p q : ι × P9Pt} {j : ι}
    (he : AtlasSame O φ p q) (hj : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have ht := mskJoin hA he (show AtlasSame O φ q (j,atlasCoord φ q j) from ⟨hj,rfl⟩)
  exact ⟨ht.1,ht.2⟩

/-- Proportionality is tested on all target vectors, by surjectivity
of the actual base derivative. The target sky need not have the same
angular parametrization as the independent hit chart. -/
private theorem mskMatch (hInj : T_4_3_projective_kodaira_injective)
    {ι : Type} {C : CalibratedAffineTuple K5Chart} {D : CalibratedAffineTuple ι}
    {h : CalibratedAffineHom K5Chart ι} {x : MPt} {a b : Bool} {q : ℂ × ℂ}
    {i l : K5Chart} {j : ι} {U : ι × P9Pt}
    (hD : IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q)
    (hc : IsCalibratedAffineComparison C D h)
    (hSky : IsSkyAt D.O D.phi D.alpha D.c D.Q (h.base x))
    (hSurj : Function.Surjective (fderiv ℂ h.base x))
    (hSl : Thm912SliceMatchV1 C D h a b i l j x q)
    (hSame : ∃ (A B : Bool) (z : ℂ × ℂ), AtlasSame D.O D.phi U (D.Q (h.base x) A B z) ∧
      ∀ t, AtlasInChart D.O (D.Q (h.base x) A B z) t →
        ∃ μ : ℂ, ∀ v, skyKod C.phi C.alpha C.Q x v a b q i =
          μ * skyKod D.phi D.alpha D.Q (h.base x) (fderiv ℂ h.base x v) A B z t) :
    AtlasInChart D.O U j ∧
    AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (C.Q x a b q) U ∧
    AtlasMapsTo D.O D.phi C.O C.phi h.Vtgt h.fInv U (C.Q x a b q) := by
  obtain ⟨-,hl,-,hv,hj,-,a',b',z',he,hj',-,-,-,hk,-⟩ := hSl
  obtain ⟨A,B,z,hz,hk'⟩ := hSame
  let Z := D.Q (h.base x) A B z
  have hm : AtlasInChart D.O Z Z.1 := by
    have hh := mskBack hD.1 hz
    have hrefl := mskJoin hD.1 hh hz
    exact hrefl.1
  obtain ⟨μ,hμ⟩ := hk' Z.1 hm
  let w := atlasCoord C.phi (C.Q x a b q) l
  let scale := h.unit l j w * C.c i l (atlasCoord C.phi (C.Q x a b q) i)
  have hrel : ∀ u, skyKod D.phi D.alpha D.Q (h.base x) u a' b' z' j =
      scale * μ * skyKod D.phi D.alpha D.Q (h.base x) u A B z Z.1 := by
    intro u
    obtain ⟨v,rfl⟩ := hSurj u
    refine (hk v).trans ?_
    change scale * skyKod C.phi C.alpha C.Q x v a b q i = _
    simp only [hμ,scale,mul_assoc]
  have heq := hInj ι _ _ _ _ _ _ hSky a' b' z' A B z j Z.1 hj' hm _ hrel
  have hF := mskJoin hD.1 he (mskJoin hD.1 heq (mskBack hD.1 hz))
  have hf : AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (C.Q x a b q) U :=
    ⟨(l,w),⟨hl,rfl⟩,hv,hF⟩
  exact ⟨(mskRead hD.1 (mskBack hD.1 hF) hj).1,hf,hc.2.2.2.2.2.2.2.1 _ _ hf⟩

/-- Transport along the named isometry, after the stored evaluation.
The two frame values are compared at the physical point itself. -/
private theorem mskPull {ι : Type} {C : CalibratedAffineTuple K5Chart}
    {D : CalibratedAffineTuple ι} {h : CalibratedAffineHom K5Chart ι}
    {x : MPt} {i : K5Chart} {I : K5Chart} {w : P9Pt} {c : Bool × Bool}
    {E ψ : MPt → MPt} {G g A F : MetricField} {U : ι × P9Pt} {σ τ μ : ℂ}
    (hIdx : c = (!I.2,!I.1)) (hEval : E x = hitBase c w)
    (hA : F (E x) = A (E x)) (hE : AnalyticAt ℂ E x)
    (hψ : AnalyticAt ℂ ψ (E x)) (hpb : ActualNonlinearMetricPullback.pullback ψ G (E x) = g (E x))
    (hb : h.base =ᶠ[𝓝 x] ψ ∘ E)
    (hne : μ ≠ 0)
    (hk : ∀ v, μ * skyKod C.phi C.alpha C.Q x v I.2 I.1 (-w 3,-w 4) i =
      σ * (τ * metricPair (g (E x)) ((F (E x)).mulVec (nullDir (!I.2,!I.1) (-(-w 3),-(-w 4))))
        (fderiv ℂ E x v)))
    (hH : ∃ (a b : Bool) (z : ℂ × ℂ), AtlasSame D.O D.phi U (D.Q (ψ (hitBase c w)) a b z) ∧
      ∀ t, AtlasInChart D.O (D.Q (ψ (hitBase c w)) a b z) t →
        ∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (G (ψ (hitBase c w)))
          (fderiv ℂ ψ (hitBase c w) (canonDir A c w)) u =
          ν * skyKod D.phi D.alpha D.Q (ψ (hitBase c w)) u a b z t) :
    ∃ (a b : Bool) (z : ℂ × ℂ), AtlasSame D.O D.phi U (D.Q (h.base x) a b z) ∧
      ∀ t, AtlasInChart D.O (D.Q (h.base x) a b z) t →
        ∃ ν : ℂ, ∀ v, skyKod C.phi C.alpha C.Q x v I.2 I.1 (-w 3,-w 4) i =
          ν * skyKod D.phi D.alpha D.Q (h.base x) (fderiv ℂ h.base x v) a b z t := by
  obtain ⟨a,b,z,hz,hk'⟩ := hH
  have hb' : h.base x = ψ (E x) := hb.self_of_nhds
  rw [← hEval] at hz hk'
  rw [hb']
  refine ⟨a,b,z,hz,?_⟩
  intro t ht
  obtain ⟨ν,-,hn⟩ := hk' t ht
  have hdir : (F (E x)).mulVec (nullDir (!I.2,!I.1) (-(-w 3),-(-w 4))) = canonDir A c w := by
    unfold canonDir hitDir
    rw [hA,← hEval,← hIdx,neg_neg,neg_neg]
  refine ⟨μ⁻¹ * (σ * (τ * ν)),?_⟩
  intro v
  rw [hb.fderiv_eq, fderiv_comp x hψ.differentiableAt hE.differentiableAt,
    ContinuousLinearMap.comp_apply]
  apply mul_left_cancel₀ hne
  rw [hk,hdir,← mskPair ψ G g _ hpb,hn]
  simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Read a valid affine label on the same physical ray as the
original model input. The transition may be absent in the smaller
affine atlas at the model label itself. -/
private theorem mskMove
    (hAtlas : T_6_2_moser_overlap_atlas_same)
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S₀ S : RayTuple K5Chart} {Λ : ℂ}
    (hR₀ : IsRayObjectT Λ S₀)
    (hOverlap : IsConjugateNormalizedOverlaps D Y S₀ S)
    (hN : IsLaunchChartNormalization P D Y S₀ S)
    (hGeom : IsStoredRayGeometry D Y S)
    (hM : ∀ i, ∀ z ∈ D.chart i, storedMoser Y i true (storedMoser Y i false z) = z)
    {I l : K5Chart} {z y : P9Pt} {u : K5Chart × P9Pt}
    (hz : z ∈ D.chart I) (hy : y ∈ D.chart l)
    (hi : AtlasSame S₀.2.1 S₀.2.2.1 u (I,storedMoser Y I false z))
    (hl : AtlasSame S₀.2.1 S₀.2.2.1 u (l,storedMoser Y l false y)) :
    z ∈ S.2.1 I l ∧ S.2.2.1 I l z = storedPoint Y I l z ∧ y = storedPoint Y I l z := by
  rcases S₀ with ⟨U₀,O₀,φ₀,α₀,c₀,Q₀,G₀,H₀,I₀,X₀,T₀⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,J,X,T⟩
  have ha : IsHoloAtlas 5 U₀ O₀ φ₀ := hR₀.1.1.1
  have hp := mskJoin ha (mskBack ha hi) hl
  have ht := (hAtlas K5Chart D.chart O₀ φ₀ (fun t => storedMoser Y t false)
    (fun t => storedMoser Y t true) hM (I,z) (l,y) hz hy).mpr hp
  have ho : z ∈ O I l := by rw [hOverlap I l]; exact ht.1
  have he : φ I l z = y := (hN.2.1 I l z ho).2.2.1.trans ht.2
  have hs : φ I l z = storedPoint Y I l z := (hGeom.2.2.2.2.2.2.2.2.2 I l z ho).1
  exact ⟨ho,hs,he.symm.trans hs⟩

private theorem mskOne (R : Bool → ℂ → Prop) (f : Bool → ℂ → ℂ)
    (h : ∀ z, z ≠ 0 → R false z → R true z⁻¹ → f false z = f true z⁻¹)
    {a a' : Bool} {z z' : ℂ} (hs : P1Same a z a' z') (hr : R a z) (hr' : R a' z') :
    f a z = f a' z' := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨hne,hz,rfl⟩
  · rfl
  cases a <;> cases a'
  · exact (hne rfl).elim
  · exact h z hz hr hr'
  · have hh := h z⁻¹ (inv_ne_zero hz) hr'
    rw [inv_inv] at hh
    exact (hh hr).symm
  · exact (hne rfl).elim

private theorem mskTau {ι : Type} {D : CalibratedAffineTuple ι}
    (hD : IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q)
    (hT : IsCalibratedAffineSkyLift D.O D.phi D.c D.Q D.a D.tau) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z a' b' z' j,
      AtlasSame D.O D.phi (D.Q x a b z) (D.Q x a' b' z') →
      AtlasInChart D.O (D.Q x a b z) j →
      D.tau x a b z j = D.tau x a' b' z' j := by
  filter_upwards [hT,hD.2.2.2] with x ht hx a b z a' b' z' j he hj
  have hs := hx.2.1.1 a b z a' b' z' he
  have hmid := hx.1 a b z a' b (z'.1,z.2) ⟨hs.1,Or.inl ⟨rfl,rfl⟩⟩
  have hm := (mskRead hD.1 (mskBack hD.1 hmid) hj).1
  have hj' := (mskRead hD.1 (mskBack hD.1 he) hj).1
  refine Eq.trans (b := D.tau x a' b (z'.1,z.2) j) ?_ ?_
  · exact mskOne (fun t u => AtlasInChart D.O (D.Q x t b (u,z.2)) j)
      (fun t u => D.tau x t b (u,z.2) j) (fun u => ht.2.1 b (u,z.2) j) hs.1 hj hm
  · exact mskOne (fun t u => AtlasInChart D.O (D.Q x a' t (z'.1,u)) j)
      (fun t u => D.tau x a' t (z'.1,u) j) (fun u => ht.2.2.1 a' (z'.1,u) j) hs.2 hm hj'

private theorem mskImage {ι : Type} {C : CalibratedAffineTuple K5Chart}
    {D : CalibratedAffineTuple ι} {h : CalibratedAffineHom K5Chart ι}
    (hC : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hD : IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q)
    (hc : IsCalibratedAffineComparison C D h)
    {p : K5Chart × P9Pt} {u : ι × P9Pt} {l : K5Chart}
    (hf : AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f p u)
    (hl : AtlasInChart C.O p l) (hv : atlasCoord C.phi p l ∈ h.Vsrc l) :
    AtlasSame D.O D.phi (h.f (l,atlasCoord C.phi p l)) u := by
  obtain ⟨q,hq,hv',hs⟩ := hf
  have he : AtlasSame C.O C.phi p (l,atlasCoord C.phi p l) := ⟨hl,rfl⟩
  exact mskJoin hD.1 (hc.2.2.2.2.2.1.1 _ _ hv hv' (mskJoin hC.1 (mskBack hC.1 he) hq)) hs

private theorem mskClock {ι : Type} {C : CalibratedAffineTuple K5Chart}
    {D : CalibratedAffineTuple ι} {h : CalibratedAffineHom K5Chart ι}
    (hC : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hD : IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q)
    (hT : IsCalibratedAffineSkyLift D.O D.phi D.c D.Q D.a D.tau)
    (hc : IsCalibratedAffineComparison C D h) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q l j U,
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (C.Q x a b q) U →
      AtlasInChart C.O (C.Q x a b q) l → atlasCoord C.phi (C.Q x a b q) l ∈ h.Vsrc l →
      AtlasInChart D.O U j →
      ∀ a' b' q', AtlasSame D.O D.phi U (D.Q (h.base x) a' b' q') →
      let y := atlasCoord C.phi (C.Q x a b q) l
      D.tau (h.base x) a' b' q' j = (h.unit l j y)⁻¹ * C.tau x a b q l + h.shift l j y := by
  have ht : Tendsto h.base (𝓝 0) (𝓝 0) := by
    simpa only [hc.2.1] using hc.1.continuousAt.tendsto
  filter_upwards [hc.2.2.2.2.2.2.2.2.2.2.2.2,ht.eventually (mskTau hD hT)]
    with x hM hτ a b q l j U hU hl hv hj a' b' q'
  intro hq y
  obtain ⟨r₁,r₂,hr⟩ := hM
  have h1 := mskImage hC hD hc hU hl hv
  have h2 := mskImage hC hD hc (hr a b q).1 hl hv
  have h3 := mskJoin hD.1 (mskBack hD.1 hq) (mskJoin hD.1 (mskBack hD.1 h1) h2)
  have hj' := (mskRead hD.1 (mskBack hD.1 hq) hj).1
  have hjf := (mskRead hD.1 h1 hj).1
  exact (hτ _ _ _ _ _ _ j h3 hj').trans
    ((hr a b q).2 l j hl hv hjf (mskRead hD.1 (mskBack hD.1 h2) hjf).1)

/-- Contact chain on a fixed old source and target pair. -/
private theorem mskContact {ι : Type} {C : CalibratedAffineTuple K5Chart}
    {D : CalibratedAffineTuple ι} {h : CalibratedAffineHom K5Chart ι}
    (hC : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hD : IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q)
    (hDα : h4IsDarbouxCalibratedAffine D) (hc : IsCalibratedAffineComparison C D h)
    {z : P9Pt} {l : K5Chart} {j : ι} {y F : P9Pt → P9Pt} {μ : ℂ}
    (hv : y z ∈ h.Vsrc l) (hj : AtlasInChart D.O (h.f (l,y z)) j)
    (hα : C.alpha l (y z) = k5AlphaCLM (y z))
    (hy : DifferentiableAt ℂ y z) (hne : μ ≠ 0)
    (hform : ∀ v, p81ContactForm (y z) (fderiv ℂ y z v) = μ * p81ContactForm z v)
    (he : ∀ᶠ z' in 𝓝 z, atlasCoord D.phi (h.f (l,y z')) j = F z') :
    h.unit l j (y z) * μ ≠ 0 ∧ ∀ v : P9Pt,
      p81ContactForm (F z) (fderiv ℂ F z v) = h.unit l j (y z) * μ * p81ContactForm z v := by
  let f := fun t => atlasCoord D.phi (h.f (l,t)) j
  obtain ⟨hu,ht⟩ := hc.2.2.2.2.2.2.2.2.2.2.1 l (y z) j hv hj
  have hY := (hc.2.2.2.1.1 l).2 hv
  have hf : DifferentiableAt ℂ f (y z) := by
    by_contra hbad
    apply hC.2.1.2.2.1 l (y z) hY
    ext v
    have hkill : D.alpha j (f (y z)) (fderiv ℂ f (y z) v) = h.unit l j (y z) * C.alpha l (y z) v := ht v
    rw [fderiv_zero_of_not_differentiableAt hbad,zero_apply,map_zero] at hkill
    exact (mul_eq_zero.mp hkill.symm).resolve_left hu
  have hfU : f (y z) ∈ D.U j :=
    (hD.1.2.1 j _).2 (hD.1.2.2.2.2.1 _ _ hj)
  have hcomp : f ∘ y =ᶠ[𝓝 z] F := he
  refine ⟨mul_ne_zero hu hne,?_⟩
  intro v
  rw [← hcomp.fderiv_eq,fderiv_comp z hf hy,ContinuousLinearMap.comp_apply,
    ← hcomp.self_of_nhds,Function.comp_apply,← hDα j _ hfU]
  have h1 : D.alpha j (f (y z)) (fderiv ℂ f (y z) (fderiv ℂ y z v)) =
      h.unit l j (y z) * C.alpha l (y z) (fderiv ℂ y z v) := ht _
  rw [h1,hα,mul_assoc,← hform]
  rfl

private theorem mskInj {M L H : P9Pt → P9Pt} {z : P9Pt} {e : P9Pt ≃L[ℂ] P9Pt}
    (hM : AnalyticAt ℂ M z) (hL : AnalyticAt ℂ L (M z))
    (hInv : ∀ᶠ t in 𝓝 z, L (M t) = t)
    (hH : HasFDerivAt H (e : P9Pt →L[ℂ] P9Pt) (M z)) :
    Function.Injective (fderiv ℂ (H ∘ M) z) := by
  have h : L ∘ M =ᶠ[𝓝 z] id := hInv
  have hd := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hL.differentiableAt hM.differentiableAt,fderiv_id] at hd
  rw [fderiv_comp z hH.differentiableAt hM.differentiableAt,hH.fderiv]
  intro v w hv
  have hm : fderiv ℂ M z v = fderiv ℂ M z w := e.injective hv
  have he := congrArg (fderiv ℂ L (M z)) hm
  change (fderiv ℂ L (M z)).comp (fderiv ℂ M z) v =
    (fderiv ℂ L (M z)).comp (fderiv ℂ M z) w at he
  rw [hd] at he
  exact he

/-- First work entirely on a single fibre. Lift its labelled sky
through the Moser charts, and identify the independent hit by its
projective covector. Only after this identification pass to the
particular pair of labels and differentiate its coordinate identity. -/
theorem S_9_12_mixed_sky_germ_v1_v1
    (hGen : T_9_12_generated_sky_kodaira_v1)
    (hSl : T_9_12_affine_slice_transport_v1)
    (hInj : T_4_3_projective_kodaira_injective)
    (hChart : T_4_3_sky_coord_chart)
    (hInverse : T_6_3_analytic_local_right_of_left)
    (hSelf : T_6_3_to6_sky_family_hit_base_hit_dir)
    (hAtlas : T_6_2_moser_overlap_atlas_same)
    (hRayGerm : T_9_12_generated_ray_germ_v1) :
    T_9_12_mixed_sky_germ_v1 := by
  intro m k ι P a W B ℓ ℓMax K Cc O Ω R T G A φ γ center δ r H τH
    hP hW hB hH p hp s hs D S Y E ψ C h hC hSub hRet hD hDα hDT hψ hFrame hc hb I z₀ hz₀
    c M X q Q U F y b Valid
  obtain ⟨_,_,_,_,_,hLarge,_,_,_,hNear,_⟩ := hH
  obtain ⟨ρ,hρ,hρr,hNear'⟩ := hNear s hs
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) B.Tc := by
    simpa only [mem_ball,dist_zero_right,norm_one] using hB.1.2.2.1
  have hε := ball_subset_closedBall h1
  obtain ⟨hE,hE0,hK⟩ := hGen hW hB.1 p hp 1 hε C hC.1 hSub hRet
  obtain ⟨hbase,hBuf,_,hTc,_,hAn,_,_,hAt⟩ := hB.1
  obtain ⟨hDp,hDir,_,hOpen,⟨d,hd,hTube⟩,hMosCore,_,hGraphCore,_,_,hCore⟩ := hBuf
  obtain ⟨-,hMos,hN,-,hG,-,hCent,-,-,-,-,-,-,-,hConj⟩ := hAt p hp 1 hε
  obtain ⟨flow,field,hm⟩ := hMos
  have hWε := hW.2.2.2.2.2 p (hbase.2.2 hp) 1 (closedBall_subset_closedBall hTc.le hε)
  obtain ⟨-,-,-,hFlow,-,hHit,hRay,-,hR₀,-⟩ := hWε
  have hIdx : c = (!I.2,!I.1) := hP.2.2.2.1 I
  have hz : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz₀.1
  have hsky : ModelSkyIn B.D z₀ := ⟨hz₀.1,hz₀.2.1.trans_lt hDir,hz₀.2.2.trans_lt hDir⟩
  have h0 : z₀ ∈ B.D.chart I := hTube I
    ⟨by simpa [hz.1] using hd,by simpa [hz.2.1] using hd,
      by simpa [hz.2.2] using hd,hsky.2.1,hsky.2.2⟩
  have hM0 : M z₀ = generationFlatToPhysical z₀ :=
    (hCent.2.2.2.2.2.1 I z₀ (by simpa only [hG.1] using h0) hsky).1
  have hZ : hitBase c (M z₀) = 0 := by
    rw [hM0]
    ext j
    simp [hitBase,generationFlatToPhysical,hz.1,hz.2.1,hz.2.2]
  have hX0 : X z₀ = 0 := by
    change storedEval Y false (hitBase c (M z₀)) = 0
    rw [hZ]
    exact hCent.1
  have hq0 : q z₀ = (z₀ 2,z₀ 4) := by
    change (-M z₀ 3,-M z₀ 4) = _
    rw [hM0]
    simp [generationFlatToPhysical]
  refine ⟨hX0,hM0,hq0,?_⟩
  let J := storedEval Y false
  let L := storedMoser Y I true
  have hJ : AnalyticAt ℂ J 0 := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hr := (hCore (.evaluation false j)).2.2.1
      ((hGraphCore 0 (mem_ball_self hDp)).1 false j)
    have hA : componentAnalyticOn (E := MPt) B.nearby B.Tc (B.D.parent (.evaluation false j))
        (fun p ε => B.Y p ε (.evaluation false j)) := hAn (.evaluation false j)
    exact mskAnalytic hA hp hε hr
  change E 0 = 0 at hE0
  change AnalyticAt ℂ E 0 at hE
  have hRight : ∀ᶠ u in 𝓝 (0 : MPt), E (J u) = u := by
    have ht := hInverse E J 0 hE (by rw [hE0]; exact hJ)
      (eventually_of_mem (ball_mem_nhds _ hDp) (fun t ht => (hN.2.2 t ht).1))
    rwa [hE0] at ht
  have hMa : AnalyticAt ℂ M z₀ := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hA : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser I false j))
        (fun p ε => B.Y p ε (.moser I false j)) := hAn (.moser I false j)
    exact mskAnalytic hA hp hε ((hCore _).2.2.1 (hMosCore I j h0))
  have hLa : AnalyticAt ℂ L (M z₀) := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hA : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser I true j))
        (fun p ε => B.Y p ε (.moser I true j)) := hAn (.moser I true j)
    exact mskAnalytic hA hp hε ((hCore _).2.2.1 ((hm I z₀ h0).2.2.2.2.2.1 j))
  have hL : ∀ᶠ z in 𝓝 z₀, L (M z) = z :=
    eventually_of_mem ((hOpen I).mem_nhds h0) (fun z hz => (hm I z hz).2.2.1)
  have hHitT : Tendsto (fun z => hitBase c (M z)) (𝓝 z₀) (𝓝 0) := by
    have ht := ((mskHitBase c (M z₀)).comp hMa).continuousAt.tendsto
    simpa only [Function.comp_def,hZ] using ht
  have hX : Tendsto X (𝓝 z₀) (𝓝 0) := by
    have ht := hJ.continuousAt.tendsto.comp hHitT
    rw [show J 0 = 0 from hCent.1] at ht
    exact ht
  have hq : AnalyticAt ℂ q z₀ :=
    (analyticAt_pi_iff.mp hMa 3).neg.prod (analyticAt_pi_iff.mp hMa 4).neg
  have hXq : Tendsto (fun z => (X z,q z)) (𝓝 z₀) (𝓝 (0,q z₀)) :=
    hX.prodMk_nhds hq.continuousAt.tendsto
  have hEq : ∀ᶠ z in 𝓝 z₀, E (X z) = hitBase c (M z) := hHitT.eventually hRight
  have h3 : ∀ᶠ z in 𝓝 z₀, ‖M z 3‖ < 5/4 :=
    ((continuous_apply (3 : Fin 5)).continuousAt.comp hMa.continuousAt).norm.eventually_lt
      continuousAt_const (by
        change ‖M z₀ 3‖ < 5/4
        rw [hM0]
        simpa [generationFlatToPhysical] using hz₀.2.1.trans_lt (show (1:ℝ) < 5/4 by norm_num))
  have h4 : ∀ᶠ z in 𝓝 z₀, ‖M z 4‖ < 5/4 :=
    ((continuous_apply (4 : Fin 5)).continuousAt.comp hMa.continuousAt).norm.eventually_lt
      continuousAt_const (by
        change ‖M z₀ 4‖ < 5/4
        rw [hM0]
        simpa [generationFlatToPhysical] using hz₀.2.2.trans_lt (show (1:ℝ) < 5/4 by norm_num))
  have hSmall (t : ℝ) (ht : 0 < t) : ∀ᶠ z in 𝓝 z₀, ‖hitBase c (M z)‖ < t := by
    simpa only [mem_ball,dist_zero_right] using hHitT.eventually (ball_mem_nhds (0 : MPt) ht)
  have hV : ∀ᶠ z in 𝓝 z₀, ‖hitBase c (M z)‖ < ρ ∧ ‖M z 3‖ < 3/2 ∧ ‖M z 4‖ < 3/2 := by
    filter_upwards [hSmall ρ hρ,h3,h4] with z ht ht3 ht4
    exact ⟨ht,ht3.trans (by norm_num),ht4.trans (by norm_num)⟩
  have hMap : ∀ᶠ z in 𝓝 z₀, ∀ l, AtlasInChart C.O (Q z) l →
      z ∈ S.2.1 I l ∧ S.2.2.1 I l z = y l z ∧
      atlasCoord C.phi (Q z) l = y l z ∧ C.alpha l (y l z) = k5AlphaCLM (y l z) := by
    filter_upwards [hX.eventually hK,hEq,h3,h4,(hOpen I).mem_nhds h0,
      hSmall _ (div_pos hFlow.1 (show (0:ℝ) < 5 by norm_num))] with z hk he h3z h4z hz' ht l hl
    have hw := hSelf hFlow hFlow.1 le_rfl hFlow.2.1 le_rfl hHit I (m := M z) ht h3z h4z
    have hi : AtlasSame (W.ray p 1).2.1 (W.ray p 1).2.2.1
        ((W.ray p 1).2.2.2.2.2.1 (E (X z)) (!I.2) (!I.1) (-(-M z 3),-(-M z 4)))
        (I,M z) := by
      rw [hRay,he,neg_neg,neg_neg]
      have hi' := hIdx
      have hdir : ((!I.2),(!I.1)) = c := hi'.symm
      have hfst := congrArg Prod.fst hdir
      have hsnd := congrArg Prod.snd hdir
      change (!I.2) = c.1 at hfst
      change (!I.1) = c.2 at hsnd
      rw [hfst,hsnd]
      exact ⟨hw.1,hw.2⟩
    have hY : atlasCoord C.phi (Q z) l ∈ S.1 l := by
      have hO : AtlasInChart S.2.1 (Q z) l := hSub _ _ hl
      rw [hRet.1]
      exact (hG.2.2.2.2.2.2.2.1.2.1 l _).2 (hG.2.2.2.2.2.2.2.1.2.2.2.2.1 _ _ hO)
    have hYD : atlasCoord C.phi (Q z) l ∈ B.D.chart l := by
      rw [← hG.1]
      exact hY
    have hq' := (hk I.2 I.1 (q z) l hl).1
    have hm' := mskMove hAtlas hR₀ hConj hN hG (fun t u hu => (hm t u hu).2.2.1)
      hz' hYD hi hq'
    refine ⟨hm'.1,hm'.2.1,hm'.2.2,?_⟩
    have hy' : atlasCoord C.phi (Q z) l = y l z := hm'.2.2
    rw [← hy',hRet.2.1]
    exact hN.1 l _ hY
  have ht : Tendsto h.base (𝓝 0) (𝓝 0) := by
    simpa only [hc.2.1] using hc.1.continuousAt.tendsto
  have hEt : Tendsto E (𝓝 0) (𝓝 0) := by
    simpa only [hE0] using hE.continuousAt.tendsto
  obtain ⟨t,hi₀,-⟩ := hc.2.2.2.1.2 (C.Q 0 I.2 I.1 (q z₀)) ⟨_,_,_,rfl⟩
  let i := t.1
  obtain ⟨l,j,hSlice⟩ := hSl.1 C D h hC.1 hC.2.2.2.2.1 hD hc I.2 I.1 (q z₀) i hi₀.1
  have hResult : ∀ᶠ z in 𝓝 z₀,
      E (X z) = hitBase c (M z) ∧ h.base (X z) = ψ (hitBase c (M z)) ∧
      Thm912SliceMatchV1 C D h I.2 I.1 i l j (X z) (q z) ∧
      AtlasInChart D.O (U z) j ∧
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (Q z) (U z) ∧
      AtlasMapsTo D.O D.phi C.O C.phi h.Vtgt h.fInv (U z) (Q z) := by
    filter_upwards [hEq,hXq.eventually hSlice,hX.eventually hK,hX.eventually hb.eventually_nhds,
      hX.eventually (ht.eventually hD.2.2.2),hX.eventually (mskSurj h.base hc.1 hc.2.2.1),
      hX.eventually hE.eventually_analyticAt,hX.eventually (hEt.eventually hψ.1.eventually_analyticAt),
      hX.eventually (hEt.eventually hψ.2.2.2),hX.eventually (hEt.eventually hFrame),hV]
      with z he hsl hk hbz hsky' hsur hEx hψx hpb hfr hv
    change h.base =ᶠ[𝓝 (X z)] ψ ∘ E at hbz
    have hb' : h.base (X z) = ψ (hitBase c (M z)) := hbz.self_of_nhds.trans (congrArg ψ he)
    have hk' := hk I.2 I.1 (q z) i hsl.1
    obtain ⟨a',b',q',hY,-,hKod⟩ := hNear' c (M z) hv
    have hrel := mskPull (C := C) (D := D) (h := h) (i := i)
      (A := fun x => A (s,x)) (F := W.frame p 1) (g := W.metric p 1)
      (G := fun x => G (s,x)) (U := U z) (σ := generationHilbertFrameSign i)
      (w := M z) hIdx he hfr hEx hψx hpb hbz hk'.2.1 hk'.2.2.2 ⟨a',b',q',hY,hKod⟩
    exact ⟨he,hb',hsl,mskMatch hInj hD hc hsky' hsur hsl hrel⟩
  constructor
  · have hs₀ := hResult.self_of_nhds
    refine ⟨i,l,j,⟨hs₀.2.2.1.2.1,hs₀.2.2.1.2.2.2.1,hs₀.2.2.2.1⟩,?_⟩
    filter_upwards [hResult] with z hz'
    exact ⟨hz'.1,hz'.2.1,hz'.2.2.1,hz'.2.2.2.2⟩
  intro L' j' hVal
  obtain ⟨hL',hV',hj'⟩ := hVal
  have hBig := hV.self_of_nhds
  have hLrg := (hLarge s hs c (M z₀) ⟨hBig.1.trans_le hρr,hBig.2⟩).2 j' hj'
  obtain ⟨hu,_,_,e,he⟩ := hLrg
  let H' := fun w => atlasCoord D.phi (H s c w) j'
  refine ⟨mskInj (H := H') (e := e) hMa hLa hL he,?_⟩
  have hValid : ∀ᶠ z in 𝓝 z₀, Valid L' j' z := by
    have hc₀ : AtlasInChart C.O (C.Q 0 I.2 I.1 (q z₀)) L' := by
      change AtlasInChart C.O (C.Q (X z₀) I.2 I.1 (q z₀)) L' at hL'
      rwa [hX0] at hL'
    have hV₀ : atlasCoord C.phi (C.Q 0 I.2 I.1 (q z₀)) L' ∈ h.Vsrc L' := by
      change atlasCoord C.phi (C.Q (X z₀) I.2 I.1 (q z₀)) L' ∈ h.Vsrc L' at hV'
      rwa [hX0] at hV'
    obtain ⟨hQ₀,hQd⟩ := (hChart _ _ _ _ _ _ _ hC.1).self_of_nhds I.2 I.1 (q z₀) L' hc₀
    have hQV := hQd.continuousAt.eventually_mem ((hc.2.2.2.1.1 L').1.mem_nhds hV₀)
    have hHM : ContinuousAt (fun z => (s,M z)) z₀ := continuousAt_const.prodMk hMa.continuousAt
    filter_upwards [hXq.eventually hQ₀,hXq.eventually hQV,hHM.tendsto.eventually hu] with z hq' hv' hj''
    exact ⟨hq',hv',hj''⟩
  have hRead : ∀ᶠ z in 𝓝 z₀,
      AtlasSame D.O D.phi (h.f (L',y L' z)) (U z) ∧
      AtlasInChart D.O (h.f (L',y L' z)) j' ∧
      atlasCoord D.phi (h.f (L',y L' z)) j' = F j' z := by
    filter_upwards [hValid,hMap,hResult] with z hv hm' hr
    have he' := mskImage hC.1 hD hc hr.2.2.2.2.1 hv.1 hv.2.1
    rw [(hm' L' hv.1).2.2.1] at he'
    exact ⟨he',mskRead hD.1 he' hv.2.2⟩
  let μ : H1PassiveParameterV1 m := (p,1)
  have hGerm := (hRayGerm hW hB μ ⟨hp,h1⟩ I L' z₀ hsky (hMap.self_of_nhds L' hL').1).1
  have hμ : ContinuousAt (fun z : P9Pt => (μ,z)) z₀ := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hValid,hMap,hResult,hRead.eventually_nhds,hV,
      hX.eventually (mskClock hC.1 hD hDT hc),hμ.tendsto.eventually hGerm]
    with z hv hm' hr hread hvz hclock hg
  have hread' := hread.self_of_nhds
  obtain ⟨hz',hφ,hy,hα⟩ := hm' L' hv.1
  have hVS : y L' z ∈ h.Vsrc L' := by rw [← hy]; exact hv.2.1
  refine ⟨hv,hz',hφ,hy,hVS,hread'.1,hread'.2.1,hread'.2.2,?_,?_⟩
  · obtain ⟨a',b',q',hU,hτ,-⟩ := hNear' c (M z) hvz
    have hU' : AtlasSame D.O D.phi (U z) (D.Q (h.base (X z)) a' b' q') := by
      rw [hr.2.1]
      exact hU
    have hτ' : τH s c (M z) j' = D.tau (h.base (X z)) a' b' q' j' := by
      rw [hr.2.1]
      exact hτ j' hv.2.2
    have ht' := hclock I.2 I.1 (q z) L' j' (U z) hr.2.2.2.2.1 hv.1 hv.2.1 hv.2.2 _ _ _ hU'
    change atlasCoord C.phi (C.Q (X z) I.2 I.1 (q z)) L' = y L' z at hy
    rw [hy] at ht'
    exact hτ'.trans ht'
  · have hfix : DifferentiableAt ℂ (fun t : P9Pt => (μ,t)) z :=
      (show AnalyticAt ℂ (fun t : P9Pt => (μ,t)) z from analyticAt_const.prod analyticAt_id).differentiableAt
    have hd : DifferentiableAt ℂ (y L') z := hg.2.2.2.1.differentiableAt.fun_comp' z hfix
    exact mskContact hC.1 hD hDα hc hVS hread'.2.1 hα hd hg.2.2.2.2.2.1
      hg.2.2.2.2.2.2.2.2 (hread.mono fun _ ht' => ht'.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
