module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.3b2b1b1 (`S_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1` from `s3-3b2b1b0`, `s3-3b2b1a0`,
and `s3-3b2b1a`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private abbrev S33b1b1Sky := ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1}) × ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1})
private lemma s33b1b1_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s33b1b1_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) := continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)
private lemma s33b1b1_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (s33b1b1_conjVec_invol p.1) (star_star p.2)
private lemma s33b1b1_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) := (s33b1b1_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
private lemma s33b1b1_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma s33b1b1_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩
private lemma s33b1b1_atlasSame_conj_iff {ι : Type} (C : CalibratedAffineTuple ι) (p q : ι × P9Pt) :
    AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi p q ↔ AtlasSame C.O C.phi (conjAtlasPt p) (conjAtlasPt q) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by have h := congrArg conjVec h2; simpa [conjCalibratedAffineTuple, conjAtlasPt, s33b1b1_conjVec_invol] using h⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by have h := congrArg conjVec h2; simpa [conjCalibratedAffineTuple, conjAtlasPt, s33b1b1_conjVec_invol] using h⟩
private lemma s33b1b1_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have f : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := by
    rintro x y u v (⟨rfl, rfl⟩ | ⟨hxy, hu, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hxy.symm, inv_ne_zero hu, (inv_inv u).symm⟩
  exact ⟨f h.1, f h.2⟩
private lemma s33b1b1_sky_same_coord {Lam : ℂ} {ι : Type} {Op : IndependentOperatorTuple ι}
    (hOp : IsIndependentOperatorObjectV2 Lam Op) {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ} (hP : P1P1Same a1 b1 z1 a2 b2 z2)
    (i : ι) (hIn : AtlasInChart Op.OY (Op.Q 0 a2 b2 z2) i) :
    AtlasInChart Op.OY (Op.Q 0 a1 b1 z1) i ∧ atlasCoord Op.phiY (Op.Q 0 a1 b1 z1) i = atlasCoord Op.phiY (Op.Q 0 a2 b2 z2) i := by
  have hA := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hC := (hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds).1
  have hTr := s33b1b1_atlasSame_trans hA (hC a1 b1 z1 a2 b2 z2 hP) (r := (i, atlasCoord Op.phiY (Op.Q 0 a2 b2 z2) i)) ⟨hIn, rfl⟩
  exact ⟨hTr.1, hTr.2⟩
private lemma s33b1b1_atlasMapsTo_conj_tgt {ι : Type} {Lam LamB : ℂ} {O1 O2 : IndependentOperatorTuple ι}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 LamB O2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → ι × P9Pt}
    {a1 b1 a2 b2 c1 d1 c2 d2 : Bool} {z1 z2 w1 w2 : ℂ × ℂ}
    (hP1 : P1P1Same a2 b2 z2 a1 b1 z1) (hP2 : P1P1Same c1 d1 w1 c2 d2 w2)
    (hM : AtlasMapsTo (opToCalibratedAffine O1).O (opToCalibratedAffine O1).phi
      (conjCalibratedAffineTuple (opToCalibratedAffine O2)).O (conjCalibratedAffineTuple (opToCalibratedAffine O2)).phi
      V f (O1.Q 0 a1 b1 z1) (conjAtlasPt (O2.Q 0 c1 d1 w1))) :
    AtlasMapsTo (opToCalibratedAffine O1).O (opToCalibratedAffine O1).phi
      (conjCalibratedAffineTuple (opToCalibratedAffine O2)).O (conjCalibratedAffineTuple (opToCalibratedAffine O2)).phi
      V f (O1.Q 0 a2 b2 z2) (conjAtlasPt (O2.Q 0 c2 d2 w2)) := by
  have hA1 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hA2 := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC1 := (hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds).1; have hC2 := (hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds).1
  obtain ⟨p₀, hS1, hV, hS2⟩ := hM
  refine ⟨p₀, s33b1b1_atlasSame_trans hA1 (hC1 _ _ _ _ _ _ hP1) hS1, hV, ?_⟩
  rw [s33b1b1_atlasSame_conj_iff] at hS2 ⊢
  have hInv : ∀ q : ι × P9Pt, conjAtlasPt (conjAtlasPt q) = q := fun q => Prod.ext rfl (s33b1b1_conjVec_invol q.2)
  rw [hInv] at hS2 ⊢; exact s33b1b1_atlasSame_trans hA2 hS2 (hC2 _ _ _ _ _ _ hP2)

private lemma s33b1b1_jointMod_mono {k : ℕ} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} {V : Set H3ModQ} {d : ℤ}
    {w : H1PassiveParameterV1 k → OpModSec} (hSub : Ω₁ ⊆ Ω₂)
    (h : h4JointModuleFamilyV1 Ω₂ V d w) : h4JointModuleFamilyV1 Ω₁ V d w :=
  ⟨fun p hp => h.1 p (hSub hp), fun r => (h.2.1 r).mono (Set.prod_mono hSub subset_rfl),
    fun K_p K_q hKpc hKps hKqc hKqs => h.2.2 K_p K_q hKpc (hKps.trans hSub) hKqc hKqs⟩

private lemma s33b1b1_sky_cover_shrink {k : ℕ} {ι : Type} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (p_c : H1PassiveParameterV1 k) (Ω_r : Set (H1PassiveParameterV1 k)) (hΩo : IsOpen Ω_r) (hp_c : p_c ∈ Ω_r)
    (skyRep : S33b1b1Sky → Bool × Bool × (ℂ × ℂ)) (i : ι) (y_c u_c : P9Pt) (r_sq r_sq_bar r_0 : ℝ) (hr_le : r_sq ≤ r_0)
    (Φ : H1PassiveParameterV1 k → P9Pt → P9Pt) (hΦ_an : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2) (Ω_r ×ˢ Metric.ball y_c r_0))
    (K : Set S33b1b1Sky) (hKc : IsCompact K)
    (hK : ∀ s ∈ K, AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball y_c r_sq ∧
      conjVec (Φ p_c (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) ∈ Metric.ball u_c r_sq_bar)
    (hCont : ∀ s₀, AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
      (∀ᶠ x : H1PassiveParameterV1 k × S33b1b1Sky in 𝓝 (p_c, s₀), AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
      ContinuousAt (fun x : H1PassiveParameterV1 k × S33b1b1Sky => atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) (p_c, s₀)) :
    ∃ Ω_w : Set (H1PassiveParameterV1 k), IsOpen Ω_w ∧ p_c ∈ Ω_w ∧ Ω_w ⊆ Ω_r ∧
      ∀ p ∈ Ω_w, ∀ s ∈ K, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball y_c r_sq ∧
        conjVec (Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) ∈ Metric.ball u_c r_sq_bar := by
  have hPt : ∀ s₀ : S33b1b1Sky, ∃ (U_p : Set (H1PassiveParameterV1 k)) (V_s : Set S33b1b1Sky),
      IsOpen U_p ∧ p_c ∈ U_p ∧ U_p ⊆ Ω_r ∧ IsOpen V_s ∧ s₀ ∈ V_s ∧
      (s₀ ∈ K → ∀ p ∈ U_p, ∀ s ∈ V_s, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball y_c r_sq ∧
        conjVec (Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) ∈ Metric.ball u_c r_sq_bar) := fun s₀ => by
    by_cases hs₀ : s₀ ∈ K
    · obtain ⟨hIn0, hB1, hB2⟩ := hK s₀ hs₀; obtain ⟨hEvIn, hC_coord⟩ := hCont s₀ hIn0
      have hC_Φ : ContinuousAt (fun x : H1PassiveParameterV1 k × S33b1b1Sky =>
          conjVec (Φ x.1 (atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i))) (p_c, s₀) :=
        s33b1b1_conjVec_cont.continuousAt.comp ((hΦ_an (p_c, _) ⟨hp_c, Metric.ball_subset_ball hr_le hB1⟩).continuousAt.comp
          (g := fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2)
          (f := fun x : H1PassiveParameterV1 k × S33b1b1Sky => (x.1, atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i))
          (continuousAt_fst.prodMk hC_coord))
      have hEv : ∀ᶠ x : H1PassiveParameterV1 k × S33b1b1Sky in 𝓝 p_c ×ˢ 𝓝 s₀,
          AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i ∧
          atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i ∈ Metric.ball y_c r_sq ∧
          conjVec (Φ x.1 (atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i)) ∈ Metric.ball u_c r_sq_bar := by
        rw [← nhds_prod_eq]
        exact hEvIn.and ((hC_coord.eventually (Metric.isOpen_ball.mem_nhds hB1)).and (hC_Φ.eventually (Metric.isOpen_ball.mem_nhds hB2)))
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hEv
      exact ⟨Ω_r ∩ interior {p | P p}, interior {s | Q s}, hΩo.inter isOpen_interior, ⟨hp_c, mem_interior_iff_mem_nhds.mpr hP⟩,
        fun _ h => h.1, isOpen_interior, mem_interior_iff_mem_nhds.mpr hQ, fun _ p hp s hs => hPQ (interior_subset (s := {p | P p}) hp.2) (interior_subset (s := {s | Q s}) hs)⟩
    · exact ⟨Ω_r, Set.univ, hΩo, hp_c, subset_rfl, isOpen_univ, trivial, fun hc => (hs₀ hc).elim⟩
  choose U_p V_s hUo hpU _ hVo hsV hUV using hPt
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hKc.elim_finite_subcover_image (fun s _ => hVo s) (fun s hs => Set.mem_biUnion hs (hsV s))
  exact ⟨Ω_r ∩ ⋂ s ∈ t, U_p s, hΩo.inter (ht_fin.isOpen_biInter fun s _ => hUo s), ⟨hp_c, Set.mem_iInter₂.mpr fun s _ => hpU s⟩,
    fun _ h => h.1, fun p hp s hs => by obtain ⟨s₀, hs₀t, hsV0⟩ := Set.mem_iUnion₂.mp (ht_cov hs); exact hUV s₀ (ht_sub hs₀t) p (Set.mem_iInter₂.mp hp.2 s₀ hs₀t) s hsV0⟩

private lemma s33b1b1_side_restrict
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {J_s J_o : H1PassiveParameterV1 k → CalibratedAffineHom ι ι}
    {Ω_big Ω_s : Set (H1PassiveParameterV1 k)} (hSub : Ω_s ⊆ Ω_big)
    {a1 a1' a2 a2' : ι} (ha1 : a1' = a1) (ha2 : a2' = a2)
    {ys yc us uc : P9Pt} (hy : ys = yc) (hu : us = uc)
    {r0 r0b rt rtb rov : ℝ}
    {Ph Phb : H1PassiveParameterV1 k → P9Pt → P9Pt} {cc ccb : H1PassiveParameterV1 k → P9Pt → ℂ}
    {Us Ut Ur Ui : Set F1PhasePt} {kq ki : H1PassiveParameterV1 k → F1ZSym → F1ZSym}
    (hRaw :
      let Cf := fun p : H1PassiveParameterV1 k => opToCalibratedAffine (O p.1 p.2)
      let CfBar := fun p : H1PassiveParameterV1 k => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
      let Φ_s := fun p => f1ContactSymplect (Ph p) (cc p)
      let ΦI_s := fun p => f1ContactSymplect (fun w => conjVec (Phb (h4ConjParamV1 p) (conjVec w))) (fun w => (cc p (conjVec (Phb (h4ConjParamV1 p) (conjVec w))))⁻¹)
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Ph q.1 q.2) (Ω_big ×ˢ Metric.ball ys r0) ∧
      (∀ p ∈ Ω_big, let pbar := h4ConjParamV1 p; let J_rev_orig := conjCalibratedAffineHom (J_o pbar)
        Metric.ball ys r0 ⊆ (O p.1 p.2).UY a1' ∧ h2ConicTube (p9ToH2Pt ys) r0 ⊆ (O p.1 p.2).UOp a1' ∧
        (∀ y ∈ Metric.closedBall ys rt, conjVec (Ph p y) ∈ Metric.ball us r0b) ∧
        (∀ y ∈ Metric.closedBall ys rov, conjVec (Ph p y) ∈ Metric.ball us rtb) ∧
        (∀ y ∈ Metric.ball ys r0,
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_s p).Vsrc (J_s p).f (a1', y) (a2', Ph p y) ∧
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi J_rev_orig.Vtgt J_rev_orig.fInv (a1', y) (a2', Ph p y) ∧
          cc p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Ph p y) (fderiv ℂ (Ph p) y v) = cc p y * p81ContactForm y v) ∧
          conjVec (Phb pbar (conjVec (Ph p y))) = y ∧ star (ccb pbar (conjVec (Ph p y))) * cc p y = 1)) ∧
      IsOpen Us ∧ f1IsConic Us ∧ Us ⊆ f1ConicSector ∧ IsOpen Ut ∧ f1IsConic Ut ∧ Ut ⊆ f1ConicSector ∧
      IsOpen Ur ∧ f1IsConic Ur ∧ Ur ⊆ Us ∧ IsOpen Ui ∧ f1IsConic Ui ∧ Ui ⊆ Ut ∧
      h2ConicTube (p9ToH2Pt ys) r0 ⊆ Ui ∧ h2ConicTube (p9ToH2Pt (conjVec us)) r0b ⊆ Ur ∧
      (∀ p ∈ Ω_big, Set.MapsTo (Φ_s p) Ut Us ∧ Set.MapsTo (ΦI_s p) Ur Ut ∧ Set.MapsTo (Φ_s p) Ui Ur ∧
        (∀ q ∈ Ut, ΦI_s p (Φ_s p q) = q) ∧ (∀ w ∈ Ur, Φ_s p (ΦI_s p w) = w) ∧
        f1IsSheafLocalOpMap Us Ut (kq p) (Φ_s p) ∧ f1IsSheafLocalOpMap Ut Ur (ki p) (ΦI_s p) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ Us → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur → V_rev ⊆ V_src → Set.MapsTo (Φ_s p) V_tgt V_src → Set.MapsTo (ΦI_s p) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (ki p (kq p P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ Ui → V_inv ⊆ V_tgt → Set.MapsTo (ΦI_s p) V_rev V_tgt → Set.MapsTo (Φ_s p) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kq p (ki p P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_big → IsOpen V_src → f1IsConic V_src → V_src ⊆ Us → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_s p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kq p (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_big → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur →
        (∀ p ∈ Ω'', Set.MapsTo (ΦI_s p) V_rev V_tgt) → f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => ki p (P p))))
    (hRoot : ∃ c_rt : α, F.base.rootAtlas.index c_rt = a1 ∧ ∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
      ∀ q : H3ModQ, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch a1).1 ((O p.1 p.2).modPatch a1).2 (q 0, q 1)) a1 →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch a1).1 ((O p.1 p.2).modPatch a1).2 (q 0, q 1)) a1 ∈ Metric.ball yc r0 → q ∈ F.base.rootAtlas.V c_rt) :
    let Cf := fun p : H1PassiveParameterV1 k => opToCalibratedAffine (O p.1 p.2)
    let CfBar := fun p : H1PassiveParameterV1 k => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
    let Φ_s := fun p => f1ContactSymplect (Ph p) (cc p)
    let ΦI_s := fun p => f1ContactSymplect (fun w => conjVec (Phb (h4ConjParamV1 p) (conjVec w))) (fun w => (cc p (conjVec (Phb (h4ConjParamV1 p) (conjVec w))))⁻¹)
    AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Ph q.1 q.2) (Ω_s ×ˢ Metric.ball yc r0) ∧
    (∀ p ∈ Ω_s, let pbar := h4ConjParamV1 p; let J_rev_orig := conjCalibratedAffineHom (J_o pbar)
      Metric.ball yc r0 ⊆ (O p.1 p.2).UY a1 ∧ h2ConicTube (p9ToH2Pt yc) r0 ⊆ (O p.1 p.2).UOp a1 ∧
      (∀ y ∈ Metric.closedBall yc rt, conjVec (Ph p y) ∈ Metric.ball uc r0b) ∧
      (∀ y ∈ Metric.closedBall yc rov, conjVec (Ph p y) ∈ Metric.ball uc rtb) ∧
      (∀ y ∈ Metric.ball yc r0,
        AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_s p).Vsrc (J_s p).f (a1, y) (a2, Ph p y) ∧
        AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi J_rev_orig.Vtgt J_rev_orig.fInv (a1, y) (a2, Ph p y) ∧
        cc p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Ph p y) (fderiv ℂ (Ph p) y v) = cc p y * p81ContactForm y v) ∧
        conjVec (Phb pbar (conjVec (Ph p y))) = y ∧ star (ccb pbar (conjVec (Ph p y))) * cc p y = 1)) ∧
    IsOpen Us ∧ f1IsConic Us ∧ Us ⊆ f1ConicSector ∧ IsOpen Ut ∧ f1IsConic Ut ∧ Ut ⊆ f1ConicSector ∧
    IsOpen Ur ∧ f1IsConic Ur ∧ Ur ⊆ Us ∧ IsOpen Ui ∧ f1IsConic Ui ∧ Ui ⊆ Ut ∧
    h2ConicTube (p9ToH2Pt yc) r0 ⊆ Ui ∧ h2ConicTube (p9ToH2Pt (conjVec uc)) r0b ⊆ Ur ∧
    (∀ p ∈ Ω_s, Set.MapsTo (Φ_s p) Ut Us ∧ Set.MapsTo (ΦI_s p) Ur Ut ∧ Set.MapsTo (Φ_s p) Ui Ur ∧
      (∀ q ∈ Ut, ΦI_s p (Φ_s p q) = q) ∧ (∀ w ∈ Ur, Φ_s p (ΦI_s p w) = w) ∧
      f1IsSheafLocalOpMap Us Ut (kq p) (Φ_s p) ∧ f1IsSheafLocalOpMap Ut Ur (ki p) (ΦI_s p) ∧
      (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ Us → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur → V_rev ⊆ V_src → Set.MapsTo (Φ_s p) V_tgt V_src → Set.MapsTo (ΦI_s p) V_rev V_tgt →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (ki p (kq p P)) P) ∧
      (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur →
        IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ Ui → V_inv ⊆ V_tgt → Set.MapsTo (ΦI_s p) V_rev V_tgt → Set.MapsTo (Φ_s p) V_inv V_rev →
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kq p (ki p P)) P)) ∧
    (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → V_src ⊆ Us → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut →
      (∀ p ∈ Ω'', Set.MapsTo (Φ_s p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kq p (P p))) ∧
    (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Ut → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ Ur →
      (∀ p ∈ Ω'', Set.MapsTo (ΦI_s p) V_rev V_tgt) → f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => ki p (P p))) ∧
    (∃ c_rt : α, F.base.rootAtlas.index c_rt = a1 ∧ ∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
      ∀ q : H3ModQ, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch a1).1 ((O p.1 p.2).modPatch a1).2 (q 0, q 1)) a1 →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch a1).1 ((O p.1 p.2).modPatch a1).2 (q 0, q 1)) a1 ∈ Metric.ball yc r0 → q ∈ F.base.rootAtlas.V c_rt) := by
  subst ha1; subst ha2; subst hy; subst hu
  rcases hRaw with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
  exact ⟨a1.mono (Set.prod_mono hSub subset_rfl), fun p hp => a2 p (hSub hp),
    a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    fun p hp => a17 p (hSub hp),
    fun Ω'' V_src V_tgt m P h1 h2 => a18 Ω'' V_src V_tgt m P h1 (h2.trans hSub),
    fun Ω'' V_tgt V_rev m P h1 h2 => a19 Ω'' V_tgt V_rev m P h1 (h2.trans hSub), hRoot⟩

private lemma s33b1b1_straight_restrict
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {pc : H1PassiveParameterV1 k} {Ω_big Ω_s : Set (H1PassiveParameterV1 k)} (hSub : Ω_s ⊆ Ω_big)
    {a1 : ι} {cst : α} (hIdx : F.base.rootAtlas.index cst = a1)
    {ys yc us uc : P9Pt} (hy : ys = yc) (hu : us = uc)
    {rt rsq rsqb : ℝ} {Ph Phb : H1PassiveParameterV1 k → P9Pt → P9Pt} {cc : H1PassiveParameterV1 k → P9Pt → ℂ}
    {kq ki : H1PassiveParameterV1 k → F1ZSym → F1ZSym} {qc qcb : H3ModQ}
    {rmod rmid rsqa rmodb rmidb rZm rThm rZmi rThmi rZsq rThsq rZmb rThmb rZmib rThmib : ℝ}
    {Urev Urevb : Set F1PhasePt}
    {pst psti pstb pstib : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
    {st sti stb stib : H1PassiveParameterV1 k → F1ZSym → F1ZSym}
    {is isi : H1PassiveParameterV1 k → OpModSec → OpModSec}
    {Vt1 Vs1 : Set H3ModQ} {rZt1 rTht1 rZs1 rThs1 : ℝ}
    {ch chi : H1PassiveParameterV1 k → H3ModQ → H3ModQ} {lm jj : H1PassiveParameterV1 k → H3ModQ → ℂ}
    {AA AAI : H1PassiveParameterV1 k → OpModSec → OpModSec}
    (hX : ∀ p ∈ Ω_big, (p, (0 : MPt)) ∈ F.base.rootAtlas.X cst ∧ (O p.1 p.2).modPatch (F.base.rootAtlas.index cst) = (O pc.1 pc.2).modPatch (F.base.rootAtlas.index cst))
    (hAng : 0 < rsqa ∧ rsqa < rmid ∧ rmid < rmod ∧ Metric.ball qc rmod ⊆ F.base.rootAtlas.V cst)
    (hZ : 0 < rZsq ∧ rZsq ≤ rZmi ∧ rZmi ≤ rZm ∧ rZm ≤ rZt1)
    (hTh : 0 < rThsq ∧ rThsq ≤ rThmi ∧ rThmi ≤ rThm ∧ rThm ≤ rTht1)
    (hZb : rZmb ≤ rZs1 ∧ rThmb ≤ rThs1)
    (hU1 : IsOpen Urev) (hU2 : f1IsConic Urev) (hU3 : Urev ⊆ h2ConicTube (p9ToH2Pt ys) rt)
    (hAn1 : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => pst x.1 x.2) (Ω_big ×ˢ h3Tube (Metric.ball qc rmod) rZm rThm))
    (hAn2 : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => psti x.1 x.2) (Ω_big ×ˢ Urev))
    (hStAn : ∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_big → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp (F.base.rootAtlas.index cst)) →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (Metric.ball qc rmod) rZm rThm → (∀ p ∈ Ω'', Set.MapsTo (pst p) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => st p (P p)))
    (hStFib : ∀ p ∈ Ω_big,
      let σ := (O pc.1 pc.2).modPatch (F.base.rootAtlas.index cst)
      let i' := F.base.rootAtlas.index cst
      H1ChosenStraighteningV1 (O p.1 p.2) 0 i' (qc 0, qc 1) (Metric.ball qc rmod) rZm rThm (pst p) (st p) (is p) (isi p) ∧
      Set.MapsTo (pst p) (h3Tube (Metric.ball qc rmod) rZm rThm) Urev ∧
      Set.MapsTo (pst p) (h3Tube (Metric.ball qc rsqa) rZsq rThsq) (h2ConicTube (p9ToH2Pt ys) rsq) ∧
      (∀ pt ∈ h3Tube (Metric.ball qc rmod) rZm rThm, psti p (pst p pt) = pt) ∧ (∀ z ∈ Urev, pst p (psti p z) = z) ∧
      (∀ z ∈ Urev, ∀ c' : ℂ, c' ≠ 0 → psti p (z.1, c' • z.2) = ((psti p z).1, c' • (psti p z).2)) ∧
      f1IsSheafLocalOpMap (h3Tube (Metric.ball qc rmod) rZm rThm) (Urev ∩ psti p ⁻¹' h3Tube (Metric.ball qc rmod) rZm rThm) (sti p) (psti p) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Metric.ball qc rmod) rZm rThm → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st p (sti p Q)) Q) ∧
      (∀ q ∈ Metric.ball qc rmod, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) i' ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) i' ∈ Metric.ball ys rt) ∧
      (∀ q ∈ Metric.ball qc rsqa,
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) i' ∈ Metric.ball ys rsq ∧
        conjVec (Ph p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) i')) ∈ Metric.ball us rsqb) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball qc rmod → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
        ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (is p v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard cst (p, (0 : MPt)) v) pt.1 pt.2) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball qc rmod → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
        ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard cst (p, (0 : MPt)) (isi p w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2))
    (hRaw :
      let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
      let swapConjPhase : F1PhasePt → F1PhasePt := fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])
      let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
      let Vm := Metric.ball qc rmod; let Vmi := Metric.ball qc rmid; let Vsq := Metric.ball qc rsqa
      let Vmb := Metric.ball qcb rmodb; let Vmib := Metric.ball qcb rmidb
      let Φ_s := fun p => f1ContactSymplect (Ph p) (cc p)
      let ΦI_s := fun p => f1ContactSymplect (fun w => conjVec (Phb (h4ConjParamV1 p) (conjVec w))) (fun w => (cc p (conjVec (Phb (h4ConjParamV1 p) (conjVec w))))⁻¹)
      let Φ_st := fun p pt => swapConjPhase (pstib (h4ConjParamV1 p) (g5ConjPhasePt (Φ_s p (pst p pt))))
      let Φ_stI := fun p z => psti p (ΦI_s p (g5ConjPhasePt (pstb (h4ConjParamV1 p) (swapConjPhase z))))
      let ψ_st := fun p S => st p (kq p (f1ZConj (stib (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
      let ψ_stI := fun p T => h4LinearBaseOp swapM (f1ZConj (stb (h4ConjParamV1 p) (f1ZConj (ki p (sti p T)))))
      IsOpen Vt1 ∧ Vm ⊆ Vt1 ∧ IsOpen Vs1 ∧ conjAng ⁻¹' Vmb ⊆ Vs1 ∧ 0 < rZt1 ∧ 0 < rTht1 ∧ 0 < rZs1 ∧ 0 < rThs1 ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_st x.1 x.2) (Ω_big ×ˢ h3Tube Vt1 rZt1 rTht1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stI x.1 x.2) (Ω_big ×ˢ h3Tube Vs1 rZs1 rThs1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => ch x.1 x.2) (Ω_big ×ˢ Vt1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => chi x.1 x.2) (Ω_big ×ˢ Vs1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => jj x.1 x.2) (Ω_big ×ˢ Vt1) ∧
      h4JointModuleFamilyV1 Ω_big Vt1 0 (fun p => AA p opModGen0) ∧
      (∀ p ∈ Ω_big,
        Set.MapsTo (fun pt => Φ_s p (pst p pt)) (h3Tube Vmi rZmi rThmi) (f1ConjPhaseSet Urevb) ∧
        Set.MapsTo (ch p) Vmi (conjAng ⁻¹' Vmb) ∧
        Set.MapsTo (Φ_st p) (h3Tube Vmi rZmi rThmi) (h3Tube (conjAng ⁻¹' Vmb) rZmb rThmb) ∧
        Set.MapsTo (ch p) Vsq (conjAng ⁻¹' Vmib) ∧
        Set.MapsTo (Φ_st p) (h3Tube Vsq rZsq rThsq) (h3Tube (conjAng ⁻¹' Vmib) rZmib rThmib) ∧
        (∀ q ∈ Vt1, ch p q ∈ Vs1 ∧ chi p (ch p q) = q ∧ lm p q ≠ 0 ∧ jj p q ≠ 0 ∧
          (jj p q) ^ 2 = (fderiv ℂ (fun w => ch p w 0) q ![1, 0] * fderiv ℂ (fun w => ch p w 1) q ![0, 1] -
            fderiv ℂ (fun w => ch p w 0) q ![0, 1] * fderiv ℂ (fun w => ch p w 1) q ![1, 0]) ∧
          ∀ t : ℂ, t ≠ 0 → Φ_st p (![0, q 0, q 1], ![t, 0, 0]) = (![0, ch p q 0, ch p q 1], ![lm p q * t, 0, 0])) ∧
        Set.MapsTo (Φ_st p) (h3Tube Vt1 rZt1 rTht1) (h3Tube Vs1 rZs1 rThs1) ∧
        (∀ pt ∈ h3Tube Vt1 rZt1 rTht1, Φ_stI p (Φ_st p pt) = pt) ∧
        (∀ pt ∈ h3Tube Vt1 rZt1 rTht1, ∀ c' : ℂ, c' ≠ 0 → Φ_st p (pt.1, c' • pt.2) = ((Φ_st p pt).1, c' • (Φ_st p pt).2)) ∧
        (∀ z ∈ h3Tube Vs1 rZs1 rThs1, Φ_st p (Φ_stI p z) = z) ∧
        (∀ pt ∈ h1SymbolCone Vt1, opModPrincipal 0 (AA p opModGen0) pt.1 pt.2 = jj p ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 →
          0 < rZ1 → rZ1 ≤ rZs1 → 0 < rTh1 → rTh1 ≤ rThs1 → 0 < rZ2 → rZ2 ≤ rZt1 → 0 < rTh2 → rTh2 ≤ rTht1 →
          Set.MapsTo (ch p) V2 V1 → Set.MapsTo (Φ_st p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψ_st p) (AA p)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 →
          0 < rZ1 → rZ1 ≤ rZs1 → 0 < rTh1 → rTh1 ≤ rThs1 → 0 < rZ2 → rZ2 ≤ rZt1 → 0 < rTh2 → rTh2 ≤ rTht1 →
          Set.MapsTo (chi p) V1 V2 → Set.MapsTo (Φ_stI p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψ_stI p) (AAI p)) ∧
        (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 → Set.MapsTo (ch p) V2 V1 → Set.MapsTo (chi p) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AAI p (AA p v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (AA p (AAI p w)) w))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_big → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Vs1 rZs1 rThs1 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vt1 rZt1 rTht1 → (∀ p ∈ Ω'', Set.MapsTo (Φ_st p) V2 V1) →
        f4FamilyIsAnalytic m Ω'' V1 P → f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_st p (P p)))) :
    let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    let swapConjPhase : F1PhasePt → F1PhasePt := fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])
    let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
    let Vm := Metric.ball qc rmod; let Vmi := Metric.ball qc rmid; let Vsq := Metric.ball qc rsqa
    let Vmb := Metric.ball qcb rmodb; let Vmib := Metric.ball qcb rmidb
    let Φ_s := fun p => f1ContactSymplect (Ph p) (cc p)
    let ΦI_s := fun p => f1ContactSymplect (fun w => conjVec (Phb (h4ConjParamV1 p) (conjVec w))) (fun w => (cc p (conjVec (Phb (h4ConjParamV1 p) (conjVec w))))⁻¹)
    let Φ_st := fun p pt => swapConjPhase (pstib (h4ConjParamV1 p) (g5ConjPhasePt (Φ_s p (pst p pt))))
    let Φ_stI := fun p z => psti p (ΦI_s p (g5ConjPhasePt (pstb (h4ConjParamV1 p) (swapConjPhase z))))
    let ψ_st := fun p S => st p (kq p (f1ZConj (stib (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
    let ψ_stI := fun p T => h4LinearBaseOp swapM (f1ZConj (stb (h4ConjParamV1 p) (f1ZConj (ki p (sti p T)))))
    F.base.rootAtlas.index cst = a1 ∧
    (∀ p ∈ Ω_s, (p, (0 : MPt)) ∈ F.base.rootAtlas.X cst ∧ (O p.1 p.2).modPatch a1 = (O pc.1 pc.2).modPatch a1) ∧
    (0 < rsqa ∧ rsqa < rmid ∧ rmid < rmod ∧ Vm ⊆ F.base.rootAtlas.V cst) ∧
    (0 < rZsq ∧ rZsq ≤ rZmi ∧ rZmi ≤ rZm ∧ rZm ≤ rZt1) ∧
    (0 < rThsq ∧ rThsq ≤ rThmi ∧ rThmi ≤ rThm ∧ rThm ≤ rTht1) ∧
    (rZmb ≤ rZs1 ∧ rThmb ≤ rThs1) ∧
    IsOpen Urev ∧ f1IsConic Urev ∧ Urev ⊆ h2ConicTube (p9ToH2Pt yc) rt ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => pst x.1 x.2) (Ω_s ×ˢ h3Tube Vm rZm rThm) ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => psti x.1 x.2) (Ω_s ×ˢ Urev) ∧
    (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp a1) →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube Vm rZm rThm → (∀ p ∈ Ω'', Set.MapsTo (pst p) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => st p (P p))) ∧
    (∀ p ∈ Ω_s,
      H1ChosenStraighteningV1 (O p.1 p.2) 0 a1 (qc 0, qc 1) Vm rZm rThm (pst p) (st p) (is p) (isi p) ∧
      Set.MapsTo (pst p) (h3Tube Vm rZm rThm) Urev ∧
      Set.MapsTo (pst p) (h3Tube Vsq rZsq rThsq) (h2ConicTube (p9ToH2Pt yc) rsq) ∧
      (∀ pt ∈ h3Tube Vm rZm rThm, psti p (pst p pt) = pt) ∧ (∀ z ∈ Urev, pst p (psti p z) = z) ∧
      (∀ z ∈ Urev, ∀ c' : ℂ, c' ≠ 0 → psti p (z.1, c' • z.2) = ((psti p z).1, c' • (psti p z).2)) ∧
      f1IsSheafLocalOpMap (h3Tube Vm rZm rThm) (Urev ∩ psti p ⁻¹' h3Tube Vm rZm rThm) (sti p) (psti p) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vm rZm rThm → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st p (sti p Q)) Q) ∧
      (∀ q ∈ Vm, let σ := (O p.1 p.2).modPatch a1; AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1 ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1 ∈ Metric.ball yc rt) ∧
      (∀ q ∈ Vsq, let σ := (O p.1 p.2).modPatch a1
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1 ∈ Metric.ball yc rsq ∧
        conjVec (Ph p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) a1)) ∈ Metric.ball uc rsqb) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Vm → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
        ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (is p v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard cst (p, (0 : MPt)) v) pt.1 pt.2) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Vm → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
        ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard cst (p, (0 : MPt)) (isi p w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2)) ∧
    IsOpen Vt1 ∧ Vm ⊆ Vt1 ∧ IsOpen Vs1 ∧ conjAng ⁻¹' Vmb ⊆ Vs1 ∧ 0 < rZt1 ∧ 0 < rTht1 ∧ 0 < rZs1 ∧ 0 < rThs1 ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_st x.1 x.2) (Ω_s ×ˢ h3Tube Vt1 rZt1 rTht1) ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stI x.1 x.2) (Ω_s ×ˢ h3Tube Vs1 rZs1 rThs1) ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => ch x.1 x.2) (Ω_s ×ˢ Vt1) ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => chi x.1 x.2) (Ω_s ×ˢ Vs1) ∧
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => jj x.1 x.2) (Ω_s ×ˢ Vt1) ∧
    h4JointModuleFamilyV1 Ω_s Vt1 0 (fun p => AA p opModGen0) ∧
    (∀ p ∈ Ω_s,
      Set.MapsTo (fun pt => Φ_s p (pst p pt)) (h3Tube Vmi rZmi rThmi) (f1ConjPhaseSet Urevb) ∧
      Set.MapsTo (ch p) Vmi (conjAng ⁻¹' Vmb) ∧
      Set.MapsTo (Φ_st p) (h3Tube Vmi rZmi rThmi) (h3Tube (conjAng ⁻¹' Vmb) rZmb rThmb) ∧
      Set.MapsTo (ch p) Vsq (conjAng ⁻¹' Vmib) ∧
      Set.MapsTo (Φ_st p) (h3Tube Vsq rZsq rThsq) (h3Tube (conjAng ⁻¹' Vmib) rZmib rThmib) ∧
      (∀ q ∈ Vt1, ch p q ∈ Vs1 ∧ chi p (ch p q) = q ∧ lm p q ≠ 0 ∧ jj p q ≠ 0 ∧
        (jj p q) ^ 2 = (fderiv ℂ (fun w => ch p w 0) q ![1, 0] * fderiv ℂ (fun w => ch p w 1) q ![0, 1] -
          fderiv ℂ (fun w => ch p w 0) q ![0, 1] * fderiv ℂ (fun w => ch p w 1) q ![1, 0]) ∧
        ∀ t : ℂ, t ≠ 0 → Φ_st p (![0, q 0, q 1], ![t, 0, 0]) = (![0, ch p q 0, ch p q 1], ![lm p q * t, 0, 0])) ∧
      Set.MapsTo (Φ_st p) (h3Tube Vt1 rZt1 rTht1) (h3Tube Vs1 rZs1 rThs1) ∧
      (∀ pt ∈ h3Tube Vt1 rZt1 rTht1, Φ_stI p (Φ_st p pt) = pt) ∧
      (∀ pt ∈ h3Tube Vt1 rZt1 rTht1, ∀ c' : ℂ, c' ≠ 0 → Φ_st p (pt.1, c' • pt.2) = ((Φ_st p pt).1, c' • (Φ_st p pt).2)) ∧
      (∀ z ∈ h3Tube Vs1 rZs1 rThs1, Φ_st p (Φ_stI p z) = z) ∧
      (∀ pt ∈ h1SymbolCone Vt1, opModPrincipal 0 (AA p opModGen0) pt.1 pt.2 = jj p ![pt.1.1, pt.1.2]) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 →
        0 < rZ1 → rZ1 ≤ rZs1 → 0 < rTh1 → rTh1 ≤ rThs1 → 0 < rZ2 → rZ2 ≤ rZt1 → 0 < rTh2 → rTh2 ≤ rTht1 →
        Set.MapsTo (ch p) V2 V1 → Set.MapsTo (Φ_st p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψ_st p) (AA p)) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 →
        0 < rZ1 → rZ1 ≤ rZs1 → 0 < rTh1 → rTh1 ≤ rThs1 → 0 < rZ2 → rZ2 ≤ rZt1 → 0 < rTh2 → rTh2 ≤ rTht1 →
        Set.MapsTo (chi p) V1 V2 → Set.MapsTo (Φ_stI p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψ_stI p) (AAI p)) ∧
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ Vs1 → IsOpen V2 → V2 ⊆ Vt1 → Set.MapsTo (ch p) V2 V1 → Set.MapsTo (chi p) V1 V2 →
        (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AAI p (AA p v)) v) ∧
        (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (AA p (AAI p w)) w))) ∧
    (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_s → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Vs1 rZs1 rThs1 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Vt1 rZt1 rTht1 → (∀ p ∈ Ω'', Set.MapsTo (Φ_st p) V2 V1) →
      f4FamilyIsAnalytic m Ω'' V1 P → f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_st p (P p))) := by
  subst hIdx; subst hy; subst hu
  rcases hRaw with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16⟩
  refine ⟨rfl, fun p hp => hX p (hSub hp), hAng, hZ, hTh, hZb, hU1, hU2, hU3,
    hAn1.mono (Set.prod_mono hSub subset_rfl), hAn2.mono (Set.prod_mono hSub subset_rfl),
    fun Ω'' V_src V_tgt m P b1 b2 => hStAn Ω'' V_src V_tgt m P b1 (b2.trans hSub),
    fun p hp => ?_,
    v1, v2, v3, v4, v5, v6, v7, v8, v9.mono (Set.prod_mono hSub subset_rfl), v10.mono (Set.prod_mono hSub subset_rfl),
    v11.mono (Set.prod_mono hSub subset_rfl), v12.mono (Set.prod_mono hSub subset_rfl), v13.mono (Set.prod_mono hSub subset_rfl),
    s33b1b1_jointMod_mono hSub v14, fun p hp => v15 p (hSub hp),
    fun Ω'' V1 V2 m P b1 b2 => v16 Ω'' V1 V2 m P b1 (b2.trans hSub)⟩
  rcases hStFib p (hSub hp) with ⟨sf1, sf2, sf3, sf4, sf5, sf6, sf7, sf8, sf9, sf10, sf11, sf12⟩
  have hmp := (hX p (hSub hp)).2
  exact ⟨sf1, sf2, sf3, sf4, sf5, sf6, sf7, sf8,
    fun q hq => by dsimp only; rw [hmp]; exact sf9 q hq,
    fun q hq => by dsimp only; rw [hmp]; exact sf10 q hq,
    sf11, sf12⟩

private lemma s33b1b1_clause1 :
    ∀ {k : ℕ} {ι : Type} [Fintype ι]
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      (Ω_u : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k),
      IsOpen Ω_u → p_c ∈ Ω_u →
      IsIndependentOperatorObjectV2 (L p_c.1 p_c.2) (O p_c.1 p_c.2) →
      (∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₁, y₁) ((O p_c.1 p_c.2).Q 0 b c w)) →
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₂, y₂) ((O p_c.1 p_c.2).Q 0 b c w)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω_u ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
          Filter.Tendsto ps Filter.atTop (nhds p_c) ∧ Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p_c.1 p_c.2).OY i₁ i₂ ∧ (O p_c.1 p_c.2).phiY i₁ i₂ y₁ = y₂) →
      ∀ (skyRep : S33b1b1Sky → Bool × Bool × (ℂ × ℂ)) (skyPt : Bool → Bool → ℂ × ℂ → S33b1b1Sky),
      (∀ s, skyPt (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 = s) →
      (∀ a1 b1 z1 a2 b2 z2, P1P1Same a1 b1 z1 a2 b2 z2 → skyPt a1 b1 z1 = skyPt a2 b2 z2) →
      IsCompact (Set.univ : Set S33b1b1Sky) →
      ∀ (K_c : ι → Set S33b1b1Sky), (∀ i, IsClosed (K_c i)) → (Set.univ ⊆ ⋃ i : ι, K_c i) →
      (∀ i s, s ∈ K_c i → AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) →
      (∀ i s₀, AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
        (∀ᶠ x : H1PassiveParameterV1 k × S33b1b1Sky in 𝓝 (p_c, s₀), AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × S33b1b1Sky => atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) (p_c, s₀)) →
      ∀ (δ_op : ℝ), 0 < δ_op →
      ∃ (Ω_sep : Set (H1PassiveParameterV1 k)) (r_sep : ℝ),
        IsOpen Ω_sep ∧ p_c ∈ Ω_sep ∧ Ω_sep ⊆ Ω_u ∧ 0 < r_sep ∧
        ∀ (i₁ i₂ : ι) (s₁ s₂ : S33b1b1Sky), s₁ ∈ K_c i₁ → s₂ ∈ K_c i₂ → δ_op ≤ dist s₁ s₂ →
          let z₁ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁
          let z₂ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂).1 (skyRep s₂).2.1 (skyRep s₂).2.2) i₂
          ∀ p ∈ Ω_sep, ∀ y ∈ Metric.ball z₁ r_sep,
            y ∈ (O p.1 p.2).OY i₁ i₂ → (O p.1 p.2).phiY i₁ i₂ y ∉ Metric.ball z₂ r_sep := by
  intro k ι _ L O Ω_u p_c hΩuo hpc hOp_c hHaus skyRep skyPt hSkyId hSkySame hCompY K_c hKcl hKcov hKmem hCont δ_op hδ
  obtain ⟨r_u, hr_u, hBu_sub⟩ := Metric.isOpen_iff.mp hΩuo p_c hpc
  have hPair : ∀ pq : ι × ι, ∃ r > 0, r ≤ r_u ∧
      ∀ s₁ s₂ : S33b1b1Sky, s₁ ∈ K_c pq.1 → s₂ ∈ K_c pq.2 → δ_op ≤ dist s₁ s₂ →
        let z₁ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) pq.1
        let z₂ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂).1 (skyRep s₂).2.1 (skyRep s₂).2.2) pq.2
        ∀ p ∈ Metric.ball p_c r, ∀ y ∈ Metric.ball z₁ r,
          y ∈ (O p.1 p.2).OY pq.1 pq.2 → (O p.1 p.2).phiY pq.1 pq.2 y ∉ Metric.ball z₂ r := by
    rintro ⟨i₁, i₂⟩; by_contra hNo; dsimp only at hNo; push Not at hNo
    have hSeq : ∀ m : ℕ, ∃ (s₁ s₂ : S33b1b1Sky) (p : H1PassiveParameterV1 k) (y : P9Pt),
        s₁ ∈ K_c i₁ ∧ s₂ ∈ K_c i₂ ∧ δ_op ≤ dist s₁ s₂ ∧ p ∈ Metric.ball p_c (min r_u (1 / (m + 1 : ℝ))) ∧
        y ∈ Metric.ball (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁) (min r_u (1 / (m + 1 : ℝ))) ∧
        y ∈ (O p.1 p.2).OY i₁ i₂ ∧
        (O p.1 p.2).phiY i₁ i₂ y ∈ Metric.ball (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂).1 (skyRep s₂).2.1 (skyRep s₂).2.2) i₂) (min r_u (1 / (m + 1 : ℝ))) :=
      fun m => by
        obtain ⟨s₁, s₂, h1, h2, h3, p, hp, y, hy, h4, h5⟩ := hNo (min r_u (1 / (m + 1 : ℝ))) (lt_min hr_u (by positivity)) (min_le_left _ _)
        exact ⟨s₁, s₂, p, y, h1, h2, h3, hp, hy, h4, h5⟩
    choose s₁ s₂ ps ys hs1 hs2 hdist hpB hy1B hOY hy2B using hSeq
    let Z : Set (S33b1b1Sky × S33b1b1Sky) := {x | x.1 ∈ K_c i₁ ∧ x.2 ∈ K_c i₂ ∧ δ_op ≤ dist x.1 x.2}
    have hZ_comp : IsCompact Z := (hCompY.prod hCompY).of_isClosed_subset
      (((hKcl i₁).preimage continuous_fst).inter (((hKcl i₂).preimage continuous_snd).inter (isClosed_le continuous_const (continuous_fst.dist continuous_snd))))
      (fun _ _ => ⟨trivial, trivial⟩)
    obtain ⟨⟨s₁s, s₂s⟩, ⟨hs1s, hs2s, hds⟩, φ, hφ_mono, hφ_lim⟩ := hZ_comp.tendsto_subseq (x := fun m => (s₁ m, s₂ m)) (fun m => ⟨hs1 m, hs2 m, hdist m⟩)
    have hInv0 : Filter.Tendsto (fun m : ℕ => (1 / ((φ m : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hpLim : Filter.Tendsto (fun m => ps (φ m)) Filter.atTop (nhds p_c) := by
      rw [Metric.tendsto_nhds]; intro ε hε; filter_upwards [hInv0.eventually (gt_mem_nhds hε)] with m hm
      exact lt_of_lt_of_le (Metric.mem_ball.mp (hpB (φ m))) ((min_le_right _ _).trans hm.le) |>.trans_le le_rfl
    have hz1Lim := ((hCont i₁ s₁s (hKmem i₁ s₁s hs1s)).2.comp (f := fun s : S33b1b1Sky => (p_c, s)) (continuousAt_const.prodMk continuousAt_id)).tendsto.comp (continuous_fst.continuousAt.tendsto.comp hφ_lim)
    have hz2Lim := ((hCont i₂ s₂s (hKmem i₂ s₂s hs2s)).2.comp (f := fun s : S33b1b1Sky => (p_c, s)) (continuousAt_const.prodMk continuousAt_id)).tendsto.comp (continuous_snd.continuousAt.tendsto.comp hφ_lim)
    have hy1Lim : Filter.Tendsto (fun m => ys (φ m)) Filter.atTop
        (nhds (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁s).1 (skyRep s₁s).2.1 (skyRep s₁s).2.2) i₁)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hInv0.eventually (gt_mem_nhds (half_pos hε)), (Metric.tendsto_nhds.mp hz1Lim) (ε / 2) (half_pos hε)] with m hm1 hm2
      have hm1' : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := hm1
      have hm2' : dist (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep (s₁ (φ m))).1 (skyRep (s₁ (φ m))).2.1 (skyRep (s₁ (φ m))).2.2) i₁) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁s).1 (skyRep s₁s).2.1 (skyRep s₁s).2.2) i₁) < ε / 2 := hm2
      have h1 : dist (ys (φ m)) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep (s₁ (φ m))).1 (skyRep (s₁ (φ m))).2.1 (skyRep (s₁ (φ m))).2.2) i₁) < 1 / ((φ m : ℝ) + 1) :=
        lt_of_lt_of_le (Metric.mem_ball.mp (hy1B (φ m))) (min_le_right _ _)
      have h2 := dist_triangle (ys (φ m)) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep (s₁ (φ m))).1 (skyRep (s₁ (φ m))).2.1 (skyRep (s₁ (φ m))).2.2) i₁) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁s).1 (skyRep s₁s).2.1 (skyRep s₁s).2.2) i₁)
      linarith
    have hy2Lim : Filter.Tendsto (fun m => (O (ps (φ m)).1 (ps (φ m)).2).phiY i₁ i₂ (ys (φ m))) Filter.atTop
        (nhds (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂s).1 (skyRep s₂s).2.1 (skyRep s₂s).2.2) i₂)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hInv0.eventually (gt_mem_nhds (half_pos hε)), (Metric.tendsto_nhds.mp hz2Lim) (ε / 2) (half_pos hε)] with m hm1 hm2
      have hm1' : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := hm1
      have hm2' : dist (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep (s₂ (φ m))).1 (skyRep (s₂ (φ m))).2.1 (skyRep (s₂ (φ m))).2.2) i₂) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂s).1 (skyRep s₂s).2.1 (skyRep s₂s).2.2) i₂) < ε / 2 := hm2
      have h1 : dist ((O (ps (φ m)).1 (ps (φ m)).2).phiY i₁ i₂ (ys (φ m))) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep (s₂ (φ m))).1 (skyRep (s₂ (φ m))).2.1 (skyRep (s₂ (φ m))).2.2) i₂) < 1 / ((φ m : ℝ) + 1) :=
        lt_of_lt_of_le (Metric.mem_ball.mp (hy2B (φ m))) (min_le_right _ _)
      have h2 := dist_triangle ((O (ps (φ m)).1 (ps (φ m)).2).phiY i₁ i₂ (ys (φ m))) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep (s₂ (φ m))).1 (skyRep (s₂ (φ m))).2.1 (skyRep (s₂ (φ m))).2.2) i₂) (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂s).1 (skyRep s₂s).2.1 (skyRep s₂s).2.2) i₂)
      linarith
    have hA_c := hOp_c.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hIn1 := hKmem i₁ s₁s hs1s; have hIn2 := hKmem i₂ s₂s hs2s
    obtain ⟨hOY_c, hPhi_c⟩ := hHaus i₁ i₂ _ _
      ⟨(skyRep s₁s).1, (skyRep s₁s).2.1, (skyRep s₁s).2.2, s33b1b1_atlasSame_symm hA_c ⟨hIn1, rfl⟩⟩
      ⟨(skyRep s₂s).1, (skyRep s₂s).2.1, (skyRep s₂s).2.2, s33b1b1_atlasSame_symm hA_c ⟨hIn2, rfl⟩⟩
      ⟨fun m => ps (φ m), fun m => ys (φ m), fun m => ⟨hBu_sub (Metric.ball_subset_ball (min_le_left _ _) (hpB (φ m))), hOY (φ m)⟩, hpLim, hy1Lim, hy2Lim⟩
    let z₁ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁s).1 (skyRep s₁s).2.1 (skyRep s₁s).2.2) i₁
    let z₂ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂s).1 (skyRep s₂s).2.1 (skyRep s₂s).2.2) i₂
    have hS1 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁s).1 (skyRep s₁s).2.1 (skyRep s₁s).2.2) (i₁, z₁) := ⟨hIn1, rfl⟩
    have hS2 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₁, z₁) (i₂, z₂) := ⟨hOY_c, hPhi_c⟩
    have hS3 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₂s).1 (skyRep s₂s).2.1 (skyRep s₂s).2.2) (i₂, z₂) := ⟨hIn2, rfl⟩
    have hSameQ := s33b1b1_atlasSame_trans hA_c hS1 (s33b1b1_atlasSame_trans hA_c hS2 (s33b1b1_atlasSame_symm hA_c hS3))
    have hEqS : s₁s = s₂s := by rw [← hSkyId s₁s, ← hSkyId s₂s]; exact hSkySame _ _ _ _ _ _ ((hOp_c.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds).2.1.1 _ _ _ _ _ _ hSameQ)
    rw [hEqS, dist_self] at hds; linarith
  choose r_pq hr_pq hru_pq hSep_pq using hPair
  have h0 : S33b1b1Sky := (⟨(1, 0), by simp⟩, ⟨(1, 0), by simp⟩); obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hKcov (Set.mem_univ h0))
  have hNe : (Finset.univ : Finset (ι × ι)).Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
  let r_sep : ℝ := (Finset.univ : Finset (ι × ι)).inf' hNe r_pq
  have hr_sep_pos : 0 < r_sep := (Finset.lt_inf'_iff hNe).mpr fun pq _ => hr_pq pq
  have hr_sep_le : ∀ pq, r_sep ≤ r_pq pq := fun pq => Finset.inf'_le r_pq (Finset.mem_univ pq)
  exact ⟨Metric.ball p_c r_sep, r_sep, Metric.isOpen_ball, Metric.mem_ball_self hr_sep_pos,
    (Metric.ball_subset_ball ((hr_sep_le (i₀, i₀)).trans (hru_pq (i₀, i₀)))).trans hBu_sub, hr_sep_pos,
    fun i₁ i₂ s₁ s₂ hs1 hs2 hd p hp y hy hOY hy2 =>
      hSep_pq (i₁, i₂) s₁ s₂ hs1 hs2 hd p (Metric.ball_subset_ball (hr_sep_le (i₁, i₂)) hp) y
        (Metric.ball_subset_ball (hr_sep_le (i₁, i₂)) hy) hOY (Metric.ball_subset_ball (hr_sep_le (i₁, i₂)) hy2)⟩

/-- Final solution theorem for S3 Helper S3.3b2b1b1. -/
theorem S_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1_v1
    (hLeb : T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1)
    (hB1a0 : T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1)
    (hB1a : T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1) :
    T_h_4c2d_lorentz_family_hausdorff_and_point_cell_central_b2_v1_projective_v1 := by
  refine ⟨s33b1b1_clause1, ?_⟩
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀
    p₀bar Cf CfBar hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar hHausRel skyRep skyPt hSkyId hSkySame hCompY
    K_chart K_chart_bar hKcl hKcov hKbcl hKbcov hKmem hKbmem hCont ψ_sky ψ_sky_bar hψ_cont hψ_inv hψ_map hψb_map
    hRootBall ρ_op_min r_sep_min ρ_sky hρ_op hr_sep hρ_sky i j s₀ hs₀_i hs₀_j y_c u_c _ _
  have hp₀bar_mem : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_m := by simpa [p₀bar, Set.mem_preimage, s33b1b1_conjParam_invol] using hp₀
  have hOp0 := F.base.fibre p₀ (F.param_subset (hΩsub hp₀)); have hOp0bar := F.base.fibre p₀bar (F.param_subset (hΩbar_sub hp₀bar_mem))
  obtain ⟨hIn_s₀, q_t, hPt_same, hLab_t⟩ := hKmem i s₀ hs₀_i
  obtain ⟨hIn_ψs₀, q_s_raw, hPs_same, hLab_s⟩ := hKbmem j (ψ_sky s₀) hs₀_j
  obtain ⟨c_t, hct_idx, hct_core⟩ := F.base.rootCore_covers i ((p₀, (0 : MPt)), q_t) hLab_t
  obtain ⟨c_s, hcs_idx, hcs_core⟩ := F.base.rootCore_covers j ((p₀bar, (0 : MPt)), q_s_raw) hLab_s
  obtain ⟨r_sky, hr_sky, hSkyLoc⟩ := hLeb.1 skyRep skyPt hSkyId hSkySame p₀ hOp0 K_chart hKcov (fun a b h => (hKmem a b h).1) (hCont p₀ hp₀_core) hCompY i s₀ hIn_s₀ ρ_sky hρ_sky
  obtain ⟨r_sky_bar, hr_sky_bar, hSkyLocBar⟩ := hLeb.1 skyRep skyPt hSkyId hSkySame p₀bar hOp0bar K_chart_bar hKbcov (fun a b h => (hKbmem a b h).1) (hCont p₀bar hp₀bar_core) hCompY j (ψ_sky s₀) hIn_ψs₀ ρ_sky hρ_sky
  obtain ⟨c_rt, Ω_rt, r_rt, hci_rt, hΩrt_o, hp₀_rt, _, hr_rt, hRt⟩ := hRootBall p₀ (Or.inl hp₀) hp₀_core i s₀ hIn_s₀ ⟨q_t, hPt_same, hLab_t⟩
  obtain ⟨c_rt_b, Ω_rt_b, r_rt_b, hcib_rt, hΩrtb_o, hp₀b_rt, _, hr_rt_b, hRtb⟩ := hRootBall p₀bar (Or.inr hp₀bar_mem) hp₀bar_core j (ψ_sky s₀) hIn_ψs₀ ⟨q_s_raw, hPs_same, hLab_s⟩
  let r_cap := min (ρ_op_min / 2) (min r_sky (min r_rt r_sep_min))
  let r_cap_bar := min (ρ_op_min / 2) (min r_sky_bar (min r_rt_b r_sep_min))
  have hψb_s₀ := hψb_map (ψ_sky s₀); rw [(hψ_inv s₀).1] at hψb_s₀
  have hMT_fwd := s33b1b1_atlasMapsTo_conj_tgt hOp0 hOp0bar (s33b1b1_p1p1Same_symm hPt_same) hPs_same (hψ_map s₀)
  have hMT_bar := s33b1b1_atlasMapsTo_conj_tgt hOp0bar hOp0 (s33b1b1_p1p1Same_symm hPs_same) hPt_same (by dsimp only [Cf, CfBar, p₀bar] at hψb_s₀; simpa only [s33b1b1_conjParam_invol] using hψb_s₀)
  obtain ⟨W_1a, hB1, hB2, hB3, hB4, hB5, hB6⟩ :=
    hB1a F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ c_t c_s q_t q_s_raw r_cap r_cap_bar
      hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar hHausRel hct_core hcs_core
      (lt_min (half_pos hρ_op) (lt_min hr_sky (lt_min hr_rt hr_sep)))
      (lt_min (half_pos hρ_op) (lt_min hr_sky_bar (lt_min hr_rt_b hr_sep)))
      (by simpa only [hct_idx, hcs_idx] using hMT_fwd)
      (by simpa only [hct_idx, hcs_idx, s33b1b1_conjParam_invol] using hMT_bar)
  let G1 := W_1a.1; let G2 := W_1a.2.1; let G3 := W_1a.2.2.1; let G4 := W_1a.2.2.2.1; let G5 := W_1a.2.2.2.2.1; let G6 := W_1a.2.2.2.2.2
  let Ω_loc := G1.1; let r_0 := G1.2.1; let r_tgt := G1.2.2.1; let r_ov := G1.2.2.2.1; let r_0_bar := G1.2.2.2.2.1; let r_tgt_bar := G1.2.2.2.2.2.1
  let r_ov_bar := G1.2.2.2.2.2.2
  let Φ := G2.1; let Φ_bar := G2.2.1; let c := G2.2.2.1; let c_bar := G2.2.2.2.1; let U_src_q := G2.2.2.2.2.1; let U_tgt_q := G2.2.2.2.2.2.1
  let U_rev_q := G2.2.2.2.2.2.2.1; let U_inv_q := G2.2.2.2.2.2.2.2.1; let U_src_q_bar := G2.2.2.2.2.2.2.2.2.1; let U_tgt_q_bar := G2.2.2.2.2.2.2.2.2.2.1; let U_rev_q_bar := G2.2.2.2.2.2.2.2.2.2.2.1; let U_inv_q_bar := G2.2.2.2.2.2.2.2.2.2.2.2.1
  let kQ := G2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kQ_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let r_mod := G3.1; let r_mid := G3.2.1; let r_sq_ang := G3.2.2.1; let r_mod_bar := G3.2.2.2.1; let r_mid_bar := G3.2.2.2.2.1; let r_sq_ang_bar := G3.2.2.2.2.2.1
  let rZ_mod := G3.2.2.2.2.2.2.1; let rTh_mod := G3.2.2.2.2.2.2.2.1; let rZ_mid := G3.2.2.2.2.2.2.2.2.1; let rTh_mid := G3.2.2.2.2.2.2.2.2.2.1; let rZ_sq := G3.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq := G3.2.2.2.2.2.2.2.2.2.2.2.1
  let rZ_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let U_st_rev := G4.1; let U_st_rev_bar := G4.2.1; let phi_st := G4.2.2.1; let phiInv_st := G4.2.2.2.1; let phi_st_bar := G4.2.2.2.2.1; let phiInv_st_bar := G4.2.2.2.2.2.1
  let straight := G4.2.2.2.2.2.2.1; let straightInv := G4.2.2.2.2.2.2.2.1; let straight_bar := G4.2.2.2.2.2.2.2.2.1; let straightInv_bar := G4.2.2.2.2.2.2.2.2.2.1; let iso := G4.2.2.2.2.2.2.2.2.2.2.1; let isoInv := G4.2.2.2.2.2.2.2.2.2.2.2.1
  let iso_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.1; let isoInv_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.2
  let V_t1 := G5.1; let V_s1 := G5.2.1; let V_s2 := G5.2.2.1; let V_t2 := G5.2.2.2.1; let rZ_t1 := G5.2.2.2.2.1; let rTh_t1 := G5.2.2.2.2.2.1
  let rZ_s1 := G5.2.2.2.2.2.2.1; let rTh_s1 := G5.2.2.2.2.2.2.2.1; let rZ_s2 := G5.2.2.2.2.2.2.2.2.1; let rTh_s2 := G5.2.2.2.2.2.2.2.2.2.1; let rZ_t2 := G5.2.2.2.2.2.2.2.2.2.2.1; let rTh_t2 := G5.2.2.2.2.2.2.2.2.2.2.2
  let χ := G6.1; let χInv := G6.2.1; let χ_bar := G6.2.2.1; let χInv_bar := G6.2.2.2.1; let lam := G6.2.2.2.2.1; let J := G6.2.2.2.2.2.1
  let lam_bar := G6.2.2.2.2.2.2.1; let J_bar := G6.2.2.2.2.2.2.2.1; let A := G6.2.2.2.2.2.2.2.2.1; let AInv := G6.2.2.2.2.2.2.2.2.2.1; let A_bar := G6.2.2.2.2.2.2.2.2.2.2.1; let AInv_bar := G6.2.2.2.2.2.2.2.2.2.2.2
  have hSame_t := s33b1b1_sky_same_coord hOp0 (s33b1b1_p1p1Same_symm hPt_same) i hIn_s₀
  have hSame_s := s33b1b1_sky_same_coord hOp0bar (s33b1b1_p1p1Same_symm hPs_same) j hIn_ψs₀
  have hy_eq : atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (F.base.rootAtlas.index c_t)).1 ((O p₀.1 p₀.2).modPatch (F.base.rootAtlas.index c_t)).2 (q_t 0, q_t 1)) (F.base.rootAtlas.index c_t) = y_c := by rw [hct_idx]; exact hSame_t.2
  have hu_eq : atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (F.base.rootAtlas.index c_s)).1 ((O p₀bar.1 p₀bar.2).modPatch (F.base.rootAtlas.index c_s)).2 (q_s_raw 0, q_s_raw 1)) (F.base.rootAtlas.index c_s) = u_c := by rw [hcs_idx]; exact hSame_s.2
  rcases hB1 with ⟨hΩloc_o, hp₀_loc, hΩloc_sub, _, hX_t, hX_s, ⟨hrov_pos, hrov_lt, hrtgt_lt, hr0_cap⟩,
    ⟨hrovb_pos, hrovb_lt, hrtgtb_lt, hr0b_cap⟩, hAng_t, hAng_s, hZ_t, hTh_t, hZ_s, hTh_s⟩
  have hΦ_an_yc : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2) (Ω_loc ×ˢ Metric.ball y_c r_0) := by
    rw [← hy_eq]; exact hB2.1
  have hΦb_an_uc : AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar q.1 q.2) ((h4ConjParamV1 ⁻¹' Ω_loc) ×ˢ Metric.ball u_c r_0_bar) := by
    rw [← hu_eq]; exact hB3.1
  have hΦ_pt0 : ∀ y ∈ Metric.ball y_c r_0,
      AtlasMapsTo (opToCalibratedAffine (O p₀.1 p₀.2)).O (opToCalibratedAffine (O p₀.1 p₀.2)).phi
        (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).O
        (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).phi
        (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f (i, y) (j, Φ p₀ y) ∧
      conjVec (Φ_bar p₀bar (conjVec (Φ p₀ y))) = y := by
    intro y hy
    have h := (hB2.2.1 p₀ hp₀_loc).2.2.2.2 y (by rwa [hy_eq])
    exact ⟨by rw [← hct_idx, ← hcs_idx]; exact h.1, h.2.2.2.2.1⟩
  obtain ⟨Ω_ang, r_ang, hΩang_o, hp₀_ang, _, hr_ang, hAng⟩ :=
    hB1a0.2.2.2.2 F (Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m) p₀ i q_t (Metric.ball q_t r_sq_ang)
      (hPaired.1.union (hPaired.1.preimage s33b1b1_conjParam_cont)) (Set.union_subset hΩsub hΩbar_sub) (Or.inl hp₀) hp₀_core (hHausRel p₀ (Or.inl rfl))
      Metric.isOpen_ball (Metric.mem_ball_self hAng_t.1) hSame_t.1
  obtain ⟨Ω_ang_b, r_ang_b, hΩangb_o, hp₀b_ang, _, hr_ang_b, hAngB⟩ :=
    hB1a0.2.2.2.2 F (Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m) p₀bar j q_s_raw (Metric.ball q_s_raw r_sq_ang_bar)
      (hPaired.1.union (hPaired.1.preimage s33b1b1_conjParam_cont)) (Set.union_subset hΩsub hΩbar_sub) (Or.inr hp₀bar_mem) hp₀bar_core (hHausRel p₀bar (Or.inr rfl))
      Metric.isOpen_ball (Metric.mem_ball_self hAng_s.1) hSame_s.1
  let r_sq := r_ov / 2 / 2; let r_sq_bar := r_ov_bar / 2 / 2; let r_cov := min r_sq r_ang; let r_cov_bar := min r_sq_bar r_ang_b
  have hrcov_pos : 0 < r_cov := lt_min (by positivity) hr_ang; have hrcovb_pos : 0 < r_cov_bar := lt_min (by positivity) hr_ang_b
  have hrcov_le0 : r_cov ≤ r_0 := (min_le_left _ _).trans (by dsimp only [r_sq]; linarith)
  have hrcovb_le0 : r_cov_bar ≤ r_0_bar := (min_le_left _ _).trans (by dsimp only [r_sq_bar]; linarith)
  have hA0 := hOp0.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hA0b := hOp0bar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hΦ_eq_at : ∀ s, AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i →
      AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2) j →
      atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball y_c r_0 →
      atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2) j =
        conjVec (Φ p₀ (atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) := by
    intro s hIn_s hIn_b hy_r0
    obtain ⟨p1, hSp1, hVp1, hTp1⟩ := hψ_map s; obtain ⟨p2, hSp2, hVp2, hTp2⟩ := (hΦ_pt0 _ hy_r0).1
    have hInS_same : AtlasSame (opToCalibratedAffine (O p₀.1 p₀.2)).O (opToCalibratedAffine (O p₀.1 p₀.2)).phi
        ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2)
        (i, atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) := ⟨hIn_s, rfl⟩
    have hF12 := (hPaired.2.2.2.1 p₀ hp₀).1.2.2.2.2.2.1.1 p1 p2 hVp1 hVp2
      (s33b1b1_atlasSame_trans hA0 (s33b1b1_atlasSame_symm hA0 hSp1) (s33b1b1_atlasSame_trans hA0 hInS_same hSp2))
    have hQsame : AtlasSame (opToCalibratedAffine (O p₀bar.1 p₀bar.2)).O (opToCalibratedAffine (O p₀bar.1 p₀bar.2)).phi
        (conjAtlasPt (conjAtlasPt ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2)))
        (j, atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2) j) := by
      rw [show conjAtlasPt (conjAtlasPt ((O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2)) =
          (O p₀bar.1 p₀bar.2).Q 0 (skyRep (ψ_sky s)).1 (skyRep (ψ_sky s)).2.1 (skyRep (ψ_sky s)).2.2 from Prod.ext rfl (s33b1b1_conjVec_invol _)]
      exact ⟨hIn_b, rfl⟩
    have hJJ := s33b1b1_atlasSame_trans hA0b (s33b1b1_atlasSame_symm hA0b hQsame)
      (s33b1b1_atlasSame_trans hA0b (s33b1b1_atlasSame_symm hA0b ((s33b1b1_atlasSame_conj_iff _ _ _).mp hTp1))
        (s33b1b1_atlasSame_trans hA0b ((s33b1b1_atlasSame_conj_iff _ _ _).mp hF12) ((s33b1b1_atlasSame_conj_iff _ _ _).mp hTp2)))
    exact ((hA0b.2.2.1 j).2 _ ((hA0b.2.1 j _).2 (hA0b.2.2.2.2.1 _ j hIn_b))).symm.trans hJJ.2
  have hr0_pos : 0 < r_0 := hrov_pos.trans (hrov_lt.trans hrtgt_lt)
  have hΦ0_eq : conjVec (Φ p₀ y_c) = u_c := (hΦ_eq_at s₀ hIn_s₀ hIn_ψs₀ (Metric.mem_ball_self hr0_pos)).symm
  have hC_s₀ := hCont p₀ hp₀_core i s₀ hIn_s₀
  have hCs_s₀ : ContinuousAt (fun s : S33b1b1Sky => atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) s₀ :=
    hC_s₀.2.comp (f := fun s : S33b1b1Sky => (p₀, s)) (continuousAt_const.prodMk continuousAt_id)
  have hΦ_pt : ContinuousAt (fun y : P9Pt => Φ p₀ y) y_c :=
    (hΦ_an_yc (p₀, y_c) ⟨hp₀_loc, Metric.mem_ball_self hr0_pos⟩).continuousAt.comp (f := fun y : P9Pt => (p₀, y)) (continuousAt_const.prodMk continuousAt_id)
  have hΦ_s₀ : ContinuousAt (fun s : S33b1b1Sky => conjVec (Φ p₀ (atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i))) s₀ :=
    s33b1b1_conjVec_cont.continuousAt.comp (ContinuousAt.comp (g := fun y : P9Pt => Φ p₀ y)
      (f := fun s : S33b1b1Sky => atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) hΦ_pt hCs_s₀)
  obtain ⟨ε_w, hε_w, hBε_w⟩ := Metric.mem_nhds_iff.mp
    (((hC_s₀.2.comp (f := fun s : S33b1b1Sky => (p₀, s)) (continuousAt_const.prodMk continuousAt_id)).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrcov_pos))).and
      (hΦ_s₀.eventually (Metric.isOpen_ball.mem_nhds (by change conjVec (Φ p₀ y_c) ∈ Metric.ball u_c r_cov_bar; rw [hΦ0_eq]; exact Metric.mem_ball_self hrcovb_pos))))
  let W_open : Set S33b1b1Sky := Metric.ball s₀ (ε_w / 2); let K_cell : Set S33b1b1Sky := closure W_open ∩ (K_chart i ∩ ψ_sky ⁻¹' K_chart_bar j)
  have hKcell_comp : IsCompact K_cell := hCompY.of_isClosed_subset (isClosed_closure.inter ((hKcl i).inter ((hKbcl j).preimage hψ_cont))) (Set.subset_univ _)
  have hKcell_in : ∀ s ∈ K_cell, AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
      atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball y_c r_cov ∧
      conjVec (Φ p₀ (atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) ∈ Metric.ball u_c r_cov_bar := fun s hs =>
    let hsB := Metric.closedBall_subset_ball (half_lt_self hε_w) (closure_ball_subset_closedBall hs.1)
    ⟨(hKmem i s hs.2.1).1, (hBε_w hsB).1, (hBε_w hsB).2⟩
  have hKcell_bar_in : ∀ s' ∈ ψ_sky '' K_cell, AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∧
      atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∈ Metric.ball u_c r_cov_bar ∧
      conjVec (Φ_bar p₀bar (atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j)) ∈ Metric.ball y_c r_cov := by
    rintro s' ⟨s, hs, rfl⟩; obtain ⟨hIn_s, hy_c1, hΦ_c2⟩ := hKcell_in s hs; have hIn_b := (hKbmem j (ψ_sky s) hs.2.2).1
    have hEq_u := hΦ_eq_at s hIn_s hIn_b (Metric.ball_subset_ball hrcov_le0 hy_c1)
    exact ⟨hIn_b, by rw [hEq_u]; exact hΦ_c2,
      by rw [hEq_u, (hΦ_pt0 _ (Metric.ball_subset_ball hrcov_le0 hy_c1)).2]; exact hy_c1⟩
  obtain ⟨Ω_w1, hΩw1_o, hp₀_w1, hΩw1_sub, hW1⟩ := s33b1b1_sky_cover_shrink p₀ Ω_loc hΩloc_o hp₀_loc skyRep i y_c u_c r_cov r_cov_bar r_0 hrcov_le0 Φ hΦ_an_yc K_cell hKcell_comp hKcell_in (hCont p₀ hp₀_core i)
  obtain ⟨Ω_w2, hΩw2_o, hp₀bar_w2, hΩw2_sub, hW2⟩ := s33b1b1_sky_cover_shrink p₀bar (h4ConjParamV1 ⁻¹' Ω_loc) (hΩloc_o.preimage s33b1b1_conjParam_cont) (by simpa [p₀bar, Set.mem_preimage, s33b1b1_conjParam_invol] using hp₀_loc)
    skyRep j u_c y_c r_cov_bar r_cov r_0_bar hrcovb_le0 Φ_bar hΦb_an_uc (ψ_sky '' K_cell) (hKcell_comp.image hψ_cont) hKcell_bar_in (hCont p₀bar hp₀bar_core j)
  let Ω_cell := Ω_w1 ∩ h4ConjParamV1 ⁻¹' Ω_w2 ∩ Ω_rt ∩ h4ConjParamV1 ⁻¹' Ω_rt_b ∩ Ω_ang ∩ h4ConjParamV1 ⁻¹' Ω_ang_b
  have hΩcell_o : IsOpen Ω_cell := (((((hΩw1_o.inter (hΩw2_o.preimage s33b1b1_conjParam_cont)).inter hΩrt_o).inter (hΩrtb_o.preimage s33b1b1_conjParam_cont)).inter hΩang_o).inter (hΩangb_o.preimage s33b1b1_conjParam_cont))
  have hΩcell_loc : Ω_cell ⊆ Ω_loc := fun _ hp => hΩw1_sub hp.1.1.1.1.1
  have hSubB : h4ConjParamV1 ⁻¹' Ω_cell ⊆ h4ConjParamV1 ⁻¹' Ω_loc := Set.preimage_mono hΩcell_loc
  have hr0_op : r_0 ≤ ρ_op_min / 2 := hr0_cap.trans (min_le_left _ _); have hr0_sky : r_0 ≤ r_sky := hr0_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr0_rt : r_0 ≤ r_rt := hr0_cap.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)); have hr0_sep : r_0 ≤ r_sep_min := hr0_cap.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hr0b_op : r_0_bar ≤ ρ_op_min / 2 := hr0b_cap.trans (min_le_left _ _); have hr0b_sky : r_0_bar ≤ r_sky_bar := hr0b_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr0b_rt : r_0_bar ≤ r_rt_b := hr0b_cap.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)); have hr0b_sep : r_0_bar ≤ r_sep_min := hr0b_cap.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  rcases hB4 with ⟨u1, u2, u3, hAn1, hAn2, hStAn, hStFib, u1b, u2b, u3b, hAn1b, hAn2b, hStAnb, hStFibb⟩
  have hSide1 := s33b1b1_side_restrict (F := F) hΩcell_loc hct_idx hcs_idx hy_eq hu_eq hB2
    ⟨c_rt, hci_rt, fun p hp => let h := hRt p hp.1.1.1.2; ⟨h.1, fun q hIn hB => h.2 q hIn (Metric.ball_subset_ball hr0_rt hB)⟩⟩
  have hSide2 := s33b1b1_side_restrict (F := F) hSubB hcs_idx hct_idx hu_eq hy_eq hB3
    ⟨c_rt_b, hcib_rt, fun pbar hpbar => let h := hRtb pbar (by simpa [Set.mem_preimage, s33b1b1_conjParam_invol] using hpbar.1.1.2); ⟨h.1, fun q hIn hB => h.2 q hIn (Metric.ball_subset_ball hr0b_rt hB)⟩⟩
  have hStr1 := s33b1b1_straight_restrict (F := F) hΩcell_loc hct_idx hy_eq hu_eq
    hX_t hAng_t ⟨hZ_t.1, hZ_t.2.1, hZ_t.2.2.1, hZ_t.2.2.2.1⟩ ⟨hTh_t.1, hTh_t.2.1, hTh_t.2.2.1, hTh_t.2.2.2.1⟩
    ⟨hZ_s.2.2.2.1, hTh_s.2.2.2.1⟩ u1 u2 u3 hAn1 hAn2 hStAn hStFib hB5
  have hStr2 := s33b1b1_straight_restrict (F := F) hSubB hcs_idx hu_eq hy_eq
    hX_s hAng_s ⟨hZ_s.1, hZ_s.2.1, hZ_s.2.2.1, hZ_s.2.2.2.2⟩ ⟨hTh_s.1, hTh_s.2.1, hTh_s.2.2.1, hTh_s.2.2.2.2⟩
    ⟨hZ_t.2.2.2.2, hTh_t.2.2.2.2⟩ u1b u2b u3b hAn1b hAn2b hStAnb hStFibb hB6
  have hX_t' : ∀ p ∈ Ω_loc, (O p.1 p.2).modPatch i = (O p₀.1 p₀.2).modPatch i := fun p hp => by rw [← hct_idx]; exact (hX_t p hp).2
  have hX_s' : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_loc, (O pb.1 pb.2).modPatch j = (O p₀bar.1 p₀bar.2).modPatch j := fun pb hpb => by rw [← hcs_idx]; exact (hX_s pb hpb).2
  have hOut5 : ∀ p ∈ Ω_cell, ∀ s ∈ K_cell,
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈ Metric.ball y_c (r_ov / 2 / 2) ∧
      conjVec (Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)) ∈ Metric.ball u_c (r_ov_bar / 2 / 2) ∧
      (∃ q ∈ Metric.ball q_t r_sq_ang, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) := by
    intro p hp s hs; obtain ⟨h1, h2, h3⟩ := hW1 p hp.1.1.1.1.1 s hs
    have hAngP := hAng p hp.1.2 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 h1 (by rw [hSame_t.2]; exact Metric.ball_subset_ball (min_le_right _ _) h2)
    exact ⟨h1, Metric.ball_subset_ball (min_le_left _ _) h2, Metric.ball_subset_ball (min_le_left _ _) h3, by rwa [hX_t' p (hΩcell_loc hp)]⟩
  have hOut6 : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_cell, ∀ s' ∈ ψ_sky '' K_cell,
      AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∧
      atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∈ Metric.ball u_c (r_ov_bar / 2 / 2) ∧
      conjVec (Φ_bar pbar (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j)) ∈ Metric.ball y_c (r_ov / 2 / 2) ∧
      (∃ q ∈ Metric.ball q_s_raw r_sq_ang_bar, P1P1Same (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2 ((O pbar.1 pbar.2).modPatch j).1 ((O pbar.1 pbar.2).modPatch j).2 (q 0, q 1)) := by
    intro pbar hpbar s' hs'; obtain ⟨h1, h2, h3⟩ := hW2 pbar (by simpa [Set.mem_preimage, s33b1b1_conjParam_invol] using hpbar.1.1.1.1.2) s' hs'
    have hAngP := hAngB pbar (by simpa [Set.mem_preimage, s33b1b1_conjParam_invol] using hpbar.2) (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2 h1 (by rw [hSame_s.2]; exact Metric.ball_subset_ball (min_le_right _ _) h2)
    exact ⟨h1, Metric.ball_subset_ball (min_le_left _ _) h2, Metric.ball_subset_ball (min_le_left _ _) h3, by rwa [hX_s' pbar (hSubB hpbar)]⟩
  have hSky1 : ∀ s', AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) i →
      atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) i ∈ Metric.closedBall y_c (r_ov / 2 / 2) → s' ∈ Metric.ball s₀ ρ_sky :=
    fun s hIn hB => hSkyLoc s hIn (Metric.closedBall_subset_closedBall (le_trans (by linarith only [hrov_pos, hrov_lt, hrtgt_lt]) hr0_sky) hB)
  have hSky2 : ∀ s', AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j →
      atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j ∈ Metric.closedBall u_c (r_ov_bar / 2 / 2) → s' ∈ Metric.ball (ψ_sky s₀) ρ_sky :=
    fun s hIn hB => hSkyLocBar s hIn (Metric.closedBall_subset_closedBall (le_trans (by linarith only [hrovb_pos, hrovb_lt, hrtgtb_lt]) hr0b_sky) hB)
  exact ⟨((Ω_cell, W_open, r_0, r_0_bar, r_tgt, r_tgt_bar, r_ov, r_ov_bar),
    (Φ, Φ_bar, c, c_bar,
     U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar, kQ, kInv, kQ_bar, kInv_bar),
    (c_t, c_s, q_t, q_s_raw, r_mod, r_mid, r_sq_ang, r_mod_bar, r_mid_bar, r_sq_ang_bar,
     rZ_mod, rTh_mod, rZ_mid, rTh_mid, rZ_sq, rTh_sq, rZ_mod_bar, rTh_mod_bar, rZ_mid_bar, rTh_mid_bar, rZ_sq_bar, rTh_sq_bar),
    (U_st_rev, U_st_rev_bar, phi_st, phiInv_st, phi_st_bar, phiInv_st_bar, straight, straightInv, straight_bar, straightInv_bar,
     iso, isoInv, iso_bar, isoInv_bar),
    (V_t1, V_s1, V_s2, V_t2, rZ_t1, rTh_t1, rZ_s1, rTh_s1, rZ_s2, rTh_s2, rZ_t2, rTh_t2),
    (χ, χInv, χ_bar, χInv_bar, lam, J, lam_bar, J_bar, A, AInv, A_bar, AInv_bar)),
    hΩcell_o, ⟨⟨⟨⟨⟨hp₀_w1, hp₀bar_w2⟩, hp₀_rt⟩, hp₀b_rt⟩, hp₀_ang⟩, hp₀b_ang⟩, hΩcell_loc.trans hΩloc_sub,
    Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε_w),
    ⟨hrov_pos, hrov_lt, hrtgt_lt, hr0_op, hr0_sep⟩, ⟨hrovb_pos, hrovb_lt, hrtgtb_lt, hr0b_op, hr0b_sep⟩,
    hSky1, hSky2, hSide1, hSide2, hStr1, hStr2, hOut5, hOut6⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
