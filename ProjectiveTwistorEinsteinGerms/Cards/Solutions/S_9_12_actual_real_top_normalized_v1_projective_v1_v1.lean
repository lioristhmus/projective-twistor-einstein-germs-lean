module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_real_top_normalized_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_beta_fixed_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_conjugate_operator_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reattach_real_marked_slices_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_pair_iso_near_sky_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_real_beta_on_paired_family_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- For the shared model and beta of J.6, attach the two real squares to
the actual H.4 fine chart, on the same endpoint roots and on the same
physical calibrated affine germ as its operator and module comparison. -/
private def T_9_12_real_beta_on_paired_family_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → Thm912RealBetaOnPairedFamilyAtV1Projective Can β
end

-- Proof adapted from S_9_12_real_beta_on_paired_family_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma attach_cal {Λ : ℂ} {ι : Type} {Q : IndependentOperatorTuple ι}
    (hQ : IsIndependentOperatorObjectV2 Λ Q) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine Q) :=
  hQ.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma attach_conj_id {ι κ : Type} {u : CalibratedAffineHom ι κ}
    (hu : u.base = id) : (conjCalibratedAffineHom u).base = id := by
  have hs (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
    funext i
    simp [LorentzWavePair.sigma]
  funext x
  simp [conjCalibratedAffineHom, conjBaseMap, hu, hs]

private lemma attach_conj_germ {ι κ μ ν : Type}
    {u : CalibratedAffineHom ι κ} {v : CalibratedAffineHom μ ν}
    (huv : u.base =ᶠ[𝓝 (0 : MPt)] v.base) :
    (conjCalibratedAffineHom u).base =ᶠ[𝓝 (0 : MPt)] (conjCalibratedAffineHom v).base := by
  have hc : Continuous LorentzWavePair.sigma :=
    continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k.swap)
  have hz : LorentzWavePair.sigma (0 : MPt) = 0 := by
    funext k
    simp [LorentzWavePair.sigma]
  have ht : Tendsto LorentzWavePair.sigma (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hz] using hc.tendsto (0 : MPt)
  exact (ht.eventually huv).mono fun _ he => congrArg LorentzWavePair.sigma he

-- Fixed-mark recognition upgrades equality of the base germs to equality
-- of the chart maps together with their units and shifts.
private lemma attach_recognize (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    {f g : CalibratedAffineHom ι κ}
    (hf : IsCalibratedAffineComparison C D f) (hg : IsCalibratedAffineComparison C D g)
    (he : f.base =ᶠ[𝓝 (0 : MPt)] g.base) : CalibratedAffineComparisonGermEq C D f g := by
  obtain ⟨x, _, _, _, _, _, _, _, _, hx, _⟩ := hCal.1.2.1 Λ ι C hC
  obtain ⟨y, _, _, _, _, _, _, _, _, hy, _⟩ := hCal.1.2.1 Λ κ D hD
  exact (hRec.2.2.1 Λ ι κ C D hC hD x y hx hy).2.2 f g hf hg he

private lemma attach_change {Λ : ℂ} {ι κ μ ν : Type}
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {D₁ : CalibratedAffineTuple μ} {D₂ : CalibratedAffineTuple ν}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hD₁ : IsCalibratedAffineObject Λ D₁) (hD₂ : IsCalibratedAffineObject Λ D₂)
    {f : CalibratedAffineHom ι κ} {u : CalibratedAffineHom μ ι} {v : CalibratedAffineHom κ ν}
    (hf : IsCalibratedAffineComparison C₁ C₂ f)
    (hu : IsCalibratedAffineComparison D₁ C₁ u) (hv : IsCalibratedAffineComparison C₂ D₂ v)
    (hub : u.base = id) (hvb : v.base = id) :
    let f' := h4CompAffHom C₂ (h4CompAffHom C₁ u f) v
    IsCalibratedAffineComparison D₁ D₂ f' ∧ f'.base = f.base := by
  refine ⟨hComp Λ _ _ _ D₁ C₂ D₂ _ _ hD₁ hC₂ hD₂
    (hComp Λ _ _ _ D₁ C₁ C₂ _ _ hD₁ hC₁ hC₂ hu hf) hv, ?_⟩
  funext x
  change v.base (f.base (u.base x)) = f.base x
  simp only [hub, hvb, id_eq]

private lemma attach_refined (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι κ μ ν : Type}
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {R₁ : IndependentOperatorTuple μ} {R₂ : IndependentOperatorTuple ν}
    {J : CalibratedAffineHom ι κ} {c : OpPhysicalComparison μ ν}
    (h₁ : IsCalibratedAffineObject Λ (opToCalibratedAffine O₁))
    (h₂ : IsCalibratedAffineObject Λ (opToCalibratedAffine O₂))
    (hr₁ : IsCalibratedAffineObject Λ (opToCalibratedAffine R₁))
    (hr₂ : IsCalibratedAffineObject Λ (opToCalibratedAffine R₂))
    (hJ : IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) J)
    (hc : IsCalibratedAffineComparison (opToCalibratedAffine R₁)
      (opToCalibratedAffine R₂) c.affHom)
    (hs : c.spin = 1) (hb : c.affHom.base =ᶠ[𝓝 (0 : MPt)] J.base) :
    Thm912RefinedRealGermV1 O₁ O₂ R₁ R₂ J c := by
  refine ⟨hs, hc.2.1, hb, hc, ?_⟩
  intro u v hub hvb hu hv
  obtain ⟨hw, hwb⟩ := attach_change hComp h₁ h₂ hr₁ hr₂ hJ hu hv hub hvb
  exact ⟨attach_recognize hRec hCal hr₁ hr₂ hc hw (hwb.symm ▸ hb), rfl⟩

-- Return both actual comparisons to the original objects. Use the fine
-- chart maps for the family and the leg's own maps for its counterpart.
private lemma attach_top (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {k n : ℕ} {ι α : Type} [Fintype α] {Λ : ℂ} {O Obar : IndependentOperatorTuple ι}
    (p : H1PassiveParameterV1 k) (A Abar : H4FineRealChartV1 (k := k) (ι := ι) n)
    (rc : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple Obar) 0)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (h₁ : IsCalibratedAffineObject Λ (opToCalibratedAffine (conjOpTuple Obar)))
    (h₂ : IsCalibratedAffineObject Λ (opToCalibratedAffine O))
    (hr₁ : IsCalibratedAffineObject Λ
      (opToCalibratedAffine (conjOpTuple (Abar.R (h4ConjParamV1 p)))))
    (hr₂ : IsCalibratedAffineObject Λ (opToCalibratedAffine (A.R p)))
    (hJ : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple Obar))
      (opToCalibratedAffine O) (conjCalibratedAffineHom (Abar.J_aff_orig (h4ConjParamV1 p))))
    (hc : IsCalibratedAffineComparison
      (opToCalibratedAffine (conjOpTuple (Abar.R (h4ConjParamV1 p))))
      (opToCalibratedAffine (A.R p)) (A.comp p).affHom)
    (hs : (A.comp p).spin = 1)
    (hb : (A.comp p).affHom.base =ᶠ[𝓝 (0 : MPt)]
      (conjCalibratedAffineHom (Abar.J_aff_orig (h4ConjParamV1 p))).base)
    (hu : IsCalibratedAffineComparison (opToCalibratedAffine Obar)
      (opToCalibratedAffine (Abar.R (h4ConjParamV1 p))) (Abar.h_to (h4ConjParamV1 p)))
    (hv : IsCalibratedAffineComparison (opToCalibratedAffine (A.R p))
      (opToCalibratedAffine O) (A.h_from p))
    (hub : (Abar.h_to (h4ConjParamV1 p)).base = id) (hvb : (A.h_from p).base = id) :
    Thm912SameRealTopV1 (Λ := Λ) p A Abar rc root := by
  have hu' := hCal.2.2.2.2.2.2.1 _ _ _ _ _ hu
  obtain ⟨hc₀, hc₀b⟩ := attach_change hComp hr₁ hr₂ h₁ h₂ hc hu' hv (attach_conj_id hub) hvb
  have hc₀J := hc₀b.eventuallyEq.trans hb
  refine ⟨hJ, attach_refined hRec hCal hComp h₁ h₂ hr₁ hr₂ hJ hc hs hb, hc₀,
    ⟨attach_recognize hRec hCal h₁ h₂ hc₀ hJ hc₀J, hs⟩, ?_⟩
  intro Lt ht
  obtain ⟨hsrc, htgt, _, _, _, _, _, _, _, _,
    _, _, _, _, hu₀b, _, _, hu₀, _, hv₀b, _, _, hv₀, _,
    _, _, _, _, _, _, _, _, hst, _, hbt, _, hct, _⟩ := ht
  have hS := attach_cal hsrc
  have hT := attach_cal htgt
  obtain ⟨ht₀, ht₀b⟩ := attach_change hComp hS hT h₁ h₂ hct hu₀ hv₀ hu₀b hv₀b
  have htJ : Lt.cTo.affHom.base =ᶠ[𝓝 (0 : MPt)]
      (conjCalibratedAffineHom (Abar.J_aff_orig (h4ConjParamV1 p))).base := hbt.eventuallyEq
  have hsp := hs.trans hst.symm
  refine ⟨hsp, hb.trans htJ.symm, attach_refined hRec hCal hComp h₁ h₂ hS hT hJ hct hst htJ,
    ht₀, ?_⟩
  exact ⟨attach_recognize hRec hCal h₁ h₂ hc₀ ht₀
    (hc₀J.trans (ht₀b.eventuallyEq.trans htJ).symm), hsp⟩

private lemma attach_param_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [h4ConjParamV1, conjVec]
  · simp [h4ConjParamV1]

/-- Read both comparisons from the prescribed chart pair. The relation on
the partner chart, conjugated at the fixed mark, identifies the base germ
of the actual operator comparison. Keep its root witnesses while applying
the mixed squares, then compare any valid top leg with that same comparison. -/
private theorem S_9_12_real_beta_on_paired_family_v1_projective_v1_v1
    (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hMixed : T_9_12_real_beta_fixed_square_v1) :
    T_9_12_real_beta_on_paired_family_v1_projective_v1 := by
  intro Can β hShared k ι V E U C α δ _ _ _ _ _ _ _ a Tin Rrad D L O sites F K Ω₀ hPair
    f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT ε M paramSwap Ω n A W_gl P_gl
    hLift m p hp
  obtain ⟨hCan, hGerm, hBeta⟩ := hShared.1
  obtain ⟨_, _, _, hK, _, hSub, _, _, hΛs⟩ := hPair
  obtain ⟨hSides, _, _, hFamily⟩ := hLift
  obtain ⟨_, _, _, _, _, hCover, _, hSwap, _, hMetric, _⟩ := hFamily
  let pbar := h4ConjParamV1 p
  let B := A m
  let Bbar := A (paramSwap m)
  have hpp : h4ConjParamV1 pbar = p := attach_param_invol p
  have hp' : pbar ∈ h4ConjParamV1 ⁻¹' Ω m := by
    change h4ConjParamV1 pbar ∈ Ω m
    rw [hpp]
    exact hp.2
  have hpb : pbar ∈ K := hK p hp.1
  have hpb' : pbar ∈ Ω (paramSwap m) := (hSwap m).2.2.1.symm ▸ hp'
  refine ⟨⟨hpb, hpb'⟩, ?_⟩
  have hΛ := (hΛs p (hSub hp.1)).1
  obtain ⟨_, hRecG, hg, _⟩ := hMetric p (hCover hp.1)
  obtain ⟨_, hRecGb, hgb, _⟩ := hMetric pbar (hCover hpb)
  have hSide := (hSides m).2.1.2.2.2.1
  have hSideBar := (hSides m).2.2.2.2.2.1
  have hQ := F.base.fibre p (F.param_subset (hSide.2.1 hp.2))
  have hQb := F.base.fibre pbar (F.param_subset (hSideBar.2.1 hp'))
  have hOrig := hSide.2.2.2.2.1
  obtain ⟨hJ, hRev, hRevJ, hJRev, _, _⟩ := hOrig.2.2.2.1 p hp.2
  obtain ⟨hR, hRb, _, _, hToBase, hFromBase, _, hFrom,
    _, _, _, hRevRef, _, _, _, _⟩ := hSide.2.2.2.2.2.2.2.1 p hp.2
  obtain ⟨_, _, _, _, hbToBase, hbFromBase, hbTo, _,
    _, _, _, _, _, _, _, hbGerm⟩ := hSideBar.2.2.2.2.2.2.2.1 pbar hp'
  have hToBase' : (B.h_to (h4ConjParamV1 pbar)).base = id := by
    rw [hpp]
    exact hToBase
  have hbJ : (Bbar.J_aff pbar).base =ᶠ[𝓝 (0 : MPt)] (Bbar.J_aff_orig pbar).base := by
    have he := hbGerm.1
    change (Bbar.J_aff pbar).base =ᶠ[𝓝 (0 : MPt)]
      (fun x => (conjCalibratedAffineHom (B.h_to (h4ConjParamV1 pbar))).base
        ((Bbar.J_aff_orig pbar).base ((Bbar.h_from pbar).base x))) at he
    have hf : (Bbar.h_from pbar).base = id := hbFromBase
    simpa only [attach_conj_id hToBase', hf, id_eq] using he
  -- The final chart clause supplies both endpoint roots and the physical
  -- comparison in the same existential as the local operators.
  have hEnd := hSide.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨root, rootbar, γ, γb, fγ, fγb, C_p, Cbar_p, old, oldbar, hData⟩ := hEnd p hp.2
  obtain ⟨hKeep, hKeepb, hStd, hStdb, hIndex, hSlice, hLine, hIndexb, hLineb,
    hStandb, hReadb, hFlat, hFlatb, hc, hs, hOp, hT, hPhys, _⟩ := hData
  have hRoots : Thm912FineRealRootPairV1Projective F f₁ p B Bbar root rootbar :=
    ⟨γ, γb, fγ, fγb, C_p, Cbar_p, old, oldbar,
      hKeep, hKeepb, hStd, hStdb, hIndex, hSlice, hLine, hIndexb, hLineb, hStandb,
      hReadb, hFlat, hFlatb, hc, hs, hOp, hT, hPhys⟩
  have hG := (hBeta _ _ root hQ).2.1 _ hRecG
  have hGb := (hBeta _ _ rootbar hQb).2.1 _ hRecGb
  have sq := hMixed Can β hCan hBeta _ _ hΛ _ _ root rootbar hQ hQb
  obtain ⟨h0bar, rc, rcQ, hrc, hrcQ, allJ⟩ := sq.2
  refine ⟨hΛ, hQ, hQb, hg, hgb, root, rootbar, hRoots, hG, hGb,
    hGerm _ _ _ hg _ hG, hGerm _ _ _ hgb _ hGb, h0bar, rc, rcQ, hrc, hrcQ,
    allJ (B.J_aff_orig p) (Bbar.J_aff_orig pbar) hJ hRev hRevJ hJRev, ?_⟩
  have hΛ' : star (L pbar.1 pbar.2) = L p.1 p.2 := by
    exact (congrArg star hΛ).trans (star_star _)
  have h₁ : IsCalibratedAffineObject (L p.1 p.2)
      (opToCalibratedAffine (conjOpTuple (O pbar.1 pbar.2))) :=
    hΛ' ▸ hCal.2.2.2.2.1 _ _ _ (attach_cal hQb)
  have he : (B.comp p).affHom = conjCalibratedAffineHom (Bbar.J_aff pbar) := hc
  have hcomp : IsCalibratedAffineComparison
      (opToCalibratedAffine (conjOpTuple (Bbar.R pbar)))
      (opToCalibratedAffine (B.R p)) (B.comp p).affHom := by
    rw [he]
    exact hRevRef
  have hBase : (B.comp p).affHom.base =ᶠ[𝓝 (0 : MPt)]
      (conjCalibratedAffineHom (Bbar.J_aff_orig pbar)).base := by
    rw [he]
    exact attach_conj_germ (u := Bbar.J_aff pbar) (v := Bbar.J_aff_orig pbar) hbJ
  exact attach_top hRec hCal hComp p B Bbar rc root h₁ (attach_cal hQ)
    (attach_cal hRb) (attach_cal hR) hRev hcomp hs hBase hbTo hFrom hbToBase hFromBase


end ProjectiveStep0
end

-- Proof adapted from S_9_12_actual_real_top_normalized_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma real_top_conj_id {ι κ : Type} (u : CalibratedAffineHom ι κ)
    (hu : u.base = id) : (conjCalibratedAffineHom u).base = id := by
  have hs (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
    funext i
    simp [LorentzWavePair.sigma]
  funext x
  simp [conjCalibratedAffineHom, conjBaseMap, hu, hs]

-- The target atlas in the physical comparison is the transport of the
-- chart's atlas to the actual image of the marked point.
private lemma real_top_transport {ι κ α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ}
    {keep : MPt → κ → H3ModQ → Prop} {x y : MPt}
    (e : x = y) (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => y) keep)
    (t : κ → ι) (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (old : γ → α)
    (h : ∀ b, 0 ∈ C.X b →
      0 ∈ root.atlas.X (old b) ∧ root.atlas.index (old b) = t (C.index b) ∧
      C.V b ⊆ root.atlas.V (old b) ∧
      (∀ v, C.standard b 0 v = root.atlas.standard (old b) 0 v) ∧
      (∀ q, (C.line b).frame.line (0, q) 1 = (root.atlas.line (old b)).frame.line (0, q) 1)) :
    let C' := Eq.rec (motive := fun (z : MPt) _ =>
      H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => z) keep) C e.symm
    ∀ b, 0 ∈ C'.X b →
      0 ∈ root.atlas.X (old b) ∧ root.atlas.index (old b) = t (C'.index b) ∧
      C'.V b ⊆ root.atlas.V (old b) ∧
      (∀ v, C'.standard b 0 v = root.atlas.standard (old b) 0 v) ∧
      (∀ q, (C'.line b).frame.line (0, q) 1 = (root.atlas.line (old b)).frame.line (0, q) 1) := by
  cases e
  exact h

-- Two retained roots need not be equal as structures. Compare their
-- labels, angles, standard maps and frames through the original atlas.
-- On the conjugate side, the relabelling fixes each active old label.
private lemma real_top_at_roots
    (hAttach : T_9_12_reattach_real_marked_slices_v1)
    (hIso : T_9_12_real_pair_iso_near_sky_v1)
    {k : ℕ} {ι V E U C α δ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype δ]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := δ) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p : H1PassiveParameterV1 k) {n : ℕ}
    (A Abar : H4FineRealChartV1 (k := k) (ι := ι) n)
    (r root : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (rb rootbar : H4OriginalRootAtEndpointV1 (α := α)
      (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) 0)
    (rc : H4OriginalRootAtEndpointV1 (α := α)
      (conjOpTuple (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)) 0)
    (hRoots : Thm912FineRealRootPairV1Projective F f₁ p A Abar r rb)
    (hKeep : h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) root)
    (hKeepb : h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (h4ConjParamV1 p, (0 : MPt)) rootbar)
    (hrc : IsConjugateOriginalRootV1 rootbar rc) :
    let pbar := h4ConjParamV1 p
    let Λ := L p.1 p.2
    let Q := O p.1 p.2
    let Qc := conjOpTuple (O pbar.1 pbar.2)
    let R := A.R p
    let Rc := conjOpTuple (Abar.R pbar)
    let J := conjCalibratedAffineHom (Abar.J_aff_orig pbar)
    IsIndependentOperatorObjectV2 Λ Qc → IsIndependentOperatorObjectV2 Λ Q →
    IsIndependentOperatorObjectV2 Λ Rc → IsIndependentOperatorObjectV2 Λ R →
    IsOpFiniteRefinementV2 Qc Rc Abar.ref → IsOpFiniteRefinementV2 Q R A.ref →
    (∃ u : CalibratedAffineHom (Fin n) ι, u.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Rc) (opToCalibratedAffine Qc) u) →
    (∃ v : CalibratedAffineHom (Fin n) ι, v.base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Q) v) →
    IsCalibratedAffineComparison (opToCalibratedAffine Qc) (opToCalibratedAffine Q) J →
    Thm912RefinedRealGermV1 Qc Q Rc R J (A.comp p) →
    Thm912RealTopIsoV1 (Λ := Λ) p A Abar rc root := by
  intro pbar Λ Q Qc R Rc J hQc hQ hRc hR hRefc hRef hu hv hJ hGerm
  obtain ⟨γ, γb, fγ, fγb, Ct, Cs, old, oldb, hr, hrb, _, _, hIndex, hSlice, hLine,
    hIndexb, hLineb, hStandb, _, _, _, hc, _, _, _, hPhys⟩ := hRoots
  let _ := fγ
  let _ := fγb
  obtain ⟨_, _, hVr, hSr, hLr, _⟩ := hr
  obtain ⟨_, _, hVrb, hSrb, hLrb, _⟩ := hrb
  obtain ⟨hi, hX, hV, hS, hL, _⟩ := hKeep
  obtain ⟨hib, hXb, hVb, hSb, hLb, _⟩ := hKeepb
  obtain ⟨_, _, t, _, hFix, hLabels, hLc, hSc, _⟩ := hrc
  have e := congrArg (fun u : CalibratedAffineHom (Fin n) (Fin n) => u.base 0) hc
  have hc0 := hGerm.2.1
  intro Lt ht
  refine hIso Λ Qc Q rc root J (A.J_aff_orig p) Lt Rc R Abar.ref A.ref (A.comp p)
    hQc hQ hJ ht hRc hR hRefc hRef hu hv hGerm.1 hGerm.2.2.1 hc0 ?_
  refine hAttach Qc Q Rc R Abar.ref A.ref (A.comp p) hc0 rc root Cs _ oldb old
    hQc hQ hRc hR hRefc hRef ?_ ?_ (hPhys e)
  · intro a _
    have hm := hIndexb a
    have hf := hFix (oldb a) ((hXb _ 0).mpr hm.2.1)
    obtain ⟨hic, hxc, hvc⟩ := hLabels (oldb a)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hxc]
      exact Set.mem_univ _
    · rw [hic, hf, hib]
      exact hm.1
    · rw [hvc, hf]
      intro q hq
      change (![star (q 1), star (q 0)] : H3ModQ) ∈ rootbar.atlas.V (oldb a)
      rw [hVb, ← hVrb]
      exact hm.2.2.2 hq
    · intro v
      rw [hStandb, hSc, hf, hSrb, hSb]
    · intro q
      rw [hLineb, hLc, hf, hLrb, hLb]
  · refine real_top_transport e Ct A.ref root old ?_
    intro b _
    have hm := hIndex b
    refine ⟨(hX _ 0).mpr hm.2, (hi _).trans hm.1, ?_, ?_, ?_⟩
    · rw [hV, ← hVr]
      exact (hSlice.1 b).2
    · intro v
      rw [hSlice.2.1, hSr, hS]
    · intro q
      rw [hLine, hLr, hL]

/-- Use the chart witnesses of the given fine lift to recover its actual
comparison. For the prescribed endpoint roots, form the two squares anew
using the same assignment. Reattach the unchanged comparison and identify
it with every eligible upper leg on a common refinement near the sky. -/
private theorem S_9_12_actual_real_top_normalized_v1_projective_v1_v1
    (hFamily : T_9_12_real_beta_on_paired_family_v1_projective_v1)
    (hMixed : T_9_12_real_beta_fixed_square_v1)
    (hConj : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hRefConj : T_9_12_conjugate_operator_refinement_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hAttach : T_9_12_reattach_real_marked_slices_v1)
    (hIso : T_9_12_real_pair_iso_near_sky_v1) :
    T_9_12_actual_real_top_normalized_v1_projective_v1 := by
  intro Can β hShared
  have hF : Thm912RealBetaOnPairedFamilyAtV1Projective Can β := hFamily Can β hShared
  refine ⟨hF, ?_⟩
  intro k ι V E U C α δ _ _ _ _ _ _ _ a Tin Rrad D L O sites F K Ω₀ hPair
    f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT ε M paramSwap Ω n A W_gl P_gl
    hLift m p hp
  let pbar := h4ConjParamV1 p
  let U₁ := A m
  let U₂ := A (paramSwap m)
  obtain ⟨hpb, hΛ, hQ, hb, hg, hgb, r, rb, hRoots, hG₀, hGb₀,
    _, _, _, _, _, _, _, _, hSame⟩ :=
    hF F K Ω₀ hPair f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
      ε M paramSwap Ω n A W_gl P_gl hLift m p hp
  refine ⟨hpb, hΛ, ?_⟩
  intro root rootbar hKeep hKeepb
  obtain ⟨hCan, hGerm, hBeta⟩ := hShared.1
  have hG := hG₀.trans ((hBeta _ _ root hQ).2.1 _ (hBeta _ _ r hQ).1)
  have hGb := hGb₀.trans ((hBeta _ _ rootbar hb).2.1 _ (hBeta _ _ rb hb).1)
  have mixed := hMixed Can β hCan hBeta _ _ hΛ _ _ root rootbar hQ hb
  obtain ⟨h0bar, rc, rcQ, hrc, hrcQ, _⟩ := mixed.2
  refine ⟨hQ, hb, hg, hgb, hG, hGb, hGerm _ _ _ hg _ hG, hGerm _ _ _ hgb _ hGb,
    h0bar, rc, rcQ, hrc, hrcQ, ?_⟩
  have hSide := (hLift.1 m).2.1.2.2.2.1
  have hSideBar := (hLift.1 (paramSwap m)).2.1.2.2.2.1
  have hOrig := hSide.2.2.2.2.1
  obtain ⟨hJ, hRev, hRevJ, hJRev, _, _⟩ := hOrig.2.2.2.1 p hp.2
  obtain ⟨hR, hRc, hRef, hRefb, _, hFromBase, _, hFrom, _⟩ :=
    hSide.2.2.2.2.2.2.2.1 p hp.2
  obtain ⟨hRb, _, _, _, _, hbFromBase, _, hbFrom, _⟩ :=
    hSideBar.2.2.2.2.2.2.2.1 pbar hpb.2
  have hRefc := hRefConj _ _ _ hb hRb hRefb
  have hFromc := hCal.2.2.2.2.2.2.1 _ _ _ _ _ hbFrom
  have hΛ' : star (L pbar.1 pbar.2) = L p.1 p.2 :=
    (congrArg star hΛ).trans (star_star _)
  have hQc : IsIndependentOperatorObjectV2 (L p.1 p.2) (conjOpTuple (O pbar.1 pbar.2)) :=
    hΛ' ▸ hConj.1 hb
  have hNorm (s : H4OriginalRootAtEndpointV1 (α := α) (conjOpTuple (O pbar.1 pbar.2)) 0)
      (hs : IsConjugateOriginalRootV1 rootbar s) :
      Thm912RealTopIsoV1 (Λ := L p.1 p.2) p U₁ U₂ s root :=
    real_top_at_roots hAttach hIso F f₁ p U₁ U₂ r root rb rootbar s hRoots hKeep hKeepb hs
      hQc hQ hRc hR hRefc hRef
      ⟨conjCalibratedAffineHom (U₂.h_from pbar), real_top_conj_id _ hbFromBase, hFromc⟩
      ⟨U₁.h_from p, hFromBase, hFrom⟩ hRev hSame.2.1
  have hSq := fun s t =>
    mixed.1 s t (U₁.J_aff_orig p) (U₂.J_aff_orig pbar) hJ hRev hRevJ hJRev
  exact ⟨⟨hSq rc rcQ, hNorm rc hrc⟩, fun s t hs _ => ⟨hSq s t, hNorm s hs⟩⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_actual_real_top_normalized_v1_projective_v1_v1
    (arg0 : T_5_7_affine_recognition_v1)
    (arg1 : T_5_7_calibrated_affine_equivalence_v1)
    (arg2 : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (arg3 : T_9_12_real_beta_fixed_square_v1)
    (arg4 : T_h_4c2d_conj_op_and_root_atlas_v1)
    (arg5 : T_9_12_conjugate_operator_refinement_v1)
    (arg6 : T_9_12_reattach_real_marked_slices_v1)
    (arg7 : T_9_12_real_pair_iso_near_sky_v1) :
    T_9_12_actual_real_top_normalized_v1_projective_v1 := by
  have aux0 : T_9_12_real_beta_on_paired_family_v1_projective_v1 := @ProjectiveStep0.S_9_12_real_beta_on_paired_family_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3)
  exact @ProjectiveStep1.S_9_12_actual_real_top_normalized_v1_projective_v1_v1 (@aux0) (@arg3) (@arg4) (@arg5) (@arg1) (@arg6) (@arg7)

end ProjectiveTwistorEinsteinGerms.Cards
end
