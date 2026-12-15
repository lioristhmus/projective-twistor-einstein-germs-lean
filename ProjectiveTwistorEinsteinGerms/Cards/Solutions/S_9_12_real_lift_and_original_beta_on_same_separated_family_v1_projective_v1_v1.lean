module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_restrict_same_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_same_root_beta_fiber_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_lorentz_paired_symmetric_window_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set

/-- A supplied open germ window containing the whole retained paired core
can be intersected with its conjugate and with the existing compatible window.
No original parameter point or its physical conjugate is discarded. -/
private def T_h_4c2d_lorentz_paired_symmetric_window_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K Ω₀ W : Set (H1PassiveParameterV1 k)),
    IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω₀ → IsOpen W → K ⊆ W →
    let Ω := Ω₀ ∩ (W ∩ h4ConjParamV1 ⁻¹' W)
    IsPairedLorentzCompatibleOpFamilyV1Projective F K Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ W
end

-- Proof adapted from S_h_4c2d_lorentz_paired_symmetric_window_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set

private lemma pairedWindowConjContinuous {k : ℕ} :
    Continuous (h4ConjParamV1 (k := k)) := by
  have hv : Continuous (fun p : GenerationParam k => fun i : Fin k => star (p i)) :=
    continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
  exact (hv.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)

private lemma pairedWindowConjInvolution {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (funext fun i => star_star (p.1 i)) (star_star p.2)

private theorem S_h_4c2d_lorentz_paired_symmetric_window_v1_projective_v1_v1 :
    T_h_4c2d_lorentz_paired_symmetric_window_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K Ω₀ W hP hW hKW
  try dsimp only
  obtain ⟨hKc, hKne, hKb, hKsym, hΩo, hKΩ, hΩF, hΩsym, hL⟩ := hP
  refine ⟨⟨hKc, hKne, hKb, hKsym, hΩo.inter (hW.inter (hW.preimage pairedWindowConjContinuous)),
    ?_, ?_, ?_, ?_⟩, fun _ hp => hp.1, fun _ hp => hp.2.1⟩
  · exact fun p hp => ⟨hKΩ hp, hKW hp, hKW (hKsym p hp)⟩
  · exact fun _ hp => hΩF hp.1
  · intro p hp
    refine ⟨hΩsym p hp.1, hp.2.2, ?_⟩
    change h4ConjParamV1 (h4ConjParamV1 p) ∈ W
    rw [pairedWindowConjInvolution]
    exact hp.2.1
  · exact fun p hp => hL p hp.1


end ProjectiveStep0
end

-- Local proposition from T_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Produce the Real-slice lift and curved naturality on the original
retained family from one old relative cap at each original occurrence.
The relative representative is restricted, not replaced, on the paired
parameter window. This does not assert independence of arbitrary lifts. -/
private def T_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      {P_sky : Set (H1PassivePointV1 k)}
      (realBase realRetained : Set (Fin k → ℝ)),
      H1RelativeContactSkyCoordinatesV1 F.param P_sky
        (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
      IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
      let K_R : Set (H1PassiveParameterV1 k) :=
        h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
      ∀ (Vg : Set (H1PassiveParameterV1 k)), IsOpen Vg → K_R ⊆ Vg →
      let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Vg i)
      let Kc : Set (H1PassivePointV1 k) :=
        {w | w ∈ F.base.pointCore ∧ w.1 ∈ Vg ∧ w.2 = 0}
      let S := h4c2dRetainedSkyInputsV1 Kc ∅ (fun _ => False)
      ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] (cap : ∀ i, Set (A i)) (e : ∀ i, ↥(cap i) → Z),
        (∀ i, IsOpen (cap i)) → (∀ i, Topology.IsOpenEmbedding (e i)) →
        (∀ i j (x : ↥(cap i)) (y : ↥(cap j)),
          e i x = e j y ↔
            x.val.val.1 = y.val.val.1 ∧ AtlasSame (O x.val.val.1.1 x.val.val.1.2).OY
              (O x.val.val.1.1 x.val.val.1.2).phiY (i,x.val.val.2) (j,y.val.val.2)) →
        (∀ u : ↥S, ∃ (i : ι) (x : ↥(cap i)),
          x.val.val.1 = u.val.1.1 ∧
          AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
            (O u.val.1.1.1 u.val.1.1.2).phiY
            (h4c2dRetainedSkyReadV1 O u.val) (i,x.val.val.2)) →
      ∃ (Ω₀ : Set (H1PassiveParameterV1 k))
        (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (M : ℕ) (paramSwap : Fin M → Fin M)
        (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
        (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
        (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
        (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
        (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
        (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
        (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
        (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
        (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
        (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
        (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
        (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
        (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
        (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
        (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
        (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
        (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
        (r_G ρ_N r_N K_N Tm_N : ℝ)
        (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        -- Automatic Identity-Theorem upgrade from real slice to paired complex neighborhood Ω₀
        IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ ∧
        -- Complete Part 1 paired complex lift verbatim (M1: includes rootAtlas.flat, G uniqueness,
        -- B5 triple-overlap associator cocycle, common uniform Gevrey-1 bounds, J.7, & jets)
        IsPairedLorentzRealFamilyLiftV1Projective F K_R Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
          h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
          q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
          G gN F_N φ_exp ψ_exp γ_N P_LT ∧
        (∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m →
          ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n) (y : P9Pt),
            AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY
              ((O p.1 p.2).Q 0 ab1 ab2 z) (ref m j, y) →
            y ∈ (R m p).UY j →
            AtlasInChart (R m p).OY ((R m p).Q 0 ab1 ab2 z) j) ∧
        -- Real-slice real-analyticity, real Lorentzian Einstein family gR, & real-compatible diagram D
        IsRealSliceDiagramAndRealAnalyticCompatV1Projective D L realBase realRetained Rrad M paramSwap Ω n
          chartSwap U_tgt U_sq U_ov V_mod V_sq JOp TOp ZOp straight τ_J
          ρ_N r_N K_N Tm_N gN F_N γ_N P_LT
end

-- Proof adapted from S_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem S_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1_projective_v1_v1
    (h31 : T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1)
    (hSymm : T_h_4c2d_lorentz_paired_symmetric_window_v1_projective_v1)
    (hRestrict : T_h_4c2d_h1_restrict_same_germ_v1)
    (hPart1 : T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1)
    (h35 : T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1) :
    T_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1_projective_v1 := by
  classical
  obtain ⟨hUpgrade, -⟩ := h31
  obtain ⟨-, -, -, -, hReal⟩ := h35
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F P_sky realBase realRetained
    hRel hR K_R Vg hVg hKVg A Kg Sg Z _ _ cap e hOpen hEmbed hEq hCover
  obtain ⟨Ω₀, hP₀⟩ := hUpgrade F realBase realRetained hR
  let W := Ω₀ ∩ (Vg ∩ h4ConjParamV1 ⁻¹' Vg)
  obtain ⟨hP, _, hWVg⟩ := hSymm F K_R Ω₀ Vg hP₀ hVg hKVg
  have hWo : IsOpen W := hP.2.2.2.2.1
  let Kc : Set (H1PassivePointV1 k) :=
    {w | w ∈ F.base.pointCore ∧ w.1 ∈ W ∧ w.2 = 0}
  let S := h4c2dRetainedSkyInputsV1 Kc ∅ (fun _ => False)
  have hUS (u : ↥S) : u.val.1 ∈ Kc := by
    rcases u.property with h | h
    · exact h
    · exact False.elim h.2
  let widen (u : ↥S) : ↥Sg :=
    ⟨u.val, Or.inl ⟨(hUS u).1, hWVg (hUS u).2.1, (hUS u).2.2⟩⟩
  have hOld (u : ↥S) : ∃ (i : ι) (x : ↥(cap i)),
      x.val.val.1 = u.val.1.1 ∧
      AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
        (O u.val.1.1.1 u.val.1.1.2).phiY (h4c2dRetainedSkyReadV1 O u.val) (i,x.val.val.2) :=
    hCover (widen u)
  choose tag old holdParam holdRead using hOld
  have hRow (u : ↥S) : (old u).val.val.1 ∈ W := by
    rw [holdParam u]
    exact (hUS u).2.1
  obtain ⟨cap', e', hOpen', hEmb', _, hExact', hRows'⟩ :=
    hRestrict O W Vg hWo hWVg cap e hOpen hEmbed hEq tag old hRow
  have hFinalRows (u : ↥S) : ∃ (i : ι) (x : ↥(cap' i)),
      x.val.val.1 = u.val.1.1 ∧
      AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
        (O u.val.1.1.1 u.val.1.1.2).phiY (h4c2dRetainedSkyReadV1 O u.val) (i,x.val.val.2) := by
    obtain ⟨x,hx,_⟩ := hRows' u
    exact ⟨tag u,x,(congrArg Prod.fst hx).trans (holdParam u),
      (congrArg Prod.snd hx).symm ▸ holdRead u⟩
  obtain ⟨f₁, M, paramSwap, Ω, ρ_base, n, ref, chartSwap, R, h_to, h_from, J_aff_orig, J_aff,
      U_tgt, U_sq, U_ov, JOp, TOp, ZOp, jMod, comp, V_mod, V_mid, V_sq, q0, rZ, rTh, phi_st,
      straight, iso, isoInv, τ_J, W_gl, P_gl, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp,
      γ_N, P_LT, hLift, hB8⟩ :=
    hPart1 F K_R W hRel hP cap' e' hOpen' hEmb' hExact' hFinalRows
  refine ⟨W, f₁, M, paramSwap, Ω, ρ_base, n, ref, chartSwap, R, h_to, h_from, J_aff_orig, J_aff,
      U_tgt, U_sq, U_ov, JOp, TOp, ZOp, jMod, comp, V_mod, V_mid, V_sq, q0, rZ, rTh, phi_st,
      straight, iso, isoInv, τ_J, W_gl, P_gl, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp,
      γ_N, P_LT, hP, hLift, hB8, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hΩL⟩ := hP
  obtain ⟨-, -, -, -, -, hKcov, -, hpair, -, -, hchart, -, -, -, -, hdual, -⟩ := hLift
  exact hReal F realBase realRetained f₁ M paramSwap Ω ρ_base n ref chartSwap R h_to h_from
    J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh phi_st
    straight iso isoInv τ_J r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
    hR hKcov (fun m => (hchart m).1)
    (fun m p hp => (hΩL p ((hpair m).2.1 hp)).1) hdual


end ProjectiveStep1
end

-- Local proposition from T_h_4c2d_real_lift_from_same_separated_representative_v2.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Produce the Real-slice lift and curved naturality on the original
retained family from one old relative cap at each original occurrence.
The relative representative is restricted, not replaced, on the paired
parameter window. This does not assert independence of arbitrary lifts. -/
private def T_h_4c2d_real_lift_from_same_separated_representative_v2_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      {P_sky : Set (H1PassivePointV1 k)}
      (realBase realRetained : Set (Fin k → ℝ)),
      H1RelativeContactSkyCoordinatesV1 F.param P_sky
        (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
      IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
      let K_R : Set (H1PassiveParameterV1 k) :=
        h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
      ∀ (Vg : Set (H1PassiveParameterV1 k)), IsOpen Vg → K_R ⊆ Vg →
      Vg ⊆ F.param →
      let Kc : Set (H1PassivePointV1 k) :=
        {w | w ∈ F.base.pointCore ∧ w.1 ∈ Vg ∧ w.2 = 0}
      H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := Z) F Vg Kc ∅ (fun _ => False) →
      ∃ (Ω₀ : Set (H1PassiveParameterV1 k))
        (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (M : ℕ) (paramSwap : Fin M → Fin M)
        (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
        (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
        (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
        (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
        (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
        (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
        (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
        (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
        (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
        (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
        (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
        (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
        (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
        (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
        (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
        (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
        (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
        (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
        (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
        (r_G ρ_N r_N K_N Tm_N : ℝ)
        (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
        (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
        (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        -- Automatic Identity-Theorem upgrade from real slice to paired complex neighborhood Ω₀
        IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ ∧
        -- Complete Part 1 paired complex lift verbatim (M1: includes rootAtlas.flat, G uniqueness,
        -- B5 triple-overlap associator cocycle, common uniform Gevrey-1 bounds, J.7, & jets)
        IsPairedLorentzRealFamilyLiftV1Projective F K_R Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
          h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
          q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
          G gN F_N φ_exp ψ_exp γ_N P_LT ∧
        (∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m →
          ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n) (y : P9Pt),
            AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY
              ((O p.1 p.2).Q 0 ab1 ab2 z) (ref m j, y) →
            y ∈ (R m p).UY j →
            AtlasInChart (R m p).OY ((R m p).Q 0 ab1 ab2 z) j) ∧
        -- Real-slice real-analyticity, real Lorentzian Einstein family gR, & real-compatible diagram D
        IsRealSliceDiagramAndRealAnalyticCompatV1Projective D L realBase realRetained Rrad M paramSwap Ω n
          chartSwap U_tgt U_sq U_ov V_mod V_sq JOp TOp ZOp straight τ_J
          ρ_N r_N K_N Tm_N gN F_N γ_N P_LT
end

-- Proof adapted from S_h_4c2d_real_lift_from_same_separated_representative_v2_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

private theorem S_h_4c2d_real_lift_from_same_separated_representative_v2_projective_v1_v1
    (hLift : T_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1_projective_v1) :
    T_h_4c2d_real_lift_from_same_separated_representative_v2_projective_v1 := by
  intro k ι V E U C α β Z _ _ _ _ _ _ _ _ _ a Tin R D L O sites F _P_sky
    realBase realRetained _hCoord hReal KR Vg hVg hKR hVgF Kc H
  let e (i : ι) : ↥(H.cap i) → Z := Subtype.val ∘ (H.coord i).symm
  have hEmb (i : ι) : IsOpenEmbedding (e i) :=
    (H.chart_open i).isOpenEmbedding_subtypeVal.comp (H.coord i).symm.isOpenEmbedding
  have hPin (i j : ι) (x : ↥(H.cap i)) (y : ↥(H.cap j)) :
      e i x = e j y ↔
        x.val.val.1 = y.val.val.1 ∧
        AtlasSame (O x.val.val.1.1 x.val.val.1.2).OY (O x.val.val.1.1 x.val.val.1.2).phiY
          (i,x.val.val.2) (j,y.val.val.2) := by
    simpa only [e,Function.comp_apply,Homeomorph.apply_symm_apply] using
      H.same i j ((H.coord i).symm x) ((H.coord j).symm y)
  refine hLift F realBase realRetained H.sky hReal Vg hVg hKR H.cap e H.cap_open hEmb hPin ?_
  intro u
  let s := u.val.1
  let P := O s.1.1 s.1.2
  have hk : s ∈ Kc := by
    rcases u.property with h | ⟨h, _⟩
    · exact h
    · exact h.elim
  have hs : s ∈ F.base.pointCore := hk.1
  obtain ⟨i, v, hAngle, hv⟩ :=
    F.base.whole_sky s hs u.val.2.1 u.val.2.2.1 u.val.2.2.2
  let σ := P.modPatch i
  let y := P.Q s.2 σ.1 σ.2 (v 0,v 1)
  let y₀ := h4c2dRetainedSkyReadV1 O u.val
  obtain ⟨x,hx⟩ := H.original_labelled_reads u i v hv hAngle
  have hs₀ : s ∈ F.skyParent := F.skyParent_core hs
  have hSame : AtlasSame P.OY P.phiY y₀ y :=
    (F.sky_at s hs₀).1 _ _ _ _ _ _ hAngle
  have hMod := F.base.locally_standard s (F.base.pointCore_subset hs)
  have hyIn : AtlasInChart P.OY y i :=
    ((hMod.2.1 i (v 0,v 1) 1).mp (F.base.labelledCore_actual i _ hv).2).2
  have hpΩ : s.1 ∈ Vg := hk.2.1
  have hAt : IsHoloAtlas 5 P.UY P.OY P.phiY :=
    (F.base.fibre s.1 (F.param_subset (hVgF hpΩ))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have ht := hAt.2.2.2.2.2.2.1 y₀.1 y.1 i y₀.2 hSame.1
    (by rw [hSame.2]; exact hyIn)
  have hTrans : AtlasSame P.OY P.phiY y₀ (i,atlasCoord P.phiY y i) :=
    ⟨ht.1, ht.2.symm.trans (congrArg (P.phiY y.1 i) hSame.2)⟩
  refine ⟨i,x,?_,?_⟩
  · exact congrArg Prod.fst hx
  · rw [show x.val.val.2 = atlasCoord P.phiY y i from congrArg Prod.snd hx]
    exact hTrans


end ProjectiveStep2
end

-- Local proposition from T_9_12_paired_lorentz_metric_at_original_beta_fibre_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology Matrix

/-- The canonical reassignment at the exact retained root agrees with
the decoded metric of the same paired Lorentz presentation at the same
parameter. No equality of raw metric functions or replacement root is
assumed. -/
private def T_9_12_paired_lorentz_metric_at_original_beta_fibre_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k))
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
    (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
    (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
    (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
    (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
    (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
    (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
    (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
    (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
    (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
    (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
    (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
    (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (r_G ρ_N r_N K_N Tm_N : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (Can : J6eCanonicalModelAssignment) (βChosen : J6eObjectBetaAssignment Can),
    (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
      (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
      g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
    (∀ (Λ : ℂ) {j α' : Type} [Fintype α'] (O' : IndependentOperatorTuple j)
      (root : H4OriginalRootAtEndpointV1 (α := α') O' 0) (hO : IsIndependentOperatorObjectV2 Λ O'),
      IsValidJ6eObjectBetaEntry Λ O' root Can (βChosen Λ O' root hO)) →
    Ω₀ ⊆ F.param →
    IsPairedLorentzRealFamilyLiftV1Projective F K_sym Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R h_to h_from
      J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
      q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl
      r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT →
    ∀ p ∈ K_sym, ∀ (root : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0),
      let g : MetricField := fun x => G (p,x)
      let Λ := L p.1 p.2
      ∃ (hO : IsIndependentOperatorObjectV2 Λ (O p.1 p.2)) (hg : IsMarkedEinsteinGerm Λ g),
        let b := βChosen Λ (O p.1 p.2) root hO
        CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g ∧
        IsValidJ6eObjectBetaEntry Λ (O p.1 p.2) root Can b ∧
        g =ᶠ[𝓝 (0 : Point)] b.gE ∧ Can Λ g hg = Can Λ b.gE b.hgE
end

-- Proof adapted from S_9_12_paired_lorentz_metric_at_original_beta_fibre_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep3
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology Matrix

private theorem S_9_12_paired_lorentz_metric_at_original_beta_fibre_v1_projective_v1_v1 (hFibre : T_9_12_same_root_beta_fiber_v1) :
    T_9_12_paired_lorentz_metric_at_original_beta_fibre_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_sym Ω₀ f₁
    M paramSwap Ω ρ_base n ref chartSwap R h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov
    JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl
    r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT Can βChosen hGerm hValid hPar hLift p hp root
  obtain ⟨_,_,_,_,_,hCov,hSub,_,_,hMetric,_⟩ := hLift
  have hpCov := hCov hp
  obtain ⟨_,hRec,hg,_⟩ := hMetric p hpCov
  have hO := F.base.fibre p (F.param_subset (hPar (hSub hpCov)))
  have hβ := hValid (L p.1 p.2) (O p.1 p.2) root hO
  exact ⟨hO,hg,hRec,hβ,hFibre Can βChosen hGerm (L p.1 p.2) (O p.1 p.2)
    root hO (fun x => G (p,x)) hg hRec hβ⟩


end ProjectiveStep3
end

-- Proof adapted from S_9_12_real_lift_and_original_beta_on_same_separated_family_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep4

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem S_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1_v1
    (hReal : T_h_4c2d_real_lift_from_same_separated_representative_v2_projective_v1)
    (hBeta : T_9_12_paired_lorentz_metric_at_original_beta_fibre_v1_projective_v1) :
    T_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1 := by
  intro k ι V E U C α β Z _ _ _ _ _ _ _ _ _ a Tin Rrad D L O sites F P_sky realBase realRetained
    Can βChosen hGerm hValid hSky hRealCompat K_R Vg hVg hK hF Kc H
  obtain ⟨Ω₀,f₁,M,paramSwap,Ω,ρ_base,n,ref,chartSwap,R,h_to,h_from,J_aff_orig,J_aff,U_tgt,U_sq,U_ov,
    JOp,TOp,ZOp,jMod,comp,V_mod,V_mid,V_sq,q0,rZ,rTh,phi_st,straight,iso,isoInv,τ_J,W_gl,P_gl,
    r_G,ρ_N,r_N,K_N,Tm_N,G,gN,F_N,φ_exp,ψ_exp,γ_N,P_LT,hCompat,hLift,hMembership,hDiagram⟩ :=
    hReal F realBase realRetained hSky hRealCompat Vg hVg hK hF H
  refine ⟨Ω₀,f₁,M,paramSwap,Ω,ρ_base,n,ref,chartSwap,R,h_to,h_from,J_aff_orig,J_aff,U_tgt,U_sq,U_ov,
    JOp,TOp,ZOp,jMod,comp,V_mod,V_mid,V_sq,q0,rZ,rTh,phi_st,straight,iso,isoInv,τ_J,W_gl,P_gl,
    r_G,ρ_N,r_N,K_N,Tm_N,G,gN,F_N,φ_exp,ψ_exp,γ_N,P_LT,hCompat,hLift,hMembership,hDiagram,?_⟩
  exact hBeta F K_R Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R h_to h_from J_aff_orig J_aff
    U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh phi_st straight iso isoInv τ_J
    W_gl P_gl r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT Can βChosen hGerm hValid
    hCompat.2.2.2.2.2.2.1 hLift


end ProjectiveStep4
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1_v1
    (arg0 : T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1)
    (arg1 : T_h_4c2d_h1_restrict_same_germ_v1)
    (arg2 : T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1)
    (arg3 : T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1)
    (arg4 : T_9_12_same_root_beta_fiber_v1) :
    T_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1 := by
  have aux0 : T_h_4c2d_lorentz_paired_symmetric_window_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_lorentz_paired_symmetric_window_v1_projective_v1_v1
  have aux1 : T_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1_projective_v1 := @ProjectiveStep1.S_h_4c2d_lorentz_family_real_lift_from_original_incidence_v1_projective_v1_v1 (@arg0) (@aux0) (@arg1) (@arg2) (@arg3)
  have aux2 : T_h_4c2d_real_lift_from_same_separated_representative_v2_projective_v1 := @ProjectiveStep2.S_h_4c2d_real_lift_from_same_separated_representative_v2_projective_v1_v1 (@aux1)
  have aux3 : T_9_12_paired_lorentz_metric_at_original_beta_fibre_v1_projective_v1 := @ProjectiveStep3.S_9_12_paired_lorentz_metric_at_original_beta_fibre_v1_projective_v1_v1 (@arg4)
  exact @ProjectiveStep4.S_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1_v1 (@aux2) (@aux3)

end ProjectiveTwistorEinsteinGerms.Cards
end
