module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Statement Card: S3.4a2a2a (`local_gluing_phase_helpers`)

Pure phase-geometry, nested conic-tube shrinking, and analytic family-output packaging
helpers for `S3.4a2a2` (`T_h_4c2d_lorentz_family_local_gluing_phase_v1`):
1. `phase_eq_of_cocycle`: exact fiberwise phase-map agreement on `h2ConicTube (p9ToH2Pt y₁₀) r`
   from the paired contact cocycle + Identity Theorem + Darboux contact-form derivatives.
2. `build_tubes`: 4-step nested conic-tube construction `(Ω_D, r, V_1, V_2)` for
   `Φ_b`, `Φ_J1`, `Φ_a`, `Φ_J2inv`.
3. `out_families`: joint analyticity packaging for `phiInv_b1`, `JOp₂_bar`, `O.phiOp a₁ a₂`,
   and `JOp₁`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Statement card S3.4a2a2a: phase-cocycle equality, nested conic tubes, and analytic
family output packaging for `S3.4a2a2`. -/
def T_h_4c2d_lorentz_family_local_gluing_phase_helpers_v1 : Prop :=
  (∀ {ι : Type} {n₁ n₂ : ℕ} {Lam : ℂ}
    {O_p Obar_p : IndependentOperatorTuple ι}
    {R1_p Rbar1_p : IndependentOperatorTuple (Fin n₁)}
    {R2_p Rbar2_p : IndependentOperatorTuple (Fin n₂)}
    {J_rev1_p : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_rev2_p : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp1_p JOp2_p : F1ZSym → F1ZSym}
    {a₁ a₂ b₁ b₂ : ι} {i₁ j₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    {y₁₀ yp : P9Pt} {r : ℝ}
    {V_1 V_2 V_3 V2_src : Set F1PhasePt}
    {W₁ W₂ : Set P9Pt},
    IsIndependentOperatorObjectV2 Lam O_p →
    IsIndependentOperatorObjectV2 Lam Obar_p →
    IsOpen V_1 → f1IsConic V_1 → V_1 ⊆ f1ConicSector →
    IsOpen V_2 → f1IsConic V_2 → V_2 ⊆ f1ConicSector →
    IsOpen V_3 → f1IsConic V_3 → V_3 ⊆ f1ConicSector →
    IsOpen V2_src → f1IsConic V2_src → V2_src ⊆ f1ConicSector →
    h2ConicTube (p9ToH2Pt y₁₀) r ⊆ opCompDtgt Rbar1_p R1_p J_rev1_p i₁ j₁ →
    h2ConicTube (p9ToH2Pt y₁₀) r ⊆ O_p.OOp b₁ b₂ →
    V_1 ⊆ Rbar1_p.UOp i₁ → V_1 ⊆ Obar_p.OOp a₁ a₂ →
    V_2 ⊆ Obar_p.UOp a₂ → V2_src ⊆ Rbar2_p.UOp i₂ →
    V_3 ⊆ O_p.UOp b₂ →
    V_3 ⊆ opCompDtgt Rbar2_p R2_p J_rev2_p i₂ j₂ →
    Set.MapsTo (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (h2ConicTube (p9ToH2Pt y₁₀) r) V_3 →
    Set.MapsTo (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁) (h2ConicTube (p9ToH2Pt y₁₀) r) V_1 →
    Set.MapsTo (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) V_1 V_2 →
    Set.MapsTo (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂) V_3 V2_src →
    ContinuousOn (f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)) V_1 →
    ContinuousOn (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂) V_3 →
    ContinuousOn (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)) (h2ConicTube (p9ToH2Pt y₁₀) r) →
    f1IsSheafLocalOpMap (Rbar1_p.UOp i₁) (opCompDtgt Rbar1_p R1_p J_rev1_p i₁ j₁)
      JOp1_p (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁) →
    f1IsSheafLocalOpMap (Rbar2_p.UOp i₂) (opCompDtgt Rbar2_p R2_p J_rev2_p i₂ j₂)
      JOp2_p (opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂) →
    IsOpen W₁ → IsOpen W₂ →
    yp ∈ Metric.ball y₁₀ r →
    yp ∈ W₁ → O_p.phiY b₁ b₂ yp ∈ W₂ →
    (∀ y₁' : P9Pt, y₁' ∈ W₁ → y₁' ∈ O_p.OY b₁ b₂ → O_p.phiY b₁ b₂ y₁' ∈ W₂ →
      y₁' ∈ J_rev1_p.Vtgt j₁ → O_p.phiY b₁ b₂ y₁' ∈ J_rev2_p.Vtgt j₂ →
      AtlasInChart Rbar1_p.OY (J_rev1_p.fInv (j₁, y₁')) i₁ →
      AtlasInChart Rbar2_p.OY (J_rev2_p.fInv (j₂, O_p.phiY b₁ b₂ y₁')) i₂ →
      Obar_p.phiY a₁ a₂ (atlasCoord Rbar1_p.phiY (J_rev1_p.fInv (j₁, y₁')) i₁) =
        atlasCoord Rbar2_p.phiY (J_rev2_p.fInv (j₂, O_p.phiY b₁ b₂ y₁')) i₂) →
    ∀ q ∈ h2ConicTube (p9ToH2Pt y₁₀) r,
      f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂) (opCompPhaseMap Rbar1_p J_rev1_p i₁ j₁ q) =
        opCompPhaseMap Rbar2_p J_rev2_p i₂ j₂ (f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂) q)) ∧
  (∀ {E : Type} [TopologicalSpace E]
    {Ω_0 : Set E} {p₀ : E} {V_3 V_2_init V_1_init U_0_init : Set F1PhasePt}
    {y₁₀ : P9Pt} {q₂ qbar₁ qbar₂ : F1PhasePt}
    {Φ_J2inv Φ_a Φ_J1 Φ_b : E → F1PhasePt → F1PhasePt},
    IsOpen Ω_0 → p₀ ∈ Ω_0 →
    IsOpen V_3 → f1IsConic V_3 →
    IsOpen V_2_init → f1IsConic V_2_init →
    IsOpen V_1_init → f1IsConic V_1_init →
    IsOpen U_0_init → f1IsConic U_0_init →
    q₂ ∈ V_3 → Φ_b p₀ (f1ContactToPhase y₁₀ 1) ∈ V_3 →
    qbar₂ ∈ V_2_init → qbar₂ ∈ f1ConicSector →
    qbar₁ ∈ V_1_init → qbar₁ ∈ f1ConicSector →
    f1ContactToPhase y₁₀ 1 ∈ U_0_init →
    Φ_J2inv p₀ qbar₂ = q₂ →
    (∃ c : ℂ, c ≠ 0 ∧ Φ_a p₀ qbar₁ = (qbar₂.1, c • qbar₂.2)) →
    Φ_J1 p₀ (f1ContactToPhase y₁₀ 1) = qbar₁ →
    ContinuousOn (fun x : E × F1PhasePt => Φ_J2inv x.1 x.2) (Ω_0 ×ˢ V_2_init) →
    (∀ p ∈ Ω_0, ∀ q ∈ V_2_init, ∀ c : ℂ, c ≠ 0 →
      Φ_J2inv p (q.1, c • q.2) = ((Φ_J2inv p q).1, c • (Φ_J2inv p q).2)) →
    ContinuousOn (fun x : E × F1PhasePt => Φ_a x.1 x.2) (Ω_0 ×ˢ V_1_init) →
    (∀ p ∈ Ω_0, ∀ q ∈ V_1_init, ∀ c : ℂ, c ≠ 0 →
      Φ_a p (q.1, c • q.2) = ((Φ_a p q).1, c • (Φ_a p q).2)) →
    ContinuousOn (fun x : E × F1PhasePt => Φ_J1 x.1 x.2) (Ω_0 ×ˢ U_0_init) →
    (∀ p ∈ Ω_0, ∀ q ∈ U_0_init, ∀ c : ℂ, c ≠ 0 →
      Φ_J1 p (q.1, c • q.2) = ((Φ_J1 p q).1, c • (Φ_J1 p q).2)) →
    ContinuousOn (fun x : E × F1PhasePt => Φ_b x.1 x.2) (Ω_0 ×ˢ U_0_init) →
    (∀ p ∈ Ω_0, ∀ q ∈ U_0_init, ∀ c : ℂ, c ≠ 0 →
      Φ_b p (q.1, c • q.2) = ((Φ_b p q).1, c • (Φ_b p q).2)) →
    ∃ (Ω_D : Set E) (r : ℝ) (V_1 V_2 : Set F1PhasePt),
      IsOpen Ω_D ∧ p₀ ∈ Ω_D ∧ Ω_D ⊆ Ω_0 ∧ 0 < r ∧
      IsOpen V_1 ∧ f1IsConic V_1 ∧ V_1 ⊆ V_1_init ∧
      IsOpen V_2 ∧ f1IsConic V_2 ∧ V_2 ⊆ V_2_init ∧
      h2ConicTube (p9ToH2Pt y₁₀) r ⊆ U_0_init ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_b p) (h2ConicTube (p9ToH2Pt y₁₀) r) V_3) ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_J1 p) (h2ConicTube (p9ToH2Pt y₁₀) r) V_1) ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_a p) V_1 V_2) ∧
      (∀ p ∈ Ω_D, Set.MapsTo (Φ_J2inv p) V_2 V_3)) ∧
  (∀ {k : ℕ} {ι : Type} {n₁ n₂ : ℕ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {JOp₁ : H1PassiveParameterV1 k → Fin n₁ → F1ZSym → F1ZSym}
    {JOp₂_bar : H1PassiveParameterV1 k → Fin n₂ → F1ZSym → F1ZSym}
    {phiInv_b1 : H1PassiveParameterV1 k → F1ZSym → F1ZSym}
    {a₁ a₂ : ι} {i₁ : Fin n₁} {j₂ : Fin n₂}
    {Ω_loc Ω_j1 Ω_j2b Ω_b1 Ω_b2 : Set (H1PassiveParameterV1 k)}
    {U_loc V_1 V_2 V_3 V1_src V1_tgt U_tgt_b1 U_rev_b1 V2b_src V2b_tgt U_src_b2 U_tgt_b2 : Set F1PhasePt}
    {Φ_J1 ΦInv_b Φ_a Φ_J2_bar Φ_J2inv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt},
    IsOpen Ω_loc →
    Ω_loc ⊆ Ω_j1 → h4ConjParamV1 ⁻¹' Ω_loc ⊆ Ω_j2b →
    Ω_loc ⊆ Ω_b1 → h4ConjParamV1 ⁻¹' Ω_loc ⊆ Ω_b2 →
    IsOpen U_loc → f1IsConic U_loc → U_loc ⊆ V1_tgt →
    IsOpen V_1 → f1IsConic V_1 → V_1 ⊆ V1_src → V_1 ⊆ f1ConjPhaseSet U_tgt_b2 →
    IsOpen V_2 → f1IsConic V_2 → V_2 ⊆ f1ConjPhaseSet V2b_tgt → V_2 ⊆ f1ConjPhaseSet U_src_b2 →
    IsOpen V_3 → f1IsConic V_3 → V_3 ⊆ U_rev_b1 → V_3 ⊆ f1ConjPhaseSet V2b_src →
    IsOpen U_tgt_b1 → f1IsConic U_tgt_b1 →
    (∀ p ∈ Ω_loc, Set.MapsTo (ΦInv_b p) V_3 U_tgt_b1) →
    (∀ p ∈ Ω_loc, Set.MapsTo (Φ_J1 p) U_loc V_1) →
    (∀ p ∈ Ω_loc, Set.MapsTo (Φ_a p) V_1 V_2) →
    (∀ p ∈ Ω_loc, Set.MapsTo (Φ_J2inv p) V_2 V_3) →
    (∀ p r, Φ_J2inv p r = let s := Φ_J2_bar (h4ConjParamV1 p) (conjVec r.1, conjVec r.2); (conjVec s.1, conjVec s.2)) →
    (∀ p q, Φ_a p q = f1ContactSymplect ((h4ConjParamOpV1 O p).phiY a₁ a₂) ((h4ConjParamOpV1 O p).cY a₁ a₂) q) →
    (∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_b1 → IsOpen W_src → f1IsConic W_src → W_src ⊆ U_tgt_b1 →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_rev_b1 →
      (∀ p ∈ Ω', Set.MapsTo (ΦInv_b p) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun p => phiInv_b1 p (P p))) →
    (∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_j2b → IsOpen W_src → f1IsConic W_src → W_src ⊆ V2b_src →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ V2b_tgt →
      (∀ pb ∈ Ω', Set.MapsTo (Φ_J2_bar pb) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun pb => JOp₂_bar pb j₂ (P pb))) →
    (∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_b2 → IsOpen W_src → f1IsConic W_src → W_src ⊆ U_src_b2 →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_tgt_b2 →
      (∀ pb ∈ Ω', Set.MapsTo (f1ContactSymplect ((O pb.1 pb.2).phiY a₁ a₂) ((O pb.1 pb.2).cY a₁ a₂)) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun pb => (O pb.1 pb.2).phiOp a₁ a₂ (P pb))) →
    (∀ (Ω' : Set (H1PassiveParameterV1 k)) (W_src W_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω' → Ω' ⊆ Ω_j1 → IsOpen W_src → f1IsConic W_src → W_src ⊆ V1_src →
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ V1_tgt →
      (∀ p ∈ Ω', Set.MapsTo (Φ_J1 p) W_tgt W_src) →
      f4FamilyIsAnalytic m Ω' W_src P → f4FamilyIsAnalytic m Ω' W_tgt (fun p => JOp₁ p i₁ (P p))) →
    (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_loc V_3 (fun p => phiInv_b1 p (f1ZCoordY c))) ∧
    (∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_3) P →
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) (fun pb => JOp₂_bar pb j₂ (P pb))) ∧
    (∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_2) P →
      f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_loc) (f1ConjPhaseSet V_1) (fun pb => (O pb.1 pb.2).phiOp a₁ a₂ (P pb))) ∧
    (∀ P : H1PassiveParameterV1 k → F1ZSym,
      f4FamilyIsAnalytic 0 Ω_loc V_1 P →
      f4FamilyIsAnalytic 0 Ω_loc U_loc (fun p => JOp₁ p i₁ (P p))))

end ProjectiveTwistorEinsteinGerms.Cards

end
