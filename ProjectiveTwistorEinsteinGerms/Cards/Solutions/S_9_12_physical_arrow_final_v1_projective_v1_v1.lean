module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_final_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_tubes_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_moving_marked_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_both_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_roots_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_physical_arrow_regular_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix BigOperators

/-- H.1, H.4 and J.6. Joint regularity in both moving module charts
for the actual comparison at the indicated base points. The angular
slit equation is derived at one direction, using the two original
line frames, cone vectors, contact unit and sky frames. No joint
regularity of any module image or inverse is required. -/
private def T_9_12_physical_arrow_regular_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ ι' V' E' U' C' α' γ' : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    [Fintype ι'] [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C'] [Fintype α'] [Fintype γ']
    {a a' : GenerationInput k} {Tin R Tin' R' : ℝ}
    {D : ConditionedDiagramData k V E U C} {D' : ConditionedDiagramData k V' E' U' C'}
    {L L' : GenerationParam k → ℂ → ℂ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple ι'}
    {sites sites' : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {F' : H1BoundedIndependentFamilyRelativeV2 (α := α') (β := γ') a' Tin' R' D' L' O' sites'}
    {c : α} {d : α'} {si sj : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c si q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F' d sj r Bj Uj)
    {B Ω₀ B' : Set (H1PassivePointV1 k)} {W₀ : Set H3ModQ}
    {P Rv V'₀ W : Set F1PhasePt}
    {Ψ : H1PassivePointV1 k → F1PhasePt → F1PhasePt}
    {A' : H1PassivePointV1 k → F1ZSym → F1ZSym}
    (e b : H1PassivePointV1 k → H1PassivePointV1 k)
    (χ η : H1PassivePointV1 k → H3ModQ → H3ModQ)
    (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ)
    (P₁ P₂ : H1PassivePointV1 k → MPt → MPt)
    (h' : H1PassivePointV1 k → OpPhysicalComparison ι' ι)
    (inv : H1PassivePointV1 k → OpModSec → OpModSec),
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let Q' := fun p : H1PassivePointV1 k => O' p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F'.base.rootAtlas.index d
    let y := fun p (z : H3ModQ) => atlasCoord (Q p).phiY
      ((Q p).Q p.2 ((Q p).modPatch i).1 ((Q p).modPatch i).2 (z 0,z 1)) i
    let y' := fun p (z : H3ModQ) => atlasCoord (Q' p).phiY
      ((Q' p).Q p.2 ((Q' p).modPatch j).1 ((Q' p).modPatch j).2 (z 0,z 1)) j
    let r₀ := χ p₀ q₀
    let O₁ := fun p => h4ReindexPointV1 (Q' (e p)) (P₁ p)
    let O₂ := fun p => h4ReindexPointV1 (Q p) (P₂ p)
    let x := fun p => (h' p).affHom.base 0
    let Φ := fun p => opCompPhaseMap (O₁ p) (h' p).affHom j i
    let A := fun p => (h' p).kOp j i
    let tr := fun p => (h' p).FMod j i
    let Lf := fun p v => I.iso p (tr p (J.isoInv (e p) v))
    let Lb := fun p w => J.iso (e p) (inv p (I.isoInv p w))
    let u := fun p => (h' p).affHom.unit j i (y' (e p) (χ p q₀))
    let es := fun p => (Q' (e p)).coneFrame (e p).2
    let et := fun p => (Q p).coneFrame p.2
    let ls := fun p => (F'.base.rootAtlas.line d).frame.line (e p,χ p q₀) 1
    let lt := fun p => (F.base.rootAtlas.line c).frame.line (p,q₀) 1
    let ks := fun p => (Q' (e p)).skyFrame (e p).2 j (χ p q₀ 0,χ p q₀ 1)
    let kt := fun p => (Q p).skyFrame p.2 i (q₀ 0,q₀ 1)
    let contact := fun p => (u p)⁻¹ * kt p / ks p
    let m := fun p => (et p / es p * contact p) * ls p / lt p
    let Src := fun p => Σ rs : MPt → ι' → H3ModQ → Prop,
      H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O₁ p) (fun _ => (0 : MPt)) rs
    let Tgt := fun p => Σ rt : MPt → ι → H3ModQ → Prop,
      H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₂ p) (fun _ => x p) rt
    ∀ (cs : ∀ p, p ∈ Ω₀ → Src p) (ct : ∀ p, p ∈ Ω₀ → Tgt p),
    IsOpen Ω₀ → p₀ ∈ Ω₀ → IsOpen W₀ → q₀ ∈ W₀ →
    IsOpen B' → MapsTo e Ω₀ B' → LeftInvOn b e Ω₀ → LeftInvOn e b B' →
    AnalyticOnNhd ℂ e Ω₀ → AnalyticOnNhd ℂ b B' →
    AnalyticOnNhd ℂ (fun x : H1PassivePointV1 k × H3ModQ => χ x.1 x.2) (Ω₀ ×ˢ W₀) →
    AnalyticAt ℂ (fun x : H1PassivePointV1 k × H3ModQ => η x.1 x.2) (p₀,r₀) →
    (∀ p ∈ Ω₀, LeftInvOn (η p) (χ p) W₀) →
    (∀ p ∈ Ω₀, ∀ z ∈ W₀, ∀ t : ℂ, t ≠ 0 →
      let a := (h' p).affHom.unit j i (y' (e p) (χ p z)) * t
      a ≠ 0 ∧ Φ p (f1ContactToPhase (y p z) t) = f1ContactToPhase (y' (e p) (χ p z)) a) →
    p₀ ∈ I.Ω → e p₀ ∈ J.Ω → q₀ ∈ Metric.ball q I.rV → r₀ ∈ Metric.ball r J.rV →
    p₀ ∈ B → f1ContactToPhase (y p₀ q₀) 1 ∈ W →
    h912InverseEdgeV1 B P Rv V'₀ W Φ Ψ A A' →
    AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => Φ z.1 z.2) (B ×ˢ Rv) →
    AnalyticOnNhd ℂ (fun z : H1PassivePointV1 k × F1PhasePt => Ψ z.1 z.2) (B ×ˢ V'₀) →
    (∀ p ∈ B, h1ChosenStraighteningLiouvilleV1 (Φ p) Rv) →
    (∀ p ∈ Ω₀, P₁ p 0 = (e p).2 ∧ P₂ p (x p) = p.2) →
    (∀ p ∈ Ω₀, p ∈ B → Rv ⊆ opCompDtgt (O₁ p) (O₂ p) (h' p).affHom j i) →
    (∀ p (hp : p ∈ Ω₀), ∃ ρ E₀ ϕ ξ, IsRootedOpPhysicalComparisonV1
      (O₁ p) (O₂ p) ρ E₀ ϕ ξ (h' p) (cs p hp).2 (ct p hp).2) →
    (∀ p ∈ Ω₀, ∀ Y, IsOpen Y → Y ⊆ W₀ →
      let X := χ p '' Y
      let Ws := h1SymbolCone X
      let Wt := h1SymbolCone Y
      IsOpen X ∧ OpCompModBiPair (O₁ p) (O₂ p) (h' p).affHom j i Ws Wt ∧
      (∀ l v, opModIsAnalytic l Ws v → opModEqOn Ws (inv p (tr p v)) v) ∧
      ∀ l w, opModIsAnalytic l Wt w →
        opModIsAnalytic l Ws (inv p w) ∧ opModEqOn Wt (tr p (inv p w)) w) →
    (∀ p ∈ Ω₀, (∃ Λ, IsIndependentOperatorObjectV2 Λ (O₁ p) ∧
      IsIndependentOperatorObjectV2 Λ (O₂ p)) ∧ h4HasLocalSkyModuleDataV1 (O₂ p) (x p)) →
    -- A designated window of the rooted comparison on the actual
    -- labels. Only the germs of the angle and the original markings at
    -- scale one are identified. No common radius for these windows.
    (∀ p (hp : p ∈ Ω₀),
      let Cs := (cs p hp).2
      let Ct := (ct p hp).2
      ∃ R : H4RootedPhysicalSliceWindowV1 (h := (h' p).affHom) (k := (h' p).kOp) Cs Ct,
        R.P.i = j ∧ R.P.j = i ∧ q₀ ∈ R.window ∧
        (∀ᶠ z in 𝓝 q₀, R.P.angle z = χ p z) ∧
        (Cs.line R.s).frame.line (0,χ p q₀) 1 = ls p ∧
        (Ct.line R.t).frame.line (x p,q₀) 1 = lt p ∧
        (∀ Y : Set H3ModQ, IsOpen Y → χ p q₀ ∈ Y →
          ∀ v, opModIsAnalytic 0 (h1SymbolCone Y) v →
            opModPrincipal 0 (Cs.standard R.s 0 v) (χ p q₀ 0,χ p q₀ 1) 1 =
            opModPrincipal 0 (F'.base.rootAtlas.standard d (e p) v) (χ p q₀ 0,χ p q₀ 1) 1) ∧
        (∀ Y : Set H3ModQ, IsOpen Y → q₀ ∈ Y →
          ∀ w, opModIsAnalytic 0 (h1SymbolCone Y) w →
            opModPrincipal 0 (Ct.standard R.t (x p) w) (q₀ 0,q₀ 1) 1 =
            opModPrincipal 0 (F.base.rootAtlas.standard c p w) (q₀ 0,q₀ 1) 1)) →
    ∃ (Ω' : Set (H1PassivePointV1 k)) (St Z Ss : Set H3ModQ),
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω₀ ∧ Ω' ⊆ B ∧ Ω' ⊆ I.Ω ∧ MapsTo e Ω' J.Ω ∧
      IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ W₀ ∧ St ⊆ Metric.ball q I.rV ∧
      IsOpen Z ∧ Z ⊆ Metric.ball r J.rV ∧ IsOpen Ss ∧ r₀ ∈ Ss ∧
      AnalyticOnNhd ℂ m Ω' ∧
      (∀ p ∈ Ω', m p ≠ 0 ∧ opModPrincipal 0 (Lf p opModGen0) (q₀ 0,q₀ 1) 1 = m p) ∧
      (∀ μ ∈ Ω',
        let X := χ μ '' St
        IsOpen X ∧ IsPreconnected X ∧ χ μ q₀ ∈ X ∧ X ⊆ Z ∧ Ss ⊆ X ∧
        MapsTo (η μ) X St ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
          opModIsAnalytic d (h1SymbolCone St) (Lf μ v) ∧
          opModEqOn (h1SymbolCone X) (Lb μ (Lf μ v)) v) ∧
        ∀ d w, opModIsAnalytic d (h1SymbolCone St) w →
          opModIsAnalytic d (h1SymbolCone X) (Lb μ w) ∧
          opModEqOn (h1SymbolCone St) (Lf μ (Lb μ w)) w) ∧
      h4JointModuleFamilyV1 Ω' St 0 (fun μ => Lf μ opModGen0) ∧
      h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => Lb μ opModGen0) ∧
      ∀ (Δ : Set (H1PassivePointV1 k)), IsOpen Δ → Δ ⊆ Ω' →
        (∀ d v, h4JointModuleFamilyV1 Δ Z d v →
          (∀ μ ∈ Δ, opModIsAnalytic d (h1SymbolCone (χ μ '' St)) (v μ)) ∧
          h4JointModuleFamilyV1 Δ St d (fun μ => Lf μ (v μ))) ∧
        (∀ d w, h4JointModuleFamilyV1 Δ St d w →
          h4JointModuleFamilyV1 Δ Ss d (fun μ => Lb μ (w μ)))
end

-- Proof adapted from S_9_12_physical_arrow_regular_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- Retain the chart calculations from the old standard module proof.
-- The middle physical comparison now acts between two objects.
private lemma contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private lemma opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((h1.2.2.2.2.1 r).1 qt hqt).add ((h2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt)
        rw [(h1.2.2.2.2.1 r).2 qt hqt c hc, (h2.2.2.2.2.1 r).2 qt hqt c hc, mul_add]⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hKc hK
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hKc hK
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun r qt hqt => ?_⟩
  calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
      ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
    (hu : opModIsAnalytic d W u) :
    opModIsAnalytic d W (opModSmul a0 u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hu.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change a0 * h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (a0 * h3ModPiece (opModToH3Form d u) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt c hc]; ring⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hK
  refine ⟨‖a0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
  change ‖a0 * opModToH3Form d u r qt.1 qt.2‖ ≤ ‖a0‖ * M * A ^ r * r.factorial
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)


private abbrev MSet := Set ((ℂ × ℂ) × ℂ)
private abbrev MMap := OpModSec → OpModSec
private abbrev OMap := F1ZSym → F1ZSym
private abbrev Act := F1ZSym → OpModSec → OpModSec

private def linOn (X Y : MSet) (f : MMap) : Prop :=
  (∀ d v w, opModIsAnalytic d X v → opModIsAnalytic d X w →
    opModEqOn X v w → opModEqOn Y (f v) (f w)) ∧
  (∀ d v w, opModIsAnalytic d X v → opModIsAnalytic d X w →
    opModEqOn Y (f (opModAdd v w)) (opModAdd (f v) (f w))) ∧
  (∀ d a v, opModIsAnalytic d X v →
    opModEqOn Y (f (opModSmul a v)) (opModSmul a (f v))) ∧
  (∀ d v, opModIsAnalytic d X v → opModIsAnalytic d Y (f v))

private def acts (U : Set F1PhasePt) (X : MSet) (a : Act) : Prop :=
  ∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d X v →
    opModIsAnalytic (m+d) X (a P v)

private def sends (U V : Set F1PhasePt) (A : OMap) : Prop :=
  ∀ m P, f1ZIsAnalytic m U P → f1ZIsAnalytic m V (A P)

private theorem linComp {X Y Z : MSet} {f g : MMap}
    (hf : linOn X Y f) (hg : linOn Y Z g) : linOn X Z (fun v => g (f v)) := by
  have af := hf.2.2.2
  refine ⟨fun d v w hv hw h => hg.1 d _ _ (af d _ hv) (af d _ hw) (hf.1 d v w hv hw h),
    ?_, ?_, fun d v hv => hg.2.2.2 d _ (af d v hv)⟩
  · intro d v w hv hw
    have e := hg.1 d _ _ (af d _ (opModAdd_analytic hv hw))
      (opModAdd_analytic (af d _ hv) (af d _ hw)) (hf.2.1 d v w hv hw)
    exact fun k pt hpt => (e k pt hpt).trans (hg.2.1 d _ _ (af d _ hv) (af d _ hw) k pt hpt)
  · intro d a v hv
    have e := hg.1 d _ _ (af d _ (opModSmul_analytic a hv))
      (opModSmul_analytic a (af d _ hv)) (hf.2.2.1 d a v hv)
    exact fun k pt hpt => (e k pt hpt).trans (hg.2.2.1 d a _ (af d _ hv) k pt hpt)

private theorem semiComp {X Y Z : MSet} {U V : Set F1PhasePt}
    {a b c : Act} {f g : MMap} {A B : OMap}
    (ha : acts U X a) (hb : acts V Y b) (hA : sends U V A)
    (hf : h4IsOpModSemiOn U X Y a b A f) (hg : h4IsOpModSemiOn V Y Z b c B g) :
    h4IsOpModSemiOn U X Z a c (fun P => B (A P)) (fun v => g (f v)) := by
  have h := linComp (f:=f) (g:=g) (X:=X) (Y:=Y) (Z:=Z)
    ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1⟩ ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1⟩
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro m d P v hP hv
  have hQ := hA m P hP
  have hw := hf.2.2.2.1 d _ hv
  have h1 := hg.1 (m+d) _ _ (hf.2.2.2.1 _ _ (ha m d P v hP hv))
    (hb m d _ _ hQ hw) (hf.2.2.2.2 m d P v hP hv)
  exact fun k pt ht => (h1 k pt ht).trans (hg.2.2.2.2 m d _ _ hQ hw k pt ht)

-- U is the symbol source of f. V is the source of the reverse map.
-- The operator cancellation and action comparison may use a smaller
-- cone W inside V, as long as it still lifts the whole module domain Y.
private theorem semiBack {X Y : MSet} {U V W : Set F1PhasePt}
    {a b : Act} {f g : MMap} {A B : OMap}
    (ha : acts U X a) (hb : acts V Y b) (hA : sends U W A) (hB : sends V U B)
    (hAB : ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (A (B P)) P)
    (hcon : ∀ m d P Q v w, f1ZIsAnalytic m W P → f1ZIsAnalytic m V Q →
      opModIsAnalytic d Y v → opModIsAnalytic d Y w → f1ZEqOn W P Q →
      opModEqOn Y v w → opModEqOn Y (b P v) (b Q w))
    (hf : h4IsOpModSemiOn U X Y a b A f) (hg : linOn Y X g)
    (hL : ∀ d v, opModIsAnalytic d X v → opModEqOn X (g (f v)) v)
    (hR : ∀ d w, opModIsAnalytic d Y w → opModEqOn Y (f (g w)) w) :
    h4IsOpModSemiOn V Y X b a B g := by
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  intro m d P w hP hw
  have hQ := hB m P hP
  have hv := hg.2.2.2 d _ hw
  have h1 := hf.2.2.2.2 m d _ _ hQ hv
  have h2 := hcon m d _ _ _ _ (hA m _ hQ) hP (hf.2.2.2.1 _ _ hv) hw (hAB _ _ hP) (hR d w hw)
  have h3 := ha m d _ _ hQ hv
  have h4 := hg.1 (m+d) _ _ (hb _ _ _ _ hP hw) (hf.2.2.2.1 _ _ h3)
    (fun k pt ht => ((h1 k pt ht).trans (h2 k pt ht)).symm)
  exact fun k pt ht => (h4 k pt ht).trans (hL _ _ h3 k pt ht)

private theorem coneMono {X Y : Set H3ModQ} (h : X ⊆ Y) : h1SymbolCone X ⊆ h1SymbolCone Y :=
  fun _ hp => ⟨h hp.1,hp.2⟩

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

private theorem modRestrict (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X Y : Set H3ModQ} (ho : IsOpen X) (hs : X ⊆ Y)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Y) v) :
    opModIsAnalytic d (h1SymbolCone X) v := by
  have hg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h1SymbolCone_open ho) h1SymbolCone_conic
  have hm : opModToH3Set (h1SymbolCone X) ⊆ opModToH3Set (h1SymbolCone Y) :=
    fun _ hx => coneMono hs hx
  exact ⟨fun k hk p hp => hv.1 k hk p (coneMono hs hp), hg.2.1,hg.2.2.1,hg.2.2.2.1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hm, fun p hp => (hv.2.2.2.2.1 r).2 p (hm hp)⟩,
    fun K hk hK => hv.2.2.2.2.2 K hk (hK.trans hm)⟩

private theorem semiRestrict (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    {X Y : Set H3ModQ} {Z : MSet} {U : Set F1PhasePt} {a b : Act} {f : MMap} {A : OMap}
    (ho : IsOpen X) (hs : X ⊆ Y) (hf : h4IsOpModSemiOn U (h1SymbolCone X) Z a b A f) :
    h4IsOpModSemiOn U (h1SymbolCone Y) Z a b A f := by
  refine ⟨fun d v w hv hw e => hf.1 d v w (modRestrict h ho hs hv) (modRestrict h ho hs hw)
    (fun k p hp => e k p (coneMono hs hp)), ?_,?_,?_,?_⟩
  · exact fun d v w hv hw => hf.2.1 d v w (modRestrict h ho hs hv) (modRestrict h ho hs hw)
  · exact fun d c v hv => hf.2.2.1 d c v (modRestrict h ho hs hv)
  · exact fun d v hv => hf.2.2.2.1 d v (modRestrict h ho hs hv)
  · exact fun m d P v hP hv => hf.2.2.2.2 m d P v hP (modRestrict h ho hs hv)

section
variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui) {p : H1PassivePointV1 k}
    {V1 : Set H3ModQ}

private theorem chartLin (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    let W := h1SymbolCone V1
    linOn W W (I.iso p) ∧ linOn W W (I.isoInv p) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (I.isoInv p (I.iso p v)) v) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (I.iso p (I.isoInv p v)) v) ∧
    ∀ (A : Set F1PhasePt) (z h : ℝ), 0 < z → z ≤ I.rZ → 0 < h → h ≤ I.rTh →
      IsOpen A → f1IsConic A → A ⊆ (O p.1.1 p.1.2).UOp (F.base.rootAtlas.index c) →
      MapsTo (I.phi p) (h3Tube V1 z h) A →
      ∀ (m d : ℤ) P v, f1ZIsAnalytic m A P → opModIsAnalytic d W v →
        opModEqOn W (I.iso p ((O p.1.1 p.1.2).modAct p.2 (F.base.rootAtlas.index c) P v))
          (opStdModAct m d (I.straight p P) (I.iso p v)) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have hc := I.chosen p hp
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 V1 ho hs
  have hw : {pt ∈ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) |
      (![pt.1.1,pt.1.2] : H3ModQ) ∈ V1} = h1SymbolCone V1 := by
    ext pt
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hstd.1 _).2 pt hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hv) pt.2 hn,hv⟩
  rw [hw] at hl
  obtain ⟨he,ha,hm,hv,hi,hact⟩ := hl
  exact ⟨⟨fun d v w h1 h2 e => (he d v w h1 h2 e).1,
           fun d v w h1 h2 => (ha d v w h1 h2).1,
           fun d t v h => (hm d t v h).1,fun d v h => (hv d v h).1⟩,
         ⟨fun d v w h1 h2 e => (he d v w h1 h2 e).2,
           fun d v w h1 h2 => (ha d v w h1 h2).2,
           fun d t v h => (hm d t v h).2,fun d v h => (hv d v h).2⟩,
         fun d v h => (hi d v h).1,fun d v h => (hi d v h).2,hact⟩

-- At an axis point, one nonzero scale suffices by conicity.
private theorem chartLift (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV)
    {A : Set F1PhasePt} (ha : IsOpen A) (hc : f1IsConic A) (hu : A ⊆ I.U_rev)
    (hm : ∀ z ∈ V1, I.phi p (h1ChosenStraighteningAxisV1 z 1) ∈ A) :
    OpModDomLiftsInto (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) A (h1SymbolCone V1) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have h := I.chosen p hp
  have hd : h1SymbolCone V1 ⊆ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) :=
    fun pt hpt => by simpa using h.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hpt.1) pt.2 hpt.2
  refine ⟨ha,hc,hu.trans (I.rev_op p hp),h1SymbolCone_open ho,h1SymbolCone_conic,hd,?_⟩
  intro pt hpt
  have hmem : h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1 ∈
      h3Tube (Metric.ball q I.rV) I.rZ I.rTh ∩ h3Lambda0Set :=
    ⟨h3Tube_lam0_mem (hs hpt.1) I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  obtain ⟨t,ht,he⟩ := h.2.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hmem' := hm _ hpt.1
  rw [he] at hmem'
  have hs' := hc _ hmem' (pt.2 / t) (div_ne_zero hpt.2 ht)
  rw [contactToPhase_scale _ _ _ ht] at hs'
  exact ⟨((hstd.2.1 _ _ _).mp (hd hpt)).2,hs'⟩

private theorem chartSemi (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV)
    {z t : ℝ} (hz : 0 < z) (hz' : z ≤ I.rZ) (ht : 0 < t) (ht' : t ≤ I.rTh) :
    let S := h3Tube V1 z t
    let A := I.U_rev ∩ I.phiInv p ⁻¹' S
    let W := h1SymbolCone V1
    let b := (O p.1.1 p.1.2).modAct p.2 (F.base.rootAtlas.index c)
    OpModDomLiftsInto (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) A W ∧
    MapsTo (I.phi p) S A ∧
    acts S W h4GermStdModAct ∧ acts A W b ∧ sends S A (I.straightInv p) ∧
    h4IsOpModSemiOn A W W b h4GermStdModAct (I.straight p) (I.iso p) ∧
    h4IsOpModSemiOn S W W h4GermStdModAct b (I.straightInv p) (I.isoInv p) := by
  intro S A W b
  obtain ⟨P,hU,_,R,hR⟩ := I.inverse p hp _ z t ho hs hz hz' ht ht'
  have he : P.U = A := hU
  have ha : IsOpen A := he ▸ P.open_U
  have hc : f1IsConic A := he ▸ P.conic_U
  have hm : MapsTo (I.phi p) S A := he ▸ P.into_U
  have lift := chartLift I hp ho hs ha hc (fun _ hx => hx.1)
    (fun _ hx => hm (h3Tube_lam0_mem hx hz ht one_ne_zero))
  have std := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have act : acts A W b := fun m d a v => std.2.2.2.2.2.1 _ _ _ m d a v lift
  have so := h3Tube_open ho z t
  have sc := h3Tube_conic V1 z t
  have germ := h.2.2.1 S W so sc (h1SymbolCone_open ho) h1SymbolCone_conic
    (fun _ hx => h3Tube_lam0_mem hx.1 hz ht hx.2)
  have fwd : sends A S (I.straight p) := by
    rw [← he]
    exact fun m a h' => ((R.forward _ _ P.open_U P.conic_U Subset.rfl so sc Subset.rfl
      P.into_U).2.2.2.2.1 m a h').1
  have rev : sends S A (I.straightInv p) := by
    rw [← he,← hR]
    exact fun m a h' => ((R.backward _ _ so sc Subset.rfl P.open_U P.conic_U Subset.rfl
      P.into_tube).2.2.2.2.1 m a h').1
  have cancel : ∀ m a, f1ZIsAnalytic m S a → f1ZEqOn S (I.straight p (I.straightInv p a)) a := by
    rw [← hR]
    exact R.right_inv S so sc Subset.rfl
  obtain ⟨l,r,hl,hr,hh⟩ := chartLin I hp ho hs
  have front : h4IsOpModSemiOn A W W b h4GermStdModAct (I.straight p) (I.iso p) := by
    refine ⟨l.1,l.2.1,l.2.2.1,l.2.2.2,?_⟩
    intro m d a v hv hw
    have e := hh A z t hz hz' ht ht' ha hc lift.2.2.1 hm m d a v hv hw
    have e' := h.1.2.2 V1 z t W m d _ _ ho hz ht (h1SymbolCone_open ho)
      (fun _ hx => ⟨hx.2,hx.1⟩) (fwd _ _ hv) (l.2.2.2 _ _ hw)
    exact fun n u hu => (e n u hu).trans (e' n u hu).symm
  exact ⟨lift,hm,germ.2.1,act,rev,front,semiBack act germ.2.1 fwd rev cancel germ.1 front r hl hr⟩

end

-- The chosen inverse is required only to be analytic on each fibre
-- and cancel there. Congruence follows from the supplied sheaf inverse.
private theorem invCongr {X Y : MSet} {f g b : MMap} (hf : linOn X Y f)
    (hg : ∀ d w, opModIsAnalytic d Y w →
      opModIsAnalytic d X (g w) ∧ opModEqOn Y (f (g w)) w)
    (hb : ∀ d v w, opModIsAnalytic d Y v → opModIsAnalytic d Y w →
      opModEqOn Y v w → opModEqOn X (b v) (b w))
    (hl : ∀ d v, opModIsAnalytic d X v → opModEqOn X (b (f v)) v) :
    ∀ d v w, opModIsAnalytic d Y v → opModIsAnalytic d Y w →
      opModEqOn Y v w → opModEqOn X (g v) (g w) := by
  have same (d) (w) (hw : opModIsAnalytic d Y w) : opModEqOn X (b w) (g w) := by
    obtain ⟨hv,e⟩ := hg d w hw
    have e' := hb d _ _ (hf.2.2.2 d _ hv) hw e
    exact fun l z hz => (e' l z hz).symm.trans (hl d _ hv l z hz)
  intro d v w hv hw e l z hz
  exact (same d v hv l z hz).symm.trans
    ((hb d v w hv hw e l z hz).trans (same d w hw l z hz))

private theorem cancelChart {X Y : MSet} {i i' j j' f g : MMap}
    (hi : linOn Y Y i) (hi' : linOn Y Y i') (hj : linOn X X j) (hj' : linOn X X j')
    (li : ∀ d w, opModIsAnalytic d Y w → opModEqOn Y (i' (i w)) w)
    (rj : ∀ d v, opModIsAnalytic d X v → opModEqOn X (j (j' v)) v)
    (hf : ∀ d v, opModIsAnalytic d X v → opModIsAnalytic d Y (f v))
    (hg : ∀ d w, opModIsAnalytic d Y w → opModIsAnalytic d X (g w))
    (hc : ∀ d v w, opModIsAnalytic d Y v → opModIsAnalytic d Y w →
      opModEqOn Y v w → opModEqOn X (g v) (g w))
    (hl : ∀ d v, opModIsAnalytic d X v → opModEqOn X (g (f v)) v) :
    ∀ d v, opModIsAnalytic d X v → opModEqOn X (j (g (i' (i (f (j' v)))))) v := by
  intro d v hv
  have h1 := hj'.2.2.2 d _ hv
  have h2 := hf d _ h1
  have h3 := hi'.2.2.2 d _ (hi.2.2.2 d _ h2)
  have e := hj.1 d _ _ (hg d _ h3) (hg d _ h2) (hc d _ _ h3 h2 (li d _ h2))
  have e' := hj.1 d _ _ (hg d _ h2) h1 (hl d _ h1)
  exact fun k p hp => (e k p hp).trans ((e' k p hp).trans (rj d _ hv k p hp))

private theorem restrictLift {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {X Y : Set H3ModQ}
    (o : IsOpen X) (s : X ⊆ Y) (h : OpModDomLiftsInto O x i U (h1SymbolCone Y)) :
    OpModDomLiftsInto O x i U (h1SymbolCone X) :=
  ⟨h.1,h.2.1,h.2.2.1,h1SymbolCone_open o,h1SymbolCone_conic,
    (coneMono s).trans h.2.2.2.2.2.1,fun _ hz => h.2.2.2.2.2.2 _ (coneMono s hz)⟩

private theorem reindexLift {ι : Type} {O : IndependentOperatorTuple ι}
    {x y : MPt} {i : ι} {U : Set F1PhasePt} {W : MSet} {P : MPt → MPt}
    (e : P y = x) (h : OpModDomLiftsInto O x i U W) :
    OpModDomLiftsInto (h4ReindexPointV1 O P) y i U W := by
  subst x
  exact h

-- Nonvanishing and analytic dependence of the genuine line and sky
-- factors in an arbitrary old chart.
section
variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui) {p : H1PassivePointV1 k}

private theorem lineData (hp : p ∈ I.Ω) {z : H3ModQ} (hz : z ∈ Metric.ball q I.rV) :
    let Q := O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let l := (F.base.rootAtlas.line c).frame.line (p,z)
    AnalyticAt ℂ (fun u => (F.base.rootAtlas.line c).frame.line u 1) (p,z) ∧
    l 1 ≠ 0 ∧
    AnalyticAt ℂ (fun u : H1PassivePointV1 k × H3ModQ =>
      (O u.1.1.1 u.1.1.2).skyFrame u.1.2 i (u.2 0,u.2 1)) (p,z) ∧
    Q.skyFrame p.2 i (z 0,z 1) ≠ 0 ∧
    AnalyticAt ℂ (fun t : H1PassivePointV1 k => (O t.1.1 t.1.2).coneFrame t.2) p := by
  intro Q i l
  have h := F.base.rootParent_inside c (I.root hp)
  have a := Set.mk_mem_prod (I.root hp) (I.angles hz)
  refine ⟨(F.base.rootAtlas.line c).frame.line_analytic _ a,?_,
    F.base.skyFrame_joint c _ a,?_,F.base.coneVector_joint _ h⟩
  · intro e
    exact one_ne_zero (l.injective (show l 1 = l 0 from e.trans (map_zero l).symm))
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sky,_⟩ := F.base.locally_standard p h
    exact (sky i _ ((I.chosen p hp).2.2.2.2.2.1 z hz 1 one_ne_zero)).2

end

-- Use the scale-one computation of the selected slice hom mark
-- coefficient, for an arbitrary comparison and an arbitrary input
-- principal. Both flat factors are kept until cancellation.
private theorem vec_read (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  ext i
  fin_cases i <;> rfl

private theorem line_scalar (L : ℂ ≃ₗ[ℂ] ℂ) (d : ℂ) : L d = L 1 * d := by
  calc
    L d = L (d • (1 : ℂ)) := by simp [smul_eq_mul]
    _ = L 1 * d := by rw [map_smul,smul_eq_mul,mul_comm]

private theorem single_root_frame_line
    {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i) :
    (h4SingleRootSliceLineV1 A hx hi).frame.line = (A.line a).frame.line := by
  subst i
  rfl

private theorem slit_at_unit
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) (σ : P1P1Chart) (q : ℂ × ℂ) :
    ∃ I : F1ConeCoverIdx, ∃ z ∈ f1SkyConeSlitDom I, h1RootOpMarkV1 I z = (q,1) := by
  obtain ⟨_,_,_,_,_,hCone,_,_,_⟩ := hF3
  let z := f1SkyConeChartInv σ (q.1,q.2,1)
  obtain ⟨hz,hRead⟩ := hCone.2.2.1 σ (q.1,q.2,1) one_ne_zero
  have hCoord : f1SkyConeChartCoord σ z = (q.1,q.2,1) := hRead
  have hSlot : f1SkyConeSlot σ z = (f1SkyConeChartCoord σ z).2.2 := by
    rcases σ with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  refine ⟨(σ,false),z,⟨hz.1,?_⟩,?_⟩
  · change f1SkyConeSlot σ z ∈ f1SlitPlane false
    rw [hSlot,hCoord]
    norm_num [f1SlitPlane]
  · simp only [h1RootOpMarkV1,h1FrameConePointV1,hCoord,ite_true,
      ite_eq_right (by decide : ¬ (1 : Fin 2) = 0)]

private theorem slitAt (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) :
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β]
    (O_s : IndependentOperatorTuple ι) (O_t : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (k : ι → κ → F1ZSym → F1ZSym)
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_s) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O_t) (fun _ => h.base 0) rt)
    (F : ι → κ → OpModSec → OpModSec)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct),
    h4GluedSliceWindowSlitMarkComparisonV1 R F →
    ∀ q ∈ R.window, ∀ (Vs Vt : Set H3ModQ),
    IsOpen Vs → Vs ⊆ R.P.source ∩ Cs.V R.s →
    IsOpen Vt → Vt ⊆ R.window →
    Set.MapsTo R.P.angle Vt Vs → Set.MapsTo R.P.angleInv Vs Vt →
    R.P.angle q ∈ Vs → q ∈ Vt →
    ∀ (Us Ut : Set F1PhasePt),
    OpModDomLiftsInto O_s 0 R.P.i Us (h1SymbolCone Vs) →
    OpModDomLiftsInto O_t (h.base 0) R.P.j Ut (h1SymbolCone Vt) →
    ∀ (e : OpModSec), opModIsAnalytic 0 (h1SymbolCone Vs) e →
      (Ct.line R.t).frame.line (h.base 0,q) 1 *
        opModPrincipal 0 (Ct.standard R.t (h.base 0) (F R.P.i R.P.j e)) (q 0,q 1) 1 =
      (O_t.coneFrame (h.base 0) / O_s.coneFrame 0 * R.contactFactor q) *
        ((Cs.line R.s).frame.line (0,R.P.angle q) 1 *
          opModPrincipal 0 (Cs.standard R.s 0 e) (R.P.angle q 0,R.P.angle q 1) 1) := by
  intro ι κ α β _ _ O_s O_t h k rs rt Cs Ct F R hMark q hRq Vs Vt hs hSs ht hTs
    hAng hInv hqs hqt Us Ut Ls Lt e he
  have href : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false,false),false) := by
    norm_num [f1SkyConeSlitDom,f1SkyConeSet,f1CalibratedConePt,f1SkyConeSlot,f1SlitPlane]
  obtain ⟨Is,zs,hzs,hps⟩ := slit_at_unit hF3 (O_s.modPatch R.P.i) (R.P.angle q 0,R.P.angle q 1)
  obtain ⟨It,zt,hzt,hpt⟩ := slit_at_unit hF3 (O_t.modPatch R.P.j) (q 0,q 1)
  let ps := h1RootOpMarkV1 Is zs
  let pt := h1RootOpMarkV1 It zt
  have hsAng : h1ProjectiveAngleV1 ps = R.P.angle q := by
    change h1ProjectiveAngleV1 (h1RootOpMarkV1 Is zs) = _
    rw [hps]
    exact vec_read _
  have htAng : h1ProjectiveAngleV1 pt = q := by
    change h1ProjectiveAngleV1 (h1RootOpMarkV1 It zt) = _
    rw [hpt]
    exact vec_read _
  have hps' : ps ∈ h1SymbolCone Vs := by
    change h1RootOpMarkV1 Is zs ∈ _
    rw [hps]
    exact ⟨(vec_read _).symm ▸ hqs,one_ne_zero⟩
  have hpt' : pt ∈ h1SymbolCone Vt := by
    change h1RootOpMarkV1 It zt ∈ _
    rw [hpt]
    exact ⟨(vec_read _).symm ▸ hqt,one_ne_zero⟩
  have hfS := Cs.flat_iso 0 ⟨R.s,R.source_base⟩
  have hfT := Ct.flat_iso (h.base 0) ⟨R.t,R.target_base⟩
  let νs := h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
  let νt := h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt
  have hνs : νs ≠ 0 := div_ne_zero (hfS.2.1 Is zs hzs) (hfS.2.1 _ _ href)
  have hνt : νt ≠ 0 := div_ne_zero (hfT.2.1 It zt hzt) (hfT.2.1 _ _ href)
  obtain ⟨hf,hReading,_⟩ := hMark.2 q hRq Vs Vt hs hSs ht hTs hAng hInv Us Ut Ls Lt Is It zs zt
    hzs hzt (congrArg Prod.fst hps) (congrArg Prod.fst hpt) hps' hpt' ⟨e,he⟩
  let S := h4SingleRootSliceLineV1 Cs R.source_base R.source_index
  let U := h4SingleRootSliceLineV1 Ct R.target_base R.target_index
  have hsubS : h1SymbolCone Vs ⊆ h1SymbolCone (Cs.V R.s) := fun _ p => ⟨(hSs p.1).2,p.2⟩
  have hsubT : h1SymbolCone Vt ⊆ h1SymbolCone (Ct.V R.t) := fun _ p => ⟨R.in_target (hTs p.1),p.2⟩
  let ls := (Cs.line R.s).frame.line (0,R.P.angle q) 1
  let lt := (Ct.line R.t).frame.line (h.base 0,q) 1
  let lead := opModPrincipal 0 (Ct.standard R.t (h.base 0) (F R.P.i R.P.j e)) pt.1 pt.2
  let src := opModPrincipal 0 (Cs.standard R.s 0 e) ps.1 ps.2
  have hEq : (lt * lead) * νt * νs =
      (O_t.coneFrame (h.base 0) / O_s.coneFrame 0 * R.contactFactor q) * (ls * src * νs) * νt := by
    have hrS := S.model_reads 0 (Set.mem_singleton _) ps (hsubS hps')
      ⟨Us,h1SymbolCone Vs,Ls,hps',⟨e,he⟩⟩ hsubS
    have hrT := U.model_reads (h.base 0) (Set.mem_singleton _) pt (hsubT hpt')
      ⟨Ut,h1SymbolCone Vt,Lt,hpt',⟨F R.P.i R.P.j e,hf⟩⟩ hsubT
    change
      (U.frame.line (h.base 0,h1ProjectiveAngleV1 pt)
        (U.model (h.base 0) (Set.mem_singleton _) pt (hsubT hpt')
          (Quot.mk _ ⟨Ut,_,Lt,hpt',⟨F R.P.i R.P.j e,hf⟩⟩)) * νt) * νs =
      (O_t.coneFrame (h.base 0) / O_s.coneFrame 0 * R.contactFactor q) *
      (S.frame.line (0,h1ProjectiveAngleV1 ps)
        (S.model 0 (Set.mem_singleton _) ps (hsubS hps')
          (Quot.mk _ ⟨Us,_,Ls,hps',⟨e,he⟩⟩)) * νs) * νt at hReading
    rw [hrS,hrT,hsAng,htAng,line_scalar,line_scalar (S.frame.line _)] at hReading
    have hLineS : S.frame.line = (Cs.line R.s).frame.line :=
      single_root_frame_line Cs R.source_base R.source_index
    have hLineT : U.frame.line = (Ct.line R.t).frame.line :=
      single_root_frame_line Ct R.target_base R.target_index
    rw [hLineS,hLineT] at hReading
    exact hReading
  have hProd : lt * lead =
      (O_t.coneFrame (h.base 0) / O_s.coneFrame 0 * R.contactFactor q) * (ls * src) := by
    apply mul_right_cancel₀ (mul_ne_zero hνt hνs)
    calc
      _ = (lt * lead) * νt * νs := by ring
      _ = _ := hEq.trans (by ring)
  dsimp only [lead,src,pt,ps] at hProd
  rw [hpt,hps] at hProd
  exact hProd

/-- Read the old marked principal, straighten the same semilinear
map and use the moving comparison on the actual open images. -/
private theorem S_9_12_physical_arrow_regular_v1_projective_v1_v1
    (h : T_h_4b2a_linear_and_sheaf_mod_v1)
    (tubes : T_9_12_physical_arrow_tubes_v1_projective_v1)
    (moving : T_9_12_moving_marked_comparison_v1)
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1)
    (propagate : T_h_4c2c_rooted_slit_propagation_and_scaling_v1) :
    T_9_12_physical_arrow_regular_v1_projective_v1 := by
  intro k ι V E U C α γ ι' V' E' U' C' α' γ' _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a a' Tin R Tin' R' D D' L L' O O' sites sites' F F' c d si sj q r Bi Bj Ui Uj I J
    B Ω₀ B' W₀ P Rv V'₀ W Ψ A' e b χ η p₀ q₀ P₁ P₂ h' inv
    Q Q' i j y y' r₀ O₁ O₂ x Φ A tr Lf Lb u es et ls lt ks kt contact m Src Tgt cs ct
    hΩ₀ hp₀ hW₀ hq₀ hoB he hl hr ae ab hχ hη hleft hit hi₀ hj₀ hiq hjr hb₀ hw old aΦ aΨ lΦ
    points domains comp pairs objects frames
  let G := h912RechartPhaseV1 I.phi Φ (J.phiInv ∘ e)
  let H := h912RechartPhaseV1 (J.phi ∘ e) Ψ I.phiInv
  let K := h912RechartOpV1 I.straight A (J.straightInv ∘ e)
  let K' := h912RechartOpV1 (J.straight ∘ e) A' I.straightInv
  let lam := fun p z => (G p (h1ChosenStraighteningAxisV1 z 1)).2 0
  obtain ⟨Ω,ρt,ρs,zt,zs,ht,hs,X,Y,M,N,Rj,ho,hp₀',hΩ,hb,hI,hJ,
    rt,htW,htI,rs,hsJ,hzt,hzt',hht,hht',hzs,hzs',hhs,hhs',_,_,_,_,
    w,ga,ha,alam,anη,aJ,hg,fwd,rev,cancel⟩ :=
    tubes I J (B := B) (P := P) (Rv := Rv) (V'₀ := V'₀) (W := W)
      (Φ := Φ) (Ψ := Ψ) (A := A) (A' := A') e b χ η p₀ q₀
      hΩ₀ hp₀ hW₀ hq₀ hoB he hl hr ae ab hχ hη hleft
      (fun p hp z hz t ht => ⟨_,hit p hp z hz t ht⟩) hi₀ hj₀ hiq hjr hb₀ hw old aΦ aΨ lΦ
  let Vt := Metric.ball q₀ ρt
  let Vs := Metric.ball r₀ ρs
  have hqt : q₀ ∈ Vt := Metric.mem_ball_self rt
  have image (p) (hp : p ∈ Ω) : MapsTo (χ p) Vt Vs := fun z hz => ((hg p hp).2.2 z hz).1

  -- Recover the old unit directly from the lifted ray, before normalizing.
  let point := fun p => I.phi p (h1ChosenStraighteningAxisV1 q₀ 1)
  have ua (p) (hp : p ∈ Ω) : AnalyticAt ℂ u p ∧ u p ≠ 0 := by
    let num := fun p => (Φ p (point p)).2 0
    let den := fun p => (point p).2 0
    have eq (p) (hp : p ∈ Ω) : num p / den p = u p ∧ den p ≠ 0 ∧ u p ≠ 0 := by
      have hi := (I.chosen p (hI hp)).2.2.2.2.2.2.2.2.2.2.1 (h1ChosenStraighteningAxisV1 q₀ 1)
        ⟨h3Tube_lam0_mem hiq I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
      obtain ⟨t,hn,eq⟩ := hi
      have e₀ : den p = t := congrArg (fun z : F1PhasePt => z.2 0) eq
      obtain ⟨hu,hs⟩ := hit p (hΩ hp) q₀ hq₀ t hn
      have e₁ : num p = u p * t := congrArg (fun z : F1PhasePt => z.2 0)
        ((congrArg (Φ p) eq).trans hs)
      exact ⟨by rw [e₀,e₁,mul_div_cancel_right₀ _ hn],e₀.symm ▸ hn,left_ne_zero_of_mul hu⟩
    have hin : h1ChosenStraighteningAxisV1 q₀ 1 ∈ h3Tube Vt zt ht :=
      h3Tube_lam0_mem hqt hzt hht one_ne_zero
    have hpw := old.innerSub (w.subX (w.subM (w.toM p hp hin))).2
    have pa : AnalyticAt ℂ point p := (I.phase_an _ ⟨hI hp,w.subT hin⟩).comp
      (f := fun t => (t,h1ChosenStraighteningAxisV1 q₀ 1)) (analyticAt_id.prod analyticAt_const)
    have fa : AnalyticAt ℂ (fun t => Φ t (point t)) p :=
      (aΦ _ ⟨hb hp,hpw⟩).comp (f := fun t => (t,point t)) (analyticAt_id.prod pa)
    let pr : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (0 : Fin 3) : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have na : AnalyticAt ℂ num p := (pr.analyticAt _).comp fa
    have da : AnalyticAt ℂ den p := (pr.analyticAt _).comp pa
    exact ⟨(na.div da (eq p hp).2.1).congr
      (Filter.eventually_of_mem (ho.mem_nhds hp) fun t ht => (eq t ht).1), (eq p hp).2.2⟩
  have marks (p) (hp : p ∈ Ω) :
      AnalyticAt ℂ m p ∧ m p ≠ 0 ∧ opModPrincipal 0 (Lf p opModGen0) (q₀ 0,q₀ 1) 1 = m p := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hF,_,⟨_,hc⟩,_⟩ := comp p (hΩ hp)
    have hv := hc.self_of_nhds
    have ns : es p ≠ 0 := by
      change (Q' (e p)).coneFrame (e p).2 ≠ 0
      rw [← (points p (hΩ hp)).1]
      exact hv.1
    have nt : et p ≠ 0 := by
      change (Q p).coneFrame p.2 ≠ 0
      rw [← (points p (hΩ hp)).2]
      exact hv.2.1
    obtain ⟨tl,ntℓ,tk,ntk,te⟩ := lineData I (hI hp) hiq
    obtain ⟨sl,nsℓ,sk,nsk,se⟩ := lineData J (hJ hp) (hsJ (image p hp hqt))
    obtain ⟨au,nu⟩ := ua p hp
    have aa : AnalyticAt ℂ (fun p => (p,q₀)) p := analyticAt_id.prod analyticAt_const
    have ax : AnalyticAt ℂ (fun p => χ p q₀) p :=
      (hχ (p,q₀) ⟨hΩ hp,hq₀⟩).comp (f := fun p => (p,q₀)) aa
    have az : AnalyticAt ℂ (fun p => (e p,χ p q₀)) p := (ae p (hΩ hp)).prod ax
    have als : AnalyticAt ℂ ls p := sl.comp (f := fun p => (e p,χ p q₀)) az
    have alt : AnalyticAt ℂ lt p := tl.comp (f := fun p => (p,q₀)) aa
    have aks : AnalyticAt ℂ ks p := sk.comp (f := fun p => (e p,χ p q₀)) az
    have akt : AnalyticAt ℂ kt p := tk.comp (f := fun p => (p,q₀)) aa
    have aes : AnalyticAt ℂ es p := se.comp (f := e) (ae p (hΩ hp))
    have act : AnalyticAt ℂ contact p := ((au.inv nu).mul akt).div aks nsk
    refine ⟨(((te.div aes ns).mul act).mul als).div alt ntℓ,
      div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero nt ns)
        (div_ne_zero (mul_ne_zero (inv_ne_zero nu) ntk) nsk)) nsℓ) ntℓ,?_⟩
    let Z := χ p '' Vt
    obtain ⟨hoZ,pair,_,_⟩ := pairs p (hΩ hp) Vt Metric.isOpen_ball htW
    have sub : Z ⊆ Metric.ball r J.rV := (image p hp).image_subset.trans hsJ
    have gen : opModIsAnalytic 0 (h1SymbolCone Z) opModGen0 :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h1SymbolCone_open hoZ) h1SymbolCone_conic
    have hv' := (chartLin J (hJ hp) hoZ sub).2.1.2.2.2 0 _ gen
    have hvT := ((hF j i).1 _ _ pair.1).2.2.2 0 _ hv'
    have hpt : ((q₀ 0,q₀ 1),(1 : ℂ)) ∈ h1SymbolCone Vt :=
      ⟨by rwa [show (![q₀ 0,q₀ 1] : H3ModQ) = q₀ from funext fun l => by fin_cases l <;> rfl],one_ne_zero⟩
    have hpt' : ((χ p q₀ 0,χ p q₀ 1),(1 : ℂ)) ∈ h1SymbolCone Z :=
      ⟨by rw [show (![χ p q₀ 0,χ p q₀ 1] : H3ModQ) = χ p q₀ from funext fun l => by fin_cases l <;> rfl]
          exact mem_image_of_mem _ hqt,one_ne_zero⟩
    have hl := I.gr_forward p (hI hp) Vt Metric.isOpen_ball htI _ hvT _ hpt
    have hr : opModPrincipal 0 (F'.base.rootAtlas.standard d (e p) (J.isoInv (e p) opModGen0))
        (χ p q₀ 0,χ p q₀ 1) 1 = 1 := J.gr_backward _ (hJ hp) Z hoZ sub _ gen _ hpt'
    -- A slice window at this single parameter suffices. Propagate the
    -- original mark to it, then work on an angular subdomain where its
    -- map agrees with the actual moving angle.
    obtain ⟨R,hj,hi,hq,ha,els,elt,readS,readT⟩ := frames p (hΩ hp)
    obtain ⟨⟨Λ,hs',ht'⟩,sky⟩ := objects p (hΩ hp)
    obtain ⟨ρ,E₀,ϕ,ξ,cmp⟩ := comp p (hΩ hp)
    have mark := (propagate hs' ht' sky cmp).1 R
    have oe : IsOpen R.window := Metric.isOpen_ball
    obtain ⟨V',sub',ov,qv⟩ := mem_nhds_iff.mp (inter_mem
      ((oe.inter Metric.isOpen_ball).mem_nhds (show q₀ ∈ R.window ∩ Vt from ⟨hq,hqt⟩))
      (show {z | R.P.angle z = χ p z} ∈ 𝓝 q₀ from ha))
    have sv : V' ⊆ Vt := fun _ hz => (sub' hz).1.2
    have sw : V' ⊆ R.window := fun _ hz => (sub' hz).1.1
    have eqA : EqOn R.P.angle (χ p) V' := fun _ hz => (sub' hz).2
    let Z' := χ p '' V'
    have sz : Z' ⊆ Z := image_mono sv
    have oz := (pairs p (hΩ hp) V' ov (sv.trans htW)).1
    have subR : Z' ⊆ R.P.source ∩ (cs p (hΩ hp)).2.V R.s := by
      rintro _ ⟨z,hz,rfl⟩
      rw [← eqA hz]
      exact ⟨(R.P.spec.2.2.2.2.2.2.2.1 _ (R.in_parent (sw hz))).1,R.in_source (sw hz)⟩
    have forth : MapsTo R.P.angle V' Z' := fun z hz =>
      (eqA hz).symm ▸ (show χ p z ∈ Z' from mem_image_of_mem _ hz)
    have back : MapsTo R.P.angleInv Z' V' := by
      rintro _ ⟨z,hz,rfl⟩
      rw [← eqA hz,(R.P.spec.2.2.2.2.2.2.2.1 _ (R.in_parent (sw hz))).2.1]
      exact hz
    have ls₀ := (chartSemi J h (hJ hp) oz (sz.trans sub)
      J.pos_Z le_rfl J.pos_Th le_rfl).1
    have lt₀ := (chartSemi I h (hI hp) ov (sv.trans htI)
      I.pos_Z le_rfl I.pos_Th le_rfl).1
    obtain ⟨px,py⟩ := points p (hΩ hp)
    have liftS := reindexLift px ls₀
    have liftT := reindexLift py lt₀
    have eq := slitAt hF3 (O₁ p) (O₂ p) (h' p).affHom (h' p).kOp _ _ (h' p).FMod R
      mark q₀ hq Z' V' oz subR ov sw forth back (forth qv) qv
      (J.U_rev ∩ J.phiInv (e p) ⁻¹' h3Tube Z' J.rZ J.rTh)
      (I.U_rev ∩ I.phiInv p ⁻¹' h3Tube V' I.rZ I.rTh)
      (by rw [hj]; exact liftS) (by rw [hi]; exact liftT) _ (modRestrict h oz sz hv')
    have eqS := readS Z hoZ (mem_image_of_mem _ hqt) _ hv'
    have eqT := readT Vt Metric.isOpen_ball hqt _ hvT
    have ang : R.P.angle q₀ = χ p q₀ := eqA qv
    have factor : R.contactFactor q₀ = contact p := by
      change ((h' p).affHom.unit R.P.i R.P.j
        (atlasCoord (Q' (e p)).phiY
          ((Q' (e p)).Q (P₁ p 0) ((Q' (e p)).modPatch R.P.i).1
            ((Q' (e p)).modPatch R.P.i).2 (R.P.angle q₀ 0,R.P.angle q₀ 1)) R.P.i))⁻¹ *
          (Q p).skyFrame (P₂ p (x p)) R.P.j (q₀ 0,q₀ 1) /
          (Q' (e p)).skyFrame (P₁ p 0) R.P.i (R.P.angle q₀ 0,R.P.angle q₀ 1) = _
      rw [hj,hi,ang,px,py]
    have eS : (O₁ p).coneFrame 0 = es p := congrArg (Q' (e p)).coneFrame px
    have eT : (O₂ p).coneFrame (x p) = et p := congrArg (Q p).coneFrame py
    rw [hj,hi,ang,factor,eS,eT,els,elt,eqS,eqT] at eq
    rw [hr,mul_one] at eq
    exact hl.trans ((eq_div_iff ntℓ).mpr ((mul_comm _ _).trans eq))

  have semi (p) (hp : p ∈ Ω)
      (V1 V2 : Set H3ModQ) (z1 t1 z2 t2 : ℝ)
      (ho1 : IsOpen V1) (h1 : V1 ⊆ Vs) (ho2 : IsOpen V2) (h2 : V2 ⊆ Vt)
      (hz1 : 0 < z1) (hz1' : z1 ≤ zs) (ht1 : 0 < t1) (ht1' : t1 ≤ hs)
      (hz2 : 0 < z2) (hz2' : z2 ≤ zt) (ht2 : 0 < t2) (ht2' : t2 ≤ ht)
      (hf : MapsTo (χ p) V2 V1) (hm : MapsTo (G p) (h3Tube V2 z2 t2) (h3Tube V1 z1 t1)) :
      h4IsOpModSemiOn (h3Tube V1 z1 t1) (h1SymbolCone V1) (h1SymbolCone V2)
        h4GermStdModAct h4GermStdModAct (K p) (Lf p) := by
    let U1 := J.U_rev ∩ J.phiInv (e p) ⁻¹' h3Tube V1 z1 t1
    let U2 := I.U_rev ∩ I.phiInv p ⁻¹' h3Tube V2 z2 t2
    obtain ⟨l1,_,a1,b1,s1,_,g1⟩ := chartSemi J h (hJ hp) ho1 (h1.trans hsJ)
      hz1 (hz1'.trans hzs') ht1 (ht1'.trans hhs')
    obtain ⟨l2,_,_,b2,_,f2,_⟩ := chartSemi I h (hI hp) ho2 (h2.trans htI)
      hz2 (hz2'.trans hzt') ht2 (ht2'.trans hht')
    have hy : U1 ⊆ V'₀ := by
      intro x hx
      have hx' := w.toY p hp (tubeMono h1 hz1' ht1' hx.2)
      rw [Function.comp_apply,J.right (e p) (hJ hp) x hx.1] at hx'
      exact (w.subY hx').2
    have hx : U2 ⊆ M := by
      intro x hu'
      have h' := w.toM p hp (tubeMono h2 hz2' ht2' hu'.2)
      rwa [I.right p (hI hp) x hu'.1] at h'
    have hu' : U2 ⊆ Rv := fun _ hu' => old.innerSub (w.subX (w.subM (hx hu'))).2
    have hmap : MapsTo (Φ p) U2 U1 := by
      intro x hx'
      refine ⟨(w.subY (w.subN (w.toN p hp (hx hx')))).1,?_⟩
      have h' : J.phiInv (e p) (Φ p (I.phi p (I.phiInv p x))) ∈ h3Tube V1 z1 t1 := hm hx'.2
      rwa [I.right p (hI hp) x hx'.1] at h'
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := comp p (hΩ hp)
    obtain ⟨o,xy,_,_⟩ := pairs p (hΩ hp) V2 ho2 (h2.trans htW)
    obtain ⟨ls,lt⟩ := points p (hΩ hp)
    have ll := reindexLift ls (restrictLift o hf.image_subset l1)
    have lr := reindexLift lt l2
    have law := (hF j i).2.2 U1 U2 _ _ xy.1 ll lr
      (hu'.trans (domains p (hΩ hp) (hb hp))) hmap
    have lin := (hF j i).1 _ _ xy.1
    have mid₀ : h4IsOpModSemiOn U1 (h1SymbolCone (χ p '' V2)) (h1SymbolCone V2)
        ((Q' (e p)).modAct (e p).2 j) ((Q p).modAct p.2 i) (A p) (tr p) := by
      refine ⟨lin.1,lin.2.1,lin.2.2.1,lin.2.2.2,?_⟩
      intro m d P v hP hv
      have e₀ := law m d P v hP hv
      change opModEqOn (h1SymbolCone V2)
        (tr p ((Q' (e p)).modAct (P₁ p 0) j P v))
        ((Q p).modAct (P₂ p (x p)) i (A p P) (tr p v)) at e₀
      rw [ls,lt] at e₀
      exact e₀
    have mid := semiRestrict h o hf.image_subset mid₀
    have send : sends U1 U2 (A p) := fun n a' ha' =>
      ((old.fwd.sheaf p (hb hp) U1 U2 l1.1 l1.2.1 (hy.trans old.revSub)
        l2.1 l2.2.1 hu' hmap).2.2.2.2.1 n a' ha').1
    have outer := semiComp b1 b2 send mid f2
    have total := semiComp a1 b1 s1 g1 outer
    exact total
  have back (p) (hp : p ∈ Ω) (V : Set H3ModQ) (o : IsOpen V) (s : V ⊆ Vt) :
      let Z := χ p '' V
      (∀ d v, opModIsAnalytic d (h1SymbolCone Z) v →
        opModEqOn (h1SymbolCone Z) (Lb p (Lf p v)) v) ∧
      ∀ d w, opModIsAnalytic d (h1SymbolCone V) w →
        opModIsAnalytic d (h1SymbolCone Z) (Lb p w) ∧
        opModEqOn (h1SymbolCone V) (Lf p (Lb p w)) w := by
    intro Z
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := comp p (hΩ hp)
    obtain ⟨oZ,xy,left,right⟩ := pairs p (hΩ hp) V o (s.trans htW)
    have sz : Z ⊆ Metric.ball r J.rV :=
      image_subset_iff.mpr (fun _ hz => hsJ (image p hp (s hz)))
    obtain ⟨li,li',hi,hi',_⟩ := chartLin I (hI hp) o (s.trans htI)
    obtain ⟨lj,lj',hj,hj',_⟩ := chartLin J (hJ hp) oZ sz
    have lf : linOn (h1SymbolCone Z) (h1SymbolCone V) (tr p) := (hF j i).1 _ _ xy.1
    obtain ⟨b,hb⟩ := (hF j i).2.1
    obtain ⟨con,_,_,_,l,_⟩ := hb _ _ xy
    have lg := invCongr lf right con l
    have an : ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
        opModIsAnalytic d (h1SymbolCone Z) (inv p v) := fun d v hv => (right d v hv).1
    exact ⟨cancelChart li li' lj lj' hi hj' lf.2.2.2 an lg left,
      fun d v hv => ⟨lj.2.2.2 d _ (an d _ (li'.2.2.2 d v hv)),
        cancelChart lj lj' li li' hj hi' an lf.2.2.2 lf.1 (fun d w hw => (right d w hw).2) d v hv⟩⟩
  have am : AnalyticOnNhd ℂ m Ω := fun p hp => (marks p hp).1
  obtain ⟨Ω',St,Z,Ss,ho',hp',su,ot,ct,qt,st,oz,sz,os,qs,bi,gen,gen',transport⟩ :=
    moving (H1PassivePointV1 k) Ω p₀ Vs Vt q₀ zs hs zt ht G H χ η lam Rj K K' Lf Lb m
      ho hp₀' Metric.isOpen_ball (convex_ball _ _).isPreconnected
      Metric.isOpen_ball (convex_ball _ _).isPreconnected hqt hzs hhs hzt hht ga ha
      (hχ.mono (prod_mono hΩ htW)) anη alam aJ
      (fun p hp z hz => by
        obtain ⟨a,b,c,d,e,_⟩ := (hg p hp).2.2 z hz
        exact ⟨a,b,c,d,e⟩)
      (fun p hp => ⟨fwd.maps p hp,(hg p hp).1,fwd.homog p hp,(hg p hp).2.1,
        fun z hz => ((hg p hp).2.2 z hz).2.2.2.2.2⟩)
      fwd.sheaf (fun p hp V1 V2 o c s => rev.sheaf p hp V1 V2 o c (s.trans w.subT))
      cancel
      (fun Δ V1 V2 m P o s o1 c1 s1 o2 c2 s2 hmap =>
        fwd.transport Δ V1 V2 o s o1 c1 s1 o2 c2 s2 hmap m P)
      (fun Δ V1 V2 m P o s o1 c1 s1 o2 c2 s2 hmap =>
        rev.transport Δ V2 V1 o s o2 c2 (s2.trans w.subT) o1 c1 s1 hmap m P)
      am (fun p hp => (marks p hp).2.1)
      (fun p hp => ⟨(marks p hp).2.2,semi p hp, back p hp⟩)
  refine ⟨Ω',St,Z,Ss,ho',hp',su.trans hΩ,su.trans hb,su.trans hI,
    fun _ hp => hJ (su hp),ot,ct,qt,st.trans htW,st.trans htI,oz,sz.trans hsJ,
    os,qs,am.mono su,fun p hp => (marks p (su hp)).2,bi,gen,gen',?_⟩
  intro Δ o s
  refine ⟨?_,(transport Δ o s).2⟩
  intro d v hv
  refine ⟨?_,(transport Δ o s).1 d v hv⟩
  intro p hp
  exact modRestrict h (bi p (s hp)).1 (bi p (s hp)).2.2.2.1 (hv.1 p hp)


end ProjectiveStep0
end

-- Proof adapted from S_9_12_physical_arrow_final_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- The inverse at a point works on every smaller angular domain.
-- Its values off the chosen open base play no role.
private lemma keepInverse {X Y : Type} {Λ : Set X} (fallback : Y)
    {A B C : X → Prop} {D : X → Y → Prop}
    (sec : ∀ t ∈ Λ, A t ∧ B t ∧ C t ∧ ∃ v, D t v) :
    ∃ inv : X → Y, ∀ t ∈ Λ, A t ∧ B t ∧ C t ∧ D t (inv t) := by
  classical
  refine ⟨fun t => if ht : t ∈ Λ then Classical.choose (sec t ht).2.2.2 else fallback,?_⟩
  intro t ht
  exact ⟨(sec t ht).1,(sec t ht).2.1,(sec t ht).2.2.1,by
    change D t (if h : t ∈ Λ then Classical.choose (sec t h).2.2.2 else fallback)
    rw [dite_eq_left ht]
    exact Classical.choose_spec (sec t ht).2.2.2⟩

/-- Read the original phase in both directions and the designated
pair of slit charts in each fibre. The moving comparison then gives
the two regular images used in the framed square, with the same
module inverse throughout. -/
private theorem S_9_12_physical_arrow_final_v1_projective_v1_v1
    (both : T_9_12_physical_arrow_both_v1_projective_v1)
    (inverse : T_9_12_physical_arrow_inverse_v1)
    (roots : T_9_12_physical_arrow_roots_v1)
    (regular : T_9_12_physical_arrow_regular_v1_projective_v1) :
    T_9_12_physical_arrow_final_v1_projective_v1 := by
  intro k ι V E U C α γ ι' V' E' U' C' α' γ' _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a a' Tin R Tin' R' D D' L L' O O' sites sites' Can β F F' N W N' W' cover cover'
    s c d q r h A K g χ B B' S T P X e b Q Q' i j σ τ Y Y' Φ Ψ m f φ Ω
    P₁ P₂ R₂ Uop tr₀ O₁ O₂ h' x Src Tgt cs ct marks rooted
    hc hd hB hB' hs he hl hr ae ab hχ aχ hinc hS hcS hsS hT hcT hsT hq
    hdom contact coords objects keep Rop V₀ z₀ gop oV₀ cV₀ vS hv₀ coR shR cancelS cancelT
  -- The old inverse is attached to K, before any transverse rechart.
  obtain ⟨_,B₀,U₀,V₁,W₀,old⟩ :=
    inverse (α := α) (α' := α') Q Q' i j s z₀ h K Rop B S T V₀
      P₁ P₂ R₂ (fun t => A (e t)) Uop tr₀ cs ct rooted hB hs
      hS hcS hsS hT hcT hsT hq oV₀ cV₀ vS hv₀
      (fun p hp => ⟨(hdom p hp).1,(hdom p hp).2.1⟩)
      contact coords coR shR cancelS cancelT
  have base := old.2.2.2
  have cones := base.2.2.2.2
  have edge := cones.2.2.2.2.2
  have phase := edge.2
  refine ⟨B₀,U₀,V₁,W₀,base.1,base.2.1,base.2.2.1,cones.1,cones.2.1,
    cones.2.2.1,cones.2.2.2.1,edge.1,?_⟩
  obtain ⟨Cs,Ct,read,forward,pairs,windows⟩ :=
    both cover cover' s c d q r h A K g χ B B' S T P₁ P₂ R₂ Uop tr₀ cs ct marks rooted
      hc hd hB hB' hs he hl hr ae ab hχ aχ hinc hS hcS hsS hT hcT hsT hq
      hdom contact coords
  refine ⟨Cs,Ct,read,forward,pairs,?_⟩
  intro u v w w' p p' G G' R₁ R₃ F₀ K₀ k₁ k₂ A₂ hu hv
  obtain ⟨wi,wj,hσ,hτ,Δ,I,J,M,Z,Z',square⟩ := windows u v hu hv
  have inI := square.2.2.2.2.2
  have inM := inI.2.2.2.2
  have transport := inM.2.2.2.2.2
  refine ⟨wi,wj,hσ,hτ,Δ,I,J,M,Z,Z',square.1,square.2.1,square.2.2.1,square.2.2.2.1,
    square.2.2.2.2.1,inI.1,inI.2.1,inI.2.2.1,inI.2.2.2.1,
    inM.1,inM.2.1,inM.2.2.1,inM.2.2.2.1,inM.2.2.2.2.1,
    transport.1,transport.2.1,transport.2.2.1,transport.2.2.2.1,?_⟩
  obtain ⟨Γ,Vq,angular⟩ := transport.2.2.2.2
  have graph := angular.2.2.2.2.2.2.1
  have atlas := angular.2.2.2.2.2.2.2.1
  have data := angular.2.2.2.2.2.2.2.2
  refine ⟨Γ,Vq,angular.1,angular.2.1,angular.2.2.1,angular.2.2.2.1,angular.2.2.2.2.1,
    angular.2.2.2.2.2.1,graph,atlas,?_⟩
  intro κ A₁ tr a₁ a₂ K' f₁ f₂
  -- Rewrite only the old labels of the action; the phase square
  -- above is still stated on the labels of the specified windows.
  rw [wi,wj] at data
  obtain ⟨Λ,Vt,H,η,localData⟩ := data
  have ang := localData.2.2.2
  have dom := ang.2.2.2
  have an := dom.2.2.2
  have sec := an.2.2.2
  refine ⟨Λ,Vt,H,η,?_⟩
  intro χt ηt Equation
  obtain ⟨inv,sections⟩ := keepInverse (id : OpModSec → OpModSec) sec.1
  refine ⟨localData.1,localData.2.1,localData.2.2.1,ang.1,ang.2.1,ang.2.2.1,
    dom.1,dom.2.1,dom.2.2.1,an.1,an.2.1,an.2.2.1,inv,sections,?_⟩
  have lΓ : Λ ⊆ Γ := localData.2.2.1
  have lB : Λ ⊆ B := lΓ.trans (angular.2.2.1.trans square.2.2.1)
  have qV : q ∈ Vt := ang.2.1
  have vq : Vt ⊆ Vq := ang.2.2.1
  let y := fun (t : X) (z : H3ModQ) => atlasCoord (Q t.1).phiY
    ((Q t.1).Q t.2 ((Q t.1).modPatch i).1 ((Q t.1).modPatch i).2 (z 0,z 1)) i
  let ys := fun (t : X) (z : H3ModQ) => atlasCoord (Q' t.1).phiY
    ((Q' t.1).Q t.2 ((Q' t.1).modPatch j).1 ((Q' t.1).modPatch j).2 (z 0,z 1)) j
  -- The coordinate patch at the centre agrees on the whole
  -- incidence. The actual multiplier acts on each nonzero height.
  have hit : ∀ t ∈ Λ, ∀ z ∈ Vt, ∀ a : ℂ, a ≠ 0 →
      let a' := (h' t).affHom.unit j i (ys (e t) (χt t z)) * a
      a' ≠ 0 ∧ opCompPhaseMap (O₁ t) (h' t).affHom j i (f1ContactToPhase (y t z) a) =
        f1ContactToPhase (ys (e t) (χt t z)) a' := by
    intro t ht z hz a ha
    have gtz := graph t (lΓ ht) z (vq hz)
    have patchT : (Q t.1).modPatch i = σ :=
      (congrArg (Q t.1).modPatch wi.symm).trans (gtz.2.2.2.2.1.patch.trans hσ)
    have patchS : (Q' (e t).1).modPatch j = τ :=
      (congrArg (Q' (e t).1).modPatch wj.symm).trans (gtz.2.2.2.2.2.1.patch.trans hτ)
    have htgt : y t z = Y t z := by
      dsimp only [y,Y]
      rw [patchT]
    have hsrc : ys (e t) (χt t z) = Y' (e t) (χt t z) := by
      dsimp only [ys,Y']
      rw [patchS]
    have scales := gtz.2.2.2.2.2.2 a ha
    rw [htgt,hsrc]
    exact ⟨scales.1,scales.2.2.2.1⟩
  intro si sj qi qj Bi Bj It Js hIt hJs hqi hqj Lf Lb right y' unit es et ls lt ks kt mark
  have rJ : χt s q ∈ Metric.ball qj Js.rV := by
    rw [show χt s q = r from hχ]
    exact hqj
  have reg := regular It Js (B := B₀) (Ω₀ := Λ) (B' := B') (W₀ := Vt)
      (P := S) (Rv := U₀) (V'₀ := V₁) (W := W₀)
      (Ψ := fun t => gop t.1) (A' := fun t => Rop t.1)
      e b χt ηt s q P₁ P₂ h' inv
      (fun t ht => cs t (lB ht)) (fun t ht => ct t (lB ht))
      localData.1 localData.2.1 ang.1 qV hB' (fun _ ht => he (lB ht))
      (fun _ ht => hl (lB ht)) hr (ae.mono lB) ab an.1 (dom.2.2.1 _ dom.2.1)
      (fun t ht _ hz => (an.2.1 t ht _ hz).2) hit hIt hJs hqi rJ base.2.1 cones.2.2.1
      edge.1 phase.1 phase.2.1 phase.2.2.1
      (fun t ht => ⟨(marks t (lB ht)).1,(read t (lB ht)).2.2.2.1⟩)
      (fun t ht _ => phase.2.2.2.1 t (lB ht))
      (fun t ht => rooted t (lB ht))
      (by
        intro t ht Y₀ oY sY
        have acts := (sections t ht).2.2.2 Y₀ oY sY
        have cancel := acts.2.2.2.2.2.2
        exact ⟨acts.1,acts.2.2.1,fun l v hv => (cancel.1 l v hv).1,
          fun l w hw => ⟨(cancel.2 l w hw).1,(cancel.2 l w hw).2.1⟩⟩)
      (fun t ht => objects t (lB ht))
      (by
        intro t ht
        obtain ⟨htX,htV,hsX,hsV⟩ := atlas t (lΓ ht) q (vq qV)
        have tags := keep t (lB ht) hsX hsV htX htV
        obtain ⟨⟨_,hInd₁,hInd₂⟩,sky⟩ := objects t (lB ht)
        obtain ⟨_,_,_,_,hrtd⟩ := rooted t (lB ht)
        obtain ⟨R',proof⟩ := roots hInd₁ hInd₂ sky hrtd
          F'.base.rootAtlas F.base.rootAtlas (e t) t d c (χt t) Vt q ang.1 qV
          (fun Y₀ oY sY => ((sections t ht).2.2.2 Y₀ oY sY).2.2.1)
          hsX hsV htX htV tags.1 tags.2
        exact ⟨R',proof.2.2.2.2⟩)
  obtain ⟨Ω',St,Z₀,Ss,info⟩ := reg
  have st := info.2.2.2.2.2.2
  have zs := st.2.2.2.2.2
  have marks' := zs.2.2.2.2
  have images := marks'.2.2.1
  have families := marks'.2.2.2
  refine ⟨Ω',St,Z₀,Ss,info.1,info.2.1,info.2.2.1,info.2.2.2.1,info.2.2.2.2.1,info.2.2.2.2.2.1,
    st.1,st.2.1,st.2.2.1,st.2.2.2.1,st.2.2.2.2.1,zs.1,zs.2.1,zs.2.2.1,zs.2.2.2.1,
    marks'.1,marks'.2.1,images,?_,families.2.1,?_⟩
  · have framed := sec.2.2 It Js Ω' St info.1 info.2.2.1 st.1 st.2.2.2.1
      (fun t ht => ⟨info.2.2.2.2.1 ht,info.2.2.2.2.2.1 ht,
        fun z hz => zs.2.1 ((images t ht).2.2.2.1 ⟨z,hz,rfl⟩)⟩) st.2.2.2.2.1
    exact framed.1 families.1
  · intro D₀ oD sub
    have joint := families.2.2 D₀ oD sub
    refine ⟨?_,joint.2⟩
    intro l v hv
    have mapped := joint.1 l v hv
    have framed := sec.2.2 It Js D₀ St oD (sub.trans info.2.2.1) st.1 st.2.2.2.1
      (fun t ht => ⟨info.2.2.2.2.1 (sub ht),info.2.2.2.2.2.1 (sub ht),
        fun z hz => zs.2.1 ((images t (sub ht)).2.2.2.1 ⟨z,hz,rfl⟩)⟩) st.2.2.2.2.1
    exact ⟨mapped.1,framed.2 l v mapped.1 mapped.2⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_physical_arrow_final_v1_projective_v1_v1
    (arg0 : T_h_4b2a_linear_and_sheaf_mod_v1)
    (arg1 : T_9_12_physical_arrow_tubes_v1_projective_v1)
    (arg2 : T_9_12_moving_marked_comparison_v1)
    (arg3 : T_f_3_fixed_quantization_and_sky_points_v1)
    (arg4 : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (arg5 : T_9_12_physical_arrow_both_v1_projective_v1)
    (arg6 : T_9_12_physical_arrow_inverse_v1)
    (arg7 : T_9_12_physical_arrow_roots_v1) :
    T_9_12_physical_arrow_final_v1_projective_v1 := by
  have aux0 : T_9_12_physical_arrow_regular_v1_projective_v1 := @ProjectiveStep0.S_9_12_physical_arrow_regular_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3) (@arg4)
  exact @ProjectiveStep1.S_9_12_physical_arrow_final_v1_projective_v1_v1 (@arg5) (@arg6) (@arg7) (@aux0)

end ProjectiveTwistorEinsteinGerms.Cards
end
