module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_paired_rechoice_at_window_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_moving_action_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_standard_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantization_rechoice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantization_rechoice_square_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_quantization_rechoice_module_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.4, module comparison under a change of quantization. Use the unit
of the operator comparison itself, in the supplied moving frame. Acting
by P goes from the primed to the original recharted module over the
identity, or from the old module over k'. The adjoint acts inversely.
On the same pointed restrictions any two compatible standard readings
with the same nonzero mark are related by this action on all sections.
Both actions have their joint formula and all mixed jets. -/
private def T_9_12_quantization_rechoice_module_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {w : Thm912QuantizedWindowV1 k ι}
    {s₀ : H1PassivePointV1 k} {q₀ : H3ModQ} {B₀ : Set (H1PassivePointV1 k)} {U₀ : Set F1PhasePt},
    Thm912ValidQuantizedWindowV1Projective Can β F c w →
    ∀ I : Thm912MovingModuleChartV1Projective F c s₀ q₀ B₀ U₀,
    let E₀ := H1PassiveParameterV1 (k+4)
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let pack := @thm912PackPointV1 k
    let Φ := thm912WindowPhaseV1 w
    let Ψ := thm912WindowPhaseInvV1 w
    ∀ {B' Ω : Set E₀} {S' U' V' W' G : Set F1PhasePt}
      {Φ' Ψ' : E₀ → F1PhasePt → F1PhasePt} {A' k' : E₀ → F1ZSym → F1ZSym} {P : E₀ → F1ZSym},
    h912InverseEdgeV1 B' S' U' V' W' Φ' Ψ' A' k' →
    Ω ⊆ w.inner → Ω ⊆ B' → G ⊆ w.rev → G ⊆ V' →
    (∀ μ ∈ Ω, EqOn (Ψ' μ) (Ψ μ) G) →
    (∀ μ ∈ Ω, ∀ z ∈ G, Ψ μ z ∈ U' ∩ w.inv ∧ Φ μ (Ψ μ z) = z ∧ Φ' μ (Ψ μ z) = z) →
    f4FamilyIsAnalytic 0 Ω G P → f4FamilyIsAnalytic 0 Ω G (fun μ => f1ZAdjoint 0 (P μ)) →
    (∀ μ ∈ Ω, g5IsNormalizedUnitary G (P μ)) →
    h912GaugeLawV1 Ω (U' ∩ w.tgt) G Ψ k' w.kInv P →
    ∀ (s : H1PassivePointV1 k) (q : H3ModQ) (t : ℂ),
    let x := f1ContactToPhase (thm912WindowRayV1 w s q) t
    let z₀ := Φ (pack s) x
    (s,q) ∈ thm912WindowDomainV1 w → s ∈ I.Ω → q ∈ Metric.ball q₀ I.rV → t ≠ 0 →
    pack s ∈ Ω → z₀ ∈ G →
    ∀ (Λ : Set (H1PassivePointV1 k)) (V₀ : Set H3ModQ) (X N : Set F1PhasePt),
    IsOpen Λ → s ∈ Λ → IsOpen V₀ → q ∈ V₀ →
    IsOpen X → f1IsConic X → x ∈ X → IsOpen N → f1IsConic N → z₀ ∈ N →
    ∃ (Δ : Set (H1PassivePointV1 k)) (V₁ : Set H3ModQ) (M Z : Set F1PhasePt) (z h : ℝ),
    let act := fun p => h912RechartActV1 (Q p) p.2 i (w.kQ (pack p))
    let act' := fun p => h912RechartActV1 (Q p) p.2 i (A' (pack p))
    let f := fun p => act p (P (pack p))
    let g := fun p => act p (f1ZAdjoint 0 (P (pack p)))
    let st := fun p R => I.straight p (w.kQ (pack p) R)
    IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ Λ ∧ Δ ⊆ I.Ω ∧ Δ ⊆ pack ⁻¹' Ω ∧
    IsOpen V₁ ∧ q ∈ V₁ ∧ V₁ ⊆ V₀ ∧ V₁ ⊆ Metric.ball q₀ I.rV ∧
    Δ ×ˢ V₁ ⊆ thm912WindowDomainV1 w ∧
    IsOpen M ∧ f1IsConic M ∧ x ∈ M ∧ M ⊆ X ∧ M ⊆ w.inv ∧ M ⊆ U' ∧
    IsOpen Z ∧ f1IsConic Z ∧ z₀ ∈ Z ∧ Z ⊆ N ∧ Z ⊆ G ∧
    0 < z ∧ z ≤ I.rZ ∧ 0 < h ∧ h ≤ I.rTh ∧
    (∀ p ∈ Δ, MapsTo (I.phi p) (h3Tube V₁ z h) M ∧ MapsTo (Φ (pack p)) M Z ∧
      EqOn (Φ' (pack p)) (Φ (pack p)) M ∧
      ∀ u ∈ V₁, ∀ b : ℂ, b ≠ 0 →
        let y := f1ContactToPhase (thm912WindowRayV1 w p u) b
        y ∈ M ∧ Φ (pack p) y ∈ Z ∧ Ψ (pack p) (Φ (pack p) y) = y) ∧
    ∀ Δ' Y, IsOpen Δ' → Δ' ⊆ Δ → IsOpen Y → Y ⊆ V₁ →
    let W := h1SymbolCone Y
    let T := h3Tube Y z h
    (∀ p ∈ Δ',
      let μ := pack p
      let R := st p (P μ)
      let old := (Q p).modAct p.2 i
      h912RechartedModuleV1 (Q p) p.2 i (w.kQ μ) M Z W ∧
      h912RechartedModuleV1 (Q p) p.2 i (A' μ) M Z W ∧
      g5IsNormalizedUnitary Z (P μ) ∧ g5IsNormalizedUnitary T R ∧
      f1IsConeLocalSystemIso ((Q p).coneLocSys p.2) ((Q p).coneLocSys p.2) (fun _ _ => 1) ∧
      1 * (Q p).coneFrame p.2 = (Q p).coneFrame p.2 ∧
      (∀ u ∈ W, (Q p).skyFrame p.2 i u.1 ≠ 0) ∧
      h4IsOpModSemiOn Z W W (act' p) (act p) id (f p) ∧
      h4IsOpModSemiOn Z W W (act p) (act' p) id (g p) ∧
      (∀ D, IsOpen D → f1IsConic D → D ⊆ U' ∩ w.tgt → MapsTo (Ψ μ) Z D →
        h4IsOpModSemiOn D W W old (act p) (w.kInv μ) id ∧
        h4IsOpModSemiOn D W W old (act' p) (k' μ) id ∧
        h4IsOpModSemiOn D W W old (act p) (k' μ) (f p)) ∧
      (∀ l b, opModIsAnalytic l W b →
        opModEqOn W (g p (f p b)) b ∧ opModEqOn W (f p (g p b)) b ∧
        opModEqOn W (f p b) (act' p (P μ) b) ∧
        opModEqOn W (g p b) (act' p (f1ZAdjoint 0 (P μ)) b)) ∧
      (∀ b : H1SymbolSection W,
        (∀ u ∈ W, opModPrincipal 0 (f p b.val) u.1 u.2 = opModPrincipal 0 b.val u.1 u.2 ∧
          opModPrincipal 0 (g p b.val) u.1 u.2 = opModPrincipal 0 b.val u.1 u.2) ∧
        ∃ (hf : opModIsAnalytic 0 W (f p b.val)) (hg : opModIsAnalytic 0 W (g p b.val)),
        ∀ u (hu : u ∈ W) (L : OpModDomLiftsInto (Q p) p.2 i M W),
          (Quot.mk _ ⟨M,W,L,hu,⟨f p b.val,hf⟩⟩ : H1RootGermV1 (Q p) p.2 i u) =
            Quot.mk _ ⟨M,W,L,hu,b⟩ ∧
          (Quot.mk _ ⟨M,W,L,hu,⟨g p b.val,hg⟩⟩ : H1RootGermV1 (Q p) p.2 i u) =
            Quot.mk _ ⟨M,W,L,hu,b⟩) ∧
      ∀ (V : Set H3ModQ) (r t : ℝ) (ψ ψ' : F1ZSym → F1ZSym)
        (B B' C : OpModSec → OpModSec),
        let W₀ := h1SymbolCone V
        let S := h3Tube V r t
        IsOpen V → IsPreconnected V → V.Nonempty → 0 < r → 0 < t →
        h4IsOpModSemiOn S W₀ W h4GermStdModAct h4GermStdModAct ψ B →
        h4IsOpModSemiOn S W₀ W h4GermStdModAct h4GermStdModAct ψ' B' →
        (∀ m A, f1ZIsAnalytic m S A → f1ZIsAnalytic m T (ψ A) ∧
          f1ZIsAnalytic m T (ψ' A) ∧ f1ZEqOn T (ψ' A) (g5Ad R m (ψ A))) →
        (∀ d v, opModIsAnalytic d W₀ v → opModEqOn W₀ (C (B v)) v) →
        (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W₀ (C v) ∧ opModEqOn W (B (C v)) v) →
        (∀ d u v, opModIsAnalytic d W u → opModIsAnalytic d W v → opModEqOn W u v →
          opModEqOn W₀ (C u) (C v)) →
        (∀ d a v, opModIsAnalytic d W v → opModEqOn W₀ (C (opModSmul a v)) (opModSmul a (C v))) →
        (∃ u ∈ W, opModPrincipal 0 (B opModGen0) u.1 u.2 ≠ 0 ∧
          opModPrincipal 0 (B' opModGen0) u.1 u.2 = opModPrincipal 0 (B opModGen0) u.1 u.2) →
        ∀ d v, opModIsAnalytic d W₀ v →
          opModEqOn W (B' v) (h4GermStdModAct R (B v)) ∧
          ∀ b, opModIsAnalytic d W b → opModEqOn W (B v) (I.iso p b) →
            opModEqOn W (B' v) (I.iso p (f p b))) ∧
    ∀ l (b : H1PassivePointV1 k → OpModSec),
      (∀ p ∈ Δ', opModIsAnalytic l W (b p)) →
      h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (b p)) →
      ∀ R : E₀ → F1ZSym, R = P ∨ R = (fun μ => f1ZAdjoint 0 (P μ)) →
        let L := fun p => st p (R (pack p))
        let a := fun p => I.iso p (act p (R (pack p)) (b p))
        let model := fun p => opStdModAct 0 l (L p) (I.iso p (b p))
        f4FamilyIsAnalytic 0 Δ' T L ∧
        (∀ p ∈ Δ', opModEqOn W (a p) (model p)) ∧
        h4JointModuleFamilyV1 Δ' Y l a ∧ h4JointModuleFamilyV1 Δ' Y l model ∧
        ∀ v : H1PassivePointV1 k → OpModSec, (∀ p ∈ Δ', opModEqOn W (v p) (a p)) →
          h4JointModuleFamilyV1 Δ' Y l v ∧
          ∀ (m : ℤ) (n : ℕ) (x : H1PassivePointV1 k × H3ModPt), x ∈ Δ' ×ˢ h3ConeDom Y →
            h5JetEq n x (fun y => v y.1 m (y.2.1 0,y.2.1 1) y.2.2)
              (fun y => model y.1 m (y.2.1 0,y.2.1 1) y.2.2)
end

-- Proof adapted from S_9_12_quantization_rechoice_module_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Fibrewise analytic closure as in the old standard module charts.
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

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

private lemma conicInter {U V : Set F1PhasePt} (hu : f1IsConic U) (hv : f1IsConic V) :
    f1IsConic (U ∩ V) := fun z hz t ht => ⟨hu z hz.1 t ht,hv z hz.2 t ht⟩

private lemma cutPhase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} {S M N : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {A : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 B S M f A)
    {p : E} (hp : p ∈ B) (oN : IsOpen N) (cN : f1IsConic N) :
    IsOpen (M ∩ f p ⁻¹' N) ∧ f1IsConic (M ∩ f p ⁻¹' N) := by
  have hc : ContinuousOn (f p) M :=
    h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)
  refine ⟨hc.isOpen_inter_preimage h.tgtOpen oN,?_⟩
  intro z hz a ha
  refine ⟨h.tgtConic z hz.1 a ha,?_⟩
  change f p (z.1,a • z.2) ∈ N
  rw [h.homog p hp z hz.1 a ha]
  exact cN _ hz.2 a ha

section
variable {Zi : Set ((ℂ × ℂ) × ℂ)}
private lemma chainSec {v w b : OpModSec} (e : opModEqOn Zi v w) (f : opModEqOn Zi w b) :
    opModEqOn Zi v b := fun l z hz => (e l z hz).trans (f l z hz)

private lemma revSec {v w : OpModSec} (e : opModEqOn Zi v w) :
    opModEqOn Zi w v := fun l z hz => (e l z hz).symm

-- The same calculation works in the module in the old coordinates and
-- in any straightening. No identification of the two actions is used.
private lemma unitAction
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {Z : Set F1PhasePt} {U : F1ZSym}
    (act : F1ZSym → OpModSec → OpModSec) (oZ : IsOpen Z) (cZ : f1IsConic Z)
    (un : g5IsNormalizedUnitary Z U)
    (con : ∀ m d P Q a b, f1ZIsAnalytic m Z P → f1ZIsAnalytic m Z Q →
      opModIsAnalytic d Zi a → opModIsAnalytic d Zi b → f1ZEqOn Z P Q → opModEqOn Zi a b →
      opModEqOn Zi (act P a) (act Q b))
    (fil : ∀ m d P a, f1ZIsAnalytic m Z P → opModIsAnalytic d Zi a →
      opModIsAnalytic (m+d) Zi (act P a))
    (one : ∀ d a, opModIsAnalytic d Zi a → opModEqOn Zi (act f1ZOne a) a)
    (mul : ∀ m n d P Q a, f1ZIsAnalytic m Z P → f1ZIsAnalytic n Z Q → opModIsAnalytic d Zi a →
      opModEqOn Zi (act (f1ZProd m n P Q) a) (act P (act Q a))) :
    let f := act U
    let g := act (f1ZAdjoint 0 U)
    (∀ d a, opModIsAnalytic d Zi a → opModIsAnalytic d Zi (f a)) ∧
    (∀ d a, opModIsAnalytic d Zi a → opModIsAnalytic d Zi (g a)) ∧
    (∀ d a, opModIsAnalytic d Zi a → opModEqOn Zi (g (f a)) a) ∧
    (∀ d a, opModIsAnalytic d Zi a → opModEqOn Zi (f (g a)) a) ∧
    ∀ m d B C a, f1ZIsAnalytic m Z B → f1ZIsAnalytic m Z C →
      f1ZEqOn Z C (g5Ad U m B) → opModIsAnalytic d Zi a →
      opModEqOn Zi (f (act B a)) (act C (f a)) := by
  intro f g
  have cl := alg.2.2.2.2.2.2.2.2.2.2.1
  have prod := cl.2.2.2.2.2.2.2.1
  have hv := (tools.1.2.1 _ _ un).1
  have zero {P d a} (hp : f1ZIsAnalytic 0 Z P) (ha : opModIsAnalytic d Zi a) :
      opModIsAnalytic d Zi (act P a) := by
    simpa only [zero_add] using fil 0 d _ _ hp ha
  have cancel {P Q} (hp : f1ZIsAnalytic 0 Z P) (hq : f1ZIsAnalytic 0 Z Q)
      (eq : f1ZEqOn Z (f1ZProd 0 0 P Q) f1ZOne) (d a) (ha : opModIsAnalytic d Zi a) :
      opModEqOn Zi (act P (act Q a)) a :=
    chainSec (revSec (mul 0 0 d _ _ _ hp hq ha)) (chainSec
      (con 0 d _ _ _ _ (prod Z 0 0 _ _ hp hq) (cl.2.1 Z oZ cZ) ha ha eq
        (fun _ _ _ => rfl)) (one _ _ ha))
  have left := cancel hv un.1 un.2.2.1
  refine ⟨fun _ _ ha => zero un.1 ha,fun _ _ ha => zero hv ha,
    left,cancel un.1 hv un.2.2.2,?_⟩
  intro m d B C a hB hC eq ha
  have ub : f1ZIsAnalytic m Z (f1ZProd 0 m U B) := by
    simpa only [zero_add] using prod Z 0 m _ _ un.1 hB
  have ad : f1ZIsAnalytic m Z (g5Ad U m B) := by
    simpa only [g5Ad,add_zero] using prod Z m 0 _ _ ub hv
  have hf := zero un.1 ha
  exact revSec (chainSec (con m d _ _ _ _ hC ad hf hf eq (fun _ _ _ => rfl))
    (chainSec (mul m 0 d _ _ _ ub hv hf) (chainSec
      (con m d _ _ _ _ ub ub (zero hv hf) ha (fun _ _ _ => rfl) (left d _ ha))
      (mul 0 m d _ _ _ un.1 hB ha))))

end

-- A change of frame in arbitrary standard coordinates. The source
-- need not be the target tube. Only the original inverse is needed.
set_option maxHeartbeats 600000 in
private lemma framed
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Y V : Set H3ModQ} {z h r t : ℝ}
    {R : F1ZSym} {ψ ψ' : F1ZSym → F1ZSym} {B B' C : OpModSec → OpModSec}
    (oY : IsOpen Y) (hz : 0 < z) (hh : 0 < h)
    (un : g5IsNormalizedUnitary (h3Tube Y z h) R)
    (oV : IsOpen V) (conn : IsPreconnected V) (ne : V.Nonempty) (hr : 0 < r) (ht : 0 < t)
    (ha : h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ B)
    (hb : h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ' B')
    (ad : ∀ m A, f1ZIsAnalytic m (h3Tube V r t) A → f1ZIsAnalytic m (h3Tube Y z h) (ψ A) ∧
      f1ZIsAnalytic m (h3Tube Y z h) (ψ' A) ∧ f1ZEqOn (h3Tube Y z h) (ψ' A) (g5Ad R m (ψ A)))
    (left : ∀ d v, opModIsAnalytic d (h1SymbolCone V) v → opModEqOn (h1SymbolCone V) (C (B v)) v)
    (right : ∀ d v, opModIsAnalytic d (h1SymbolCone Y) v →
      opModIsAnalytic d (h1SymbolCone V) (C v) ∧ opModEqOn (h1SymbolCone Y) (B (C v)) v)
    (cc : ∀ d u v, opModIsAnalytic d (h1SymbolCone Y) u → opModIsAnalytic d (h1SymbolCone Y) v →
      opModEqOn (h1SymbolCone Y) u v → opModEqOn (h1SymbolCone V) (C u) (C v))
    (cs : ∀ d a v, opModIsAnalytic d (h1SymbolCone Y) v →
      opModEqOn (h1SymbolCone V) (C (opModSmul a v)) (opModSmul a (C v)))
    (mark : ∃ u ∈ h1SymbolCone Y, opModPrincipal 0 (B opModGen0) u.1 u.2 ≠ 0 ∧
      opModPrincipal 0 (B' opModGen0) u.1 u.2 = opModPrincipal 0 (B opModGen0) u.1 u.2) :
    ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
      opModEqOn (h1SymbolCone Y) (B' v) (h4GermStdModAct R (B v)) := by
  let T := h3Tube Y z h
  let W := h1SymbolCone Y
  let f := h4GermStdModAct R
  let g := h4GermStdModAct (f1ZAdjoint 0 R)
  have ot := h3Tube_open oY z h
  have ct := h3Tube_conic Y z h
  have axis (u) (hu : u ∈ W) : h1ChosenStraighteningAxisV1 ![u.1.1,u.1.2] u.2 ∈ T :=
    h3Tube_lam0_mem hu.1 hz hh hu.2
  obtain ⟨con,fil,one,mul,_,_,plus,scale,pr⟩ :=
    lin.2.2.1 T W ot ct (h1SymbolCone_open oY) h1SymbolCone_conic axis
  obtain ⟨hf,hg,gf,fg,changeAct⟩ :=
    unitAction alg tools h4GermStdModAct ot ct un con fil one mul
  have hu := (tools.1.2.1 _ _ un).1
  have cf {d a b} (aa : opModIsAnalytic d W a) (ab : opModIsAnalytic d W b)
      (e : opModEqOn W a b) : opModEqOn W (f a) (f b) :=
    con 0 d _ _ _ _ un.1 un.1 aa ab (fun _ _ _ => rfl) e
  have cg {d a b} (aa : opModIsAnalytic d W a) (ab : opModIsAnalytic d W b)
      (e : opModEqOn W a b) : opModEqOn W (g a) (g b) :=
    con 0 d _ _ _ _ hu hu aa ab (fun _ _ _ => rfl) e
  have an := ha.2.2.2.1
  have semi : h4IsOpModSemiOn (h3Tube V r t) (h1SymbolCone V) W
      h4GermStdModAct h4GermStdModAct ψ' (fun v => f (B v)) := by
    refine ⟨fun d a b h₁ h₂ e => cf (an d a h₁) (an d b h₂) (ha.1 _ _ _ h₁ h₂ e),?_,?_,
      fun d a h₁ => hf d _ (an d a h₁),?_⟩
    · intro d a b aa ab
      exact chainSec (cf (an d _ (opModAdd_analytic aa ab))
        (opModAdd_analytic (an d _ aa) (an d _ ab)) (ha.2.1 _ _ _ aa ab))
        (plus 0 d _ _ _ un.1 (an d _ aa) (an d _ ab))
    · intro d c a aa
      exact chainSec (cf (an d _ (opModSmul_analytic c aa))
        (opModSmul_analytic c (an d _ aa)) (ha.2.2.1 _ c _ aa))
        (scale 0 d c _ _ un.1 (an d _ aa))
    · intro m d A v hA hv
      have src := lin.2.2.1 (h3Tube V r t) (h1SymbolCone V) (h3Tube_open oV r t)
        (h3Tube_conic V r t) (h1SymbolCone_open oV) h1SymbolCone_conic
        (fun u h => h3Tube_lam0_mem (q := ![u.1.1,u.1.2]) h.1 hr ht h.2)
      obtain ⟨hψ,hψ',e⟩ := ad m A hA
      exact chainSec (cf (an _ _ (src.2.1 m d _ _ hA hv))
        (fil m d _ _ hψ (an d _ hv)) (ha.2.2.2.2 m d A v hA hv))
        (changeAct m d _ _ _ hψ hψ' e (an d _ hv))
  refine lin.2.1 V Y r t ψ' (fun v => f (B v)) B' (fun w => C (g w))
    oV conn ne oY hr ht semi hb ?_ ?_ ?_ ?_ ?_
  · intro d a ha'
    have h := an d _ ha'
    exact chainSec (cc d _ _ (hg d _ (hf d _ h)) h (gf d _ h)) (left d _ ha')
  · intro d a ha'
    obtain ⟨h₁,e⟩ := right d _ (hg d _ ha')
    exact ⟨h₁,chainSec (cf (an d _ h₁) (hg d _ ha') e) (fg d _ ha')⟩
  · intro d a b aa ab e
    exact cc d _ _ (hg d _ aa) (hg d _ ab) (cg aa ab e)
  · intro d c v hv
    exact chainSec (cc d _ _ (hg d _ (opModSmul_analytic c hv))
      (opModSmul_analytic c (hg d _ hv)) (scale 0 d c _ _ hu hv)) (cs d c _ (hg d _ hv))
  · obtain ⟨u,hu',hn,hm⟩ := mark
    have gen : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 :=
      lin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (h1SymbolCone_open oV) h1SymbolCone_conic
    have e := pr R _ un.1 (an 0 _ gen) u hu'
    have et : f1Principal 0 R (h1ChosenStraighteningAxisV1 ![u.1.1,u.1.2] u.2) = 1 :=
      un.2.1.2 _ (axis u hu')
    change _ = f1Principal 0 R (h1ChosenStraighteningAxisV1 ![u.1.1,u.1.2] u.2) * _ at e
    rw [et,one_mul] at e
    exact ⟨u,hu',e.trans_ne hn,hm.trans e.symm⟩

private lemma restrictSymbol {Y I : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (h : f1ZIsAnalytic m Y P) (o : IsOpen I) (c : f1IsConic I) (s : I ⊆ Y) :
    f1ZIsAnalytic m I P :=
  ⟨fun d hd q hq => h.1 d hd q (s hq), o, c,
    fun r => ⟨fun q hq => (h.2.2.2.1 r).1 q (s hq),
      fun q hq => (h.2.2.2.1 r).2 q (s hq)⟩,
    fun K hk hki => h.2.2.2.2 K hk (hki.trans s)⟩

-- To read a new symbol R on Z in the old chart, restrict its pullback
-- A' R to the preimage of Z. Then k' (A' R) = R on Z. This avoids
-- assuming that the designated old point lies in the primed inner cone.
set_option maxHeartbeats 900000 in
private lemma fibre
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (remod : T_9_12_recharted_module_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {B B' Ω : Set E} {S U V J S' U' V' J' G M Z : Set F1PhasePt}
    {Φ Ψ Φ' Ψ' : E → F1PhasePt → F1PhasePt}
    {A k A' k' : E → F1ZSym → F1ZSym} {P : E → F1ZSym}
    {μ : E} {W : Set ((ℂ × ℂ) × ℂ)}
    (law : OpIsLocallyStandardModuleAtV2 O x)
    (a : h912InverseEdgeV1 B S U V J Φ Ψ A k)
    (b : h912InverseEdgeV1 B' S' U' V' J' Φ' Ψ' A' k')
    (ha : μ ∈ B) (hb : μ ∈ B') (ho : μ ∈ Ω)
    (mJ : M ⊆ J) (zV : Z ⊆ V) (zV' : Z ⊆ V') (zG : Z ⊆ G)
    (send : MapsTo (Φ μ) M Z)
    (same : EqOn (Ψ' μ) (Ψ μ) G)
    (images : ∀ z ∈ G, Ψ μ z ∈ U' ∩ J ∧ Φ μ (Ψ μ z) = z ∧ Φ' μ (Ψ μ z) = z)
    (unit : g5IsNormalizedUnitary Z (P μ))
    (gauge : h912GaugeLawV1 Ω (U' ∩ U) G Ψ k' k P)
    (mi : h912RechartedModuleV1 O x i (A μ) M Z W) :
    let act := h912RechartActV1 O x i (A μ)
    let act' := h912RechartActV1 O x i (A' μ)
    let f := act (P μ)
    let g := act (f1ZAdjoint 0 (P μ))
    let old := O.modAct x i
    h912RechartedModuleV1 O x i (A' μ) M Z W ∧
    h4IsOpModSemiOn Z W W act' act id f ∧ h4IsOpModSemiOn Z W W act act' id g ∧
    (∀ D, IsOpen D → f1IsConic D → D ⊆ U' ∩ U → MapsTo (Ψ μ) Z D →
      h4IsOpModSemiOn D W W old act (k μ) id ∧
      h4IsOpModSemiOn D W W old act' (k' μ) id ∧
      h4IsOpModSemiOn D W W old act (k' μ) f) ∧
    ∀ l v, opModIsAnalytic l W v →
      opModEqOn W (g (f v)) v ∧ opModEqOn W (f (g v)) v ∧
      opModEqOn W (f v) (act' (P μ) v) ∧ opModEqOn W (g v) (act' (f1ZAdjoint 0 (P μ)) v) := by
  intro act act' f g old
  have h := remod (fun _ : E => O) μ x i law
  have oZ := mi.newOpen
  have cZ := mi.newConic
  have oM := mi.lift.1
  have cM := mi.lift.2.1
  have mU := mJ.trans a.innerSub
  have toOld {D} (map : MapsTo (Ψ μ) Z D) : M ⊆ D := by
    intro y hy
    have e : Ψ μ (Φ μ y) ∈ D := map (send hy)
    rwa [a.left μ ha _ (mU hy)] at e
  have mU' : M ⊆ U' := toOld (fun _ hy => (images _ (zG hy)).1.1)
  have send' : MapsTo (Φ' μ) M Z := by
    intro y hy
    have e := (images _ (zG (send hy))).2.2
    rw [a.left μ ha _ (mU hy)] at e
    exact e.symm ▸ send hy
  have mi' := ((h.2 b hb).1 M Z W mi.lift mU' oZ cZ (zV'.trans b.revSub) send').1
  obtain ⟨hf,hg,gf,fg,twist⟩ :=
    unitAction alg tools act oZ cZ unit mi.congr mi.filtered mi.one mi.mul
  have adj := (tools.1.2.1 _ _ unit).1
  have cf {d u v} (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v)
      (e : opModEqOn W u v) : opModEqOn W (f u) (f v) :=
    mi.congr 0 d _ _ _ _ unit.1 unit.1 hu hv (fun _ _ _ => rfl) e
  have inj {d u v} (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v)
      (e : opModEqOn W (f u) (f v)) : opModEqOn W u v :=
    chainSec (revSec (gf d _ hu)) (chainSec
      (mi.congr 0 d _ _ _ _ adj adj (hf d _ hu) (hf d _ hv) (fun _ _ _ => rfl) e) (gf d _ hv))
  have alt {D} (map : MapsTo (Ψ μ) Z D) : MapsTo (Ψ' μ) Z D :=
    fun y hy => (congrArg (fun z => z ∈ D) (same (zG hy))).mpr (map hy)
  have oldSemi (D) (oD : IsOpen D) (cD : f1IsConic D)
      (du : D ⊆ U' ∩ U) (map : MapsTo (Ψ μ) Z D) :
      h4IsOpModSemiOn D W W old act (k μ) id ∧ h4IsOpModSemiOn D W W old act (k' μ) f := by
    have mD := toOld map
    have first := ((h.2 a ha).2.1 D Z M W oD cD (du.trans inter_subset_right)
      oZ cZ zV mi.lift mJ mD map send).1
    refine ⟨⟨fun _ _ _ _ _ e => e,fun _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl,fun _ _ v => v,fun m d R v hR hv => (first m d R v hR hv).2⟩,
      fun _ _ _ u v => cf u v,fun d u v => mi.addSec 0 d _ u v unit.1,
      fun d c v => mi.smulSec 0 d c _ v unit.1,hf,?_⟩
    intro m d R v hR hv
    obtain ⟨hk,e⟩ := first m d R v hR hv
    have hk' := ((b.rev.sheaf μ hb D Z oD cD (du.trans inter_subset_left)
      oZ cZ zV' (alt map)).2.2.2.2.1 m R hR).1
    have hv' := law.2.2.2.2.2.1 i M W m d R v mi.lift (restrictSymbol hR oM cM mD) hv
    exact chainSec (cf hv' (mi.filtered m d _ _ hk hv) e)
      (twist m d _ _ _ hk hk' (gauge.sections μ ho D Z oD cD du oZ cZ zG map m R hR) hv)
  let D := (U' ∩ Φ' μ ⁻¹' Z) ∩ U
  obtain ⟨od,cd⟩ := cutPhase b.fwd hb oZ cZ
  have oD := od.inter a.fwd.tgtOpen
  have cD := conicInter cd a.fwd.tgtConic
  have du : D ⊆ U' ∩ U := fun _ hy => ⟨hy.1.1,hy.2⟩
  have map : MapsTo (Ψ μ) Z D := by
    intro y hy
    obtain ⟨hy',_,eq⟩ := images y (zG hy)
    exact ⟨⟨hy'.1,(congrArg (fun z => z ∈ Z) eq).mpr hy⟩,a.innerSub hy'.2⟩
  have pre : MapsTo (Φ' μ) D Z := fun _ hy => hy.1.2
  have hom := b.fwd.sheaf μ hb Z D oZ cZ (zV'.trans b.revSub) oD cD (du.trans inter_subset_left) pre
  have forward : h4IsOpModSemiOn Z W W act' act id f := by
    have s := (oldSemi D oD cD du map).2
    refine ⟨s.1,s.2.1,s.2.2.1,hf,?_⟩
    intro m d R v hR hv
    have hA := (hom.2.2.2.2.1 m R hR).1
    have hk := ((b.rev.sheaf μ hb D Z oD cD (du.trans inter_subset_left)
      oZ cZ zV' (alt map)).2.2.2.2.1 m _ hA).1
    have can := b.cancelSrc μ hb Z D Z oZ cZ (zV'.trans b.revSub)
      oD cD (du.trans inter_subset_left) oZ cZ zV' Subset.rfl pre (alt map) m R hR
    exact chainSec (s.2.2.2.2 m d _ v hA hv)
      (mi.congr m d _ _ _ _ hk hR (hf d _ hv) (hf d _ hv) can (fun _ _ _ => rfl))
  refine ⟨mi',forward,⟨fun d u v hu hv => mi.congr 0 d _ _ _ _ adj adj hu hv
    (fun _ _ _ => rfl),fun d u v => mi.addSec 0 d _ u v adj,
    fun d c v => mi.smulSec 0 d c _ v adj,hg,?_⟩,?_,?_⟩
  · intro m d R v hR hv
    have ha' := mi.filtered m d _ _ hR hv
    exact inj (hg _ _ ha') (mi'.filtered m d _ _ hR (hg d _ hv))
      (chainSec (fg _ _ ha') (revSec (chainSec (forward.2.2.2.2 m d R _ hR (hg d _ hv))
        (mi.congr m d _ _ _ _ hR hR (hf d _ (hg d _ hv)) hv (fun _ _ _ => rfl) (fg _ _ hv)))))
  · intro X ox cx xu px
    obtain ⟨base,shift⟩ := oldSemi X ox cx xu px
    refine ⟨base,⟨base.1,base.2.1,base.2.2.1,base.2.2.2.1,?_⟩,shift⟩
    intro m d R v hR hv
    have hk := ((b.rev.sheaf μ hb X Z ox cx (xu.trans inter_subset_left)
      oZ cZ zV' (alt px)).2.2.2.2.1 m R hR).1
    have hv' := law.2.2.2.2.2.1 i M W m d R v mi.lift (restrictSymbol hR oM cM (toOld px)) hv
    exact inj hv' (mi'.filtered m d _ _ hk hv)
      (chainSec (shift.2.2.2.2 m d R _ hR hv) (revSec (forward.2.2.2.2 m d _ _ hk hv)))
  · intro d v hv
    refine ⟨gf d _ hv,fg d _ hv,?_,?_⟩
    · exact inj (hf d _ hv) (by simpa only [zero_add] using mi'.filtered 0 d _ _ unit.1 hv)
        (revSec (forward.2.2.2.2 0 d _ v unit.1 hv))
    · exact inj (hg d _ hv) (by simpa only [zero_add] using mi'.filtered 0 d _ _ adj hv)
        (chainSec (fg d _ hv) (revSec (chainSec (forward.2.2.2.2 0 d _ v adj hv) (gf d _ hv))))

set_option maxHeartbeats 1200000 in
/-- Shrink the action tube through the given incidence inside the
domain of the prescribed unit. Apply the two cancellation laws in
opposite directions, then read the action in the fixed moving chart. -/
private theorem S_9_12_quantization_rechoice_module_v1_projective_v1_v1
    (action : T_9_12_moving_action_v1_projective_v1)
    (remod : T_9_12_recharted_module_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (standard : T_9_12_joint_standard_action_v1)
    (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1) : T_9_12_quantization_rechoice_module_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F c w s₀ q₀ B₀ U₀ valid I
    E₀ Q i pack Φ Ψ B' Ω S' U' V' W' G Φ' Ψ' A' k' P primed sub sub' gv gv' same images
    hP hPa unit gauge s q t x z₀ hw hs hq ht sΩ zg Λ V₀ X N oΛ sΛ oV qV oX cX xX oN cN zN
  have oΩ := hP.1.1
  have oG := hP.1.2.1
  have cG := hP.1.2.2.1
  have e := valid.edge
  obtain ⟨_,small,pointed⟩ := action valid I
  have packOpen : IsOpen (pack ⁻¹' Ω) := oΩ.preimage (thm912UnpackPointV1 k).symm.continuous
  obtain ⟨Δ,r,z,h,M,Z,oΔ,sΔ,dSub,dI,di,hr,vSub,vI,inside,hz,lz,hh,lh,
    oM,cM,xM,mX,mI,mJ,oZ,cZ,zZ,zSub,zV,into,send,scales,_⟩ :=
    pointed s q t hw hs hq ht (Λ ∩ pack ⁻¹' Ω) V₀ X (N ∩ G)
      (oΛ.inter packOpen) ⟨sΛ,sΩ⟩ oV qV oX cX xX (oN.inter oG) (conicInter cN cG) ⟨zN,zg⟩
  let V₁ := Metric.ball q r
  have dΩ : Δ ⊆ pack ⁻¹' Ω := dSub.trans inter_subset_right
  have zG : Z ⊆ G := zSub.trans inter_subset_right
  have mU := mJ.trans e.innerSub
  have point (p) (hp : p ∈ Δ) (y) (hy : y ∈ M) :
      y ∈ U' ∧ Φ' (pack p) y = Φ (pack p) y := by
    have aux := images (pack p) (dΩ hp) (Φ (pack p) y) (zG (send p hp hy))
    have back : Ψ (pack p) (Φ (pack p) y) = y := e.left _ (di hp) y (mU hy)
    rw [back] at aux
    exact ⟨aux.1.1,aux.2.2⟩
  have mu' : M ⊆ U' := fun y hy => (point s sΔ y hy).1
  refine ⟨Δ,V₁,M,Z,z,h,?_⟩
  intro act act' f g st
  refine ⟨oΔ,sΔ,dSub.trans inter_subset_left,dI,dΩ,Metric.isOpen_ball,Metric.mem_ball_self hr,
    vSub,vI,inside,oM,cM,xM,mX,mJ,mu',oZ,cZ,zZ,zSub.trans inter_subset_left,zG,
    hz,lz,hh,lh,fun p hp => ⟨into p hp,send p hp,fun y hy => (point p hp y hy).2,scales p hp⟩,?_⟩
  intro Δ' Y oΔ' d' oY ySub W T
  have yI := ySub.trans vI
  have d'I := d'.trans dI
  have d'Ω := d'.trans dΩ
  have toM (p) (hp : p ∈ Δ') : MapsTo (I.phi p) T M :=
    (into p (d' hp)).mono_left (tubeMono ySub le_rfl le_rfl)
  have zS := zV.trans e.revSub
  obtain ⟨mods,applyAct⟩ :=
    small Δ' Y z h M Z oΔ' d'I (d'.trans di) oY yI hz lz hh lh oM cM mI mU
      oZ cZ zS toM (fun p hp => send p (d' hp))
  constructor
  · intro p hp μ R₁ old
    have pΩ : μ ∈ Ω := d'Ω hp
    have pI := d'I hp
    have law := F.base.locally_standard p (F.base.rootParent_inside c (I.root pI))
    have frame := (remod Q p p.2 i law).1
    have mi := mods p hp
    have un := tools.1.1 G Z _ oZ cZ zG (unit μ pΩ)
    have ad := tools.1.2.1 Z _ un
    obtain ⟨mi',forward,back,orig,both⟩ := fibre alg tools remod law e primed
      (sub pΩ) (sub' pΩ) pΩ mJ zV (zG.trans gv') zG (send p (d' hp)) (same μ pΩ)
      (images μ pΩ) un gauge mi
    have oldUn := tools.1.2.2.2.1 w.src w.tgt Z M _ _ _
      (e.fwd.sheaf μ (sub pΩ)) oZ cZ zS oM cM mU (send p (d' hp)) un
    have ch := I.chosen p pI
    have tI := tubeMono yI lz lh
    have oT := h3Tube_open oY z h
    have cT := h3Tube_conic Y z h
    have uM := mi.lift.2.2.1
    have normalized : g5IsNormalizedUnitary T R₁ :=
      tools.1.2.2.2.1 _ _ M T _ _ _ ch.2.2.2.2.2.2.2.2.2.2.2.1 oM cM uM
        oT cT tI (toM p hp) oldUn
    refine ⟨mi,mi',un,normalized,frame.2.2.2.1,frame.2.2.2.2.1,
      fun u hu => (frame.2.2.2.2.2.1 u (mi.lift.2.2.2.2.2.1 hu)).2,
      forward,back,orig,both,?_,?_⟩
    · intro b
      obtain ⟨hf,ef⟩ := mi.germ _ un.1 un.2.1 b
      obtain ⟨hg,eg⟩ := mi.germ _ ad.1 ad.2.1 b
      exact ⟨fun u hu => ⟨mi.principal _ _ un.1 un.2.1 b.property u hu,
        mi.principal _ _ ad.1 ad.2.1 b.property u hu⟩,hf,hg,fun u hu _ => ⟨ef u hu,eg u hu⟩⟩
    intro Vs r' t' ψ ψ' B Bp BInv Ws Ts oVs coVs ne hr' ht' ha hb inner left right cc cs mark d v hv
    have read := framed alg tools lin oY hz hh normalized oVs coVs ne hr' ht' ha hb inner
      left right cc cs mark d v hv
    refine ⟨read,?_⟩
    intro b hB eq
    have hl := ch.2.2.2.2.2.2.2.2.2.2.2.2 Y oY yI
    have hw' : {pt ∈ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) |
        (![pt.1.1,pt.1.2] : H3ModQ) ∈ Y} = h1SymbolCone Y := by
      ext pt
      constructor
      · rintro ⟨hm,hy⟩
        exact ⟨hy,((law.1 _).2 pt hm).1⟩
      · rintro ⟨hy,hn⟩
        exact ⟨by simpa using ch.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (yI hy) pt.2 hn,hy⟩
    rw [hw'] at hl
    have hIso := (hl.2.2.2.1 d b hB).1
    have mode := hl.2.2.2.2.2 M z h hz lz hh lh oM cM uM (toM p hp) 0 d _ b oldUn.1 hB
    have std := lin.2.2.1 T W oT cT (h1SymbolCone_open oY) h1SymbolCone_conic
      (fun u h => h3Tube_lam0_mem (q := ![u.1.1,u.1.2]) h.1 hz hh h.2)
    have cong := std.1 0 d R₁ R₁ _ _ normalized.1 normalized.1
      (ha.2.2.2.1 _ _ hv) hIso (fun _ _ _ => rfl) eq
    have model := lin.1.2.2 Y z h W 0 d R₁ _ oY hz hh (h1SymbolCone_open oY)
      (fun _ hu => ⟨hu.2,hu.1⟩) normalized.1 hIso
    exact chainSec read (chainSec cong (chainSec model (revSec mode)))
  · intro d b hb hj R₁ choice L₁ actual model
    have hR : f4FamilyIsAnalytic 0 Ω G R₁ := by
      rcases choice with rfl | rfl
      · exact hP
      · exact hPa
    have an : AnalyticOnNhd ℂ pack Δ' :=
      fun p _ => ((thm912UnpackPointV1 k).symm : H1PassivePointV1 k →L[ℂ] E₀).analyticAt p
    have hR' := pull.1 pack Δ' Ω G 0 R₁ oΔ' an d'Ω hR
    have use := applyAct 0 d _ b (Subset.refl _) zG (Subset.refl _) (Subset.refl _) hR' hb hj
    have sym := use.2.1
    have sameA := use.2.2.1
    have regular := use.2.2.2
    refine ⟨sym,sameA,?_,?_,?_⟩
    · simpa only [zero_add] using regular.1
    · simpa only [zero_add] using regular.2.1
    · intro v hv
      have out := (standard Δ' Y z h 0 d L₁ _ oY hz hh sym hj).2.2.2 v
        (fun p hp => chainSec (hv p hp) (sameA p hp))
      exact ⟨by simpa only [zero_add] using out.1,out.2⟩


end ProjectiveStep0
end

-- Proof adapted from S_9_12_paired_rechoice_at_window_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set

set_option maxHeartbeats 800000 in
/-- Read the actual phase and its inverse using the retained nonzero
scale. The operator unit is chosen once at that phase. Its local laws
give the module comparison in every compatible chart. Repeat at the
other endpoint and specialize the square using those same laws. -/
private theorem S_9_12_paired_rechoice_at_window_v1_projective_v1_v1
    (rechoose : T_9_12_quantization_rechoice_v1)
    (modules : T_9_12_quantization_rechoice_module_v1_projective_v1)
    (square : T_9_12_quantization_rechoice_square_v1) :
    T_9_12_paired_rechoice_at_window_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F s E₀ Q pack p₀ image result
  have atOne :
      ∀ {c : α} {w : Thm912QuantizedWindowV1 k ι},
      Thm912ValidQuantizedWindowV1Projective Can β F c w →
      ∀ (q : H3ModQ) (t : ℂ), (s,q) ∈ thm912WindowDomainV1 w → t ≠ 0 →
      ∀ {B' : Set E₀} {S' U' V' W' : Set F1PhasePt}
        {Φ' Ψ' : E₀ → F1PhasePt → F1PhasePt} {A' k' : E₀ → F1ZSym → F1ZSym},
      h912InverseEdgeV1 B' S' U' V' W' Φ' Ψ' A' k' →
      p₀ ∈ B' → image w q t ∈ V' →
      ∀ H : Set (E₀ × F1PhasePt), IsOpen H → (p₀,image w q t) ∈ H →
      (∀ x ∈ H, Ψ' x.1 x.2 = thm912WindowPhaseInvV1 w x.1 x.2) →
      ∃ (Ω : Set E₀) (G : Set F1PhasePt) (P : E₀ → F1ZSym),
        result c w q t B' U' V' Φ' Ψ' A' k' Ω G P := by
    intro c w hw q t hq ht B' S' U' V' W' Φ' Ψ' A' k' b hb hz H hH h₀ eq
    have inc := hw.atPoint s q hq
    let x := f1ContactToPhase (thm912WindowRayV1 w s q) t
    have hx : x ∈ w.inv := (inc.scales t ht).2.1
    have rev : image w q t ∈ w.rev := hw.edge.innerMaps p₀ inc.inner hx
    have sector : image w q t ∈ f1ConicSector :=
      (hw.tubes.2.2.2.2.1 (hw.edge.revSub rev)).1
    have back : thm912WindowPhaseInvV1 w p₀ (image w q t) ∈ w.inv := by
      have h : thm912WindowPhaseInvV1 w p₀ (image w q t) = x :=
        hw.edge.left p₀ inc.inner x (hw.edge.innerSub hx)
      rw [h]
      exact hx
    obtain ⟨Ω,G,P,op⟩ := rechoose hw.edge b p₀ inc.inner hb (image w q t) rev hz
      sector back H hH h₀ eq
    refine ⟨Ω,G,P,op,?_⟩
    intro s₀ q₀ B₀ U₀ I hs hq₀
    have onG := op.2.2.2.2.2.2
    have phase := onG.2.2.2.2
    have unit := phase.2.2.2
    exact modules hw I b op.2.2.1 op.2.2.2.1 onG.2.1 onG.2.2.1 phase.1 phase.2.1
      unit.1 unit.2.1 unit.2.2.1 unit.2.2.2.2.2.1 s q t hq hs hq₀ ht op.2.1 onG.1
  intro c w hw q t hq ht B' S' U' V' W' Φ' Ψ' A' k' b hb hz H hH h₀ eq
  obtain ⟨Ω,G,P,hi⟩ := atOne hw q t hq ht b hb hz H hH h₀ eq
  refine ⟨Ω,G,P,hi,?_⟩
  intro cj wj hj qj tj hqj htj Bj Sj Uj Vj Wj Φj Ψj Aj kj bj hbj hzj Hj hHj h₀j eqj
  obtain ⟨Ωj,Gj,Pj,hjout⟩ := atOne hj qj tj hqj htj bj hbj hzj Hj hHj h₀j eqj
  refine ⟨Ωj,Gj,Pj,hjout,?_⟩
  intro Ψ Φ₁ Ψ₁ z₀ B B₁ Bt Δ₀ Δ₁ X J M Z N X' J' M' Z' N' St Ut S₁ S₂ D₀ D₁
    Φ τ φ φt T T' e e' target g g' dB dA dt dB' dZ dU dZ' phase jU nV mSub jSub
    pd pd' zd zd' hit
  have atG := hi.1.2.2.2.2.2.2
  have atJ := hjout.1.2.2.2.2.2.2
  have same := atG.2.2.2.2
  have piLaw := same.2.2.2
  have pjLaw := atJ.2.2.2.2.2.2.2
  have arrived : τ p₀ z₀ ∈ Gj := by
    rw [hit]
    exact atJ.1
  exact square e e' hj.edge jU nV target g g' dB dA dt dB' dZ dU dZ' phase
    piLaw.1 piLaw.2.2.1 pjLaw.1 pjLaw.2.2.1
    piLaw.2.2.2.2.2.1 pjLaw.2.2.2.2.2.1 mSub jSub same.1
    p₀ pd pd' hi.1.2.1 hjout.1.2.1 z₀ zd zd' atG.1 arrived


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_paired_rechoice_at_window_v1_projective_v1_v1
    (arg0 : T_9_12_moving_action_v1_projective_v1)
    (arg1 : T_9_12_recharted_module_v1)
    (arg2 : T_9_12_coordinate_to_family_transport_v1)
    (arg3 : T_9_12_joint_standard_action_v1)
    (arg4 : T_f_1_local_model_v1)
    (arg5 : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (arg6 : T_h_4b2a_linear_and_sheaf_mod_v1)
    (arg7 : T_9_12_quantization_rechoice_v1)
    (arg8 : T_9_12_quantization_rechoice_square_v1) :
    T_9_12_paired_rechoice_at_window_v1_projective_v1 := by
  have aux0 : T_9_12_quantization_rechoice_module_v1_projective_v1 := @ProjectiveStep0.S_9_12_quantization_rechoice_module_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3) (@arg4) (@arg5) (@arg6)
  exact @ProjectiveStep1.S_9_12_paired_rechoice_at_window_v1_projective_v1_v1 (@arg7) (@aux0) (@arg8)

end ProjectiveTwistorEinsteinGerms.Cards
end
