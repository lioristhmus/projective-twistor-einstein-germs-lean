module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_root_anchoring_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_jmod_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_mod_square_v1
import Mathlib.Tactic.SplitIfs

/-! # Proof of S3 Helper S3.3b2c1 (`S_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1` from `s3-3a0`, `s3-3a1`, and `s3-3a2c`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma s33c1_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s33c1_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s33c1_conjVec_invol p.1) (star_star p.2)
private lemma s33c1_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  ((continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)).comp continuous_fst).prodMk
    (Complex.continuous_conj.comp continuous_snd)

private lemma s33c1_sym_open {k : ℕ} (p₀ : H1PassiveParameterV1 k) (S : Set (H1PassiveParameterV1 k))
    (hSo : IsOpen S) (hp₀ : p₀ ∈ S) :
    ∃ Ω : Set (H1PassiveParameterV1 k), IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ S ∧ (h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω = Ω) := by
  by_cases h : h4ConjParamV1 p₀ = p₀
  · exact ⟨S ∩ h4ConjParamV1 ⁻¹' S, hSo.inter (hSo.preimage s33c1_conjParam_cont),
      ⟨hp₀, by simpa [Set.mem_preimage, h] using hp₀⟩, fun _ hp => hp.1,
      fun _ => by ext p; simp [Set.mem_preimage, s33c1_conjParam_invol, and_comm]⟩
  · exact ⟨S, hSo, hp₀, subset_rfl, fun h' => (h h').elim⟩

private def s33c1_castC {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι} {x0 : MPt} (hx0 : x0 = 0)
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c) :=
  Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x)
    (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) C0 hx0.symm

private lemma s33c1_castC_eq {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι} {x0 y0 : MPt}
    (hx0 : x0 = 0) (hy0 : y0 = x0)
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) :
    Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) (s33c1_castC hx0 C0) hy0.symm =
    s33c1_castC (hy0.trans hx0) C0 := by
  subst hy0; subst hx0; rfl

private lemma s33c1_dite_pos {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α} (hP : P) :
    dite P t e = t hP := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse h => exact absurd hP h

private lemma s33c1_transport_phys {n : ℕ} {γ γBar : Type} [Fintype γ] [Fintype γBar]
    {R R_bar : IndependentOperatorTuple (Fin n)} {J : CalibratedAffineHom (Fin n) (Fin n)}
    (hJ0 : J.base 0 = 0)
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple R_bar) (fun _ => (0 : MPt))
      (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple R_bar).modDom 0 c))
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c))
    (c : OpPhysicalComparison (Fin n) (Fin n)) (hAff : c.affHom = J) (hSpin : c.spin = 1)
    (hAll : let C_c := s33c1_castC (by rw [hAff]; exact hJ0) C0
      IsRootedOpPhysicalComparisonV1 (conjOpTuple R_bar) R 1 (fun _ => 1) id id c Cbar C_c ∧
      (∀ Rw : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cbar C_c,
        h4GluedSliceWindowSlitMarkComparisonV1 Rw c.FMod) ∧
      (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple R_bar) R c.affHom 0 i j →
        ∃ P : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cbar C_c,
          P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])) :
    let C_J := s33c1_castC hJ0 C0
    IsRootedOpPhysicalComparisonV1 (conjOpTuple R_bar) R 1 (fun _ => 1) id id
      ⟨J, 1, c.kOp, c.TOp, c.FMod⟩ Cbar C_J ∧
    (∀ Rw : H4RootedPhysicalSliceWindowV1 (h := J) (k := c.kOp) Cbar C_J,
      h4GluedSliceWindowSlitMarkComparisonV1 Rw c.FMod) ∧
    (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple R_bar) R J 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := J) (k := c.kOp) Cbar C_J,
        P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) := by
  cases c; dsimp only at hAff hSpin hAll ⊢; subst hAff hSpin; exact hAll

private lemma s33c1_phys_eqrec {n : ℕ} {γ γBar : Type} [Fintype γ] [Fintype γBar]
    {R R_bar : IndependentOperatorTuple (Fin n)} {J : CalibratedAffineHom (Fin n) (Fin n)}
    (hJ0 : J.base 0 = 0)
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple R_bar) (fun _ => (0 : MPt))
      (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple R_bar).modDom 0 c))
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c))
    (c : OpPhysicalComparison (Fin n) (Fin n)) (hAff : c.affHom = J)
    (hPhys : IsRootedOpPhysicalComparisonV1 (conjOpTuple R_bar) R 1 (fun _ => 1) id id c Cbar
      (s33c1_castC (by rw [hAff]; exact hJ0) C0))
    (h_eq : c.affHom.base 0 = J.base 0) :
    IsRootedOpPhysicalComparisonV1 (conjOpTuple R_bar) R 1 (fun _ => 1) id id c Cbar
      (Eq.rec (motive := fun x0 _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
        (fun _ : MPt => x0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c))
        (s33c1_castC hJ0 C0) h_eq.symm) := by
  rw [s33c1_castC_eq hJ0 h_eq C0]; exact hPhys

private lemma s33c1_castC_std {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι} {x0 : MPt} (hx0 : x0 = 0)
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)}
    (h : h4RootSliceStandardAtV1 C0) : h4RootSliceStandardAtV1 (s33c1_castC hx0 C0) := by
  subst hx0; exact h

private lemma s33c1_castC_same {ι κ α γ : Type} [Fintype α] [Fintype γ] {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ}
    {keepO : MPt → ι → H3ModQ → Prop} {x0 : MPt} (hx0 : x0 = 0)
    {A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ : MPt => (0 : MPt)) keepO}
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c)}
    {old : γ → α} (h : h4SameOriginalRootSliceV1 A C0 old) :
    h4SameOriginalRootSliceV1 A (s33c1_castC hx0 C0) old := by
  subst hx0; exact h

private lemma s33c1_castC_props {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι} {x0 : MPt} (hx0 : x0 = 0)
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => (0 : MPt))
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 c)) :
    (∀ c, (s33c1_castC hx0 C0).index c = C0.index c) ∧
    (∀ c s q, ((s33c1_castC hx0 C0).line c).frame.line (s, q) = (C0.line c).frame.line (s, q)) ∧
    (∀ s I z, (s33c1_castC hx0 C0).flat s I z = C0.flat s I z) := by
  subst hx0; exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- One-sided fiberwise endpoint + anchored root slice package. -/
private structure S33c1SlicePkg {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p : H1PassiveParameterV1 k) (n : ℕ) (ref : Fin n → ι) (R : IndependentOperatorTuple (Fin n)) where
  K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0
  γ : Type
  fγ : Fintype γ
  C_p0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ : MPt => (0 : MPt))
    (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c)
  old_p : γ → α
  hKep : h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep
  hStd : h4RootSliceStandardAtV1 C_p0
  hIdx : ∀ c : γ, C_p0.X c = Set.univ ∧ F.base.rootAtlas.index (old_p c) = ref (C_p0.index c) ∧
    (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)
  hSame : h4SameOriginalRootSliceV1 K_ep.atlas C_p0 old_p
  hLine : ∀ c s q, (C_p0.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)
  hFlat : ∀ s I z, z ∈ f1SkyConeSlitDom I → C_p0.flat s I z = f₁ (p, (0 : MPt)) I z
  hCone : C_p0.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0

attribute [instance] S33c1SlicePkg.fγ

/-- Bundled one-sided paired comparison output from `s3-3a1`, parameterized by explicit `(p₁, p₂)`
so `S1` and `S2` need zero dependent casts when pairing `(p, p̄)` with `(p̄, p)`. -/
private structure S33c1CompPkg {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p₁ p₂ : H1PassiveParameterV1 k) (n : ℕ) (ref refBar : Fin n → ι) (chartSwap : Fin n → Fin n)
    (R R_bar : IndependentOperatorTuple (Fin n)) (J_aff_bar : CalibratedAffineHom (Fin n) (Fin n))
    (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
    (S1 : S33c1SlicePkg F f₁ p₁ n ref R) (S2 : S33c1SlicePkg F f₁ p₂ n refBar R_bar) where
  Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := S2.γ) (fun _ : MPt => conjOpTuple R_bar) (fun _ : MPt => (0 : MPt))
    (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R_bar).modDom 0 c)
  jMod : Fin n → OpModSec → OpModSec
  comp : OpPhysicalComparison (Fin n) (Fin n)
  hStdBar : h4RootSliceStandardAtV1 Cbar_p
  hBarIdx : ∀ c : S2.γ, Cbar_p.index c = S2.C_p0.index c ∧ Cbar_p.X c = Set.univ ∧
    Cbar_p.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ S2.C_p0.V c} ∧
    F.base.rootAtlas.index (S2.old_p c) = refBar (Cbar_p.index c) ∧
    (p₂, (0 : MPt)) ∈ F.base.rootAtlas.X (S2.old_p c) ∧ (0 : MPt) ∈ Cbar_p.X c ∧
    Cbar_p.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ S2.K_ep.atlas.V (S2.old_p c)}
  hBarFlat0 : ∀ I z, Cbar_p.flat 0 I z = star (S2.C_p0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))
  hBarFlatF1 : ∀ I z, z ∈ f1SkyConeSlitDom I → Cbar_p.flat 0 I z = star (f₁ (p₂, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))
  hBarLine : ∀ c q, (Cbar_p.line c).frame.line (0, q) 1 = star ((S2.K_ep.atlas.line (S2.old_p c)).frame.line (0, ![star (q 1), star (q 0)]) 1)
  hBarStd : ∀ c s v, Cbar_p.standard c s v = opModSecConj (S2.K_ep.atlas.standard (S2.old_p c) 0 (opModSecConj v))
  hBarRead : ∀ (c : S2.γ) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ) (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
    (v : H1RootGermRepV1 (conjOpTuple R_bar) 0 (Cbar_p.index c) pt), v.W ⊆ h1SymbolCone (Cbar_p.V c) →
    h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
      star ((S2.C_p0.line c).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
        opModPrincipal 0 (S2.C_p0.standard c 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2)) ∧
    h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
      star ((S2.K_ep.atlas.line (S2.old_p c)).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
        opModPrincipal 0 (S2.K_ep.atlas.standard (S2.old_p c) 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))
  hAff : comp.affHom = conjCalibratedAffineHom J_aff_bar
  hSpin : comp.spin = 1
  hDiag : ∀ i, comp.kOp i (chartSwap i) = JOp i ∧ comp.FMod i (chartSwap i) = jMod i
  hTDiag : ∀ i₁ i₂, comp.TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp i₁ i₂
  hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple R_bar) R 1 (fun _ => 1) id id comp.affHom 1 comp.kOp
  hUnits : h4c2cHasOperatorOverlapUnits (conjOpTuple R_bar) R comp.affHom comp.kOp comp.TOp
  hConeF : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
    ∀ᶠ x in 𝓝 (0 : MPt), (conjOpTuple R_bar).coneFrame x ≠ 0 ∧ R.coneFrame ((conjCalibratedAffineHom J_aff_bar).base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (R.coneLocSys ((conjCalibratedAffineHom J_aff_bar).base x)) ((conjOpTuple R_bar).coneLocSys x) (hF x) ∧
      hF x ((false, false), false) f1CalibratedConePt * (conjOpTuple R_bar).coneFrame x = R.coneFrame ((conjCalibratedAffineHom J_aff_bar).base x)
  hPhysAll : ∀ h_eq : comp.affHom.base 0 = (0 : MPt),
    let C_comp := s33c1_castC h_eq S1.C_p0
    IsRootedOpPhysicalComparisonV1 (conjOpTuple R_bar) R 1 (fun _ => 1) id id comp Cbar_p C_comp ∧
    (∀ Rw : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cbar_p C_comp,
      h4GluedSliceWindowSlitMarkComparisonV1 Rw comp.FMod) ∧
    (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple R_bar) R comp.affHom 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cbar_p C_comp,
        P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
  hModSemi : ∀ i : Fin n,
    (∀ W_src W_tgt, OpCompModPair (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i (chartSwap i) W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod i m1) (jMod i m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (jMod i (opModAdd m1 m2)) (opModAdd (jMod i m1) (jMod i m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (jMod i (opModSmul c v)) (opModSmul c (jMod i v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod i v))) ∧
    (∀ U_src U_tgt W_src W_tgt,
      OpCompModPair (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i (chartSwap i) W_src W_tgt →
      OpModDomLiftsInto (conjOpTuple R_bar) 0 i U_src W_src → OpModDomLiftsInto R 0 (chartSwap i) U_tgt W_tgt →
      U_tgt ⊆ opCompDtgt (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i (chartSwap i) →
      Set.MapsTo (opCompPhaseMap (conjOpTuple R_bar) (conjCalibratedAffineHom J_aff_bar) i (chartSwap i)) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (jMod i ((conjOpTuple R_bar).modAct 0 i P v)) (R.modAct 0 (chartSwap i) (JOp i P) (jMod i v)))
  hModOv : ∀ i₁ i₂ W_src W_ov,
    IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
    W_src ⊆ opCompModDsrcV2 (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i₂ (chartSwap i₂) ∩ opModDomOv (conjOpTuple R_bar) 0 i₂ i₁ →
    IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
    W_ov ⊆ opCompModDovV2 (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i₁ i₂ (chartSwap i₁) (chartSwap i₂) →
    (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
      AtlasMapsTo (conjOpTuple R_bar).OY (conjOpTuple R_bar).phiY R.OY R.phiY (conjCalibratedAffineHom J_aff_bar).Vsrc (conjCalibratedAffineHom J_aff_bar).f
        ((conjOpTuple R_bar).Q 0 ((conjOpTuple R_bar).modPatch i₁).1 ((conjOpTuple R_bar).modPatch i₁).2 q1)
        (R.Q 0 (R.modPatch (chartSwap i₁)).1 (R.modPatch (chartSwap i₁)).2 pt'.1) →
      (p1p1Coord ((conjOpTuple R_bar).modPatch i₁) ((conjOpTuple R_bar).modPatch i₂) q1, pt'.2) ∈ W_src) →
    ∀ d v, opModIsAnalytic d W_src v →
      opModEqOn W_ov (jMod i₁ ((conjOpTuple R_bar).tauMod 0 i₁ i₂ v))
        (R.modAct 0 (chartSwap i₁) (TOp i₁ i₂) (R.tauMod 0 (chartSwap i₁) (chartSwap i₂) (jMod i₂ v)))

/-- Build `S33c1SlicePkg` at `p` from `s3-3a0`. -/
private noncomputable def s33c1_mkSlice
    (hRoot : T_h_4c2d_lorentz_family_root_anchoring_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p : H1PassiveParameterV1 k) (n : ℕ) (ref : Fin n → ι) (R : IndependentOperatorTuple (Fin n))
    (hpF : p ∈ F.param) (hRind : IsIndependentOperatorObjectV2 (L p.1 p.2) R)
    (hRref : IsOpFiniteRefinementV2 (O p.1 p.2) R ref)
    (hRroot : ∀ (j : Fin n) (q : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 j →
      ∃ c : α, F.base.rootAtlas.index c = ref j ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c)
    (hEp : ∃ K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0,
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
      K_ep.keep = (fun (_ : MPt) (i : ι) (q : H3ModQ) =>
        ∃ c : α, F.base.rootAtlas.index c = i ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → K_ep.atlas.flat 0 I z = f₁ (p, (0 : MPt)) I z) :
    S33c1SlicePkg F f₁ p n ref R :=
  let hEx : Nonempty (S33c1SlicePkg F f₁ p n ref R) := by
    obtain ⟨K_ep, hKep, hKepKeep, hKepFlat⟩ := hEp
    obtain ⟨γ, fγ, C_p0, old_p, hStd, hIdx, hSame, hLine, hFlatEq, hCone⟩ :=
      hRoot.2.2 F p n ref R K_ep hpF hRind hRref hKep hKepKeep hRroot
    exact ⟨⟨K_ep, γ, fγ, C_p0, old_p, hKep, hStd, hIdx, hSame, hLine,
      fun s I z hz => by rw [hFlatEq s]; exact hKepFlat I z hz, hCone⟩⟩
  Classical.choice hEx

/-- Build `S33c1CompPkg` from `s3-3a1` and two fixed `S33c1SlicePkg`s with `p₂ = h4ConjParamV1 p₁`. -/
private noncomputable def s33c1_mkComp
    (hJMod : T_h_4c2d_lorentz_family_paired_jmod_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p₁ p₂ : H1PassiveParameterV1 k) (hp₂ : p₂ = h4ConjParamV1 p₁)
    (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : IndependentOperatorTuple (Fin n)) (J_aff J_aff_bar : CalibratedAffineHom (Fin n) (Fin n))
    (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
    (S1 : S33c1SlicePkg F f₁ p₁ n ref R) (S2 : S33c1SlicePkg F f₁ p₂ n refBar R_bar)
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hInd1 : IsIndependentOperatorObjectV2 (L p₁.1 p₁.2) R)
    (hIndBar : IsIndependentOperatorObjectV2 (L p₁.1 p₁.2) (conjOpTuple R_bar))
    (hInd2 : IsIndependentOperatorObjectV2 (L p₂.1 p₂.2) R_bar)
    (hRef1 : IsOpFiniteRefinementV2 (O p₁.1 p₁.2) R ref)
    (hRef2 : IsOpFiniteRefinementV2 (O p₂.1 p₂.2) R_bar refBar)
    (hJaff : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine (conjOpTuple R_bar)) J_aff)
    (hJrev : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple R_bar)) (opToCalibratedAffine R) (conjCalibratedAffineHom J_aff_bar))
    (hJrev0 : (conjCalibratedAffineHom J_aff_bar).base 0 = 0)
    (hVsrc : ∀ i, (conjCalibratedAffineHom J_aff_bar).Vsrc i = (conjOpTuple R_bar).UY i)
    (hVtgt : ∀ j, (conjCalibratedAffineHom J_aff_bar).Vtgt j = R.UY j)
    (hDtgt : ∀ i, opCompDtgt (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i (chartSwap i) = R.UOp (chartSwap i))
    (hOOp : ∀ i j, opCompDtgt (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i j ⊆ R.OOp j (chartSwap i))
    (hJOpSh : ∀ i, f1IsSheafLocalOpMap ((conjOpTuple R_bar).UOp i)
      (opCompDtgt (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i (chartSwap i)) (JOp i)
      (opCompPhaseMap (conjOpTuple R_bar) (conjCalibratedAffineHom J_aff_bar) i (chartSwap i)))
    (hTOpOv : ∀ i₁ i₂,
      let Dov := opCompDov (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) i₁ i₂ (chartSwap i₁) (chartSwap i₂)
      g5IsNormalizedUnitary Dov (TOp i₁ i₂) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ (conjOpTuple R_bar).UOp i₂ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap (conjOpTuple R_bar) (conjCalibratedAffineHom J_aff_bar) i₂ (chartSwap i₂)
          (f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂)) (R.cY (chartSwap i₁) (chartSwap i₂)) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (JOp i₁ ((conjOpTuple R_bar).phiOp i₁ i₂ P))
            (g5Ad (TOp i₁ i₂) m (R.phiOp (chartSwap i₁) (chartSwap i₂) (JOp i₂ P)))) :
    S33c1CompPkg F f₁ p₁ p₂ n ref refBar chartSwap R R_bar J_aff_bar JOp TOp S1 S2 :=
  let hEx : Nonempty (S33c1CompPkg F f₁ p₁ p₂ n ref refBar chartSwap R R_bar J_aff_bar JOp TOp S1 S2) := by
    subst hp₂
    obtain ⟨Cbar_p, jMod_p, comp_p, hStdBar, hBarIdx, hBarFlat0, hBarFlatF1, _, hBarLine, hBarStd, hBarRead,
        hAff, hSpin, hDiag, hTDiag, hQuant, hUnits, hConeF, hPhysAll, hModSemi, hModOv⟩ :=
      hJMod F f₁ p₁ n ref refBar chartSwap chartSwapBar R R_bar J_aff J_aff_bar JOp TOp
        S1.K_ep S2.K_ep S1.C_p0 S2.C_p0 S2.old_p hSwap hInd1 hIndBar hInd2 hRef1 hRef2 hJaff hJrev
        hJrev0 hVsrc hVtgt hDtgt hOOp hJOpSh hTOpOv S1.hKep S2.hKep S1.hStd S2.hStd S2.hIdx S2.hSame
        S2.hLine S1.hFlat S2.hFlat S1.hCone S2.hCone
    exact ⟨⟨Cbar_p, jMod_p, comp_p, hStdBar, hBarIdx, hBarFlat0, hBarFlatF1,
      fun c q => (hBarLine c q).2, fun c s v => (hBarStd c s v).2, hBarRead, hAff, hSpin, hDiag,
      hTDiag, hQuant, hUnits, hConeF, hPhysAll, hModSemi, hModOv⟩⟩
  Classical.choice hEx

/-- Apply `s3-3a2c.1` (global paired complex all-degree module real square) to two matching `S33c1CompPkg`s. -/
private lemma s33c1_paired_mod_sq
    (hSq : T_h_4c2d_lorentz_family_paired_mod_square_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p₁ p₂ : H1PassiveParameterV1 k) (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : IndependentOperatorTuple (Fin n)) (J_aff J_aff_bar : CalibratedAffineHom (Fin n) (Fin n))
    (JOp JOp_bar : Fin n → F1ZSym → F1ZSym) (TOp TOp_bar : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym)
    (S1 : S33c1SlicePkg F f₁ p₁ n ref R) (S2 : S33c1SlicePkg F f₁ p₂ n refBar R_bar)
    (P1 : S33c1CompPkg F f₁ p₁ p₂ n ref refBar chartSwap R R_bar J_aff_bar JOp TOp S1 S2)
    (P2 : S33c1CompPkg F f₁ p₂ p₁ n refBar ref chartSwapBar R_bar R J_aff JOp_bar TOp_bar S2 S1)
    (hLam : L p₂.1 p₂.2 = star (L p₁.1 p₁.2))
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hInd1 : IsIndependentOperatorObjectV2 (L p₁.1 p₁.2) R)
    (hInd1Bar : IsIndependentOperatorObjectV2 (L p₁.1 p₁.2) (conjOpTuple R_bar))
    (hInd2 : IsIndependentOperatorObjectV2 (L p₂.1 p₂.2) R_bar)
    (hInd2Bar : IsIndependentOperatorObjectV2 (L p₂.1 p₂.2) (conjOpTuple R))
    (hJrev1 : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple R_bar)) (opToCalibratedAffine R) (conjCalibratedAffineHom J_aff_bar))
    (hJrev2 : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple R)) (opToCalibratedAffine R_bar) (conjCalibratedAffineHom J_aff))
    (hJ01 : (conjCalibratedAffineHom J_aff_bar).base 0 = 0)
    (hJ02 : (conjCalibratedAffineHom J_aff).base 0 = 0)
    (hZSq : ∀ j : Fin n,
      g5IsNormalizedUnitary (opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j) (ZOp j) ∧
      ∀ (V_src V_tgt : Set F1PhasePt), IsOpen V_src → f1IsConic V_src → V_src ⊆ R.UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (JOp (chartSwapBar j) (f1ZConj (JOp_bar j (f1ZConj P)))) (g5Ad (ZOp j) m P)) :
    ∀ (j : Fin n) (W_sq : Set ((ℂ × ℂ) × ℂ)),
      IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
      W_sq ⊆ opPairedRealDmodSqV1 R R_bar J_aff J_aff_bar chartSwapBar j →
      ∀ d v, opModIsAnalytic d W_sq v →
        opModEqOn W_sq (P1.jMod (chartSwapBar j) (opModSecConj (P2.jMod j (opModSecConj v)))) (R.modAct 0 j (ZOp j) v) := by
  have hAff1 := P1.hAff; have hAff2 := P2.hAff
  obtain ⟨hPhys1', hGlued1, hWin1⟩ := s33c1_transport_phys hJ01 P1.Cbar_p S1.C_p0 P1.comp hAff1 P1.hSpin (P1.hPhysAll (by rw [hAff1]; exact hJ01))
  obtain ⟨hPhys2', hGlued2, hWin2⟩ := s33c1_transport_phys hJ02 P2.Cbar_p S2.C_p0 P2.comp hAff2 P2.hSpin (P2.hPhysAll (by rw [hAff2]; exact hJ02))
  have hRes := hSq.1 (Lam := L p₁.1 p₁.2) (J_aff_p := J_aff) (J_aff_pbar := J_aff_bar)
    (chartSwap := chartSwap) (chartSwapBar := chartSwapBar)
    (k_p := P1.comp.kOp) (k_pbar := P2.comp.kOp) (TOp_p := P1.comp.TOp) (TOp_pbar := P2.comp.TOp)
    (ZOp_p := ZOp) (FMod_p := P1.comp.FMod) (FMod_pbar := P2.comp.FMod)
    S1.C_p0 S2.C_p0 P1.Cbar_p P2.Cbar_p (s33c1_castC hJ01 S1.C_p0) (s33c1_castC hJ02 S2.C_p0)
    hInd1 hInd1Bar (hLam ▸ hInd2) (hLam ▸ hInd2Bar) hSwap hJrev1 hJrev2 hJ01 hJ02
    (hAff1 ▸ P1.hQuant) (hAff2 ▸ P2.hQuant) S1.hStd S2.hStd
    (fun _ => rfl) (fun _ => rfl) P1.hBarFlat0 P2.hBarFlat0
    (fun a s hs pt hp v hv => (P1.hBarRead a s hs pt hp v hv).1)
    (fun a s hs pt hp v hv => (P2.hBarRead a s hs pt hp v hv).1)
    (fun a => ⟨(P1.hBarIdx a).1, (P1.hBarIdx a).2.1, (S2.hIdx a).1, (P1.hBarIdx a).2.2.1⟩)
    (fun a => ⟨(P2.hBarIdx a).1, (P2.hBarIdx a).2.1, (S1.hIdx a).1, (P2.hBarIdx a).2.2.1⟩)
    hPhys1' hPhys2' hGlued1 hGlued2 hWin1 hWin2
    (fun j => ⟨(hZSq j).1, fun V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP => by
      have h1_eq : P1.comp.kOp (chartSwapBar j) j = JOp (chartSwapBar j) := by
        simpa only [(hSwap j).1] using (P1.hDiag (chartSwapBar j)).1
      have h2_eq : P2.comp.kOp j (chartSwapBar j) = JOp_bar j := (P2.hDiag j).1
      rw [h1_eq, h2_eq]; exact (hZSq j).2 V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP⟩)
  intro j W_sq hW hSub d v hv
  have hf1 : P1.comp.FMod (chartSwapBar j) j = P1.jMod (chartSwapBar j) := by
    simpa only [(hSwap j).1] using (P1.hDiag (chartSwapBar j)).2
  have hf2 : P2.comp.FMod j (chartSwapBar j) = P2.jMod j := (P2.hDiag j).2
  simpa only [hf1, hf2] using hRes j W_sq hW hSub d v hv

/-- Real-slice helper: assemble `IsRootedOpRealStructureV1` and `s ≠ 1` rigidity from a paired
self-conjugate fiber. -/
private lemma s33c1_real_slice
    (hSq : T_h_4c2d_lorentz_family_paired_mod_square_v1)
    {Lam : ℂ} {n : ℕ} {γ γBar : Type} [Fintype γ] [Fintype γBar]
    {R R_bar : IndependentOperatorTuple (Fin n)}
    {J_aff J_aff_bar : CalibratedAffineHom (Fin n) (Fin n)}
    {chartSwap chartSwapBar : Fin n → Fin n}
    {JOp JOp_bar : Fin n → F1ZSym → F1ZSym}
    {TOp : Fin n → Fin n → F1ZSym}
    {ZOp ZOp_bar : Fin n → F1ZSym}
    {jMod jMod_bar : Fin n → OpModSec → OpModSec}
    {comp : OpPhysicalComparison (Fin n) (Fin n)}
    (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple R_bar)
      (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple R_bar).modDom 0 c))
    (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
      (fun _ : MPt => (conjCalibratedAffineHom J_aff_bar).base 0)
      (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c))
    (h_R : R_bar = R) (h_J : J_aff_bar = J_aff) (h_sw : chartSwapBar = chartSwap)
    (h_JOp : JOp_bar = JOp) (h_ZOp : ZOp_bar = ZOp) (h_jMod : jMod_bar = jMod)
    (hInd : IsIndependentOperatorObjectV2 Lam R)
    (hIndBar : IsIndependentOperatorObjectV2 Lam (conjOpTuple R))
    (hInv : IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_aff)
    (hSwInv : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hAff : comp.affHom = conjCalibratedAffineHom J_aff_bar)
    (hDiag : ∀ i, comp.kOp i (chartSwap i) = JOp i ∧ comp.FMod i (chartSwap i) = jMod i)
    (hTDiag : ∀ i₁ i₂, comp.TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp i₁ i₂)
    (hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple R_bar) R 1 (fun _ => 1) id id comp.affHom 1 comp.kOp)
    (hUnits : h4c2cHasOperatorOverlapUnits (conjOpTuple R_bar) R comp.affHom comp.kOp comp.TOp)
    (hStdC : h4RootSliceStandardAtV1 C_p)
    (hSkyDsq : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∃ j : Fin n,
      AtlasInChart R.OY (R.Q 0 ab1 ab2 z) j ∧
      f1ContactToPhase (atlasCoord R.phiY (R.Q 0 ab1 ab2 z) j) t ∈ opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j)
    (hSkyMod : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      let σ := R.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) 0 i (chartSwap i))
    (hZOpCoh : ∀ i : Fin n,
      f1ZEqOn (opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar (chartSwap i))
        (JOp i (f1ZConj (ZOp_bar i))) (ZOp (chartSwap i)))
    (hZOpSq : ∀ j : Fin n,
      g5IsNormalizedUnitary (opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j) (ZOp j) ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ R.UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (JOp (chartSwapBar j) (f1ZConj (JOp_bar j (f1ZConj P)))) (g5Ad (ZOp j) m P))
    (hPhys : IsRootedOpPhysicalComparisonV1 (conjOpTuple R_bar) R 1 (fun _ => 1) id id
      ⟨conjCalibratedAffineHom J_aff_bar, 1, comp.kOp, comp.TOp, comp.FMod⟩ Cbar_p C_p)
    (hGlued : ∀ Rw : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_bar) (k := comp.kOp) Cbar_p C_p,
      h4GluedSliceWindowSlitMarkComparisonV1 Rw comp.FMod)
    (hWin : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple R_bar) R (conjCalibratedAffineHom J_aff_bar) 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff_bar) (k := comp.kOp) Cbar_p C_p,
        P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hConeF : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), (conjOpTuple R_bar).coneFrame x ≠ 0 ∧ R.coneFrame ((conjCalibratedAffineHom J_aff_bar).base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (R.coneLocSys ((conjCalibratedAffineHom J_aff_bar).base x)) ((conjOpTuple R_bar).coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * (conjOpTuple R_bar).coneFrame x = R.coneFrame ((conjCalibratedAffineHom J_aff_bar).base x))
    (hModSq : ∀ (j : Fin n) (W_sq : Set ((ℂ × ℂ) × ℂ)),
      IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
      W_sq ⊆ opPairedRealDmodSqV1 R R_bar J_aff J_aff_bar chartSwapBar j →
      ∀ d v, opModIsAnalytic d W_sq v →
        opModEqOn W_sq (jMod (chartSwapBar j) (opModSecConj (jMod_bar j (opModSecConj v)))) (R.modAct 0 j (ZOp j) v)) :
    let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple R) (fun _ : MPt => (0 : MPt))
        (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple R).modDom 0 c) :=
      Eq.rec (motive := fun T _ => H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T)
        (fun _ : MPt => (0 : MPt)) (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c)) Cbar_p h_R
    let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
        (fun _ : MPt => (conjCalibratedAffineHom J_aff).base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c) :=
      Eq.rec (motive := fun H _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
        (fun _ : MPt => (conjCalibratedAffineHom H).base 0) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c)) C_p h_J
    IsRootedOpRealStructureV1 R J_aff chartSwap JOp TOp ZOp jMod Cbar_r C_r ∧
    ∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar_r C_r := by
  subst R_bar J_aff_bar chartSwapBar JOp_bar ZOp_bar jMod_bar
  have hJOp_eq : (fun i => comp.kOp i (chartSwap i)) = JOp := funext fun i => (hDiag i).1
  have hTOp_eq : (fun i j => comp.TOp i j (chartSwap i) (chartSwap j)) = TOp := funext fun i => funext fun j => hTDiag i j
  have hjMod_eq : (fun i => comp.FMod i (chartSwap i)) = jMod := funext fun i => (hDiag i).2
  have hRes := hSq.2 Cbar_p C_p hInd hIndBar hInv (fun i => (hSwInv i).1)
    (hAff ▸ hQuant) (hAff ▸ hUnits) hStdC hSkyDsq hSkyMod
    (fun i => ⟨(hZOpSq i).1,
      fun V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP => by
        rw [show comp.kOp (chartSwap i) i = JOp (chartSwap i) by simpa only [(hSwInv i).1] using (hDiag (chartSwap i)).1, (hDiag i).1]
        exact (hZOpSq i).2 V_src V_tgt h1 h2 h3 h4 h5 h6 h7 m P hP,
      by rw [(hDiag i).1]; exact hZOpCoh i⟩)
    hPhys hGlued hWin hConeF
    (fun i W_sq hW hSub d v hv => by
      rw [hjMod_eq]
      exact hModSq i W_sq hW hSub d v hv)
  have hF : ∀ i, comp.FMod i (chartSwap i) = jMod i := fun i => (hDiag i).2
  simpa only [hJOp_eq, hTOp_eq, hjMod_eq, hF] using hRes

/-- Package Clause (5) + window witness + real-slice rigidity on one side from `S1, S2, P1`. -/
private lemma s33c1_clause5_one_side
    (hSq : T_h_4c2d_lorentz_family_paired_mod_square_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p : H1PassiveParameterV1 k) (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
    (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
    (S1 : S33c1SlicePkg F f₁ p n ref (R p))
    (S2 : S33c1SlicePkg F f₁ (h4ConjParamV1 p) n refBar (R_bar (h4ConjParamV1 p)))
    (P1 : S33c1CompPkg F f₁ p (h4ConjParamV1 p) n ref refBar chartSwap (R p) (R_bar (h4ConjParamV1 p))
      (J_aff_bar (h4ConjParamV1 p)) (JOp p) (TOp p) S1 S2)
    (hjEq : P1.jMod = jMod p) (hcEq : P1.comp = comp p)
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hInd : IsIndependentOperatorObjectV2 (L p.1 p.2) (R p))
    (hIndBar : IsIndependentOperatorObjectV2 (L p.1 p.2) (conjOpTuple (R_bar (h4ConjParamV1 p))))
    (hJ0 : (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))).base 0 = 0)
    (hSkyDsq : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∃ j : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
      f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t ∈
        opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j)
    (hSkyMod : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      let σ := (R p).modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈
        h4ModTgtAtV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) 0 i (chartSwap i))
    (hZOpCoh : ∀ i : Fin n,
      f1ZEqOn (opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar (chartSwap i))
        (JOp p i (f1ZConj (ZOp_bar (h4ConjParamV1 p) i))) (ZOp p (chartSwap i)))
    (hZOpSq : ∀ j : Fin n,
      g5IsNormalizedUnitary (opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j) (ZOp p j) ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ (R p).UOp j →
        IsOpen V_tgt → f1IsConic V_tgt →
        V_tgt ⊆ opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j → V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZConj P)))) (g5Ad (ZOp p j) m P))
    (hModSq : ∀ (j : Fin n) (W_sq : Set ((ℂ × ℂ) × ℂ)),
      IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
      W_sq ⊆ opPairedRealDmodSqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j →
      ∀ d v, opModIsAnalytic d W_sq v →
        opModEqOn W_sq (jMod p (chartSwapBar j) (opModSecConj (jMod_bar (h4ConjParamV1 p) j (opModSecConj v))))
          ((R p).modAct 0 j (ZOp p j) v))
    (hInvReal : h4ConjParamV1 p = p → R_bar (h4ConjParamV1 p) = R p → J_aff_bar (h4ConjParamV1 p) = J_aff p →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine (R p)) (J_aff p)) :
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let Rbar := conjOpTuple (R_bar pbar)
    let J_rev := conjCalibratedAffineHom (J_aff_bar pbar)
    let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 c
    let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 c
    ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
      (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
      (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
      letI := fγ; letI := fγBar
      ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p) (fun _ : MPt => J_rev.base 0) keepP)
        (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => Rbar) (fun _ : MPt => (0 : MPt)) keepPBar)
        (old_p : γ → α) (oldBar_p : γBar → α),
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
        h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
        (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
        h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
        (∀ (c : γ) (s : MPt) (q : H3ModQ), (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
        (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
          (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧ (0 : MPt) ∈ Cbar_p.X c ∧
          Cbar_p.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
        (∀ (c : γBar) (q : H3ModQ),
          (Cbar_p.line c).frame.line (0, q) 1 = star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (c : γBar) (s : MPt) (v : OpModSec),
          Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
        (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
          (hp : pt ∈ h1SymbolCone (Cbar_p.V c)) (v : H1RootGermRepV1 Rbar 0 (Cbar_p.index c) pt),
          v.W ⊆ h1SymbolCone (Cbar_p.V c) →
          h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
            star ((K_epBar.atlas.line (oldBar_p c)).frame.line
              (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
              opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
                (conjAngular pt.1) (star pt.2))) ∧
        (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          C_p.flat s I z = f₁ (p, (0 : MPt)) I z) ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          Cbar_p.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (comp p).affHom = J_rev ∧ (comp p).spin = 1 ∧
        (∀ i : Fin n, (comp p).kOp i (chartSwap i) = JOp p i ∧ (comp p).FMod i (chartSwap i) = jMod p i) ∧
        (∀ i₁ i₂ : Fin n, (comp p).TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp p i₁ i₂) ∧
        (∀ (i j : Fin n) (q : ℂ × ℂ), (q, (1 : ℂ)) ∈ h4ModTgtAtV1 Rbar (R p) J_rev 0 i j →
          ∃ Rw : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := (comp p).kOp) Cbar_p C_p,
            Rw.P.i = i ∧ Rw.P.j = j ∧ Rw.center = ![q.1, q.2] ∧
            h4GluedSliceWindowSlitMarkComparisonV1 Rw (comp p).FMod) ∧
        (∀ h_eq : (comp p).affHom.base 0 = J_rev.base 0,
          let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (comp p).affHom.base 0) keepP :=
            Eq.rec (motive := fun (x0 : MPt) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                (fun _ : MPt => x0) keepP) C_p h_eq.symm
          IsRootedOpPhysicalComparisonV1 Rbar (R p) 1
            (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (comp p) Cbar_p C_comp) ∧
        (h4ConjParamV1 p = p →
         ∀ (h_R : R_bar (h4ConjParamV1 p) = R p) (h_J : J_aff_bar (h4ConjParamV1 p) = J_aff p),
          chartSwapBar = chartSwap → JOp_bar p = JOp p → ZOp_bar p = ZOp p → jMod_bar p = jMod p →
          let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
              (fun _ : MPt => conjOpTuple (R p)) (fun _ : MPt => (0 : MPt))
              (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (R p)).modDom 0 c) :=
            Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T)
                (fun _ : MPt => (0 : MPt)) (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c))
              Cbar_p h_R
          let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (conjCalibratedAffineHom (J_aff p)).base 0) keepP :=
            Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n) (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP)
              C_p h_J
          IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p) (jMod p) Cbar_r C_r ∧
          ∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p)
              (fun i v => opModSmul s (jMod p i v)) Cbar_r C_r) := by
  have hProps := s33c1_castC_props hJ0 S1.C_p0
  have hAff := hcEq ▸ P1.hAff; have hSpin := hcEq ▸ P1.hSpin
  have hDiag : ∀ i, (comp p).kOp i (chartSwap i) = JOp p i ∧ (comp p).FMod i (chartSwap i) = jMod p i := by
    rw [← hcEq, ← hjEq]; exact P1.hDiag
  have hTDiag : ∀ i₁ i₂, (comp p).TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp p i₁ i₂ := by
    rw [← hcEq]; exact P1.hTDiag
  have hPhysAll := P1.hPhysAll (by rw [P1.hAff]; exact hJ0)
  have hPhysAllC : let C_c := s33c1_castC (by rw [hAff]; exact hJ0) S1.C_p0
      IsRootedOpPhysicalComparisonV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) 1 (fun _ => 1) id id (comp p) P1.Cbar_p C_c ∧
      (∀ Rw : H4RootedPhysicalSliceWindowV1 (h := (comp p).affHom) (k := (comp p).kOp) P1.Cbar_p C_c,
        h4GluedSliceWindowSlitMarkComparisonV1 Rw (comp p).FMod) ∧
      (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) (comp p).affHom 0 i j →
        ∃ P : H4RootedPhysicalSliceWindowV1 (h := (comp p).affHom) (k := (comp p).kOp) P1.Cbar_p C_c,
          P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) := by
    have hGen : ∀ (c' : OpPhysicalComparison (Fin n) (Fin n)), P1.comp = c' →
        ∀ (hA : c'.affHom = conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))),
        let C_c := s33c1_castC (by rw [hA]; exact hJ0) S1.C_p0
        IsRootedOpPhysicalComparisonV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) 1 (fun _ => 1) id id c' P1.Cbar_p C_c ∧
        (∀ Rw : H4RootedPhysicalSliceWindowV1 (h := c'.affHom) (k := c'.kOp) P1.Cbar_p C_c,
          h4GluedSliceWindowSlitMarkComparisonV1 Rw c'.FMod) ∧
        (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) c'.affHom 0 i j →
          ∃ P : H4RootedPhysicalSliceWindowV1 (h := c'.affHom) (k := c'.kOp) P1.Cbar_p C_c,
            P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) := by
      intro c' heq hA; subst heq; exact hPhysAll
    exact hGen (comp p) hcEq hAff
  obtain ⟨hPhys_rev, hGlued_rev, hWin_rev⟩ := s33c1_transport_phys hJ0 P1.Cbar_p S1.C_p0 (comp p) hAff hSpin hPhysAllC
  refine ⟨S1.K_ep, S2.K_ep, S1.γ, S2.γ, S1.fγ, S2.fγ, s33c1_castC hJ0 S1.C_p0, P1.Cbar_p, S1.old_p, S2.old_p,
    S1.hKep, S2.hKep, s33c1_castC_std hJ0 S1.hStd, P1.hStdBar,
    fun c => ⟨by rw [hProps.1 c]; exact (S1.hIdx c).2.1, (S1.hIdx c).2.2⟩,
    s33c1_castC_same hJ0 S1.hSame,
    fun c s q => by rw [hProps.2.1 c s q]; exact S1.hLine c s q,
    fun c => ⟨(P1.hBarIdx c).2.2.2.1, (P1.hBarIdx c).2.2.2.2.1, (P1.hBarIdx c).2.2.2.2.2.1, (P1.hBarIdx c).2.2.2.2.2.2⟩,
    P1.hBarLine, P1.hBarStd, fun c s hs pt hp v hv => (P1.hBarRead c s hs pt hp v hv).2,
    fun s I z hz => by rw [hProps.2.2 s I z]; exact S1.hFlat s I z hz, P1.hBarFlatF1,
    hAff, hSpin, hDiag, hTDiag,
    fun i j q hq => by obtain ⟨Rw, h1, h2, h3⟩ := hWin_rev i j q hq; exact ⟨Rw, h1, h2, h3, hGlued_rev Rw⟩,
    fun h_eq => s33c1_phys_eqrec hJ0 P1.Cbar_p S1.C_p0 (comp p) hAff hPhysAllC.1 h_eq,
    fun hp_r h_R h_J h_sw h_JOp h_ZOp h_jMod =>
      s33c1_real_slice hSq P1.Cbar_p (s33c1_castC hJ0 S1.C_p0) h_R h_J h_sw
        (by simpa only [hp_r] using h_JOp) (by simpa only [hp_r] using h_ZOp) (by simpa only [hp_r] using h_jMod)
        hInd (h_R ▸ hIndBar) (hInvReal hp_r h_R h_J) hSwap hAff hDiag hTDiag
        (hcEq ▸ P1.hQuant) (hcEq ▸ P1.hUnits) (s33c1_castC_std hJ0 S1.hStd)
        hSkyDsq hSkyMod (by simpa only [hp_r] using hZOpCoh) (by simpa only [hp_r] using hZOpSq)
        hPhys_rev hGlued_rev hWin_rev P1.hConeF (by simpa only [hp_r] using hModSq)⟩

private def s33c1_castCompPkg {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {p₁ p₂ p₃ : H1PassiveParameterV1 k} {Ω : Set (H1PassiveParameterV1 k)}
    {n : ℕ} {ref refBar : Fin n → ι} {chartSwap : Fin n → Fin n}
    {R : IndependentOperatorTuple (Fin n)} {R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)}
    {J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)}
    {JOp : Fin n → F1ZSym → F1ZSym} {TOp : Fin n → Fin n → F1ZSym}
    {S1 : S33c1SlicePkg F f₁ p₁ n ref R}
    {S2 : ∀ q ∈ Ω, S33c1SlicePkg F f₁ q n refBar (R_bar q)}
    {hp₂ : p₂ ∈ Ω} {hp₃ : p₃ ∈ Ω} (h : p₂ = p₃)
    (P : S33c1CompPkg F f₁ p₁ p₂ n ref refBar chartSwap R (R_bar p₂) (J_aff_bar p₂) JOp TOp S1 (S2 p₂ hp₂)) :
    S33c1CompPkg F f₁ p₁ p₃ n ref refBar chartSwap R (R_bar p₃) (J_aff_bar p₃) JOp TOp S1 (S2 p₃ hp₃) := by
  subst h; exact P

private lemma s33c1_castCompPkg_jMod {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites}
    {f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {p₁ p₂ p₃ : H1PassiveParameterV1 k} {Ω : Set (H1PassiveParameterV1 k)}
    {n : ℕ} {ref refBar : Fin n → ι} {chartSwap : Fin n → Fin n}
    {R : IndependentOperatorTuple (Fin n)} {R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)}
    {J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)}
    {JOp : Fin n → F1ZSym → F1ZSym} {TOp : Fin n → Fin n → F1ZSym}
    {S1 : S33c1SlicePkg F f₁ p₁ n ref R}
    {S2 : ∀ q ∈ Ω, S33c1SlicePkg F f₁ q n refBar (R_bar q)}
    {hp₂ : p₂ ∈ Ω} {hp₃ : p₃ ∈ Ω} (h : p₂ = p₃)
    (P : S33c1CompPkg F f₁ p₁ p₂ n ref refBar chartSwap R (R_bar p₂) (J_aff_bar p₂) JOp TOp S1 (S2 p₂ hp₂)) :
    (s33c1_castCompPkg (R_bar := R_bar) (J_aff_bar := J_aff_bar) (S2 := S2) (hp₃ := hp₃) h P).jMod = P.jMod := by
  subst h; rfl

/-- Final solution theorem for S3 Helper S3.3b2c1. -/
theorem S_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1_v1
    (hRoot : T_h_4c2d_lorentz_family_root_anchoring_v1_projective_v1)
    (hJMod : T_h_4c2d_lorentz_family_paired_jmod_v1_projective_v1)
    (hSq : T_h_4c2d_lorentz_family_paired_mod_square_v1) :
    T_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω' p₀ n ref refBar chartSwap chartSwapBar
    R R_bar J_aff J_aff_bar JOp JOp_bar TOp TOp_bar ZOp ZOp_bar
  dsimp only
  intro hF1 hΩ'o hp₀ hΩ'sub hΩ'bar_sub hp₀_core hp₀bar_core hΩ'_sc hLam hSwap hOpF hOpB hInvF hInvB
  let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
  have hp₀bar_mem : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω' := by simpa [p₀bar, Set.mem_preimage, s33c1_conjParam_invol] using hp₀
  -- 1. Build open endpoint-root neighborhoods on both sides and symmetrize into `Ω_ep ⊆ Ω'`
  obtain ⟨Ω_ep1, hΩep1_o, hp₀_ep1, hΩep1_sub, hEp1⟩ := hRoot.2.1 F f₁ Ω' p₀ hF1 hΩ'o hΩ'sub hp₀ hp₀_core
  obtain ⟨Ω_ep2, hΩep2_o, hp₀bar_ep2, hΩep2_sub, hEp2⟩ :=
    hRoot.2.1 F f₁ (h4ConjParamV1 ⁻¹' Ω') p₀bar hF1 (hΩ'o.preimage s33c1_conjParam_cont) hΩ'bar_sub hp₀bar_mem hp₀bar_core
  obtain ⟨Ω_ep, hΩepo, hp₀_ep, hΩep_sub_inter, hΩep_sc⟩ := s33c1_sym_open p₀ (Ω_ep1 ∩ h4ConjParamV1 ⁻¹' Ω_ep2)
    (hΩep1_o.inter (hΩep2_o.preimage s33c1_conjParam_cont)) ⟨hp₀_ep1, hp₀bar_ep2⟩
  have hΩep_sub1 : Ω_ep ⊆ Ω_ep1 := fun _ hp => (hΩep_sub_inter hp).1
  have hΩepbar_sub2 : h4ConjParamV1 ⁻¹' Ω_ep ⊆ Ω_ep2 := fun _ hp => by
    simpa [Set.mem_preimage, s33c1_conjParam_invol] using (hΩep_sub_inter hp).2
  have hΩep_sub : Ω_ep ⊆ Ω' := hΩep_sub1.trans hΩep1_sub
  have hΩepbar_sub : h4ConjParamV1 ⁻¹' Ω_ep ⊆ h4ConjParamV1 ⁻¹' Ω' := Set.preimage_mono hΩep_sub
  have hS1_ep : ∀ p ∈ Ω_ep, (p, (0 : MPt)) ∈ h4ConeFrameParentV1 F.base.pointParent (fun w => (O w.1.1 w.1.2).coneFrame w.2) ∧
      (h4ConjParamV1 p, (0 : MPt)) ∈ h4ConeFrameParentV1 F.base.pointParent (fun w => (O w.1.1 w.1.2).coneFrame w.2) := fun p hp =>
    ⟨(hEp1 p (hΩep_sub1 hp)).1, (hEp2 (h4ConjParamV1 p) (hΩepbar_sub2 (by simpa [Set.mem_preimage, s33c1_conjParam_invol] using hp))).1⟩
  let dummyComp : OpPhysicalComparison (Fin n) (Fin n) := ⟨J_aff p₀, 1, fun _ _ P => P, fun _ _ _ _ => 0, fun _ _ v => v⟩
  -- 2. Split on self-conjugate equality so `jMod_bar = jMod ∧ comp_bar = comp` holds by `rfl`
  by_cases hSC : p₀bar = p₀ ∧ refBar = ref ∧ chartSwapBar = chartSwap ∧ R_bar = R ∧ J_aff_bar = J_aff ∧
      JOp_bar = JOp ∧ TOp_bar = TOp ∧ ZOp_bar = ZOp
  · rcases hSC with ⟨hp₀_sc, href_sc, hsw_sc, hR_sc, hJ_sc, hJOp_sc, hTOp_sc, hZOp_sc⟩
    subst refBar chartSwapBar R_bar J_aff_bar JOp_bar TOp_bar ZOp_bar
    have hΩep_eq : h4ConjParamV1 ⁻¹' Ω_ep = Ω_ep := hΩep_sc hp₀_sc
    let S_fn : ∀ p ∈ Ω_ep, S33c1SlicePkg F f₁ p n ref (R p) := fun p hp =>
      let hF := hOpF p (hΩep_sub hp)
      s33c1_mkSlice hRoot F f₁ p n ref (R p) (hΩ'sub (hΩep_sub hp)) hF.1 hF.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.1 (hEp1 p (hΩep_sub1 hp)).2
    have hMemBar : ∀ {p}, p ∈ Ω_ep → h4ConjParamV1 p ∈ Ω_ep := fun hp => by
      rw [← hΩep_eq]; simpa [Set.mem_preimage, s33c1_conjParam_invol] using hp
    let P_fn : ∀ p (hp : p ∈ Ω_ep), S33c1CompPkg F f₁ p (h4ConjParamV1 p) n ref ref chartSwap (R p) (R (h4ConjParamV1 p))
        (J_aff (h4ConjParamV1 p)) (JOp p) (TOp p) (S_fn p hp) (S_fn (h4ConjParamV1 p) (hMemBar hp)) := fun p hp =>
      let hF := hOpF p (hΩep_sub hp); let hB := hOpF (h4ConjParamV1 p) (hΩep_sub (hMemBar hp))
      s33c1_mkComp hJMod F f₁ p (h4ConjParamV1 p) rfl n ref ref chartSwap chartSwap (R p) (R (h4ConjParamV1 p))
        (J_aff p) (J_aff (h4ConjParamV1 p)) (JOp p) (TOp p) (S_fn p hp) (S_fn (h4ConjParamV1 p) (hMemBar hp))
        hSwap hF.1 hF.2.1 hB.1 hF.2.2.1 hB.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1
        hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
        (fun i => (hF.2.2.2.2.2.2.2.2.2.2.2.1 i).1) hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let jMod : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec := fun p => if hp : p ∈ Ω_ep then (P_fn p hp).jMod else fun _ v => v
    let comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n) := fun p => if hp : p ∈ Ω_ep then (P_fn p hp).comp else dummyComp
    have hj_eq : ∀ p (hp : p ∈ Ω_ep), (P_fn p hp).jMod = jMod p := fun p hp => by dsimp only [jMod]; split_ifs; rfl
    have hc_eq : ∀ p (hp : p ∈ Ω_ep), (P_fn p hp).comp = comp p := fun p hp => by dsimp only [comp]; split_ifs; rfl
    have hModSqF : ∀ p ∈ Ω_ep, ∀ (j : Fin n) (W_sq : Set ((ℂ × ℂ) × ℂ)),
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ opPairedRealDmodSqV1 (R p) (R (h4ConjParamV1 p)) (J_aff p) (J_aff (h4ConjParamV1 p)) chartSwap j →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq (jMod p (chartSwap j) (opModSecConj (jMod (h4ConjParamV1 p) j (opModSecConj v)))) ((R p).modAct 0 j (ZOp p j) v) := by
      intro p hp
      let pbar := h4ConjParamV1 p; have hpbar : pbar ∈ Ω_ep := hMemBar hp
      have hF := hOpF p (hΩep_sub hp); have hB := hOpF pbar (hΩep_sub hpbar)
      have hInvP : h4ConjParamV1 pbar = p := s33c1_conjParam_invol p
      let hP2_cast := s33c1_castCompPkg (R_bar := R) (J_aff_bar := J_aff) (S2 := S_fn) (hp₂ := hMemBar hpbar) (hp₃ := hp) hInvP (P_fn pbar hpbar)
      have hP2_jMod : hP2_cast.jMod = jMod pbar := (s33c1_castCompPkg_jMod hInvP (P_fn pbar hpbar)).trans (hj_eq pbar hpbar)
      have hSqP := s33c1_paired_mod_sq hSq F f₁ p pbar n ref ref chartSwap chartSwap (R p) (R pbar) (J_aff p) (J_aff pbar)
        (JOp p) (JOp pbar) (TOp p) (TOp pbar) (ZOp p) (S_fn p hp) (S_fn pbar hpbar) (P_fn p hp) hP2_cast
        (hLam p (hΩep_sub hp)) hSwap hF.1 hF.2.1 hB.1 (by simpa only [hInvP] using hB.2.1)
        hF.2.2.2.2.1 (by simpa only [hInvP] using hB.2.2.2.2.1) hF.2.2.2.2.2.1 (by simpa only [hInvP] using hB.2.2.2.2.2.1)
        hF.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa only [hj_eq p hp, hP2_jMod] using hSqP
    have hIntrF : ∀ p ∈ Ω_ep,
        (∀ i : Fin n,
          (∀ W_src W_tgt, OpCompModPair (conjOpTuple (R (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))) i (chartSwap i) W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod p i m1) (jMod p i m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (jMod p i (opModAdd m1 m2)) (opModAdd (jMod p i m1) (jMod p i m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (jMod p i (opModSmul c v)) (opModSmul c (jMod p i v))) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod p i v))) ∧
          (∀ U_src U_tgt W_src W_tgt,
            OpCompModPair (conjOpTuple (R (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))) i (chartSwap i) W_src W_tgt →
            OpModDomLiftsInto (conjOpTuple (R (h4ConjParamV1 p))) 0 i U_src W_src → OpModDomLiftsInto (R p) 0 (chartSwap i) U_tgt W_tgt →
            U_tgt ⊆ opCompDtgt (conjOpTuple (R (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))) i (chartSwap i) →
            Set.MapsTo (opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))) i (chartSwap i)) U_tgt U_src →
            ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
              opModEqOn W_tgt (jMod p i ((conjOpTuple (R (h4ConjParamV1 p))).modAct 0 i P v)) ((R p).modAct 0 (chartSwap i) (JOp p i P) (jMod p i v)))) ∧
        (∀ j : Fin n, ∀ W_sq,
          IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
          W_sq ⊆ opPairedRealDmodSqV1 (R p) (R (h4ConjParamV1 p)) (J_aff p) (J_aff (h4ConjParamV1 p)) chartSwap j →
          ∀ d v, opModIsAnalytic d W_sq v →
            opModEqOn W_sq (jMod p (chartSwap j) (opModSecConj (jMod (h4ConjParamV1 p) j (opModSecConj v)))) ((R p).modAct 0 j (ZOp p j) v)) ∧
        (∀ i₁ i₂ W_src W_ov,
          IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
          W_src ⊆ opCompModDsrcV2 (conjOpTuple (R (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))) i₂ (chartSwap i₂) ∩ opModDomOv (conjOpTuple (R (h4ConjParamV1 p))) 0 i₂ i₁ →
          IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
          W_ov ⊆ opCompModDovV2 (conjOpTuple (R (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))) i₁ i₂ (chartSwap i₁) (chartSwap i₂) →
          (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
            AtlasMapsTo (conjOpTuple (R (h4ConjParamV1 p))).OY (conjOpTuple (R (h4ConjParamV1 p))).phiY (R p).OY (R p).phiY (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))).Vsrc (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p))).f
              ((conjOpTuple (R (h4ConjParamV1 p))).Q 0 ((conjOpTuple (R (h4ConjParamV1 p))).modPatch i₁).1 ((conjOpTuple (R (h4ConjParamV1 p))).modPatch i₁).2 q1)
              ((R p).Q 0 ((R p).modPatch (chartSwap i₁)).1 ((R p).modPatch (chartSwap i₁)).2 pt'.1) →
            (p1p1Coord ((conjOpTuple (R (h4ConjParamV1 p))).modPatch i₁) ((conjOpTuple (R (h4ConjParamV1 p))).modPatch i₂) q1, pt'.2) ∈ W_src) →
          ∀ d v, opModIsAnalytic d W_src v →
            opModEqOn W_ov (jMod p i₁ ((conjOpTuple (R (h4ConjParamV1 p))).tauMod 0 i₁ i₂ v))
              ((R p).modAct 0 (chartSwap i₁) (TOp p i₁ i₂) ((R p).tauMod 0 (chartSwap i₁) (chartSwap i₂) (jMod p i₂ v)))) := fun p hp =>
      ⟨by simpa only [hj_eq p hp] using (P_fn p hp).hModSemi, hModSqF p hp, by simpa only [hj_eq p hp] using (P_fn p hp).hModOv⟩
    have hCl5F := fun p (hp : p ∈ Ω_ep) =>
      let hF := hOpF p (hΩep_sub hp)
      s33c1_clause5_one_side hSq F f₁ p n ref ref chartSwap chartSwap R R J_aff J_aff JOp JOp TOp ZOp ZOp jMod jMod comp
        (S_fn p hp) (S_fn (h4ConjParamV1 p) (hMemBar hp)) (P_fn p hp) (hj_eq p hp) (hc_eq p hp) hSwap hF.1 hF.2.1
        hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (fun i => (hF.2.2.2.2.2.2.2.2.2.2.2.1 i).2) hF.2.2.2.2.2.2.2.2.2.2.2.2.1 (hModSqF p hp) (hInvF p (hΩep_sub hp))
    exact ⟨Ω_ep, jMod, jMod, comp, comp, hΩepo, hp₀_ep, hΩep_sub, hS1_ep, hΩep_sc, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩,
      hIntrF, fun pbar hpbar => hIntrF pbar (hΩep_eq ▸ hpbar), hCl5F, fun pbar hpbar => hCl5F pbar (hΩep_eq ▸ hpbar)⟩
  · -- Non-self-conjugate branch: build independent slice & comparison packages on `Ω_ep` and `Ω_ep_bar`
    let S1_fn : ∀ p ∈ Ω_ep, S33c1SlicePkg F f₁ p n ref (R p) := fun p hp =>
      let hF := hOpF p (hΩep_sub hp)
      s33c1_mkSlice hRoot F f₁ p n ref (R p) (hΩ'sub (hΩep_sub hp)) hF.1 hF.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.1 (hEp1 p (hΩep_sub1 hp)).2
    let S2_fn : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_ep, S33c1SlicePkg F f₁ pbar n refBar (R_bar pbar) := fun pbar hpbar =>
      let hB := hOpB pbar (hΩepbar_sub hpbar)
      s33c1_mkSlice hRoot F f₁ pbar n refBar (R_bar pbar) (hΩ'bar_sub (hΩepbar_sub hpbar)) hB.1 hB.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 (hEp2 pbar (hΩepbar_sub2 hpbar)).2
    have hToBar : ∀ {p}, p ∈ Ω_ep → h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_ep := fun hp => by
      simpa [Set.mem_preimage, s33c1_conjParam_invol] using hp
    let P1_fn : ∀ p (hp : p ∈ Ω_ep), S33c1CompPkg F f₁ p (h4ConjParamV1 p) n ref refBar chartSwap (R p) (R_bar (h4ConjParamV1 p))
        (J_aff_bar (h4ConjParamV1 p)) (JOp p) (TOp p) (S1_fn p hp) (S2_fn (h4ConjParamV1 p) (hToBar hp)) := fun p hp =>
      let hF := hOpF p (hΩep_sub hp); let hB := hOpB (h4ConjParamV1 p) (hΩepbar_sub (hToBar hp))
      s33c1_mkComp hJMod F f₁ p (h4ConjParamV1 p) rfl n ref refBar chartSwap chartSwapBar (R p) (R_bar (h4ConjParamV1 p))
        (J_aff p) (J_aff_bar (h4ConjParamV1 p)) (JOp p) (TOp p) (S1_fn p hp) (S2_fn (h4ConjParamV1 p) (hToBar hp))
        hSwap hF.1 hF.2.1 hB.1 hF.2.2.1 hB.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1
        hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
        (fun i => (hF.2.2.2.2.2.2.2.2.2.2.2.1 i).1) hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let P2_fn : ∀ pbar (hpbar : pbar ∈ h4ConjParamV1 ⁻¹' Ω_ep), S33c1CompPkg F f₁ pbar (h4ConjParamV1 pbar) n refBar ref chartSwapBar
        (R_bar pbar) (R (h4ConjParamV1 pbar)) (J_aff (h4ConjParamV1 pbar)) (JOp_bar pbar) (TOp_bar pbar)
        (S2_fn pbar hpbar) (S1_fn (h4ConjParamV1 pbar) hpbar) := fun pbar hpbar =>
      let hB := hOpB pbar (hΩepbar_sub hpbar); let hF := hOpF (h4ConjParamV1 pbar) (hΩep_sub hpbar)
      s33c1_mkComp hJMod F f₁ pbar (h4ConjParamV1 pbar) rfl n refBar ref chartSwapBar chartSwap (R_bar pbar) (R (h4ConjParamV1 pbar))
        (J_aff_bar pbar) (J_aff (h4ConjParamV1 pbar)) (JOp_bar pbar) (TOp_bar pbar) (S2_fn pbar hpbar) (S1_fn (h4ConjParamV1 pbar) hpbar)
        (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) hB.1 hB.2.1 hF.1 hB.2.2.1 hF.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.1
        hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.1
        (fun i => (hB.2.2.2.2.2.2.2.2.2.2.2.1 i).1) hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let jMod : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec := fun p => if hp : p ∈ Ω_ep then (P1_fn p hp).jMod else fun _ v => v
    let jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec := fun pb => if hpb : pb ∈ h4ConjParamV1 ⁻¹' Ω_ep then (P2_fn pb hpb).jMod else fun _ v => v
    let comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n) := fun p => if hp : p ∈ Ω_ep then (P1_fn p hp).comp else dummyComp
    let comp_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n) := fun pb => if hpb : pb ∈ h4ConjParamV1 ⁻¹' Ω_ep then (P2_fn pb hpb).comp else dummyComp
    have hj1 : ∀ p (hp : p ∈ Ω_ep), (P1_fn p hp).jMod = jMod p := fun p hp => by dsimp only [jMod]; split_ifs; rfl
    have hc1 : ∀ p (hp : p ∈ Ω_ep), (P1_fn p hp).comp = comp p := fun p hp => by dsimp only [comp]; split_ifs; rfl
    have hj2 : ∀ pb (hpb : pb ∈ h4ConjParamV1 ⁻¹' Ω_ep), (P2_fn pb hpb).jMod = jMod_bar pb := fun pb hpb => by dsimp only [jMod_bar]; split_ifs; rfl
    have hc2 : ∀ pb (hpb : pb ∈ h4ConjParamV1 ⁻¹' Ω_ep), (P2_fn pb hpb).comp = comp_bar pb := fun pb hpb => by dsimp only [comp_bar]; split_ifs; rfl
    have hModSq1 : ∀ p ∈ Ω_ep, ∀ (j : Fin n) (W_sq : Set ((ℂ × ℂ) × ℂ)),
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ opPairedRealDmodSqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq (jMod p (chartSwapBar j) (opModSecConj (jMod_bar (h4ConjParamV1 p) j (opModSecConj v)))) ((R p).modAct 0 j (ZOp p j) v) := by
      intro p hp
      let pbar := h4ConjParamV1 p; have hpbar : pbar ∈ h4ConjParamV1 ⁻¹' Ω_ep := hToBar hp
      have hF := hOpF p (hΩep_sub hp); have hB := hOpB pbar (hΩepbar_sub hpbar)
      have hInvP : h4ConjParamV1 pbar = p := s33c1_conjParam_invol p
      let hP2_cast := s33c1_castCompPkg (R_bar := R) (J_aff_bar := J_aff) (S2 := S1_fn) (hp₂ := hpbar) (hp₃ := hp) hInvP (P2_fn pbar hpbar)
      have hP2_j : hP2_cast.jMod = jMod_bar pbar := (s33c1_castCompPkg_jMod hInvP (P2_fn pbar hpbar)).trans (hj2 pbar hpbar)
      have hSqP := s33c1_paired_mod_sq hSq F f₁ p pbar n ref refBar chartSwap chartSwapBar (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar)
        (JOp p) (JOp_bar pbar) (TOp p) (TOp_bar pbar) (ZOp p) (S1_fn p hp) (S2_fn pbar hpbar) (P1_fn p hp) hP2_cast
        (hLam p (hΩep_sub hp)) hSwap hF.1 hF.2.1 hB.1 (by simpa only [hInvP] using hB.2.1)
        hF.2.2.2.2.1 (by simpa only [hInvP] using hB.2.2.2.2.1) hF.2.2.2.2.2.1 (by simpa only [hInvP] using hB.2.2.2.2.2.1)
        hF.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa only [hj1 p hp, hP2_j] using hSqP
    have hModSq2 : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_ep, ∀ (j : Fin n) (W_sq : Set ((ℂ × ℂ) × ℂ)),
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ opPairedRealDmodSqV1 (R_bar pbar) (R (h4ConjParamV1 pbar)) (J_aff_bar pbar) (J_aff (h4ConjParamV1 pbar)) chartSwap j →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq (jMod_bar pbar (chartSwap j) (opModSecConj (jMod (h4ConjParamV1 pbar) j (opModSecConj v)))) ((R_bar pbar).modAct 0 j (ZOp_bar pbar j) v) := by
      intro pbar hpbar
      let p := h4ConjParamV1 pbar; have hp : p ∈ Ω_ep := hpbar
      have hB := hOpB pbar (hΩepbar_sub hpbar); have hF := hOpF p (hΩep_sub hp)
      have hInvP : h4ConjParamV1 p = pbar := s33c1_conjParam_invol pbar
      let hP1_cast := s33c1_castCompPkg (R_bar := R_bar) (J_aff_bar := J_aff_bar) (S2 := S2_fn) (hp₂ := hToBar hp) (hp₃ := hpbar) hInvP (P1_fn p hp)
      have hP1_j : hP1_cast.jMod = jMod p := (s33c1_castCompPkg_jMod hInvP (P1_fn p hp)).trans (hj1 p hp)
      have hLamB : L p.1 p.2 = star (L pbar.1 pbar.2) := by
        have h := hLam p (hΩep_sub hp); rw [hInvP] at h; rw [h, star_star]
      have hSqP := s33c1_paired_mod_sq hSq F f₁ pbar p n refBar ref chartSwapBar chartSwap (R_bar pbar) (R p) (J_aff_bar pbar) (J_aff p)
        (JOp_bar pbar) (JOp p) (TOp_bar pbar) (TOp p) (ZOp_bar pbar) (S2_fn pbar hpbar) (S1_fn p hp) (P2_fn pbar hpbar) hP1_cast
        hLamB (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) hB.1 hB.2.1 hF.1 (by simpa only [hInvP] using hF.2.1)
        hB.2.2.2.2.1 (by simpa only [hInvP] using hF.2.2.2.2.1) hB.2.2.2.2.2.1 (by simpa only [hInvP] using hF.2.2.2.2.2.1)
        hB.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa only [hj2 pbar hpbar, hP1_j] using hSqP
    refine ⟨Ω_ep, jMod, jMod_bar, comp, comp_bar, hΩepo, hp₀_ep, hΩep_sub, hS1_ep, hΩep_sc,
      fun h1 h2 h3 h4 h5 h6 h7 h8 => (hSC ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩).elim,
      fun p hp => ⟨by simpa only [hj1 p hp] using (P1_fn p hp).hModSemi, hModSq1 p hp, by simpa only [hj1 p hp] using (P1_fn p hp).hModOv⟩,
      fun pb hpb => ⟨by simpa only [hj2 pb hpb] using (P2_fn pb hpb).hModSemi, hModSq2 pb hpb, by simpa only [hj2 pb hpb] using (P2_fn pb hpb).hModOv⟩,
      fun p hp => let hF := hOpF p (hΩep_sub hp); s33c1_clause5_one_side hSq F f₁ p n ref refBar chartSwap chartSwapBar R R_bar J_aff J_aff_bar JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp (S1_fn p hp) (S2_fn (h4ConjParamV1 p) (hToBar hp)) (P1_fn p hp) (hj1 p hp) (hc1 p hp) hSwap hF.1 hF.2.1 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun i => (hF.2.2.2.2.2.2.2.2.2.2.2.1 i).2) hF.2.2.2.2.2.2.2.2.2.2.2.2.1 (hModSq1 p hp) (hInvF p (hΩep_sub hp)),
      fun pb hpb => let hB := hOpB pb (hΩepbar_sub hpb); s33c1_clause5_one_side hSq F f₁ pb n refBar ref chartSwapBar chartSwap R_bar R J_aff_bar J_aff JOp_bar JOp TOp_bar ZOp_bar ZOp jMod_bar jMod comp_bar (S2_fn pb hpb) (S1_fn (h4ConjParamV1 pb) hpb) (P2_fn pb hpb) (hj2 pb hpb) (hc2 pb hpb) (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) hB.1 hB.2.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun i => (hB.2.2.2.2.2.2.2.2.2.2.2.1 i).2) hB.2.2.2.2.2.2.2.2.2.2.2.2.1 (hModSq2 pb hpb) (hInvB pb (hΩepbar_sub hpb))⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
