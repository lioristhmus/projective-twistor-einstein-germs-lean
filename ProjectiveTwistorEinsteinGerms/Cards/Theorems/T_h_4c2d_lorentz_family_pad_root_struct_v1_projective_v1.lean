module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4b1b2: Root-Atlas and Real-Structure Fiber Padding (`T_h_4c2d_lorentz_family_pad_root_struct_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public `Prop`; `set_option autoImplicit false`): given any divisibility
padding `0 < n₀`, `0 < n`, `n₀ ∣ n`, transfers Clause (5) of `IsRootedOpRealFamilyChartV1` at a
parameter `p` (B3 root-atlas anchoring of `C_p` and `Cbar_p`, `IsRootedOpPhysicalComparisonV1`, and
real-slice `IsRootedOpRealStructureV1` with `s ≠ 1` framing rigidity) from `Fin n₀` to `Fin n`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4b1b2: divisibility chart-index padding (`n₀ ∣ n`) of Clause (5) of
`IsRootedOpRealFamilyChartV1Projective` at a parameter `p` (B3 root-atlas anchoring, paired physical
comparison, and real-slice `IsRootedOpRealStructureV1` + `s ≠ 1` framing rigidity). -/
def T_h_4c2d_lorentz_family_pad_root_struct_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (n₀ n : ℕ) (hn₀ : 0 < n₀) (hn : 0 < n) (hdiv : n₀ ∣ n)
    (ref refBar : Fin n₀ → ι) (chartSwap chartSwapBar : Fin n₀ → Fin n₀)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₀))
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₀) (Fin n₀))
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym → F1ZSym)
    (TOp : H1PassiveParameterV1 k → Fin n₀ → Fin n₀ → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym)
    (jMod jMod_bar : H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec)
    (comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₀) (Fin n₀))
    (p : H1PassiveParameterV1 k),
    let π : Fin n → Fin n₀ := fun i => ⟨i.val % n₀, Nat.mod_lt _ hn₀⟩
    let ι₀ : Fin n₀ → Fin n := fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_of_dvd hn hdiv)⟩
    let padSwap : (Fin n₀ → Fin n₀) → Fin n → Fin n := fun sw i =>
      ⟨(i.val / n₀) * n₀ + (sw (π i)).val, by
        have hq : i.val / n₀ < n / n₀ :=
          (Nat.div_lt_iff_lt_mul hn₀).mpr (by rw [Nat.div_mul_cancel hdiv]; exact i.isLt)
        have h1 : (i.val / n₀ + 1) * n₀ ≤ n / n₀ * n₀ := Nat.mul_le_mul_right n₀ (Nat.succ_le_of_lt hq)
        have h2 : n / n₀ * n₀ = n := Nat.div_mul_cancel hdiv
        rw [Nat.add_mul, one_mul, h2] at h1
        have h3 := (sw (π i)).isLt
        omega⟩
    let padTuple : IndependentOperatorTuple (Fin n₀) → IndependentOperatorTuple (Fin n) :=
      fun T =>
        { UOp := fun i => T.UOp (π i), OOp := fun i j => T.OOp (π i) (π j),
          O3Op := fun i j k => T.O3Op (π i) (π j) (π k), O4Op := fun i j k l => T.O4Op (π i) (π j) (π k) (π l),
          phiOp := fun i j => T.phiOp (π i) (π j), COp := fun i j k => T.COp (π i) (π j) (π k),
          UY := fun i => T.UY (π i), OY := fun i j => T.OY (π i) (π j), phiY := fun i j => T.phiY (π i) (π j),
          alphaY := fun i => T.alphaY (π i), cY := fun i j => T.cY (π i) (π j),
          u1Torsor := fun i j => T.u1Torsor (π i) (π j), u1Shift := fun i j => T.u1Shift (π i) (π j),
          Q := fun x a b z => (ι₀ (T.Q x a b z).1, (T.Q x a b z).2),
          tau := fun x a b z i => T.tau x a b z (π i), e0 := T.e0, beta0 := T.beta0,
          modPatch := fun i => T.modPatch (π i), modDom := fun x i => T.modDom x (π i),
          modAct := fun x i => T.modAct x (π i), tauMod := fun x i j => T.tauMod x (π i) (π j),
          rootTrans := fun i j => T.rootTrans (π i) (π j), rootSquareId := fun i j => T.rootSquareId (π i) (π j),
          baseCanonFactor := fun i j => T.baseCanonFactor (π i) (π j),
          totalCanonCocycle := fun i j => T.totalCanonCocycle (π i) (π j),
          coneLocSys := T.coneLocSys, coneFrame := T.coneFrame, skyFrame := fun x i => T.skyFrame x (π i) }
    let padAff : CalibratedAffineHom (Fin n₀) (Fin n₀) → CalibratedAffineHom (Fin n) (Fin n) :=
      fun h =>
        { base := h.base, Vsrc := fun i => h.Vsrc (π i), Vtgt := fun j => h.Vtgt (π j),
          f := fun q => (ι₀ (h.f (π q.1, q.2)).1, (h.f (π q.1, q.2)).2),
          fInv := fun q => (ι₀ (h.fInv (π q.1, q.2)).1, (h.fInv (π q.1, q.2)).2),
          unit := fun i j => h.unit (π i) (π j), shift := fun i j => h.shift (π i) (π j) }
    let padComp : OpPhysicalComparison (Fin n₀) (Fin n₀) → OpPhysicalComparison (Fin n) (Fin n) :=
      fun c =>
        { affHom := padAff c.affHom, spin := c.spin,
          kOp := fun i j => c.kOp (π i) (π j),
          TOp := fun i₁ i₂ j₁ j₂ => c.TOp (π i₁) (π i₂) (π j₁) (π j₂),
          FMod := fun i j => c.FMod (π i) (π j) }
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let keepP : MPt → Fin n₀ → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 c
    let keepPBar : MPt → Fin n₀ → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple (R_bar pbar)).modDom 0 c
    let keepP' : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (padTuple (R p)).modDom 0 c
    let keepPBar' : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple (padTuple (R_bar pbar))).modDom 0 c
    (∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
      (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
      (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
      letI := fγ
      letI := fγBar
      ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
          (fun _ : MPt => (conjCalibratedAffineHom (J_aff_bar pbar)).base 0) keepP)
        (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
          (fun _ : MPt => conjOpTuple (R_bar pbar)) (fun _ : MPt => (0 : MPt)) keepPBar)
        (old_p : γ → α) (oldBar_p : γBar → α),
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
        h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
        (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧
          (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
        h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
        (∀ (c : γ) (s : MPt) (q : H3ModQ),
          (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
        (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
          (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧ (0 : MPt) ∈ Cbar_p.X c ∧
          Cbar_p.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
        (∀ (c : γBar) (q : H3ModQ),
          (Cbar_p.line c).frame.line (0, q) 1 =
            star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (c : γBar) (s : MPt) (v : OpModSec),
          Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
        (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
          (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
          (v : H1RootGermRepV1 (conjOpTuple (R_bar pbar)) 0 (Cbar_p.index c) pt),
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
        (comp p).affHom = conjCalibratedAffineHom (J_aff_bar pbar) ∧ (comp p).spin = 1 ∧
        (∀ i : Fin n₀, (comp p).kOp i (chartSwap i) = JOp p i ∧ (comp p).FMod i (chartSwap i) = jMod p i) ∧
        (∀ i₁ i₂ : Fin n₀, (comp p).TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp p i₁ i₂) ∧
        (∀ h_eq : (comp p).affHom.base 0 = (conjCalibratedAffineHom (J_aff_bar pbar)).base 0,
          let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (comp p).affHom.base 0) keepP :=
            Eq.rec (motive := fun (x0 : MPt) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p) (fun _ : MPt => x0) keepP)
              C_p h_eq.symm
          IsRootedOpPhysicalComparisonV1 (conjOpTuple (R_bar pbar)) (R p) 1
            (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (comp p) Cbar_p C_comp) ∧
        (pbar = p →
         ∀ (h_R : R_bar pbar = R p) (h_J : J_aff_bar pbar = J_aff p),
          chartSwapBar = chartSwap → JOp_bar p = JOp p → ZOp_bar p = ZOp p → jMod_bar p = jMod p →
          let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
              (fun _ : MPt => conjOpTuple (R p)) (fun _ : MPt => (0 : MPt))
              (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (R p)).modDom 0 c) :=
            Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n₀)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T)
                (fun _ : MPt => (0 : MPt)) (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c))
              Cbar_p h_R
          let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (conjCalibratedAffineHom (J_aff p)).base 0) keepP :=
            Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n₀) (Fin n₀)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP)
              C_p h_J
          IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p) (jMod p) Cbar_r C_r ∧
          ∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p)
              (fun i v => opModSmul s (jMod p i v)) Cbar_r C_r)) →
    ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
      (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
      (γ' γBar' : Type) (fγ' : Fintype γ') (fγBar' : Fintype γBar'),
      letI := fγ'
      letI := fγBar'
      ∃ (C_p' : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ : MPt => padTuple (R p))
          (fun _ : MPt => (conjCalibratedAffineHom (padAff (J_aff_bar pbar))).base 0) keepP')
        (Cbar_p' : H1SlitProjectiveCalibrationAtlasV1 (α := γBar')
          (fun _ : MPt => conjOpTuple (padTuple (R_bar pbar))) (fun _ : MPt => (0 : MPt)) keepPBar')
        (old_p' : γ' → α) (oldBar_p' : γBar' → α),
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
        h4RootSliceStandardAtV1 C_p' ∧ h4RootSliceStandardAtV1 Cbar_p' ∧
        (∀ c : γ', F.base.rootAtlas.index (old_p' c) = ref (π (C_p'.index c)) ∧
          (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p' c)) ∧
        h4SameOriginalRootSliceV1 K_ep.atlas C_p' old_p' ∧
        (∀ (c : γ') (s : MPt) (q : H3ModQ),
          (C_p'.line c).frame.line (s, q) = (K_ep.atlas.line (old_p' c)).frame.line (0, q)) ∧
        (∀ c : γBar', F.base.rootAtlas.index (oldBar_p' c) = refBar (π (Cbar_p'.index c)) ∧
          (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p' c) ∧ (0 : MPt) ∈ Cbar_p'.X c ∧
          Cbar_p'.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p' c)}) ∧
        (∀ (c : γBar') (q : H3ModQ),
          (Cbar_p'.line c).frame.line (0, q) 1 =
            star ((K_epBar.atlas.line (oldBar_p' c)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (c : γBar') (s : MPt) (v : OpModSec),
          Cbar_p'.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p' c) 0 (opModSecConj v))) ∧
        (∀ (c : γBar') (s : MPt) (hs : s ∈ Cbar_p'.X c) (pt : (ℂ × ℂ) × ℂ)
          (hp : pt ∈ h1SymbolCone (Cbar_p'.V c))
          (v : H1RootGermRepV1 (conjOpTuple (padTuple (R_bar pbar))) 0 (Cbar_p'.index c) pt),
          v.W ⊆ h1SymbolCone (Cbar_p'.V c) →
          h1GermAngularReadV1 (Cbar_p'.line c) s hs pt hp (Quot.mk _ v) =
            star ((K_epBar.atlas.line (oldBar_p' c)).frame.line
              (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
              opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p' c) 0 (opModSecConj v.rep.val))
                (conjAngular pt.1) (star pt.2))) ∧
        (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          C_p'.flat s I z = f₁ (p, (0 : MPt)) I z) ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
          Cbar_p'.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (padComp (comp p)).affHom = conjCalibratedAffineHom (padAff (J_aff_bar pbar)) ∧
        (padComp (comp p)).spin = 1 ∧
        (∀ i : Fin n, (padComp (comp p)).kOp i (padSwap chartSwap i) = JOp p (π i) ∧
          (padComp (comp p)).FMod i (padSwap chartSwap i) = jMod p (π i)) ∧
        (∀ i₁ i₂ : Fin n,
          (padComp (comp p)).TOp i₁ i₂ (padSwap chartSwap i₁) (padSwap chartSwap i₂) = TOp p (π i₁) (π i₂)) ∧
        (∀ h_eq : (padComp (comp p)).affHom.base 0 = (conjCalibratedAffineHom (padAff (J_aff_bar pbar))).base 0,
          let C_comp' : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ : MPt => padTuple (R p))
              (fun _ : MPt => (padComp (comp p)).affHom.base 0) keepP' :=
            Eq.rec (motive := fun (x0 : MPt) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ : MPt => padTuple (R p)) (fun _ : MPt => x0) keepP')
              C_p' h_eq.symm
          IsRootedOpPhysicalComparisonV1 (conjOpTuple (padTuple (R_bar pbar))) (padTuple (R p)) 1
            (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (padComp (comp p)) Cbar_p' C_comp') ∧
        (pbar = p →
         ∀ (h_R : padTuple (R_bar pbar) = padTuple (R p))
           (h_J : padAff (J_aff_bar pbar) = padAff (J_aff p)),
          padSwap chartSwapBar = padSwap chartSwap →
          (fun i => JOp_bar p (π i)) = (fun i => JOp p (π i)) →
          (fun i => ZOp_bar p (π i)) = (fun i => ZOp p (π i)) →
          (fun i => jMod_bar p (π i)) = (fun i => jMod p (π i)) →
          let Cbar_r' : H1SlitProjectiveCalibrationAtlasV1 (α := γBar')
              (fun _ : MPt => conjOpTuple (padTuple (R p))) (fun _ : MPt => (0 : MPt))
              (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (padTuple (R p))).modDom 0 c) :=
            Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γBar') (fun _ : MPt => conjOpTuple T)
                (fun _ : MPt => (0 : MPt)) (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c))
              Cbar_p' h_R
          let C_r' : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ : MPt => padTuple (R p))
              (fun _ : MPt => (conjCalibratedAffineHom (padAff (J_aff p))).base 0) keepP' :=
            Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n) (Fin n)) _ =>
              H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ : MPt => padTuple (R p))
                (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP')
              C_p' h_J
          IsRootedOpRealStructureV1 (padTuple (R p)) (padAff (J_aff p)) (padSwap chartSwap)
            (fun i => JOp p (π i)) (fun i j => TOp p (π i) (π j)) (fun i => ZOp p (π i))
            (fun i => jMod p (π i)) Cbar_r' C_r' ∧
          ∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 (padTuple (R p)) (padAff (J_aff p)) (padSwap chartSwap)
              (fun i => JOp p (π i)) (fun i j => TOp p (π i) (π j)) (fun i => ZOp p (π i))
              (fun i v => opModSmul s (jMod p (π i) v)) Cbar_r' C_r')

end ProjectiveTwistorEinsteinGerms.Cards

end
