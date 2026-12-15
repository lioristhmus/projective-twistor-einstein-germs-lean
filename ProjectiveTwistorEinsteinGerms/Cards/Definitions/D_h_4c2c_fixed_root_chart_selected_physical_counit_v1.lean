module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_same_root_slice_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The same globally glued module map carries the designated slit vector
on every compatible local angle window. The contact factor is that of
this directional affine arrow. -/
def h4GluedSliceWindowSlitMarkComparisonV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    (FMod : ι → κ → OpModSec → OpModSec) : Prop :=
  (∀ q ∈ R.window, ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
    IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
    Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
    Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
    OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs) ∧
    OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt)) ∧
  ∀ q ∈ R.window, ∀ (Vs Vt : Set H3ModQ),
    IsOpen Vs → ∀ hVs : Vs ⊆ R.P.source ∩ Cs.V R.s,
    IsOpen Vt → ∀ hVt : Vt ⊆ R.window,
    Set.MapsTo R.P.angle Vt Vs → Set.MapsTo R.P.angleInv Vs Vt →
    ∀ (Us Ut : Set F1PhasePt)
      (Ls : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs))
      (Lt : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt))
      (Is It : F1ConeCoverIdx) (zs zt : F1QuadricPt),
      zs ∈ f1SkyConeSlitDom Is → zt ∈ f1SkyConeSlitDom It →
      let ps := h1RootOpMarkV1 Is zs
      let pt := h1RootOpMarkV1 It zt
      ps.1 = (R.P.angle q 0,R.P.angle q 1) → pt.1 = (q 0,q 1) →
      ∀ (hs : ps ∈ h1SymbolCone Vs) (ht : pt ∈ h1SymbolCone Vt),
      ∀ v : H1SymbolSection (h1SymbolCone Vs),
      let f := FMod R.P.i R.P.j
      let hs' : ps ∈ h1SymbolCone (Cs.V R.s) := ⟨(hVs hs.1).2,hs.2⟩
      let ht' : pt ∈ h1SymbolCone (Ct.V R.t) := ⟨R.in_target (hVt ht.1),ht.2⟩
      let source := h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
        0 (Set.mem_singleton _) (Cs.flat 0) Is zs hs' (Quot.mk _ ⟨Us,_,Ls,hs,v⟩)
      let νs := h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
      let νt := h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt
      let ks := O1.skyFrame 0 R.P.i ps.1
      let kt := O2.skyFrame (h.base 0) R.P.j pt.1
      let y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 ps.1) R.P.i
      ∃ hf : opModIsAnalytic 0 (h1SymbolCone Vt) (f v.val),
        let target := h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
          (h.base 0) (Set.mem_singleton _) (Ct.flat (h.base 0)) It zt ht'
          (Quot.mk _ ⟨Ut,_,Lt,ht,⟨f v.val,hf⟩⟩)
        target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt ∧
        (source = (ks * O1.coneFrame 0) * νs →
          target = (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) * νt)

/-- A single physical diagram over the specified original two objects,
their actual opposite fixed-mark affine arrows, and their retained slit
calibrations. The prescribed maps restrict through the same chosen
refinements as the two actual composed operator and module maps. -/
def h4FixedRootChartSelectedPhysicalCounitV1 {ι κ α β : Type} [Fintype α] [Fintype β]
    (Lam : ℂ) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt) : Prop :=
  let C := opToCalibratedAffine O1
  let D := opToCalibratedAffine O2
  ∃ (m₀ n₀ : ℕ) (ref₁ : Fin m₀ → ι) (ref₂ : Fin n₀ → κ)
    (U₁ : Fin m₀ → Set P9Pt) (U₂ : Fin n₀ → Set P9Pt)
    (R₁ : H4C2cChosenRefinement Lam O1 ref₁ U₁) (R₂ : H4C2cChosenRefinement Lam O2 ref₂ U₂),
    let CO₁ := opToCalibratedAffine R₁.object
    let CO₂ := opToCalibratedAffine R₂.object
    let h₀ := h4CompAffHom D (h4CompAffHom C R₁.fromHom h) R₂.toHom
    let g₀ := h4CompAffHom C (h4CompAffHom D R₂.fromHom g) R₁.toHom
    IsCalibratedAffineComparison CO₁ CO₂ h₀ ∧ IsCalibratedAffineComparison CO₂ CO₁ g₀ ∧
    h₀.base = h.base ∧ g₀.base = g.base ∧
    ∃ (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
      letI := fγ
      letI := fδ
      let keep₁ := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R₁.object.modDom 0 a
      let keep₂ := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R₂.object.modDom 0 a
      ∃ (A₁ : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R₁.object) (fun _ => (0 : MPt)) keep₁)
        (A₂ : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => R₂.object) (fun _ => (0 : MPt)) keep₂)
        (s₁ : γ → α) (s₂ : δ → β),
        (∀ a, Cs.index (s₁ a) = ref₁ (A₁.index a) ∧ A₁.V a ⊆ Cs.V (s₁ a)) ∧
        (∀ a, Ct.index (s₂ a) = ref₂ (A₂.index a) ∧ A₂.V a ⊆ Ct.V (s₂ a)) ∧
        (∀ a s q, (A₁.line a).frame.line (s,q) = (Cs.line (s₁ a)).frame.line (0,q) ∧
          (A₁.line a).frame.relativeSquare (s,q) = (Cs.line (s₁ a)).frame.relativeSquare (0,q)) ∧
        (∀ a s q, (A₂.line a).frame.line (s,q) = (Ct.line (s₂ a)).frame.line (0,q) ∧
          (A₂.line a).frame.relativeSquare (s,q) = (Ct.line (s₂ a)).frame.relativeSquare (0,q)) ∧
        (∀ a s, (A₁.line a).frame.baseFrame s = (Cs.line (s₁ a)).frame.baseFrame 0) ∧
        (∀ a s, (A₂.line a).frame.baseFrame s = (Ct.line (s₂ a)).frame.baseFrame 0) ∧
        A₁.flat = (fun _ => Cs.flat 0) ∧ A₂.flat = (fun _ => Ct.flat 0) ∧
        (∀ a s (hs : s ∈ A₁.X a) p (hp : p ∈ h1SymbolCone (A₁.V a)),
          ∃ (hs₀ : 0 ∈ Cs.X (s₁ a)) (hp₀ : p ∈ h1SymbolCone (Cs.V (s₁ a)))
            (e : H1RootGermV1 R₁.object 0 (A₁.index a) p ≃ H1RootGermV1 O1 (x_s 0) (Cs.index (s₁ a)) p),
            ∀ v, h1GermAngularReadV1 (A₁.line a) s hs p hp v =
              h1GermAngularReadV1 (Cs.line (s₁ a)) 0 hs₀ p hp₀ (e v)) ∧
        (∀ a s (hs : s ∈ A₂.X a) p (hp : p ∈ h1SymbolCone (A₂.V a)),
          ∃ (hs₀ : 0 ∈ Ct.X (s₂ a)) (hp₀ : p ∈ h1SymbolCone (Ct.V (s₂ a)))
            (e : H1RootGermV1 R₂.object 0 (A₂.index a) p ≃ H1RootGermV1 O2 (x_t 0) (Ct.index (s₂ a)) p),
            ∀ v, h1GermAngularReadV1 (A₂.line a) s hs p hp v =
              h1GermAngularReadV1 (Ct.line (s₂ a)) 0 hs₀ p hp₀ (e v)) ∧
          ∃ (m n : ℕ) (ref1 : Fin m → (Fin m₀)) (ref2 : Fin n → (Fin n₀))
            (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
            (R1 : H4C2cChosenRefinement Lam R₁.object ref1 U1) (R2 : H4C2cChosenRefinement Lam R₂.object ref2 U2)
            (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
            (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
            (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
            (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
            let CO₁' := opToCalibratedAffine R1.object
            let CO₂' := opToCalibratedAffine R2.object
            IsOpFiniteRefinementV2 R₁.object R1.object ref1 ∧ IsOpFiniteRefinementV2 R₂.object R2.object ref2 ∧
            h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi hTo 1 kTo ∧
            h4c2cIsQuantizedOperatorArrow R2.object R1.object rho E phi psi hFrom 1 kFrom ∧
            h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
            h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
            hTo.base = h₀.base ∧ hFrom.base = g₀.base ∧
            CalibratedAffinePhysicalArrowGermEq CO₁' CO₂' (hTo, 1)
              (h4CompAffHom CO₂ (h4CompAffHom CO₁ R1.fromHom h₀) R2.toHom, 1) ∧
            CalibratedAffinePhysicalArrowGermEq CO₂' CO₁' (hFrom, 1)
              (h4CompAffHom CO₁ (h4CompAffHom CO₂ R2.fromHom g₀) R1.toHom, 1) ∧
            CalibratedAffineComparisonGermEq CO₁' CO₁'
              (h4CompAffHom CO₂' hTo hFrom) (idCalibratedAffineHom CO₁') ∧
            CalibratedAffineComparisonGermEq CO₂' CO₂'
              (h4CompAffHom CO₁' hFrom hTo) (idCalibratedAffineHom CO₂') ∧
            ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
              (γ' δ' : Type) (fa : Fintype γ') (fb : Fintype δ'),
              letI := fa
              letI := fb
              let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
              let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
              ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
                (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
                (old1 : γ' → γ) (old2 : δ' → δ),
                let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
                  hTo0.symm ▸ N2
                let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
                  hFrom0.symm ▸ N1
                (∀ a, A₁.index (old1 a) = ref1 (N1.index a)) ∧
                (∀ a, A₂.index (old2 a) = ref2 (N2.index a)) ∧
                (∀ a s q, (N1.line a).frame.line (s,q) = (A₁.line (old1 a)).frame.line (0,q)) ∧
                (∀ a s q, (N2.line a).frame.line (s,q) = (A₂.line (old2 a)).frame.line (0,q)) ∧
                (∀ s, N1.flat s = A₁.flat 0) ∧ (∀ s, N2.flat s = A₂.flat 0) ∧
                h4SameOriginalRootSliceV1 A₁ N1 old1 ∧ h4SameOriginalRootSliceV1 A₂ N2 old2 ∧
                h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
                IsCalibratedAffineComparison CO₁' CO₂' hTo ∧ IsCalibratedAffineComparison CO₂' CO₁' hFrom ∧
                ∃ (hMTo : h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto)
                  (hMFrom : h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom),
                let F := Classical.choose (Classical.choose_spec hMTo)
                let H := Classical.choose (Classical.choose_spec hMFrom)
                (∀ P : H4RootedPhysicalSliceWindowV1 (h := hTo) (k := kTo) N1 Cto,
                  h4GluedSliceWindowSlitMarkComparisonV1 P F) ∧
                (∀ P : H4RootedPhysicalSliceWindowV1 (h := hFrom) (k := kFrom) N2 Cfrom,
                  h4GluedSliceWindowSlitMarkComparisonV1 P H) ∧
                ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p)) (outer : Fin p → Fin m) (mid : Fin p → Fin n),
                  IsOpFiniteRefinementV2 R1.object R outer ∧ IsOpFiniteRefinementV2 R2.object S mid ∧
                  IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
                  ∃ (W : Fin m → Set P9Pt) (Z : Fin n → Set P9Pt),
                    IsAtlasNbhd CO₁'.U CO₁'.O CO₁'.phi W {q | ∃ a b z, q = CO₁'.Q 0 a b z} ∧
                    IsAtlasNbhd CO₂'.U CO₂'.O CO₂'.phi Z {q | ∃ a b z, q = CO₂'.Q 0 a b z} ∧
                  ∃ (P Q : Fin m → Fin n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
                    (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
                    let eR := idCalibratedAffineHom (opToCalibratedAffine R)
                    let eS := idCalibratedAffineHom (opToCalibratedAffine S)
                    let KR := fun a b q => kFrom (mid b) (outer b) (kTo (outer a) (mid b) q)
                    let KS := fun a b q => kTo (outer b) (mid b) (kFrom (mid a) (outer b) q)
                    let MR := fun a b v => H (mid b) (outer b) (F (outer a) (mid b) v)
                    let MS := fun a b v => F (outer b) (mid b) (H (mid a) (outer b) v)
                    let cR : OpPhysicalComparison (Fin p) (Fin p) := ⟨eR,1,KR,TR,MR⟩
                    let cS : OpPhysicalComparison (Fin p) (Fin p) := ⟨eS,1,KS,TS,MS⟩
                    (∀ b c, h4IsRoundtripUnitOnV1
                      (h4RoundtripPhaseSideV1 R1.object R2.object hTo hFrom W b c ∩
                        opCompPhaseMap R2.object hFrom c b ⁻¹' h4RoundtripPhaseSideV1 R2.object R1.object hFrom hTo Z c b)
                      (kFrom c b ∘ kTo b c) (P b c) ∧
                      h4IsRoundtripUnitOnV1
                      (h4RoundtripPhaseSideV1 R2.object R1.object hFrom hTo Z c b ∩
                        opCompPhaseMap R1.object hTo b c ⁻¹' h4RoundtripPhaseSideV1 R1.object R2.object hTo hFrom W b c)
                      (kTo b c ∘ kFrom c b) (Q b c)) ∧
                    IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
                    IsOpPhysicalComparisonV2 S S rho E phi psi (h4IdOpComparison S 1) ∧
                    IsOpPhysicalComparisonV2 R R rho E phi psi cR ∧ IsOpPhysicalComparisonV2 S S rho E phi psi cS ∧
                    OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
                    OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
                    (∀ a b, UR a b = f1ZProd 0 0
                      (kFrom (mid b) (outer b) (f1ZProd 0 0 (f1ZAdjoint 0 (R2.object.COp (mid b) (mid b) (mid b)))
                        (f1ZAdjoint 0 (TTo (outer b) (outer a) (mid b) (mid b))))) (P (outer b) (mid b))) ∧
                    ∀ a b, US a b = f1ZProd 0 0
                      (kTo (outer b) (mid b) (f1ZProd 0 0 (f1ZAdjoint 0 (R1.object.COp (outer b) (outer b) (outer b)))
                        (f1ZAdjoint 0 (TFrom (mid b) (mid a) (outer b) (outer b))))) (Q (outer b) (mid b))

end ProjectiveTwistorEinsteinGerms.Cards

end
