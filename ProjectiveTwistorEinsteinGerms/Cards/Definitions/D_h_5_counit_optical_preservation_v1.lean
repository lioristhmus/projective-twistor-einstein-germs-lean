module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Compare the optical clocks on a common complex time with the contact
labels fixed on both sides. Membership and equality of the incidence
coordinates put the rays on the graph of the given comparison. The square
map for the inverse clock derivative has the actual contact multiplier. -/
def HasH5MatchedRayClockInCharts {ι κ : Type} (C : CalibratedAffineTuple ι)
    (D : CalibratedAffineTuple κ) (h : CalibratedAffineHom ι κ) : Prop :=
  ∀ (i : ι) (j : κ) (y : P9Pt) (s₀ : ℂ)
    (x : ℂ → MPt) (a b A B : Bool) (q Q : ℂ → ℂ × ℂ),
    y ∈ h.Vsrc i → AtlasInChart D.O (h.f (i,y)) j →
    ContinuousAt x s₀ → x s₀ = 0 →
    (∀ᶠ s in 𝓝 s₀, AtlasSame C.O C.phi (C.Q (x s) a b (q s)) (i,y) ∧
      AtlasSame D.O D.phi (D.Q (h.base (x s)) A B (Q s))
        (j,atlasCoord D.phi (h.f (i,y)) j)) →
    let u := h.unit i j y
    let τ₁ := fun s => C.tau (x s) a b (q s) i
    let τ₂ := fun s => D.tau (h.base (x s)) A B (Q s) j
    u ≠ 0 ∧
    (τ₂ =ᶠ[𝓝 s₀] fun s => u⁻¹ * τ₁ s + h.shift i j y) ∧
    ((fun s => deriv τ₂ s) =ᶠ[𝓝 s₀] fun s => u⁻¹ * deriv τ₁ s) ∧
    ((fun s => (deriv τ₂ s)⁻¹) =ᶠ[𝓝 s₀] fun s => u * (deriv τ₁ s)⁻¹) ∧
    ∀ (β₁ β₂ : ℂ) (σ₁ σ₂ : ℂ → ℂ),
      β₂ ≠ 0 → ContinuousAt σ₁ s₀ → ContinuousAt σ₂ s₀ →
      σ₁ s₀ ≠ 0 → σ₂ s₀ ≠ 0 →
      (∀ᶠ s in 𝓝 s₀, β₁ * σ₁ s ^ 2 = (deriv τ₁ s)⁻¹ ∧
        β₂ * σ₂ s ^ 2 = (deriv τ₂ s)⁻¹) →
      let m := fun s => σ₂ s / σ₁ s
      (∀ᶠ s in 𝓝 s₀, m s ≠ 0 ∧ m s * σ₁ s = σ₂ s ∧ β₂ * m s ^ 2 = u * β₁) ∧
      ∀ m' : ℂ → ℂ, ContinuousAt m' s₀ → m' s₀ = m s₀ →
        (∀ᶠ s in 𝓝 s₀, β₂ * m' s ^ 2 = u * β₁) → m' =ᶠ[𝓝 s₀] m


/-- Along a short ray of the source, the actual affine comparison supplies a
target angular lift in the chosen chart through the prescribed central angle.
The local inverse of the compact lift gives its analyticity when the source
clock is analytic. -/
def HasH5MatchedRayClock {ι κ : Type} (C : CalibratedAffineTuple ι)
    (D : CalibratedAffineTuple κ) (h : CalibratedAffineHom ι κ) : Prop :=
  HasH5MatchedRayClockInCharts C D h ∧
  ∀ (i : ι) (j : κ) (y : P9Pt) (s₀ : ℂ)
    (x : ℂ → MPt) (a b A B : Bool) (q : ℂ → ℂ × ℂ) (Q₀ : ℂ × ℂ),
    y ∈ h.Vsrc i → AtlasInChart D.O (h.f (i,y)) j →
    ContinuousAt x s₀ → x s₀ = 0 →
    (∀ᶠ s in 𝓝 s₀, AtlasSame C.O C.phi (C.Q (x s) a b (q s)) (i,y)) →
    let Y := atlasCoord D.phi (h.f (i,y)) j
    AtlasSame D.O D.phi (D.Q 0 A B Q₀) (j,Y) →
    ∃ Q : ℂ → ℂ × ℂ, Q s₀ = Q₀ ∧ ContinuousAt Q s₀ ∧
      (∀ᶠ s in 𝓝 s₀, AtlasSame D.O D.phi (D.Q (h.base (x s)) A B (Q s)) (j,Y)) ∧
      (AnalyticAt ℂ (fun s => C.tau (x s) a b (q s) i) s₀ →
        AnalyticAt ℂ (fun s => (Q s).1) s₀ ∧ AnalyticAt ℂ (fun s => (Q s).2) s₀)

/-- Apply the fixed-mark rooted lifts to the actual affine comparison and its
inverse. The optical clocks are compared by the same restricted affine maps
which carry the operator units and rooted module maps. -/
def HasH5RootedCounitLifts {ι κ : Type} (Lam : ℂ)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι) : Prop :=
  ∀ (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point),
    0 < rho → psi 0 = 0 → phi 0 = 0 → E 0 = 1 →
    HasFDerivAt phi (ContinuousLinearMap.id ℂ Point) 0 →
    ∀ (α β : Type) [Fintype α] [Fintype β],
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    ∀ {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) id rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) id rt),
    h4RootAtlasStandardAtV1 Cs 0 → h4RootAtlasStandardAtV1 Ct 0 →
    (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
    (∀ j (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O2.modDom 0 j → rt 0 j ![q.1,q.2]) →
    Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
    Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 →
    ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → κ)
      (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
      (R1 : H4C2cChosenRefinement Lam O1 ref1 U1) (R2 : H4C2cChosenRefinement Lam O2 ref2 U2)
      (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
      (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
      (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
      (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
      let C' := opToCalibratedAffine R1.object
      let D' := opToCalibratedAffine R2.object
      IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
      h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi hTo 1 kTo ∧
      h4c2cIsQuantizedOperatorArrow R2.object R1.object rho E phi psi hFrom 1 kFrom ∧
      h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
      h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
      hTo.base = h.base ∧ hFrom.base = g.base ∧
      CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
        (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
      CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
        (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
      CalibratedAffineComparisonGermEq C' C'
        (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
      CalibratedAffineComparisonGermEq D' D'
        (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
      HasH5MatchedRayClock C' D' hTo ∧ HasH5MatchedRayClock D' C' hFrom ∧
      ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
        (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
        letI := fa
        letI := fb
        let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
        let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
        ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
          (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
          (old1 : α' → α) (old2 : β' → β),
          let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
            hTo0.symm ▸ N2
          let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
            hFrom0.symm ▸ N1
          (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
          (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
          (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
          (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
          (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
          h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto ∧
          h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom

end ProjectiveTwistorEinsteinGerms.Cards
end
