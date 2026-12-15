module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- One finite family of rooted operator charts, with the parameter center
and closed sky cores used when the charts were chosen. The identical chart
data are used for the single-side conditions and for comparisons. -/
structure H4FineRealChartV1 {k : ℕ} {ι : Type} (n : ℕ) where
  center : H1PassiveParameterV1 k
  ref : Fin n → ι
  chartSwap : Fin n → Fin n
  R : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n)
  h_to : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n)
  h_from : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι
  J_aff_orig : H1PassiveParameterV1 k → CalibratedAffineHom ι ι
  J_aff : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n)
  U_tgt : Fin n → Set F1PhasePt
  U_sq : Fin n → Set F1PhasePt
  U_ov : Fin n → Fin n → Set F1PhasePt
  JOp : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym
  TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym
  ZOp : H1PassiveParameterV1 k → Fin n → F1ZSym
  jMod : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n)
  V_mod : Fin n → Set H3ModQ
  V_mid : Fin n → Set H3ModQ
  V_sq : Fin n → Set H3ModQ
  q0 : Fin n → ℂ × ℂ
  rZ : ℝ
  rTh : ℝ
  ρ_base : ℝ
  phi_st : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt
  straight : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym
  iso : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  isoInv : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  τ_J : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec
  InCore : H1PassiveParameterV1 k → Fin n → Bool → Bool → ℂ × ℂ → Prop

/-- Data on one side of a paired refinement. The old center belongs to K
and the moving coordinates on each core stay within ε of the original
labelled central sky, also after transport to the conjugate chart. No
comparison to a second refinement is part of this condition. -/
def IsH4FineRealSideV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (K Ω₀ : Set (H1PassiveParameterV1 k)) (ε : ℝ) (Ω_s : Set (H1PassiveParameterV1 k))
    {n : ℕ} (C C' : H4FineRealChartV1 (k := k) (ι := ι) n) : Prop :=
  C.center ∈ K ∧ Ω_s ⊆ Ω₀ ∧ (∀ p ∈ Ω_s, dist p C.center < ε) ∧
  IsRootedOpRealFamilyChartV1 F f₁ Ω_s C.ρ_base n C.ref C'.ref
      C.chartSwap C'.chartSwap C.R C'.R C.h_to C'.h_to C.h_from
      C.J_aff_orig C'.J_aff_orig C.J_aff C'.J_aff C.U_tgt C'.U_tgt C.U_sq C'.U_sq C.U_ov
      C.JOp C'.JOp C.TOp C.ZOp C'.ZOp C.jMod C'.jMod C.comp
      C.V_mod C'.V_mod C.V_mid C'.V_mid C.V_sq C.q0 C.rZ C.rTh
      C.phi_st C.straight C.iso C.isoInv C'.isoInv C.τ_J C'.τ_J ∧
  (∀ p ∈ Ω_s, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
    AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (C.ref j, y) →
    y ∈ (C.R p).UY j → AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1' ab2' z') j) ∧
  (∀ (j : Fin n) (ab1 ab2 : Bool),
    IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_s ∧ ¬ C.InCore x.1 j ab1 ab2 x.2}) ∧
  (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
    ∃ j : Fin n, C.InCore p j ab1 ab2 z) ∧
  (∀ p ∈ Ω_s, ∀ (j : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ), C.InCore p j ab1 ab2 z →
    let i := C'.chartSwap j
    let q₁ := f1ContactToPhase (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j) 1
    let qbar₁ := opCompPhaseMap (conjOpTuple (C'.R (h4ConjParamV1 p)))
      (conjCalibratedAffineHom (C'.J_aff (h4ConjParamV1 p))) i j q₁
    AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1 ab2 z) j ∧
    q₁ ∈ C.U_sq j ∧
    qbar₁ ∈ f1ConjPhaseSet (C'.U_sq i ∩ C'.U_tgt j) ∧
    (∃ v₁ : H3ModQ, ((C.center, (0 : MPt)), v₁) ∈ F.base.labelledCore (C.ref j) ∧
      dist (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j)
        (atlasCoord (O C.center.1 C.center.2).phiY
          ((O C.center.1 C.center.2).Q 0 ((O C.center.1 C.center.2).modPatch (C.ref j)).1
            ((O C.center.1 C.center.2).modPatch (C.ref j)).2 (v₁ 0, v₁ 1)) (C.ref j)) < ε) ∧
    (∃ v₂ : H3ModQ, ((C'.center, (0 : MPt)), v₂) ∈ F.base.labelledCore (C'.ref i) ∧
      dist (conjVec (f1PhaseToContact qbar₁))
        (atlasCoord (O C'.center.1 C'.center.2).phiY
          ((O C'.center.1 C'.center.2).Q 0 ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).1
            ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).2 (v₂ 0, v₂ 1)) (C'.ref i)) < ε))

/-- A comparison on an open parameter neighborhood and its conjugate.
The two chart sizes are independent. The overlap predicate includes the
unique normalized unit, its module equation on the indicated domains,
and the square equation on conic neighborhoods covering the entire sky.
Every pair of active closed cores is covered by the comparison itself. -/
def HasH4RealComparisonNearV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)) {n₁ n₂ : ℕ}
    (A A' : H4FineRealChartV1 (k := k) (ι := ι) n₁)
    (B B' : H4FineRealChartV1 (k := k) (ι := ι) n₂)
    (p₀ : H1PassiveParameterV1 k) : Prop :=
  ∃ (G : Set (H1PassiveParameterV1 k))
    (W W' : Fin n₁ → Fin n₂ → Set F1PhasePt)
    (P P' : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym),
    let G' := h4ConjParamV1 ⁻¹' G
    IsOpen G ∧ p₀ ∈ G ∧ G ⊆ Ω₁ ∩ Ω₂ ∧
    (h4ConjParamV1 p₀ = p₀ → ∀ p ∈ G, h4ConjParamV1 p ∈ G) ∧
    (h4ConjParamV1 p₀ = p₀ → A' = A → B' = B → W' = W ∧ P' = P) ∧
    IsRootedOpRealFamilyOverlapGluingV1 O G G n₁ n₂
      A.ref A'.ref B.ref B'.ref A.chartSwap A'.chartSwap B.chartSwap B'.chartSwap
      A.R A'.R B.R B'.R A.J_aff A'.J_aff B.J_aff B'.J_aff
      A.JOp B.JOp A.ZOp B.ZOp A.jMod B.jMod W W' P P' ∧
    IsRootedOpRealFamilyOverlapGluingV1 O G' G' n₁ n₂
      A'.ref A.ref B'.ref B.ref A'.chartSwap A.chartSwap B'.chartSwap B.chartSwap
      A'.R A.R B'.R B.R A'.J_aff A.J_aff B'.J_aff B.J_aff
      A'.JOp B'.JOp A'.ZOp B'.ZOp A'.jMod B'.jMod W' W P' P ∧
    (∀ p ∈ G, ∀ (a b : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
      ∀ (j₁ : Fin n₁) (j₂ : Fin n₂), A.InCore p j₁ a b z → B.InCore p j₂ a b z →
        AtlasInChart (A.R p).OY ((A.R p).Q 0 a b z) j₁ ∧
        AtlasInChart (B.R p).OY ((B.R p).Q 0 a b z) j₂ ∧
        ∀ t : ℂ, t ≠ 0 →
          f1ContactToPhase (atlasCoord (A.R p).phiY ((A.R p).Q 0 a b z) j₁) t ∈
            W (A'.chartSwap j₁) (B'.chartSwap j₂)) ∧
    (∀ p ∈ G', ∀ (a b : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
      ∀ (i₁ : Fin n₁) (i₂ : Fin n₂), A'.InCore p i₁ a b z → B'.InCore p i₂ a b z →
        AtlasInChart (A'.R p).OY ((A'.R p).Q 0 a b z) i₁ ∧
        AtlasInChart (B'.R p).OY ((B'.R p).Q 0 a b z) i₂ ∧
        ∀ t : ℂ, t ≠ 0 →
          f1ContactToPhase (atlasCoord (A'.R p).phiY ((A'.R p).Q 0 a b z) i₁) t ∈
            W' (A.chartSwap i₁) (B.chartSwap i₂))

end ProjectiveTwistorEinsteinGerms.Cards

end
