module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_real_chart_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- The comparison uses the given representatives. On the full intersection of
the two parameter windows, the same units act on the algebra and module and
enter the square equation with the indicated conjugate units. The fixed conic
windows contain every active pair of cores on the closed unit bidisk. -/
def IsH4FineRealEdgeV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (G₁ G₂ : Set (H1PassiveParameterV1 k)) {n₁ n₂ : ℕ}
    (A A' : H4FineRealChartV1 (k := k) (ι := ι) n₁)
    (B B' : H4FineRealChartV1 (k := k) (ι := ι) n₂)
    (W W' : Fin n₁ → Fin n₂ → Set F1PhasePt)
    (P P' : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym) : Prop :=
  IsRootedOpRealFamilyOverlapGluingV1 O G₁ G₂ n₁ n₂
    A.ref A'.ref B.ref B'.ref A.chartSwap A'.chartSwap B.chartSwap B'.chartSwap
    A.R A'.R B.R B'.R A.J_aff A'.J_aff B.J_aff B'.J_aff
    A.JOp B.JOp A.ZOp B.ZOp A.jMod B.jMod W W' P P' ∧
  ∀ p ∈ G₁ ∩ G₂, ∀ (a b : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
    ∀ (j₁ : Fin n₁) (j₂ : Fin n₂), A.InCore p j₁ a b z → B.InCore p j₂ a b z →
      AtlasInChart (A.R p).OY ((A.R p).Q 0 a b z) j₁ ∧
      AtlasInChart (B.R p).OY ((B.R p).Q 0 a b z) j₂ ∧
      ∀ t : ℂ, t ≠ 0 →
        f1ContactToPhase (atlasCoord (A.R p).phiY ((A.R p).Q 0 a b z) j₁) t ∈
          W (A'.chartSwap j₁) (B'.chartSwap j₂)

/-- For the very same three comparisons, the intersection with both old
triple domains and the transported middle window covers the entire central
sky at every nonzero phase. Both old associators appear in the equation
on that domain, for every triple of chart indices. -/
def IsH4FineRealTripleV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (p : H1PassiveParameterV1 k) {n₁ n₂ n₃ : ℕ}
    (A A' : H4FineRealChartV1 (k := k) (ι := ι) n₁)
    (B B' : H4FineRealChartV1 (k := k) (ι := ι) n₂)
    (C C' : H4FineRealChartV1 (k := k) (ι := ι) n₃)
    (W₁₂ : Fin n₁ → Fin n₂ → Set F1PhasePt)
    (W₂₃ : Fin n₂ → Fin n₃ → Set F1PhasePt)
    (W₁₃ : Fin n₁ → Fin n₃ → Set F1PhasePt)
    (P₁₂ : H1PassiveParameterV1 k → Fin n₁ → Fin n₂ → F1ZSym)
    (P₂₃ : H1PassiveParameterV1 k → Fin n₂ → Fin n₃ → F1ZSym)
    (P₁₃ : H1PassiveParameterV1 k → Fin n₁ → Fin n₃ → F1ZSym) : Prop :=
  let pbar := h4ConjParamV1 p
  let Op := O p.1 p.2
  let Ob := h4ConjParamOpV1 O p
  let W3 := fun (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃) =>
    let b₁ := A.ref (A.chartSwap i₁)
    let b₂ := B.ref (B.chartSwap i₂)
    let b₃ := C.ref (C.chartSwap i₃)
    {q : F1PhasePt |
      q ∈ W₁₂ i₁ i₂ ∩ W₁₃ i₁ i₃ ∩ Op.O3Op b₁ b₂ b₃ ∧
      f1ContactSymplect (Op.phiY b₁ b₂) (Op.cY b₁ b₂) q ∈ W₂₃ i₂ i₃ ∧
      opCompPhaseMap (conjOpTuple (A'.R pbar)) (conjCalibratedAffineHom (A'.J_aff pbar))
        i₁ (A.chartSwap i₁) q ∈ Ob.O3Op (A'.ref i₁) (B'.ref i₂) (C'.ref i₃)}
  (∀ (a b : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    ∃ (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃),
      AtlasInChart (A.R p).OY ((A.R p).Q 0 a b z) (A.chartSwap i₁) ∧
      AtlasInChart (B.R p).OY ((B.R p).Q 0 a b z) (B.chartSwap i₂) ∧
      AtlasInChart (C.R p).OY ((C.R p).Q 0 a b z) (C.chartSwap i₃) ∧
      f1ContactToPhase (atlasCoord (A.R p).phiY ((A.R p).Q 0 a b z) (A.chartSwap i₁)) t ∈
        W3 i₁ i₂ i₃) ∧
  ∀ (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃),
    let b₁ := A.ref (A.chartSwap i₁)
    let b₂ := B.ref (B.chartSwap i₂)
    let b₃ := C.ref (C.chartSwap i₃)
    f1ZEqOn (W3 i₁ i₂ i₃)
      (f1ZProd 0 0 (f1ZProd 0 0 (P₁₂ p i₁ i₂) (Op.phiOp b₁ b₂ (P₂₃ p i₂ i₃)))
        (Op.COp b₁ b₂ b₃))
      (f1ZProd 0 0 (A.JOp p i₁ (Ob.COp (A'.ref i₁) (B'.ref i₂) (C'.ref i₃)))
        (P₁₃ p i₁ i₃))

/-- Any finite list of independent paired fine covers of K for one cone
flat has a common finite open refinement. The parameter parent maps commute
with conjugation and every chart meeting the real locus is fixed. Windows
and units are indexed once for all ordered pairs of refined patches and
choices, including repeated choices. Their conjugates use the swapped
indices, so at real parameters the partner is literally the same window
and unit. No agreement of the original centers or mixed parents is assumed. -/
def IsH4FineRealDescentV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (K Ω₀ : Set (H1PassiveParameterV1 k)) (ε : ℝ) : Prop :=
  ∀ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    {r : ℕ} (M n : Fin r → ℕ)
    (Ω : ∀ e, Fin (M e) → Set (H1PassiveParameterV1 k))
    (swap : ∀ e, Fin (M e) → Fin (M e))
    (A : ∀ e, Fin (M e) → H4FineRealChartV1 (k := k) (ι := ι) (n e)),
    (∀ e, K ⊆ ⋃ m, Ω e m) →
    (∀ e m, swap e (swap e m) = m ∧ Ω e (swap e m) = h4ConjParamV1 ⁻¹' Ω e m ∧
      (∀ p ∈ Ω e m, h4ConjParamV1 p = p → swap e m = m) ∧
      IsH4FineRealSideV1 F f₁ K Ω₀ ε (Ω e m) (A e m) (A e (swap e m))) →
    ∃ (N : ℕ) (s : Fin N → Fin N) (G : Fin N → Set (H1PassiveParameterV1 k))
      (parent : Fin N → ∀ e, Fin (M e))
      (W : Fin N → Fin N → ∀ e d, Fin (n e) → Fin (n d) → Set F1PhasePt)
      (P : Fin N → Fin N → ∀ e d, H1PassiveParameterV1 k → Fin (n e) → Fin (n d) → F1ZSym),
      let R := fun i e => A e (parent i e)
      K ⊆ ⋃ i, G i ∧
      (∀ i, IsOpen (G i) ∧ s (s i) = i ∧ G (s i) = h4ConjParamV1 ⁻¹' G i ∧
        (∀ p ∈ G i, h4ConjParamV1 p = p → s i = i) ∧
        ∀ e, G i ⊆ Ω e (parent i e) ∧ parent (s i) e = swap e (parent i e)) ∧
      (∀ i j e d, IsH4FineRealEdgeV1 O (G i) (G j)
        (R i e) (R (s i) e) (R j d) (R (s j) d)
        (W i j e d) (W (s i) (s j) e d) (P i j e d) (P (s i) (s j) e d)) ∧
      ∀ i j l e d f, ∀ p ∈ G i ∩ G j ∩ G l,
        IsH4FineRealTripleV1 O p (R i e) (R (s i) e) (R j d) (R (s j) d) (R l f) (R (s l) f)
          (W i j e d) (W j l d f) (W i l e f) (P i j e d) (P j l d f) (P i l e f)

end ProjectiveTwistorEinsteinGerms.Cards

end
