module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_optical_mark_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- On an open parameter chart the fixed-frame square identification is the inverse
of the square of the marked unit. -/
private theorem opticalBeta {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (h : IsOpBoundedFamilyV3 a Tin D O) (hOpen : IsOpen a.base) :
    AnalyticOnNhd ℂ (fun z : GenerationParam k × ℂ => (O z.1 z.2).beta0)
      (a.base ×ˢ Metric.ball (0 : ℂ) Tin) := by
  let e : GenerationParam k × ℂ → ℂ := fun z => (O z.1 z.2).e0
  have hCal : ∀ z ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      e z ≠ 0 ∧ (O z.1 z.2).beta0 * e z ^ 2 = 1 := by
    intro z hz
    have hV2 : IsOpBoundedFamilyV2 a Tin D O := h.1
    have hO := hV2.2.1 z.1 hz.1 z.2 hz.2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAff, _, _⟩ := hO
    obtain ⟨_, _, _, _, _, he, _, hSquare, _, _, _⟩ := hAff
    exact ⟨he, hSquare⟩
  have hInv : AnalyticOnNhd ℂ (fun z => (e z ^ 2)⁻¹)
      (a.base ×ˢ Metric.ball (0 : ℂ) Tin) :=
    (h.2.pow 2).inv (fun z hz => pow_ne_zero 2 (hCal z hz).1)
  refine AnalyticOnNhd.congr (hOpen.prod Metric.isOpen_ball) hInv ?_
  intro z hz
  calc
    (e z ^ 2)⁻¹ = (O z.1 z.2).beta0 * e z ^ 2 * (e z ^ 2)⁻¹ := by
      rw [(hCal z hz).2, one_mul]
    _ = (O z.1 z.2).beta0 := mul_inv_cancel_right₀ (pow_ne_zero 2 (hCal z hz).1) _

/-- If the new density frame is the old frame multiplied by the holomorphic unit `u`,
the same marked vector has coefficient `e / u` in the new frame. -/
private theorem analyticOpticalMark_iff_of_frameChange {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P] {s : Set P} (hs : IsOpen s)
    {e e' u : P → ℂ} (hu : AnalyticOnNhd ℂ u s) (hu0 : ∀ z ∈ s, u z ≠ 0)
    (hchange : EqOn e' (fun z => e z / u z) s) :
    AnalyticOnNhd ℂ e s ↔ AnalyticOnNhd ℂ e' s := by
  constructor
  · intro he
    exact AnalyticOnNhd.congr hs (he.div hu hu0) hchange.symm
  · intro he'
    refine AnalyticOnNhd.congr hs (he'.mul hu) ?_
    intro z hz
    change e' z * u z = e z
    rw [hchange hz, div_mul_cancel₀ _ (hu0 z hz)]

/-- Transport a holomorphic central mark through a construction retaining its actual
coefficient in the same frame over the common open parameter parent. -/
private theorem ofOpticalMarkEq {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {e : GenerationParam k × ℂ → ℂ}
    (hV2 : IsOpBoundedFamilyV2 a Tin D O) (hOpen : IsOpen a.base)
    (hMark : AnalyticOnNhd ℂ e (a.base ×ˢ Metric.ball (0 : ℂ) Tin))
    (hSame : EqOn e (fun z => (O z.1 z.2).e0) (a.base ×ˢ Metric.ball (0 : ℂ) Tin)) :
    IsOpBoundedFamilyV3 a Tin D O :=
  ⟨hV2, AnalyticOnNhd.congr (hOpen.prod Metric.isOpen_ball) hMark hSame⟩

/-- Quantization in the retained physical density frame can use the central value one
supplied by the ray-to-affine construction of Proposition 5.7. -/
private theorem ofUnitOpticalMark {k : ℕ} {ι V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (hV2 : IsOpBoundedFamilyV2 a Tin D O) (hOpen : IsOpen a.base)
    (hOne : ∀ z ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin, (O z.1 z.2).e0 = 1) :
    IsOpBoundedFamilyV3 a Tin D O :=
  ofOpticalMarkEq (e := fun _ => 1) hV2 hOpen analyticOnNhd_const
    (fun _ hz => (hOne _ hz).symm)

/-- The actual operator refinement retains the optical marking and square identification. -/
private theorem finiteRefinementOpticalMarkEq {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (h : IsOpFiniteRefinementV2 O O' ref) : O'.e0 = O.e0 ∧ O'.beta0 = O.beta0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, hb, _, _⟩ := h
  exact ⟨he, hb⟩

/-- An operator refinement on the same parameter chart transports the same holomorphic
central mark to its new chart index and conditioned diagram. -/
private theorem ofFiniteRefinement {k : ℕ} {ι κ V E U C V' E' U' C' : Type}
    [Fintype κ] [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C']
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    {D' : ConditionedDiagramData k V' E' U' C'}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple κ}
    (h : IsOpBoundedFamilyV3 a Tin D O) (hOpen : IsOpen a.base)
    (hV2' : IsOpBoundedFamilyV2 a Tin D' O')
    (hRef : ∀ z ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      ∃ ref, IsOpFiniteRefinementV2 (O z.1 z.2) (O' z.1 z.2) ref) :
    IsOpBoundedFamilyV3 a Tin D' O' := by
  refine ofOpticalMarkEq hV2' hOpen h.2 ?_
  intro z hz
  obtain ⟨ref, hr⟩ := hRef z hz
  exact (finiteRefinementOpticalMarkEq hr).1.symm

/-- Comparing the center in normalized squared-density coordinates transports the
marked vector by `eTarget / eSource`. The reverse multiplier is its inverse. -/
private theorem calibratedOpticalMarkMultiplier {eSource eTarget betaSource betaTarget : ℂ}
    (hs : eSource ≠ 0) (ht : eTarget ≠ 0)
    (hsq : betaSource * eSource ^ 2 = 1) (htq : betaTarget * eTarget ^ 2 = 1) :
    let m := eTarget / eSource
    m * eSource = eTarget ∧ betaTarget * m ^ 2 = betaSource ∧ (eSource / eTarget) * m = 1 := by
  dsimp only
  refine ⟨div_mul_cancel₀ _ hs, ?_, ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hs)
    calc
      (betaTarget * (eTarget / eSource) ^ 2) * eSource ^ 2 =
          betaTarget * ((eTarget / eSource) * eSource) ^ 2 := by rw [mul_pow, mul_assoc]
      _ = betaSource * eSource ^ 2 := by rw [div_mul_cancel₀ _ hs, htq, hsq]
  · rw [div_mul_div_comm, mul_comm eTarget eSource, div_self (mul_ne_zero hs ht)]

theorem S_h_1_optical_mark_transport_v1_v1 : T_h_1_optical_mark_transport_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k ι V E U C _ _ _ _ a Tin D O h
    exact ⟨h.1, h.2, opticalBeta h⟩
  · intro P _ _ s e e' u hs hu hu0 hchange
    exact analyticOpticalMark_iff_of_frameChange hs hu hu0 hchange
  · intro k ι V E U C _ _ _ _ a Tin D O hV2 hOpen
    exact ⟨fun e hMark hSame => ofOpticalMarkEq (e := e) hV2 hOpen hMark hSame,
      ofUnitOpticalMark hV2 hOpen⟩
  · intro ι κ _ O O' ref h
    exact finiteRefinementOpticalMarkEq h
  · intro k ι κ V E U C V' E' U' C' _ _ _ _ _ _ _ _ _ a Tin D D' O O' h hOpen hV2' hRef
    exact ofFiniteRefinement h hOpen hV2' hRef
  · intro eSource eTarget betaSource betaTarget hs ht hsq htq
    exact calibratedOpticalMarkMultiplier hs ht hsq htq

end ProjectiveTwistorEinsteinGerms.Cards
