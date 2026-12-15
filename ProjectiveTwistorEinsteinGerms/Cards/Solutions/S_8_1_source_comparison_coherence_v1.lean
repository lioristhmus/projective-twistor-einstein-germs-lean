module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_source_comparison_coherence
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_8_1_source_comparison_coherence_v1.affineComp
    (A B : P81SourceComparison) (p : P81AffineChart) :
    (A.comp B).affine p = B.affine (A.affine p) := by
  apply Prod.ext
  · rfl
  · change (B.unit (A.ray p.1) * A.unit p.1)⁻¹ * p.2 +
        ((B.unit (A.ray p.1))⁻¹ * A.shift p.1 + B.shift (A.ray p.1)) =
      (B.unit (A.ray p.1))⁻¹ * ((A.unit p.1)⁻¹ * p.2 + A.shift p.1) + B.shift (A.ray p.1)
    rw [mul_inv_rev]
    ring

theorem S_8_1_source_comparison_coherence_v1.affineLeftInv
    (A : P81SourceComparison) (h0 : ∀ z ∈ A.ray.source, A.unit z ≠ 0) :
    Set.EqOn (A.inverse.affine ∘ A.affine) id A.affineSource := by
  intro p hp
  have hz := A.ray.left_inv hp.1
  apply Prod.ext
  · exact hz
  · change ((A.unit (A.ray.symm (A.ray p.1)))⁻¹)⁻¹ *
        ((A.unit p.1)⁻¹ * p.2 + A.shift p.1) +
        -(A.unit (A.ray.symm (A.ray p.1)) * A.shift (A.ray.symm (A.ray p.1))) = p.2
    rw [hz, inv_inv, mul_add, ← mul_assoc, mul_inv_cancel₀ (h0 _ hp.1), one_mul]
    simp

theorem S_8_1_source_comparison_coherence_v1.affineRightInv
    (A : P81SourceComparison) (h0 : ∀ z ∈ A.ray.source, A.unit z ≠ 0) :
    Set.EqOn (A.affine ∘ A.inverse.affine) id A.inverse.affineSource := by
  intro p hp
  have hz := A.ray.right_inv hp.1
  apply Prod.ext
  · exact hz
  · change (A.unit (A.ray.symm p.1))⁻¹ *
        (((A.unit (A.ray.symm p.1))⁻¹)⁻¹ * p.2 +
          -(A.unit (A.ray.symm p.1) * A.shift (A.ray.symm p.1))) +
        A.shift (A.ray.symm p.1) = p.2
    rw [inv_inv, ← sub_eq_add_neg, mul_sub, ← mul_assoc, inv_mul_cancel₀ (h0 _ (A.ray.map_target hp.1)), one_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (h0 _ (A.ray.map_target hp.1)), one_mul]
    exact sub_add_cancel _ _

theorem S_8_1_source_comparison_coherence_v1.incidence
    {X : Type} [TopologicalSpace X] (f₁₂ f₂₃ : OpenPartialHomeomorph X X)
    (A B : P81SourceComparison) (j₁ j₂ j₃ : OpenPartialHomeomorph X P81AffineChart)
    (h₁₂ : A.OnIncidence j₁ j₂ f₁₂) (h₂₃ : B.OnIncidence j₂ j₃ f₂₃) :
    let C := A.comp B
    let f₁₃ := p81ChartComp f₁₂ f₂₃
    C.OnIncidence j₁ j₃ f₁₃ ∧
    ∀ x ∈ f₁₃.source,
      C.shift (j₁ x).1 = (j₃ (f₁₃ x)).2 - (C.unit (j₁ x).1)⁻¹ * (j₁ x).2 := by
  have hReadout : (A.comp B).OnIncidence j₁ j₃ (p81ChartComp f₁₂ f₂₃) := by
    refine ⟨fun _ hx => h₁₂.1 hx.1, fun _ hx => h₂₃.2.1 hx.2, ?_, ?_⟩
    · intro x hx
      have h₁ : A.affine (j₁ x) = j₂ (f₁₂ x) := h₁₂.2.2.2 hx.1
      have hNear : A.ray (j₁ x).1 ∈ B.ray.source := by
        rw [show A.ray (j₁ x).1 = (j₂ (f₁₂ x)).1 from congrArg Prod.fst h₁]
        exact (h₂₃.2.2.1 hx.2).1
      exact ⟨⟨(h₁₂.2.2.1 hx.1).1, hNear⟩, Set.mem_univ _⟩
    · intro x hx
      change (A.comp B).affine (j₁ x) = j₃ (f₂₃ (f₁₂ x))
      rw [S_8_1_source_comparison_coherence_v1.affineComp]
      exact congrArg B.affine (h₁₂.2.2.2 hx.1) |>.trans (h₂₃.2.2.2 hx.2)
  refine ⟨hReadout, ?_⟩
  intro x hx
  have heq := congrArg Prod.snd (hReadout.2.2.2 hx)
  change ((A.comp B).unit (j₁ x).1)⁻¹ * (j₁ x).2 + (A.comp B).shift (j₁ x).1 =
    (j₃ (p81ChartComp f₁₂ f₂₃ x)).2 at heq
  rw [← heq, add_sub_cancel_left]

theorem S_8_1_source_comparison_coherence_v1.affineMapsTo
    (A : P81SourceComparison) : Set.MapsTo A.affine A.affineSource A.inverse.affineSource :=
  fun _ hp => ⟨A.ray.map_source hp.1, Set.mem_univ _⟩

theorem S_8_1_source_comparison_coherence_v1.affineInvMapsTo
    (A : P81SourceComparison) : Set.MapsTo A.inverse.affine A.inverse.affineSource A.affineSource :=
  fun _ hp => ⟨A.ray.map_target hp.1, Set.mem_univ _⟩

theorem S_8_1_source_comparison_coherence_v1.invIncidence
    {X : Type} [TopologicalSpace X] (f : OpenPartialHomeomorph X X)
    (A : P81SourceComparison) (α β : P81ContactForm) (j₁ j₂ : OpenPartialHomeomorph X P81AffineChart)
    (hA : A.IsContactAffine α β) (hI : A.OnIncidence j₁ j₂ f) :
    A.inverse.OnIncidence j₂ j₁ f.symm := by
  refine ⟨?_, fun _ hy => hI.1 (f.map_target hy), ?_, ?_⟩
  · intro y hy
    have hJ := hI.2.1 (f.map_target hy)
    rwa [f.right_inv hy] at hJ
  · intro y hy
    have hx := f.map_target hy
    have heq : A.affine (j₁ (f.symm y)) = j₂ (f (f.symm y)) := hI.2.2.2 hx
    rw [f.right_inv hy] at heq
    rw [← heq]
    exact S_8_1_source_comparison_coherence_v1.affineMapsTo A (hI.2.2.1 hx)
  · intro y hy
    have hx := f.map_target hy
    have heq : A.affine (j₁ (f.symm y)) = j₂ (f (f.symm y)) := hI.2.2.2 hx
    rw [f.right_inv hy] at heq
    change A.inverse.affine (j₂ y) = j₁ (f.symm y)
    rw [← heq]
    exact S_8_1_source_comparison_coherence_v1.affineLeftInv A hA.2.2.2.2.1 (hI.2.2.1 hx)

theorem S_8_1_source_comparison_coherence_v1.overlap
    {X : Type} [TopologicalSpace X] (Φ₁ Φ₂ Φ₃ : OpenPartialHomeomorph X X)
    (F₁₂ F₂₃ G₁₂ G₂₃ : X → X) (D₁₂ D₂₃ E₁₂ E₂₃ S₁₂ S₂₃ : Set X)
    (h₁₂ : P81OverlapSquare Φ₁ Φ₂ F₁₂ G₁₂ D₁₂ E₁₂ S₁₂)
    (h₂₃ : P81OverlapSquare Φ₂ Φ₃ F₂₃ G₂₃ D₂₃ E₂₃ S₂₃) :
    P81OverlapSquare Φ₁ Φ₃ (F₂₃ ∘ F₁₂) (G₂₃ ∘ G₁₂)
      (D₁₂ ∩ F₁₂ ⁻¹' D₂₃) (E₁₂ ∩ G₁₂ ⁻¹' E₂₃) (S₁₂ ∩ F₁₂ ⁻¹' S₂₃) := by
  have hStep : ∀ x ∈ S₁₂, G₁₂ (Φ₁ x) = Φ₂ (F₁₂ x) := h₁₂.2.2.2.2
  refine ⟨fun _ hx => h₁₂.1 hx.1, fun _ hx => ⟨h₁₂.2.1 hx.1, h₂₃.2.1 hx.2⟩,
    fun _ hx => h₂₃.2.2.1 hx.2, ?_, ?_⟩
  · intro x hx
    refine ⟨h₁₂.2.2.2.1 hx.1, ?_⟩
    change G₁₂ (Φ₁ x) ∈ E₂₃
    rw [hStep x hx.1]
    exact h₂₃.2.2.2.1 hx.2
  · intro x hx
    change G₂₃ (G₁₂ (Φ₁ x)) = Φ₃ (F₂₃ (F₁₂ x))
    rw [hStep x hx.1]
    exact h₂₃.2.2.2.2 hx.2

theorem S_8_1_source_comparison_coherence_v1.rayOverlap
    (A B P Q : P81SourceComparison)
    (Φ₁ Φ₂ Φ₃ : OpenPartialHomeomorph P81RayChart P81RayChart)
    (S₁₂ S₂₃ : Set P81RayChart) (hS₁₂ : IsOpen S₁₂) (hS₂₃ : IsOpen S₂₃)
    (h₁₂ : P81OverlapSquare Φ₁ Φ₂ A.ray P.ray A.ray.source P.ray.source S₁₂)
    (h₂₃ : P81OverlapSquare Φ₂ Φ₃ B.ray Q.ray B.ray.source Q.ray.source S₂₃) :
    let C := A.comp B
    let R := P.comp Q
    let S := S₁₂ ∩ A.ray ⁻¹' S₂₃
    IsOpen S ∧ P81OverlapSquare Φ₁ Φ₃ C.ray R.ray C.ray.source R.ray.source S ∧
    ∀ w ∈ C.ray '' S, Φ₃ w = R.ray (Φ₁ (C.ray.symm w)) := by
  let C := A.comp B
  let R := P.comp Q
  let S := S₁₂ ∩ A.ray ⁻¹' S₂₃
  have hSq : P81OverlapSquare Φ₁ Φ₃ C.ray R.ray C.ray.source R.ray.source S :=
    S_8_1_source_comparison_coherence_v1.overlap Φ₁ Φ₂ Φ₃ _ _ _ _ _ _ _ _ _ _ h₁₂ h₂₃
  refine ⟨(A.ray.continuousOn.mono h₁₂.2.1).isOpen_inter_preimage hS₁₂ hS₂₃, hSq, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [C.ray.left_inv (hSq.2.1 hx)]
  exact (hSq.2.2.2.2 hx).symm

theorem S_8_1_source_comparison_coherence_v1.affineOverlap
    (A B P Q : P81SourceComparison)
    (Φ₁ Φ₂ Φ₃ : OpenPartialHomeomorph P81AffineChart P81AffineChart)
    (S₁₂ S₂₃ : Set P81AffineChart)
    (hCont : ContinuousOn A.affine A.affineSource)
    (hC0 : ∀ z ∈ (A.comp B).ray.source, (A.comp B).unit z ≠ 0)
    (hS₁₂ : IsOpen S₁₂) (hS₂₃ : IsOpen S₂₃)
    (h₁₂ : P81OverlapSquare Φ₁ Φ₂ A.affine P.affine A.affineSource P.affineSource S₁₂)
    (h₂₃ : P81OverlapSquare Φ₂ Φ₃ B.affine Q.affine B.affineSource Q.affineSource S₂₃) :
    let C := A.comp B
    let R := P.comp Q
    let S := S₁₂ ∩ A.affine ⁻¹' S₂₃
    IsOpen S ∧ P81OverlapSquare Φ₁ Φ₃ C.affine R.affine C.affineSource R.affineSource S ∧
    ∀ w ∈ C.affine '' S, Φ₃ w = R.affine (Φ₁ (C.inverse.affine w)) := by
  let C := A.comp B
  let R := P.comp Q
  let S := S₁₂ ∩ A.affine ⁻¹' S₂₃
  have hMoved := S_8_1_source_comparison_coherence_v1.overlap Φ₁ Φ₂ Φ₃ _ _ _ _ _ _ _ _ _ _ h₁₂ h₂₃
  have hSq : P81OverlapSquare Φ₁ Φ₃ C.affine R.affine C.affineSource R.affineSource S := by
    refine ⟨hMoved.1, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨⟨(hMoved.2.1 hx).1.1, (hMoved.2.1 hx).2.1⟩, Set.mem_univ _⟩
    · intro x hx
      rw [S_8_1_source_comparison_coherence_v1.affineComp]
      exact hMoved.2.2.1 hx
    · intro x hx
      exact ⟨⟨(hMoved.2.2.2.1 hx).1.1, (hMoved.2.2.2.1 hx).2.1⟩, Set.mem_univ _⟩
    · intro x hx
      change R.affine (Φ₁ x) = Φ₃ (C.affine x)
      rw [S_8_1_source_comparison_coherence_v1.affineComp,
        S_8_1_source_comparison_coherence_v1.affineComp]
      exact hMoved.2.2.2.2 hx
  refine ⟨(hCont.mono h₁₂.2.1).isOpen_inter_preimage hS₁₂ hS₂₃, hSq, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hInv : C.inverse.affine (C.affine x) = x :=
    S_8_1_source_comparison_coherence_v1.affineLeftInv C hC0 (hSq.2.1 hx)
  rw [hInv]
  exact (hSq.2.2.2.2 hx).symm

theorem S_8_1_source_comparison_coherence_v1.sameHit
    (A B : P81SourceComparison) (α β : P81ContactForm)
    (U : Set P81RayChart) (j₁ j₂ : P81RayChart → P81AffineChart)
    (hA : A.IsContactAffine α β) (hB : B.IsContactAffine α β)
    (hU : IsOpen U) (hUA : U ⊆ A.ray.source) (hUB : U ⊆ B.ray.source)
    (hα : ∀ z ∈ U, α z ≠ 0) (hK : Set.EqOn A.ray B.ray U)
    (hHit : ∀ z ∈ U, (j₁ z).1 = z ∧ A.affine (j₁ z) = j₂ z ∧ B.affine (j₁ z) = j₂ z) :
    Set.EqOn A.unit B.unit U ∧ Set.EqOn A.shift B.shift U ∧
    Set.EqOn A.affine B.affine (U ×ˢ Set.univ) := by
  have hUnits : Set.EqOn A.unit B.unit U := by
    intro z hz
    have hKnear : (A.ray : P81RayChart → P81RayChart) =ᶠ[𝓝 z] B.ray :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun _ hy => hK hy
    have hDiff := hKnear.fderiv_eq (𝕜 := ℂ)
    obtain ⟨v, hv⟩ : ∃ v, α z v ≠ 0 := by
      by_contra h
      apply hα z hz
      apply ContinuousLinearMap.ext
      intro w
      change α z w = 0
      by_contra hw
      exact h ⟨w, hw⟩
    apply mul_right_cancel₀ hv
    rw [← hA.2.2.2.2.2 z (hUA hz) v, ← hB.2.2.2.2.2 z (hUB hz) v, hDiff,
      show A.ray z = B.ray z from hK hz]
  have hShifts : Set.EqOn A.shift B.shift U := by
    intro z hz
    obtain ⟨hBase, h₁, h₂⟩ := hHit z hz
    have heq := congrArg Prod.snd (h₁.trans h₂.symm)
    change (A.unit (j₁ z).1)⁻¹ * (j₁ z).2 + A.shift (j₁ z).1 =
      (B.unit (j₁ z).1)⁻¹ * (j₁ z).2 + B.shift (j₁ z).1 at heq
    rw [hBase, show A.unit z = B.unit z from hUnits hz] at heq
    exact add_left_cancel heq
  refine ⟨hUnits, hShifts, ?_⟩
  intro x hx
  change (A.ray x.1, (A.unit x.1)⁻¹ * x.2 + A.shift x.1) =
    (B.ray x.1, (B.unit x.1)⁻¹ * x.2 + B.shift x.1)
  rw [hK hx.1, hUnits hx.1, hShifts hx.1]

theorem S_8_1_source_comparison_coherence_v1.identityContact
    (U : Set P81RayChart) (hU : IsOpen U) (α : P81ContactForm) :
    (P81SourceComparison.identity U hU).IsContactAffine α α := by
  refine ⟨analyticOnNhd_id, analyticOnNhd_id, analyticOnNhd_const, analyticOnNhd_const,
    fun _ _ => one_ne_zero, ?_⟩
  intro z _ v
  change α z (fderiv ℂ id z v) = (1 : ℂ) * α z v
  simp [fderiv_id]

theorem S_8_1_source_comparison_coherence_v1.identityAffine
    (U : Set P81RayChart) (hU : IsOpen U) :
    Set.EqOn (P81SourceComparison.identity U hU).affine id
      (P81SourceComparison.identity U hU).affineSource := by
  intro p _
  change (p.1, (1 : ℂ)⁻¹ * p.2 + 0) = p
  simp

theorem S_8_1_source_comparison_coherence_v1.contactComp
    (A B : P81SourceComparison) (α β γ : P81ContactForm)
    (hA : A.IsContactAffine α β) (hB : B.IsContactAffine β γ) :
    (A.comp B).IsContactAffine α γ := by
  rcases hA with ⟨hKA, hIA, hdA, huA, h0A, hαβ⟩
  rcases hB with ⟨hKB, hIB, hdB, huB, h0B, hβγ⟩
  let C := A.comp B
  have hDomA : C.ray.source ⊆ A.ray.source := fun _ h => h.1
  have hDomB : C.ray.target ⊆ B.ray.target := fun _ h => h.1
  have hAB : Set.MapsTo A.ray C.ray.source B.ray.source := fun _ h => h.2
  have hBA : Set.MapsTo B.ray.symm C.ray.target A.ray.target := fun _ h => h.2
  have hdBA := hdB.comp (hKA.mono hDomA) hAB
  have huBA := huB.comp (hKA.mono hDomA) hAB
  have h0BA : ∀ z ∈ C.ray.source, B.unit (A.ray z) ≠ 0 := fun z hz => h0B _ (hAB hz)
  refine ⟨hKB.comp (hKA.mono hDomA) hAB, hIA.comp (hIB.mono hDomB) hBA,
    hdBA.mul (hdA.mono hDomA), (hdBA.inv h0BA).mul (huA.mono hDomA) |>.add huBA,
    fun z hz => mul_ne_zero (h0BA z hz) (h0A _ (hDomA hz)), ?_⟩
  intro z hz v
  change γ (B.ray (A.ray z))
      (fderiv ℂ ((B.ray : P81RayChart → P81RayChart) ∘ A.ray) z v) =
    (B.unit (A.ray z) * A.unit z) * α z v
  rw [fderiv_comp z (hKB _ (hAB hz)).differentiableAt (hKA _ (hDomA hz)).differentiableAt,
    ContinuousLinearMap.comp_apply, hβγ _ (hAB hz), hαβ _ (hDomA hz), mul_assoc]

theorem S_8_1_source_comparison_coherence_v1.affineAnalytic
    (A : P81SourceComparison) (α β : P81ContactForm) (hA : A.IsContactAffine α β) :
    AnalyticOnNhd ℂ A.affine A.affineSource := by
  obtain ⟨hK, _, hd, hu, h0, _⟩ := hA
  intro p hp
  have hBase := (hK p.1 hp.1).comp analyticAt_fst
  have hMultiplier := ((hd p.1 hp.1).inv (h0 p.1 hp.1)).comp analyticAt_fst
  have hShift := (hu p.1 hp.1).comp analyticAt_fst
  exact hBase.prod ((hMultiplier.mul analyticAt_snd).add hShift)

theorem S_8_1_source_comparison_coherence_v1.contactInverse
    (A : P81SourceComparison) (α β : P81ContactForm) (hA : A.IsContactAffine α β) :
    A.inverse.IsContactAffine β α := by
  obtain ⟨hK, hKi, hd, hu, h0, hContact⟩ := hA
  have hMaps : Set.MapsTo A.ray.symm A.ray.target A.ray.source := fun _ hw => A.ray.map_target hw
  have hInvUnit := hd.comp hKi hMaps
  have hInvShift := hu.comp hKi hMaps
  have hInv0 : ∀ w ∈ A.ray.target, A.unit (A.ray.symm w) ≠ 0 := fun w hw => h0 _ (hMaps hw)
  refine ⟨hKi, hK, hInvUnit.inv hInv0, (hInvUnit.mul hInvShift).neg,
    fun w hw => inv_ne_zero (hInv0 w hw), ?_⟩
  intro w hw v
  have hInvNear : ((A.ray : P81RayChart → P81RayChart) ∘ A.ray.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [A.ray.open_target.mem_nhds hw] with y hy
    exact A.ray.right_inv hy
  have hInvDeriv := hInvNear.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp w (hK _ (hMaps hw)).differentiableAt (hKi _ hw).differentiableAt,
    fderiv_id] at hInvDeriv
  have hInvApply : fderiv ℂ (A.ray : P81RayChart → P81RayChart) (A.ray.symm w)
      (fderiv ℂ (A.ray.symm : P81RayChart → P81RayChart) w v) = v :=
    congrArg (fun L : P81RayChart →L[ℂ] P81RayChart => L v) hInvDeriv
  have hReadout := hContact (A.ray.symm w) (hMaps hw)
    (fderiv ℂ (A.ray.symm : P81RayChart → P81RayChart) w v)
  rw [A.ray.right_inv hw, hInvApply] at hReadout
  change α (A.ray.symm w) (fderiv ℂ (A.ray.symm : P81RayChart → P81RayChart) w v) =
    (A.unit (A.ray.symm w))⁻¹ * β w v
  rw [hReadout, ← mul_assoc, inv_mul_cancel₀ (hInv0 w hw), one_mul]

theorem S_8_1_source_comparison_coherence_v1 : T_8_1_source_comparison_coherence := by
  unfold T_8_1_source_comparison_coherence
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B α β γ hA hB
    have hC := S_8_1_source_comparison_coherence_v1.contactComp A B α β γ hA hB
    refine ⟨rfl, rfl, hC, S_8_1_source_comparison_coherence_v1.affineAnalytic _ α γ hC, ?_⟩
    intro p _
    exact S_8_1_source_comparison_coherence_v1.affineComp A B p
  · intro A α β hA
    have hI := S_8_1_source_comparison_coherence_v1.contactInverse A α β hA
    exact ⟨hI, S_8_1_source_comparison_coherence_v1.affineAnalytic _ β α hI,
      S_8_1_source_comparison_coherence_v1.affineMapsTo A,
      S_8_1_source_comparison_coherence_v1.affineInvMapsTo A,
      S_8_1_source_comparison_coherence_v1.affineLeftInv A hA.2.2.2.2.1,
      S_8_1_source_comparison_coherence_v1.affineRightInv A hA.2.2.2.2.1⟩
  · intro U hU α
    have hI := S_8_1_source_comparison_coherence_v1.identityContact U hU α
    exact ⟨hI, S_8_1_source_comparison_coherence_v1.affineAnalytic _ α α hI,
      S_8_1_source_comparison_coherence_v1.identityAffine U hU⟩
  · exact S_8_1_source_comparison_coherence_v1.incidence
  · exact S_8_1_source_comparison_coherence_v1.invIncidence
  · exact S_8_1_source_comparison_coherence_v1.sameHit
  · exact S_8_1_source_comparison_coherence_v1.rayOverlap
  · intro A B P Q α β γ Φ₁ Φ₂ Φ₃ S₁₂ S₂₃ hA hB hS₁₂ hS₂₃ h₁₂ h₂₃
    have hC := S_8_1_source_comparison_coherence_v1.contactComp A B α β γ hA hB
    exact S_8_1_source_comparison_coherence_v1.affineOverlap A B P Q Φ₁ Φ₂ Φ₃ S₁₂ S₂₃
      (S_8_1_source_comparison_coherence_v1.affineAnalytic A α β hA).continuousOn
      hC.2.2.2.2.1 hS₁₂ hS₂₃ h₁₂ h₂₃

end ProjectiveTwistorEinsteinGerms.Cards
