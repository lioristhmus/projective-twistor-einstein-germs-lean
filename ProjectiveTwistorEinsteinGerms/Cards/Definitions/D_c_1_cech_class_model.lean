module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_ray_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_resolution
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- The fixed physical slice evaluated in the flat contact chart. -/
def appendixCCechCut (P : GenerationPresentation) (i : K5Chart) (z : P9Pt) : MPt :=
  hitBase (P.physicalChart i) (generationFlatToPhysical z)

/-- Scalar contact differences in the target frame on retained flat overlaps. -/
def IsC1ScalarLiftCocycleOnTube (δ r : ℝ) (L : K5Chart → K5Chart → P9Pt → ℂ) : Prop :=
  (∀ i, ∀ z ∈ k5Tube δ r, L i i z = 0) ∧
  (∀ i j, ∀ z ∈ k5Tube δ r, z ∈ k5Overlap i j →
    let w := k5Transition i j z
    w ∈ k5Tube δ r → L j i z = -(k5Multiplier j i w * L i j w)) ∧
  ∀ i j k, ∀ z ∈ k5Tube δ r, z ∈ k5Overlap i j →
    let w := k5Transition i j z
    w ∈ k5Tube δ r → w ∈ k5Overlap j k →
    let v := k5Transition j k w
    v ∈ k5Tube δ r → L i k v = k5Multiplier j k w * L i j w + L j k v

/-- The signed tangent frame in the same angular coordinates as the computed
primitive. The chart labels are the swapped contact labels. -/
def appendixCOneRayFrame (P : GenerationPresentation) (s : P1P1Chart) (q : ℂ × ℂ) : MPt :=
  generationHilbertFrameSign s.swap • appendixCUnitChartRay P s q

def appendixCFlatSkyPoint (q : ℂ × ℂ) : P9Pt :=
  ![0, 0, q.1, 0, q.2]

/-- A polynomial-valued Čech cocycle of the first ray kernel, with O(1,1)
transitions and the fixed labelled angular cover. -/
def IsC1OneRayCocycle (P : GenerationPresentation) (r : ℝ) (n : ℕ) (G : WChart1) : Prop :=
  (∀ e : Index →₀ ℕ, IsP1P1Cochain1 r (fun s t q => (G s t q).coeff e) ∧
    IsP1P1Cocycle1 1 1 r (fun s t q => (G s t q).coeff e)) ∧
  ∀ s t, ∀ q ∈ p1p1Overlap r s t,
    G s t q ∈ d5Hom n ∧ wRayD (appendixCOneRayFrame P s q) (G s t q) = 0

/-- The paper's positive coboundary, expressed in the first chart's line frame. -/
def appendixCOneRayDelta (a : WChart0) : WChart1 :=
  fun s t q => p1p1Mult 1 1 s t q • a t (p1p1Coord s t q) - a s q

def HasC1OneRayMetricPrimitive (P : GenerationPresentation) (r : ℝ) (m : ℕ)
    (H : D5Tensor) (a : WChart0) : Prop :=
  WScalar0 r (m + 1) a ∧
  ∀ s, ∀ q ∈ p1p1ChartDomain r,
    let k := appendixCOneRayFrame P s q
    wRayD k (a s q) = (1 / 2 : ℂ) • wTensorValue H k

/-- Local homogeneous sections of the first ray kernel on the same cover. -/
def IsC1OneRayZeroCochain (P : GenerationPresentation) (r : ℝ) (n : ℕ) (b : WChart0) : Prop :=
  WScalar0 r n b ∧ ∀ s, ∀ q ∈ p1p1ChartDomain r,
    wRayD (appendixCOneRayFrame P s q) (b s q) = 0

abbrev C1OneRayCechCocycle (P : GenerationPresentation) (r : ℝ) (n : ℕ) :=
  {G : WChart1 // IsC1OneRayCocycle P r n G}

/-- Representatives agree in the fixed-cover Čech quotient if their
difference is a coboundary of local first-kernel sections. -/
def C1OneRayCechRelated (P : GenerationPresentation) (r : ℝ) (n : ℕ)
    (G H : C1OneRayCechCocycle P r n) : Prop :=
  ∃ b : WChart0, IsC1OneRayZeroCochain P r n b ∧
    ∀ s t, ∀ q ∈ p1p1Overlap r s t,
      G.1 s t q - H.1 s t q = appendixCOneRayDelta b s t q

/-- The relation is an equivalence; the proof only unfolds the definitions above. -/
def c1OneRayCechSetoid (P : GenerationPresentation) (r : ℝ) (n : ℕ) :
    Setoid (C1OneRayCechCocycle P r n) :=
  ⟨C1OneRayCechRelated P r n, by
    have chartSub (b d : WChart0) (hb : WScalar0 r n b) (hd : WScalar0 r n d) :
        WScalar0 r n (b - d) := by
      refine ⟨?_, fun s q hq => (d5Hom n).sub_mem (hb.2 s q hq) (hd.2 s q hq)⟩
      intro e s
      let read : D5Poly →ₗ[ℂ] ℂ :=
        (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
      change DifferentiableOn ℂ (fun q => read (b s q - d s q)) (p1p1ChartDomain r)
      simp only [map_sub]
      exact (hb.1 e s).fun_sub (hd.1 e s)
    have zero : IsC1OneRayZeroCochain P r n 0 := by
      refine ⟨⟨?_, fun _ _ _ => (d5Hom n).zero_mem⟩, ?_⟩
      · intro e s
        exact differentiableOn_const _
      · intro s q _
        exact map_zero (wRayD (appendixCOneRayFrame P s q))
    have sub (b d : WChart0) (hb : IsC1OneRayZeroCochain P r n b)
        (hd : IsC1OneRayZeroCochain P r n d) : IsC1OneRayZeroCochain P r n (b - d) := by
      refine ⟨chartSub b d hb.1 hd.1, ?_⟩
      intro s q hq
      change wRayD (appendixCOneRayFrame P s q) (b s q - d s q) = 0
      rw [map_sub, hb.2 s q hq, hd.2 s q hq, sub_zero]
    have deltaSub (b d : WChart0) (s t : P1P1Chart) (q : ℂ × ℂ) :
        appendixCOneRayDelta (b - d) s t q =
          appendixCOneRayDelta b s t q - appendixCOneRayDelta d s t q := by
      simp only [appendixCOneRayDelta, Pi.sub_apply, smul_sub]
      abel
    have deltaZero (s t : P1P1Chart) (q : ℂ × ℂ) : appendixCOneRayDelta 0 s t q = 0 := by
      simp [appendixCOneRayDelta]
    refine ⟨?_, ?_, ?_⟩
    · intro G
      exact ⟨0, zero, fun s t q _ => by rw [sub_self, deltaZero]⟩
    · intro G H h
      obtain ⟨b, hb, read⟩ := h
      refine ⟨0 - b, sub 0 b zero hb, ?_⟩
      intro s t q hq
      rw [deltaSub, deltaZero, ← read s t q hq]
      abel
    · intro G H J h₁ h₂
      obtain ⟨b, hb, read₁⟩ := h₁
      obtain ⟨d, hd, read₂⟩ := h₂
      refine ⟨b - (0 - d), sub b (0 - d) hb (sub 0 d zero hd), ?_⟩
      intro s t q hq
      rw [deltaSub, deltaSub, deltaZero, ← read₁ s t q hq, ← read₂ s t q hq]
      abel⟩

/-- The quotient on the fixed angular cover by first-kernel coboundaries. -/
abbrev C1OneRayCechClass (P : GenerationPresentation) (r : ℝ) (n : ℕ) :=
  Quotient (c1OneRayCechSetoid P r n)

/-- The class of a first-kernel cocycle in the fixed-cover quotient. -/
def appendixCOneRayClassOf (P : GenerationPresentation) (r : ℝ) (n : ℕ) (G : WChart1)
    (hG : IsC1OneRayCocycle P r n G) : C1OneRayCechClass P r n :=
  Quotient.mk _ ⟨G, hG⟩

/-- The actual global contact-line polynomial associated to a Killing displacement. -/
def appendixCOneRayKillingSection (P : GenerationPresentation) (ξ : D5Vec) : WChart0 :=
  fun s q => ∑ i, appendixCOneRayFrame P s q i • ξ i

end ProjectiveTwistorEinsteinGerms.Cards
