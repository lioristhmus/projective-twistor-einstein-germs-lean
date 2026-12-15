module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_independent_fine_real_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_fine_lifts_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- On all of K, compare any finite family of original fine lifts with
one cone flat. The parameter parents, recovered metrics and chart sizes
can be different. The comparisons within each choice are precisely its
specified windows and unit functions pulled back by the parent indices.
The same family of comparisons satisfies the module and square laws and
the triple equation with both associators, including mixed triples. -/
def IsH4PrescribedFineRealDescentV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (K : Set (H1PassiveParameterV1 k)) (ε : ℝ) : Prop :=
  ∀ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    {r : ℕ} (M n : Fin r → ℕ)
    (Ω : ∀ e, Fin (M e) → Set (H1PassiveParameterV1 k))
    (swap : ∀ e, Fin (M e) → Fin (M e))
    (A : ∀ e, Fin (M e) → H4FineRealChartV1 (k := k) (ι := ι) (n e))
    (W_gl : ∀ e, Fin (M e) → Fin (M e) → Fin (n e) → Fin (n e) → Set F1PhasePt)
    (P_gl : ∀ e, Fin (M e) → Fin (M e) → H1PassiveParameterV1 k → Fin (n e) → Fin (n e) → F1ZSym),
    (∀ e, ∃ (Ω₀ : Set (H1PassiveParameterV1 k))
      (r_G ρ_N r_N K_N Tm_N : ℝ)
      (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
      (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
      (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      IsH4OriginalFineLiftV1 F K Ω₀ f₁ r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
        ε (M e) (swap e) (Ω e) (n e) (A e) (W_gl e) (P_gl e)) →
    ∃ (N : ℕ) (s : Fin N → Fin N) (G : Fin N → Set (H1PassiveParameterV1 k))
      (parent : Fin N → ∀ e, Fin (M e))
      (W : Fin N → Fin N → ∀ e d, Fin (n e) → Fin (n d) → Set F1PhasePt)
      (P : Fin N → Fin N → ∀ e d, H1PassiveParameterV1 k → Fin (n e) → Fin (n d) → F1ZSym),
      let R := fun i e => A e (parent i e)
      K ⊆ ⋃ i, G i ∧
      (∀ i, IsOpen (G i) ∧ s (s i) = i ∧ G (s i) = h4ConjParamV1 ⁻¹' G i ∧
        (∀ p ∈ G i, h4ConjParamV1 p = p → s i = i) ∧
        ∀ e, G i ⊆ Ω e (parent i e) ∧ parent (s i) e = swap e (parent i e)) ∧
      (∀ i j e, W i j e e = W_gl e (parent i e) (parent j e) ∧
        P i j e e = P_gl e (parent i e) (parent j e)) ∧
      (∀ i j e d, IsH4FineRealEdgeV1 O (G i) (G j)
        (R i e) (R (s i) e) (R j d) (R (s j) d)
        (W i j e d) (W (s i) (s j) e d) (P i j e d) (P (s i) (s j) e d)) ∧
      ∀ i j l e d f, ∀ p ∈ G i ∩ G j ∩ G l,
        IsH4FineRealTripleV1 O p (R i e) (R (s i) e) (R j d) (R (s j) d) (R l f) (R (s l) f)
          (W i j e d) (W j l d f) (W i l e f) (P i j e d) (P j l d f) (P i l e f)

end ProjectiveTwistorEinsteinGerms.Cards

end
