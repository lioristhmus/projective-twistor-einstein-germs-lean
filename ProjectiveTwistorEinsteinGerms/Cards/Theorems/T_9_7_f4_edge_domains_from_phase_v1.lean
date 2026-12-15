module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Exact oriented phase membership gives the F.4 local operator domains
for any reference action that has analytic locality on the prescribed
conic restrictions. The intermediate domains are explicit preimages under
the fixed reference phase. -/
def T_9_7_f4_edge_domains_from_phase_v1 : Prop :=
  ∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (Ω : Set E) (isFwd : ι → ι → Bool) (O_src O_tgt : ι → ι → Set F1PhasePt)
    (φ₀ : ι → ι → F1ZSym → F1ZSym) (A₀ : ι → ι → F1PhasePt → F1PhasePt)
    (Φ Ψ A : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
    (i j : ι) (V W : Set F1PhasePt),
    let E₀ := fun u v f q => f (A₀ u v q)
    IsOpen V → f1IsConic V → IsOpen W → f1IsConic W →
    IsOpen (O_src i j) → f1IsConic (O_src i j) →
    IsOpen (O_tgt j i) → f1IsConic (O_tgt j i) →
    V ⊆ f1ConicSector → W ⊆ f1ConicSector →
    O_src i j ⊆ f1ConicSector → O_tgt j i ⊆ f1ConicSector →
    ContinuousOn (A₀ i j) (O_src i j) → ContinuousOn (A₀ j i) (O_tgt j i) →
    (∀ u v (q : F1PhasePt) (c : ℂ), q ∈ f1ConicSector → c ≠ 0 →
      A₀ u v (q.1, c • q.2) = ((A₀ u v q).1, c • (A₀ u v q).2)) →
    (∀ X Y : Set F1PhasePt, X ⊆ f1ConicSector → Y ⊆ f1ConicSector →
      IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y →
      MapsTo (A₀ i j) Y X → f4IsAnalyticLocalOpMap X Y (φ₀ i j) (E₀ i j)) →
    (i = j → MapsTo (A₀ i j) W V) →
    W ⊆ O_tgt i j →
    MapsTo (A₀ i j) W (O_tgt j i ∩ (A₀ j i) ⁻¹' W) →
    (∀ s ∈ Metric.ball (0 : ℂ) R, ∀ μ ∈ Ω, ∀ q ∈ W,
      A i j s μ q ∈ V ∩ O_tgt j i ∧ Φ i j s μ q ∈ O_src i j ∧
      A₀ i j (Φ i j s μ q) = A i j s μ q ∧
      Ψ j i s μ (A₀ i j q) = A i j s μ q) →
    (∀ w ∈ O_tgt j i, A₀ j i w ∈ W → A₀ i j (A₀ j i w) = w) →
    f4EdgeDomainCompat R Ω isFwd O_src O_tgt φ₀ E₀ Φ Ψ i j V W

end ProjectiveTwistorEinsteinGerms.Cards

end
