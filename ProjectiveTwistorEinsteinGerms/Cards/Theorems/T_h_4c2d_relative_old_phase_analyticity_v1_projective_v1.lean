module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On both ordered directions of every original relative double, the stored
contact multiplier is the Darboux form evaluated on the contact slice of the
full relative derivative. The same stored multiplier and the same phase lift
are jointly analytic. No buffered operator tag, triple, or symbol is assumed
or concluded. -/
def T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let VY := h1RelativeContactOverlapV1 F.param (fun s => opToCalibratedAffine (O s.1 s.2))
    let VOp := fun i j => {u : H1PassiveParameterV1 k × F1PhasePt |
      u.1 ∈ F.param ∧ u.2 ∈ (O u.1.1 u.1.2).OOp i j}
    let Φ := fun i j (u : H1PassiveParameterV1 k × P9Pt) => (O u.1.1 u.1.2).phiY i j u.2
    let c := fun i j (u : H1PassiveParameterV1 k × P9Pt) => (O u.1.1 u.1.2).cY i j u.2
    let Ψ := fun i j (u : H1PassiveParameterV1 k × F1PhasePt) =>
      (u.1, f1ContactSymplect ((O u.1.1 u.1.2).phiY i j) ((O u.1.1 u.1.2).cY i j) u.2)
    (∀ i j u, u ∈ VY i j →
      c i j u = p81ContactForm (Φ i j u) (fderiv ℂ (Φ i j) u (0, Pi.single 0 1)) ∧ c i j u ≠ 0) ∧
    (∀ i j, AnalyticOnNhd ℂ (c i j) (VY i j)) ∧
    (∀ i j, AnalyticOnNhd ℂ (Ψ i j) (VOp i j))

end ProjectiveTwistorEinsteinGerms.Cards

end
