module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_beta_alpha_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_leg_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

set_option maxHeartbeats 1200000 in
/-- The canonical objects and the direct quantization are independent by
the validity clauses of the given assignments. Realize both directions
of their actual comparisons. The last step passes the unpacked
source data to the universal assertion without changing any choices. -/
theorem S_9_12_realized_beta_alpha_v1_projective_v1_v1
    (leg : T_9_12_realized_leg_at_v1) : T_9_12_realized_beta_alpha_v1_projective_v1 := by
  intro Can β hShared objectwise
  have canonical (Λ : ℂ) (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g) :
      IsIndependentOperatorObjectV2 Λ (Can Λ g hg).Q_can :=
    (hShared.1.1 Λ g hg).2.2.1.2.2.2.2.2.2.1
  have objects : objectwise := by
    intro Λ ι α _ O root hO B M D
    have hB := hShared.1.2.2 Λ O root hO
    refine ⟨hB, ?_⟩
    obtain ⟨_, _, _, _, hFO, _, _, _, _, _, affine⟩ := hB
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, theta⟩ := affine
    obtain ⟨_, _, _, _, _, _, _, factor, comparison⟩ := theta
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rho, ⟨zero, qtheta, betaLeg, comp⟩, _⟩ := comparison
    have hM := canonical Λ B.gE B.hgE
    refine ⟨factor, leg D.rhoLeg hO hFO rho, zero, ?_⟩
    intro h0
    exact ⟨leg D.QthetaLeg hFO hM qtheta, leg D.betaLeg hO hM betaLeg, comp⟩
  refine ⟨objects, ?_⟩
  intro Λ out hInd root g hg B M N realized extendLegs
  have extend : extendLegs := by
    intro e ei a ai E A r s hE hA comp
    have hM := canonical Λ B.gE B.hgE
    have hN := canonical Λ g hg
    have obj := objects Λ out.tuple root hInd
    exact ⟨(obj.2.2.2.2 r).2.1, leg E hM hN hE, leg A hInd hN hA, comp⟩
  refine ⟨extend, ?_⟩
  rintro ⟨hp, hm, η, e, ei, a, ai, E, A, r, s, iso, fact, cmp, base, hE, hA, comp, src⟩
  exact ⟨hp, hm, η, e, ei, a, ai, E, A, r, s, iso, fact, cmp, base, hE, hA,
    extend e ei a ai E A r s hE hA comp, src⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
