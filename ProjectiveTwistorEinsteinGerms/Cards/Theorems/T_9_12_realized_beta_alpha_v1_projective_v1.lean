module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

/-- J.6, lines 5288–5318. Read the three selected legs of the objectwise
factorization in both directions. At a generated endpoint, extend any
unpacked pair of source legs with its given composition, and lift the
entire source assertion with those same witnesses. All comparisons are
fibrewise. No regularity of the assignments themselves is required. -/
def T_9_12_realized_beta_alpha_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
    let objectwise : Prop := ∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι) (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
      let B := β Λ O root hO
      let M := Can Λ B.gE B.hgE
      let D := B.data
      IsValidJ6eObjectBetaEntry Λ O root Can B ∧
      D.h_beta = h4CompAffHom (opToCalibratedAffine D.Q_FO) D.h_FO_to D.h_Qtheta ∧
      Thm912RealizedLegAtV1 Λ O D.Q_FO D.h_FO_to D.h_FO_from root D.old_FO D.rhoLeg ∧
      (0 : MPt) ∈ M.W_can ∧
      ∀ h0 : (0 : MPt) ∈ M.W_can,
        Thm912RealizedLegAtV1 Λ D.Q_FO M.Q_can D.h_Qtheta D.h_QthetaInv
          D.old_FO (M.oldQ_can 0 h0) D.QthetaLeg ∧
        Thm912RealizedLegAtV1 Λ O M.Q_can D.h_beta D.h_betaInv
          root (M.oldQ_can 0 h0) D.betaLeg ∧
        J6eFixedMarkLegComp Λ O D.Q_FO M.Q_can root (M.oldQ_can 0 h0)
          D.rhoLeg D.QthetaLeg D.betaLeg
    objectwise ∧
    ∀ (Λ : ℂ) (out : SameRootedGeneratedOperator)
      (hInd : IsIndependentOperatorObjectV2 Λ out.tuple)
      (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0)
      (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g),
      let B := β Λ out.tuple root hInd
      let M := Can Λ B.gE B.hgE
      let N := Can Λ g hg
      let realized := fun (e : CalibratedAffineHom (Fin M.n_can) (Fin N.n_can))
          (ei : CalibratedAffineHom (Fin N.n_can) (Fin M.n_can))
          (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
          (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
          (E : J6eFixedMarkLegData Λ M.Q_can N.Q_can)
          (A : J6eFixedMarkLegData Λ out.tuple N.Q_can)
          (r : (0 : MPt) ∈ M.W_can) (s : (0 : MPt) ∈ N.W_can) =>
        Thm912RealizedLegAtV1 Λ out.tuple M.Q_can B.data.h_beta B.data.h_betaInv
          root (M.oldQ_can 0 r) B.data.betaLeg ∧
        Thm912RealizedLegAtV1 Λ M.Q_can N.Q_can e ei (M.oldQ_can 0 r) (N.oldQ_can 0 s) E ∧
        Thm912RealizedLegAtV1 Λ out.tuple N.Q_can a ai root (N.oldQ_can 0 s) A ∧
        J6eFixedMarkLegComp Λ out.tuple M.Q_can N.Q_can root (N.oldQ_can 0 s)
          B.data.betaLeg E A
      let extendLegs : Prop := ∀ e ei a ai E A
          (r : (0 : MPt) ∈ M.W_can) (s : (0 : MPt) ∈ N.W_can),
        IsValidJ6eFixedMarkLegData Λ M.Q_can N.Q_can e ei (M.oldQ_can 0 r) (N.oldQ_can 0 s) E →
        IsValidJ6eFixedMarkLegData Λ out.tuple N.Q_can a ai root (N.oldQ_can 0 s) A →
        J6eFixedMarkLegComp Λ out.tuple M.Q_can N.Q_can root (N.oldQ_can 0 s)
          B.data.betaLeg E A →
        realized e ei a ai E A r s
      extendLegs ∧
      (thm912AlphaAtV2 Can β Λ out hInd root g hg →
        germPlusRecord Λ B.gE = germPlusRecord Λ g ∧
        germMinusRecord Λ B.gE = germMinusRecord Λ g ∧
        ∃ (η : MPt → MPt)
          (e : CalibratedAffineHom (Fin M.n_can) (Fin N.n_can))
          (ei : CalibratedAffineHom (Fin N.n_can) (Fin M.n_can))
          (a : CalibratedAffineHom (Fin out.n) (Fin N.n_can))
          (ai : CalibratedAffineHom (Fin N.n_can) (Fin out.n))
          (E : J6eFixedMarkLegData Λ M.Q_can N.Q_can)
          (A : J6eFixedMarkLegData Λ out.tuple N.Q_can)
          (r : (0 : MPt) ∈ M.W_can) (s : (0 : MPt) ∈ N.W_can),
          IsFixedMarkIsometryVia η B.gE g ∧
          a = h4CompAffHom (opToCalibratedAffine M.Q_can) B.data.h_beta e ∧
          IsCalibratedAffineComparison (opToCalibratedAffine out.tuple)
            (opToCalibratedAffine N.Q_can) a ∧
          a.base =ᶠ[𝓝 (0 : MPt)] η ∧
          IsValidJ6eFixedMarkLegData Λ M.Q_can N.Q_can e ei (M.oldQ_can 0 r) (N.oldQ_can 0 s) E ∧
          IsValidJ6eFixedMarkLegData Λ out.tuple N.Q_can a ai root (N.oldQ_can 0 s) A ∧
          realized e ei a ai E A r s ∧
          J6SourceSideAlphaComparison Λ out.tuple (fun _ : MPt => (0 : MPt)) out.root B.gE g)

end ProjectiveTwistorEinsteinGerms.Cards
end
