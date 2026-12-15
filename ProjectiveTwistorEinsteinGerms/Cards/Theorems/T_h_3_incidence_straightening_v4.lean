module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix
/-- Local point-dependent straightening uses the sky incidence and the
Darboux contact form alone. -/
def T_h_3_incidence_straightening_v4 : Prop :=
  (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q → h4IsDarbouxCalibratedAffine C →
      ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
        ∀ (x0 : MPt), x0 ∈ W_sky →
        ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι),
          AtlasInChart C.O (C.Q x0 ab1 ab2 z0) i →
          ∃ (W_x : Set MPt) (V : Set H3ModQ) (rZ rTheta r_c : ℝ)
            (Phi_st PhiInv_st : MPt → H2ContactPt → H2ContactPt)
            (c_st : MPt → H2ContactPt → ℂ),
            IsOpen W_x ∧ x0 ∈ W_x ∧ W_x ⊆ W_sky ∧
            IsOpen V ∧ IsPreconnected V ∧ (![z0.1, z0.2] : H3ModQ) ∈ V ∧
            0 < rZ ∧ 0 < rTheta ∧ 0 < r_c ∧
            AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => Phi_st p.1 p.2)
              (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
            AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2)
              (W_x ×ˢ Metric.ball (Phi_st x0 0) r_c) ∧
            AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => c_st p.1 p.2)
              (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
            c_st x0 0 ≠ 0 ∧
            Phi_st x0 0 = p9ToH2Pt (atlasCoord C.phi (C.Q x0 ab1 ab2 z0) i) ∧
            (∀ x ∈ W_x, ∀ y ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
              h2Alpha (Phi_st x y) (fderiv ℂ (Phi_st x) y v) = c_st x y * h2Alpha y v) ∧
            (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, (0 : H2ContactPt)),
              PhiInv_st p.1 (Phi_st p.1 p.2) = p.2) ∧
            (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, Phi_st x0 0),
              Phi_st p.1 (PhiInv_st p.1 p.2) = p.2) ∧
            let a_z0_neg : H2ContactPt := (0, ![-z0.1, -z0.2], ![0, 0])
            let φ_st : MPt → F1PhasePt → F1PhasePt := fun x =>
              f1ContactSymplect
                (fun y => h2ToP9Pt (Phi_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y))))
                (fun y => c_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y)))
            (∀ q ∈ h3Tube V rZ rTheta, h2ContactTransPhase a_z0_neg q ∈ h2ConicTube 0 r_c) ∧
            (∀ x ∈ W_x, ∀ q ∈ V, AtlasInChart C.O (C.Q x ab1 ab2 (q 0, q 1)) i) ∧
            (∀ x ∈ W_x, AnalyticOnNhd ℂ (φ_st x) (h3Tube V rZ rTheta)) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta,
              φ_st x q ∈ f1ConicSector ∧ f1PhaseToContact (φ_st x q) ∈ C.U i) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 →
              φ_st x (q.1, c • q.2) = ((φ_st x q).1, c • (φ_st x q).2)) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
              ∑ a : Fin 3, (φ_st x q).2 a * (fderiv ℂ (φ_st x) q v).1 a =
                ∑ a : Fin 3, q.2 a * v.1 a) ∧
            (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
              let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
              ∃ t' : ℂ, t' ≠ 0 ∧
                φ_st x q = f1ContactToPhase (atlasCoord C.phi (C.Q x ab1 ab2 q2) i) t'))

end ProjectiveTwistorEinsteinGerms.Cards

end
