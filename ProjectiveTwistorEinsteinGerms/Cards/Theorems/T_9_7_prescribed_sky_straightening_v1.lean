module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- The moving sky straightening on a centered contact ball in the
prescribed Darboux atlas, with both sheaf lifts and their exact local
inverses. The avoidance statement holds over the whole retained compact
central sky. -/
def T_9_7_prescribed_sky_straightening_v1 : Prop :=
  ∀ (Lam : ℂ) (n0 : ℕ) (C0 : CalibratedAffineTuple (Fin n0)),
    IsCalibratedAffineObject Lam C0 → h4IsDarbouxCalibratedAffine C0 →
    ∀ (σ : P1P1Chart) (i : Fin n0) (q_i : ℂ × ℂ),
    AtlasInChart C0.O (C0.Q 0 σ.1 σ.2 q_i) i →
    let y0 : P9Pt := atlasCoord C0.phi (C0.Q 0 σ.1 σ.2 q_i) i
    ∃ (Ω_st : Set MPt) (V' : Set H3ModQ) (rZ' rTh' ρ_st : ℝ)
      (φ_st φInv_st : MPt → F1PhasePt → F1PhasePt)
      (straight straightInv : MPt → F1ZSym → F1ZSym),
      IsOpen Ω_st ∧ (0 : MPt) ∈ Ω_st ∧
      IsOpen V' ∧ IsPreconnected V' ∧ (![q_i.1, q_i.2] : H3ModQ) ∈ V' ∧
      0 < rZ' ∧ 0 < rTh' ∧ 0 < ρ_st ∧
      Metric.ball y0 ρ_st ⊆ C0.U i ∧
      (∀ (ab1 ab2 : Bool), ∀ y ∈ Metric.ball y0 ρ_st, ∀ w : ℂ × ℂ,
        ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 1 →
        ¬ ((ab1 ≠ σ.1 → w.1 ≠ 0) ∧ (ab2 ≠ σ.2 → w.2 ≠ 0) ∧
          (![(p1p1Coord (ab1, ab2) σ w).1, (p1p1Coord (ab1, ab2) σ w).2] : H3ModQ) ∈ V') →
        ¬ AtlasSame C0.O C0.phi (i, y) (C0.Q 0 ab1 ab2 w)) ∧
      let D_st : Set F1PhasePt := {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0 ρ_st}
      ∀ x ∈ Ω_st,
        (∀ q ∈ V', AtlasInChart C0.O (C0.Q x σ.1 σ.2 (q 0, q 1)) i) ∧
        AnalyticOnNhd ℂ (φ_st x) (h3Tube V' rZ' rTh') ∧
        AnalyticOnNhd ℂ (φInv_st x) D_st ∧
        Set.MapsTo (φInv_st x) D_st (h3Tube V' rZ' rTh') ∧
        (∀ q ∈ h3Tube V' rZ' rTh', φ_st x q ∈ f1ConicSector ∧ f1PhaseToContact (φ_st x q) ∈ C0.U i ∧
          φInv_st x (φ_st x q) = q) ∧
        (∀ w ∈ D_st, φ_st x (φInv_st x w) = w) ∧
        (∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 →
          φ_st x (q.1, c • q.2) = ((φ_st x q).1, c • (φ_st x q).2)) ∧
        (∀ w ∈ D_st, ∀ c : ℂ, c ≠ 0 →
          φInv_st x (w.1, c • w.2) = ((φInv_st x w).1, c • (φInv_st x w).2)) ∧
        (∀ q ∈ h3Tube V' rZ' rTh', ∀ v : F1PhasePt,
          ∑ a : Fin 3, (φ_st x q).2 a * (fderiv ℂ (φ_st x) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
        (∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set,
          let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
          ∃ t' : ℂ, t' ≠ 0 ∧ φ_st x q = f1ContactToPhase (atlasCoord C0.phi (C0.Q x σ.1 σ.2 q2) i) t') ∧
        f1IsSheafLocalOpMap D_st (h3Tube V' rZ' rTh') (straight x) (φ_st x) ∧
        f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') D_st (straightInv x) (φInv_st x) ∧
        (∀ V_s V_t V_r : Set F1PhasePt,
          IsOpen V_s → f1IsConic V_s → V_s ⊆ D_st →
          IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube V' rZ' rTh' →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
          Set.MapsTo (φ_st x) V_t V_s → Set.MapsTo (φInv_st x) V_r V_t →
          ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (straightInv x (straight x P)) P) ∧
        (∀ V_t V_r V_i : Set F1PhasePt,
          IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube V' rZ' rTh' →
          IsOpen V_r → f1IsConic V_r → V_r ⊆ D_st →
          IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
          Set.MapsTo (φInv_st x) V_r V_t → Set.MapsTo (φ_st x) V_i V_r →
          ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight x (straightInv x P)) P)
end ProjectiveTwistorEinsteinGerms.Cards

end
