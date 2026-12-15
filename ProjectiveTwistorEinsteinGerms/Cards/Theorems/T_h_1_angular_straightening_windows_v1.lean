module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


open Metric

/-- In a neighbourhood of a central direction, straighten every member on
a common model tube. Its inverse admits the entire cone of a small contact
window. No other part of the compact angular chart enters this window. -/
def T_h_1_angular_straightening_windows_v1 : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] [CompleteSpace A]
    (E : Set A) (r : ℝ) (Y : A → ℂ × ℂ → P9Pt) (p : A) (q : ℂ × ℂ),
    let J := closedBall (0 : ℂ × ℂ) r
    let c := fun w : ℂ × ℂ => (![0,0,w.1,0,w.2] : P9Pt)
    IsOpen E → p ∈ E → q ∈ ball (0 : ℂ × ℂ) r →
    AnalyticOnNhd ℂ (fun t => Y t.1 t.2) (E ×ˢ J) →
    (∀ w ∈ J, Y p w = c w) →
    (∀ t ∈ E, ∀ v : K5Dir, (v 0,v 1) ∈ J →
      ∀ w : K5Dir, h2Alpha (p9ToH2Pt (Y t (v 0,v 1)))
        (fderiv ℂ (fun z : K5Dir => p9ToH2Pt (Y t (z 0,z 1))) v w) = 0) →
    ∃ W : Set A, IsOpen W ∧ p ∈ W ∧ W ⊆ E ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ U : Set P9Pt, U ⊆ ball (c q) ρ →
    ∃ (V : Set H3ModQ) (rZ rTh : ℝ)
       (φ ψ : A → F1PhasePt → F1PhasePt)
       (st stI : A → F1ZSym → F1ZSym),
      let T := h3Tube V rZ rTh
      let D := {z ∈ f1ConicSector | f1PhaseToContact z ∈ U}
      IsOpen V ∧ IsPreconnected V ∧ 0 < rZ ∧ 0 < rTh ∧
      ∀ t ∈ W,
      (∀ q ∈ J, Y t q ∈ U → (![q.1, q.2] : H3ModQ) ∈ V) ∧
      AnalyticOnNhd ℂ (φ t) (T) ∧
      AnalyticOnNhd ℂ (ψ t) D ∧
      Set.MapsTo (ψ t) D (T) ∧
      (∀ q ∈ T,
        φ t q ∈ f1ConicSector ∧ ψ t (φ t q) = q) ∧
      (∀ w ∈ D, φ t (ψ t w) = w) ∧
      (∀ q ∈ T, ∀ c : ℂ, c ≠ 0 →
        φ t (q.1, c • q.2) = ((φ t q).1, c • (φ t q).2)) ∧
      (∀ w ∈ D, ∀ c : ℂ, c ≠ 0 →
        ψ t (w.1, c • w.2) = ((ψ t w).1, c • (ψ t w).2)) ∧
      (∀ q ∈ T, ∀ v : F1PhasePt,
        ∑ m : Fin 3, (φ t q).2 m * (fderiv ℂ (φ t) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
      (∀ q ∈ T ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧ φ t q = f1ContactToPhase (Y t q2) t') ∧
      f1IsSheafLocalOpMap D (T)
        (st t) (φ t) ∧
      f1IsSheafLocalOpMap (T) D
        (stI t) (ψ t) ∧
      (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ D →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ T →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (φ t) V_t V_s → Set.MapsTo (ψ t) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (stI t (st t P)) P) ∧
      (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ T →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ D →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (ψ t) V_r V_t → Set.MapsTo (φ t) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (st t (stI t P)) P)

end ProjectiveTwistorEinsteinGerms.Cards
end
