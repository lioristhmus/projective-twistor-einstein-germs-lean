module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


open Metric

/-- Choose one finite set of conic windows over a neighbourhood of the
full compact parameter set. Every fibre uses the same angular labels, and
every point of its marked ball has the prescribed local equivalences. -/
def T_h_1_uniform_straightened_cover_v1 : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]
    (M Ω : Set F) (δ r : ℝ)
    (V : Set P9Pt) (Y : K5Chart → F × MPt → ℂ × ℂ → P9Pt),
    let c := fun q : ℂ × ℂ => (![0,0,q.1,0,q.2] : P9Pt)
    let I := closedBall (0 : ℂ × ℂ) 1
    let J := closedBall (0 : ℂ × ℂ) r
    let E := Ω ×ˢ ball (0 : MPt) δ
    IsCompact M → IsOpen Ω → M ⊆ Ω → 0 < δ → 1 < r → IsOpen V → MapsTo c I V →
    (∀ i, AnalyticOnNhd ℂ (fun t => Y i t.1 t.2) (E ×ˢ J)) →
    (∀ i, ∀ s ∈ M, ∀ q ∈ J, Y i (s,0) q = c q) →
    (∀ i, ∀ t ∈ E, ∀ v : K5Dir, (v 0,v 1) ∈ J →
      ∀ w : K5Dir, h2Alpha (p9ToH2Pt (Y i t (v 0,v 1)))
        (fderiv ℂ (fun z : K5Dir => p9ToH2Pt (Y i t (z 0,z 1))) v w) = 0) →
    ∃ (n : ℕ) (ref : Fin n → K5Chart) (U : Fin n → Set P9Pt)
        (K : Fin n → Set (ℂ × ℂ)) (A : Set F) (d : ℝ),
      IsOpen A ∧ M ⊆ A ∧ A ⊆ Ω ∧ 0 < d ∧ d ≤ δ ∧
      (∀ i, ∀ q ∈ I, ∃ j, ref j = i ∧ q ∈ K j) ∧
      (∀ j, IsOpen (U j) ∧ U j ⊆ V ∧ IsCompact (K j) ∧ K j ⊆ I ∧
        ∀ t ∈ A ×ˢ ball (0 : MPt) d, MapsTo (Y (ref j) t) (K j) (U j)) ∧
      ∀ s ∈ A, ∀ j,
    ∃ (V : Set H3ModQ) (rZ rTh : ℝ)
       (φ ψ : MPt → F1PhasePt → F1PhasePt)
       (st stI : MPt → F1ZSym → F1ZSym),
      let T := h3Tube V rZ rTh
      let D := {z ∈ f1ConicSector | f1PhaseToContact z ∈ U j}
      IsOpen V ∧ IsPreconnected V ∧ 0 < rZ ∧ 0 < rTh ∧
      ∀ t ∈ ball (0 : MPt) d,
      (∀ q ∈ Metric.closedBall (0 : ℂ × ℂ) r, Y (ref j) (s,t) q ∈ U j → (![q.1, q.2] : H3ModQ) ∈ V) ∧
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
        ∃ t' : ℂ, t' ≠ 0 ∧ φ t q = f1ContactToPhase (Y (ref j) (s,t) q2) t') ∧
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
