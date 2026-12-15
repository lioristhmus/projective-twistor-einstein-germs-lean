module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Agreement of the two actual phase words of H.4. The atlas
condition is only a fibre germ at a moving point, and the chosen
domains of the physical comparison need not contain a uniform ball. -/
def T_h_4_mixed_phase_square_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (S : D → CalibratedAffineTuple ι) (Z : D → CalibratedAffineTuple κ)
    (i j : ι) (c d : κ) (h : D → CalibratedAffineHom ι κ)
    (F G : D → P9Pt → P9Pt) (u v : D → P9Pt → ℂ)
    (p : D) (z : D → F1PhasePt),
    let y := fun t => f1PhaseToContact (z t)
    let w := fun t => (S t).phi i j (y t)
    let A := fun t => f1ContactSymplect ((S t).phi i j) ((S t).c i j)
    let B := fun t => f1ContactSymplect ((Z t).phi c d) ((Z t).c c d)
    let P := fun t => f1ContactSymplect (F t) (u t)
    let Q := fun t => f1ContactSymplect (G t) (v t)
    ContinuousAt z p →
    AnalyticAt ℂ (fun a : D × F1PhasePt => B a.1 (P a.1 a.2)) (p,z p) →
    AnalyticAt ℂ (fun a : D × F1PhasePt => Q a.1 (A a.1 a.2)) (p,z p) →
    (∀ᶠ t in 𝓝 p, z t ∈ f1ConicSector ∧ y t ∈ (S t).O i j ∧
      IsCalibratedAffineComparison (S t) (Z t) (h t) ∧
      IsSkyIncidence (S t).U (S t).O (S t).phi (S t).alpha (S t).c (S t).Q ∧
      IsSkyIncidence (Z t).U (Z t).O (Z t).phi (Z t).alpha (Z t).c (Z t).Q ∧
      h4IsDarbouxCalibratedAffine (S t) ∧ h4IsDarbouxCalibratedAffine (Z t) ∧
      (∀ᶠ x in 𝓝 (y t), AtlasMapsTo (S t).O (S t).phi (Z t).O (Z t).phi
        (h t).Vsrc (h t).f (i,x) (c,F t x) ∧ u t x ≠ 0 ∧
        ∀ r, p81ContactForm (F t x) (fderiv ℂ (F t) x r) = u t x * p81ContactForm x r) ∧
      ∀ᶠ x in 𝓝 (w t), AtlasMapsTo (S t).O (S t).phi (Z t).O (Z t).phi
        (h t).Vsrc (h t).f (j,x) (d,G t x) ∧
        ∀ r, p81ContactForm (G t x) (fderiv ℂ (G t) x r) = v t x * p81ContactForm x r) →
    ∀ᶠ a : D × F1PhasePt in 𝓝 (p,z p), B a.1 (P a.1 a.2) = Q a.1 (A a.1 a.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
