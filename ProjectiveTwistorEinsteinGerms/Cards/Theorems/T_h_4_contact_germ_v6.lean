module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- H.4, lines 4727–4756. A jointly analytic representative of the calibrated
comparison germ in arbitrary visible Darboux charts has a joint analytic
inverse and nonvanishing contact factor at the moving mark. The chart labels
need not be the representatives used by the comparison. -/
def T_h_4_contact_germ_v6 : Prop :=
  ∀ {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S : E → CalibratedAffineTuple ι) (T : E → CalibratedAffineTuple κ)
    (i : ι) (j : κ) (p : E) (h : E → CalibratedAffineHom ι κ)
    (Φ : E → P9Pt → P9Pt) (y : E → P9Pt),
    AnalyticAt ℂ y p →
    AnalyticAt ℂ (fun x : E × P9Pt => Φ x.1 x.2) (p,y p) →
    (∀ᶠ q in 𝓝 p, IsCalibratedAffineComparison (S q) (T q) (h q) ∧
      IsSkyIncidence (S q).U (S q).O (S q).phi (S q).alpha (S q).c (S q).Q ∧
      IsSkyIncidence (T q).U (T q).O (T q).phi (T q).alpha (T q).c (T q).Q ∧
      h4IsDarbouxCalibratedAffine (S q) ∧ h4IsDarbouxCalibratedAffine (T q) ∧
      ∀ᶠ x in 𝓝 (y q), AtlasMapsTo (S q).O (S q).phi (T q).O (T q).phi
        (h q).Vsrc (h q).f (i,x) (j,Φ q x)) →
    ∃ (Ψ : E → P9Pt → P9Pt) (c : E → P9Pt → ℂ),
      AnalyticAt ℂ (fun x : E × P9Pt => Ψ x.1 x.2) (p,Φ p (y p)) ∧
      AnalyticAt ℂ (fun x : E × P9Pt => c x.1 x.2) (p,y p) ∧ c p (y p) ≠ 0 ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,y p), ∀ v,
        p81ContactForm (Φ x.1 x.2) (fderiv ℂ (Φ x.1) x.2 v) = c x.1 x.2 * p81ContactForm x.2 v) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,y p), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,Φ p (y p)), Φ x.1 (Ψ x.1 x.2) = x.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
