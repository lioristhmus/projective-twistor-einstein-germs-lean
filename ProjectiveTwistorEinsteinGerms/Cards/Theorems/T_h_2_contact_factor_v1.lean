module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

/-!
# Lemma H.2 Classical Contact Factorization (`T_h_2_contact_factor_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) for Parts (1) and
(2a–2d) of Lemma H.2 (the v1.1 manuscript, L4577–4615):

1. Contact translation `T_a` and exact half-density lift (`eq:gg-qct-contact-translation`).
2. Weighted leading map `S(z, q, p) = (lam z + Q(q, p), L(q, p))` (`eq:gg-qct-weighted-leading`)
   and exact factorization `Φ = T_a ∘ S ∘ R` near `0`.
3. Transvection generation of `Sp_4(ℂ)`, global holomorphic path-connectedness of `CSp_4(ℂ)`,
   and compact finite Cayley reference cover (L4611).
4. Nonlinear weighted path `R_s = δ_s^{-1} R δ_s` (`eq:gg-qct-weighted-path`) joint analyticity,
   inversion, and common unit multiplier margin.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators Matrix

/-- Lemma H.2 Parts (1) and (2a–2d) (manuscript L4577–4615): contact translation lift,
weighted leading decomposition `Φ = T_a ∘ S ∘ R`, `CSp_4(ℂ)` transvection connectedness and
compact Cayley finite reference cover, and weighted path `R_s = δ_s^{-1} R δ_s` analyticity. -/
def T_h_2_contact_factor_v1 : Prop :=
  -- (1) Contact translation T_a (eq:gg-qct-contact-translation) and exact half-density lift.
  (∀ a : H2ContactPt,
      let aInv : H2ContactPt :=
        (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1), fun i => -a.2.1 i, fun i => -a.2.2 i)
      h2ContactTrans a 0 = a ∧
      (∀ x : H2ContactPt,
        h2ContactTrans aInv (h2ContactTrans a x) = x ∧
        h2ContactTrans a (h2ContactTrans aInv x) = x) ∧
      (∀ x : H2ContactPt, AnalyticAt ℂ (h2ContactTrans a) x) ∧
      (∀ x v : H2ContactPt,
        h2Alpha (h2ContactTrans a x) (fderiv ℂ (h2ContactTrans a) x v) = h2Alpha x v) ∧
      (∀ q : F1PhasePt,
        h2ContactTransPhase aInv (h2ContactTransPhase a q) = q ∧
        h2ContactTransPhase a (h2ContactTransPhase aInv q) = q ∧
        (h2ContactTransPhase a q).2 0 = q.2 0) ∧
      ∀ U : Set F1PhasePt, IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
        let V : Set F1PhasePt := h2ContactTransPhase a ⁻¹' U
        IsOpen V ∧ f1IsConic V ∧ V ⊆ f1ConicSector ∧
        f1IsLocalOpMap U V (h2ContactTransOpLift a) (fun f q => f (h2ContactTransPhase a q)) ∧
        (∀ m P, f1ZIsAnalytic m U P →
          f1ZEqOn U (h2ContactTransOpLift aInv (h2ContactTransOpLift a P)) P) ∧
        (∀ m P, f1ZIsAnalytic m V P →
          f1ZEqOn V (h2ContactTransOpLift a (h2ContactTransOpLift aInv P)) P)) ∧
  -- (2a) Weighted leading conformal symplectic map S(z, q, p) = (lam z + Q(q, p), L(q, p))
  --      (eq:gg-qct-weighted-leading) and uniqueness of zero-constant quadratic primitive Q.
  (∀ (lam : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ), h2IsCSp4 lam L →
      h2LeadingQuad lam L 0 = 0 ∧
      (∀ u v : Fin 4 → ℂ,
        fderiv ℂ (h2LeadingQuad lam L) u v =
          lam * (u 2 * v 0 + u 3 * v 1) -
            ((L.mulVec u) 2 * (L.mulVec v) 0 + (L.mulVec u) 3 * (L.mulVec v) 1)) ∧
      (∀ Q : (Fin 4 → ℂ) → ℂ, Differentiable ℂ Q → Q 0 = 0 →
        (∀ u v : Fin 4 → ℂ,
          fderiv ℂ Q u v =
            lam * (u 2 * v 0 + u 3 * v 1) -
              ((L.mulVec u) 2 * (L.mulVec v) 0 + (L.mulVec u) 3 * (L.mulVec v) 1)) →
        ∀ u : Fin 4 → ℂ, Q u = h2LeadingQuad lam L u) ∧
      h2WeightedLeading lam L 0 = 0 ∧
      (∀ x v : H2ContactPt,
        h2Alpha (h2WeightedLeading lam L x) (fderiv ℂ (h2WeightedLeading lam L) x v) =
          lam * h2Alpha x v) ∧
      IsUnit L.det ∧
      h2IsCSp4 lam⁻¹ L⁻¹ ∧
      ∀ x : H2ContactPt,
        h2WeightedLeading lam⁻¹ L⁻¹ (h2WeightedLeading lam L x) = x ∧
        h2WeightedLeading lam L (h2WeightedLeading lam⁻¹ L⁻¹ x) = x) ∧
  -- (2b) Exact weighted leading decomposition Φ = T_a ∘ S ∘ R near 0.
  (∀ (Phi : H2ContactPt → H2ContactPt) (mu : H2ContactPt → ℂ),
      AnalyticAt ℂ Phi 0 → AnalyticAt ℂ mu 0 → mu 0 ≠ 0 →
      (∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
        h2Alpha (Phi x) (fderiv ℂ Phi x v) = mu x * h2Alpha x v) →
      ∃ (L : Matrix (Fin 4) (Fin 4) ℂ) (R : H2ContactPt → H2ContactPt),
        h2IsCSp4 (mu 0) L ∧
        h2HasWeightedLeadingId R ∧
        (∀ᶠ x in 𝓝 (0 : H2ContactPt),
          Phi x = h2ContactTrans (Phi 0) (h2WeightedLeading (mu 0) L (R x))) ∧
        (∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
          h2Alpha (R x) (fderiv ℂ R x v) = ((mu 0)⁻¹ * mu x) * h2Alpha x v)) ∧
  -- (2c) Transvection generation of Sp_4(ℂ), global holomorphic path-connectedness of CSp_4(ℂ),
  --      local holomorphic Cayley paths in CSp_4(ℂ), and compact finite reference cover (L4611).
  ((∀ (c : ℂ) (v : Fin 4 → ℂ),
      h2SympTransvGen v * h2SympTransvGen v = 0 ∧
      h2IsSp4 (h2SympTransv c v) ∧
      h2SympTransv (-c) v * h2SympTransv c v = 1) ∧
   (∀ L : Matrix (Fin 4) (Fin 4) ℂ, h2IsSp4 L →
      ∃ ts : List (ℂ × (Fin 4 → ℂ)), L = (ts.map fun p => h2SympTransv p.1 p.2).prod) ∧
   (∀ (lam : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ), h2IsCSp4 lam L →
      ∃ (gam : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (lamPath : ℂ → ℂ),
        (∀ i j : Fin 4, AnalyticOnNhd ℂ (fun t => gam t i j) Set.univ) ∧
        AnalyticOnNhd ℂ lamPath Set.univ ∧
        gam 0 = 1 ∧ gam 1 = L ∧ lamPath 0 = 1 ∧ lamPath 1 = lam ∧
        ∀ t : ℂ, h2IsCSp4 (lamPath t) (gam t)) ∧
   (∀ K : Set (ℂ × (Fin 4 → Fin 4 → ℂ)), IsCompact K →
      (∀ p ∈ K, h2IsCSp4 p.1 (Matrix.of p.2)) →
      ∃ (n : ℕ) (ref : Fin n → ℂ × (Fin 4 → Fin 4 → ℂ))
        (U : Fin n → Set (ℂ × (Fin 4 → Fin 4 → ℂ)))
        (lamRel : Fin n → ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → ℂ)
        (LRel : Fin n → ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        (∀ k, h2IsCSp4 (ref k).1 (Matrix.of (ref k).2) ∧ IsOpen (U k)) ∧
        K ⊆ ⋃ k, U k ∧
        ∀ k,
          AnalyticOnNhd ℂ (fun p : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => lamRel k p.1 p.2)
            (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U k) ∧
          (∀ i j : Fin 4,
            AnalyticOnNhd ℂ (fun p : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => LRel k p.1 p.2 i j)
              (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U k)) ∧
          ∀ p ∈ U k, h2IsCSp4 p.1 (Matrix.of p.2) →
            lamRel k 0 p = 1 ∧ lamRel k 1 p = (ref k).1⁻¹ * p.1 ∧
            LRel k 0 p = 1 ∧ LRel k 1 p = (Matrix.of (ref k).2)⁻¹ * Matrix.of p.2 ∧
            ∀ t ∈ Metric.ball (1 / 2 : ℂ) 1, h2IsCSp4 (lamRel k t p) (LRel k t p))) ∧
  -- (2d) Nonlinear weighted path R_s = δ_s^{-1} R δ_s (eq:gg-qct-weighted-path).
  (∀ (R RInv : H2ContactPt → H2ContactPt) (mu : H2ContactPt → ℂ) (Srad : ℝ),
      1 < Srad →
      h2HasWeightedLeadingId R →
      AnalyticAt ℂ RInv 0 → RInv 0 = 0 →
      (∀ᶠ x in 𝓝 (0 : H2ContactPt), RInv (R x) = x ∧ R (RInv x) = x) →
      AnalyticAt ℂ mu 0 → mu 0 = 1 →
      (∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
        h2Alpha (R x) (fderiv ℂ R x v) = mu x * h2Alpha x v) →
      h2HasWeightedLeadingId RInv ∧
      ∃ r : ℝ, 0 < r ∧
        let Om : Set (ℂ × H2ContactPt) := Metric.ball (0 : ℂ) Srad ×ˢ Metric.ball (0 : H2ContactPt) r
        (∀ x : H2ContactPt, h2WeightedPath R 0 x = x ∧ h2WeightedPath R 1 x = R x) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath R p.1 p.2) Om ∧
        AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath RInv p.1 p.2) Om ∧
        (∃ G : ℂ × H2ContactPt → H2ContactPt, AnalyticOnNhd ℂ G Om ∧
          ∀ p ∈ Om, h2WeightedPath R p.1 p.2 - p.2 = p.1 • G p) ∧
        (∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧
          ∀ s ∈ Metric.ball (0 : ℂ) Srad, ∀ x ∈ Metric.ball (0 : H2ContactPt) r',
            h2WeightedPath RInv s (h2WeightedPath R s x) = x ∧
            h2WeightedPath R s (h2WeightedPath RInv s x) = x) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) Srad, ∀ x ∈ Metric.ball (0 : H2ContactPt) r,
          (1 / 2 : ℝ) ≤ ‖mu (h2WeightDil s x)‖ ∧
          ∀ v : H2ContactPt,
            h2Alpha (h2WeightedPath R s x) (fderiv ℂ (fun y => h2WeightedPath R s y) x v) =
              mu (h2WeightDil s x) * h2Alpha x v)) ∧
  -- (2e) Explicit-radius weighted-path analyticity on ball 0 Srad ×ˢ ball 0 (ρ / (2 max(Srad^2, Srad))).
  (∀ (R : H2ContactPt → H2ContactPt) (Srad ρ : ℝ),
      h2HasWeightedLeadingId R → 0 < Srad → 0 < ρ →
      AnalyticOnNhd ℂ R (Metric.ball (0 : H2ContactPt) ρ) →
      let r : ℝ := ρ / (2 * max (Srad ^ 2) Srad)
      let Om : Set (ℂ × H2ContactPt) := Metric.ball (0 : ℂ) Srad ×ˢ Metric.ball (0 : H2ContactPt) r
      0 < r ∧
      (∀ p ∈ Om, h2WeightDil p.1 p.2 ∈ Metric.ball (0 : H2ContactPt) ρ) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath R p.1 p.2) Om ∧
      ∃ G : ℂ × H2ContactPt → H2ContactPt, AnalyticOnNhd ℂ G Om ∧
        ∀ p ∈ Om, h2WeightedPath R p.1 p.2 - p.2 = p.1 • G p)

end ProjectiveTwistorEinsteinGerms.Cards

end
