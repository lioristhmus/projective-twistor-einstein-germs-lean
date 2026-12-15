module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

/-!
# Lemma H.2: Actual Local Contact Quantization, Contractible Comparison Groupoid,
and Logarithmic Parameter Generators (`T_h_2_local_contact_quantization_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Lemma H.2 (the v1.1 manuscript, L4577–4640):

1. **Contact translation `T_a` and exact half-density lift (`eq:gg-qct-contact-translation`)**.
2. **Weighted leading decomposition `Φ = T_a ∘ S ∘ R`, `CSp_4(ℂ)` connectedness & compact finite
   reference cover (via Cayley rational paths), and weighted path `R_s = δ_s^{-1} R δ_s`
   (`eq:gg-qct-weighted-leading`, `eq:gg-qct-weighted-path`)**.
3. **Actual local quantization of holomorphic contact germ families (composing Parts 1, 2a–2d
   via the sound `T_f_4` pathwise Hamiltonian tube-flow contract `H2QuantTransportContract`) and
   contractible normalized comparison groupoid with uniform Gevrey-1 bounds and uniqueness of
   `P`, `U21`, and `Ucomp` (via the sound `T_f_8` contract `H2RelInnerContract`)**.
4. **Passive parameter generator `A_μ(t)` (`eq:gg-qct-passive-generator`) with derived skewness,
   joint analyticity, Cauchy parameter-gap bound, parameter-dependent translation & product
   generator laws (L4632), and given-comparison generator `A_s^φ = P_s' P_s^{-1} + Ad(P_s) A_s^k`
   (`eq:gg-qct-given-generator`) with nontrivial `exp(s p_0^{-1})` witness**.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators Matrix

/-- Lemma H.2 (manuscript L4577–4640): contact translation and exact half-density lift,
weighted leading decomposition `Φ = T_a ∘ S ∘ R`, `CSp_4(ℂ)` transvection connectedness and
compact Cayley finite reference cover, weighted path `R_s = δ_s^{-1} R δ_s` analyticity and
multiplier margin, sound pathwise local quantization of holomorphic contact families, contractible
normalized comparison groupoid with uniqueness & uniform Gevrey-1 bounds, and passive/translation/
product/given-comparison skew logarithmic generators with explicit nontrivial witness. -/
def T_h_2_local_contact_quantization_v1 : Prop :=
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
  -- (2d) Nonlinear weighted path R_s = δ_s^{-1} R δ_s (eq:gg-qct-weighted-path):
  --      R_0 = id, R_1 = R, positive s-powers, joint analytic convergence of R_s and (RInv)_s,
  --      and common unit multiplier margin ‖μ(δ_s x)‖ ≥ 1/2.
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
  -- (3a) Sound pathwise local quantization of holomorphic contact germ families Φ_μ = T_{a(μ)} ∘ S_μ ∘ R_μ
  --      composing Parts (1), (2a–2d) through the T_f_4 classical tube-flow contract H2QuantTransportContract.
  (H2QuantTransportContract →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (μ0 : E) (r0 : ℝ)
      (Phi PhiInv : E → H2ContactPt → H2ContactPt) (c : E → H2ContactPt → ℂ),
      IsOpen Ω_μ → μ0 ∈ Ω_μ → 0 < r0 →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => PhiInv p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (Phi μ0 0) r0) →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) →
      c μ0 0 ≠ 0 →
      (∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0,
        ∀ v : H2ContactPt, h2Alpha (Phi μ x) (fderiv ℂ (Phi μ) x v) = c μ x * h2Alpha x v) →
      (∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, (0 : H2ContactPt)),
        PhiInv p.1 (Phi p.1 p.2) = p.2) →
      (∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, Phi μ0 0),
        Phi p.1 (PhiInv p.1 p.2) = p.2) →
      ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
        IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
        0 < r_rev ∧ r_rev ≤ r_src ∧ 0 < r_inv ∧ r_inv ≤ r_tgt ∧
        let U_src := h2ConicTube (Phi μ0 0) r_src
        let U_tgt := h2ConicTube 0 r_tgt
        let U_rev := h2ConicTube (Phi μ0 0) r_rev
        let U_inv := h2ConicTube 0 r_inv
        let E_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun μ f q =>
          f (f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y)))
            (fun y => c μ (p9ToH2Pt y)) q)
        let EInv_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun μ f q =>
          f (f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y)))
            (fun y => (c μ (PhiInv μ (p9ToH2Pt y)))⁻¹) q)
        (∀ μ ∈ Ω', f1IsLocalOpMap U_src U_tgt (k μ) (E_cl μ)) ∧
        (∀ μ ∈ Ω', f1IsLocalOpMap U_rev U_inv (k μ) (E_cl μ)) ∧
        (∀ μ ∈ Ω', f1IsLocalOpMap U_tgt U_rev (kInv μ) (EInv_cl μ)) ∧
        (∀ (m : ℤ) (P : E → F1ZSym),
          h2FamilyIsAnalytic m Ω' U_src P →
          h2FamilyIsAnalytic m Ω' U_tgt (fun μ => k μ (P μ))) ∧
        (∀ (m : ℤ) (P : E → F1ZSym),
          h2FamilyIsAnalytic m Ω' U_rev P →
          h2FamilyIsAnalytic m Ω' U_inv (fun μ => k μ (P μ))) ∧
        (∀ (m : ℤ) (P : E → F1ZSym),
          h2FamilyIsAnalytic m Ω' U_tgt P →
          h2FamilyIsAnalytic m Ω' U_rev (fun μ => kInv μ (P μ))) ∧
        (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
          f1ZEqOn U_rev (kInv μ (k μ P)) P) ∧
        (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_tgt P →
          f1ZEqOn U_inv (k μ (kInv μ P)) P)) ∧
  -- (3b) Contractible normalized comparison groupoid & finite coherence diagrams on nested tubes
  --      Urev ⊆ Usrc, Uinv ⊆ Utgt (matching Part 3a directly) via H2RelInnerContract (T_f_8).
  (H2RelInnerContract →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (Usrc Utgt Urev Uinv : Set F1PhasePt)
      (k kInv : E → F1ZSym → F1ZSym)
      (E_cl EInv_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
      IsOpen Ω_μ → IsOpen Usrc → f1IsConic Usrc → Usrc ⊆ f1ConicSector →
      IsOpen Utgt → f1IsConic Utgt → Utgt ⊆ f1ConicSector →
      IsOpen Urev → f1IsConic Urev → Urev ⊆ Usrc →
      IsOpen Uinv → f1IsConic Uinv → Uinv ⊆ Utgt →
      (∀ μ ∈ Ω_μ, f1IsLocalOpMap Usrc Utgt (k μ) (E_cl μ)) →
      (∀ μ ∈ Ω_μ, f1IsLocalOpMap Urev Uinv (k μ) (E_cl μ)) →
      (∀ μ ∈ Ω_μ, f1IsLocalOpMap Utgt Urev (kInv μ) (EInv_cl μ)) →
      (∀ μ ∈ Ω_μ, ∀ m P, f1ZIsAnalytic m Usrc P → f1ZEqOn Urev (kInv μ (k μ P)) P) →
      (∀ μ ∈ Ω_μ, ∀ m P, f1ZIsAnalytic m Utgt P → f1ZEqOn Uinv (k μ (kInv μ P)) P) →
      (∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_μ Usrc P → h2FamilyIsAnalytic m Ω_μ Utgt (fun μ => k μ (P μ))) →
      (∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_μ Urev P → h2FamilyIsAnalytic m Ω_μ Uinv (fun μ => k μ (P μ))) →
      (∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_μ Utgt P → h2FamilyIsAnalytic m Ω_μ Urev (fun μ => kInv μ (P μ))) →
      -- Existence, joint holomorphy, uniform Gevrey-1 bounds for P & P^* on Uinv, and uniqueness
      (∀ phi : E → F1ZSym → F1ZSym,
        (∀ μ ∈ Ω_μ, f1IsLocalOpMap Usrc Utgt (phi μ) (E_cl μ)) →
        (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ Urev → IsOpen V → f1IsConic V →
          f1IsStructuredLocalAuto V (h2LeftQuot (kInv μ) (phi μ))) →
        (∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_μ Utgt (fun μ => phi μ (f1ZCoordY i))) →
        ∃ P : E → F1ZSym,
          h2FamilyIsAnalytic 0 Ω_μ Uinv P ∧
          h2FamilyIsAnalytic 0 Ω_μ Uinv (fun μ => f1ZAdjoint 0 (P μ)) ∧
          ∀ μ ∈ Ω_μ,
            f1FirstUnitClass Uinv (P μ) ∧
            f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
            f1ZEqOn Uinv (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
            (∀ m A, f1ZIsAnalytic m Usrc A →
              f1ZEqOn Uinv (phi μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) (k μ A)) (f1ZAdjoint 0 (P μ)))) ∧
            (∀ P' : F1ZSym,
              f1ZIsAnalytic 0 Uinv P' → f1FirstUnitClass Uinv P' →
              f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 P') P') f1ZOne →
              (∀ m A, f1ZIsAnalytic m Urev A →
                f1ZEqOn Uinv
                  (f1ZProd m 0 (f1ZProd 0 m P' (k μ A)) (f1ZAdjoint 0 P'))
                  (f1ZProd m 0 (f1ZProd 0 m (P μ) (k μ A)) (f1ZAdjoint 0 (P μ)))) →
              f1ZEqOn Uinv P' (P μ))) ∧
      -- Pairwise comparison U21 = P2 P1^*: uniqueness, identity, inverse, and triangle coherence
      (∀ (phi1 phi2 phi3 : E → F1ZSym → F1ZSym) (P1 P2 P3 : E → F1ZSym),
        (∀ μ ∈ Ω_μ,
          f1ZIsAnalytic 0 Uinv (P1 μ) ∧ f1FirstUnitClass Uinv (P1 μ) ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P1 μ)) (P1 μ)) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (P1 μ) (f1ZAdjoint 0 (P1 μ))) f1ZOne ∧
          f1ZIsAnalytic 0 Uinv (P2 μ) ∧ f1FirstUnitClass Uinv (P2 μ) ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P2 μ)) (P2 μ)) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (P2 μ) (f1ZAdjoint 0 (P2 μ))) f1ZOne ∧
          f1ZIsAnalytic 0 Uinv (P3 μ) ∧ f1FirstUnitClass Uinv (P3 μ) ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P3 μ)) (P3 μ)) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P3 μ))) f1ZOne ∧
          ∀ m A, f1ZIsAnalytic m Urev A →
            f1ZEqOn Uinv (phi1 μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P1 μ) (k μ A)) (f1ZAdjoint 0 (P1 μ))) ∧
            f1ZEqOn Uinv (phi2 μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P2 μ) (k μ A)) (f1ZAdjoint 0 (P2 μ))) ∧
            f1ZEqOn Uinv (phi3 μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P3 μ) (k μ A)) (f1ZAdjoint 0 (P3 μ)))) →
        ∀ μ ∈ Ω_μ,
          let U21 : F1ZSym := f1ZProd 0 0 (P2 μ) (f1ZAdjoint 0 (P1 μ))
          let U32 : F1ZSym := f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P2 μ))
          let U31 : F1ZSym := f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P1 μ))
          let U12 : F1ZSym := f1ZProd 0 0 (P1 μ) (f1ZAdjoint 0 (P2 μ))
          f1ZIsAnalytic 0 Uinv U21 ∧ f1FirstUnitClass Uinv U21 ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U21) U21) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 U21 (f1ZAdjoint 0 U21)) f1ZOne ∧
          (∀ m A, f1ZIsAnalytic m Urev A →
            f1ZEqOn Uinv (phi2 μ A) (f1ZProd m 0 (f1ZProd 0 m U21 (phi1 μ A)) (f1ZAdjoint 0 U21))) ∧
          (∀ U' : F1ZSym,
            f1ZIsAnalytic 0 Uinv U' → f1FirstUnitClass Uinv U' →
            f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U') U') f1ZOne →
            (∀ m A, f1ZIsAnalytic m Urev A →
              f1ZEqOn Uinv (phi2 μ A) (f1ZProd m 0 (f1ZProd 0 m U' (phi1 μ A)) (f1ZAdjoint 0 U'))) →
            f1ZEqOn Uinv U' U21) ∧
          (∀ U' : F1ZSym,
            f1ZIsAnalytic 0 Uinv U' → f1FirstUnitClass Uinv U' →
            f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U') U') f1ZOne →
            (∀ m A, f1ZIsAnalytic m Urev A →
              f1ZEqOn Uinv (phi1 μ A) (f1ZProd m 0 (f1ZProd 0 m U' (phi1 μ A)) (f1ZAdjoint 0 U'))) →
            f1ZEqOn Uinv U' f1ZOne) ∧
          f1ZEqOn Uinv (f1ZAdjoint 0 U21) U12 ∧
          f1ZEqOn Uinv (f1ZProd 0 0 U32 U21) U31) ∧
      -- Horizontal composition coherence with uniqueness of Ucomp
      (∀ (μ : E) (U3 : Set F1PhasePt) (psi1 psi1Inv psi2 : F1ZSym → F1ZSym)
          (E2 E2Inv : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (U1 U2 : F1ZSym),
        μ ∈ Ω_μ → IsOpen U3 → f1IsConic U3 → U3 ⊆ f1ConicSector →
        f1IsLocalOpMap Uinv U3 psi1 E2 →
        f1IsLocalOpMap U3 Utgt psi1Inv E2Inv →
        (∀ m P, f1ZIsAnalytic m U3 P → f1ZEqOn U3 (psi1 (psi1Inv P)) P) →
        f1ZIsAnalytic 0 Uinv U1 → f1FirstUnitClass Uinv U1 →
        f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U1) U1) f1ZOne →
        f1ZEqOn Uinv (f1ZProd 0 0 U1 (f1ZAdjoint 0 U1)) f1ZOne →
        f1ZIsAnalytic 0 U3 U2 → f1FirstUnitClass U3 U2 →
        f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 U2) U2) f1ZOne →
        f1ZEqOn U3 (f1ZProd 0 0 U2 (f1ZAdjoint 0 U2)) f1ZOne →
        (∀ m A, f1ZIsAnalytic m Uinv A →
          f1ZEqOn U3 (psi2 A) (f1ZProd m 0 (f1ZProd 0 m U2 (psi1 A)) (f1ZAdjoint 0 U2))) →
        let Ucomp : F1ZSym := f1ZProd 0 0 U2 (psi1 U1)
        f1ZIsAnalytic 0 U3 Ucomp ∧ f1FirstUnitClass U3 Ucomp ∧
        f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 Ucomp) Ucomp) f1ZOne ∧
        f1ZEqOn U3 (f1ZProd 0 0 Ucomp (f1ZAdjoint 0 Ucomp)) f1ZOne ∧
        (∀ m A, f1ZIsAnalytic m Urev A →
          f1ZEqOn U3
            (psi2 (f1ZProd m 0 (f1ZProd 0 m U1 (k μ A)) (f1ZAdjoint 0 U1)))
            (f1ZProd m 0 (f1ZProd 0 m Ucomp (psi1 (k μ A))) (f1ZAdjoint 0 Ucomp))) ∧
        (∀ U' : F1ZSym,
          f1ZIsAnalytic 0 U3 U' → f1FirstUnitClass U3 U' →
          f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 U') U') f1ZOne →
          (∀ m A, f1ZIsAnalytic m Urev A →
            f1ZEqOn U3
              (psi2 (f1ZProd m 0 (f1ZProd 0 m U1 (k μ A)) (f1ZAdjoint 0 U1)))
              (f1ZProd m 0 (f1ZProd 0 m U' (psi1 (k μ A))) (f1ZAdjoint 0 U'))) →
          f1ZEqOn U3 U' Ucomp))) ∧
  -- (4a) Holomorphic Duhamel primitive with uniform Gevrey-1 bounds, Cauchy parameter-gap bound,
  --      passive parameter generator A_μ(t) (deriving skewness & commutator deriv from hDuh.2),
  --      and parameter-dependent translation & product generator laws (L4632).
  ((∀ (R : ℝ) (U : Set F1PhasePt) (m : ℤ) (g : ℂ → F1ZSym),
      0 < R → h2FamilyIsAnalytic m (Metric.ball (0 : ℂ) R) U g →
      ∃ I : ℂ → F1ZSym,
        f1ZEqOn U (I 0) f1ZZero ∧
        h2FamilyIsAnalytic m (Metric.ball (0 : ℂ) R) U I ∧
        (∀ t ∈ Metric.ball (0 : ℂ) R, ∀ d : ℤ, ∀ q ∈ U,
          HasDerivAt (fun u => I u d q.1 q.2) (g t d q.1 q.2) t)) ∧
   (∀ (D_t Ω_μ : Set ℂ) (U K : Set F1PhasePt) (S_t : Set ℂ) (μ0 : ℂ) (r_μ M A : ℝ)
      (B : ℂ → ℂ → F1ZSym),
      IsOpen D_t → IsOpen Ω_μ → IsOpen U → f1IsConic U → 0 < r_μ →
      S_t ⊆ D_t → Metric.closedBall μ0 r_μ ⊆ Ω_μ → K ⊆ U →
      h2FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => B x.1 x.2) →
      f1DropHasUniformGevrey (S_t ×ˢ Metric.closedBall μ0 r_μ) K
        (fun x : ℂ × ℂ => f1ToDrop 1 (B x.1 x.2)) M A →
      let dB : ℂ → F1ZSym := fun t d y p => deriv (fun μ => B t μ d y p) μ0
      f1DropHasUniformGevrey S_t K (fun t => f1ToDrop 1 (dB t)) (M / r_μ) A) ∧
   (∀ (R : ℝ) (U : Set F1PhasePt)
      (k kInv : ℂ → F1ZSym → F1ZSym)
      (B dB I : ℂ → F1ZSym)
      (dkMu : ℂ → F1ZSym → F1ZSym)
      (E EInv : ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
      0 < R → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      (∀ t ∈ Metric.ball (0 : ℂ) R,
        f1IsLocalOpMap U U (k t) (E t) ∧
        f1IsLocalOpMap U U (kInv t) (EInv t) ∧
        (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (kInv t (k t P)) P) ∧
        (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (k t (kInv t P)) P) ∧
        f1ZIsAnalytic 1 U (B t) ∧
        f1ZIsAnalytic 1 U (dB t) ∧
        f1ZEqOn U (f1ZAdjoint 1 (dB t)) (f1ZSmul (-1) (dB t))) →
      h2FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R) U I →
      h2IsDuhamelPrim (Metric.ball (0 : ℂ) R) U kInv dB I →
      (∀ m P, f1ZIsAnalytic m U P →
        f1ZEqOn U (dkMu 0 P) f1ZZero ∧
        (∀ t ∈ Metric.ball (0 : ℂ) R, f1ZIsAnalytic m U (dkMu t P)) ∧
        ∃ Wderiv : ℂ → F1ZSym,
          (∀ t ∈ Metric.ball (0 : ℂ) R, f1ZIsAnalytic m U (Wderiv t)) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ d : ℤ, ∀ q ∈ U,
            HasDerivAt (fun u => dkMu u P d q.1 q.2)
              (f1ZAdd (f1ZComm 1 m (dB t) (k t P)) (f1ZComm 1 m (B t) (dkMu t P)) d q.1 q.2) t ∧
            HasDerivAt (fun u => kInv u (dkMu u P) d q.1 q.2) (Wderiv t d q.1 q.2) t ∧
            HasDerivAt (fun u => k u (kInv u (dkMu u P)) d q.1 q.2)
              (f1ZAdd (f1ZComm 1 m (B t) (k t (kInv t (dkMu t P)))) (k t (Wderiv t)) d q.1 q.2) t) →
      let Amu : ℂ → F1ZSym := h2PassiveGenerator k I
      f1ZEqOn U (Amu 0) f1ZZero ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R,
        f1ZIsAnalytic 1 U (Amu t) ∧
        f1ZEqOn U (f1ZAdjoint 1 (I t)) (f1ZSmul (-1) (I t)) ∧
        f1ZEqOn U (f1ZAdjoint 1 (Amu t)) (f1ZSmul (-1) (Amu t)) ∧
        ∀ m Q, f1ZIsAnalytic m U Q →
          f1ZEqOn U (dkMu t (kInv t Q)) (f1ZComm 1 m (Amu t) Q))) ∧
   -- Parameter-dependent contact translation generator law & finite product generator law (L4632)
   (∀ (D : Set ℂ) (a a' : ℂ → H2ContactPt) (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen D → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      (∀ s ∈ D, HasDerivAt a (a' s) s) →
      f1ZIsAnalytic m U P →
      ∀ s ∈ D,
        let Atrans : F1ZSym := h2ContactTransGen (a s) (a' s)
        let V : Set F1PhasePt := h2ContactTransPhase (a s) ⁻¹' U
        f1ZIsAnalytic 1 V Atrans ∧
        f1ZEqOn V (f1ZAdjoint 1 Atrans) (f1ZSmul (-1) Atrans) ∧
        ∀ d : ℤ, ∀ q ∈ V,
          HasDerivAt (fun u => h2ContactTransOpLift (a u) P d q.1 q.2)
            (f1ZComm 1 m Atrans (h2ContactTransOpLift (a s) P) d q.1 q.2) s) ∧
   (∀ (U1 U2 U3 : Set F1PhasePt) (k1 k2 : F1ZSym → F1ZSym)
      (E1 E2 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (A1 A2 : F1ZSym),
      IsOpen U1 → f1IsConic U1 → U1 ⊆ f1ConicSector →
      IsOpen U2 → f1IsConic U2 → U2 ⊆ f1ConicSector →
      IsOpen U3 → f1IsConic U3 → U3 ⊆ f1ConicSector →
      f1IsLocalOpMap U2 U3 k1 E1 → f1IsLocalOpMap U1 U2 k2 E2 →
      f1ZIsAnalytic 1 U3 A1 → f1ZEqOn U3 (f1ZAdjoint 1 A1) (f1ZSmul (-1) A1) →
      f1ZIsAnalytic 1 U2 A2 → f1ZEqOn U2 (f1ZAdjoint 1 A2) (f1ZSmul (-1) A2) →
      let A12 : F1ZSym := f1ZAdd A1 (k1 A2)
      f1ZIsAnalytic 1 U3 A12 ∧
      f1ZEqOn U3 (f1ZAdjoint 1 A12) (f1ZSmul (-1) A12) ∧
      (f1ZEqOn U2 A2 f1ZZero → f1ZEqOn U3 A12 A1) ∧
      ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P →
        f1ZEqOn U3
          (f1ZAdd (f1ZComm 1 m A1 (k1 (k2 P))) (k1 (f1ZComm 1 m A2 (k2 P))))
          (f1ZComm 1 m A12 (k1 (k2 P))))) ∧
  -- (4b) Given-comparison generator A_s^φ = P_s' P_s^{-1} + Ad(P_s) A_s^k
  --      (eq:gg-qct-given-generator): skew order ≤ -1 + skew order ≤ 1 decomposition,
  --      exact derivation law, and concrete nontrivial witness P_s = exp(s p_0^{-1}).
  ((∀ (U : Set F1PhasePt) (P Pderiv Ak : F1ZSym),
      IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      f1ZIsAnalytic 0 U P → f1FirstUnitClass U P →
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne →
      f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne →
      f1ZIsAnalytic (-1) U Pderiv →
      f1ZEqOn U
        (f1ZAdd (f1ZProd 0 0 Pderiv (f1ZAdjoint 0 P)) (f1ZProd 0 0 P (f1ZAdjoint 0 Pderiv)))
        f1ZZero →
      f1ZIsAnalytic 1 U Ak →
      f1ZEqOn U (f1ZAdjoint 1 Ak) (f1ZSmul (-1) Ak) →
      let Pinv := f1ZAdjoint 0 P
      let term1 := f1ZProd 0 0 Pderiv Pinv
      let term2 := f1ZProd 1 0 (f1ZProd 0 1 P Ak) Pinv
      let Aphi := h2GivenCompGenerator P Pinv Pderiv Ak
      f1ZIsAnalytic (-1) U term1 ∧
      f1ZEqOn U (f1ZAdjoint (-1) term1) (f1ZSmul (-1) term1) ∧
      f1ZIsAnalytic 1 U term2 ∧
      f1ZEqOn U (f1ZAdjoint 1 term2) (f1ZSmul (-1) term2) ∧
      f1ZIsAnalytic 1 U Aphi ∧
      f1ZEqOn U (f1ZAdjoint 1 Aphi) (f1ZSmul (-1) Aphi) ∧
      (∀ q ∈ U, f1Principal 1 Aphi q = f1Principal 1 Ak q) ∧
      ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U Q →
        let R := f1ZProd m 0 (f1ZProd 0 m P Q) Pinv
        f1ZEqOn U
          (f1ZAdd
            (f1ZAdd (f1ZProd m 0 (f1ZProd 0 m Pderiv Q) Pinv)
              (f1ZProd m 0 (f1ZProd 0 m P (f1ZComm 1 m Ak Q)) Pinv))
            (f1ZProd m 0 (f1ZProd 0 m P Q) (f1ZAdjoint 0 Pderiv)))
          (f1ZComm 1 m Aphi R)) ∧
   (∃ (P Pderiv : ℂ → F1ZSym) (Ak : F1ZSym),
      f1ZIsAnalytic 1 f1ConicSector Ak ∧
      f1ZEqOn f1ConicSector (f1ZAdjoint 1 Ak) (f1ZSmul (-1) Ak) ∧
      (∀ s : ℂ,
        f1ZIsAnalytic 0 f1ConicSector (P s) ∧
        f1FirstUnitClass f1ConicSector (P s) ∧
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (f1ZAdjoint 0 (P s)) (P s)) f1ZOne ∧
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (P s) (f1ZAdjoint 0 (P s))) f1ZOne ∧
        f1ZIsAnalytic (-1) f1ConicSector (Pderiv s) ∧
        (∀ d : ℤ, ∀ q ∈ f1ConicSector,
          HasDerivAt (fun u => P u d q.1 q.2) (Pderiv s d q.1 q.2) s) ∧
        f1ZEqOn f1ConicSector
          (f1ZAdd (f1ZProd 0 0 (Pderiv s) (f1ZAdjoint 0 (P s)))
            (f1ZProd 0 0 (P s) (f1ZAdjoint 0 (Pderiv s))))
          f1ZZero) ∧
      ∃ q ∈ f1ConicSector,
        f1ZProd 0 0 (Pderiv 1) (f1ZAdjoint 0 (P 1)) (-1) q.1 q.2 ≠ 0 ∧
        h2GivenCompGenerator (P 1) (f1ZAdjoint 0 (P 1)) (Pderiv 1) Ak (-1) q.1 q.2 ≠
          Ak (-1) q.1 q.2))

end ProjectiveTwistorEinsteinGerms.Cards

end
