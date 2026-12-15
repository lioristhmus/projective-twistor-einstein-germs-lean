module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_source_affine_comparison

/-!
# Proposition F.2, Moyal Third-Order Defect, and Unit Neutralization vs. Torsor Cocycle
(`T_f_2_first_unit_torsor_and_moyal_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Proposition F.2 and §F.3 (manuscript lines 3872–3948):

1. **First negative-order unit sheaf `𝒰₁` (`eq:gg-op-first-units`)**:
   `F_{-2}` is a two-sided ideal of `F_0` (but not of the full operator algebra `ℰ`), and
   `𝒰₁ = {1 + Ā : Ā ∈ F_{-1}/F_{-2}} ⊂ (F_0/F_{-2})^\times` is isomorphic as a sheaf of
   abelian groups to `𝓛^{-1}` via `f1UnitOfNeg1` / `f1UnitLog`.
2. **Trivial action of normalized order-zero inner conjugations**:
   Every normalized order-zero unit `W ∈ 1 + F_{-1}` acts trivially on `𝒰₁` by conjugation
   (`[W, P] ∈ F_{-2}`, `W ∘ P ∘ W^{-1} ≡ P (mod F_{-2})`).
3. **Exact identification with Proposition 5.7 calibrated affine transport (`eq:gg-op-affine-transport`)**:
   Contact symplectization `t_i ∘ Φ_{ij} = c_{ij}^{-1} t_j` induces literally `τ_i = c_{ij}^{-1} τ_j + a_{ij}`
   (`p57AffineMap`), exact moving-argument cocycle `a_{ik} = a_{ij} ∘ Φ_{jk} + (c_{ij}^{-1} ∘ Φ_{jk}) a_{jk}`,
   and exact inverses matching `P81SourceComparison.comp` and `P81SourceComparison.inverse`.
4. **Infinitesimal action `{t h, t^{-1} a}_can = t^{-1}(X_h a + r_h a)` (`eq:gg-op-unit-action`),
   §8.1 external semidirect bracket (`p81AffineBracketTranslation`), and skew-section independence**:
   Any two skew-adjoint order-one lifts of the same degree-one symbol differ by an element of
   `F_{-1}` and induce the exact same bracket action on `𝒰₁`.
5. **Explicit Moyal third-order commutator defect (`eq:gg-op-moyal-example`–`eq:gg-op-moyal-defect`)**:
   The degree-`-1` piece of the Weyl commutator `[H, K]_W` is `Π³(H, K) / 24` (`f1Moyal3`),
   and for `H = -4 a³ p₁ / ζ`, `K = -4 ζ (a p₀ + b p₁ + ζ p₂)³ / (p₀ p₁)` on `b = p₂ = 0`,
   the four explicit third derivatives match `eq:gg-op-moyal-derivatives` and
   `Π³(H, K) / 24 = 48 a³ / p₀ ≠ 0`.
6. **Unit neutralization `δ a = -c^{(-1)}` vs. homogeneous torsor cocycle `δ a = 0`
   (`eq:gg-op-neutralization`) and closedness `δ c^{(-1)} = 0`**:
   Quadruple coherence implies `δ c^{(-1)} = 0`; unit neutralization modulo `F_{-2}` is
   `δ a = -c^{(-1)}`; solutions form a torsor over homogeneous cocycles `δ b = 0`; when
   `c^{(-1)} ≠ 0` the two solution sets are disjoint; and there is a concrete non-vacuous
   witness with `c^{(-1)} ≠ 0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition F.2 and §F.3: `𝒰₁ ≅ 𝓛^{-1}`, triviality of normalized inner conjugation,
literal Proposition 5.7 affine transport, §8.1 external semidirect bracket and skew-section
independence, explicit Moyal third-order defect `48 a³ / p₀ ≠ 0`, and unit neutralization
`δ a = -c^{(-1)}` vs. homogeneous cocycle `δ a = 0` with `δ c^{(-1)} = 0`. -/
def T_f_2_first_unit_torsor_and_moyal_v1 : Prop :=
  -- (1) F_{-2} is a two-sided ideal of F_0 (not of all of ℰ), and 𝒰₁ ≅ 𝓛^{-1} as abelian groups.
  (∀ (U : Set F1PhasePt) (P Q : F1ZSym), IsOpen U → f1IsConic U →
      f1InFiltration 0 U P → f1InFiltration (-2) U Q →
      f1InFiltration (-2) U (f1ZProd 0 0 P Q) ∧ f1InFiltration (-2) U (f1ZProd 0 0 Q P)) ∧
  (∃ P Q : F1ZSym,
      f1InFiltration 1 f1ConicSector P ∧ f1InFiltration (-2) f1ConicSector Q ∧
      ∃ q ∈ f1ConicSector, f1ZProd 1 (-2) P Q (-1) q.1 q.2 ≠ 0) ∧
  (∀ (U : Set F1PhasePt) (P Q : F1ZSym) (a : F1PhasePt → ℂ),
      IsOpen U → f1FirstUnitClass U P → f1FirstUnitClass U Q →
      f1FirstUnitClass U (f1ZProd 0 0 P Q) ∧
      (∀ q ∈ U, f1UnitLog (f1ZProd 0 0 P Q) q = f1UnitLog P q + f1UnitLog Q q) ∧
      f1FirstUnitClass U (f1UnitOfNeg1 a) ∧
      (∀ q ∈ U, f1UnitLog (f1UnitOfNeg1 a) q = a q) ∧
      f1ModFNeg2 U (f1UnitOfNeg1 (f1UnitLog P)) P ∧
      f1ModFNeg2 U (f1ZProd 0 0 P (f1UnitOfNeg1 fun q => -f1UnitLog P q)) f1ZOne ∧
      f1ModFNeg2 U (f1ZProd 0 0 (f1UnitOfNeg1 fun q => -f1UnitLog P q) P) f1ZOne) ∧
  -- (2) Normalized order-zero inner units W ∈ 1 + F_{-1} act trivially on 𝒰₁.
  (∀ (U : Set F1PhasePt) (W Winv P : F1ZSym),
      IsOpen U → f1FirstUnitClass U W → f1FirstUnitClass U Winv → f1FirstUnitClass U P →
      f1ModFNeg2 U (f1ZProd 0 0 W Winv) f1ZOne →
      f1InFiltration (-2) U (f1ZComm 0 0 W P) ∧
      f1ModFNeg2 U (f1ZProd 0 0 (f1ZProd 0 0 W P) Winv) P) ∧
  -- (3) Induced contact transport on 𝒰₁ reproduces Proposition 5.7 literally:
  --     τ_i = c_{ij}^{-1} τ_j + a_{ij}, moving-argument cocycle, and inverses.
  (∀ (Φij Φjk : P9Pt → P9Pt) (cij cjk : P9Pt → ℂˣ) (aij ajk τj : P9Pt → ℂ),
      (∀ q ∈ f1ConicSector,
        (f1ContactSymplect Φij (fun x => (cij x : ℂ)) q).2 0 =
          ((cij (f1PhaseToContact q) : ℂ))⁻¹ * q.2 0 ∧
        f1InvHomLift τj q =
          ((f1ContactSymplect Φij (fun x => (cij x : ℂ)) q).2 0)⁻¹ *
            ((((cij (f1PhaseToContact q) : ℂ))⁻¹) * τj (f1PhaseToContact q))) ∧
      (∀ (x : P9Pt) (τ : ℂ),
        f1U1TorsorAffineMap Φij cij aij (f1U1TorsorAffineMap Φjk cjk ajk (x, τ)) =
          p57AffineMap (Φij ∘ Φjk) (fun z => cij (Φjk z) * cjk z)
            (fun z => aij (Φjk z) + ((cij (Φjk z) : ℂ))⁻¹ * ajk z) (x, τ)) ∧
      (∀ (Φ : P9Pt ≃ P9Pt) (c : P9Pt → ℂˣ) (a : P9Pt → ℂ),
        let ci : P9Pt → ℂˣ := fun w => (c (Φ.symm w))⁻¹
        let ai : P9Pt → ℂ := fun w => -((c (Φ.symm w) : ℂ) * a (Φ.symm w))
        Function.LeftInverse (f1U1TorsorAffineMap Φ.symm ci ai) (f1U1TorsorAffineMap Φ c a) ∧
        Function.RightInverse (f1U1TorsorAffineMap Φ.symm ci ai) (f1U1TorsorAffineMap Φ c a))) ∧
  (∀ (A B : P81SourceComparison) (z : P9Pt) (τ : ℂ),
      A.unit z ≠ 0 → B.unit (A.ray z) ≠ 0 →
      (A.comp B).affine (z, τ) = B.affine (A.affine (z, τ)) ∧
      (z ∈ A.ray.source → A.inverse.affine (A.affine (z, τ)) = (z, τ))) ∧
  -- (4) Infinitesimal action {t h, t^{-1} a} = t^{-1}(X_h a + r_h a), §8.1 external
  --     semidirect bracket, and independence of skew principal section.
  (∀ (V : Set P9Pt) (h k χ ψ : P9Pt → ℂ),
      IsOpen V → AnalyticOnNhd ℂ h V → AnalyticOnNhd ℂ k V →
      AnalyticOnNhd ℂ χ V → AnalyticOnNhd ℂ ψ V →
      ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ V →
        f1Poisson (f1HomLift h) (f1InvHomLift ψ) q =
          f1InvHomLift (fun x => p9ContactField h ψ x + p9D 0 h x * ψ x) q ∧
        f1Poisson (f1HomLift h) (f1InvHomLift ψ) q - f1Poisson (f1HomLift k) (f1InvHomLift χ) q =
          f1InvHomLift (p81AffineBracketTranslation h k χ ψ) q) ∧
  (∀ (U : Set F1PhasePt) (H : F1PhasePt → ℂ) (B₁ B₂ P : F1ZSym),
      f1ZIsAnalytic 1 U B₁ → f1ZIsAnalytic 1 U B₂ → f1ZIsAnalytic 0 U P →
      f1ZEqOn U (f1ZAdjoint 1 B₁) (f1ZSmul (-1) B₁) →
      f1ZEqOn U (f1ZAdjoint 1 B₂) (f1ZSmul (-1) B₂) →
      (∀ q ∈ U, f1Principal 1 B₁ q = H q ∧ f1Principal 1 B₂ q = H q) →
      f1FirstUnitClass U P →
      f1InFiltration (-1) U (f1ZSub B₁ B₂) ∧
      f1ModFNeg2 U (f1ZComm 1 0 B₁ P) (f1ZComm 1 0 B₂ P) ∧
      ∀ q ∈ U, f1Principal (-1) (f1ZComm 1 0 B₁ P) q = f1Poisson H (f1UnitLog P) q) ∧
  -- (5) Moyal third-order bracket Π³(H, K) / 24 matches the Weyl commutator at drop 3,
  --     and evaluates on the mixed witness at b = p₂ = 0 to 48 a³ / p₀ ≠ 0.
  (∀ (U : Set F1PhasePt) (H K : F1PhasePt → ℂ),
      IsOpen U → AnalyticOnNhd ℂ H U → AnalyticOnNhd ℂ K U →
      ∀ q ∈ U,
        f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 0 q.1 q.2 = 0 ∧
        f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 1 q.1 q.2 = f1Poisson H K q ∧
        f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 2 q.1 q.2 = 0 ∧
        f1DropWeylComm (f1DropQ0 H) (f1DropQ0 K) 3 q.1 q.2 = f1Moyal3 H K q) ∧
  (∀ q : F1PhasePt, q.1 1 = 0 → q.2 2 = 0 → q.1 2 ≠ 0 → q.2 0 ≠ 0 → q.2 1 ≠ 0 →
      (f1DY 2)^[3] f1MoyalWitnessH q = 24 * (q.1 0) ^ 3 * q.2 1 / (q.1 2) ^ 4 ∧
      (f1DP 2)^[3] f1MoyalWitnessK q = -24 * (q.1 2) ^ 4 / (q.2 0 * q.2 1) ∧
      f1DP 1 ((f1DY 2)^[2] f1MoyalWitnessH) q = -8 * (q.1 0) ^ 3 / (q.1 2) ^ 3 ∧
      f1DY 1 ((f1DP 2)^[2] f1MoyalWitnessK) q = -24 * (q.1 2) ^ 3 / q.2 0 ∧
      f1Moyal3 f1MoyalWitnessH f1MoyalWitnessK q = 48 * (q.1 0) ^ 3 / q.2 0 ∧
      (q.1 0 ≠ 0 → f1Moyal3 f1MoyalWitnessH f1MoyalWitnessK q ≠ 0)) ∧
  (∃ q : F1PhasePt, q.1 1 = 0 ∧ q.2 2 = 0 ∧ q.1 2 ≠ 0 ∧ q.2 0 ≠ 0 ∧ q.2 1 ≠ 0 ∧
      f1Moyal3 f1MoyalWitnessH f1MoyalWitnessK q ≠ 0) ∧
  -- (6) Unit neutralization δ a = -c^{(-1)} vs. homogeneous torsor cocycle δ a = 0,
  --     closedness δ c^{(-1)} = 0 from quadruple coherence, and non-vacuity witness.
  (∀ (ι : Type)
      (O : ι → ι → Set F1PhasePt)
      (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ : ι → ι → F1ZSym → F1ZSym) (C : ι → ι → ι → F1ZSym)
      (act : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
      (∀ i j, IsOpen (O i j)) →
      (∀ i j k, IsOpen (O3 i j k) ∧ O3 i j k ⊆ O i j ∧ O3 i j k ⊆ O i k) →
      (∀ i j k l, IsOpen (O4 i j k l) ∧ O4 i j k l ⊆ O3 i j k ∧
        O4 i j k l ⊆ O3 i k l ∧ O4 i j k l ⊆ O3 i j l) →
      (∀ i j k, f1FirstUnitClass (O3 i j k) (C i j k)) →
      (∀ i j k P, f1FirstUnitClass (O j k) P →
        f1FirstUnitClass (O3 i j k) (φ i j P) ∧
        ∀ q ∈ O3 i j k, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q) →
      (∀ i j k l P, f1FirstUnitClass (O3 j k l) P →
        f1FirstUnitClass (O4 i j k l) (φ i j P) ∧
        ∀ q ∈ O4 i j k l, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q) →
      (∀ i j k l, f1ZEqOn (O4 i j k l)
        (f1ZProd 0 0 (C i j k) (C i k l))
        (f1ZProd 0 0 (φ i j (C j k l)) (C i j l))) →
      let c1 : ι → ι → ι → F1PhasePt → ℂ := fun i j k => f1UnitLog (C i j k)
      (∀ i j k l, ∀ q ∈ O4 i j k l, f1CechDelta2 act c1 i j k l q = 0) ∧
      (∀ g : ι → ι → F1ZSym, f1UnitNeutralizes O O3 φ C g →
        ∀ i j k, ∀ q ∈ O3 i j k,
          f1CechDelta1 act (fun u v => f1UnitLog (g u v)) i j k q = -c1 i j k q) ∧
      (∀ (a a' : ι → ι → F1PhasePt → ℂ),
        (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = -c1 i j k q) →
        (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a' i j k q = -c1 i j k q) →
        ∀ i j k, ∀ q ∈ O3 i j k,
          act i j (a j k) q - act i j (a' j k) q - (a i k q - a' i k q) + (a i j q - a' i j q) = 0) ∧
      (∀ (a b : ι → ι → F1PhasePt → ℂ),
        (∀ i j k f₁ f₂, ∀ q ∈ O3 i j k,
          act i j (fun z => f₁ z + f₂ z) q = act i j f₁ q + act i j f₂ q) →
        (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = -c1 i j k q) →
        (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act b i j k q = 0) →
        ∀ i j k, ∀ q ∈ O3 i j k,
          f1CechDelta1 act (fun u v z => a u v z + b u v z) i j k q = -c1 i j k q) ∧
      ((∃ i j k, ∃ q ∈ O3 i j k, c1 i j k q ≠ 0) →
        ∀ a : ι → ι → F1PhasePt → ℂ,
          (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = 0) →
          ¬ (∀ i j k, ∀ q ∈ O3 i j k, f1CechDelta1 act a i j k q = -c1 i j k q))) ∧
  -- Non-vacuity witness for (6): nontrivial closed C_{ijk} with c^{(-1)} ≠ 0 and neutralizing unit g_{ij}.
  (∃ (O : Bool → Bool → Set F1PhasePt)
      (O3 : Bool → Bool → Bool → Set F1PhasePt) (O4 : Bool → Bool → Bool → Bool → Set F1PhasePt)
      (φ : Bool → Bool → F1ZSym → F1ZSym) (C : Bool → Bool → Bool → F1ZSym)
      (act : Bool → Bool → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (g : Bool → Bool → F1ZSym),
      (∀ i j, IsOpen (O i j)) ∧
      (∀ i j k, IsOpen (O3 i j k) ∧ O3 i j k ⊆ O i j ∧ O3 i j k ⊆ O i k) ∧
      (∀ i j k l, IsOpen (O4 i j k l) ∧ O4 i j k l ⊆ O3 i j k ∧
        O4 i j k l ⊆ O3 i k l ∧ O4 i j k l ⊆ O3 i j l) ∧
      (∀ i j k, f1FirstUnitClass (O3 i j k) (C i j k)) ∧
      (∀ i j k P, f1FirstUnitClass (O j k) P →
        f1FirstUnitClass (O3 i j k) (φ i j P) ∧
        ∀ q ∈ O3 i j k, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q) ∧
      (∀ i j k l P, f1FirstUnitClass (O3 j k l) P →
        f1FirstUnitClass (O4 i j k l) (φ i j P) ∧
        ∀ q ∈ O4 i j k l, f1UnitLog (φ i j P) q = act i j (f1UnitLog P) q) ∧
      (∀ i j k l, f1ZEqOn (O4 i j k l)
        (f1ZProd 0 0 (C i j k) (C i k l))
        (f1ZProd 0 0 (φ i j (C j k l)) (C i j l))) ∧
      f1UnitNeutralizes O O3 φ C g ∧
      (∃ i j k, ∃ q ∈ O3 i j k, f1UnitLog (C i j k) q ≠ 0))

end ProjectiveTwistorEinsteinGerms.Cards
