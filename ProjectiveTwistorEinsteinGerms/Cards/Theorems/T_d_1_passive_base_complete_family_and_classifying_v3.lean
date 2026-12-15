module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections

/-!
# H.3 / D.1 Bridge: Passive-Base Complete 4D Support Family Descent and Local Classifying-Map
Uniqueness (`T_d_1_passive_base_complete_family_and_classifying_v3`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing the passive-base complete
family descent, total-to-relative 4D straightening, central contact-normal sequence and polarized
first-jet characterization, abstract Čech total normal cohomology and Segre incidence ranks, and
joint passive-base classifying-map uniqueness of Proposition H.3 and Lemma D.1
(the v1.1 manuscript, L3394–3409, L4651–4679, L4691):

1. **Quadric fiber constancy & holomorphic passive descent**: on any family of compact quadric
   skies `ℙ¹ × ℙ¹` over an open base `S₀`, fiberwise holomorphic maps into `ℂ^d` are constant on
   every fiber, and whenever evaluation at any fiber point `(σ₀, p₀)` is holomorphic on `S₀`, the
   canonically descended map `π : S₀ → ℂ^d` is holomorphic on `S₀`.
2. **Total-to-relative 4D smooth family straightening over a passive base (`H.3 L4665`)**: given
   a smooth `(4 + d)`-dimensional total complete family `p : F → S`, ambient evaluation
   `e : F → Y_tot`, and passive projection `b : Y_tot → ℂ^d` that is constant on fibers, with
   local holomorphic section `s : S₀ → F` whose passive differential `d(b ∘ e ∘ s)_0` is
   surjective (matching `H^0(N_{Q/Y_tot}) → ℂ^d`), `b ∘ e` descends independently of `s` to a
   holomorphic submersion `π : S₀ → ℂ^d`, and a local biholomorphism `Ψ : U_S ≃ U_tot`
   (`U_S ⊆ ℂ⁴ × ℂ^d`, with `AnalyticOnNhd ℂ Ψ U_S` and `AnalyticOnNhd ℂ ΨInv U_tot`) straightens
   `π(Ψ(x, b₀)) = b₀` so every fiber over `(x, b₀)` lies in `b⁻¹(b₀)` and `dΨ(0,0)(·,0)`
   identifies `ℂ⁴` with `ker dπ_0`.
3. **Central Legendrian sky contact normal sequence and polarized first-jet characterization**:
   for any `RawCentralContactSeed` and `RawCentralPolarization`, identifies `pol.contactH0` with
   `seed.IsContactH0` (`H⁰(Q, 𝓛|_Q) ≃ ℂ⁴`), characterizes the 1D first-jet kernel of
   `rawBilinearJet` via `rawBilinearLeading` and vanishing of the contact section and its
   first derivative, and recovers the exact contact normal sequence
   `0 → Ω_Q¹ ⊗ 𝓛 → N_{Q/Y} → 𝓛|_Q → 0` tethered to `seed.alpha` and `formDeriv (seed.alpha A)`.
4. **Abstract Čech total normal cohomology (`h⁰ = 4 + d`, `H¹ = 0`) and Segre incidence ranks
   `5` / `5 + d`**: in the abstract Čech coordinate model `H3TotalNormalExt d` of
   `0 → N_{Q/Y_0} → N_{Q/Y_tot} → 𝒪_Q^d → 0`, records the complete cohomology characterization
   establishing `h⁰ = 4 + d` (surjection onto `ℂ^d`, 4-parameter fiber lift, unique constant
   passive projection `b : Fin d → ℂ`, unique 4-parameter fiber difference
   `v3 - v3' = p1p1PolyChart 1 1 C` together with uniqueness `v1 = v1' ∧ v2 = v2'` when
   `v3 = v3'` encoding `H⁰(Q, 𝒪(-1,1) ⊕ 𝒪(1,-1)) = 0`, and `H¹ = 0`), together with the
   coordinate-level relative (rank `5`) and total (rank `5 + d`) Segre incidence differentials
   `h3RelIncidenceDiff` and `h3TotIncidenceDiff`.
5. **Joint passive-base 4-grid biholomorphism and local classifying-map uniqueness (`H.3 L4691`)**:
   for any holomorphic relative 4D family of embedded contact graphs `G(x, b)(ρ, ζ)` over a
   passive base `b ∈ ℂ^d` whose vertical `x`-derivative at `(0, 0)` is an invertible multiple of
   the 4-grid evaluation matrix `h3GridEvalMatrix ρ₀ ρ₁ ζ₀ ζ₁` (`ρ₀ ≠ ρ₁, ζ₀ ≠ ζ₁`), the joint
   map `(x, b) ↦ (h3GridEval4 (fun x' => G (x', b)) ρ₀ ρ₁ ζ₀ ζ₁ x, b)` is a local biholomorphism
   near `(0, 0)` and forces any two continuous classifying maps `c₁, c₂ : ℂ^k → ℂ⁴ × ℂ^d` with
   `c₁ 0 = c₂ 0 = (0, 0)`, equal passive coordinates `(c₁ t).2 = (c₂ t).2`, and equal 4-grid
   values (in particular, equal embedded graphs) to satisfy `c₁ =ᶠ[𝓝 0] c₂`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology Matrix

def T_d_1_passive_base_complete_family_and_classifying_v3 : Prop :=
  -- (1) Holomorphic fiberwise constancy & passive descent on compact quadric skies `ℙ¹ × ℙ¹`
  (∀ (d : ℕ) (R : ℝ) (S₀ : Set (Fin (4 + d) → ℂ))
      (f : (Fin (4 + d) → ℂ) → P1P1Chart → ℂ × ℂ → (Fin d → ℂ)),
      1 < R → IsOpen S₀ →
      (∀ z ∈ S₀, ∀ k : Fin d,
        IsP1P1Cochain0 R (fun σ p => f z σ p k) ∧
        IsP1P1Cocycle0 0 0 R (fun σ p => f z σ p k)) →
      let π : (Fin (4 + d) → ℂ) → (Fin d → ℂ) := fun z => f z (false, false) (0, 0)
      (∀ z ∈ S₀, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f z σ p = π z) ∧
      (∀ σ₀ : P1P1Chart, ∀ p₀ ∈ p1p1ChartDomain R,
        AnalyticOnNhd ℂ (fun z => f z σ₀ p₀) S₀ → AnalyticOnNhd ℂ π S₀)) ∧
  -- (2) Total-to-relative 4D smooth family straightening over a passive base (H.3 L4665)
  (∀ {F Y_tot : Type}
      (d : ℕ) (S₀ : Set (Fin (4 + d) → ℂ))
      (p : F → (Fin (4 + d) → ℂ)) (e : F → Y_tot) (b : Y_tot → (Fin d → ℂ))
      (s : (Fin (4 + d) → ℂ) → F),
      IsOpen S₀ → (0 : Fin (4 + d) → ℂ) ∈ S₀ →
      (∀ z ∈ S₀, p (s z) = z) →
      (∀ w₁ w₂ : F, p w₁ ∈ S₀ → p w₁ = p w₂ → b (e w₁) = b (e w₂)) →
      b (e (s 0)) = 0 →
      AnalyticOnNhd ℂ (fun z => b (e (s z))) S₀ →
      Function.Surjective (fderiv ℂ (fun z => b (e (s z))) 0) →
      ∃ (π : (Fin (4 + d) → ℂ) → (Fin d → ℂ))
        (U_S : Set ((Fin 4 → ℂ) × (Fin d → ℂ)))
        (U_tot : Set (Fin (4 + d) → ℂ))
        (Ψ : (Fin 4 → ℂ) × (Fin d → ℂ) → (Fin (4 + d) → ℂ))
        (ΨInv : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
        AnalyticOnNhd ℂ π S₀ ∧ π 0 = 0 ∧
        (∀ w : F, p w ∈ S₀ → b (e w) = π (p w)) ∧
        (∀ (s' : (Fin (4 + d) → ℂ) → F), (∀ z ∈ S₀, p (s' z) = z) →
          ∀ z ∈ S₀, b (e (s' z)) = π z) ∧
        IsOpen U_S ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ U_S ∧
        IsOpen U_tot ∧ (0 : Fin (4 + d) → ℂ) ∈ U_tot ∧ U_tot ⊆ S₀ ∧
        AnalyticOnNhd ℂ Ψ U_S ∧ AnalyticOnNhd ℂ ΨInv U_tot ∧
        Ψ (0, 0) = 0 ∧ ΨInv 0 = (0, 0) ∧
        (∀ xb ∈ U_S, Ψ xb ∈ U_tot ∧ ΨInv (Ψ xb) = xb ∧ π (Ψ xb) = xb.2) ∧
        (∀ z ∈ U_tot, ΨInv z ∈ U_S ∧ Ψ (ΨInv z) = z) ∧
        (∀ w : F, p w ∈ U_tot → b (e w) = (ΨInv (p w)).2) ∧
        (∀ v : Fin 4 → ℂ, fderiv ℂ π 0 (fderiv ℂ Ψ (0, 0) (v, 0)) = 0) ∧
        (∀ w : Fin (4 + d) → ℂ, fderiv ℂ π 0 w = 0 →
          ∃! v : Fin 4 → ℂ, fderiv ℂ Ψ (0, 0) (v, 0) = w)) ∧
  -- (3) Central Legendrian sky contact normal sequence and polarized first-jet characterization
  (∀ {ι : Type} (seed : RawCentralContactSeed ι) (pol : RawCentralPolarization seed),
      (∀ l : RawCentralContactValues ι, l ∈ pol.contactH0 ↔ seed.IsContactH0 l) ∧
      (∃ eL : RawCentralBilinear ≃ₗ[ℂ] pol.contactH0,
        ∀ v : RawCentralBilinear, (eL v).val = pol.contactValue v) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (A : ι), AtlasInChart seed.O (seed.sky a b z) A →
        let q := fun y => atlasCoord seed.phi (seed.sky a b y) A
        let d := (fderiv ℂ q z).toLinearMap
        let N := (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
        Function.Surjective (rawBilinearJet a b z) ∧
        rawBilinearKernelGen a b z ≠ 0 ∧
        (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔
          v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
        (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔
          pol.contactValue v a b z A = 0 ∧
          ∀ t : ℂ × ℂ, fderiv ℂ (fun y => pol.contactValue v a b y A) z t = 0) ∧
        ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧
          (∀ v, out ((LinearMap.range d).mkQ v) = seed.alpha A (q z) v) ∧
          ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ),
            (∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t,
              identify ⟨_, h⟩ t = formDeriv (seed.alpha A) (q z) v (d t)) ∧
            let incl := out.ker.subtype.comp identify.symm.toLinearMap
            Function.Injective incl ∧ LinearMap.range incl = out.ker)) ∧
  -- (4) Abstract Čech total normal cohomology (`h⁰ = 4 + d`, `H¹ = 0`) and Segre incidence ranks
  ((∀ (d : ℕ) (R R' : ℝ) (ET : H3TotalNormalExt d),
      1 < R' → R' < R → IsH3TotalNormalExt d R ET →
      (∀ b : Fin d → ℂ,
        ∃ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ,
          IsH3TotalNormalSection d R' ET v1 v2 v3 (fun k _ _ => b k)) ∧
      (∀ (v1b v2b v3b : P1P1Chart → ℂ × ℂ → ℂ) (b : Fin d → ℂ),
        IsH3TotalNormalSection d R ET v1b v2b v3b (fun k _ _ => b k) →
        ∀ c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := fun m n =>
            if m = 0 ∧ n = 0 then c 0
            else if m = 1 ∧ n = 0 then c 1
            else if m = 0 ∧ n = 1 then c 2
            else if m = 1 ∧ n = 1 then c 3
            else 0
          ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ,
            IsH3TotalNormalSection d R' ET v1 v2
              (fun σ p => v3b σ p + p1p1PolyChart 1 1 C σ p) (fun k _ _ => b k)) ∧
      (∀ (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalSection d R ET v1 v2 v3 w →
        ∃! b : Fin d → ℂ, ∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = b k) ∧
      (∀ (v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ)
          (w w' : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalSection d R ET v1 v2 v3 w →
        IsH3TotalNormalSection d R ET v1' v2' v3' w' →
        (∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = w' k σ p) →
        (∃! c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := fun m n =>
            if m = 0 ∧ n = 0 then c 0
            else if m = 1 ∧ n = 0 then c 1
            else if m = 0 ∧ n = 1 then c 2
            else if m = 1 ∧ n = 1 then c 3
            else 0
          ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R,
            v3 σ p - v3' σ p = p1p1PolyChart 1 1 C σ p) ∧
        ((∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = v3' σ p) →
          ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v1 σ p = v1' σ p ∧ v2 σ p = v2' σ p)) ∧
      (∀ (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
          (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalCocycle1 d R ET c1 c2 c3 cw →
        IsH3TotalNormalCoboundary1 d R' ET c1 c2 c3 cw)) ∧
   (∀ (d : ℕ) (rho zeta : ℂ),
      (∀ y : (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3RelIncidenceDiff rho zeta v = y) ∧
      (∀ v, h3RelIncidenceDiff rho zeta v = 0 ↔
        ∃ c : ℂ, v = (c • h3SegreKernelVec rho zeta, (0, 0))) ∧
      (∀ y : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ),
        ∃ v, h3TotIncidenceDiff (d := d) rho zeta v = y) ∧
      (∀ v, h3TotIncidenceDiff (d := d) rho zeta v = 0 ↔
        ∃ c : ℂ, v = (0, c • h3SegreKernelVec rho zeta, (0, 0))))) ∧
  -- (5) Joint passive-base 4-grid local biholomorphism & local classifying-map uniqueness (H.3 L4691)
  (∀ (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ)
      (G : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (ℂ × ℂ) → ℂ)
      (M : Matrix (Fin 4) (Fin 4) ℂ),
      rho0 ≠ rho1 → zeta0 ≠ zeta1 → IsUnit M.det →
      let evalGrid : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (Fin 4 → ℂ) :=
        fun xb => h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1
      let jointMap : ((Fin 4 → ℂ) × (Fin d → ℂ)) → ((Fin 4 → ℂ) × (Fin d → ℂ)) :=
        fun xb => (evalGrid xb, xb.2)
      AnalyticAt ℂ evalGrid (0, 0) →
      HasFDerivAt (fun x : Fin 4 → ℂ => evalGrid (x, 0))
        (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0 →
      ∃ (W : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (Wtgt : Set ((Fin 4 → ℂ) × (Fin d → ℂ)))
        (jointInv : ((Fin 4 → ℂ) × (Fin d → ℂ)) → ((Fin 4 → ℂ) × (Fin d → ℂ))),
        IsOpen W ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ W ∧
        IsOpen Wtgt ∧ jointMap (0, 0) ∈ Wtgt ∧
        AnalyticOnNhd ℂ jointMap W ∧ AnalyticOnNhd ℂ jointInv Wtgt ∧
        Set.InjOn jointMap W ∧
        (∀ xb ∈ W, jointMap xb ∈ Wtgt ∧ jointInv (jointMap xb) = xb) ∧
        (∀ y ∈ Wtgt, jointInv y ∈ W ∧ jointMap (jointInv y) = y) ∧
        ∀ (k : ℕ) (c₁ c₂ : (Fin k → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
          c₁ 0 = (0, 0) → c₂ 0 = (0, 0) → ContinuousAt c₁ 0 → ContinuousAt c₂ 0 →
          (∀ᶠ t in 𝓝 (0 : Fin k → ℂ), (c₁ t).2 = (c₂ t).2 ∧ evalGrid (c₁ t) = evalGrid (c₂ t)) →
          c₁ =ᶠ[𝓝 (0 : Fin k → ℂ)] c₂)

end ProjectiveTwistorEinsteinGerms.Cards
end
