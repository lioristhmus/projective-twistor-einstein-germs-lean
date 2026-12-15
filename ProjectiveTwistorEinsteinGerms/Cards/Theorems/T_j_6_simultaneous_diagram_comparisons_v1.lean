module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Theorem J.6: Simultaneous Diagram Comparisons `β_O = Q(θ_O) ∘ ρ_O` and `α_A = Can(η_A) ∘ β_{𝒮_op A}`, Naturality, Pre-Admission Source Bridge, and Typed Coupled Lorentz Compatibility
(`T_j_6_simultaneous_diagram_comparisons_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
**Theorem J.6** (the v1.1 manuscript, L5275–5319; Theorem 9.12
context L2011–2025) unconditionally with ZERO division by `Λ` and ZERO neutralization of `C_{ijk}` or `Z_U`:

1. **Exact Actual Operator/Module Comparison Composition & Coherence
   (`eq:gg-simultaneous-actual-comparison-equations`, readback L107–123):**
   - Literal composition `(l_i ∘ k_i, W_{ij} = l_i(U_{ij}) V_{ij}, G_i ∘ F_i)` preserves sheaf-locality
     and ALL THREE exact equations of `J6ActualOpModComparisonRep` (conjugation, exact triple
     associator `W_{ij} φ^u_{ij}(W_{jk}) C^u_{ijk} = (l_i k_i)(C^s_{ijk}) W_{ik}` retaining BOTH
     associators, and module semilinearity + overlap descent `(G_i F_i) τ^s_{ij} = W_{ij} τ^u_{ij} (G_j F_j)`);
   - Equivalence descent `R = Q * l_i(P)` across composed operator/module representatives;
   - Normalized representative comparison `T^{13}_{ij} φ^u_{ij}(P_j) = P_i W_{ij}` (`P_i, P_j ∈ 1 + F_{-1}`),
     identity lift preserving arbitrary `C_{ijk}`, contractible normalized comparison groupoid, and
     concrete nontrivial 3-chart witness (`f1IsLocalOpMap` on `k, φV, φU`, triple associator laws
     tying `C_U, C_V` to `φU, φV`, `C_U ≠ 1, C_V ≠ 1, C_U ≠ C_V, T_{01} ≠ 1, T_{12} ≠ 1`).
2. **Simultaneous Output Diagram `𝒫(O)`, Pre-Admission Equivalence, & Comparison `β_O = Q(θ_O) ∘ ρ_O`:**
   - On every independently admitted `O` (`IsIndependentOperatorObjectV2 Λ O`): unique derived
     numerical `Λ`, germ-unique Einstein metric `gE = ℛ(O)`, `J6SimultaneousOutputDiagram Λ O gE`
     (tying the SAME `(O, Λ, e0, beta0, gE)` to `I2IsAdmittedProjectiveInfinity`, `I2IsCompactPointObject`,
     non-neutralized `J3ActualOpAssociators`, calibrated parallel `I`, arbitrary-section sky/null/full
     parallelism equivalence, infinity pair `I_cov/I_contra` incl. `Λ = 0` & `JetAlgebra M`, actual
     curved descended `𝒯_{LT,ray}` cocycle `J2IsDescendedLTBundleCocycle` solving `j6EinsteinLTConn Λ gE`,
     raywise flag `ℓ ⊂ h` with `ℓ ⊗ Ann(h) ≃ ℒ⁻¹`, curved transported optical pencil
     `j6TransportedPencilPlane`, and J.4 affine slice `H(I, v) = 1` with `X/σ ↔ ε/σ` optical evaluation);
   - Genuine pre-admission equivalence on every regular affine domain `J2IsRegularAffineDomain D`
     (without assuming admission): arbitrary-section sky/null/full parallelism equivalence and
     `I2IsAdmittedProjectiveInfinity Λ D ↔ sky-parallel I ↔ full-parallel I ↔ I3IsCalibratedParallelNormalTractor`;
   - Full simultaneous comparison `J6SimultaneousBetaComparison Λ O x_s Cs gE` (`β_O = Q(θ_O) ∘ ρ_O`
     with exact `h4CompAffHom` factorizations and mutual-inverse roundtrips) for every sky-covering
     root atlas `Cs`, plus direct local rooted counit `ρ_O : O ≃ Q(F(O))`, and off-shell
     `j1FullSpinConn` / `ActualSpinConnection` / transported pencil bridge.
3. **Naturality `β_{O₂} ∘ 𝒫(f) = Can(ℛ(f)) ∘ β_{O₁}`, Moving-Frame Bundle Naturality, Normalized
   2-Isomorphism Identity Shadow, Sky-Covering Counit Uniqueness, and Central Spin `(-1, -1)`:**
   - Simultaneous rooted physical naturality `J6SimultaneousNaturality` (commutation square
     `h4CompAffHom C_O₂ comp.affHom h_beta₂ ≈ h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf` preserving `comp.spin`,
     curved `J6MovingBundleComparison` intertwining on `𝒯_{LT,ray}`, plus `i3FullLTConn`, ray ODE,
     flag `ℓ ⊂ h` & pairing, optical point-plane pencil `j4PencilKer`, and `I_cov/I_contra`);
   - Moving-frame `SL_4(ℂ)` gauge-transformation ODE `j6MovingGaugeConn` (`L Γ L⁻¹ - L' L⁻¹`) and
     functorial composition `j6CompBundleMap` of moving ray-space bundle comparisons `J6MovingBundleComparison`;
   - `OpNormalizedCompIsoV2` induces identity finite-rank geometric shadow (`j3RelativeLTMatrix = 1`,
     identical ODE transport), sky-covering exact counit 2-iso uniqueness `P' = P` (non-vacuous on
     the symplectization lift of all matched central-sky points), and faithful central Spin
     `(-1, -1) ↦ -1_4 ≠ 1_4` separation.
4. **Source-Side Simultaneous Comparison `α_A = Can(η_A) ∘ β_{𝒮_op A}` & Pre-Admission Defect:**
   - Six flat scale normalizations (`+12 γ`, zero division by `Λ`), unconditional highest square-zero
     Artin ideal extension `J6GeneralSquareZeroCorrection` for all `n, V, a, Z`;
   - Coupling of `T_j_1` + `T_j_5` on the SAME uncorrected §5 trial stage (`E.trial N p`, `rawMetric`,
     `σ = 1`) with certified `WKernelZ1 R_rad` and `E_iso` connecting `h5D9Cochain` to
     `(E.stage (N + 1) p).opticalClass` on the SAME `R_rad` as `H5D9CorrectionAt`;
   - Post-admission source comparison `J6SourceSideAlphaComparison Λ O_A x_s Cs g_read g_A`
     (`α_A = Can(η_A) ∘ β_{O_A}` with exact `h4CompAffHom` factorization).
5. **Typed Coupled Lorentz Compatibility (J.7 + G.5 + H.4 + Curved `𝒯_{LT,ray}`):**
   - Infinitesimal `i3FullLTConn` Hermitian pairing identity, curved ray-ODE Hermitian conservation
     law (Schwarz-reflected across complex ray parameters and specializing to real rays), and
     curved ray-space paired cocycle antilinear duality `J6CurvedLorentzPairedCocycle` derived
     from the curved `j6EinsteinLTConn` ODEs (`J_LT^* ∘ J_LT = id`);
   - Full-spin and rooted-comparison naturality `J6LorentzDualityNaturality` (valid at `Λ = 0` and
     over `JetAlgebra M`), `IsSourceArrow` conjugation equivariance, and Lorentzian reality equivalence
     on `IsIndependentOperatorObjectV2`;
   - Unconditional operator & framed-module real-structure transport retaining nontrivial `Z_U`,
     strict `s ≠ 1` scaling rejection on `IsOpRealStructureV2`, and pinned ruling-swapping &
     linear/analytic Lorentzian witnesses (`Z_U ≠ 1`, `J_U ∘ conj ≠ ^*`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem J.6 (manuscript L5275–5319): simultaneous diagram comparisons `β_O = Q(θ_O) ∘ ρ_O`
and `α_A = Can(η_A) ∘ β_{𝒮_op A}`, exact operator/module comparison composition and coherence,
pre-admission raywise equivalence, rooted physical and moving-frame naturality, normalized
2-isomorphism identity shadow and sky-covering counit uniqueness, central Spin `(-1, -1)`
separation, unconditional square-zero extension & certified pre-admission trial bridge, and typed
coupled Lorentz compatibility (`J_LT` + curved `𝒯_{LT,ray}` + nontrivial `Z_U`). -/
def T_j_6_simultaneous_diagram_comparisons_v1 : Prop :=
  -- =========================================================================
  -- (1) Exact Actual Operator/Module Comparison Composition & Coherence
  --     (eq:gg-simultaneous-actual-comparison-equations, readback L107–123)
  -- =========================================================================
  ((-- (1a) Literal composition (l_i ∘ k_i, W_{ij} = l_i(U_{ij}) V_{ij}, G_i ∘ F_i) obeys ALL THREE
    --      exact equations of J6ActualOpModComparisonRep (conjugation, exact triple associator
    --      retaining BOTH C^s and C^u, and module semilinearity + module overlap descent).
    ∀ {ι₁ ι₂ ι₃ : Type} (O_s : IndependentOperatorTuple ι₁)
      (O_t : IndependentOperatorTuple ι₂) (O_u : IndependentOperatorTuple ι₃)
      (x_s x_t x_u : MPt) (i₁ i₂ : ι₁) (j₁ j₂ : ι₂) (l₁ l₂ : ι₃)
      (U_s1 U_s2 U_t1 U_t2 U_u1 U_u2 D_ov_s D_ov_t D_ov_u D3_s D3_t D3_u : Set F1PhasePt)
      (W_s1 W_s2 W_t1 W_t2 W_u1 : Set ((ℂ × ℂ) × ℂ))
      (Φ_a1 Φ_a2 Φ_b1 Φ_b2 φ_s_12 φ_t_12 φ_u_12 : F1PhasePt → F1PhasePt)
      (k_i k_j l_i l_j φ_s φ_t φ_u : F1ZSym → F1ZSym)
      (U_ij U_jk U_ik V_ij V_jk V_ik C_s C_t C_u : F1ZSym)
      (F_i F_j G_i G_j : OpModSec → OpModSec),
      IsOpen U_s1 → f1IsConic U_s1 → IsOpen U_s2 → f1IsConic U_s2 →
      IsOpen U_t1 → f1IsConic U_t1 → IsOpen U_t2 → f1IsConic U_t2 →
      IsOpen U_u1 → f1IsConic U_u1 → IsOpen U_u2 → f1IsConic U_u2 →
      IsOpen D_ov_s → f1IsConic D_ov_s → D_ov_s ⊆ U_s1 →
      IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t1 →
      IsOpen D_ov_u → f1IsConic D_ov_u → D_ov_u ⊆ U_u1 →
      IsOpen D3_s → f1IsConic D3_s → D3_s ⊆ D_ov_s →
      IsOpen D3_t → f1IsConic D3_t → D3_t ⊆ D_ov_t →
      IsOpen D3_u → f1IsConic D3_u → D3_u ⊆ D_ov_u →
      Set.MapsTo Φ_a1 U_t1 U_s1 → Set.MapsTo Φ_a2 U_t2 U_s2 →
      Set.MapsTo Φ_b1 U_u1 U_t1 → Set.MapsTo Φ_b2 U_u2 U_t2 →
      Set.MapsTo φ_s_12 D_ov_s U_s2 → Set.MapsTo φ_t_12 D_ov_t U_t2 →
      Set.MapsTo φ_u_12 D_ov_u U_u2 →
      Set.MapsTo Φ_a1 D_ov_t D_ov_s → Set.MapsTo Φ_b1 D_ov_u D_ov_t →
      Set.MapsTo Φ_a1 D3_t D3_s → Set.MapsTo Φ_b1 D3_u D3_t →
      Set.MapsTo φ_u_12 D3_u U_u2 → Set.MapsTo (fun q => Φ_b2 (φ_u_12 q)) D3_u U_t2 →
      (∀ q ∈ D_ov_u, Φ_b2 (φ_u_12 q) = φ_t_12 (Φ_b1 q)) →
      ContinuousOn Φ_a1 U_t1 →
      (∀ q ∈ U_t1, ∀ c : ℂ, c ≠ 0 → Φ_a1 (q.1, c • q.2) = ((Φ_a1 q).1, c • (Φ_a1 q).2)) →
      ContinuousOn Φ_a2 U_t2 →
      (∀ q ∈ U_t2, ∀ c : ℂ, c ≠ 0 → Φ_a2 (q.1, c • q.2) = ((Φ_a2 q).1, c • (Φ_a2 q).2)) →
      ContinuousOn Φ_b2 U_u2 →
      (∀ q ∈ U_u2, ∀ c : ℂ, c ≠ 0 → Φ_b2 (q.1, c • q.2) = ((Φ_b2 q).1, c • (Φ_b2 q).2)) →
      ContinuousOn φ_t_12 D_ov_t →
      (∀ q ∈ D_ov_t, ∀ c : ℂ, c ≠ 0 → φ_t_12 (q.1, c • q.2) = ((φ_t_12 q).1, c • (φ_t_12 q).2)) →
      f1IsSheafLocalOpMap U_s1 U_t1 k_i Φ_a1 →
      f1IsSheafLocalOpMap U_s2 U_t2 k_j Φ_a2 →
      f1IsSheafLocalOpMap U_t1 U_u1 l_i Φ_b1 →
      f1IsSheafLocalOpMap U_t2 U_u2 l_j Φ_b2 →
      f1IsSheafLocalOpMap U_s2 D_ov_s φ_s φ_s_12 →
      f1IsSheafLocalOpMap U_t2 D_ov_t φ_t φ_t_12 →
      f1IsSheafLocalOpMap U_u2 D_ov_u φ_u φ_u_12 →
      g5IsNormalizedUnitary U_t2 U_jk → g5IsNormalizedUnitary D3_t U_ik →
      g5IsNormalizedUnitary U_u2 V_jk → g5IsNormalizedUnitary D3_u V_ik →
      f1ZIsAnalytic 0 D3_s C_s → f1ZIsAnalytic 0 D3_t C_t → f1ZIsAnalytic 0 D3_u C_u →
      (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_t →
        Set.MapsTo (fun q => Φ_a2 (φ_t_12 q)) V_t V_s →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_t (k_i (φ_s P)) (g5Ad U_ij m (φ_t (k_j P)))) →
      (∀ V_t V_u, IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t2 →
        IsOpen V_u → f1IsConic V_u → V_u ⊆ D_ov_u →
        Set.MapsTo (fun q => Φ_b2 (φ_u_12 q)) V_u V_t →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_u (l_i (φ_t P)) (g5Ad V_ij m (φ_u (l_j P)))) →
      OpIsLocallyStandardModuleAtV2 O_t x_t →
      OpIsLocallyStandardModuleAtV2 O_u x_u →
      OpModDomLiftsInto O_t x_t j₁ D_ov_t W_t1 →
      OpModDomLiftsInto O_u x_u l₁ D_ov_u W_u1 →
      U_t1 = D_ov_t → U_u1 = D_ov_u →
      (∀ d v, opModIsAnalytic d W_s2 v →
        opModIsAnalytic d W_s1 (O_s.tauMod x_s i₁ i₂ v) ∧
        opModIsAnalytic d W_t2 (F_j v) ∧
        opModIsAnalytic d W_t1 (O_t.tauMod x_t j₁ j₂ (F_j v))) →
      (∀ d w, opModIsAnalytic d W_t2 w →
        opModIsAnalytic d W_u1 (O_u.tauMod x_u l₁ l₂ (G_j w))) →
      J6ActualOpModComparisonRep U_s1 U_s2 D_ov_t D3_t W_s1 W_s2 W_t1
        k_i k_j φ_s φ_t U_ij U_jk U_ik C_s C_t
        (O_s.modAct x_s i₁) (O_t.modAct x_t j₁)
        (O_s.tauMod x_s i₁ i₂) (O_t.tauMod x_t j₁ j₂) F_i F_j →
      J6ActualOpModComparisonRep U_t1 U_t2 D_ov_u D3_u W_t1 W_t2 W_u1
        l_i l_j φ_t φ_u V_ij V_jk V_ik C_t C_u
        (O_t.modAct x_t j₁) (O_u.modAct x_u l₁)
        (O_t.tauMod x_t j₁ j₂) (O_u.tauMod x_u l₁ l₂) G_i G_j →
      let W_ij := j6CompUnit l_i U_ij V_ij
      let W_jk := j6CompUnit l_j U_jk V_jk
      let W_ik := j6CompUnit l_i U_ik V_ik
      f1IsSheafLocalOpMap U_s1 U_u1 (l_i ∘ k_i) (Φ_a1 ∘ Φ_b1) ∧
      J6ActualOpModComparisonRep U_s1 U_s2 D_ov_u D3_u W_s1 W_s2 W_u1
        (l_i ∘ k_i) (l_j ∘ k_j) φ_s φ_u W_ij W_jk W_ik C_s C_u
        (O_s.modAct x_s i₁) (O_u.modAct x_u l₁)
        (O_s.tauMod x_s i₁ i₂) (O_u.tauMod x_u l₁ l₂) (G_i ∘ F_i) (G_j ∘ F_j)) ∧
   -- (1b) Equivalence descent R = Q * l_i(P) across composed operator/module representatives.
   (∀ (U_s U_t U_u U_t2 U_u2 D_ov_t D_ov_u : Set F1PhasePt)
      (Φ_a Φ_b Φ_b2 φ_t φ_u : F1PhasePt → F1PhasePt)
      (k_i k_i' l_i l_i' l_j φ_t_op φ_u_op : F1ZSym → F1ZSym)
      (U_ij U_ij' V_ij V_ij' P₁ P₂ Q₁ Q₂ : F1ZSym),
      IsOpen U_s → f1IsConic U_s → IsOpen U_t → f1IsConic U_t → IsOpen U_u → f1IsConic U_u →
      IsOpen U_t2 → f1IsConic U_t2 → IsOpen U_u2 → f1IsConic U_u2 →
      IsOpen D_ov_t → f1IsConic D_ov_t → D_ov_t ⊆ U_t →
      IsOpen D_ov_u → f1IsConic D_ov_u → D_ov_u ⊆ U_u →
      Set.MapsTo Φ_a U_t U_s → Set.MapsTo Φ_b U_u U_t →
      Set.MapsTo Φ_b2 U_u2 U_t2 →
      Set.MapsTo φ_t D_ov_t U_t2 → Set.MapsTo φ_u D_ov_u U_u2 →
      Set.MapsTo Φ_b D_ov_u D_ov_t →
      f1IsSheafLocalOpMap U_s U_t k_i Φ_a → f1IsSheafLocalOpMap U_s U_t k_i' Φ_a →
      f1IsSheafLocalOpMap U_t U_u l_i Φ_b → f1IsSheafLocalOpMap U_t U_u l_i' Φ_b →
      f1IsSheafLocalOpMap U_t2 U_u2 l_j Φ_b2 →
      f1IsSheafLocalOpMap U_t2 D_ov_t φ_t_op φ_t → f1IsSheafLocalOpMap U_u2 D_ov_u φ_u_op φ_u →
      g5IsNormalizedUnitary U_t P₁ → g5IsNormalizedUnitary U_t2 P₂ →
      g5IsNormalizedUnitary U_u Q₁ → g5IsNormalizedUnitary U_u2 Q₂ →
      g5IsNormalizedUnitary D_ov_t U_ij → g5IsNormalizedUnitary D_ov_t U_ij' →
      g5IsNormalizedUnitary D_ov_u V_ij → g5IsNormalizedUnitary D_ov_u V_ij' →
      (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t →
        Set.MapsTo Φ_a V_t V_s →
        ∀ m A, f1ZIsAnalytic m V_s A → f1ZEqOn V_t (k_i' A) (g5Ad P₁ m (k_i A))) →
      (∀ V_t V_u, IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t →
        IsOpen V_u → f1IsConic V_u → V_u ⊆ U_u →
        Set.MapsTo Φ_b V_u V_t →
        ∀ m B, f1ZIsAnalytic m V_t B → f1ZEqOn V_u (l_i' B) (g5Ad Q₁ m (l_i B))) →
      (∀ m B, f1ZIsAnalytic m U_t2 B →
        f1ZEqOn D_ov_u (l_i (φ_t_op B)) (g5Ad V_ij m (φ_u_op (l_j B)))) →
      f1ZEqOn D_ov_t (f1ZProd 0 0 U_ij' (φ_t_op P₂)) (f1ZProd 0 0 P₁ U_ij) →
      f1ZEqOn D_ov_u (f1ZProd 0 0 V_ij' (φ_u_op Q₂)) (f1ZProd 0 0 Q₁ V_ij) →
      let R₁ := j6CompEquivUnit l_i P₁ Q₁
      let R₂ := j6CompEquivUnit l_j P₂ Q₂
      let W_ij := j6CompUnit l_i U_ij V_ij
      let W_ij' := j6CompUnit l_i' U_ij' V_ij'
      g5IsNormalizedUnitary U_u R₁ ∧
      (∀ m A, f1ZIsAnalytic m U_s A → f1ZEqOn U_u (l_i' (k_i' A)) (g5Ad R₁ m (l_i (k_i A)))) ∧
      J6NormalizedRepComparison D_ov_u φ_u_op W_ij' W_ij R₁ R₂) ∧
   -- (1c) Normalized representative comparison T^{13}_{ij} φ^u_{ij}(P_j) = P_i W_{ij},
   --      identity lift retaining C_{ijk}, contractible groupoid, and tethered nontrivial 3-chart witness.
   ((∀ (U_Wj U_Vj W_ij W_j : Set F1PhasePt)
      (k_i k_j l_i l_j k13_i k13_j φ_s φ_t φ_u : F1ZSym → F1ZSym)
      (El_i Eφ_u : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (U_ij V_ij T13_ij P_i P_j : F1ZSym),
      IsOpen W_ij → f1IsConic W_ij → W_ij ⊆ f1ConicSector →
      f1IsLocalOpMap U_Vj W_ij l_i El_i →
      f1IsLocalOpMap W_j W_ij φ_u Eφ_u →
      g5IsNormalizedUnitary U_Vj U_ij →
      g5IsNormalizedUnitary W_ij V_ij →
      g5IsNormalizedUnitary W_ij T13_ij →
      g5IsNormalizedUnitary W_ij P_i →
      g5IsNormalizedUnitary W_j P_j →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn U_Vj (k_i (φ_s P)) (g5Ad U_ij m (φ_t (k_j P))) ∧
        f1ZIsAnalytic m U_Vj (k_i (φ_s P)) ∧
        f1ZIsAnalytic m U_Vj (φ_t (k_j P))) →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn W_ij (l_i (φ_t (k_j P))) (g5Ad V_ij m (φ_u (l_j (k_j P)))) ∧
        f1ZIsAnalytic m W_j (l_j (k_j P))) →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn W_ij (k13_i (φ_s P)) (g5Ad T13_ij m (φ_u (k13_j P))) ∧
        f1ZEqOn W_ij (k13_i (φ_s P)) (g5Ad P_i m (l_i (k_i (φ_s P)))) ∧
        f1ZEqOn W_j (k13_j P) (g5Ad P_j m (l_j (k_j P)))) →
      (∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 U_Wj P_a ∧ f1ZEqOn W_ij (φ_u (k13_j P_a)) (f1ZCoordY a)) →
      J6NormalizedRepComparison W_ij φ_u T13_ij (j6CompUnit l_i U_ij V_ij) P_i P_j) ∧
    (∀ (U_j W_ij W_ijk : Set F1PhasePt) (φ_ij : F1ZSym → F1ZSym)
      (E_ij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (C_ijk : F1ZSym),
      f1IsLocalOpMap U_j W_ij φ_ij E_ij → W_ijk ⊆ W_ij → g5IsNormalizedUnitary W_ijk C_ijk →
      g5SatisfiesOpPhysicalDescent U_j W_ij id id φ_ij φ_ij f1ZOne ∧
      g5SatisfiesBothAssocDescent W_ijk id φ_ij f1ZOne f1ZOne f1ZOne C_ijk C_ijk) ∧
    (∀ (U_src W_tgt : Set F1PhasePt) (k₁ k₂ k₃ : F1ZSym → F1ZSym)
      (P₁₂ P₂₃ P₁₃ : F1ZSym),
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ f1ConicSector →
      g5IsNormalizedUnitary W_tgt P₁₂ →
      g5IsNormalizedUnitary W_tgt P₂₃ →
      g5IsNormalizedUnitary W_tgt P₁₃ →
      (∀ m P, f1ZIsAnalytic m U_src P →
        f1ZIsAnalytic m W_tgt (k₁ P) ∧
        f1ZEqOn W_tgt (k₂ P) (g5Ad P₁₂ m (k₁ P)) ∧
        f1ZEqOn W_tgt (k₃ P) (g5Ad P₂₃ m (k₂ P)) ∧
        f1ZEqOn W_tgt (k₃ P) (g5Ad P₁₃ m (k₁ P))) →
      (∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 U_src P_a ∧ f1ZEqOn W_tgt (k₁ P_a) (f1ZCoordY a)) →
      f1ZEqOn W_tgt (f1ZProd 0 0 P₂₃ P₁₂) P₁₃ ∧
      (∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn W_tgt (k₁ P) (g5Ad (f1ZAdjoint 0 P₁₂) m (k₂ P)))) ∧
    (∃ (k : Fin 3 → F1ZSym → F1ZSym)
      (φV φU : Fin 3 → Fin 3 → F1ZSym → F1ZSym)
      (T : Fin 3 → Fin 3 → F1ZSym) (C_U C_V : F1ZSym),
      (∀ i, f1IsLocalOpMap f1ConicSector f1ConicSector (k i) id) ∧
      (∀ i j, f1IsLocalOpMap f1ConicSector f1ConicSector (φV i j) id ∧
        f1IsLocalOpMap f1ConicSector f1ConicSector (φU i j) id ∧
        g5IsNormalizedUnitary f1ConicSector (T i j) ∧
        g5SatisfiesOpPhysicalDescent f1ConicSector f1ConicSector (k i) (k j) (φV i j) (φU i j) (T i j)) ∧
      g5IsNormalizedUnitary f1ConicSector C_U ∧
      g5IsNormalizedUnitary f1ConicSector C_V ∧
      (∀ m P, f1ZIsAnalytic m f1ConicSector P →
        f1ZEqOn f1ConicSector (φU 0 1 (φU 1 2 P)) (g5Ad C_U m (φU 0 2 P)) ∧
        f1ZEqOn f1ConicSector (φV 0 1 (φV 1 2 P)) (g5Ad C_V m (φV 0 2 P))) ∧
      g5SatisfiesBothAssocDescent f1ConicSector (k 0) (φU 0 1) (T 0 1) (T 1 2) (T 0 2) C_U C_V ∧
      ∃ q ∈ f1ConicSector,
        C_U (-1) q.1 q.2 ≠ 0 ∧ C_V (-1) q.1 q.2 ≠ 0 ∧
        C_U (-1) q.1 q.2 ≠ C_V (-1) q.1 q.2 ∧
        T 0 1 (-1) q.1 q.2 ≠ 0 ∧ T 1 2 (-1) q.1 q.2 ≠ 0 ∧
        g5Ad (T 0 1) 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0))) ∧
  -- =========================================================================
  -- (2) Simultaneous Output Diagram 𝒫(O), Pre-Admission Raywise Equivalence,
  --     Comparison β_O = Q(θ_O) ∘ ρ_O, and Off-Shell Spin/Pencil Bridge
  -- =========================================================================
  ((∀ (Λ₁ Λ₂ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ₁ O → IsIndependentOperatorObjectV2 Λ₂ O → Λ₁ = Λ₂) ∧
   (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ O →
      ∃ gE : MetricField, J6SimultaneousOutputDiagram Λ O gE) ∧
   -- Genuine pre-admission raywise equivalence on regular affine domains (NO admission assumed)
   (∀ (ι : Type) (D : I2ProjectiveInfinityData ι),
      J2IsRegularAffineDomain D →
      let C := i2ToCalibratedAffine D
      ∃ g : MetricField,
        CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric ∧
        (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] g) ∧
        ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
          let gAux := normalRescaledMetric g ω
          let I := normalProlongationI gAux ω
          let Λ := normalProlongationLambda gAux ω 0
          (∀ᶠ x in 𝓝 (0 : Point),
            ∀ s : Point → Fin 6 → ℂ,
              (J2IsSkyRayParallelAt C gAux s x ↔ J2IsNullRayParallelAt gAux s x) ∧
              (J2IsNullRayParallelAt gAux s x ↔ ∀ v : Point, normalTractorD gAux s x v = 0)) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            ∀ᶠ x in 𝓝 (0 : Point), J2IsSkyRayParallelAt C gAux I x) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            ∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD gAux I x v = 0) ∧
          (I2IsAdmittedProjectiveInfinity Λ D ↔
            I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0)) ∧
   (∀ (Λ : ℂ) (ι α : Type) [Fintype α] (O : IndependentOperatorTuple ι) (x_s : MPt → MPt)
      {rs : MPt → ι → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs),
      IsIndependentOperatorObjectV2 Λ O →
      J6SkyCoveringRootAtlas O x_s Cs →
      ∃ gE : MetricField, J6SimultaneousBetaComparison Λ O x_s Cs gE) ∧
   (∀ (Λ : ℂ) (ι α : Type) (O : IndependentOperatorTuple ι) (x : MPt → MPt)
      (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ => O) x),
      IsIndependentOperatorObjectV2 Λ O →
      J6HasLocalRootedCalibration O x R_old →
      ∃ (n : ℕ) (Q_FO : IndependentOperatorTuple (Fin n))
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
        (Froot : Finset α),
        let keep : MPt → Fin n → H3ModQ → Prop :=
          fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_FO.modDom 0 i
        IsIndependentOperatorObjectV2 Λ Q_FO ∧ h4HasOrder0SymbolLaw Q_FO ∧
        Q_FO.e0 = O.e0 ∧ Q_FO.beta0 = O.beta0 ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_FO) h_to ∧
        IsCalibratedAffineComparison (opToCalibratedAffine Q_FO) (opToCalibratedAffine O) h_from ∧
        h_to.base = id ∧ h_from.base = id ∧
        ∃ A_Q : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n)
            (fun _ : MPt => Q_FO) (fun _ => (0 : MPt)) keep,
          h4FixedRootChartSelectedPhysicalCounitV1 Λ O Q_FO 1 (fun _ => 1) id id h_to h_from
            x (fun _ => (0 : MPt)) (h1LocalSlitFiniteRestrictionV1 R_old Froot) A_Q) ∧
   -- Off-shell J.1/I.3/J.2 bridge & curved transported optical point-plane pencil along Ex
   ((∀ (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ),
      j1FullSpinConn U V (c • θ) θ = i3FullLTConn c U V θ) ∧
    (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      j1ExteriorSquareMap σ μ ρ = i3ExteriorSquareMap σ μ ρ) ∧
    (∀ (g inverse : MetricField) (x : Point),
      x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) →
      (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
      ∀ (a : Index) (Λ : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
        let U := ActualSpinConnection.unprimed g inverse x a
        let V := ActualSpinConnection.primed g inverse x a
        SpinConnectionAlgebra.TraceFree U ∧ SpinConnectionAlgebra.TraceFree V ∧
        (j1FullSpinConn U V ((Λ / 6) • θ) θ).trace = 0 ∧
        i3CovExtDeriv (i3FullLTConn (Λ / 6) U V θ) 0 (i3InfinityCov (Λ / 6)) = 0) ∧
    (∀ (T_LT Ex Ex' : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
      T_LT * Ex = Ex' →
      Submodule.map (Matrix.toLin' T_LT) (j6TransportedPencilPlane Ex μ a b) =
        j6TransportedPencilPlane Ex' μ a b) ∧
    (∀ (Ex : Matrix (Fin 4) (Fin 4) ℂ) (k : Point) (a b : ℂ),
      Ex.det = 1 → k ≠ 0 → metricPair FixedTangent.metric k k = 0 →
      (a ≠ 0 ∨ b ≠ 0) →
      Module.finrank ℂ (j6TransportedPencilPlane Ex (i3SolderMat k) a b) = 2 ∧
      (j6TransportedPencilPlane Ex (i3SolderMat k) a b : Set (Fin 4 → ℂ)) =
        (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex
          (j4PencilMat (i3SolderMat k) a b))) : Set (Fin 4 → ℂ)) ∧
      (j6TransportedPencilPlane Ex (i3SolderMat k) 1 0 : Set (Fin 4 → ℂ)) =
        (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex (i3ExteriorSquareOfTractor trX))) :
          Set (Fin 4 → ℂ))))) ∧
  -- =========================================================================
  -- (3) Naturality β_{O₂} ∘ 𝒫(f) = Can(ℛ(f)) ∘ β_{O₁}, Moving-Frame Bundle Naturality,
  --     Normalized 2-Iso Identity Shadow, Sky-Covering Counit Uniqueness, & Central Spin
  -- =========================================================================
  ((∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' →
      ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
        IsIndependentOperatorObjectV2 Λ O₂ →
        CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ →
        IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
            ∀ (ι α β : Type) [Fintype α] [Fintype β]
              (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
              IsIndependentOperatorObjectV2 Λ O₁ →
              CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
              ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
                ∀ (comp : OpPhysicalComparison ι κ)
                  {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
                  (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
                  (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
                    (fun _ => comp.affHom.base 0) rt),
                  IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
                    J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp) ∧
   -- Moving-frame SL_4 gauge-transformation ODE & functorial bundle comparisons
   ((∀ (D : Set ℂ) (L dL Γ₁ G₁ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      J2IsRayMatrixODEOn D Γ₁ G₁ →
      (∀ t ∈ D, (L t).det = 1) →
      (∀ t ∈ D, ∀ i j : Fin 4, HasDerivAt (fun s => L s i j) (dL t i j) t) →
      let G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => L t * G₁ t * (L 0)⁻¹
      J2IsRayMatrixODEOn D (j6MovingGaugeConn L dL Γ₁) G₂ ∧
      ((∀ t ∈ D, (G₁ t).det = 1) → ∀ t ∈ D, (G₂ t).det = 1)) ∧
    (∀ {ι κ μ : Type}
      (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
      (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ))
      (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (T₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (T₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (T₃ : μ → μ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (idx₁ : ι → κ) (idx₂ : κ → μ)
      (f₁ : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (f₂ : κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (B₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (B₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i, DifferentiableOn ℂ (f₁ i) (U₁ i) ∧ Set.MapsTo (f₁ i) (U₁ i) (U₂ (idx₁ i))) →
      (∀ i j, ∀ w ∈ O₁ i j, f₁ i w ∈ O₂ (idx₁ i) (idx₁ j) ∧
        f₁ j (φ₁ i j w) = φ₂ (idx₁ i) (idx₁ j) (f₁ i w)) →
      J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₂ idx₁ f₁ B₁ →
      J6MovingBundleComparison U₂ O₂ φ₂ T₂ T₃ idx₂ f₂ B₂ →
      J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₃ (idx₂ ∘ idx₁) (fun i w => f₂ (idx₁ i) (f₁ i w))
        (j6CompBundleMap idx₁ f₁ B₁ B₂))) ∧
   -- Normalized 2-isomorphism identity shadow, sky-covering counit uniqueness, & central Spin (-1, -1)
   ((∀ (ι κ : Type) (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
      (c₁ c₂ : OpPhysicalComparison ι κ) (P : ι → κ → F1ZSym),
      OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P →
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
          c₁.affHom c₂.affHom ∧
        c₁.spin = c₂.spin ∧
        j3RelativeLTMatrix c₁ c₂ = 1 ∧
        (∀ (D : Set ℂ) (Γ G₁ G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
          IsOpen D → Convex ℝ D → (∀ t ∈ D, (Γ t).trace = 0) →
          J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix (j3InducedLTMatrix c₁) (Γ t)) G₁ →
          J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix (j3InducedLTMatrix c₂) (Γ t)) G₂ →
          ∀ t ∈ D, G₁ t = G₂ t)) ∧
    -- Sky-covering exact counit 2-iso uniqueness (non-vacuous on all matched central-sky points)
    (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c₁ c₂ : OpPhysicalComparison ι κ} {P P' : ι → κ → F1ZSym}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
      (Ct₁ : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
        (fun _ => c₁.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O₁ → IsIndependentOperatorObjectV2 Lam O₂ →
      IsRootedOpPhysicalComparisonV1 O₁ O₂ rho E phi psi c₁ Cs Ct₁ →
      OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P →
      OpNormalizedCompIsoV2 O₁ O₂ c₁ c₂ P' →
      ∃ W_eq : ι → κ → Set F1PhasePt,
        (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
          W_eq i j ⊆ opCompDtgt O₁ O₂ c₁.affHom i j ∩ opCompDtgt O₁ O₂ c₂.affHom i j ∧
          f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
        (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
          t' ≠ 0 →
          let p := O₁.Q 0 ab1 ab2 z
          let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
          AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
          atlasCoord O₁.phiY p i ∈ c₁.affHom.Vsrc i →
          atlasCoord O₁.phiY p i ∈ c₂.affHom.Vsrc i →
          atlasCoord O₂.phiY p' j ∈ c₁.affHom.Vtgt j →
          atlasCoord O₂.phiY p' j ∈ c₂.affHom.Vtgt j →
          AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
          AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
          f1ContactToPhase (atlasCoord O₂.phiY p' j) t' ∈ W_eq i j)) ∧
    (let Lc := i3FullSpinMatrix FullSpinGroup.central
     Lc = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ Lc ≠ 1 ∧ Lc.det = 1 ∧
     (∀ Z : Fin 4 → ℂ, Z ≠ 0 → Lc.mulVec Z = -Z ∧ Lc.mulVec Z ≠ Z) ∧
     (∀ (k : Point) (a b : ℂ),
       Matrix.toLin' Lc '' (j4PencilKer (i3SolderMat k) a b : Set (Fin 4 → ℂ)) =
         (j4PencilKer (i3SolderMat k) a b : Set (Fin 4 → ℂ))) ∧
     (∀ (Λ : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι)
       (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point),
       IsIndependentOperatorObjectV2 Λ O →
       IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
         rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
       ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι),
         IsIndependentOperatorObjectV2 Λ R ∧ IsOpFiniteRefinementV2 O R ref ∧
         IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
         IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) ∧
         j3InducedLTMatrix (h4IdOpComparison R FullSpinGroup.central) =
           -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
         ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1)
           (h4IdOpComparison R FullSpinGroup.central))))) ∧
  -- =========================================================================
  -- (4) Source-Side Simultaneous Comparison α_A = Can(η_A) ∘ β_{𝒮_op A}
  --     and Pre-Admission §5 Trial Defect / Six Flat Scale Modes
  -- =========================================================================
  ((-- (4a) Six flat scale normalizations (+12 γ, zero division by Λ) & unconditional square-zero extension
    (∀ (a₀ : ℂ) (b₀ : MPt →L[ℂ] ℂ) (dLam : ℂ),
      ∃! p : ℂ × (MPt →L[ℂ] ℂ) × ℂ,
        j5FlatScaleMode p.1 p.2.1 p.2.2 0 = a₀ ∧
        fderiv ℂ (j5FlatScaleMode p.1 p.2.1 p.2.2) 0 = b₀ ∧
        deriv (fun t : ℂ =>
          normalProlongationLambda (fun _ => FixedTangent.metric)
            (fun x => 1 + t * j5FlatScaleMode p.1 p.2.1 p.2.2 x) 0) 0 = dLam) ∧
    (∀ {U : Set MPt}, IsOpen U → (0 : MPt) ∈ U → ∀ {N : ℕ} {d₁ : ℂ → MPt → ℂ} {A : ℂ → MetricField}
      (lamTarget : ℂ),
      (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) →
      (∀ x ∈ U, ∀ i j : Index, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 i j) (0, x)) →
      (∀ x ∈ U, d₁ 0 x = 1) → (∀ x ∈ U, A 0 x = FixedTangent.metric) →
      let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x
      let lamStar : ℂ := ampTaylorCoeff (fun ε => generationEinsteinTrace (g₁ ε) 0) (N + 1)
      let γ : ℂ := (lamTarget - lamStar) / 12
      let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * (γ * j5FlatQuad x)
      let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
      (∀ x ∈ U, ∀ i j : Index,
        jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₂ ε) x i j) =
          jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₁ ε) x i j)) ∧
      ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) 0) (N + 1) = lamTarget) ∧
    -- Unconditional highest square-zero linear extension of D.5 splitting
    (∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (a : V →ₗ[ℂ] D5Q (n + 2)) (Z : V →ₗ[ℂ] D5W (n + 2)),
      J6GeneralSquareZeroCorrection (n + 2) a Z) ∧
    -- Uncorrected §5 trial stage coupling J.1 defect + D.9 mismatch + certified WKernelZ1 & E_iso on SAME R_rad
    (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
      (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
      HasNonCircularSec5TrialStageAt P a E N p →
      let C := E.trial N p
      let R := E.trialReadout N p
      let g_trial := R.lift.rawMetric
      (∃ r_pt : ℝ, 0 < r_pt ∧
        ∀ x ∈ Metric.ball (0 : MPt) r_pt, ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a₁ b₁ : Index,
          j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1) 0 = 0 ∧
          j1LowerMu (g_trial ε x)
            (j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1)) b₁ =
            generationTraceFreeSchouten (g_trial ε) x a₁ b₁ ∧
          j1NormalTractorDefect (g_trial ε) (fun _ => 1) x (Pi.single a₁ 1) 5 =
            -(1 / 4 : ℂ) * coordPartial a₁ (normalSchoutenTrace (g_trial ε)) x) ∧
      (∃ R_rad : ℝ, 1 < R_rad ∧
        (∀ m : ℕ, h5TrialClockCochain C R R_rad m = h5D9Cochain C R R_rad m) ∧
        (∀ n : ℕ,
          let m := n + 2
          let r_m := h5D9Cochain C R R_rad m
          let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial m
          ∃ (hr : WKernelZ1 R_rad m r_m) (E_iso : WWeightedH1 R_rad m ≃ₗ[ℂ] D5Q m),
            let cls : D5Q m := E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R_rad m))
            (∀ (r : wKernelCocycles R_rad m) (A : d5SymTF n) (u : WChart0),
              WConnects R_rad m r A.1 u →
                E_iso (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
            WConnects R_rad m (⟨r_m, hr⟩ : wKernelCocycles R_rad m)
              A_m.1 (wTrialPrimitive A_m.1) ∧
            cls = Submodule.Quotient.mk A_m ∧
            cls = (E.stage (N + 1) p).opticalClass m ∧
            d5SymbolD m cls = 0 ∧
            ∀ Z : D5W m,
              d5Obstruction m (-d5L m cls + d5Iota m Z) = -cls ∧
              d5Record m (-d5L m cls + d5Iota m Z) = Z ∧
              ∀ c : D5C m, d5Obstruction m c = -cls → d5Record m c = Z →
                c = -d5L m cls + d5Iota m Z) ∧
        H5D9CorrectionAt P a E N p R_rad (h5D9Cochain C R R_rad)))) ∧
   -- (4b) Post-admission source-side simultaneous comparison α_A = Can(η_A) ∘ β_{𝒮_op A}
   (∀ (Λ : ℂ) (ι α : Type) [Fintype α] (O_A : IndependentOperatorTuple ι) (x_s : MPt → MPt)
      {rs : MPt → ι → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_A) x_s rs)
      (g_A : MetricField),
      IsIndependentOperatorObjectV2 Λ O_A →
      J6SkyCoveringRootAtlas O_A x_s Cs →
      IsMarkedEinsteinGerm Λ g_A →
      (∀ g_read : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O_A) g_read →
        germPlusRecord Λ g_read = germPlusRecord Λ g_A ∧
        germMinusRecord Λ g_read = germMinusRecord Λ g_A) →
      ∃ g_read : MetricField, J6SourceSideAlphaComparison Λ O_A x_s Cs g_read g_A)) ∧
  -- =========================================================================
  -- (5) Typed Coupled Lorentz Compatibility (J.7 + G.5 + H.4 + Curved 𝒯_{LT,ray})
  -- =========================================================================
  ((-- (5a) Infinitesimal i3FullLTConn Hermitian pairing, curved ray-ODE conservation law,
    --      curved descended ray-space cocycle antilinear duality & J_LT^* ∘ J_LT = id
    (∀ Z : Fin 4 → ℂ, j7AntilinearDualComp (j7AntilinearDual Z) = Z) ∧
    (∀ W : Fin 4 → ℂ, j7AntilinearDual (j7AntilinearDualComp W) = W) ∧
    (∀ (c₁ : ℂ) (U₁ V₁ θ₁ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3FullLTConn c₁ U₁ V₁ θ₁).conjTranspose * j7HermitianH +
        j7HermitianH * i3FullLTConn (star c₁) (V₁.map star) (U₁.map star) θ₁.conjTranspose = 0) ∧
    (∀ (D : Set ℂ) (Γ₁ Γ₂ G₁ G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      Convex ℝ D → (∀ t ∈ D, star t ∈ D) →
      J2IsRayMatrixODEOn D Γ₁ G₁ →
      J2IsRayMatrixODEOn D Γ₂ G₂ →
      (∀ t ∈ D, (Γ₁ (star t)).conjTranspose * j7HermitianH + j7HermitianH * Γ₂ t = 0) →
      (∀ t ∈ D, (G₁ (star t)).conjTranspose * j7HermitianH * G₂ t = j7HermitianH) ∧
      (∀ t : ℝ, (t : ℂ) ∈ D →
        (G₁ (t : ℂ)).conjTranspose * j7HermitianH * G₂ (t : ℂ) = j7HermitianH)) ∧
    (∀ {ι : Type} (Λ₁ : ℂ) (g₁ g₂ : MetricField) (O₁ : ι → ι → Set (Fin 5 → ℂ))
      (L_F1 L_F2 : Point → Matrix (Fin 4) (Fin 4) ℂ)
      (F₁ F₂ : Point → Matrix Index Index ℂ)
      (γ₁ γ₂ : Point → Point → ℂ → Point)
      (P_LT1 P_LT2 : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (Tm : ℝ) (e : ι ≃ Bool × Bool)
      (φ₁ φ₂ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (σ_ch : ι → ι) (ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
      (∀ i j, ∀ w ∈ O₁ i j,
        let y₁ := hitBase (e i) w
        let y₁' := hitBase (e j) (φ₁ i j w)
        let k₁ := canonDir F₁ (e i) w
        let τ₁ := hitTime F₁ γ₁ Tm e φ₁ i j w
        let y₂ := hitBase (e (σ_ch i)) (ι_ray w)
        let y₂' := hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))
        let k₂ := canonDir F₂ (e (σ_ch i)) (ι_ray w)
        let τ₂ := hitTime F₂ γ₂ Tm e φ₂ (σ_ch i) (σ_ch j) (ι_ray w)
        (L_F1 y₁).det = 1 ∧ (L_F1 y₁').det = 1 ∧
        (L_F2 y₂).det = 1 ∧ (L_F2 y₂').det = 1 ∧
        (L_F1 y₁).conjTranspose * j7HermitianH * L_F2 y₂ = j7HermitianH ∧
        (L_F1 y₁').conjTranspose * j7HermitianH * L_F2 y₂' = j7HermitianH ∧
        ‖τ₂‖ < Tm ∧ τ₁ = star τ₂ ∧
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn Λ₁ g₁ F₁ (γ₁ y₁ k₁ t) (deriv (γ₁ y₁ k₁) t))
          (fun t => P_LT1 y₁ k₁ t) ∧
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn (star Λ₁) g₂ F₂ (γ₂ y₂ k₂ t) (deriv (γ₂ y₂ k₂) t))
          (fun t => P_LT2 y₂ k₂ t) ∧
        (∀ t : ℂ, ‖t‖ < Tm →
          let ω₁ := j6FrameConn g₁ F₁ (γ₁ y₁ k₁ (star t)) (deriv (γ₁ y₁ k₁) (star t))
          let ω₂ := j6FrameConn g₂ F₂ (γ₂ y₂ k₂ t) (deriv (γ₂ y₂ k₂) t)
          SpinConnectionAlgebra.alpha ω₂ = (SpinConnectionAlgebra.beta ω₁).map star ∧
          SpinConnectionAlgebra.beta ω₂ = (SpinConnectionAlgebra.alpha ω₁).map star ∧
          i3SolderMat ((F₂ (γ₂ y₂ k₂ t))⁻¹.mulVec (deriv (γ₂ y₂ k₂) t)) =
            (i3SolderMat ((F₁ (γ₁ y₁ k₁ (star t)))⁻¹.mulVec
              (deriv (γ₁ y₁ k₁) (star t)))).conjTranspose)) →
      J6CurvedLorentzPairedCocycle O₁
        (j2RayLTTransition L_F1 F₁ γ₁ P_LT1 Tm e φ₁)
        (j2RayLTTransition L_F2 F₂ γ₂ P_LT2 Tm e φ₂)
        σ_ch ι_ray)) ∧
   -- (5b) Full-spin & simultaneous-comparison Lorentz duality naturality + reality equivalence
   ((∀ (Λ : ℂ) (ι κ : Type) (comp : OpPhysicalComparison ι κ),
      J6LorentzDualityNaturality Λ comp) ∧
    (∀ (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin),
      IsSourceArrow Λ U a A V →
      IsSourceArrow (star Λ) (recordConjFreeLists U)
        (LorentzWavePair.sigma a) (spinConj A) (recordConjFreeLists V)) ∧
    (∀ (Λ : ℝ) (ι : Type) (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O →
      ∀ g : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) g →
        (IsLorentzRealRecordPair (Λ : ℂ)
            (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
          ∃ J : CalibratedAffineHom ι ι,
            IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J))) ∧
   -- (5c) Unconditional operator/module real-structure transport retaining nontrivial Z_U,
   --      strict s ≠ 1 scaling rejection, and pinned ruling-swapping & linear/analytic Lorentz witnesses.
   ((∀ {ι κ : Type} (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
      (i ci : ι) (j cj : κ) (U1 U1c U2 U2c : Set F1PhasePt)
      (W1 W1c W2 W2c : Set ((ℂ × ℂ) × ℂ))
      (ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv : F1PhasePt → F1PhasePt)
      (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 U_c V : F1ZSym)
      (j1 j1_c F FInv F_c F_cInv : OpModSec → OpModSec),
      OpIsLocallyStandardModuleAtV2 O₁ 0 → OpIsLocallyStandardModuleAtV2 O₂ 0 →
      OpModDomLiftsInto O₁ 0 i U1 W1 → OpModDomLiftsInto O₁ 0 ci U1c W1c →
      OpModDomLiftsInto O₂ 0 j U2 W2 → OpModDomLiftsInto O₂ 0 cj U2c W2c →
      Set.MapsTo ΦJ1c U1 (f1ConjPhaseSet U1c) → Set.MapsTo Φk U2 U1 →
      f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)) →
      f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)) →
      f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)) →
      f1IsLocalOpMap U2c U1c k_cInv (fun f q => f (ΦkcInv q)) →
      g5IsNormalizedUnitary U1 Z1 → g5IsNormalizedUnitary U1c U_c → g5IsNormalizedUnitary U2 V →
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P →
        f1ZEqOn U1 (J1_c (f1ZConj (J1 (f1ZConj P)))) (g5Ad Z1 m P)) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1c Q →
        f1ZEqOn U1c (k_cInv (k_c Q)) (g5Ad U_c m Q)) →
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P →
        f1ZEqOn U2 (k (kInv P)) (g5Ad V m P)) →
      h4IsOpModSemiOn (f1ConjPhaseSet U1) (opConjModDom W1) W1c
        ((conjOpTuple O₁).modAct 0 i) (O₁.modAct 0 ci) J1 j1 →
      h4IsOpModSemiOn (f1ConjPhaseSet U1c) (opConjModDom W1c) W1
        ((conjOpTuple O₁).modAct 0 ci) (O₁.modAct 0 i) J1_c j1_c →
      h4IsOpModSemiOn U1 W1 W2 (O₁.modAct 0 i) (O₂.modAct 0 j) k F →
      h4IsOpModSemiOn U2 W2 W1 (O₂.modAct 0 j) (O₁.modAct 0 i) kInv FInv →
      h4IsOpModSemiOn U1c W1c W2c (O₁.modAct 0 ci) (O₂.modAct 0 cj) k_c F_c →
      h4IsOpModSemiOn U2c W2c W1c (O₂.modAct 0 cj) (O₁.modAct 0 ci) k_cInv F_cInv →
      (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d W1 v →
        opModEqOn W1 (j1_c (opModSecConj (j1 (opModSecConj v)))) (O₁.modAct 0 i Z1 v)) →
      (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d W1c v →
        opModEqOn W1c (F_cInv (F_c v)) (O₁.modAct 0 ci U_c v)) →
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
        opModEqOn W2 (F (FInv w)) (O₂.modAct 0 j V w)) →
      let J2 : F1ZSym → F1ZSym := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P))))
      let J2_c : F1ZSym → F1ZSym := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
      let Z2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V
      let j2 : OpModSec → OpModSec := fun w => F_c (j1 (opModSecConj (FInv (opModSecConj w))))
      let j2_c : OpModSec → OpModSec := fun w => F (j1_c (opModSecConj (F_cInv (opModSecConj w))))
      g5IsNormalizedUnitary U2 Z2 ∧
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P →
        f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj P)))) (g5Ad Z2 m P)) ∧
      h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c
        ((conjOpTuple O₂).modAct 0 j) (O₂.modAct 0 cj) J2 j2 ∧
      h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2
        ((conjOpTuple O₂).modAct 0 cj) (O₂.modAct 0 j) J2_c j2_c ∧
      (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
        opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O₂.modAct 0 j Z2 w))) ∧
    (∀ (Λ : ℂ) (ι : Type) (O : IndependentOperatorTuple ι)
      (J_aff : CalibratedAffineHom ι ι) (chartSwap : ι → ι)
      (JOp : ι → F1ZSym → F1ZSym) (TOp : ι → ι → F1ZSym)
      (ZOp : ι → F1ZSym) (jMod : ι → OpModSec → OpModSec),
      IsIndependentOperatorObjectV2 Λ O →
      IsOpRealStructureV2 O J_aff chartSwap JOp TOp ZOp jMod →
      ∀ s : ℂ, s ≠ 1 →
        ¬ IsOpRealStructureV2 O J_aff chartSwap JOp TOp ZOp
          (fun i v => opModSmul s (jMod i v))) ∧
    (∃ (J_U J_cU : F1ZSym → F1ZSym)
        (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
        (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
        let W := g1ConeDom Set.univ
        f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧
        f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
        (∀ q ∈ f1ConicSector,
          EJ_U (fun x => x.1 1) q = q.1 2 ∧ EJ_U (fun x => x.1 2) q = q.1 1 ∧
          EJ_cU (fun x => x.1 1) q = q.1 2 ∧ EJ_cU (fun x => x.1 2) q = q.1 1) ∧
        g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
        g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧
        ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧
         (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
         (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
         (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
         (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U (g5ModFormConj f))) ∧
         (∀ d c f, g1ModIsAnalytic d W f →
           g1ModEqOn W (j_U (g5ModFormConj (g1ModSmul c f)))
             (g1ModSmul (star c) (j_U (g5ModFormConj f)))) ∧
         (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
           f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
           g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f)))
             (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) ∧
        ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧
         (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
         (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧
         (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
         (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU (g5ModFormConj f))) ∧
         (∀ d c f, g1ModIsAnalytic d W f →
           g1ModEqOn W (j_cU (g5ModFormConj (g1ModSmul c f)))
             (g1ModSmul (star c) (j_cU (g5ModFormConj f)))) ∧
         (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
           f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
           g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P f)))
             (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
        ∃ q ∈ f1ConicSector,
          Z_U (-1) q.1 q.2 ≠ 0 ∧
          g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
          J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠
            f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
          j_U g1ModGen 1 ![0, 0] 1 ≠ 0)))

end ProjectiveTwistorEinsteinGerms.Cards

end
