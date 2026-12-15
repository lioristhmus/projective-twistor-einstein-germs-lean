module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H1b): `ℭ_Λ` Groupoid Unit/Central/Germ Laws, 6D Vertical
Rigidity, Moving Inverse `(-A⁻¹ a, A⁻¹)`, Curved Associativity `δ_assoc`, and `Fin k` Path
Determinism (`T_h_4c2c_moving_groupoid_inv_assoc_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 1 registered `D_*` card;
single public proposition) for ALL `Lam : ℂ` (including `Lam = 0`, zero division by `Lam`, zero
legacy predicates) supplying the `ℭ_Λ` groupoid/inverse/associativity/rigidity cores for S2 (`M`):

1. **`ℭ_Λ` / §8.3 unit, central, germ-equivalence, left/right id, and 6D vertical rigidity cores**
   (both moving with `calPullbackAdm` and fixed-mark `id` with ZERO `calPullbackAdm`).
2. **`ℭ_Λ` moving inverse `(-A⁻¹ a, A⁻¹)` core** with both forward and reverse `IsArrowComposite`
   cancellations, `hFwd`, `hInv`, and germ round-trip `id` laws (using unconditional
   `T_8_3_general_germ_physical_hom_v1` Clause 3b with zero ray-radius shrink).
3. **Curved moving associativity `δ_assoc > 0`** (`dL = dR ∧ LL = LR` + `CalibratedAffinePhysicalArrowGermEq`
   of physical triple composites) and **`Fin k` path determinism**.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H1b): `ℭ_Λ` / §8.3 unit/central/germ/id laws, 6D vertical
rigidity (moving + fixed-mark `id`), moving inverse `(-A⁻¹ a, A⁻¹)`, curved moving associativity
`dL = dR ∧ LL = LR`, and `Fin k` path determinism across all `Lam : ℂ`. -/
def T_h_4c2c_moving_groupoid_inv_assoc_v1 : Prop :=
  let calPullbackAdm :=
    fun {ι : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (g hN : MetricField) (ρ : ℝ)
        (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point) =>
      IsCanonicalNormalChartOf Λ g hN ρ E φ ψ ∧
      ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        AnalyticAt ℂ F 0 →
        ψ (F 0) ∈ Metric.ball (0 : Point) ρ →
        φ (ψ (F 0)) = F 0 →
        HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C) ∧
        CalibratedAffineRecovers (calibratedAffineBasePullback F C)
          (ActualNonlinearMetricPullback.pullback F g)
  -- (1) `ℭ_Λ` / §8.3 groupoid unit/central laws, germ equivalence & identity laws, and 6D vertical rigidity.
  ((-- (1a) `IsArrowComposite` uniqueness, unit/central laws, and central spin non-triviality.
    (FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) ∧
      ∀ {Lam : ℂ} {g hN : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point},
        IsCanonicalNormalChartOf Lam g hN ρ E φ ψ →
        (∀ a A b B c₁ C₁ c₂ C₂,
          IsArrowComposite hN ρ E a A b B c₁ C₁ →
          IsArrowComposite hN ρ E a A b B c₂ C₂ →
          c₁ = c₂ ∧ C₁ = C₂) ∧
        (∀ a ∈ Metric.ball (0 : Point) ρ, ∀ A : FullSpinGroup.Spin,
          IsArrowComposite hN ρ E a A 0 1 a A ∧
          IsArrowComposite hN ρ E a A 0 FullSpinGroup.central a (A * FullSpinGroup.central) ∧
          IsArrowComposite hN ρ E 0 1 a A a A ∧
          IsArrowComposite hN ρ E 0 FullSpinGroup.central a A a (FullSpinGroup.central * A)))) ∧
   -- (1b) `CalibratedAffineComparisonGermEq` equivalence relation, pullback reduction, and left/right id laws.
   ((∀ {Lam : ℂ} {ι κ : Type}
        {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
        {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
        {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin},
        IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A →
        IsCalibratedAffineComparison C1 (calibratedAffineBasePullback h.base C2) { h with base := id } ∧
        CalibratedAffineComparisonGermEq C1 C2 h h ∧
        CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C1 (idCalibratedAffineHom C1) h) h ∧
        CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C2 h (idCalibratedAffineHom C2)) h) ∧
    (∀ {Lam : ℂ} {ι κ : Type}
        {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
        {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
        {h1 h2 : CalibratedAffineHom ι κ} {A1 A2 : FullSpinGroup.Spin},
        IsCalibratedAffineObject Lam C1 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2 A2 →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h1, A1) (h2, A2) →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h2, A2) (h1, A1)) ∧
    (∀ {Lam : ℂ} {ι κ : Type}
        {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
        {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
        {h1 h2 h3 : CalibratedAffineHom ι κ} {A1 A2 A3 : FullSpinGroup.Spin},
        IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2 A2 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h3 A3 →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h1, A1) (h2, A2) →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h2, A2) (h3, A3) →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h1, A1) (h3, A3))) ∧
   -- (1c) 6D vertical rigidity on `ℭ_Λ` (moving with `calPullbackAdm`, and fixed-mark `id` with ZERO `calPullbackAdm`).
   ((∀ {Lam : ℂ} {ι κ : Type}
        {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
        {g2 hN2 : MetricField} {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
        {h1 h2 : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin},
        IsCalibratedAffineObject Lam C1 → IsCalibratedAffineObject Lam C2 →
        CalibratedAffineRecovers C2 g2 →
        calPullbackAdm Lam C2 g2 hN2 rho2 E2 phi2 psi2 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h1 A →
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h2 A →
        h1.base =ᶠ[𝓝 (0 : Point)] h2.base →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h1, A) (h2, A)) ∧
    (∀ {Lam : ℂ} {ι : Type}
        {C : CalibratedAffineTuple ι}
        {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
        {h : CalibratedAffineHom ι ι},
        IsCalibratedAffineObject Lam C →
        IsCalibratedAffinePhysicalArrow C C rho E phi psi h 1 →
        h.base =ᶠ[𝓝 (0 : Point)] id →
        CalibratedAffinePhysicalArrowGermEq C C (h, 1) (idCalibratedAffineHom C, 1)))) ∧
  -- (2) `ℭ_Λ` moving-basepoint inverse core `(-A⁻¹ a, A⁻¹)` with symmetric `IsArrowComposite` cancellations.
  (∀ {Lam : ℂ} {ι₂ : Type} [Fintype ι₂]
      {O2 : IndependentOperatorTuple ι₂}
      {g2 hN2 : MetricField} {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      (A : FullSpinGroup.Spin),
      IsIndependentOperatorObjectV2 Lam O2 →
      CalibratedAffineRecovers (opToCalibratedAffine O2) g2 →
      calPullbackAdm Lam (opToCalibratedAffine O2) g2 hN2 rho2 E2 phi2 psi2 →
      ∃ δ_inv > 0, δ_inv ≤ rho2 ∧
        ∀ {ι₁ : Type} [Fintype ι₁]
          {O1 : IndependentOperatorTuple ι₁}
          {g1 hN1 : MetricField} {rho1 : ℝ}
          {E1 : Point → Matrix Index Index ℂ} {phi1 psi1 : Point → Point}
          {h : CalibratedAffineHom ι₁ ι₂},
          let a : Point := psi2 (h.base 0)
          let a_inv : Point := (inverseInstruction a A).1
          let x1_inv : MPt := phi1 a_inv
          IsIndependentOperatorObjectV2 Lam O1 →
          CalibratedAffineRecovers (opToCalibratedAffine O1) g1 →
          calPullbackAdm Lam (opToCalibratedAffine O1) g1 hN1 rho1 E1 phi1 psi1 →
          IsCalibratedAffinePhysicalArrow
            (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h A →
          a ∈ Metric.ball (0 : Point) δ_inv →
          a_inv ∈ Metric.ball (0 : Point) rho1 →
          IsArrowComposite hN2 rho2 E2 a A a_inv A⁻¹ 0 1 ∧
          IsArrowComposite hN1 rho1 E1 a_inv A⁻¹ a A 0 1 ∧
          ∃ (hFwd : CalibratedAffineHom ι₁ ι₂) (hInv : CalibratedAffineHom ι₂ ι₁),
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1) (opToCalibratedAffine O2) (h, A) (hFwd, A) ∧
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 hFwd A ∧
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine O2) (opToCalibratedAffine O1) rho1 E1 phi1 psi1 hInv A⁻¹ ∧
            hInv.base 0 = x1_inv ∧
            (fun x => hInv.base (h.base x)) =ᶠ[𝓝 (0 : Point)] id ∧
            (fun y => hFwd.base (hInv.base y)) =ᶠ[𝓝 (0 : Point)] id) ∧
  -- (3) Curved moving-basepoint associativity `δ_assoc > 0` (`dL = dR ∧ LL = LR`) and `Fin k` path determinism.
  ((∀ {Lam : ℂ} {ι₃ ι₄ : Type} [Fintype ι₃] [Fintype ι₄]
      {O3 : IndependentOperatorTuple ι₃} {O4 : IndependentOperatorTuple ι₄}
      {g3 g4 hN3 hN4 : MetricField} {rho3 rho4 : ℝ}
      {E3 E4 : Point → Matrix Index Index ℂ} {phi3 psi3 phi4 psi4 : Point → Point}
      {h34 : CalibratedAffineHom ι₃ ι₄} (A B C : FullSpinGroup.Spin),
      IsIndependentOperatorObjectV2 Lam O3 →
      IsIndependentOperatorObjectV2 Lam O4 →
      CalibratedAffineRecovers (opToCalibratedAffine O3) g3 →
      CalibratedAffineRecovers (opToCalibratedAffine O4) g4 →
      calPullbackAdm Lam (opToCalibratedAffine O3) g3 hN3 rho3 E3 phi3 psi3 →
      calPullbackAdm Lam (opToCalibratedAffine O4) g4 hN4 rho4 E4 phi4 psi4 →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O3) (opToCalibratedAffine O4) rho4 E4 phi4 psi4 h34 A →
      ∃ δ > 0, δ ≤ rho3 ∧
        ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
          {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
          {g2 hN2 : MetricField} {rho2 : ℝ}
          {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
          {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃},
          IsIndependentOperatorObjectV2 Lam O1 →
          IsIndependentOperatorObjectV2 Lam O2 →
          CalibratedAffineRecovers (opToCalibratedAffine O2) g2 →
          calPullbackAdm Lam (opToCalibratedAffine O2) g2 hN2 rho2 E2 phi2 psi2 →
          IsCalibratedAffinePhysicalArrow
            (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h12 C →
          IsCalibratedAffinePhysicalArrow
            (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h23 B →
          psi3 (h23.base 0) ∈ Metric.ball (0 : Point) δ →
          psi2 (h12.base 0) ∈ Metric.ball (0 : Point) δ →
          ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
            IsArrowComposite hN4 rho4 E4 (psi4 (h34.base 0)) A (psi3 (h23.base 0)) B ab AB ∧
            IsArrowComposite hN4 rho4 E4 ab AB (psi2 (h12.base 0)) C dL LL ∧
            IsArrowComposite hN3 rho3 E3 (psi3 (h23.base 0)) B (psi2 (h12.base 0)) C bc BC ∧
            IsArrowComposite hN4 rho4 E4 (psi4 (h34.base 0)) A bc BC dR LR ∧
            dL = dR ∧ LL = LR ∧
            ∀ (hL hR : CalibratedAffineHom ι₁ ι₄),
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine O1) (opToCalibratedAffine O4) rho4 E4 phi4 psi4 hL LL →
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine O1) (opToCalibratedAffine O4) rho4 E4 phi4 psi4 hR LR →
              hL.base =ᶠ[𝓝 (0 : Point)] (fun u => h34.base (h23.base (h12.base u))) →
              hR.base =ᶠ[𝓝 (0 : Point)] (fun u => h34.base (h23.base (h12.base u))) →
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1) (opToCalibratedAffine O4) (hL, LL) (hR, LR)) ∧
   -- (3b) `Fin k` directed path determinism for iterated base germ and §8.3 full-spin label.
   (∀ {Lam : ℂ} {V E : Type}
      (src tgt : E → V)
      (ι : V → Type)
      (g hN : V → MetricField) (ρ : V → ℝ)
      (E_fr : V → Point → Matrix Index Index ℂ) (φ ψ : V → Point → Point)
      (h_e : ∀ e : E, CalibratedAffineHom (ι (src e)) (ι (tgt e)))
      (s_e : E → FullSpinGroup.Spin),
      (∀ v : V, IsCanonicalNormalChartOf Lam (g v) (hN v) (ρ v) (E_fr v) (φ v) (ψ v)) →
      ∀ (k : ℕ) (v : Fin (k + 1) → V) (e : Fin k → E)
        (base base' : Fin (k + 1) → MPt → MPt)
        (spin spin' : Fin (k + 1) → FullSpinGroup.Spin),
        base 0 = id → spin 0 = 1 →
        base' 0 = id → spin' 0 = 1 →
        (∀ i : Fin k,
          base i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e i)).base (base i.castSucc u)) ∧
          IsArrowComposite (hN (v i.succ)) (ρ (v i.succ)) (E_fr (v i.succ))
            (ψ (v i.succ) ((h_e (e i)).base 0)) (s_e (e i))
            (ψ (v i.castSucc) (base i.castSucc 0)) (spin i.castSucc)
            (ψ (v i.succ) (base i.succ 0)) (spin i.succ)) →
        (∀ i : Fin k,
          base' i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e i)).base (base' i.castSucc u)) ∧
          IsArrowComposite (hN (v i.succ)) (ρ (v i.succ)) (E_fr (v i.succ))
            (ψ (v i.succ) ((h_e (e i)).base 0)) (s_e (e i))
            (ψ (v i.castSucc) (base' i.castSucc 0)) (spin' i.castSucc)
            (ψ (v i.succ) (base' i.succ 0)) (spin' i.succ)) →
        base' ⟨k, Nat.lt_succ_self k⟩ =ᶠ[𝓝 (0 : Point)] base ⟨k, Nat.lt_succ_self k⟩ ∧
        spin' ⟨k, Nat.lt_succ_self k⟩ = spin ⟨k, Nat.lt_succ_self k⟩))

end ProjectiveTwistorEinsteinGerms.Cards

end
