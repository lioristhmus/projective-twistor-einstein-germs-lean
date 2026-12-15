module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_7_lorentz_antilinear_duality_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_j7_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_lorentz_family_jets_v1.
section
/-!
# Appendix H.4 / S3 Helper Card S3.5b: Complex & Real Fréchet Jets, 1-Parameter Algebraic Jets, and Real-Slice Operator/Module Real-Analyticity
(`T_h_4c2d_lorentz_family_jets_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`)
formalizing Leaf S3.5b of Audit Item S3:

1. Joint complex & real Fréchet jets (`h5JetEq`, `iteratedFDeriv ℂ`, `iteratedFDeriv ℝ`) of the
   operator real square `ψ_sq` vs `g5Ad ZOp`, standardized module real square `τ_J` vs
   `opStdModAct (straight ZOp)`, and `ZOp` coherence across every paired chart `Ω m`;
2. 1-parameter algebraic microdifferential `N`-jet Euler inner-unit agreement (`f4ParamJet N`,
   `f4JetEulerInnerUnit N`) and `JetAlgebra N` antilinear conjugation & infinity-form duality
   (`j7JetConj N`, `i3InfinityCovOver`, `i3InfinityContraOver`, including `Λ = 0`);
3. Real-slice `AnalyticOnNhd ℝ` restriction of `ZOp`, `JOp`, `TOp`, and standardized module maps
   `τ_J` / `opStdModAct` on `realΩ m := h4OfRealParamV1 ⁻¹' Ω m`.
-/





set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.5b: complex & real Fréchet jets, 1-parameter algebraic `f4ParamJet N` /
`j7JetConj N` clauses of `IsLorentzRealFamilyJetsAndDiagramCompatV1`, and real-slice
operator/module real-analyticity clauses of `IsRealSliceDiagramAndRealAnalyticCompatV1Projective`. -/
private def T_h_4c2d_lorentz_family_jets_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} (L : GenerationParam k → ℂ → ℂ)
    (realRetained : Set (Fin k → ℝ)) (Rrad : ℝ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k))
    (n : ℕ) (chartSwap : Fin M → Fin n → Fin n)
    (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
    (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
    (V_mod V_sq : Fin M → Fin n → Set H3ModQ)
    (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
    (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec),
    (∀ m : Fin M, IsOpen (Ω m)) →
    (∀ m : Fin M, AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) (Ω m)) →
    (∀ m : Fin M, ∀ p ∈ Ω m, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
    (∀ st ∈ realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad,
      h4OfRealParamV1 st ∈ ⋃ m : Fin M, Ω m) →
    (∀ m : Fin M, ∀ i : Fin n, IsOpen (U_tgt m i)) →
    (∀ m : Fin M, ∀ j : Fin n,
      IsOpen (U_sq m j) ∧ f1IsConic (U_sq m j) ∧ U_sq m j ⊆ f1ConicSector) →
    (∀ m : Fin M, ∀ i₁ i₂ : Fin n, IsOpen (U_ov m i₁ i₂)) →
    (∀ m : Fin M, ∀ j : Fin n, IsOpen (V_sq m j)) →
    (∀ m : Fin M,
      let m' : Fin M := paramSwap m
      (∀ i : Fin n, ∀ c : Fin 3,
        f4FamilyIsAnalytic 0 (Ω m) (U_tgt m i)
          (fun p : H1PassiveParameterV1 k => JOp m p i (f1ZCoordY c)) ∧
        f4FamilyIsAnalytic 1 (Ω m) (U_tgt m i)
          (fun p : H1PassiveParameterV1 k => JOp m p i (f1ZCoordP c))) ∧
      (∀ i₁ i₂ : Fin n,
        f4FamilyIsAnalytic 0 (Ω m) (U_ov m i₁ i₂)
          (fun p : H1PassiveParameterV1 k => TOp m p i₁ i₂)) ∧
      (∀ j : Fin n,
        let ψ_sq : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
          fun p P => JOp m p (chartSwap m' j) (f1ZConj (JOp m' (h4ConjParamV1 p) j (f1ZConj P)))
        (∀ c : Fin 3, f4FamilyIsAnalytic 0 (Ω m) (U_sq m j) (fun p => f4CoordDiff ψ_sq p c)) ∧
        f4FamilyIsAnalytic 0 (Ω m) (U_sq m j) (fun p => ZOp m p j) ∧
        f4FamilyIsAnalytic 0 (Ω m) (U_sq m j) (fun p => f1ZAdjoint 0 (ZOp m p j)) ∧
        (∀ p ∈ Ω m, f1ZEqOn (U_sq m j) (ZOp m p j) (f1EulerInnerUnit (f4CoordDiff ψ_sq p))) ∧
        (∀ p ∈ Ω m, ∀ (ord : ℤ) (P : F1ZSym), f1ZIsAnalytic ord (U_sq m j) P →
          f1ZEqOn (U_sq m j) (ψ_sq p P) (g5Ad (ZOp m p j) ord P)) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 (Ω m) (V_mod m j) d w →
          h4JointModuleFamilyV1 (Ω m) (V_sq m j) d
            (fun p : H1PassiveParameterV1 k =>
              τ_J m p (chartSwap m' j)
                (opModSecConj (τ_J m' (h4ConjParamV1 p) j (opModSecConj (w p))))) ∧
          h4JointModuleFamilyV1 (Ω m) (V_sq m j) d
            (fun p : H1PassiveParameterV1 k => opStdModAct 0 d (straight m p j (ZOp m p j)) (w p)) ∧
          ∀ p ∈ Ω m,
            opModEqOn (h1SymbolCone (V_sq m j))
              (τ_J m p (chartSwap m' j)
                (opModSecConj (τ_J m' (h4ConjParamV1 p) j (opModSecConj (w p)))))
              (opStdModAct 0 d (straight m p j (ZOp m p j)) (w p)))) ∧
      (∀ i : Fin n, ∀ p ∈ Ω m,
        f1ZEqOn (U_sq m (chartSwap m i))
          (JOp m p i (f1ZConj (ZOp m' (h4ConjParamV1 p) i)))
          (ZOp m p (chartSwap m i)))) →
    -- (1) Complex & real Fréchet jets + 1-parameter algebraic jets & J.7 jet conjugation
    (∀ (m : Fin M),
      let m' : Fin M := paramSwap m
      (∀ j : Fin n,
        let ψ_sq : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
          fun p P => JOp m p (chartSwap m' j) (f1ZConj (JOp m' (h4ConjParamV1 p) j (f1ZConj P)))
        (∀ (d : ℤ) (N : ℕ) (z : H1PassiveParameterV1 k × F1PhasePt),
          z ∈ Ω m ×ˢ U_sq m j →
          ∀ c : Fin 3,
            let fL : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
              fun w => ψ_sq w.1 (f1ZCoordY c) d w.2.1 w.2.2
            let fR : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
              fun w => g5Ad (ZOp m w.1 j) 0 (f1ZCoordY c) d w.2.1 w.2.2
            let gL : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
              fun w => ψ_sq w.1 (f1ZCoordP c) d w.2.1 w.2.2
            let gR : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
              fun w => g5Ad (ZOp m w.1 j) 1 (f1ZCoordP c) d w.2.1 w.2.2
            h5JetEq N z fL fR ∧
            h5JetEq N z gL gR ∧
            ∀ r ≤ N, iteratedFDeriv ℂ r fL z = iteratedFDeriv ℂ r fR z ∧
              iteratedFDeriv ℝ r fL z = iteratedFDeriv ℝ r fR z ∧
              iteratedFDeriv ℂ r gL z = iteratedFDeriv ℂ r gR z ∧
              iteratedFDeriv ℝ r gL z = iteratedFDeriv ℝ r gR z) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 (Ω m) (V_mod m j) d w →
          ∀ (r N : ℕ) (z : H1PassiveParameterV1 k × H3ModPt),
            z ∈ Ω m ×ˢ h3ConeDom (V_sq m j) →
            let fL : H1PassiveParameterV1 k × H3ModPt → ℂ :=
              fun u => opModToH3Form d
                (τ_J m u.1 (chartSwap m' j)
                  (opModSecConj (τ_J m' (h4ConjParamV1 u.1) j (opModSecConj (w u.1)))))
                r u.2.1 u.2.2
            let fR : H1PassiveParameterV1 k × H3ModPt → ℂ :=
              fun u => opModToH3Form d
                (opStdModAct 0 d (straight m u.1 j (ZOp m u.1 j)) (w u.1))
                r u.2.1 u.2.2
            h5JetEq N z fL fR ∧
            ∀ s ≤ N, iteratedFDeriv ℂ s fL z = iteratedFDeriv ℂ s fR z ∧
              iteratedFDeriv ℝ s fL z = iteratedFDeriv ℝ s fR z) ∧
        (∀ (N : ℕ) (a₀ : ℂ) (γ : ℂ → H1PassiveParameterV1 k),
          AnalyticAt ℂ γ a₀ → γ a₀ ∈ Ω m →
          (∀ (d : ℤ) (q : F1PhasePt), q ∈ U_sq m j →
            f4ParamJet N a₀ (fun a : ℂ => ZOp m (γ a) j) d q.1 q.2 =
              f4JetEulerInnerUnit N
                (fun c : Fin 3 => f4ParamJet N a₀ (fun a : ℂ => f4CoordDiff ψ_sq (γ a) c))
                d q.1 q.2) ∧
          (a₀ = 0 →
            let cN : Amplitude.JetAlgebra N :=
              jetTrunc N (fun a : ℂ => L (γ a).1 (γ a).2 / 6)
            let cN_bar : Amplitude.JetAlgebra N :=
              jetTrunc N (fun a : ℂ =>
                L (h4ConjParamV1 (γ (star a))).1 (h4ConjParamV1 (γ (star a))).2 / 6)
            j7JetConj N cN = cN_bar ∧
            j7HermitianHOver (Amplitude.JetAlgebra N) *
                j7JetMatConj N (i3InfinityCovOver (Amplitude.JetAlgebra N) cN) *
                (j7HermitianHOver (Amplitude.JetAlgebra N)).transpose =
              i3InfinityContraOver (Amplitude.JetAlgebra N) cN_bar))) ∧
      (∀ i : Fin n, ∀ (d : ℤ) (N : ℕ) (z : H1PassiveParameterV1 k × F1PhasePt),
        z ∈ Ω m ×ˢ U_sq m (chartSwap m i) →
        let fL : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
          fun w => JOp m w.1 i (f1ZConj (ZOp m' (h4ConjParamV1 w.1) i)) d w.2.1 w.2.2
        let fR : H1PassiveParameterV1 k × F1PhasePt → ℂ :=
          fun w => ZOp m w.1 (chartSwap m i) d w.2.1 w.2.2
        h5JetEq N z fL fR ∧
        ∀ r ≤ N, iteratedFDeriv ℂ r fL z = iteratedFDeriv ℂ r fR z ∧
          iteratedFDeriv ℝ r fL z = iteratedFDeriv ℝ r fR z)) ∧
    -- (2) Real-slice operator & module real-analyticity on realΩ m := h4OfRealParamV1 ⁻¹' Ω m
    (let realΩ : Fin M → Set ((Fin k → ℝ) × ℝ) := fun m => h4OfRealParamV1 ⁻¹' Ω m
     let realΩ_cov : Set ((Fin k → ℝ) × ℝ) := ⋃ m : Fin M, realΩ m
     IsOpen realΩ_cov ∧
     realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad ⊆ realΩ_cov ∧
     (∀ m : Fin M, IsOpen (realΩ m)) ∧
     ∀ (m : Fin M),
       let m' : Fin M := paramSwap m
       ∀ j : Fin n,
         (∀ d : ℤ,
           AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
             ZOp m (h4OfRealParamV1 z.1) j d z.2.1 z.2.2) (realΩ m ×ˢ U_sq m j) ∧
           (∀ c : Fin 3,
             AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
               JOp m (h4OfRealParamV1 z.1) j (f1ZCoordY c) d z.2.1 z.2.2) (realΩ m ×ˢ U_tgt m j) ∧
             AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
               JOp m (h4OfRealParamV1 z.1) j (f1ZCoordP c) d z.2.1 z.2.2) (realΩ m ×ˢ U_tgt m j)) ∧
           (∀ r : Fin n,
             AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × F1PhasePt =>
               TOp m (h4OfRealParamV1 z.1) j r d z.2.1 z.2.2) (realΩ m ×ˢ U_ov m j r))) ∧
         (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
           h4JointModuleFamilyV1 (Ω m) (V_mod m j) d w →
           ∀ r : ℕ,
             AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × H3ModPt =>
               opModToH3Form d (τ_J m (h4OfRealParamV1 z.1) (chartSwap m' j)
                 (opModSecConj (τ_J m' (h4OfRealParamV1 z.1) j (opModSecConj (w (h4OfRealParamV1 z.1))))))
                 r z.2.1 z.2.2)
               (realΩ m ×ˢ h3ConeDom (V_sq m j)) ∧
             AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × H3ModPt =>
               opModToH3Form d (opStdModAct 0 d (straight m (h4OfRealParamV1 z.1) j
                 (ZOp m (h4OfRealParamV1 z.1) j)) (w (h4OfRealParamV1 z.1))) r z.2.1 z.2.2)
               (realΩ m ×ˢ h3ConeDom (V_sq m j))))
end

-- Proof adapted from S_h_4c2d_lorentz_family_jets_v1_v1.
section
/-!
# Solution Card for S3 Helper S3.5b (`S_h_4c2d_lorentz_family_jets_v1_projective_v1_v1`)

Proves `T_h_4c2d_lorentz_family_jets_v1_projective_v1` in four concise sections:
1. Equal-on-open Fréchet jet helper (`h5JetEq` + `iteratedFDeriv ℂ/ℝ`) and real-slice restriction;
2. Joint analyticity of `f1IterY` / `f1IterP` / `f1ZProd` / `g5Ad` and `f1ZCoordY` / `f1ZCoordP`;
3. 1-parameter algebraic `f4ParamJet N` commutation with `f1ZProd` and `f1EulerInnerUnit` + J.7 jet conjugation;
4. Main theorem `S_h_4c2d_lorentz_family_jets_v1_projective_v1_v1`.
-/





set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Equal-on-Open Fréchet Jets & Real-Slice Restriction -/

private lemma s35b_jets_of_eqOn (hH5 : T_h_5_finite_analytic_jets_v1)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Q : Set X} (hQ : IsOpen Q) {fL fR : X → ℂ}
    (hAn : AnalyticOnNhd ℂ fR Q) (hEq : Set.EqOn fL fR Q)
    {N : ℕ} {z : X} (hz : z ∈ Q) :
    h5JetEq N z fL fR ∧
    ∀ r ≤ N, iteratedFDeriv ℂ r fL z = iteratedFDeriv ℂ r fR z ∧
      iteratedFDeriv ℝ r fL z = iteratedFDeriv ℝ r fR z := by
  have hev : fL =ᶠ[𝓝 z] fR := Filter.eventually_of_mem (hQ.mem_nhds hz) hEq
  exact ⟨(hH5 X ℂ ℂ).2.1 N z fL fR ((hAn z hz).congr hev.symm) hev,
    fun r _ => ⟨(hev.iteratedFDeriv ℂ r).eq_of_nhds, (hev.iteratedFDeriv ℝ r).eq_of_nhds⟩⟩

private def s35b_ofRealParamCLM (k : ℕ) : ((Fin k → ℝ) × ℝ) →L[ℝ] H1PassiveParameterV1 k :=
  (ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i)).prodMap
    Complex.ofRealCLM

private lemma s35b_ofRealParamCLM_apply {k : ℕ} (st : (Fin k → ℝ) × ℝ) :
    s35b_ofRealParamCLM k st = h4OfRealParamV1 st := rfl

private lemma s35b_h4ConjParam_ofReal {k : ℕ} (st : (Fin k → ℝ) × ℝ) :
    h4ConjParamV1 (h4OfRealParamV1 st) = h4OfRealParamV1 st := by
  ext i
  · simp [h4ConjParamV1, h4OfRealParamV1, conjVec, ofRealVec]
  · simp [h4ConjParamV1, h4OfRealParamV1]

private lemma s35b_realSlice_analyticOnNhd {k : ℕ} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {Ω : Set (H1PassiveParameterV1 k)} {U : Set Y}
    {f : H1PassiveParameterV1 k × Y → ℂ}
    (hf : AnalyticOnNhd ℂ f (Ω ×ˢ U)) :
    AnalyticOnNhd ℝ (fun z : ((Fin k → ℝ) × ℝ) × Y => f (h4OfRealParamV1 z.1, z.2))
      ((h4OfRealParamV1 ⁻¹' Ω) ×ˢ U) := fun z hz => by
  let L : (((Fin k → ℝ) × ℝ) × Y) →L[ℝ] (H1PassiveParameterV1 k × Y) :=
    (s35b_ofRealParamCLM k).prodMap (ContinuousLinearMap.id ℝ Y)
  exact ((hf (h4OfRealParamV1 z.1, z.2) hz).restrictScalars).comp_of_eq (L.analyticAt z) rfl

private lemma s35b_family_piece_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

/-! ### Section 2: Joint Analyticity of `f1IterY`, `f1IterP`, `f1ZProd`, `g5Ad`, and Coordinates -/

private def s35b_dirD (v : F1PhasePt) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => fderiv ℂ f q v

private lemma s35b_dirD_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} {G : E × F1PhasePt → ℂ}
    (hG : AnalyticOnNhd ℂ G (Ω ×ˢ U)) {p : E} {q : F1PhasePt} (hp : p ∈ Ω) (hq : q ∈ U) :
    s35b_dirD v (fun z => G (p, z)) q = fderiv ℂ G (p, q) (0, v) := by
  have h1 := (hG (p, q) ⟨hp, hq⟩).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun z : F1PhasePt => (p, z)) (ContinuousLinearMap.inr ℂ E F1PhasePt) q :=
    (hasFDerivAt_const p q).prodMk (hasFDerivAt_id q)
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (h1.comp q h2).fderiv

private lemma s35b_dirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    s35b_dirD v f q = s35b_dirD v g q := by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  unfold s35b_dirD; rw [hev.fderiv_eq]

private lemma s35b_dirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    (s35b_dirD v)^[n] f q = (s35b_dirD v)^[n] g q := by
  induction n generalizing f g with
  | zero => exact hfg hq
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih fun z hz => s35b_dirD_congr v hU hfg hz

private lemma s35b_dirD_iter_smul (v : F1PhasePt) (n : ℕ) (c : ℂ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s35b_dirD v)^[n] (fun z => c * f z) q = c * (s35b_dirD v)^[n] f q := by
  induction n generalizing f with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq
    have hfd : AnalyticOnNhd ℂ (s35b_dirD v f) U := fun z hz => by
      let ev : (F1PhasePt →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
      exact (ev.analyticAt _).comp_of_eq (hf z hz).fderiv rfl
    have heq : Set.EqOn (s35b_dirD v (fun z => c * f z)) (fun z => c * s35b_dirD v f z) U := fun z hz => by
      unfold s35b_dirD
      have h1 : HasFDerivAt (fun w => c * f w) (c • fderiv ℂ f z) z :=
        ((hf z hz).differentiableAt.hasFDerivAt).const_mul c
      rw [h1.fderiv]; rfl
    simp only [Function.iterate_succ_apply]
    rw [s35b_dirD_iter_congr v n hU heq hq, ih hfd q hq]

private lemma s35b_jointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {G : E × F1PhasePt → ℂ} (hG : AnalyticOnNhd ℂ G (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => s35b_dirD v (fun z => G (x.1, z)) x.2) (Ω ×ˢ U) := fun x hx => by
  let ev : ((E × F1PhasePt) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)
  exact ((ev.analyticAt _).comp_of_eq (hG x hx).fderiv rfl).congr
    (Filter.eventually_of_mem ((hΩ.prod hU).mem_nhds hx) fun y hy => (s35b_dirD_eq v hG hy.1 hy.2).symm)

private lemma s35b_jointIterDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {G : E × F1PhasePt → ℂ} (hG : AnalyticOnNhd ℂ G (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (s35b_dirD v)^[n] (fun z => G (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing G with
  | zero => simpa using hG
  | succ n ih =>
    simpa only [Function.iterate_succ_apply] using ih (s35b_jointDirD_analyticOnNhd v hΩ hU hG)

private lemma s35b_jointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {G : E × F1PhasePt → ℂ} (hG : AnalyticOnNhd ℂ G (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => G (x.1, z)) x.2) (Ω ×ˢ U) :=
  s35b_jointIterDirD_analyticOnNhd (Pi.single 2 1, 0) (α 2) hΩ hU
    (s35b_jointIterDirD_analyticOnNhd (Pi.single 1 1, 0) (α 1) hΩ hU
      (s35b_jointIterDirD_analyticOnNhd (Pi.single 0 1, 0) (α 0) hΩ hU hG))

private lemma s35b_jointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {G : E × F1PhasePt → ℂ} (hG : AnalyticOnNhd ℂ G (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP α (fun z => G (x.1, z)) x.2) (Ω ×ˢ U) :=
  s35b_jointIterDirD_analyticOnNhd (0, Pi.single 2 1) (α 2) hΩ hU
    (s35b_jointIterDirD_analyticOnNhd (0, Pi.single 1 1) (α 1) hΩ hU
      (s35b_jointIterDirD_analyticOnNhd (0, Pi.single 0 1) (α 0) hΩ hU hG))

private lemma s35b_iterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterY α f q = f1IterY α g q :=
  s35b_dirD_iter_congr _ (α 2) hU (fun _ hz2 =>
    s35b_dirD_iter_congr _ (α 1) hU (fun _ hz1 =>
      s35b_dirD_iter_congr _ (α 0) hU hfg hz1) hz2) hq

private lemma s35b_iterP_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterP α f q = f1IterP α g q :=
  s35b_dirD_iter_congr _ (α 2) hU (fun _ hz2 =>
    s35b_dirD_iter_congr _ (α 1) hU (fun _ hz1 =>
      s35b_dirD_iter_congr _ (α 0) hU hfg hz1) hz2) hq

private lemma s35b_iterY_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterY α (fun z => c * f z) q = c * f1IterY α f q := by
  have hAn0 : AnalyticOnNhd ℂ ((s35b_dirD (Pi.single 0 1, 0))^[α 0] f) U := fun z hz =>
    (s35b_jointIterDirD_analyticOnNhd (E := ℂ) _ (α 0) isOpen_univ hU
      (hf.comp analyticOnNhd_snd fun _ h => h.2) (0, z) ⟨trivial, hz⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hAn1 : AnalyticOnNhd ℂ ((s35b_dirD (Pi.single 1 1, 0))^[α 1] ((s35b_dirD (Pi.single 0 1, 0))^[α 0] f)) U :=
    fun z hz =>
      (s35b_jointIterDirD_analyticOnNhd (E := ℂ) _ (α 1) isOpen_univ hU
        (hAn0.comp analyticOnNhd_snd fun _ h => h.2) (0, z) ⟨trivial, hz⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
  change (s35b_dirD (Pi.single 2 1, 0))^[α 2]
      ((s35b_dirD (Pi.single 1 1, 0))^[α 1] ((s35b_dirD (Pi.single 0 1, 0))^[α 0] (fun z => c * f z))) q =
    c * (s35b_dirD (Pi.single 2 1, 0))^[α 2]
      ((s35b_dirD (Pi.single 1 1, 0))^[α 1] ((s35b_dirD (Pi.single 0 1, 0))^[α 0] f)) q
  rw [s35b_dirD_iter_congr (Pi.single 2 1, 0) (α 2) hU (fun z hz =>
    (s35b_dirD_iter_congr (Pi.single 1 1, 0) (α 1) hU
      (fun w hw => s35b_dirD_iter_smul (Pi.single 0 1, 0) (α 0) c hU hf w hw) hz).trans
      (s35b_dirD_iter_smul (Pi.single 1 1, 0) (α 1) c hU hAn0 z hz)) hq]
  exact s35b_dirD_iter_smul (Pi.single 2 1, 0) (α 2) c hU hAn1 q hq

private lemma s35b_iterP_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} (hq : q ∈ U) :
    f1IterP α (fun z => c * f z) q = c * f1IterP α f q := by
  have hAn0 : AnalyticOnNhd ℂ ((s35b_dirD (0, Pi.single 0 1))^[α 0] f) U := fun z hz =>
    (s35b_jointIterDirD_analyticOnNhd (E := ℂ) _ (α 0) isOpen_univ hU
      (hf.comp analyticOnNhd_snd fun _ h => h.2) (0, z) ⟨trivial, hz⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hAn1 : AnalyticOnNhd ℂ ((s35b_dirD (0, Pi.single 1 1))^[α 1] ((s35b_dirD (0, Pi.single 0 1))^[α 0] f)) U :=
    fun z hz =>
      (s35b_jointIterDirD_analyticOnNhd (E := ℂ) _ (α 1) isOpen_univ hU
        (hAn0.comp analyticOnNhd_snd fun _ h => h.2) (0, z) ⟨trivial, hz⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
  change (s35b_dirD (0, Pi.single 2 1))^[α 2]
      ((s35b_dirD (0, Pi.single 1 1))^[α 1] ((s35b_dirD (0, Pi.single 0 1))^[α 0] (fun z => c * f z))) q =
    c * (s35b_dirD (0, Pi.single 2 1))^[α 2]
      ((s35b_dirD (0, Pi.single 1 1))^[α 1] ((s35b_dirD (0, Pi.single 0 1))^[α 0] f)) q
  rw [s35b_dirD_iter_congr (0, Pi.single 2 1) (α 2) hU (fun z hz =>
    (s35b_dirD_iter_congr (0, Pi.single 1 1) (α 1) hU
      (fun w hw => s35b_dirD_iter_smul (0, Pi.single 0 1) (α 0) c hU hf w hw) hz).trans
      (s35b_dirD_iter_smul (0, Pi.single 1 1) (α 1) c hU hAn0 z hz)) hq]
  exact s35b_dirD_iter_smul (0, Pi.single 2 1) (α 2) c hU hAn1 q hq

private lemma s35b_zProd_piece_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (m n : ℤ) (A B : E → F1ZSym)
    (hA : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => A x.1 (m - (r : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U))
    (hB : ∀ s : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => B x.1 (n - (s : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U))
    (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1ZProd m n (A x.1) (B x.1) d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : d ≤ m + n
  · set k := (m + n - d).toNat
    have hEq : (fun x : E × F1PhasePt => f1ZProd m n (A x.1) (B x.1) d x.2.1 x.2.2) =
        fun x => ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
          ∑ a0 ∈ Finset.range (k - r - s + 1), ∑ a1 ∈ Finset.range (k - r - s + 1 - a0),
            ((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, k - r - s - a0 - a1] (fun z => A x.1 (m - (r : ℤ)) z.1 z.2) x.2 *
              f1IterY ![a0, a1, k - r - s - a0 - a1] (fun z => B x.1 (n - (s : ℤ)) z.1 z.2) x.2 := by
      funext x; unfold f1ZProd f1OfDrop; rw [ite_eq_left hd]; rfl
    rw [hEq]
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun s _ =>
      Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
        (analyticAt_const.mul (s35b_jointIterP_analyticOnNhd _ hΩ hU (hA r) x hx)).mul
          (s35b_jointIterY_analyticOnNhd _ hΩ hU (hB s) x hx)
  · have hEq : (fun x : E × F1PhasePt => f1ZProd m n (A x.1) (B x.1) d x.2.1 x.2.2) = fun _ => 0 := by
      funext x; unfold f1ZProd f1OfDrop; rw [ite_eq_right hd]
    rw [hEq]; exact analyticOnNhd_const

private lemma s35b_g5Ad_piece_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (ord : ℤ) (Z P : E → F1ZSym)
    (hZ : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => Z x.1 (0 - (r : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U))
    (hZa : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1ZAdjoint 0 (Z x.1) (0 - (r : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 (ord - (r : ℤ)) x.2.1 x.2.2) (Ω ×ˢ U))
    (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => g5Ad (Z x.1) ord (P x.1) d x.2.1 x.2.2) (Ω ×ˢ U) := by
  change AnalyticOnNhd ℂ (fun x : E × F1PhasePt =>
    f1ZProd ord 0 (f1ZProd 0 ord (Z x.1) (P x.1)) (f1ZAdjoint 0 (Z x.1)) d x.2.1 x.2.2) (Ω ×ˢ U)
  exact s35b_zProd_piece_analyticOnNhd hΩ hU ord 0
    (fun e => f1ZProd 0 ord (Z e) (P e)) (fun e => f1ZAdjoint 0 (Z e))
    (fun r => s35b_zProd_piece_analyticOnNhd hΩ hU 0 ord Z P hZ hP (ord - (r : ℤ))) hZa d

private lemma s35b_coordY_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY c) := by
  refine ⟨fun d hd q _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)],
    hU, hUc, fun r => ?_, fun K hKc _ => ?_⟩
  · cases r with
    | zero =>
      refine ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) c).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q,
        fun q _ t _ => by simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]⟩
    | succ r =>
      have h0 : f1Piece (f1ToDrop 0 (f1ZCoordY c)) (r + 1) = fun _ => 0 := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [h0]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨C, hC⟩ := (hKc.image (continuous_norm.comp ((continuous_apply c).comp continuous_fst))).bddAbove
    refine ⟨max C 0, 1, le_max_right _ _, one_pos, fun r q hq => ?_⟩
    cases r with
    | zero =>
      have hle : ‖q.1 c‖ ≤ C := hC ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using hle.trans (le_max_left C 0)
    | succ r =>
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, sub_le_self_iff, Nat.cast_nonneg,
        ite_true, show (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 by omega,
        Nat.succ_ne_zero, ite_false, norm_zero, one_pow, mul_one]
      exact mul_nonneg (le_max_right C 0) (Nat.cast_nonneg _)

private lemma s35b_coordP_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (c : Fin 3) :
    f1ZIsAnalytic 1 U (f1ZCoordP c) := by
  refine ⟨fun d hd q _ => by unfold f1ZCoordP f1OfDrop; rw [ite_eq_right (by omega)],
    hU, hUc, fun r => ?_, fun K hKc _ => ?_⟩
  · cases r with
    | zero =>
      refine ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) c).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q,
        fun q _ t _ => by simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]⟩
    | succ r =>
      have h0 : f1Piece (f1ToDrop 1 (f1ZCoordP c)) (r + 1) = fun _ => 0 := by
        funext q; unfold f1Piece f1ToDrop f1ZCoordP f1OfDrop f1DropQ0
        rw [ite_eq_left (by omega : (1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 1),
          ite_eq_right (by omega : ¬ (1 - ((1 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = 0)]
      rw [h0]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨C, hC⟩ := (hKc.image (continuous_norm.comp ((continuous_apply c).comp continuous_snd))).bddAbove
    refine ⟨max C 0, 1, le_max_right _ _, one_pos, fun r q hq => ?_⟩
    cases r with
    | zero =>
      have hle : ‖q.2 c‖ ≤ C := hC ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0] using hle.trans (le_max_left C 0)
    | succ r =>
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, sub_le_self_iff, Nat.cast_nonneg,
        ite_true, show (1 - ((1 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 by omega,
        Nat.succ_ne_zero, ite_false, norm_zero, one_pow, mul_one]
      exact mul_nonneg (le_max_right C 0) (Nat.cast_nonneg _)

/-! ### Section 3: 1-Parameter Algebraic `f4ParamJet N` Euler Commutation & J.7 Jet Conjugation -/

private lemma s35b_coeffPoly_sum_param (N : ℕ) (c : ℕ → ℂ) :
    coefficientPolynomial N (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k := by
  have hmk : (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      AdjoinRoot.mk (vanishingPolynomial N)
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow]
    change c k • parameter N ^ k = AdjoinRoot.of (vanishingPolynomial N) (c k) * parameter N ^ k
    rw [Algebra.smul_def]; rfl
  rw [hmk]; simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun k hk =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (c k))
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)))

private lemma s35b_jetCoeff_ofCoeffs (N k : ℕ) (hk : k ≤ N) (c : ℕ → F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOfCoeffs N c) d y p = c k d y p := by
  unfold f1JetCoeff f1JetOfCoeffs
  rw [s35b_coeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private lemma s35b_jetEqOn_of_coeff (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N)
    (h : ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q)) : f1JetEqOn N U P Q := by
  intro d q hq
  have hpoly : coefficientPolynomial N (P d q.1 q.2) = coefficientPolynomial N (Q d q.1 q.2) := by
    ext k; by_cases hk : k ≤ N
    · exact h k hk d q hq
    · have hlt : ∀ x : JetAlgebra N, (coefficientPolynomial N x).natDegree < N + 1 := fun x => by
        have hd := coefficientPolynomial_degree_lt N x
        by_cases hz : coefficientPolynomial N x = 0
        · simp [hz]
        · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hlt (P d q.1 q.2); omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hlt (Q d q.1 q.2); omega)]
  rw [← coefficientPolynomial_represents N (P d q.1 q.2),
    ← coefficientPolynomial_represents N (Q d q.1 q.2), hpoly]

private lemma s35b_iteratedDeriv_param_analytic {a0 : ℂ} {r_a : ℝ} {U : Set F1PhasePt}
    (hU : IsOpen U) (m : ℕ) {G : ℂ × F1PhasePt → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball a0 r_a ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => iteratedDeriv m (fun a => G (a, x.2)) x.1)
      (Metric.ball a0 r_a ×ˢ U) := by
  induction m generalizing G with
  | zero => simpa using hG
  | succ m ihm =>
    have hda : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun a => G (a, x.2)) x.1)
        (Metric.ball a0 r_a ×ˢ U) := fun x hx => by
      let ev : ((ℂ × F1PhasePt) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))
      refine ((ev.analyticAt _).comp_of_eq (hG x hx).fderiv rfl).congr
        (Filter.eventually_of_mem ((Metric.isOpen_ball.prod hU).mem_nhds hx) fun y hy => ?_)
      have h2 : HasDerivAt (fun a : ℂ => (a, y.2)) ((1 : ℂ), (0 : F1PhasePt)) y.1 :=
        (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
      exact ((hG y hy).differentiableAt.hasFDerivAt.comp_hasDerivAt y.1 h2).deriv.symm
    have hEq : (fun x : ℂ × F1PhasePt => iteratedDeriv (m + 1) (fun a => G (a, x.2)) x.1) =
        fun x => iteratedDeriv m (fun a => deriv (fun b => G (b, x.2)) a) x.1 :=
      funext fun x => congrFun (iteratedDeriv_succ' (n := m) (f := fun a => G (a, x.2))) x.1
    rw [hEq]; exact ihm hda

private lemma s35b_iteratedDeriv_finset_sum {γ : Type} (S : Finset γ) (k : ℕ) (a0 : ℂ)
    (F : γ → ℂ → ℂ) (hFS : ∀ x ∈ S, AnalyticAt ℂ (F x) a0) :
    iteratedDeriv k (fun a => ∑ x ∈ S, F x a) a0 = ∑ x ∈ S, iteratedDeriv k (F x) a0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x T hx ihT =>
    have hEq : (fun a => ∑ y ∈ insert x T, F y a) = fun a => F x a + ∑ y ∈ T, F y a :=
      funext fun a => Finset.sum_insert hx
    have hFT : AnalyticAt ℂ (fun a => ∑ y ∈ T, F y a) a0 :=
      Finset.analyticAt_fun_sum T fun y hy => hFS y (Finset.mem_insert_of_mem hy)
    rw [hEq]
    change iteratedDeriv k (F x + fun a => ∑ y ∈ T, F y a) a0 = _
    rw [iteratedDeriv_add (hFS x (Finset.mem_insert_self x T)).contDiffAt hFT.contDiffAt,
      ihT (fun y hy => hFS y (Finset.mem_insert_of_mem hy)), Finset.sum_insert hx]

private lemma s35b_iteratedDeriv_mul_div_fact {a0 : ℂ} {f g : ℂ → ℂ} (k : ℕ)
    (hf : AnalyticAt ℂ f a0) (hg : AnalyticAt ℂ g a0) :
    ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f a * g a) a0 =
      ∑ j ∈ Finset.range (k + 1),
        (((j.factorial : ℂ))⁻¹ * iteratedDeriv j f a0) *
          ((((k - j).factorial : ℂ))⁻¹ * iteratedDeriv (k - j) g a0) := by
  change ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (f * g) a0 = _
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hfj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hfkj : ((k - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  have hc0 : (k.choose j : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hjk)
  have hratio : ((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ) =
      ((j.factorial : ℂ))⁻¹ * (((k - j).factorial : ℂ))⁻¹ := by
    rw [← hch]; field_simp [hc0, hfj, hfkj]
  calc ((k.factorial : ℂ))⁻¹ * ((k.choose j : ℂ) * iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0)
      = (((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ)) * (iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0) := by ring
    _ = (((j.factorial : ℂ))⁻¹ * (((k - j).factorial : ℂ))⁻¹) *
        (iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0) := by rw [hratio]
    _ = _ := by ring

private lemma s35b_deriv_comm_dirD (v : F1PhasePt) {a0 : ℂ} {r_a : ℝ} {U : Set F1PhasePt}
    (hr : 0 < r_a) (hU : IsOpen U) {G : ℂ × F1PhasePt → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball a0 r_a ×ˢ U)) {q : F1PhasePt} (hq : q ∈ U) :
    deriv (fun a => s35b_dirD v (fun z => G (a, z)) q) a0 =
      s35b_dirD v (fun z => deriv (fun a => G (a, z)) a0) q := by
  have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
  have hda : ∀ x ∈ Metric.ball a0 r_a ×ˢ U,
      deriv (fun a => G (a, x.2)) x.1 = fderiv ℂ G x ((1 : ℂ), (0 : F1PhasePt)) := fun x hx => by
    have hx2 : HasDerivAt (fun a : ℂ => (a, x.2)) ((1 : ℂ), (0 : F1PhasePt)) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    exact ((hG x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 hx2).deriv
  have hLHS : deriv (fun a => s35b_dirD v (fun z => G (a, z)) q) a0 =
      fderiv ℂ (fderiv ℂ G) (a0, q) ((1 : ℂ), (0 : F1PhasePt)) ((0 : ℂ), v) := by
    have hevL : (fun a => s35b_dirD v (fun z => G (a, z)) q) =ᶠ[𝓝 a0]
        fun a => fderiv ℂ G (a, q) ((0 : ℂ), v) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha0) fun a ha => s35b_dirD_eq v hG ha hq
    rw [hevL.deriv_eq]
    have hd := (hG (a0, q) ⟨ha0, hq⟩).fderiv.differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun a : ℂ => (a, q)) ((1 : ℂ), (0 : F1PhasePt)) a0 :=
      (hasDerivAt_id a0).prodMk (hasDerivAt_const a0 q)
    exact (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).hasFDerivAt.comp (a0, q) hd).comp_hasDerivAt a0 h2).deriv
  have hRHS : s35b_dirD v (fun z => deriv (fun a => G (a, z)) a0) q =
      fderiv ℂ (fderiv ℂ G) (a0, q) ((0 : ℂ), v) ((1 : ℂ), (0 : F1PhasePt)) := by
    have hevR : (fun z => deriv (fun a => G (a, z)) a0) =ᶠ[𝓝 q]
        fun z => fderiv ℂ G (a0, z) ((1 : ℂ), (0 : F1PhasePt)) :=
      Filter.eventually_of_mem (hU.mem_nhds hq) fun z hz => hda (a0, z) ⟨ha0, hz⟩
    unfold s35b_dirD
    rw [hevR.fderiv_eq]
    have hd := (hG (a0, q) ⟨ha0, hq⟩).fderiv.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun z : F1PhasePt => (a0, z)) (ContinuousLinearMap.inr ℂ ℂ F1PhasePt) q :=
      (hasFDerivAt_const a0 q).prodMk (hasFDerivAt_id q)
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
      (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).hasFDerivAt.comp (a0, q) hd).comp q h2).fderiv
  rw [hLHS, hRHS]
  exact second_derivative_symmetric_of_eventually
    ((hG (a0, q) ⟨ha0, hq⟩).eventually_analyticAt.mono fun _ hy => hy.differentiableAt.hasFDerivAt)
    (hG (a0, q) ⟨ha0, hq⟩).fderiv.differentiableAt.hasFDerivAt ((1 : ℂ), (0 : F1PhasePt)) ((0 : ℂ), v)

private lemma s35b_iteratedDeriv_comm_dirD (v : F1PhasePt) (k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => s35b_dirD v (fun z => F (a, z)) q) a0 =
      s35b_dirD v (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := by
  induction k generalizing F with
  | zero => intro _ _; simp
  | succ k ih =>
    intro q hq
    rw [iteratedDeriv_succ']
    have hF_da := s35b_iteratedDeriv_param_analytic hU 1 hF
    simp only [iteratedDeriv_one] at hF_da
    have hderiv_eq : (fun a => deriv (fun b => s35b_dirD v (fun z => F (b, z)) q) a) =ᶠ[𝓝 a0]
        fun a => s35b_dirD v (fun z => deriv (fun b => F (b, z)) a) q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with a ha
      obtain ⟨r', hr', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball a ha
      exact s35b_deriv_comm_dirD v hr' hU (hF.mono (Set.prod_mono hsub' subset_rfl)) hq
    rw [hderiv_eq.iteratedDeriv_eq k, ih hF_da q hq]
    exact s35b_dirD_congr v hU (fun z _ =>
      (congrFun (iteratedDeriv_succ' (n := k) (f := fun a => F (a, z))) a0).symm) hq

private lemma s35b_iteratedDeriv_comm_iterDirD (v : F1PhasePt) (n k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => (s35b_dirD v)^[n] (fun z => F (a, z)) q) a0 =
      (s35b_dirD v)^[n] (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := by
  induction n generalizing F with
  | zero => intro _ _; simp
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    rw [ih (s35b_jointDirD_analyticOnNhd v Metric.isOpen_ball hU hF) q hq]
    exact s35b_dirD_iter_congr v n hU (fun z hz => s35b_iteratedDeriv_comm_dirD v k hr hU hF z hz) hq

private lemma s35b_iteratedDeriv_comm_iterY (α : Fin 3 → ℕ) (k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => f1IterY α (fun z => F (a, z)) q) a0 =
      f1IterY α (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := fun q hq => by
  have h0 := s35b_jointIterDirD_analyticOnNhd (Pi.single 0 1, 0) (α 0) Metric.isOpen_ball hU hF
  have h1 := s35b_jointIterDirD_analyticOnNhd (Pi.single 1 1, 0) (α 1) Metric.isOpen_ball hU h0
  dsimp only at h0 h1
  change iteratedDeriv k (fun a => (s35b_dirD (Pi.single 2 1, 0))^[α 2]
      (fun z => (s35b_dirD (Pi.single 1 1, 0))^[α 1]
        (fun w => (s35b_dirD (Pi.single 0 1, 0))^[α 0] (fun u => F (a, u)) w) z) q) a0 =
    (s35b_dirD (Pi.single 2 1, 0))^[α 2] ((s35b_dirD (Pi.single 1 1, 0))^[α 1]
      ((s35b_dirD (Pi.single 0 1, 0))^[α 0] (fun z => iteratedDeriv k (fun a => F (a, z)) a0))) q
  rw [s35b_iteratedDeriv_comm_iterDirD (Pi.single 2 1, 0) (α 2) k hr hU h1 q hq]
  exact s35b_dirD_iter_congr (Pi.single 2 1, 0) (α 2) hU (fun z hz =>
    (s35b_iteratedDeriv_comm_iterDirD (Pi.single 1 1, 0) (α 1) k hr hU h0 z hz).trans
      (s35b_dirD_iter_congr (Pi.single 1 1, 0) (α 1) hU (fun w hw =>
        s35b_iteratedDeriv_comm_iterDirD (Pi.single 0 1, 0) (α 0) k hr hU hF w hw) hz)) hq

private lemma s35b_iteratedDeriv_comm_iterP (α : Fin 3 → ℕ) (k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => f1IterP α (fun z => F (a, z)) q) a0 =
      f1IterP α (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := fun q hq => by
  have h0 := s35b_jointIterDirD_analyticOnNhd (0, Pi.single 0 1) (α 0) Metric.isOpen_ball hU hF
  have h1 := s35b_jointIterDirD_analyticOnNhd (0, Pi.single 1 1) (α 1) Metric.isOpen_ball hU h0
  dsimp only at h0 h1
  change iteratedDeriv k (fun a => (s35b_dirD (0, Pi.single 2 1))^[α 2]
      (fun z => (s35b_dirD (0, Pi.single 1 1))^[α 1]
        (fun w => (s35b_dirD (0, Pi.single 0 1))^[α 0] (fun u => F (a, u)) w) z) q) a0 =
    (s35b_dirD (0, Pi.single 2 1))^[α 2] ((s35b_dirD (0, Pi.single 1 1))^[α 1]
      ((s35b_dirD (0, Pi.single 0 1))^[α 0] (fun z => iteratedDeriv k (fun a => F (a, z)) a0))) q
  rw [s35b_iteratedDeriv_comm_iterDirD (0, Pi.single 2 1) (α 2) k hr hU h1 q hq]
  exact s35b_dirD_iter_congr (0, Pi.single 2 1) (α 2) hU (fun z hz =>
    (s35b_iteratedDeriv_comm_iterDirD (0, Pi.single 1 1) (α 1) k hr hU h0 z hz).trans
      (s35b_dirD_iter_congr (0, Pi.single 1 1) (α 1) hU (fun w hw =>
        s35b_iteratedDeriv_comm_iterDirD (0, Pi.single 0 1) (α 0) k hr hU hF w hw) hz)) hq

private lemma s35b_paramJet_ZProd {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (N : ℕ) (m n : ℤ) (F G : ℂ → F1ZSym)
    (hF : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => F x.1 (m - (r : ℤ)) x.2.1 x.2.2) (Metric.ball a0 r_a ×ˢ U))
    (hG : ∀ s : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => G x.1 (n - (s : ℤ)) x.2.1 x.2.2) (Metric.ball a0 r_a ×ˢ U))
    (k : ℕ) (hk : k ≤ N) (d : ℤ) (hd : d ≤ m + n) {q : F1PhasePt} (hq : q ∈ U) :
    ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) a0 =
      ∑ j ∈ Finset.range (k + 1),
        f1ZProd m n (f1JetCoeff N j (f4ParamJet N a0 F))
          (f1JetCoeff N (k - j) (f4ParamJet N a0 G)) d q.1 q.2 := by
  have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
  set r := (m + n - d).toNat
  have hfun : (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) =
      fun a => ∑ l' ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1 - l'),
        ∑ a0' ∈ Finset.range (r - l' - s + 1), ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
          ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
            f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q := by
    funext a; unfold f1ZProd f1OfDrop; rw [ite_eq_left hd]; rfl
  have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) a0 := analyticAt_id.prod analyticAt_const
  have hTermAn : ∀ (l' s : ℕ) (α : Fin 3 → ℕ), AnalyticAt ℂ (fun a =>
      ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
        f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 := fun l' s α =>
    (analyticAt_const.mul ((s35b_jointIterP_analyticOnNhd α Metric.isOpen_ball hU (hF l') (a0, q) ⟨ha0, hq⟩).comp_of_eq hsec rfl)).mul
      ((s35b_jointIterY_analyticOnNhd α Metric.isOpen_ball hU (hG s) (a0, q) ⟨ha0, hq⟩).comp_of_eq hsec rfl)
  rw [hfun, s35b_iteratedDeriv_finset_sum _ k a0 _ (fun l' _ =>
    Finset.analyticAt_fun_sum _ fun s _ => Finset.analyticAt_fun_sum _ fun a0' _ =>
      Finset.analyticAt_fun_sum _ fun a1' _ => hTermAn l' s _), Finset.mul_sum]
  have hstep : ∀ l' ∈ Finset.range (r + 1),
      ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => ∑ s ∈ Finset.range (r + 1 - l'),
        ∑ a0' ∈ Finset.range (r - l' - s + 1), ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
          ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
            f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
      ∑ j ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (r + 1 - l'),
        ∑ a0' ∈ Finset.range (r - l' - s + 1), ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
          ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
            f1IterP ![a0', a1', r - l' - s - a0' - a1']
              (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
            f1IterY ![a0', a1', r - l' - s - a0' - a1']
              (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
    intro l' _
    have h1term : ∀ (s a0' a1' : ℕ),
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a =>
          ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
            f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
        ∑ j ∈ Finset.range (k + 1),
          ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
            f1IterP ![a0', a1', r - l' - s - a0' - a1']
              (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
            f1IterY ![a0', a1', r - l' - s - a0' - a1']
              (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
      intro s a0' a1'
      set α : Fin 3 → ℕ := ![a0', a1', r - l' - s - a0' - a1']
      have h1 : AnalyticAt ℂ (fun a => f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q) a0 :=
        (s35b_jointIterP_analyticOnNhd α Metric.isOpen_ball hU (hF l') (a0, q) ⟨ha0, hq⟩).comp_of_eq hsec rfl
      have h2 : AnalyticAt ℂ (fun a => f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 :=
        (s35b_jointIterY_analyticOnNhd α Metric.isOpen_ball hU (hG s) (a0, q) ⟨ha0, hq⟩).comp_of_eq hsec rfl
      rw [show (fun a => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) =
          fun a => ((f1MultiFact α : ℂ))⁻¹ *
            (f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
             f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) from funext fun _ => by ring]
      rw [iteratedDeriv_const_mul_field, mul_left_comm, s35b_iteratedDeriv_mul_div_fact k h1 h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ N := by have := Finset.mem_range.mp hj; omega
      have hkjle : k - j ≤ N := by omega
      rw [s35b_iteratedDeriv_comm_iterP α j hr hU (hF l') q hq,
        s35b_iteratedDeriv_comm_iterY α (k - j) hr hU (hG s) q hq]
      have hAnP : AnalyticOnNhd ℂ (fun z => iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0) U :=
        fun z hz => (s35b_iteratedDeriv_param_analytic hU j (hF l') (a0, z) ⟨ha0, hz⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl
      have hAnY : AnalyticOnNhd ℂ (fun z => iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0) U :=
        fun z hz => (s35b_iteratedDeriv_param_analytic hU (k - j) (hG s) (a0, z) ⟨ha0, hz⟩).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl
      have hPeq : ((j.factorial : ℂ))⁻¹ * f1IterP α (fun z => iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0) q =
          f1IterP α (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q := by
        rw [← s35b_iterP_smul α _ hU hAnP hq]
        exact s35b_iterP_congr α hU (fun z _ => by unfold f1Piece f1ToDrop f4ParamJet; rw [s35b_jetCoeff_ofCoeffs N j hjle]) hq
      have hYeq : (((k - j).factorial : ℂ))⁻¹ * f1IterY α (fun z => iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0) q =
          f1IterY α (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
        rw [← s35b_iterY_smul α _ hU hAnY hq]
        exact s35b_iterY_congr α hU (fun z _ => by unfold f1Piece f1ToDrop f4ParamJet; rw [s35b_jetCoeff_ofCoeffs N (k - j) hkjle]) hq
      dsimp only; rw [← hPeq, ← hYeq]; ring
    rw [s35b_iteratedDeriv_finset_sum _ k a0 _ (fun s _ =>
      Finset.analyticAt_fun_sum _ fun a0' _ => Finset.analyticAt_fun_sum _ fun a1' _ => hTermAn l' s _),
      Finset.mul_sum]
    have hSwap : ∀ s ∈ Finset.range (r + 1 - l'),
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a =>
          ∑ a0' ∈ Finset.range (r - l' - s + 1), ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
            ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
              f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
              f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
        ∑ j ∈ Finset.range (k + 1), ∑ a0' ∈ Finset.range (r - l' - s + 1),
          ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
            ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
              f1IterP ![a0', a1', r - l' - s - a0' - a1']
                (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
              f1IterY ![a0', a1', r - l' - s - a0' - a1']
                (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := fun s _ => by
      rw [s35b_iteratedDeriv_finset_sum _ k a0 _ (fun a0' _ =>
        Finset.analyticAt_fun_sum _ fun a1' _ => hTermAn l' s _), Finset.mul_sum]
      trans ∑ a0' ∈ Finset.range (r - l' - s + 1), ∑ j ∈ Finset.range (k + 1),
          ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
            ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
              f1IterP ![a0', a1', r - l' - s - a0' - a1']
                (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
              f1IterY ![a0', a1', r - l' - s - a0' - a1']
                (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q
      · refine Finset.sum_congr rfl fun a0' _ => ?_
        rw [s35b_iteratedDeriv_finset_sum _ k a0 _ (fun a1' _ => hTermAn l' s _), Finset.mul_sum]
        rw [Finset.sum_congr rfl fun a1' _ => h1term s a0' a1', Finset.sum_comm]
      · exact Finset.sum_comm
    rw [Finset.sum_congr rfl hSwap, Finset.sum_comm]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by unfold f1ZProd f1OfDrop; rw [ite_eq_left hd]; rfl

private lemma s35b_analyticAt_section {f : ℂ × F1PhasePt → ℂ} {a0 : ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f (a0, q)) : AnalyticAt ℂ (fun a : ℂ => f (a, q)) a0 :=
  hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

private lemma s35b_eulerPref_stab (D : Fin 3 → F1ZSym) (r k : ℕ) (hk : k ≤ r) (y p : F1Coord) :
    f1EulerPrefix D r k y p = f1EulerPrefix D k k y p := by
  induction r with
  | zero => rcases Nat.le_zero.mp hk with rfl; rfl
  | succ r ih =>
    by_cases hkr : k ≤ r
    · conv_lhs => unfold f1EulerPrefix
      dsimp only; rw [ite_eq_left hkr]; exact ih hkr
    · have : k = r + 1 := by omega
      subst this; rfl

private lemma s35b_eulerInnerUnit_analyticOnNhd {a0 : ℂ} {r_a : ℝ} {U : Set F1PhasePt}
    (hU : IsOpen U) (Δ : ℂ → Fin 3 → F1ZSym)
    (hΔ : ∀ c : Fin 3, ∀ l' : ℕ,
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Δ x.1 c (-2 - (l' : ℤ)) x.2.1 x.2.2) (Metric.ball a0 r_a ×ˢ U))
    (r : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1EulerInnerUnit (Δ x.1) (0 - (r : ℤ)) x.2.1 x.2.2)
      (Metric.ball a0 r_a ×ˢ U) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      have h1 : (fun x : ℂ × F1PhasePt => f1EulerInnerUnit (Δ x.1) (0 - ((0 : ℕ) : ℤ)) x.2.1 x.2.2) = fun _ => 1 := by
        funext x; simp [f1EulerInnerUnit, f1OfDrop, f1EulerInnerDrop, f1EulerPrefix, f1DropOne]
      rw [h1]; exact analyticOnNhd_const
    | succ r =>
      intro x hx
      let P_trunc : ℂ → F1ZSym := fun a d y p =>
        if d ≤ 0 ∧ (0 - d).toNat ≤ r then f1EulerInnerUnit (Δ a) d y p else 0
      have hPtr_an : ∀ s : ℕ, AnalyticOnNhd ℂ
          (fun x : ℂ × F1PhasePt => P_trunc x.1 (0 - (s : ℤ)) x.2.1 x.2.2)
          (Metric.ball a0 r_a ×ˢ U) := fun s => by
        by_cases hsr : s ≤ r
        · have hE : (fun x : ℂ × F1PhasePt => P_trunc x.1 (0 - (s : ℤ)) x.2.1 x.2.2) =
              fun x => f1EulerInnerUnit (Δ x.1) (0 - (s : ℤ)) x.2.1 x.2.2 := funext fun x => by
            simp only [P_trunc, show (0 : ℤ) - (s : ℤ) ≤ 0 ∧ (0 - ((0 : ℤ) - (s : ℤ))).toNat ≤ r by omega,
              and_self, ite_true]
          rw [hE]; exact ih s (Nat.lt_succ_of_le hsr)
        · have hE : (fun x : ℂ × F1PhasePt => P_trunc x.1 (0 - (s : ℤ)) x.2.1 x.2.2) = fun _ => 0 :=
            funext fun x => by
              simp only [P_trunc,
                show ¬ ((0 : ℤ) - (s : ℤ) ≤ 0 ∧ (0 - ((0 : ℤ) - (s : ℤ))).toNat ≤ r) by omega, ite_false]
          rw [hE]; exact analyticOnNhd_const
      have hEqOn : Set.EqOn
          (fun y : ℂ × F1PhasePt => f1EulerInnerUnit (Δ y.1) (0 - ((r + 1 : ℕ) : ℤ)) y.2.1 y.2.2)
          (fun y => -((r + 1 : ℂ))⁻¹ * ∑ i : Fin 3, y.2.2 i *
            f1ZProd (-2) 0 (Δ y.1 i) (P_trunc y.1) (-((r + 2 : ℕ) : ℤ)) y.2.1 y.2.2)
          (Metric.ball a0 r_a ×ˢ U) := fun y hy => by
        unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
        dsimp only
        rw [ite_eq_left (by omega : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0),
          show (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 by omega]
        conv_lhs => unfold f1EulerPrefix
        dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
        refine congrArg (fun x : ℂ => -((r + 1 : ℂ))⁻¹ * x)
          (Finset.sum_congr rfl fun i _ => congrArg (fun x : ℂ => y.2.2 i * x) ?_)
        unfold f1ZProd f1OfDrop
        rw [ite_eq_left (by omega : (-((r + 2 : ℕ) : ℤ)) ≤ (-2 : ℤ) + 0),
          show ((-2 : ℤ) + 0 - (-((r + 2 : ℕ) : ℤ))).toNat = r by omega]
        unfold f1DropProd; refine Finset.sum_congr rfl fun l' hl' => Finset.sum_congr rfl fun s hs => ?_
        unfold f1MultiSum; refine Finset.sum_congr rfl fun a0' _ => Finset.sum_congr rfl fun a1' _ => ?_
        have hsle : s ≤ r := by have := Finset.mem_range.mp hl'; have := Finset.mem_range.mp hs; omega
        dsimp only
        exact congrArg (_ * ·) (s35b_iterY_congr ![a0', a1', r - l' - s - a0' - a1'] hU (fun z _ => by
          unfold f1Piece f1ToDrop P_trunc
          rw [ite_eq_left (by omega : (0 : ℤ) - (s : ℤ) ≤ 0 ∧ (0 - ((0 : ℤ) - (s : ℤ))).toNat ≤ r)]
          unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
          rw [ite_eq_left (by omega : (0 : ℤ) - (s : ℤ) ≤ 0),
            show (0 - ((0 : ℤ) - (s : ℤ))).toNat = s by omega, s35b_eulerPref_stab (Δ y.1) r s hsle]) hy.2)
      have hR_an : AnalyticAt ℂ
          (fun y : ℂ × F1PhasePt => -((r + 1 : ℂ))⁻¹ * ∑ i : Fin 3, y.2.2 i *
            f1ZProd (-2) 0 (Δ y.1 i) (P_trunc y.1) (-((r + 2 : ℕ) : ℤ)) y.2.1 y.2.2) x := by
        refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => ?_)
        have hp_an : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => y.2.2 i) x :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
            ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))).analyticAt x
        exact hp_an.mul (s35b_zProd_piece_analyticOnNhd Metric.isOpen_ball hU (-2) 0
          (fun a => Δ a i) P_trunc (hΔ i) hPtr_an (-((r + 2 : ℕ) : ℤ)) x hx)
      exact hR_an.congr (Filter.eventually_of_mem ((Metric.isOpen_ball.prod hU).mem_nhds hx) fun y hy => (hEqOn hy).symm)

private lemma s35b_paramJet_euler {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (N : ℕ) (Δ : ℂ → Fin 3 → F1ZSym)
    (hΔ : ∀ c : Fin 3, ∀ l' : ℕ,
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Δ x.1 c (-2 - (l' : ℤ)) x.2.1 x.2.2) (Metric.ball a0 r_a ×ˢ U)) :
    f1JetEqOn N U (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a)))
      (f4JetEulerInnerUnit N (fun c => f4ParamJet N a0 (fun a => Δ a c))) := by
  have hJetStab : ∀ (r k : ℕ), k ≤ r → ∀ (ΔJ : Fin 3 → F1JetSym N) (d : ℤ),
      d ≤ 0 → (0 - d).toNat = k → f4JetEulerPrefix N ΔJ r d = f4JetEulerPrefix N ΔJ k d := by
    intro r; induction r with
    | zero => intro k hk ΔJ d _ _; rcases Nat.le_zero.mp hk with rfl; rfl
    | succ r ih =>
      intro k hk ΔJ d hd hkd
      by_cases hkr : k ≤ r
      · ext y p; conv_lhs => unfold f4JetEulerPrefix
        dsimp only; rw [ite_eq_right (by omega : ¬ (0 < d)), hkd, ite_eq_left hkr]
        exact congrFun (congrFun (ih k hkr ΔJ d hd hkd) y) p
      · have : k = r + 1 := by omega
        subst this; rfl
  have hP_an : ∀ r : ℕ,
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1EulerInnerUnit (Δ x.1) (0 - (r : ℤ)) x.2.1 x.2.2)
        (Metric.ball a0 r_a ×ˢ U) := s35b_eulerInnerUnit_analyticOnNhd hU Δ hΔ
  set ΔJ : Fin 3 → F1JetSym N := fun i => f4ParamJet N a0 (fun a => Δ a i)
  have hdrop : ∀ (r k : ℕ), k ≤ N → ∀ q ∈ U,
      f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))) (0 - (r : ℤ)) q.1 q.2 =
      f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) (0 - (r : ℤ)) q.1 q.2 := by
    intro r; induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero =>
        intro k hk q _
        have hL : f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))) 0 q.1 q.2 =
            if k = 0 then 1 else 0 := by
          unfold f4ParamJet; rw [s35b_jetCoeff_ofCoeffs N k hk]
          rw [show (fun a : ℂ => f1EulerInnerUnit (Δ a) 0 q.1 q.2) = fun _ => (1 : ℂ) from
            funext fun a => by simp [f1EulerInnerUnit, f1OfDrop, f1EulerInnerDrop, f1EulerPrefix, f1DropOne]]
          cases k with
          | zero => simp
          | succ k => simp [iteratedDeriv_const]
        have hR : f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) 0 q.1 q.2 = if k = 0 then 1 else 0 := by
          have hEq : f4JetEulerInnerUnit N ΔJ 0 q.1 q.2 = f1JetOne N 0 q.1 q.2 := by
            simp [f4JetEulerInnerUnit, f4JetEulerPrefix]
          unfold f1JetCoeff; rw [hEq]
          change f1JetCoeff N k (f1JetOne N) 0 q.1 q.2 = _
          unfold f1JetOne; rw [s35b_jetCoeff_ofCoeffs N k hk]
          cases k with
          | zero => simp [f1ZOne, f1OfDrop, f1DropOne]
          | succ k => simp [f1ZZero]
        simpa using hL.trans hR.symm
      | succ r =>
        intro k hk q hq
        have hnotpos : ¬ ((0 : ℤ) < 0 - ((r + 1 : ℕ) : ℤ)) := by omega
        have hto : (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
        have hle2 : (-((r + 2 : ℕ) : ℤ)) ≤ (-2 : ℤ) + 0 := by omega
        have hto2 : ((-2 : ℤ) + 0 - (-((r + 2 : ℕ) : ℤ))).toNat = r := by omega
        have hR : f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 =
            -((r + 1 : ℂ))⁻¹ * ∑ i : Fin 3, q.2 i * ∑ j ∈ Finset.range (k + 1),
              f1ZProd (-2) 0 (f1JetCoeff N j (ΔJ i))
                (f1JetCoeff N (k - j) (f4JetEulerPrefix N ΔJ r)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
          have hval : f4JetEulerInnerUnit N ΔJ (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 =
              (-((r + 1 : ℂ))⁻¹) • ∑ i : Fin 3, (q.2 i) •
                f1JetProd N (-2) 0 (ΔJ i) (f4JetEulerPrefix N ΔJ r) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
            unfold f4JetEulerInnerUnit; rw [ite_eq_right hnotpos, hto]
            conv_lhs => unfold f4JetEulerPrefix
            dsimp only; rw [ite_eq_right hnotpos, hto, ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
          unfold f1JetCoeff
          rw [hval, map_smul, map_sum, Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]; congr 1
          change f1JetCoeff N k (f1JetProd N (-2) 0 (ΔJ i) (f4JetEulerPrefix N ΔJ r)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 = _
          unfold f1JetProd; rw [s35b_jetCoeff_ofCoeffs N k hk]; rfl
        have hL : f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))) (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 =
            -((r + 1 : ℂ))⁻¹ * ∑ i : Fin 3, q.2 i * ∑ j ∈ Finset.range (k + 1),
              f1ZProd (-2) 0 (f1JetCoeff N j (ΔJ i))
                (f1JetCoeff N (k - j) (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a)))) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
          unfold f4ParamJet; rw [s35b_jetCoeff_ofCoeffs N k hk]
          have hfun : (fun a : ℂ => f1EulerInnerUnit (Δ a) (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2) =
              fun a => -((r + 1 : ℂ))⁻¹ * ∑ i : Fin 3, q.2 i *
                f1ZProd (-2) 0 (Δ a i) (f1EulerInnerUnit (Δ a)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
            funext a; unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
            rw [ite_eq_left (by omega : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0), hto]
            conv_lhs => unfold f1EulerPrefix
            dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
            unfold f1ZProd f1OfDrop; rw [ite_eq_left hle2, hto2]
            unfold f1DropProd; refine Finset.sum_congr rfl fun l' hl' => Finset.sum_congr rfl fun s hs => ?_
            unfold f1MultiSum; refine Finset.sum_congr rfl fun a0' _ => Finset.sum_congr rfl fun a1' _ => ?_
            have hsle : s ≤ r := by have := Finset.mem_range.mp hl'; have := Finset.mem_range.mp hs; omega
            dsimp only
            exact congrArg (_ * ·) (s35b_iterY_congr ![a0', a1', r - l' - s - a0' - a1'] hU (fun z _ => by
              unfold f1Piece f1ToDrop; dsimp only
              rw [ite_eq_left (by omega : (0 : ℤ) - (s : ℤ) ≤ 0),
                show (0 - ((0 : ℤ) - (s : ℤ))).toNat = s by omega, s35b_eulerPref_stab (Δ a) r s hsle]) hq)
          have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
          have hIAna : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
              AnalyticAt ℂ (fun a => q.2 i * f1ZProd (-2) 0 (Δ a i) (f1EulerInnerUnit (Δ a)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2) a0 :=
            fun i _ => analyticAt_const.mul (s35b_analyticAt_section
              (s35b_zProd_piece_analyticOnNhd Metric.isOpen_ball hU (-2) 0
                (fun a => Δ a i) (fun a => f1EulerInnerUnit (Δ a))
                (hΔ i) hP_an (-((r + 2 : ℕ) : ℤ)) (a0, q) ⟨ha0, hq⟩))
          rw [hfun, iteratedDeriv_const_mul_field, mul_left_comm,
            s35b_iteratedDeriv_finset_sum Finset.univ k a0 _ hIAna, Finset.mul_sum]
          refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
          rw [iteratedDeriv_const_mul_field, mul_left_comm]
          exact congrArg (_ * ·) (s35b_paramJet_ZProd hr hU N (-2) 0
            (fun a => Δ a i) (fun a => f1EulerInnerUnit (Δ a))
            (hΔ i) hP_an k hk (-((r + 2 : ℕ) : ℤ)) hle2 hq)
        rw [hL, hR]
        refine congrArg (fun x : ℂ => -((r + 1 : ℂ))⁻¹ * x)
          (Finset.sum_congr rfl fun i _ => congrArg (fun x : ℂ => q.2 i * x) ?_)
        refine Finset.sum_congr rfl fun j _ => ?_
        have hkj : k - j ≤ N := by omega
        unfold f1ZProd f1OfDrop; rw [ite_eq_left hle2, ite_eq_left hle2, hto2]
        unfold f1DropProd
        refine Finset.sum_congr rfl fun l' hl' => ?_
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsle : s ≤ r := by have := Finset.mem_range.mp hl'; have := Finset.mem_range.mp hs; omega
        unfold f1MultiSum
        refine Finset.sum_congr rfl fun a0' _ => ?_
        refine Finset.sum_congr rfl fun a1' _ => ?_
        dsimp only
        refine congrArg (_ * ·) (s35b_iterY_congr ![a0', a1', r - l' - s - a0' - a1'] hU (fun z hz => ?_) hq)
        unfold f1Piece f1ToDrop; rw [ih s (by omega) (k - j) hkj z hz]
        unfold f1JetCoeff
        have hstab := hJetStab r s hsle ΔJ (0 - (s : ℤ)) (by omega) (by omega)
        have hinner : f4JetEulerInnerUnit N ΔJ (0 - (s : ℤ)) z.1 z.2 =
            f4JetEulerPrefix N ΔJ r (0 - (s : ℤ)) z.1 z.2 := by
          unfold f4JetEulerInnerUnit
          rw [ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - (s : ℤ))),
            show (0 - ((0 : ℤ) - (s : ℤ))).toNat = s by omega]
          exact (congrFun (congrFun hstab z.1) z.2).symm
        rw [hinner]
  refine s35b_jetEqOn_of_coeff N U _ _ fun k hk d q hq => ?_
  by_cases hd : 0 < d
  · have hL : f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))) d q.1 q.2 = 0 := by
      unfold f4ParamJet; rw [s35b_jetCoeff_ofCoeffs N k hk]
      rw [show (fun a : ℂ => f1EulerInnerUnit (Δ a) d q.1 q.2) = fun _ => (0 : ℂ) from
        funext fun a => by unfold f1EulerInnerUnit f1OfDrop; rw [ite_eq_right (by omega)]]
      cases k <;> simp
    have hR : f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) d q.1 q.2 = 0 := by
      unfold f1JetCoeff f4JetEulerInnerUnit; rw [ite_eq_left hd, map_zero, Polynomial.coeff_zero]
    rw [hL, hR]
  · set r := (0 - d).toNat
    rw [show d = 0 - (r : ℤ) by omega]
    exact hdrop r k hk q hq

private lemma s35b_i3_eq_j7_infinity_over (R : Type) [CommRing R] (c : R) :
    i3InfinityCovOver R c = j7InfinityCov c ∧ i3InfinityContraOver R c = j7InfinityContra c := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [i3InfinityCovOver, i3InfinityContraOver, j7InfinityCov, j7InfinityContra,
      i3Block4, j1Block4, i3SympJOver, j1SymplecticJ])

/-! ### Section 4: Main Theorem Proof -/

private theorem S_h_4c2d_lorentz_family_jets_v1_projective_v1_v1
    (hH5 : T_h_5_finite_analytic_jets_v1)
    (hJ7 : T_j_7_lorentz_antilinear_duality_v1) :
    T_h_4c2d_lorentz_family_jets_v1_projective_v1 := by
  intro k L realRetained Rrad M paramSwap Ω n chartSwap U_tgt U_sq U_ov V_mod V_sq
    JOp TOp ZOp straight τ_J hΩ_open hL_an hL_conj hRealCov hUtgt_o hUsq hUov_o hVsq_o hCharts
  constructor
  · -- Part (1): Complex & real Fréchet jets + 1-parameter algebraic jets & J.7 jet conjugation
    intro m
    let m' := paramSwap m
    have hm := hCharts m
    refine ⟨fun j => ?_, fun i d N z hz => ?_⟩
    · let ψ_sq : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
        fun p P => JOp m p (chartSwap m' j) (f1ZConj (JOp m' (h4ConjParamV1 p) j (f1ZConj P)))
      have hj := hm.2.2.1 j
      have hUsq_o := (hUsq m j).1
      have hUsq_c := (hUsq m j).2.1
      have hZ_an : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
          ZOp m x.1 j (0 - (r : ℤ)) x.2.1 x.2.2) (Ω m ×ˢ U_sq m j) := fun r => (hj.2.1.1.2.2.2.2 r).1
      have hZa_an : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
          f1ZAdjoint 0 (ZOp m x.1 j) (0 - (r : ℤ)) x.2.1 x.2.2) (Ω m ×ˢ U_sq m j) :=
        fun r => (hj.2.2.1.1.2.2.2.2 r).1
      refine ⟨fun d N z hz c => ?_, fun d w hw r N z hz => ?_, fun N a₀ γ hγ_an hγ_in => ?_⟩
      · -- (1a) Operator real-square Fréchet jets on f1ZCoordY c and f1ZCoordP c
        have hCY_an : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
            f1ZCoordY c (0 - (r : ℤ)) x.2.1 x.2.2) (Ω m ×ˢ U_sq m j) := fun r =>
          ((s35b_coordY_analytic hUsq_o hUsq_c c).2.2.2.1 r).1.comp analyticOnNhd_snd fun _ h => h.2
        have hCP_an : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
            f1ZCoordP c (1 - (r : ℤ)) x.2.1 x.2.2) (Ω m ×ˢ U_sq m j) := fun r =>
          ((s35b_coordP_analytic hUsq_o hUsq_c c).2.2.2.1 r).1.comp analyticOnNhd_snd fun _ h => h.2
        have hfR_an : AnalyticOnNhd ℂ (fun w : H1PassiveParameterV1 k × F1PhasePt =>
            g5Ad (ZOp m w.1 j) 0 (f1ZCoordY c) d w.2.1 w.2.2) (Ω m ×ˢ U_sq m j) :=
          s35b_g5Ad_piece_analyticOnNhd (hΩ_open m) hUsq_o 0 (fun p => ZOp m p j) (fun _ => f1ZCoordY c)
            hZ_an hZa_an hCY_an d
        have hgR_an : AnalyticOnNhd ℂ (fun w : H1PassiveParameterV1 k × F1PhasePt =>
            g5Ad (ZOp m w.1 j) 1 (f1ZCoordP c) d w.2.1 w.2.2) (Ω m ×ˢ U_sq m j) :=
          s35b_g5Ad_piece_analyticOnNhd (hΩ_open m) hUsq_o 1 (fun p => ZOp m p j) (fun _ => f1ZCoordP c)
            hZ_an hZa_an hCP_an d
        have hfJ := s35b_jets_of_eqOn hH5 ((hΩ_open m).prod hUsq_o) hfR_an
          (fun u hu => hj.2.2.2.2.1 u.1 hu.1 0 (f1ZCoordY c) (s35b_coordY_analytic hUsq_o hUsq_c c) d u.2 hu.2) (N := N) hz
        have hgJ := s35b_jets_of_eqOn hH5 ((hΩ_open m).prod hUsq_o) hgR_an
          (fun u hu => hj.2.2.2.2.1 u.1 hu.1 1 (f1ZCoordP c) (s35b_coordP_analytic hUsq_o hUsq_c c) d u.2 hu.2) (N := N) hz
        exact ⟨hfJ.1, hgJ.1, fun r hr => ⟨(hfJ.2 r hr).1, (hfJ.2 r hr).2, (hgJ.2 r hr).1, (hgJ.2 r hr).2⟩⟩
      · -- (1b) Standardized module real-square Fréchet jets
        have hMod := hj.2.2.2.2.2 d w hw
        have hCone_open : IsOpen (h3ConeDom (V_sq m j)) :=
          ((hVsq_o m j).preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
        exact s35b_jets_of_eqOn hH5 ((hΩ_open m).prod hCone_open) (hMod.2.1.2.1 r)
          (fun u hu => hMod.2.2 u.1 hu.1 (d - (r : ℤ)) ((u.2.1 0, u.2.1 1), u.2.2)
            ⟨by convert hu.2.1 using 1; ext idx; fin_cases idx <;> rfl, hu.2.2⟩) hz
      · -- (1c) 1-parameter algebraic microdifferential N-jet Euler inner-unit & J.7 jet conjugation
        obtain ⟨r1, hr1_pos, hr1_an⟩ := Metric.eventually_nhds_iff.mp hγ_an.eventually_analyticAt
        obtain ⟨r2, hr2_pos, hr2_in⟩ := Metric.isOpen_iff.mp (hΩ_open m) (γ a₀) hγ_in
        obtain ⟨r3, hr3_pos, hr3_map⟩ := Metric.continuousAt_iff.mp hγ_an.continuousAt r2 hr2_pos
        let r_a : ℝ := min r1 r3
        have hr_a : 0 < r_a := lt_min hr1_pos hr3_pos
        have hγ_on : AnalyticOnNhd ℂ γ (Metric.ball a₀ r_a) := fun a ha =>
          hr1_an (lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_left _ _))
        have hγ_mem : ∀ a ∈ Metric.ball a₀ r_a, γ a ∈ Ω m := fun a ha =>
          hr2_in (hr3_map (lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_right _ _)))
        have hΔ_an : ∀ c : Fin 3, ∀ l' : ℕ,
            AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f4CoordDiff ψ_sq (γ x.1) c (-2 - (l' : ℤ)) x.2.1 x.2.2)
              (Metric.ball a₀ r_a ×ˢ U_sq m j) := fun c l' x hx =>
          (s35b_family_piece_analyticOnNhd (hj.1 c).1 (-2 - (l' : ℤ)) (γ x.1, x.2)
            ⟨hγ_mem x.1 hx.1, hx.2⟩).comp_of_eq
              (((hγ_on x.1 hx.1).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
        have hEul := s35b_paramJet_euler hr_a hUsq_o N (fun a => f4CoordDiff ψ_sq (γ a)) hΔ_an
        refine ⟨fun d q hq => ?_, fun ha0 => ?_⟩
        · have hEqZ : f4ParamJet N a₀ (fun a => ZOp m (γ a) j) d q.1 q.2 =
              f4ParamJet N a₀ (fun a => f1EulerInnerUnit (f4CoordDiff ψ_sq (γ a))) d q.1 q.2 := by
            unfold f4ParamJet f1JetOfCoeffs
            refine Finset.sum_congr rfl fun k' _ => ?_
            have hev : (fun a => ZOp m (γ a) j d q.1 q.2) =ᶠ[𝓝 a₀]
                (fun a => f1EulerInnerUnit (f4CoordDiff ψ_sq (γ a)) d q.1 q.2) :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_a)) fun a ha =>
                hj.2.2.2.1 (γ a) (hγ_mem a ha) d q hq
            dsimp only; rw [hev.iteratedDeriv_eq k']
          exact hEqZ.trans (hEul d q hq)
        · subst ha0
          let fL : ℂ → ℂ := fun a => L (γ a).1 (γ a).2 / 6
          have hfL_an : AnalyticAt ℂ fL 0 :=
            ((hL_an m (γ 0) hγ_in).comp_of_eq hγ_an rfl).div analyticAt_const (by norm_num)
          have hbar_ev : (fun a : ℂ => star (fL (star a))) =ᶠ[𝓝 (0 : ℂ)]
              (fun a : ℂ => L (h4ConjParamV1 (γ (star a))).1 (h4ConjParamV1 (γ (star a))).2 / 6) :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_a)) fun a ha => by
              have hst : star a ∈ Metric.ball (0 : ℂ) r_a := by simpa [Metric.mem_ball, dist_zero_right] using ha
              have hc := hL_conj m (γ (star a)) (hγ_mem (star a) hst)
              change star (L (γ (star a)).1 (γ (star a)).2 / 6) =
                L (h4ConjParamV1 (γ (star a))).1 (h4ConjParamV1 (γ (star a))).2 / 6
              rw [Complex.star_def, map_div₀, ← Complex.star_def, ← hc]; simp
          have hc_eq : j7JetConj N (jetTrunc N fL) =
              jetTrunc N (fun a : ℂ => L (h4ConjParamV1 (γ (star a))).1 (h4ConjParamV1 (γ (star a))).2 / 6) := by
            rw [hJ7.2.2.2.2.1.2.1 N fL hfL_an]
            unfold jetTrunc
            refine congrArg (AdjoinRoot.mk (vanishingPolynomial N)) (Finset.sum_congr rfl fun idx _ => ?_)
            unfold ampTaylorCoeff; rw [hbar_ev.iteratedDeriv_eq idx]
          refine ⟨hc_eq, ?_⟩
          rw [(s35b_i3_eq_j7_infinity_over (Amplitude.JetAlgebra N) (jetTrunc N fL)).1,
            (s35b_i3_eq_j7_infinity_over (Amplitude.JetAlgebra N)
              (jetTrunc N (fun a : ℂ => L (h4ConjParamV1 (γ (star a))).1 (h4ConjParamV1 (γ (star a))).2 / 6))).2,
            ← hc_eq]
          exact (hJ7.2.2.2.2.1.2.2.1 N (jetTrunc N fL)).1
    · -- (1e) ZOp coherence jets
      exact s35b_jets_of_eqOn hH5 ((hΩ_open m).prod (hUsq m (chartSwap m i)).1)
        (s35b_family_piece_analyticOnNhd (hm.2.2.1 (chartSwap m i)).2.1.1 d)
        (fun u hu => hm.2.2.2 i u.1 hu.1 d u.2 hu.2) hz
  · -- Part (2): Real-slice operator & module real-analyticity on realΩ m := h4OfRealParamV1 ⁻¹' Ω m
    have hRealOpen : ∀ m : Fin M, IsOpen (h4OfRealParamV1 ⁻¹' Ω m) := fun m =>
      (hΩ_open m).preimage (s35b_ofRealParamCLM k).continuous
    refine ⟨isOpen_iUnion hRealOpen, fun st hst => ?_, hRealOpen, fun m j => ?_⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hRealCov st hst)
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
    · have hm := hCharts m
      have hj := hm.2.2.1 j
      refine ⟨fun d => ⟨s35b_realSlice_analyticOnNhd (s35b_family_piece_analyticOnNhd hj.2.1.1 d),
        fun c => ⟨s35b_realSlice_analyticOnNhd (s35b_family_piece_analyticOnNhd (hm.1 j c).1.1 d),
          s35b_realSlice_analyticOnNhd (s35b_family_piece_analyticOnNhd (hm.1 j c).2.1 d)⟩,
        fun r => s35b_realSlice_analyticOnNhd (s35b_family_piece_analyticOnNhd (hm.2.1 j r).1 d)⟩,
        fun d w hw r => ?_⟩
      have hMod := hj.2.2.2.2.2 d w hw
      refine ⟨?_, s35b_realSlice_analyticOnNhd (hMod.2.1.2.1 r)⟩
      have hAn1 := s35b_realSlice_analyticOnNhd (hMod.1.2.1 r)
      simpa only [s35b_h4ConjParam_ofReal] using hAn1


end ProjectiveStep0
end

-- Proof adapted from S_h_4c2d_lorentz_family_j7_jets_diagram_v1_v1.
section
/-!
# Solution Card for S3 Helper S3.5 (`S_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1_v1`)

Thin wrapper assembling the three slim S3.5 leaf cards:
- `T_h_4c2d_lorentz_family_j7_duality_v1` (S3.5a: `J6LorentzDualityNaturality` + direct J.7
  curved rank-4 antilinear duality `IsCurvedLorentzDualityFamilyV1` builder & monotonicity),
- `T_h_4c2d_lorentz_family_jets_v1_projective_v1` (S3.5b: complex & real Fréchet jets, 1-parameter algebraic
  `f4ParamJet N` / `j7JetConj N`, and real-slice operator/module real-analyticity),
- `T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1` (S3.5c: complex & real-slice conditioned finite
  diagram `D` compatibility, real Lorentzian Einstein family `gR`, and simultaneous order-`d`
  derivative bounds).
-/





set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Extract the chart-level analyticity and operator/module equations expected by S3.5b from
a paired chart family satisfying `IsRootedOpRealFamilyChartV1Projective`. -/
private lemma s35_charts_to_jets {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (M : ℕ) (paramSwap : Fin M → Fin M)
    (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
    (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
    (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
    (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
    (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
    (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
    (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
    (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
    (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
    (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
    (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
    (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (hCharts : ∀ m : Fin M,
      let m' : Fin M := paramSwap m
      IsRootedOpRealFamilyChartV1Projective F f₁ (Ω m) (ρ_base m) n (ref m) (ref m')
        (chartSwap m) (chartSwap m') (R m) (R m') (h_to m) (h_to m') (h_from m)
        (J_aff_orig m) (J_aff_orig m') (J_aff m) (J_aff m')
        (U_tgt m) (U_tgt m') (U_sq m) (U_sq m') (U_ov m)
        (JOp m) (JOp m') (TOp m) (ZOp m) (ZOp m') (jMod m) (jMod m') (comp m)
        (V_mod m) (V_mod m') (V_mid m) (V_mid m') (V_sq m) (q0 m) (rZ m) (rTh m)
        (phi_st m) (straight m) (iso m) (isoInv m) (isoInv m') (τ_J m) (τ_J m')) :
    (∀ m : Fin M, IsOpen (Ω m)) ∧
    (∀ m : Fin M, AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) (Ω m)) ∧
    ((⋃ m : Fin M, Ω m) ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin) ∧
    (∀ m : Fin M, ∀ i : Fin n, IsOpen (U_tgt m i)) ∧
    (∀ m : Fin M, ∀ j : Fin n,
      IsOpen (U_sq m j) ∧ f1IsConic (U_sq m j) ∧ U_sq m j ⊆ f1ConicSector) ∧
    (∀ m : Fin M, ∀ i₁ i₂ : Fin n, IsOpen (U_ov m i₁ i₂)) ∧
    (∀ m : Fin M, ∀ j : Fin n, IsOpen (V_sq m j)) ∧
    (∀ m : Fin M,
      let m' : Fin M := paramSwap m
      (∀ i : Fin n, ∀ c : Fin 3,
        f4FamilyIsAnalytic 0 (Ω m) (U_tgt m i)
          (fun p : H1PassiveParameterV1 k => JOp m p i (f1ZCoordY c)) ∧
        f4FamilyIsAnalytic 1 (Ω m) (U_tgt m i)
          (fun p : H1PassiveParameterV1 k => JOp m p i (f1ZCoordP c))) ∧
      (∀ i₁ i₂ : Fin n,
        f4FamilyIsAnalytic 0 (Ω m) (U_ov m i₁ i₂)
          (fun p : H1PassiveParameterV1 k => TOp m p i₁ i₂)) ∧
      (∀ j : Fin n,
        let ψ_sq : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
          fun p P => JOp m p (chartSwap m' j) (f1ZConj (JOp m' (h4ConjParamV1 p) j (f1ZConj P)))
        (∀ c : Fin 3, f4FamilyIsAnalytic 0 (Ω m) (U_sq m j) (fun p => f4CoordDiff ψ_sq p c)) ∧
        f4FamilyIsAnalytic 0 (Ω m) (U_sq m j) (fun p => ZOp m p j) ∧
        f4FamilyIsAnalytic 0 (Ω m) (U_sq m j) (fun p => f1ZAdjoint 0 (ZOp m p j)) ∧
        (∀ p ∈ Ω m, f1ZEqOn (U_sq m j) (ZOp m p j) (f1EulerInnerUnit (f4CoordDiff ψ_sq p))) ∧
        (∀ p ∈ Ω m, ∀ (ord : ℤ) (P : F1ZSym), f1ZIsAnalytic ord (U_sq m j) P →
          f1ZEqOn (U_sq m j) (ψ_sq p P) (g5Ad (ZOp m p j) ord P)) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 (Ω m) (V_mod m j) d w →
          h4JointModuleFamilyV1 (Ω m) (V_sq m j) d
            (fun p : H1PassiveParameterV1 k =>
              τ_J m p (chartSwap m' j)
                (opModSecConj (τ_J m' (h4ConjParamV1 p) j (opModSecConj (w p))))) ∧
          h4JointModuleFamilyV1 (Ω m) (V_sq m j) d
            (fun p : H1PassiveParameterV1 k => opStdModAct 0 d (straight m p j (ZOp m p j)) (w p)) ∧
          ∀ p ∈ Ω m,
            opModEqOn (h1SymbolCone (V_sq m j))
              (τ_J m p (chartSwap m' j)
                (opModSecConj (τ_J m' (h4ConjParamV1 p) j (opModSecConj (w p)))))
              (opStdModAct 0 d (straight m p j (ZOp m p j)) (w p)))) ∧
      (∀ i : Fin n, ∀ p ∈ Ω m,
        f1ZEqOn (U_sq m (chartSwap m i))
          (JOp m p i (f1ZConj (ZOp m' (h4ConjParamV1 p) i)))
          (ZOp m p (chartSwap m i)))) := by
  refine ⟨fun m => (hCharts m).1,
    fun m => F.base.label_an.mono ((hCharts m).2.1.trans F.param_subset),
    Set.iUnion_subset fun m => (hCharts m).2.1.trans F.param_subset,
    fun m i => ?_, fun m j => ?_, fun m i₁ i₂ => ?_, fun m j => ?_, fun m => ?_⟩
  · rcases hCharts m with ⟨_, _, _, _, _, _, _, _, hUtgt, _⟩
    exact (hUtgt i).1
  · rcases hCharts m with ⟨_, _, _, _, _, _, _, _, _, hUsq, _⟩
    exact ⟨(hUsq j).1, (hUsq j).2.1, (hUsq j).2.2.1⟩
  · rcases hCharts m with ⟨_, _, _, _, _, _, _, _, _, _, _, hUov, _⟩
    exact (hUov i₁ i₂).1
  · rcases hCharts m with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMod, _⟩
    rcases hMod j with ⟨_, _, _, _, hVsq_o, _⟩
    exact hVsq_o
  · rcases hCharts m with
      ⟨_, _, _, _, _, _, _, _, _, hUsq, _, _, _, hJOp_an, hZOp_an, hTOp_an, hOpEq, hMod, _⟩
    refine ⟨fun i => (hJOp_an i).1, fun i₁ i₂ => (hTOp_an i₁ i₂).1, fun j => ?_, fun i p hp => ?_⟩
    · rcases hZOp_an j with ⟨hDiff, hZ, hZa, hEul⟩
      rcases hMod j with ⟨_, _, _, _, _, _, _, _, _, hModSq⟩
      refine ⟨hDiff, hZ, hZa, hEul, fun p hp ord P hP => ?_, hModSq⟩
      have hSqSub := (hUsq j).2.2.2.2 p hp
      have hUOpSub : U_sq m j ⊆ (R m p).UOp j := fun q hq =>
        (interior_subset (hSqSub hq)).1.1
      exact ((hOpEq p hp).2.1 j).2 (U_sq m j) (U_sq m j)
        (hUsq j).1 (hUsq j).2.1 hUOpSub (hUsq j).1 (hUsq j).2.1 hSqSub subset_rfl ord P hP
    · have hSqSub := (hUsq (chartSwap m i)).2.2.2.2 p hp
      exact fun d q hq => ((hOpEq p hp).1 i).2 d q (hSqSub hq)

private theorem S_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1_v1
    (hJ7D : T_h_4c2d_lorentz_family_j7_duality_v1)
    (hJets : T_h_4c2d_lorentz_family_jets_v1_projective_v1)
    (hDiag : T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1) :
    T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1 := by
  refine ⟨hJ7D.1, hJ7D.2.1, hJ7D.2.2, ?_, ?_⟩
  · -- Clause (3): Complex finite-jet & conditioned-finite-diagram compatibility
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ M paramSwap Ω ρ_base n
      ref chartSwap R h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp
      V_mod V_mid V_sq q0 rZ rTh phi_st straight iso isoInv τ_J r_G ρ_N r_N K_N Tm_N
      G gN F_N φ_exp ψ_exp γ_N P_LT hCharts hL_conj hCurv
    rcases s35_charts_to_jets F f₁ M paramSwap Ω ρ_base n ref chartSwap R h_to h_from
        J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh
        phi_st straight iso isoInv τ_J hCharts with
      ⟨hΩ_o, hL_an, hCovSub, hUtgt_o, hUsq, hUov_o, hVsq_o, hChartData⟩
    have hJetsRes := hJets L ∅ Rrad M paramSwap Ω n chartSwap U_tgt U_sq U_ov V_mod V_sq
      JOp TOp ZOp straight τ_J hΩ_o hL_an hL_conj (fun _ hst => False.elim hst.1)
      hUtgt_o hUsq hUov_o hVsq_o hChartData
    have hDiagRes := hDiag.1 a Tin D L (⋃ m : Fin M, Ω m) r_G ρ_N r_N K_N Tm_N
      G gN F_N φ_exp ψ_exp γ_N P_LT
      F.base.parameter_open F.base.diagram hCovSub (F.base.label_an.mono hCovSub) hCurv
    exact ⟨hJetsRes.1, hDiagRes⟩
  · -- Clause (4): Real-slice real-analyticity, gR, & real-compatible diagram D
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F realBase realRetained f₁ M
      paramSwap Ω ρ_base n ref chartSwap R h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov
      JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh phi_st straight iso isoInv τ_J
      r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT hRealCompat hRealCov hCharts hL_conj hCurv
    rcases s35_charts_to_jets F f₁ M paramSwap Ω ρ_base n ref chartSwap R h_to h_from
        J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh
        phi_st straight iso isoInv τ_J hCharts with
      ⟨hΩ_o, hL_an, hCovSub, hUtgt_o, hUsq, hUov_o, hVsq_o, hChartData⟩
    rcases hRealCompat with ⟨_, hRetComp, _, hRetSub, _, _, hRD, _⟩
    have hCovPt : ∀ st ∈ realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad,
        h4OfRealParamV1 st ∈ ⋃ m : Fin M, Ω m := fun st hst => hRealCov ⟨st, hst, rfl⟩
    have hJetsRes := hJets L realRetained Rrad M paramSwap Ω n chartSwap U_tgt U_sq U_ov V_mod V_sq
      JOp TOp ZOp straight τ_J hΩ_o hL_an hL_conj hCovPt hUtgt_o hUsq hUov_o hVsq_o hChartData
    have hDiagRes := hDiag.2 a Tin Rrad D L realBase realRetained (⋃ m : Fin M, Ω m)
      r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
      F.base.parameter_open hRD hRetComp hRetSub (by linarith [F.base.amplitude_lower])
      F.base.amplitude_upper (fun st hst => hCovPt st hst)
      (F.base.label_an.mono hCovSub) hCurv
    rcases hJetsRes.2 with ⟨hRO_o, hRRet, hROm_o, hRAn⟩
    obtain ⟨realU, rReal, uReal, MReal, hRU_o, hRU_ret, hRU_sub, hRest⟩ := hDiagRes
    exact ⟨hRO_o, hRRet, hROm_o, hRAn,
      realU, rReal, uReal, MReal, hRU_o, hRU_ret,
      by simpa only [Set.preimage_iUnion] using hRU_sub, hRest⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1_v1
    (arg0 : T_h_5_finite_analytic_jets_v1)
    (arg1 : T_j_7_lorentz_antilinear_duality_v1)
    (arg2 : T_h_4c2d_lorentz_family_j7_duality_v1)
    (arg3 : T_h_4c2d_lorentz_family_diagram_compat_v1_projective_v1) :
    T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1 := by
  have aux0 : T_h_4c2d_lorentz_family_jets_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_lorentz_family_jets_v1_projective_v1_v1 (@arg0) (@arg1)
  exact @ProjectiveStep1.S_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1_v1 (@arg2) (@aux0) (@arg3)

end ProjectiveTwistorEinsteinGerms.Cards
end
