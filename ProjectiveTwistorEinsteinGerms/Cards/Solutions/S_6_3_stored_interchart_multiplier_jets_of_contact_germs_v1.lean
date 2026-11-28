module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_interchart_multiplier_jets_of_contact_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_and_jets_moser_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_reciprocal_mul_from_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude

open scoped Topology

private theorem k5AlphaEvaluationJets (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ)
    (A B dA dB : ℂ → P9Pt)
    (aA : AnalyticAt ℂ A 0) (aB : AnalyticAt ℂ B 0)
    (aDA : AnalyticAt ℂ dA 0) (aDB : AnalyticAt ℂ dB 0)
    (pos : jetTruncVec N A = jetTruncVec N B) (tan : jetTruncVec N dA = jetTruncVec N dB) :
    AnalyticAt ℂ (fun ε => k5AlphaCLM (A ε) (dA ε)) 0 ∧
    AnalyticAt ℂ (fun ε => k5AlphaCLM (B ε) (dB ε)) 0 ∧
    jetTrunc N (fun ε => k5AlphaCLM (A ε) (dA ε)) = jetTrunc N (fun ε => k5AlphaCLM (B ε) (dB ε)) := by
  let f := fun ε => dA ε 0 + A ε 2 * dA ε 1
  let g := fun ε => dB ε 0 + B ε 2 * dB ε 1
  let h := fun ε => A ε 3 * dA ε 4
  let k := fun ε => B ε 3 * dB ε 4
  have a : ∀ j, AnalyticAt ℂ (fun ε => A ε j) 0 := analyticAt_pi_iff.mp aA
  have b : ∀ j, AnalyticAt ℂ (fun ε => B ε j) 0 := analyticAt_pi_iff.mp aB
  have da : ∀ j, AnalyticAt ℂ (fun ε => dA ε j) 0 := analyticAt_pi_iff.mp aDA
  have db : ∀ j, AnalyticAt ℂ (fun ε => dB ε j) 0 := analyticAt_pi_iff.mp aDB
  have af : AnalyticAt ℂ f 0 := (da 0).fun_add ((a 2).fun_mul (da 1))
  have ag : AnalyticAt ℂ g 0 := (db 0).fun_add ((b 2).fun_mul (db 1))
  have ah : AnalyticAt ℂ h 0 := (a 3).fun_mul (da 4)
  have ak : AnalyticAt ℂ k 0 := (b 3).fun_mul (db 4)
  have posEq (j : Fin 5) := congrFun pos j
  have tanEq (j : Fin 5) := congrFun tan j
  have leg (i j : Fin 5) : jetTrunc N (fun ε => A ε i * dA ε j) =
      jetTrunc N (fun ε => B ε i * dB ε j) := by
    rw [(ringJet N _ _ (a i) (da j)).2.1,(ringJet N _ _ (b i) (db j)).2.1]
    exact congrArg₂ (· * ·) (posEq i) (tanEq j)
  have eqfg : jetTrunc N f = jetTrunc N g := by
    change jetTrunc N (fun ε => dA ε 0 + A ε 2 * dA ε 1) =
      jetTrunc N (fun ε => dB ε 0 + B ε 2 * dB ε 1)
    rw [(ringJet N _ _ (da 0) ((a 2).fun_mul (da 1))).1,
      (ringJet N _ _ (db 0) ((b 2).fun_mul (db 1))).1]
    exact congrArg₂ (· + ·) (tanEq 0) (leg 2 1)
  change AnalyticAt ℂ (fun ε => f ε + h ε) 0 ∧ AnalyticAt ℂ (fun ε => g ε + k ε) 0 ∧
    jetTrunc N (fun ε => f ε + h ε) = jetTrunc N (fun ε => g ε + k ε)
  refine ⟨af.fun_add ah,ag.fun_add ak,?_⟩
  rw [(ringJet N f h af ah).1,(ringJet N g k ag ak).1,eqfg,show jetTrunc N h = jetTrunc N k from leg 3 4]

/-- Once the exact normalized contact law reads each scalar multiplier on its
actual overlap, its amplitude coefficients are determined by the stored
point map and its spatial differential. The stored inverse is read at the
same source argument. -/
private theorem storedInterchartMultiplierJets_of_contactGerms (analyticAndJets_moserVariation : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_analytic_and_jets_moser_variation) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (jetTrunc_reciprocal_mul_from_germ : T_6_jet_trunc_inv → T_6_3_jet_trunc_reciprocal_mul_from_germ)
    (ringJet : T_6_jet_trunc_ring_hom) (invJet : T_6_jet_trunc_inv)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (N : ℕ)
    (Y Z : ℂ → StoredRayTuple ℂ) (i j : K5Chart) (z : P9Pt) :
    let A := fun u : ℂ × P9Pt => storedPoint (Y u.1) i j u.2
    let B := fun u : ℂ × P9Pt => storedPoint (Z u.1) i j u.2
    let e₀ : P9Pt := Pi.single 0 1
    let q := fun (M : ℂ × P9Pt → P9Pt) ε =>
      k5AlphaCLM (M (ε,z)) (fderiv ℂ (fun w => M (ε,w)) z e₀)
    AnalyticAt ℂ A (0,z) → AnalyticAt ℂ B (0,z) →
    (∀ᶠ w in 𝓝 z, jetTruncVec N (fun ε => A (ε,w)) = jetTruncVec N (fun ε => B (ε,w))) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Y ε (.multiplier i j false) z = q A ε ∧
      Y ε (.multiplier i j false) z * Y ε (.multiplier i j true) z = 1) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Z ε (.multiplier i j false) z = q B ε ∧
      Z ε (.multiplier i j false) z * Z ε (.multiplier i j true) z = 1) →
    ∀ inv : Bool, jetTrunc N (fun ε => Y ε (.multiplier i j inv) z) =
      jetTrunc N (fun ε => Z ε (.multiplier i j inv) z) := by
  intro A B e₀ q aA aB same readY readZ
  let dA := fun ε => fderiv ℂ (fun w => A (ε,w)) z e₀
  let dB := fun ε => fderiv ℂ (fun w => B (ε,w)) z e₀
  obtain ⟨aDA,aDB,tan⟩ := analyticAndJets_moserVariation commute reads basic N z e₀ A B aA aB same
  obtain ⟨aF,aG,pull⟩ := k5AlphaEvaluationJets ringJet N
    (fun ε => A (ε,z)) (fun ε => B (ε,z)) dA dB
    (analyticAt_amplitude_slice aA) (analyticAt_amplitude_slice aB) aDA aDB same.self_of_nhds tan
  let f := fun ε => Y ε (.multiplier i j false) z
  let g := fun ε => Z ε (.multiplier i j false) z
  let h := fun ε => Y ε (.multiplier i j true) z
  let k := fun ε => Z ε (.multiplier i j true) z
  have rY : f =ᶠ[𝓝 (0 : ℂ)] q A := readY.mono fun _ e => e.1
  have rZ : g =ᶠ[𝓝 (0 : ℂ)] q B := readZ.mono fun _ e => e.1
  have fronts : jetTrunc N f = jetTrunc N g :=
    (jetTrunc_congr_germ N rY).trans (pull.trans (jetTrunc_congr_germ N rZ).symm)
  have uY := jetTrunc_reciprocal_mul_from_germ invJet N f h
    (aF.congr rY.symm) (readY.mono fun _ e => e.2)
  have uZ := jetTrunc_reciprocal_mul_from_germ invJet N g k
    (aG.congr rZ.symm) (readZ.mono fun _ e => e.2)
  intro inv
  cases inv
  · exact fronts
  · change jetTrunc N h = jetTrunc N k
    calc
      _ = jetTrunc N h * (jetTrunc N k * jetTrunc N g) := by rw [uZ,mul_one]
      _ = (jetTrunc N h * jetTrunc N f) * jetTrunc N k := by rw [fronts]; ac_rfl
      _ = jetTrunc N k := by rw [uY,one_mul]

/-- The card `T_6_3_stored_interchart_multiplier_jets_of_contact_germs`. -/
theorem S_6_3_stored_interchart_multiplier_jets_of_contact_germs_v1
    (h1 : T_6_3_analytic_and_jets_moser_variation)
    (h2 : T_6_3_analytic_at_amplitude_slice)
    (h3 : T_6_3_jet_trunc_congr_germ)
    (h4 : T_6_3_jet_trunc_reciprocal_mul_from_germ)
    (h5 : T_6_jet_trunc_ring_hom)
    (h6 : T_6_jet_trunc_inv)
    (h7 : T_6_amp_coeff_spatial_deriv)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_5_jet_coeff_basic) :
    T_6_3_stored_interchart_multiplier_jets_of_contact_germs := by
  unfold T_6_3_stored_interchart_multiplier_jets_of_contact_germs
  intro N Y Z i j z
  exact @storedInterchartMultiplierJets_of_contactGerms (fun _ _ _ => h1) h2 h3 (fun _ => h4) h5 h6 h7 h8 h9 N Y Z i j z

end ProjectiveTwistorEinsteinGerms.Cards
