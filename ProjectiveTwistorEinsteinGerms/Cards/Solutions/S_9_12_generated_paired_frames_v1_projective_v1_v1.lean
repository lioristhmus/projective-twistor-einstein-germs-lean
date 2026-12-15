module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_paired_frames_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_axis_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_inverse_edges_v1_projective_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_edge_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_charts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_intertwiner_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_generated_axis_edge_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

/-- H.1 and J.6. Use the already selected ancestor map and its fixed
fibre readings. On an actual pair choose one compact sky representative
for both tubes. Their contact multipliers cancel the middle multiplier
exactly. The resulting standard phase changes the angle with height one,
with the original signed half-canonical root. The same generated operator
and its actual inverse act on open cones containing the two moving axes. -/
private def T_9_12_generated_axis_edge_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := H1PassiveParameterV1 k
    let M := Ω ×ˢ ball (0 : ℂ) v.Re
    let U := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ B.D.chart i}
    let Z := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
    let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let d := fun (a b : Bool) (q t : ℂ) => if a = b then t else -(q^2) * t
    let H := fun (σ τ : P1P1Chart) (x : P9Pt) =>
      ![x 0, p1FactorCoord σ.1 τ.1 (x 1), d σ.1 τ.1 (x 1) (x 2),
        d σ.2 τ.2 (x 4) (x 3), p1FactorCoord σ.2 τ.2 (x 4)]
    ∀ p, ∀ hp : p ∈ Ω,
      let μ : E := (p,1)
      let out := pick.operator a ha u v p hp
      let O := out.tuple
      let S := B.ray p 1
      let y := fun i w => atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 w) i
      ∀ r : Fin out.n → K5Chart,
      let F := fun i j (ν : E) => storedPoint (B.Y ν.1 ν.2) (r i) (r j)
      let C := fun i j (ν : E) => B.Y ν.1 ν.2 (.multiplier (r i) (r j) false)
      let f := fun i j ν => f1ContactSymplect (F i j ν) (C i j ν)
      let op := fun i j (ν : E) => D.op (r i) (r j) (ν.2,ν.1)
      (∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i →
        AtlasSame S.2.1 S.2.2.1 (r i, atlasCoord O.phiY (O.Q 0 a b z) i)
          (S.2.2.2.2.2.1 0 a b z)) →
      (∀ i j, O.OOp i j ⊆ D.O (r i) (r j)) →
      (∀ i j, EqOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (f i j μ) (O.OOp i j)) →
      (∀ i j, O.phiOp i j = op i j μ) →
      (∀ i j x a b z, O.rootTrans i j x a b z =
        h4P1RootTrans (O.modPatch i) (O.modPatch j) (p1p1Coord (a,b) (O.modPatch i) z)) →
      ∀ i j (q₀ : H3ModQ),
      let σ := O.modPatch i
      let τ := O.modPatch j
      let χ := h912OldAngleV1 σ τ
      let χ' := h912OldAngleV1 τ σ
      let b := fun q : H3ModQ => (q 0,q 1)
      let R := fun q : H3ModQ => h4P1RootTrans σ τ (b q)
      (b q₀,(1 : ℂ)) ∈ O.modDom 0 i →
      (b (χ q₀),(1 : ℂ)) ∈ O.modDom 0 j →
      P1P1Same σ.1 σ.2 (b q₀) τ.1 τ.2 (b (χ q₀)) →
      let valid := fun (I : K5Chart) (z : ℂ × ℂ) =>
        P1P1Same σ.1 σ.2 (b q₀) I.2 I.1 z ∧ P1P1Same τ.1 τ.2 (b (χ q₀)) I.2 I.1 z ∧
        ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1
      (∃ I z, valid I z) ∧ ∀ I z, valid I z →
      let γ := (I.2,I.1)
      let K := fun l x => J (H (O.modPatch l) γ x)
      let Φ := fun l (ν : E) x => storedPoint (B.Y ν.1 ν.2) I (r l) (K l x)
      let G := fun l (ν : E) x => H γ (O.modPatch l) (L (storedPoint (B.Y ν.1 ν.2) (r l) I x))
      let c := fun l (ν : E) x => B.Y ν.1 ν.2 (.multiplier I (r l) false) (K l x)
      let ψ := fun l ν => f1ContactSymplect (Φ l ν) (c l ν)
      let ξ := fun l ν => f1ContactSymplect (G l ν) (fun y => (c l ν (G l ν y))⁻¹)
      let pt := fun l ν q t => ψ l ν (h1ChosenStraighteningAxisV1 q t)
      K i (Z q₀) = ![0,0,z.1,0,z.2] ∧ K j (Z (χ q₀)) = ![0,0,z.1,0,z.2] ∧
      O.phiOp i j = op i j μ ∧ O.phiOp j i = op j i μ ∧
      ∃ (Δ : Set E) (V W : Set F1PhasePt) (δ ρ : ℝ),
        let N := ball μ δ
        let X := ball q₀ ρ
        let Y := χ '' X
        IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ M ∧ V ⊆ D.O (r j) (r i) ∧ W ⊆ D.O (r i) (r j) ∧
        h912InverseEdgeV1 Δ (U (r j)) (D.O_par (r i) (r j)) V W
          (f i j) (f j i) (op i j) (op j i) ∧
        0 < δ ∧ 0 < ρ ∧ N ⊆ Δ ∧ IsOpen Y ∧ IsPreconnected Y ∧ χ q₀ ∈ Y ∧
        AnalyticOnNhd ℂ χ X ∧ AnalyticOnNhd ℂ χ' Y ∧
        LeftInvOn χ' χ X ∧ LeftInvOn χ χ' Y ∧
        AnalyticOnNhd ℂ (fun x : E × H3ModQ => χ x.2) (N ×ˢ X) ∧
        AnalyticOnNhd ℂ (fun x : E × H3ModQ => χ' x.2) (N ×ˢ Y) ∧
        AnalyticOnNhd ℂ (fun x : E × H3ModQ => R x.2) (N ×ˢ X) ∧
        ∀ q ∈ X,
          P1P1Same σ.1 σ.2 (b q) τ.1 τ.2 (b (χ q)) ∧
          O.rootTrans i j 0 σ.1 σ.2 (b q) = R q ∧ R q ≠ 0 ∧
          R q ^ 2 =
            (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
             fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0]) ∧
          K i (Z q) = K j (Z (χ q)) ∧
          Φ i μ (Z q) = y i (b q) ∧ Φ j μ (Z (χ q)) = y j (b (χ q)) ∧
          (∀ t : ℂ, t ≠ 0 →
            (b q,t) ∈ O.modDom 0 i ∧ (b (χ q),t) ∈ O.modDom 0 j ∧
            f1ContactToPhase (y i (b q)) t ∈ O.OOp i j ∧
            f1ContactToPhase (y j (b (χ q))) t ∈ O.OOp j i) ∧
          ∀ ν ∈ N,
            let a₁ := c i ν (Z q)
            let a₂ := c j ν (Z (χ q))
            let a₁₂ := C i j ν (Φ i ν (Z q))
            a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁₂ ≠ 0 ∧ a₁₂ * a₁ = a₂ ∧
            a₂ * (a₁₂⁻¹ * a₁⁻¹) = 1 ∧ F i j ν (Φ i ν (Z q)) = Φ j ν (Z (χ q)) ∧
            ∀ t : ℂ, t ≠ 0 →
              pt i ν q t ∈ W ∧ pt j ν (χ q) t ∈ V ∧
              pt i ν q t ∈ O.OOp i j ∧ pt j ν (χ q) t ∈ O.OOp j i ∧
              f i j ν (pt i ν q t) = pt j ν (χ q) t ∧
              f j i ν (pt j ν (χ q) t) = pt i ν q t ∧
              ξ j ν (f i j ν (pt i ν q t)) = h1ChosenStraighteningAxisV1 (χ q) t ∧
              ξ i ν (f j i ν (pt j ν (χ q) t)) = h1ChosenStraighteningAxisV1 q t
end

-- Proof adapted from S_9_12_generated_axis_edge_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

-- Use the actual two directions of the half-canonical transition.
private theorem angle_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext i
  fin_cases i <;> rfl

private def angleDomain (σ τ : P1P1Chart) : Set H3ModQ :=
  {q | (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)}

private theorem angle_open (σ τ : P1P1Chart) : IsOpen (angleDomain σ τ) := by
  have h (a b : Bool) (i : Fin 2) : IsOpen {q : H3ModQ | a ≠ b → q i ≠ 0} := by
    by_cases he : a = b
    · simp [he]
    · simpa [he] using (isOpen_ne.preimage (continuous_apply i) :
        IsOpen {q : H3ModQ | q i ≠ 0})
  exact (h σ.1 τ.1 0).inter (h σ.2 τ.2 1)

private theorem angle_an (σ τ : P1P1Chart) :
    AnalyticOnNhd ℂ (h912OldAngleV1 σ τ) (angleDomain σ τ) := by
  intro q hq
  have h (a b : Bool) (i : Fin 2) (hi : a ≠ b → q i ≠ 0) :
      AnalyticAt ℂ (fun v : H3ModQ => p1FactorCoord a b (v i)) q := by
    have hp : AnalyticAt ℂ (fun v : H3ModQ => v i) q :=
      (ContinuousLinearMap.proj (R := ℂ) i).analyticAt q
    by_cases he : a = b
    · simp only [p1FactorCoord, ite_eq_left he]
      exact hp
    · simp only [p1FactorCoord, ite_eq_right he]
      exact hp.inv (hi he)
  apply analyticAt_pi_iff.mpr
  intro l
  fin_cases l
  · exact h _ _ 0 hq.1
  · exact h _ _ 1 hq.2

private theorem angle_maps (σ τ : P1P1Chart) :
    MapsTo (h912OldAngleV1 σ τ) (angleDomain σ τ) (angleDomain τ σ) := by
  intro q hq
  constructor
  · intro h
    change p1FactorCoord σ.1 τ.1 (q 0) ≠ 0
    simpa [p1FactorCoord, Ne.symm h] using hq.1 (Ne.symm h)
  · intro h
    change p1FactorCoord σ.2 τ.2 (q 1) ≠ 0
    simpa [p1FactorCoord, Ne.symm h] using hq.2 (Ne.symm h)

private theorem angle_cancel (σ τ : P1P1Chart) (q : H3ModQ) :
    h912OldAngleV1 τ σ (h912OldAngleV1 σ τ q) = q := by
  have e (a b : Bool) (z : ℂ) : p1FactorCoord b a (p1FactorCoord a b z) = z := by
    by_cases h : a = b
    · simp [p1FactorCoord, h]
    · simp [p1FactorCoord, h, Ne.symm h]
  funext i
  fin_cases i
  · exact e _ _ _
  · exact e _ _ _
private lemma samePoint {σ τ : P1P1Chart} {q : H3ModQ} (hq : q ∈ angleDomain σ τ) :
    let z := h912OldAngleV1 σ τ q
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (z 0,z 1) := by
  change P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (p1p1Coord σ τ (q 0,q 1))
  constructor
  · by_cases h : σ.1 = τ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, hq.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, hq.2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private def halfFactor (a b : Bool) (z : ℂ) := if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹

private lemma oneFactor (a b : Bool) (i : Fin 2) (q : H3ModQ) (h : a ≠ b → q i ≠ 0) :
    AnalyticAt ℂ (fun w : H3ModQ => halfFactor a b (w i)) q ∧
    halfFactor a b (q i) ≠ 0 ∧
    ∀ v : H3ModQ, fderiv ℂ (fun w : H3ModQ => p1FactorCoord a b (w i)) q v =
      (halfFactor a b (q i)) ^ 2 * v i := by
  let L : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have ha : AnalyticAt ℂ (fun w : H3ModQ => w i) q := L.analyticAt q
  have hp : HasFDerivAt (fun w : H3ModQ => w i) L q := L.hasFDerivAt
  by_cases he : a = b
  · simp only [p1FactorCoord,halfFactor,ite_eq_left he,one_pow,one_mul]
    exact ⟨analyticAt_const,one_ne_zero,fun v => by rw [hp.fderiv]; rfl⟩
  · have hn := h he
    simp only [p1FactorCoord,halfFactor,ite_eq_right he]
    have hP (u : Bool) : h4P1Phase u ≠ 0 := by cases u <;> simp [h4P1Phase,Complex.I_ne_zero]
    have hSq : (h4P1Phase a / h4P1Phase b) ^ 2 = -1 := by
      rw [div_pow]
      cases a <;> cases b <;> simp [h4P1Phase,Complex.I_sq] at he ⊢
    refine ⟨analyticAt_const.mul (ha.inv hn),mul_ne_zero (div_ne_zero (hP _) (hP _)) (inv_ne_zero hn),?_⟩
    intro v
    have hd : HasFDerivAt (fun w : H3ModQ => (w i)⁻¹) ((-(q i ^ 2)⁻¹) • L) q :=
      (hasDerivAt_inv hn).comp_hasFDerivAt q hp
    rw [hd.fderiv]
    change (-(q i ^ 2)⁻¹) * v i = _
    rw [mul_pow,hSq,inv_pow,neg_one_mul]

private def jacRoot (σ τ : P1P1Chart) (q : H3ModQ) :=
  halfFactor σ.1 τ.1 (q 0) * halfFactor σ.2 τ.2 (q 1)

private lemma angularJacobian {σ τ : P1P1Chart} {q : H3ModQ} (hq : q ∈ angleDomain σ τ) :
    let χ := h912OldAngleV1 σ τ
    let J := jacRoot σ τ
    AnalyticAt ℂ J q ∧ J q ≠ 0 ∧
      J q ^ 2 =
        (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
         fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]) := by
  intro χ J
  obtain ⟨ha,hne,hf⟩ := oneFactor σ.1 τ.1 0 q hq.1
  obtain ⟨hb,hn',hg⟩ := oneFactor σ.2 τ.2 1 q hq.2
  refine ⟨ha.mul hb,mul_ne_zero hne hn',?_⟩
  have e (v : H3ModQ) : fderiv ℂ (fun w => χ w 0) q v =
      (halfFactor σ.1 τ.1 (q 0)) ^ 2 * v 0 := hf v
  have d (v : H3ModQ) : fderiv ℂ (fun w => χ w 1) q v =
      (halfFactor σ.2 τ.2 (q 1)) ^ 2 * v 1 := hg v
  simp [e,d,J,jacRoot,mul_pow]

private lemma imageOpen {χ χ' : H3ModQ → H3ModQ} {W Z X : Set H3ModQ}
    (hZ : IsOpen Z) (hc : ContinuousOn χ' Z) (hm : MapsTo χ W Z)
    (hL : LeftInvOn χ' χ W) (hR : LeftInvOn χ χ' Z) (hx : X ⊆ W)
    (ho : IsOpen X) : IsOpen (χ '' X) := by
  have e : χ '' X = Z ∩ χ' ⁻¹' X := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hm (hx hq),show χ' (χ q) ∈ X by rw [hL (hx hq)]; exact hq⟩
    · intro hz
      exact ⟨χ' z,hz.2,hR hz.1⟩
  rw [e]
  exact hc.isOpen_inter_preimage hZ ho

-- The fixed exchange of the generated sky, in the (1,4) base variables.
private def gsJ (z : P9Pt) : P9Pt := ![z 0 + z 1 * z 2, -z 2, z 1, z 3, z 4]
private def gsY (w : ℂ × ℂ) : P9Pt := ![0, 0, w.1, 0, w.2]
private def gsZ (q : H3ModQ) : P9Pt := ![0,q 0,0,0,q 1]

private def gsD (a b : Bool) (q t : ℂ) := if a = b then t else -(q^2) * t

private def gsH (σ τ : P1P1Chart) (x : P9Pt) : P9Pt :=
  ![x 0, p1FactorCoord σ.1 τ.1 (x 1), gsD σ.1 τ.1 (x 1) (x 2),
    gsD σ.2 τ.2 (x 4) (x 3), p1FactorCoord σ.2 τ.2 (x 4)]
private def gsK (σ τ : P1P1Chart) := gsJ ∘ gsH σ τ

private theorem gsAxis (σ τ : P1P1Chart) (q : H3ModQ) :
    gsK σ τ (gsZ q) = gsY (p1p1Coord σ τ (q 0,q 1)) := by
  funext i
  fin_cases i <;> simp [gsK,gsZ,gsJ,gsH,gsD,gsY,p1p1Coord]

private theorem gs_lift_analytic (u : P9Pt × ℂ) :
    AnalyticAt ℂ (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) u := by
  have hy (i : Fin 5) : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.1 i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt u.1).comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.2) u := analyticAt_snd
  unfold f1ContactToPhase
  refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
  · fin_cases i
    · exact hy 0
    · exact hy 1
    · exact hy 4
  · fin_cases i
    · exact ht
    · exact ht.mul (hy 2)
    · exact ht.mul (hy 3)

private theorem gsPhase (q : H3ModQ) (t : ℂ) :
    f1PhaseToContact (h1ChosenStraighteningAxisV1 q t) = gsZ q := by
  funext i
  fin_cases i <;> simp [gsZ,f1PhaseToContact,h1ChosenStraighteningAxisV1]
private theorem pull912_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma commonAxis (σ τ γ : P1P1Chart) (q : H3ModQ) :
    gsK σ γ (gsZ q) = gsK τ γ (gsZ (h912OldAngleV1 σ τ q)) := by
  have e (a b c : Bool) (z : ℂ) :
      p1FactorCoord a c z = p1FactorCoord b c (p1FactorCoord a b z) := by
    cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]
  rw [gsAxis,gsAxis]
  exact congrArg gsY (Prod.ext (e σ.1 τ.1 γ.1 (q 0)) (e σ.2 τ.2 γ.2 (q 1)))

private lemma liftAxis (F : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : H3ModQ) (t : ℂ) :
    f1ContactSymplect F c (h1ChosenStraighteningAxisV1 q t) =
      f1ContactToPhase (F (gsZ q)) ((c (gsZ q))⁻¹ * t) := by
  rw [f1ContactSymplect,gsPhase]
  rfl

private lemma phaseProduct (F : P9Pt → P9Pt) (C : P9Pt → ℂ) (y z : P9Pt)
    (a b t : ℂ) (hy : F y = z) (hc : C y * a = b) (ha : a ≠ 0) (ht : t ≠ 0) :
    f1ContactSymplect F C (f1ContactToPhase y (a⁻¹ * t)) = f1ContactToPhase z (b⁻¹ * t) := by
  unfold f1ContactSymplect
  rw [pull912_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero ha) ht),hy]
  change f1ContactToPhase z ((C y)⁻¹ * (a⁻¹ * t)) = _
  rw [← mul_assoc, ← mul_inv, hc]

private lemma leftAxis (F G : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : H3ModQ)
    (h : G (F (gsZ q)) = gsZ q) (hn : c (gsZ q) ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect G (fun y => (c (G y))⁻¹)
      (f1ContactSymplect F c (h1ChosenStraighteningAxisV1 q t)) =
      h1ChosenStraighteningAxisV1 q t := by
  rw [liftAxis, f1ContactSymplect,
    pull912_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hn) ht),h,inv_inv]
  change f1ContactToPhase (gsZ q) (c (gsZ q) * ((c (gsZ q))⁻¹ * t)) = _
  rw [mul_inv_cancel_left₀ hn]
  simp [gsZ,f1ContactToPhase,h1ChosenStraighteningAxisV1]

private lemma axisCone {W : Set F1PhasePt} (hc : f1IsConic W)
    (F : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : H3ModQ)
    (h : f1ContactSymplect F c (h1ChosenStraighteningAxisV1 q 1) ∈ W) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect F c (h1ChosenStraighteningAxisV1 q t) ∈ W := by
  rw [liftAxis] at h ⊢
  have he (y : P9Pt) (a b : ℂ) :
      ((f1ContactToPhase y (a * 1)).1,b • (f1ContactToPhase y (a * 1)).2) =
      f1ContactToPhase y (a * b) := by
    refine Prod.ext rfl (funext ?_)
    intro l
    fin_cases l <;> simp [f1ContactToPhase,mul_left_comm,mul_comm,mul_assoc]
  rw [← he]
  exact hc _ h t ht

-- The overlap from the two model readings is obtained by going back
-- to the common chart, then out to the second label in the ray atlas.
private lemma rayTriangle {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ} (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    (ν : H1PassiveParameterV1 k) (hp : ν.1 ∈ B.nearby) (ht : ν.2 ∈ closedBall (0 : ℂ) B.Tc)
    (I i j : K5Chart) (z y y' : P9Pt) (a₁ a₂ : ℂ) :
    let S := B.ray ν.1 ν.2
    let F := storedPoint (B.Y ν.1 ν.2) i j
    let C := B.Y ν.1 ν.2 (.multiplier i j false)
    z ∈ S.2.1 I i → S.2.2.1 I i z = y → S.2.2.2.2.1 I i z = a₁ →
    z ∈ S.2.1 I j → S.2.2.1 I j z = y' → S.2.2.2.2.1 I j z = a₂ →
    C y ≠ 0 ∧ C y * a₁ = a₂ ∧ F y = y' := by
  intro S F C hi ei ci hj ej cj
  obtain ⟨_,_,_,_,hGeom,_,_,_,hRay,_⟩ := hB.1.2.2.2.2.2.2.2.2 ν.1 hp ν.2 ht
  have hA : IsHoloAtlas 5 S.1 S.2.1 S.2.2.1 := hGeom.2.2.2.2.2.2.2.1
  have hRead := hGeom.2.2.2.2.2.2.2.2.2
  have hBundle : IsHoloLineBundle S.1 S.2.1 S.2.2.1 S.2.2.2.2.1 := hRay.1.1.2.1.1
  have hy := (hA.2.2.2.2.2.2.1 i I j _ (hA.2.2.2.2.1 I i hi)
    (by rw [hA.2.2.2.2.2.1 I i z hi]; exact hj)).1
  rw [ei] at hy
  have hy' : S.2.2.1 I i z ∈ S.2.1 i j := by rwa [ei]
  have hw := (hA.2.2.2.2.2.2.1 I i j z hi hy').2
  have hc := hBundle.2.2 I i j z hi hy'
  rw [ei, ej, (hRead i j y hy).1] at hw
  rw [ei, ci, cj, (hRead i j y hy).2.1] at hc
  exact ⟨left_ne_zero_of_mul_eq_one (hRead i j y hy).2.2.1,hc,hw⟩

private lemma centerMem {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 Λ O) (hm : OpIsLocallyStandardModuleAtV2 O 0)
    (i j : ι) (w z : ℂ × ℂ)
    (hi : (w,(1 : ℂ)) ∈ O.modDom 0 i) (hj : (z,(1 : ℂ)) ∈ O.modDom 0 j)
    (he : P1P1Same (O.modPatch i).1 (O.modPatch i).2 w (O.modPatch j).1 (O.modPatch j).2 z)
    (t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 w) i) t ∈
      O.OOp i j := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hQ : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hEq := hQ.1 _ _ _ _ _ _ he
  have hIn := (hm.2.1 j z 1).mp hj
  obtain ⟨_,hW,_,hAll⟩ := h.2.2.2.2.2.2.2.2.1
  exact (hAll 0 (mem_of_mem_nhds hW) _ _ w t ht).2.1 i j ((hm.2.1 i w 1).mp hi).2
    (hA.2.2.2.2.2.2.1 _ _ j _ hEq.1 (by rw [hEq.2]; exact hIn.2)).1

private lemma phaseContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → P9Pt → P9Pt} {c : E → P9Pt → ℂ} {μ : E} {q : H3ModQ}
    (hf : AnalyticAt ℂ (fun x : E × P9Pt => F x.1 x.2) (μ,gsZ q))
    (hc : AnalyticAt ℂ (fun x : E × P9Pt => c x.1 x.2) (μ,gsZ q))
    (hn : c μ (gsZ q) ≠ 0) :
    ContinuousAt (fun x : E × H3ModQ =>
      f1ContactSymplect (F x.1) (c x.1) (h1ChosenStraighteningAxisV1 x.2 1)) (μ,q) := by
  have hZ : Continuous gsZ := continuous_pi fun i => by fin_cases i <;> simp [gsZ] <;> fun_prop
  have hz : ContinuousAt (fun x : E × H3ModQ => (x.1,gsZ x.2)) (μ,q) :=
    (continuous_fst.prodMk (hZ.comp continuous_snd)).continuousAt
  have hF : ContinuousAt (fun x : E × H3ModQ => F x.1 (gsZ x.2)) (μ,q) :=
    hf.continuousAt.comp' (f := fun x : E × H3ModQ => (x.1,gsZ x.2)) hz
  have hC : ContinuousAt (fun x : E × H3ModQ => c x.1 (gsZ x.2)) (μ,q) :=
    hc.continuousAt.comp' (f := fun x : E × H3ModQ => (x.1,gsZ x.2)) hz
  have hI : ContinuousAt (fun x : E × H3ModQ => (c x.1 (gsZ x.2))⁻¹) (μ,q) :=
    hC.inv₀ hn
  simp only [liftAxis,mul_one]
  exact (gs_lift_analytic _).continuousAt.comp'
    (f := fun x : E × H3ModQ => (F x.1 (gsZ x.2), (c x.1 (gsZ x.2))⁻¹)) (hF.prodMk hI)

-- First identify the common model angle. Keep r throughout. Obtain
-- the moving comparison by the ray cocycle and shrink once for both
-- open conic operator domains. Extend from height one by conicity.
private theorem S_9_12_generated_axis_edge_v1_projective_v1_v1
    (gen : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (charts : T_9_12_generated_axis_chart_v1_projective_v1)
    (edges : T_9_12_generated_inverse_edges_v1_projective_v1) : T_9_12_generated_axis_edge_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E M U Z J L d H p hp μ out O S y r F C f op
    hr hOS hPhase hOp hRoot i j q₀ σ τ χ χ' b R hi hj he valid
  obtain ⟨hΩ,_,hΩB,_,hμ,_,_,_,_,_,_,_,_,hAt⟩ := gen src a ha u v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hInd,_⟩ := hAt p hp
  have hInd0 := hInd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,hN,_,hMod,_⟩,_⟩ := hInd0
  have hO : OpIsLocallyStandardModuleAtV2 O 0 := hMod _ (mem_of_mem_nhds hN)
  have fits : ∀ l w, (w,(1 : ℂ)) ∈ O.modDom 0 l →
      AtlasSame S.2.1 S.2.2.1 (r l,y l w) (S.2.2.2.2.2.1 0 (O.modPatch l).1 (O.modPatch l).2 w) :=
    fun l w hw => hr _ _ w l ((hO.2.1 l w 1).mp hw).2
  have hCh := (charts src a ha u v p hp).2 r fits
  constructor
  · obtain ⟨I,z,hs,h1,h2⟩ := (hCh i _ hi).1
    exact ⟨I,z,hs,⟨skySpinP1Same_trans (skySpinP1Same_symm he.1) hs.1,
      skySpinP1Same_trans (skySpinP1Same_symm he.2) hs.2⟩,h1,h2⟩
  intro I z hv γ K Φ G c ψ ξ pt
  have side (l : Fin out.n) (q : H3ModQ) (hq : (b q,(1 : ℂ)) ∈ O.modDom 0 l)
      (hz : P1P1Same (O.modPatch l).1 (O.modPatch l).2 (b q) I.2 I.1 z) :
      K l (Z q) = ![0,0,z.1,0,z.2] ∧
      ContinuousAt (fun x : E × H3ModQ => pt l x.1 x.2 1) (μ,q) ∧
      ∀ᶠ x : E × H3ModQ in 𝓝 (μ,q),
        let ν := x.1
        let w := x.2
        let A := B.ray ν.1 ν.2
        let t := Z w
        (b w,(1 : ℂ)) ∈ O.modDom 0 l ∧ Φ l μ t = y l (b w) ∧
        K l t ∈ A.2.1 I (r l) ∧ A.2.2.1 I (r l) (K l t) = Φ l ν t ∧
        A.2.2.2.2.1 I (r l) (K l t) = c l ν t ∧ c l ν t ≠ 0 ∧
        G l ν (Φ l ν t) = t := by
    have h := (hCh l (q 0,q 1) hq).2 I z ⟨hz,hv.2.2⟩
    obtain ⟨_,hK,_,A,ρ,oA,mA,hρ,hΦ,_,hc,hn,_,_,_,_,hRay,_,hg⟩ := h
    have eq : (![q 0,q 1] : H3ModQ) = q := angle_eta q
    rw [eq] at hK hΦ hc hn hRay hg
    have hbase : (μ,Z q) ∈ A ×ˢ ball (Z q) ρ := ⟨mA,mem_ball_self hρ⟩
    refine ⟨hK,phaseContinuous (F := Φ l) (c := c l) (hΦ _ hbase) (hc _ hbase) hn,?_⟩
    have h1 : ContinuousAt (Prod.fst : E × H3ModQ → E) (μ,q) := continuousAt_fst
    have h2 : ContinuousAt (Prod.snd : E × H3ModQ → H3ModQ) (μ,q) := continuousAt_snd
    filter_upwards [h1.eventually (oA.eventually_mem mA),h2.eventually hg] with x hx hw
    obtain ⟨ht,hm,_,_,_,_,hy,_⟩ := hw
    exact ⟨hm,hy,hRay _ hx _ ht⟩
  obtain ⟨hKi,ci,gi⟩ := side i q₀ hi hv.1
  obtain ⟨hKj,cj,gj⟩ := side j (χ q₀) hj hv.2.1
  refine ⟨hKi,hKj,hOp i j,hOp j i,?_⟩
  have hD : q₀ ∈ angleDomain σ τ :=
    ⟨fun h => he.1.elim (fun h' => (h h'.1).elim) (fun h' => h'.2.1),
     fun h => he.2.elim (fun h' => (h h'.1).elim) (fun h' => h'.2.1)⟩
  have hχ : ContinuousAt χ q₀ := (angle_an σ τ q₀ hD).continuousAt
  have pair : ContinuousAt (fun x : E × H3ModQ => (x.1,χ x.2)) (μ,q₀) :=
    continuousAt_fst.prodMk (hχ.comp' (f := Prod.snd) (x := (μ,q₀)) continuousAt_snd)
  have sideJ := pair.eventually gj
  have cj' : ContinuousAt (fun x : E × H3ModQ => pt j x.1 (χ x.2) 1) (μ,q₀) :=
    cj.comp' (f := fun x : E × H3ModQ => (x.1,χ x.2)) pair
  have ini : μ ∈ M := ⟨hp,(hμ p hp).1⟩
  have hM : IsOpen M := hΩ.prod isOpen_ball
  obtain ⟨_,_,_,_,_,_,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hRe : v.Re < B.Tc := by
    have he' : B.Tc = u.Tc := hTc
    rw [he']
    exact (lt_mul_of_one_lt_left (lt_trans zero_lt_one v.e_lt) v.s_lt).trans v.prod_lt
  have hK (q : H3ModQ) : K i (Z q) = K j (Z (χ q)) := commonAxis σ τ γ q
  have germ : ∀ᶠ x : E × H3ModQ in 𝓝 (μ,q₀),
      let ν := x.1
      let q := x.2
      let a₁ := c i ν (Z q)
      let a₂ := c j ν (Z (χ q))
      let a₁₂ := C i j ν (Φ i ν (Z q))
      q ∈ angleDomain σ τ ∧
      (b q,(1 : ℂ)) ∈ O.modDom 0 i ∧ (b (χ q),(1 : ℂ)) ∈ O.modDom 0 j ∧
      Φ i μ (Z q) = y i (b q) ∧ Φ j μ (Z (χ q)) = y j (b (χ q)) ∧
      a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁₂ ≠ 0 ∧ a₁₂ * a₁ = a₂ ∧
      F i j ν (Φ i ν (Z q)) = Φ j ν (Z (χ q)) ∧
      ∀ t : ℂ, t ≠ 0 →
        f i j ν (pt i ν q t) = pt j ν (χ q) t ∧
        ξ i ν (pt i ν q t) = h1ChosenStraighteningAxisV1 q t ∧
        ξ j ν (pt j ν (χ q) t) = h1ChosenStraighteningAxisV1 (χ q) t := by
    filter_upwards [gi,sideJ,(hM.prod (angle_open σ τ)).eventually_mem ⟨ini,hD⟩] with x h1 h2 hx
    intro ν q a₁ a₂ a₁₂
    obtain ⟨mi,yi,ri,ei,hi',ni,li⟩ := h1
    obtain ⟨mj,yj,rj,ej,hj',nj,lj⟩ := h2
    have eq := hK q
    have ht : ν.2 ∈ closedBall (0 : ℂ) B.Tc := ball_subset_closedBall (ball_subset_ball hRe.le hx.1.2)
    have hTri := rayTriangle hNorm ν (hΩB hx.1.1) ht I (r i) (r j) (K i (Z q))
      (Φ i ν (Z q)) (Φ j ν (Z (χ q))) a₁ a₂ ri ei hi'
      (by rw [eq]; exact rj) (by rw [eq]; exact ej) (by rw [eq]; exact hj')
    obtain ⟨nn,ec,ef⟩ := hTri
    refine ⟨hx.2,mi,mj,yi,yj,ni,nj,nn,ec,ef,?_⟩
    intro t ht'
    refine ⟨?_,leftAxis (Φ i ν) (G i ν) (c i ν) q li ni ht',
      leftAxis (Φ j ν) (G j ν) (c j ν) (χ q) lj nj ht'⟩
    have eF : F i j ν (Φ i ν (Z q)) = Φ j ν (Z (χ q)) := ef
    have ec' : a₁₂ * a₁ = a₂ := ec
    have h₁ : a₁ ≠ 0 := ni
    change f i j ν (ψ i ν _) = ψ j ν _
    rw [show ψ i ν (h1ChosenStraighteningAxisV1 q t) =
          f1ContactToPhase (Φ i ν (Z q)) (a₁⁻¹ * t) from liftAxis (Φ i ν) (c i ν) q t,
        show ψ j ν (h1ChosenStraighteningAxisV1 (χ q) t) =
          f1ContactToPhase (Φ j ν (Z (χ q))) (a₂⁻¹ * t) from liftAxis (Φ j ν) (c j ν) (χ q) t]
    exact phaseProduct (F i j ν) (C i j ν) (Φ i ν (Z q)) (Φ j ν (Z (χ q)))
      a₁ a₂ t eF ec' h₁ ht'
  obtain ⟨_,_,_,yi0,_,ni0,_,_,_,_,axes⟩ := germ.self_of_nhds
  have xi : pt i μ q₀ 1 ∈ O.OOp i j := by
    have hy : Φ i μ (Z q₀) = y i (b q₀) := yi0
    rw [show pt i μ q₀ 1 = f1ContactToPhase (Φ i μ (Z q₀)) ((c i μ (Z q₀))⁻¹ * 1)
      from liftAxis (Φ i μ) (c i μ) q₀ 1,hy]
    exact centerMem hInd hO i j _ _ hi hj he _ (mul_ne_zero (inv_ne_zero ni0) one_ne_zero)
  have ef0 : f i j μ (pt i μ q₀ 1) = pt j μ (χ q₀) 1 := (axes 1 one_ne_zero).1
  have xj : pt j μ (χ q₀) 1 ∈ O.OOp j i := by
    rw [← ef0, ← hPhase i j xi]
    exact (hInd.2.2.2.2.2.1 i j).2 xi
  obtain ⟨_,_,hs,_,_,_,_,atPoint⟩ := edges src a ha u v (r i) (r j)
  obtain ⟨Δ,V,W,oΔ,mΔ,sΔ,sV,sW,mV,mW,edge⟩ :=
    atPoint μ ini _ (hOS i j xi) (by change f i j μ _ ∈ _; rw [ef0]; exact hOS j i xj)
  change f i j μ (pt i μ q₀ 1) ∈ V at mV
  rw [ef0] at mV
  have ho := hInd.1.2.1 i j
  have ho' := hInd.1.2.1 j i
  have x1 : ∀ᶠ x : E × H3ModQ in 𝓝 (μ,q₀), pt i x.1 x.2 1 ∈ W ∩ O.OOp i j :=
    ci.eventually ((edge.innerOpen.inter ho.1).eventually_mem ⟨mW,xi⟩)
  have x2 : ∀ᶠ x : E × H3ModQ in 𝓝 (μ,q₀), pt j x.1 (χ x.2) 1 ∈ V ∩ O.OOp j i :=
    cj'.eventually ((edge.rev.tgtOpen.inter ho'.1).eventually_mem ⟨mV,xj⟩)
  have par : ∀ᶠ x : E × H3ModQ in 𝓝 (μ,q₀), x.1 ∈ Δ :=
    continuousAt_fst.eventually (oΔ.eventually_mem mΔ)
  obtain ⟨ρ,hρ,hbox⟩ := Metric.eventually_nhds_iff.mp (par.and (germ.and (x1.and x2)))
  let N := ball μ ρ
  let X := ball q₀ ρ
  let Y := χ '' X
  have box (ν : E) (hn : ν ∈ N) (q : H3ModQ) (hq : q ∈ X) :=
    @hbox (ν,q) (by rw [Prod.dist_eq]; exact max_lt hn hq)
  have mX : q₀ ∈ X := mem_ball_self hρ
  have mN : μ ∈ N := mem_ball_self hρ
  have sub : N ⊆ Δ := fun ν hn => (box ν hn q₀ mX).1
  have sX : X ⊆ angleDomain σ τ := fun q hq => (box μ mN q hq).2.1.1
  have sY : Y ⊆ angleDomain τ σ := (Set.image_mono (f := χ) sX).trans (angle_maps σ τ).image_subset
  have an : AnalyticOnNhd ℂ χ X := (angle_an σ τ).mono sX
  have an' : AnalyticOnNhd ℂ χ' Y := (angle_an τ σ).mono sY
  have oY : IsOpen Y := imageOpen (angle_open τ σ) (angle_an τ σ).continuousOn
    (angle_maps σ τ) (fun q _ => angle_cancel σ τ q) (fun q _ => angle_cancel τ σ q)
    sX isOpen_ball
  have cX : IsPreconnected X := (convex_ball q₀ ρ).isPreconnected
  refine ⟨Δ,V,W,ρ,ρ,?_⟩
  intro _ _ _
  refine ⟨oΔ,mΔ,sΔ,sV,sW,edge,hρ,hρ,sub,oY,cX.image χ an.continuousOn,⟨q₀,mX,rfl⟩,
    an,an',fun q _ => angle_cancel σ τ q,fun q _ => angle_cancel τ σ q,
    fun x hx => (an x.2 hx.2).comp analyticAt_snd,
    fun x hx => (an' x.2 hx.2).comp analyticAt_snd,?_,?_⟩
  · intro x hx
    have aR : AnalyticAt ℂ R x.2 := (angularJacobian (sX hx.2)).1
    exact aR.comp analyticAt_snd
  intro q hq
  obtain ⟨_,mi,mj,yi,yj,_⟩ := (box μ mN q hq).2.1
  have same := samePoint (sX hq)
  have signed : O.rootTrans i j 0 σ.1 σ.2 (b q) = R q := by
    rw [hRoot]
    change h4P1RootTrans σ τ (p1p1Coord σ σ (b q)) = _
    simp [p1p1Coord,p1FactorCoord,R]
  obtain ⟨_,nr,jac⟩ := angularJacobian (sX hq)
  refine ⟨same,signed,nr,jac,hK q,yi,yj,?_,?_⟩
  · intro t ht
    exact ⟨(hO.2.1 i _ t).mpr ⟨ht,((hO.2.1 i _ 1).mp mi).2⟩,
      (hO.2.1 j _ t).mpr ⟨ht,((hO.2.1 j _ 1).mp mj).2⟩,
      centerMem hInd hO i j _ _ mi mj same t ht,
      centerMem hInd hO j i _ _ mj mi
        ⟨skySpinP1Same_symm same.1,skySpinP1Same_symm same.2⟩ t ht⟩
  intro ν hν a₁ a₂ a₁₂
  obtain ⟨hm,⟨_,_,_,_,_,n₁,n₂,n₁₂,ec,ef,law⟩,hx,hy⟩ := box ν hν q hq
  refine ⟨n₁,n₂,n₁₂,ec,?_,ef,?_⟩
  · have h : a₁₂ * a₁ = a₂ := ec
    rw [← mul_inv,h]
    exact mul_inv_cancel₀ n₂
  intro t ht
  have mw : pt i ν q t ∈ W := axisCone edge.innerConic (Φ i ν) (c i ν) q hx.1 ht
  have mv : pt j ν (χ q) t ∈ V := axisCone edge.rev.tgtConic (Φ j ν) (c j ν) (χ q) hy.1 ht
  obtain ⟨forward,left,right⟩ := law t ht
  have e : f i j ν (pt i ν q t) = pt j ν (χ q) t := forward
  have rev : f j i ν (pt j ν (χ q) t) = pt i ν q t := by
    rw [← e]
    exact edge.left ν hm _ (hs (sW mw))
  refine ⟨mw,mv,axisCone ho.2.1 (Φ i ν) (c i ν) q hx.2 ht,
    axisCone ho'.2.1 (Φ j ν) (c j ν) (χ q) hy.2 ht,e,rev,?_,?_⟩
  · rw [e]
    exact right
  · rw [rev]
    exact left


end ProjectiveStep0
end

-- Proof adapted from S_9_12_generated_paired_frames_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix BigOperators

private lemma pairedCoord {a b : Bool} {x z : ℂ} (h : P1Same a x b z) :
    p1FactorCoord a b x = z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨h,_,rfl⟩
  · simp [p1FactorCoord]
  · simp [p1FactorCoord,h]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
/-- Match the two prescribed charts through the same compact label.
The intrinsic principal law is independent of the auxiliary ancestor
in the module chart lemma. All moving maps use the supplied ancestor. -/
private theorem S_9_12_generated_paired_frames_v1_projective_v1_v1
    (axis : T_9_12_generated_axis_edge_v1_projective_v1)
    (charts : T_9_12_generated_axis_chart_v1_projective_v1)
    (inv : T_9_12_generated_inverse_edges_v1_projective_v1)
    (tubes : T_9_12_generated_edge_tubes_v1)
    (modules : T_9_12_generated_module_charts_v1_projective_v1)
    (connect : T_9_12_generated_module_intertwiner_v1) :
    T_9_12_generated_paired_frames_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E Z J L d H p hp μ₀ out O S r F C f op
    hr hOS hPhase hOp hRoot keep i j w z σ τ q₀ χ η R hw hz he
  have e : p1p1Coord σ τ w = z := Prod.ext (pairedCoord he.1) (pairedCoord he.2)
  subst z
  intro valid
  have central := axis src a ha u v p hp r hr hOS hPhase hOp hRoot i j q₀ hw hz he
  refine ⟨central.1,?_⟩
  intro I x hx γ K Φ G c φ ξ present supply
  obtain ⟨Bi,Vi,ai,bi,Ni,Li,Wi,Ai,Ai',Fi,Gi,hi,Ki,Ii,ci⟩ := supply i w hw hx.1
  obtain ⟨Bj,Vj,aj,bj,Nj,Lj,Wj,Aj,Aj',Fj,Gj,hj,Kj,Ij,cj⟩ := supply j _ hz hx.2.1
  have common := central.2 I x hx
  refine ⟨common.1,common.2.1,Bi,Bj,Vi,Vj,ai,bi,aj,bj,Ni,Li,Wi,Nj,Lj,Wj,Ai,Ai',Aj,Aj',Fi,Gi,Fj,Gj,
    hi,hj,Ki,Ii,Kj,Ij,ci,cj,?_⟩
  intro Ph PhInv Q QInv f₀
  have ti := ci.2.2.2.2.2
  have tj := cj.2.2.2.2.2
  have ui := ti.2.2.2.2.2
  have uj := tj.2.2.2.2.2
  have hop : ∀ P, Q μ₀ P = Ai μ₀ (O.phiOp i j (Ij.inv P)) := by
    intro P
    rw [hOp i j,uj.2.1]
    rfl
  have hphase : ∀ y, φ i μ₀ y ∈ O.OOp i j → Ph μ₀ y = Kj.inv (f₀ (φ i μ₀ y)) := by
    intro y hy
    change ξ j μ₀ (f i j μ₀ (φ i μ₀ y)) =
      Kj.inv (f1ContactSymplect (O.phiY i j) (O.cY i j) (φ i μ₀ y))
    rw [uj.1,hPhase i j hy]
  refine ⟨hop,hphase,?_⟩
  -- No part of the chosen moving edge is read from the auxiliary r.
  have ma := (modules src a ha u v).2.2.2.2.2.2.2
  obtain ⟨_,actual⟩ := ma p hp
  have obj : IsIndependentOperatorObjectV2 (a.label p) O := actual.1
  have hm : OpIsLocallyStandardModuleAtV2 O 0 := actual.2.1
  have principal := actual.2.2.2.2.2.2.2.2.2.2 i j
  have ch := (charts src a ha u v p hp).2 r
    (fun l w hw => hr _ _ w l ((hm.2.1 l w 1).mp hw).2)
  have localForm (l : Fin out.n) (b : ℂ × ℂ) (hb : (b,(1 : ℂ)) ∈ O.modDom 0 l)
      (same : P1P1Same (O.modPatch l).1 (O.modPatch l).2 b I.2 I.1 x) :
      ∃ (U : Set E) (ρ : ℝ), IsOpen U ∧ μ₀ ∈ U ∧ 0 < ρ ∧
        ∀ ν ∈ U, h1ChosenStraighteningLiouvilleV1 (φ l ν)
          {y ∈ f1ConicSector | f1PhaseToContact y ∈ ball (Z ![b.1,b.2]) ρ} := by
    obtain ⟨U,ρ,h⟩ := ((ch l b hb).2 I x ⟨same,hx.2.2⟩).2.2.2
    exact ⟨U,ρ,h.1,h.2.1,h.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- Use both orientations of the same stored phase on their full parents.
  obtain ⟨Δ,V,W,δ,ρ,h⟩ := common.2.2.2.2
  have h₅ := h.2.2.2.2.2
  have h₁₀ := h₅.2.2.2.2.2
  have h₁₅ := h₁₀.2.2.2.2.2
  have ax := h₁₅.2.2.2.2
  have xs : q₀ ∈ ball q₀ ρ := mem_ball_self h₅.2.2.1
  have mn : μ₀ ∈ ball μ₀ δ := mem_ball_self h₅.2.1
  have fw := inv src a ha u v (r i) (r j)
  have bw := inv src a ha u v (r j) (r i)
  have aFw := fw.2.2.2.2.2.1.mono (prod_mono h.2.2.1 Subset.rfl)
  have aBw := bw.2.2.2.2.2.1.mono (prod_mono h.2.2.1 (h.2.2.2.1.trans bw.2.2.1))
  have moved (q) (hq : q ∈ ball q₀ ρ) (ν) (hν : ν ∈ ball μ₀ δ) :=
    ((ax q hq).2.2.2.2.2.2.2.2 ν hν).2.2.2.2.2.2
  obtain ⟨Ω',ρt,ρs,zt,ht,zs,hs,_,_,_,_,packet⟩ :=
    tubes μ₀ q₀ χ η R (ball μ₀ δ) (ball q₀ ρ) (χ '' ball q₀ ρ)
      Vi Vj ai bi aj bj isOpen_ball mn isOpen_ball xs h₅.2.2.2.2.1 h₁₀.2.1
      h₁₅.2.1 h₁₅.2.2.1 h₁₅.2.2.2.1 h₁₀.2.2.2.2.1
      (fun q hq => ⟨(ax q hq).2.2.1,(ax q hq).2.2.2.1⟩)
      ci.2.1 ci.2.2.1 ci.2.2.2.1 ci.2.2.2.2.1 ci.1 ti.1 ti.2.1 ti.2.2.1
      ti.2.2.2.1 (ti.2.2.2.2.1 1 one_ne_zero) (localForm i w hw hx.1)
      cj.2.1 cj.2.2.1 cj.2.2.2.1 cj.2.2.2.2.1 cj.1 tj.1 tj.2.1 tj.2.2.1
      tj.2.2.2.1 (tj.2.2.2.2.1 1 one_ne_zero) (localForm j _ hz hx.2.1)
      h.2.1 h₅.1 aFw aBw (fun ν hν => (fw.2.2.2.2.2.2.1 ν (h.2.2.1 hν)).1)
      (moved q₀ xs μ₀ mn 1 one_ne_zero).1
      (fun q hq ν hν t ht => (moved q hq ν hν t ht).2.2.2.2.1)
  refine ⟨Ω',ρt,ρs,zt,ht,zs,hs,?_⟩
  intro Vt Vs T S' lam root
  have p₅ := packet.2.2.2.2.2
  have p₁₀ := p₅.2.2.2.2.2
  have p₁₅ := p₁₀.2.2.2.2.2
  have regular := p₁₅.2.2.2
  refine ⟨packet.2.2.2.1.trans h.2.2.1,packet.2.1,packet.2.2.1,packet.2.2.2.2.1,
    p₅.2.1,p₅.2.2.1,p₅.2.2.2.2.1,p₁₀.1,p₁₀.2.1,p₁₀.2.2.1,
    p₁₀.2.2.2.1,p₁₀.2.2.2.2.1,p₁₅.1,?_,p₁₅.2.2.1,regular,?_⟩
  · intro q hq
    have here := ax q (p₅.1 hq)
    have old := here.2.2.2.2.2.2.2.1
    exact ⟨here.2.1,fun t ht => ⟨(old t ht).1,(old t ht).2.1⟩⟩
  -- The chosen mark and the two intertwiners refer to these same frames.
  have t₅ := regular.2.2.2.2.2
  have t₁₀ := t₅.2.2.2.2.2
  have t₁₅ := t₁₀.2.2.2.2.2
  have t₂₀ := t₁₅.2.2.2.2.2
  exact connect O i j w _ Vi Vj ai bi aj bj (φ i μ₀) (φ j μ₀) (Ai μ₀) (Aj μ₀)
    Fi Gi Fj Gj Ki Kj Ij hi hj E Ω' μ₀ Vs Vt zs hs zt ht Ph PhInv Q QInv
    obj he ui.2.2.1 uj.2.2.1 ⟨ui.2.2.2.1,ui.2.2.2.2.1⟩
    ⟨uj.2.2.2.1,uj.2.2.2.2.1⟩ principal
    regular.1 regular.2.1 regular.2.2.1 regular.2.2.2.1 regular.2.2.2.2.1
    t₅.1 t₅.2.1 t₅.2.2.1 t₅.2.2.2.1 t₅.2.2.2.2.1
    t₁₀.1 t₁₀.2.1 t₁₀.2.2.1 t₁₀.2.2.2.1 t₁₀.2.2.2.2.1
    t₁₅.1 t₁₅.2.1 t₁₅.2.2.1 t₁₅.2.2.2.1 t₁₅.2.2.2.2.1
    t₂₀.1 t₂₀.2.1 t₂₀.2.2.1 t₂₀.2.2.2 hop hphase


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_generated_paired_frames_v1_projective_v1_v1
    (arg0 : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (arg1 : T_9_12_generated_axis_chart_v1_projective_v1)
    (arg2 : T_9_12_generated_inverse_edges_v1_projective_v1)
    (arg3 : T_9_12_generated_edge_tubes_v1)
    (arg4 : T_9_12_generated_module_charts_v1_projective_v1)
    (arg5 : T_9_12_generated_module_intertwiner_v1) :
    T_9_12_generated_paired_frames_v1_projective_v1 := by
  have aux0 : T_9_12_generated_axis_edge_v1_projective_v1 := @ProjectiveStep0.S_9_12_generated_axis_edge_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2)
  exact @ProjectiveStep1.S_9_12_generated_paired_frames_v1_projective_v1_v1 (@aux0) (@arg1) (@arg2) (@arg3) (@arg4) (@arg5)

end ProjectiveTwistorEinsteinGerms.Cards
end
