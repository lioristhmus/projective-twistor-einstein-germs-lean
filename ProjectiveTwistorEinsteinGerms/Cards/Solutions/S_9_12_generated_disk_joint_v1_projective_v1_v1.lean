module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_disk_joint_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_ray_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_inverse_edges_v1_projective_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_variable_height_edge_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_standard_intertwiner_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_generated_disk_axes_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

/-- H.1 and J.6. On the original parameter domain including the retained
amplitude disk, read a common angular pair in the two actual model charts.
The stored multiplier and its inverse are jointly analytic. The two
fixed exchanges preserve height, while the generated transition scales
height by the inverse multiplier. The signed angular root, the two axes
at all nonzero heights and the actual operator and inverse are kept on
open neighborhoods, including at boundary angles of the compact charts. -/
private def T_9_12_generated_disk_axes_v1_projective_v1 : Prop :=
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
    let b := fun q : H3ModQ => (q 0,q 1)
    let Z := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
    let A := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let pt := fun q => f1ContactToPhase (A q)
    let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let ψ := fun _ : E => f1ContactSymplect J (fun _ => 1)
    let ξ := fun _ : E => f1ContactSymplect L (fun _ => 1)
    let F := fun i j (ν : E) => storedPoint (B.Y ν.1 ν.2) i j
    let C := fun i j (ν : E) => B.Y ν.1 ν.2 (.multiplier i j false)
    let f := fun i j ν => f1ContactSymplect (F i j ν) (C i j ν)
    let op := fun i j (ν : E) => D.op i j (ν.2,ν.1)
    IsOpen M ∧ a.retained ×ˢ closedBall (0 : ℂ) 1 ⊆ M ∧
    (∀ q, J (Z q) = A q ∧ L (A q) = Z q ∧ ∀ ν t, t ≠ 0 →
      ψ ν (h1ChosenStraighteningAxisV1 q t) = pt q t ∧
      ξ ν (pt q t) = h1ChosenStraighteningAxisV1 q t) ∧
    ∀ (i j : K5Chart) (q₀ r₀ : H3ModQ),
      let σ := (i.2,i.1)
      let τ := (j.2,j.1)
      let χ := h912OldAngleV1 σ τ
      let η := h912OldAngleV1 τ σ
      let R := fun q => h4P1RootTrans σ τ (b q)
      let α := fun ν q => C i j ν (A q)
      let lam := fun ν q => (α ν q)⁻¹
      let β := fun ν r => C j i ν (A r)
      ‖q₀ 0‖ ≤ 1 → ‖q₀ 1‖ ≤ 1 → ‖r₀ 0‖ ≤ 1 → ‖r₀ 1‖ ≤ 1 →
      P1P1Same i.2 i.1 (b q₀) j.2 j.1 (b r₀) →
      χ q₀ = r₀ ∧ η r₀ = q₀ ∧
      ∀ μ ∈ M, ∃ (Δ : Set E) (V W : Set F1PhasePt) (ρ : ℝ),
        let X := ball q₀ ρ
        let Y := χ '' X
        IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ M ∧ V ⊆ D.O j i ∧ W ⊆ D.O i j ∧
        h912InverseEdgeV1 Δ (U j) (D.O_par i j) V W (f i j) (f j i) (op i j) (op j i) ∧
        AnalyticOnNhd ℂ (fun z : E × F1PhasePt => f i j z.1 z.2) (Δ ×ˢ D.O_par i j) ∧
        AnalyticOnNhd ℂ (fun z : E × F1PhasePt => f j i z.1 z.2) (Δ ×ˢ V) ∧
        (∀ ν ∈ Δ, h1ChosenStraighteningLiouvilleV1 (f i j ν) (D.O_par i j)) ∧
        0 < ρ ∧ IsOpen Y ∧ IsPreconnected Y ∧ χ q₀ ∈ Y ∧
        AnalyticOnNhd ℂ (fun z : E × H3ModQ => χ z.2) (M ×ˢ X) ∧
        AnalyticOnNhd ℂ (fun z : E × H3ModQ => η z.2) (M ×ˢ Y) ∧
        AnalyticOnNhd ℂ (fun z : E × H3ModQ => R z.2) (M ×ˢ X) ∧
        AnalyticOnNhd ℂ (fun z : E × H3ModQ => α z.1 z.2) (M ×ˢ X) ∧
        AnalyticOnNhd ℂ (fun z : E × H3ModQ => lam z.1 z.2) (M ×ˢ X) ∧
        AnalyticOnNhd ℂ (fun z : E × H3ModQ => β z.1 z.2) (M ×ˢ Y) ∧
        LeftInvOn η χ X ∧ LeftInvOn χ η Y ∧
        (∀ q ∈ X, R q ≠ 0 ∧ R q ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
           fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0])) ∧
        ψ μ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ W ∧
        (∀ q ∈ X, ∀ ν ∈ M, lam ν q ≠ 0 ∧
          ∀ t : ℂ, t ≠ 0 →
            f i j ν (ψ ν (h1ChosenStraighteningAxisV1 q t)) =
              ψ ν (h1ChosenStraighteningAxisV1 (χ q) (lam ν q * t))) ∧
        ∀ q ∈ X,
          P1P1Same i.2 i.1 (b q) j.2 j.1 (b (χ q)) ∧
          ModelSkyIn B.D (A q) ∧ ModelSkyIn B.D (A (χ q)) ∧
          ∀ ν ∈ M,
            let S := B.ray ν.1 ν.2
            AtlasSame S.2.1 S.2.2.1 (i,A q) (j,A (χ q)) ∧
            F i j ν (A q) = A (χ q) ∧ F j i ν (A (χ q)) = A q ∧
            α ν q ≠ 0 ∧ β ν (χ q) = lam ν q ∧
            (i = j → α ν q = 1 ∧ R q = 1) ∧
            ∀ t : ℂ, t ≠ 0 →
              pt q t ∈ W ∧ pt (χ q) t ∈ V ∧
              f i j ν (pt q t) = pt (χ q) (lam ν q * t) ∧
              f j i ν (pt (χ q) t) = pt q (α ν q * t) ∧
              ξ ν (f i j ν (pt q t)) = h1ChosenStraighteningAxisV1 (χ q) (lam ν q * t) ∧
              ξ ν (f j i ν (pt (χ q) t)) = h1ChosenStraighteningAxisV1 q (α ν q * t)
end

-- Proof adapted from S_9_12_generated_disk_axes_v1_v1.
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


private theorem gen912_atlas_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by have hm := hAt.2.2.2.2.1 p.1 q.1 h.1; rwa [h.2] at hm,
   by have hi := hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1; rwa [h.2] at hi⟩


private theorem gen912_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

private theorem gen912_model_overlap (i j : K5Chart) (w w' : ℂ × ℂ)
    (hw1 : ‖w.1‖ ≤ 1) (hw2 : ‖w.2‖ ≤ 1) (hw1' : ‖w'.1‖ ≤ 1) (hw2' : ‖w'.2‖ ≤ 1)
    (hs : P1P1Same i.2 i.1 w j.2 j.1 w') :
    CompactModelSkyOverlap i j ![0, 0, w.1, 0, w.2] := by
  have hn1 : i.2 ≠ j.2 → w.1 ≠ 0 :=
    fun h => hs.1.elim (fun e => (h e.1).elim) (fun e => e.2.1)
  have hn2 : i.1 ≠ j.1 → w.2 ≠ 0 :=
    fun h => hs.2.elim (fun e => (h e.1).elim) (fun e => e.2.1)
  have he1 : w'.1 = if i.2 = j.2 then w.1 else w.1⁻¹ := by
    rcases hs.1 with ⟨he, hv⟩ | ⟨hne, _, hv⟩
    · simpa [he] using hv.symm
    · simpa [hne] using hv
  have he2 : w'.2 = if i.1 = j.1 then w.2 else w.2⁻¹ := by
    rcases hs.2 with ⟨he, hv⟩ | ⟨hne, _, hv⟩
    · simpa [he] using hv.symm
    · simpa [hne] using hv
  have hflat : k5Transition i j ![0, 0, w.1, 0, w.2] = ![0, 0, w'.1, 0, w'.2] := by
    rw [he1, he2]
    unfold k5Transition
    split_ifs <;> funext r <;> fin_cases r <;> simp [k5FlipPi, k5FlipKappa]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, hw1, hw2⟩, ⟨hn2, hn1⟩,
    by rw [hflat]; exact ⟨⟨rfl, rfl, rfl⟩, hw1', hw2'⟩⟩

-- The fixed exchange of the generated sky, in the (1,4) base variables.
private def gsJ (z : P9Pt) : P9Pt := ![z 0 + z 1 * z 2, -z 2, z 1, z 3, z 4]
private def gsZ (q : H3ModQ) : P9Pt := ![0,q 0,0,0,q 1]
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

private def gsL (z : P9Pt) : P9Pt := ![z 0 + z 1 * z 2, z 2, -z 1, z 3, z 4]
private def sky (q : H3ModQ) : P9Pt := ![0,0,q 0,0,q 1]
private def axis (q : H3ModQ) := f1ContactToPhase (sky q)

private lemma angle_eq {σ τ : P1P1Chart} {q r : H3ModQ}
    (h : P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)) :
    h912OldAngleV1 σ τ q = r := by
  have he (a b : Bool) (u v : ℂ) (hu : P1Same a u b v) : p1FactorCoord a b u = v := by
    rcases hu with ⟨e,hu⟩ | ⟨e,_,hu⟩
    · simpa [p1FactorCoord,e] using hu
    · simpa [p1FactorCoord,e] using hu.symm
  have eq : p1p1Coord σ τ (q 0,q 1) = (r 0,r 1) :=
    Prod.ext (he _ _ _ _ h.1) (he _ _ _ _ h.2)
  unfold h912OldAngleV1
  rw [eq]
  exact angle_eta _

private lemma sky_an (q : H3ModQ) : AnalyticAt ℂ sky q := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt q
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q

private lemma fixedExchange (q : H3ModQ) :
    gsJ (gsZ q) = sky q ∧ gsL (sky q) = gsZ q ∧ ∀ t : ℂ, t ≠ 0 →
      f1ContactSymplect gsJ (fun _ => 1) (h1ChosenStraighteningAxisV1 q t) = axis q t ∧
      f1ContactSymplect gsL (fun _ => 1) (axis q t) = h1ChosenStraighteningAxisV1 q t := by
  have e : gsJ (gsZ q) = sky q := by simp [gsJ,gsZ,sky]
  have d : gsL (sky q) = gsZ q := by simp [gsL,gsZ,sky]
  refine ⟨e,d,?_⟩
  intro t ht
  constructor
  · rw [f1ContactSymplect,gsPhase,e,inv_one,one_mul]
    rfl
  · unfold axis
    rw [f1ContactSymplect,pull912_phaseToContact_contactToPhase _ ht,d,inv_one,one_mul]
    change f1ContactToPhase (gsZ q) t = _
    simp [gsZ,f1ContactToPhase,h1ChosenStraighteningAxisV1]

private lemma sky_near {D : GenerationDomains} {q : H3ModQ}
    (h : ModelSkyIn D (sky q)) : ∀ᶠ z in 𝓝 q, ModelSkyIn D (sky z) := by
  have bound (l : Fin 5) (hl : ‖sky q l‖ < D.directionRadius) :
      ∀ᶠ z in 𝓝 q, ‖sky z l‖ < D.directionRadius :=
    ((continuous_apply l).continuousAt.comp (sky_an q).continuousAt).norm.eventually
      (gt_mem_nhds hl)
  filter_upwards [bound 2 h.2.1,bound 4 h.2.2] with z hz hz'
  exact ⟨⟨rfl,rfl,rfl⟩,hz,hz'⟩

private lemma axis_near {W : Set F1PhasePt} (ho : IsOpen W) (hc : f1IsConic W)
    {q : H3ModQ} {s : ℂ} (hs : s ≠ 0) (hw : axis q s ∈ W) :
    ∀ᶠ z in 𝓝 q, ∀ t : ℂ, t ≠ 0 → axis z t ∈ W := by
  have c : ContinuousAt (fun z => axis z s) q :=
    (gs_lift_analytic (sky q,s)).continuousAt.comp'
      (f := fun z => (sky z,s)) ((sky_an q).continuousAt.prodMk continuousAt_const)
  filter_upwards [c.eventually (ho.eventually_mem hw)] with z hz t ht
  have he : ((axis z s).1,(t / s) • (axis z s).2) = axis z t := by
    refine Prod.ext rfl (funext ?_)
    intro i
    fin_cases i <;> simp [axis,f1ContactToPhase,← mul_assoc,div_mul_cancel₀ _ hs]
  rw [← he]
  exact hc _ hz _ (div_ne_zero ht hs)

-- The actual incidence at zero identifies the two chart readings for
-- every amplitude. No output chosen at amplitude one enters this step.
private lemma centralPair {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ} (ray : T_9_12_generated_ray_germ_v1)
    (hW : IsCartanGenerationWitness P a W)
    (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    (i j : K5Chart) (q r : H3ModQ)
    (h : P1P1Same i.2 i.1 (q 0,q 1) j.2 j.1 (r 0,r 1))
    (hq : ModelSkyIn B.D (sky q)) (hr : ModelSkyIn B.D (sky r))
    (ν : H1PassiveParameterV1 k) (hν : ν ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc) :
    let E := H1PassiveParameterV1 k
    let S := B.ray ν.1 ν.2
    let F := fun i j => storedPoint (B.Y ν.1 ν.2) i j
    let c := fun i j (μ : E) z => B.Y μ.1 μ.2 (.multiplier i j false) (sky z)
    AtlasSame S.2.1 S.2.2.1 (i,sky q) (j,sky r) ∧
    F i j (sky q) = sky r ∧ F j i (sky r) = sky q ∧
    c i j ν q ≠ 0 ∧ c j i ν r = (c i j ν q)⁻¹ ∧
    (i = j → c i j ν q = 1) ∧
    AnalyticAt ℂ (fun z : E × H3ModQ => c i j z.1 z.2) (ν,q) ∧
    AnalyticAt ℂ (fun z : E × H3ModQ => c j i z.1 z.2) (ν,r) := by
  intro E S F c
  obtain ⟨_,_,_,_,hg,_,hc,_,hs,_⟩ :=
    hB.1.2.2.2.2.2.2.2.2 ν.1 hν.1 ν.2 (ball_subset_closedBall hν.2)
  have hA : IsHoloAtlas 5 S.1 S.2.1 S.2.2.1 := hg.2.2.2.2.2.2.2.1
  have hb : IsHoloLineBundle S.1 S.2.1 S.2.2.1 S.2.2.2.2.1 := hs.1.1.2.1.1
  have center (l : K5Chart) (z : H3ModQ) (hz : ModelSkyIn B.D (sky z)) :
      AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 0 l.2 l.1 (z 0,z 1)) (l,sky z) := by
    have hd : ‖z‖ < B.D.directionRadius := by
      refine (pi_norm_lt_iff (zero_lt_one.trans hB.1.2.1.2.1)).mpr fun b => ?_
      fin_cases b
      · exact hz.2.1
      · exact hz.2.2
    obtain ⟨hi,he⟩ := hc.2.2.2.2.1 l z hd
    exact ⟨hi,he⟩
  have hQ := hs.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ h
  have ha := gen912_atlas_same_trans hA (gen912_atlas_same_symm hA (center i q hq))
    (gen912_atlas_same_trans hA hQ (center j r hr))
  have ha' := gen912_atlas_same_symm hA ha
  have h₁ := (ray hW hB ν hν i j _ hq ha.1).1.self_of_nhds
  have h₂ := (ray hW hB ν hν j i _ hr ha'.1).1.self_of_nhds
  have eq : S.2.2.1 i j (sky q) = sky r := ha.2
  have e₁ : S.2.2.2.2.1 i j (sky q) = c i j ν q := h₁.2.2.1
  have e₂ : S.2.2.2.2.1 j i (sky r) = c j i ν r := h₂.2.2.1
  have hU := (hA.2.1 i j).2 ha.1
  have embed (z : H3ModQ) :
      AnalyticAt ℂ (fun x : E × H3ModQ => (x.1,sky x.2)) (ν,z) := by
    have hz := AnalyticAt.comp (g := sky) (f := Prod.snd) (x := (ν,z))
      (sky_an z) analyticAt_snd
    exact analyticAt_fst.prod hz
  refine ⟨ha,h₁.2.1.symm.trans ha.2,h₂.2.1.symm.trans ha'.2,
    h₁.2.2.2.2.2.1,?_,?_,?_,?_⟩
  · have hh := hb.2.2 i j i (sky q) ha.1 (hA.2.2.2.2.1 i j ha.1)
    rw [hb.2.1 i _ hU,eq,e₁,e₂] at hh
    exact eq_inv_of_mul_eq_one_left hh
  · intro he
    rw [← e₁,← he]
    exact hb.2.1 i _ hU
  · exact h₁.2.2.2.2.1.comp_of_eq (embed q) rfl
  · exact h₂.2.2.2.2.1.comp_of_eq (embed r) rfl

private lemma liftBetween (F : P9Pt → P9Pt) (C : P9Pt → ℂ) {q r : H3ModQ}
    (ef : F (sky q) = sky r) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect F C (axis q t) = axis r ((C (sky q))⁻¹ * t) := by
  unfold axis f1ContactSymplect
  rw [pull912_phaseToContact_contactToPhase _ ht,ef]
  rfl

-- Keep the entire parameter set for the angular and scalar laws. Only the
-- local operator comparison has to use a neighborhood of the given point.
private theorem S_9_12_generated_disk_axes_v1_projective_v1_v1
    (gen : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (ray : T_9_12_generated_ray_germ_v1)
    (edges : T_9_12_generated_inverse_edges_v1_projective_v1) : T_9_12_generated_disk_axes_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E M U b Z A pt J L ψ ξ F C f op
  obtain ⟨hΩ,hRet,hΩB,_,_,hSub,_⟩ := gen src a ha u v
  obtain ⟨_,_,_,_,_,hW,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hRe : v.Re < B.Tc := by
    have he : B.Tc = u.Tc := hTc
    rw [he]
    exact (lt_mul_of_one_lt_left (lt_trans zero_lt_one v.e_lt) v.s_lt).trans v.prod_lt
  have parent (ν : E) (hν : ν ∈ M) : ν ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc :=
    ⟨hΩB hν.1,ball_subset_ball hRe.le hν.2⟩
  have hM : IsOpen M := hΩ.prod isOpen_ball
  have fixed (ν : E) (q : H3ModQ) (t : ℂ) (ht : t ≠ 0) :
      ψ ν (h1ChosenStraighteningAxisV1 q t) = pt q t ∧
      ξ ν (pt q t) = h1ChosenStraighteningAxisV1 q t := (fixedExchange q).2.2 t ht
  refine ⟨hM,?_,fun q => ⟨(fixedExchange q).1,(fixedExchange q).2.1,fun ν => fixed ν q⟩,?_⟩
  · exact fun _ h => ⟨hRet h.1,closedBall_subset_ball v.e_lt h.2⟩
  intro i j q₀ r₀ σ τ χ η R α lam β hq₀ hq₁ hr₀ hr₁ he
  have eq : χ q₀ = r₀ := angle_eq (σ := σ) (τ := τ) (q := q₀) (r := r₀) he
  refine ⟨eq,by rw [← eq]; exact angle_cancel σ τ q₀,?_⟩
  intro μ hμ
  have hD : q₀ ∈ angleDomain σ τ :=
    ⟨fun h => he.1.elim (fun e => (h e.1).elim) (fun e => e.2.1),
     fun h => he.2.elim (fun e => (h e.1).elim) (fun e => e.2.1)⟩
  have hχ : ContinuousAt χ q₀ := (angle_an σ τ q₀ hD).continuousAt
  have hR : 1 < B.D.directionRadius := hNorm.1.2.1.2.1
  have hq : ModelSkyIn B.D (sky q₀) :=
    ⟨⟨rfl,rfl,rfl⟩,hq₀.trans_lt hR,hq₁.trans_lt hR⟩
  have hr : ModelSkyIn B.D (sky r₀) :=
    ⟨⟨rfl,rfl,rfl⟩,hr₀.trans_lt hR,hr₁.trans_lt hR⟩
  have base := centralPair ray hW hNorm i j q₀ r₀ he hq hr μ (parent μ hμ)
  have ini : α μ q₀ ≠ 0 := base.2.2.2.1
  have ns : lam μ q₀ * 1 ≠ 0 := mul_ne_zero (inv_ne_zero ini) one_ne_zero
  have first : f i j μ (pt q₀ 1) = pt r₀ (lam μ q₀ * 1) :=
    liftBetween (F i j μ) (C i j μ) (q := q₀) (r := r₀) base.2.1 one_ne_zero
  have compactMem (l m : K5Chart) (q : H3ModQ)
      (ho : CompactModelSkyOverlap l m (A q)) (t : ℂ) (ht : t ≠ 0) :
      pt q t ∈ D.O l m := by
    apply (hSub l m).1
    refine ⟨ht,?_⟩
    change CompactModelSkyOverlap l m (f1PhaseToContact (f1ContactToPhase (A q) t))
    rwa [pull912_phaseToContact_contactToPhase _ ht]
  have x := compactMem i j q₀
    (gen912_model_overlap i j (b q₀) (b r₀) hq₀ hq₁ hr₀ hr₁ he) 1 one_ne_zero
  have y := compactMem j i r₀
    (gen912_model_overlap j i (b r₀) (b q₀) hr₀ hr₁ hq₀ hq₁
      ⟨skySpinP1Same_symm he.1,skySpinP1Same_symm he.2⟩) _ ns
  obtain ⟨_,_,_,_,_,hF,hL,hEdge⟩ := edges src a ha u v i j
  obtain ⟨_,_,hPar,_,_,hG,_⟩ := edges src a ha u v j i
  obtain ⟨Δ,V,W,oΔ,mΔ,sΔ,sV,sW,mV,mW,edge⟩ :=
    hEdge μ hμ _ x (by change f i j μ _ ∈ _; rw [first]; exact y)
  change f i j μ (pt q₀ 1) ∈ V at mV
  rw [first] at mV
  have nearW := axis_near (q := q₀) edge.innerOpen edge.innerConic one_ne_zero mW
  have nearV := axis_near (q := r₀) edge.rev.tgtOpen edge.rev.tgtConic ns mV
  have both := (sky_near hr).and nearV
  rw [← eq] at both
  have germ := ((angle_open σ τ).eventually_mem hD).and
    ((sky_near hq).and (nearW.and (hχ.eventually both)))
  obtain ⟨ρ,hρ,hbox⟩ := Metric.eventually_nhds_iff.mp germ
  let X := ball q₀ ρ
  let Y := χ '' X
  have mX : q₀ ∈ X := mem_ball_self hρ
  have sX : X ⊆ angleDomain σ τ := fun q h => (@hbox q h).1
  have sY : Y ⊆ angleDomain τ σ := (Set.image_mono (f := χ) sX).trans (angle_maps σ τ).image_subset
  have an : AnalyticOnNhd ℂ χ X := (angle_an σ τ).mono sX
  have an' : AnalyticOnNhd ℂ η Y := (angle_an τ σ).mono sY
  have oY : IsOpen Y := imageOpen (angle_open τ σ) (angle_an τ σ).continuousOn
    (angle_maps σ τ) (fun q _ => angle_cancel σ τ q) (fun q _ => angle_cancel τ σ q)
    sX isOpen_ball
  have cX : IsPreconnected X := (convex_ball q₀ ρ).isPreconnected
  have read (q : H3ModQ) (hq' : q ∈ X) (ν : E) (hν : ν ∈ M) :=
    centralPair ray hW hNorm i j q (χ q) (samePoint (sX hq'))
      (@hbox q hq').2.1 (@hbox q hq').2.2.2.1 ν (parent ν hν)
  have nonzero (q : H3ModQ) (hq' : q ∈ X) (ν : E) (hν : ν ∈ M) :
      α ν q ≠ 0 := (read q hq' ν hν).2.2.2.1
  have aα : AnalyticOnNhd ℂ (fun z : E × H3ModQ => α z.1 z.2) (M ×ˢ X) :=
    fun z hz => (read z.2 hz.2 z.1 hz.1).2.2.2.2.2.2.1
  have forward (q : H3ModQ) (hq' : q ∈ X) (ν : E) (hν : ν ∈ M)
      (t : ℂ) (ht : t ≠ 0) :
      f i j ν (pt q t) = pt (χ q) (lam ν q * t) :=
    liftBetween (F i j ν) (C i j ν) (q := q) (r := χ q) (read q hq' ν hν).2.1 ht
  refine ⟨Δ,V,W,ρ,?_⟩
  intro _ _
  refine ⟨oΔ,mΔ,sΔ,sV,sW,edge,fun z hz => hF z ⟨sΔ hz.1,hz.2⟩,
    fun z hz => hG z ⟨sΔ hz.1,hPar (sV hz.2)⟩,fun ν hν => (hL ν (sΔ hν)).1,
    hρ,oY,cX.image χ an.continuousOn,⟨q₀,mX,rfl⟩,
    fun z hz => (an z.2 hz.2).comp analyticAt_snd,
    fun z hz => (an' z.2 hz.2).comp analyticAt_snd,?_,aα,
    fun z hz => (aα z hz).inv (nonzero z.2 hz.2 z.1 hz.1),?_,
    fun q _ => angle_cancel σ τ q,fun r _ => angle_cancel τ σ r,
    fun q hq' => (angularJacobian (sX hq')).2,?_,?_,?_⟩
  · intro z hz
    have ar : AnalyticAt ℂ R z.2 := (angularJacobian (sX hz.2)).1
    exact ar.comp analyticAt_snd
  · rintro ⟨ν,r⟩ ⟨hν,q,hq',rfl⟩
    exact (read q hq' ν hν).2.2.2.2.2.2.2
  · rw [(fixed μ q₀ 1 one_ne_zero).1]
    exact mW
  · intro q hq' ν hν
    have hn : lam ν q ≠ 0 := inv_ne_zero (nonzero q hq' ν hν)
    refine ⟨hn,?_⟩
    intro t ht
    rw [(fixed ν q t ht).1,(fixed ν (χ q) _ (mul_ne_zero hn ht)).1]
    exact forward q hq' ν hν t ht
  intro q hq'
  obtain ⟨_,hq'',inW,hr'',inV⟩ := @hbox q hq'
  refine ⟨samePoint (sX hq'),hq'',hr'',?_⟩
  intro ν hν S
  obtain ⟨hs,ef,eg,hn,hβ,hd,_⟩ := read q hq' ν hν
  have hb : β ν (χ q) = lam ν q := hβ
  have na : α ν q ≠ 0 := hn
  refine ⟨hs,ef,eg,na,hb,?_,?_⟩
  · intro e
    exact ⟨hd e,by simp [R,σ,τ,h4P1RootTrans,e]⟩
  intro t ht
  have hg : f j i ν (pt (χ q) t) = pt q (α ν q * t) := by
    have hh : f j i ν (pt (χ q) t) = pt q ((β ν (χ q))⁻¹ * t) :=
      liftBetween (F j i ν) (C j i ν) (q := χ q) (r := q) eg ht
    rw [hh,hb]
    simp only [lam,inv_inv]
  refine ⟨inW _ ht,inV _ ht,forward q hq' ν hν t ht,hg,?_,?_⟩
  · rw [forward q hq' ν hν t ht]
    exact (fixed ν _ _ (mul_ne_zero (inv_ne_zero na) ht)).2
  · rw [hg]
    exact (fixed ν _ _ (mul_ne_zero na ht)).2


end ProjectiveStep0
end

-- Local proposition from T_9_12_generated_disk_tube_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

/-- H.1 and J.6. At every parameter on the original open domain containing
the retained amplitude disk and every compact model angle, quantize the
fixed strict exchange and its inverse on one standard tube. Its image is
an open cone in the given chart. The same operators transport families
in both directions and cancel on all admissible restrictions. The axes
at all angles of the tube retain every nonzero height. -/
private def T_9_12_generated_disk_tube_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let Ω := pick.domain a ha u v
    let E := H1PassiveParameterV1 k
    let M := Ω ×ˢ ball (0 : ℂ) v.Re
    let U := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ B.D.chart i}
    let Z := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
    let A := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let pt := fun q => f1ContactToPhase (A q)
    let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let ψ := fun _ : E => f1ContactSymplect J (fun _ => 1)
    let ξ := fun _ : E => f1ContactSymplect L (fun _ => 1)
    ∀ (i : K5Chart) (q₀ : H3ModQ), ‖q₀ 0‖ ≤ 1 → ‖q₀ 1‖ ≤ 1 →
    ∀ μ₀ ∈ M, ∃ (Δ : Set E) (ρ a b : ℝ) (N L₀ W : Set F1PhasePt)
        (kQ kInv : E → F1ZSym → F1ZSym),
      let V := ball q₀ ρ
      let T := h3Tube V a b
      IsOpen Δ ∧ μ₀ ∈ Δ ∧ Δ ⊆ M ∧
      0 < ρ ∧ IsOpen V ∧ IsPreconnected V ∧ q₀ ∈ V ∧ 0 < a ∧ 0 < b ∧ N ⊆ U i ∧
      h912InverseEdgeV1 Δ N T L₀ W ψ ξ kQ kInv ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ψ u.1 u.2) (Δ ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ξ u.1 u.2) (Δ ×ˢ N) ∧
      (∀ p ∈ Δ, ∀ x ∈ N, ψ p (ξ p x) = x) ∧
      h1ChosenStraighteningAxisV1 q₀ 1 ∈ W ∧
      (∃ (D : Set E) (r : ℝ), IsOpen D ∧ μ₀ ∈ D ∧ 0 < r ∧
        ∀ p ∈ D, h1ChosenStraighteningLiouvilleV1 (ψ p)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (Z q₀) r}) ∧
      W = T ∧ (∀ p ∈ Δ, L₀ = ψ p '' T) ∧
      (∀ p ∈ Δ, h1ChosenStraighteningLiouvilleV1 (ψ p) T ∧
        h1ChosenStraighteningLiouvilleV1 (ξ p) N) ∧
      ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 →
        h1ChosenStraighteningAxisV1 q t ∈ W ∧ pt q t ∈ L₀ ∧
        ∀ p ∈ Δ, ψ p (h1ChosenStraighteningAxisV1 q t) = pt q t ∧
          ξ p (pt q t) = h1ChosenStraighteningAxisV1 q t
end

-- Proof adapted from S_9_12_generated_disk_tube_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

-- The fixed exchange of the generated sky, in the (1,4) base variables.
private def gsJ (z : P9Pt) : P9Pt := ![z 0 + z 1 * z 2, -z 2, z 1, z 3, z 4]
private def gsL (y : P9Pt) : P9Pt := ![y 0 + y 1 * y 2, y 2, -y 1, y 3, y 4]

private abbrev gsProj (i : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i

private theorem gsJA (z : P9Pt) : AnalyticAt ℂ gsJ z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gsProj 0).analyticAt z).fun_add
      (((gsProj 1).analyticAt z).fun_mul ((gsProj 2).analyticAt z))
  · exact ((gsProj 2).analyticAt z).neg
  · exact (gsProj 1).analyticAt z
  · exact (gsProj 3).analyticAt z
  · exact (gsProj 4).analyticAt z

private theorem gsLA (z : P9Pt) : AnalyticAt ℂ gsL z := by
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact ((gsProj 0).analyticAt z).fun_add
      (((gsProj 1).analyticAt z).fun_mul ((gsProj 2).analyticAt z))
  · exact (gsProj 2).analyticAt z
  · exact ((gsProj 1).analyticAt z).neg
  · exact (gsProj 3).analyticAt z
  · exact (gsProj 4).analyticAt z

private theorem gsLJ (z : P9Pt) : gsL (gsJ z) = z := by
  funext i
  fin_cases i <;> simp [gsL,gsJ]
  ring

private theorem gsJL (z : P9Pt) : gsJ (gsL z) = z := by
  funext i
  fin_cases i <;> simp [gsL,gsJ]
  ring

private theorem gsStrictExchange (z w : P9Pt) :
    p81ContactForm (gsJ z) (fderiv ℂ gsJ z w) = p81ContactForm z w ∧
    p81ContactForm (gsL z) (fderiv ℂ gsL z w) = p81ContactForm z w := by
  have d (f : P9Pt → P9Pt) (hf : AnalyticAt ℂ f z) (j : Fin 5)
      {g : P9Pt → ℂ} (e : gsProj j ∘ f = g) {g' : P9Pt →L[ℂ] ℂ}
      (hg : HasFDerivAt g g' z) : fderiv ℂ f z w j = g' w := by
    have df := (gsProj j).hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt
    rw [e] at df
    exact congrArg (fun l : P9Pt →L[ℂ] ℂ => l w) (df.unique hg)
  have p (i : Fin 5) : HasFDerivAt (fun z : P9Pt => z i) (gsProj i) z := (gsProj i).hasFDerivAt
  have dz := (p 0).add ((p 1).mul (p 2))
  constructor
  · change fderiv ℂ gsJ z w 0 + z 1 * fderiv ℂ gsJ z w 1 +
      z 3 * fderiv ℂ gsJ z w 4 = _
    rw [d gsJ (gsJA z) 0 rfl dz, d gsJ (gsJA z) 1 rfl (p 2).neg,
      d gsJ (gsJA z) 4 rfl (p 4)]
    simp [p81ContactForm, gsProj]
    ring
  · change fderiv ℂ gsL z w 0 + -z 1 * fderiv ℂ gsL z w 1 +
      z 3 * fderiv ℂ gsL z w 4 = _
    rw [d gsL (gsLA z) 0 rfl dz, d gsL (gsLA z) 1 rfl (p 2),
      d gsL (gsLA z) 4 rfl (p 4)]
    simp [p81ContactForm, gsProj]
    ring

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

private theorem gs_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.1).comp analyticAt_fst
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  unfold f1PhaseToContact
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem gt_alphaCLM_apply (x v : P9Pt) : k5AlphaCLM x v = p81ContactForm x v := by
  simp [k5AlphaCLM, p81ContactForm, smul_eq_mul]

-- Both exchanges preserve the form on the whole sector. This also
-- supplies the contact-ball version before choosing any small tube.
private lemma dt_liouville (liou : T_9_7_contact_lift_liouville_v1)
    (F : P9Pt → P9Pt) (hf : ∀ y, AnalyticAt ℂ F y)
    (strict : ∀ y w, p81ContactForm (F y) (fderiv ℂ F y w) = p81ContactForm y w) :
    h1ChosenStraighteningLiouvilleV1 (f1ContactSymplect F (fun _ => 1)) f1ConicSector := by
  intro q hq
  have ht : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  have ap : AnalyticAt ℂ (f1ContactSymplect F (fun _ => 1)) q := by
    have au := (hf _).comp (gs_project_analytic q hq)
    have ac : AnalyticAt ℂ (fun _ : F1PhasePt => (1 : ℂ)⁻¹) q := analyticAt_const
    exact (gs_lift_analytic _).comp (au.prod (ac.mul ht))
  refine liou F (fun _ => 1) q hq (hf _).differentiableAt ap.differentiableAt one_ne_zero ?_
  intro w
  simp only [gt_alphaCLM_apply, one_mul, strict]

-- Restriction of a single pair of joint operators to smaller open cones.
private lemma gt_tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hV : IsOpen V) : IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage (((continuous_apply (0 : Fin 3)).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt from
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt from
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have hEq : h3Tube V rZ rTh = ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩ ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} ∩ {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh})) := by
    ext pt; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b⟩, ⟨c, ⟨a, d⟩, ⟨a, e⟩⟩⟩, fun ⟨⟨a, b⟩, ⟨c, ⟨_, d⟩, ⟨_, e⟩⟩⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma gt_tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) :=
  fun _ ⟨hp0, hq, hz, h1, h2⟩ c hc => ⟨mul_ne_zero hc hp0, hq, hz,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩

private lemma gt_axis {q : H3ModQ} {W : Set H3ModQ} {z h : ℝ} {t : ℂ}
    (hq : q ∈ W) (hz : 0 < z) (hh : 0 < h) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube W z h := by
  refine ⟨ht, ?_, by simpa [h1ChosenStraighteningAxisV1] using hz,
    by simpa [h1ChosenStraighteningAxisV1] using hh, by simpa [h1ChosenStraighteningAxisV1] using hh⟩
  have he : h3BaseQ (h1ChosenStraighteningAxisV1 q t) = q :=
    funext fun i => by fin_cases i <;> rfl
  rwa [he]

private lemma gt_axis_lift (q : H3ModQ) (t : ℂ) :
    h1ChosenStraighteningAxisV1 q t = f1ContactToPhase ![0,q 0,0,0,q 1] t := by
  simp [h1ChosenStraighteningAxisV1, f1ContactToPhase]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B Ω : Set E} {S U X Y N T L W : Set F1PhasePt}
  {F G : E → F1PhasePt → F1PhasePt} {A R : E → F1ZSym → F1ZSym}

private lemma gt_slice {p : E} (hp : p ∈ B)
    (h : AnalyticOnNhd ℂ (fun u : E × F1PhasePt => F u.1 u.2) (B ×ˢ U)) :
    AnalyticOnNhd ℂ (F p) U := by
  intro q hq
  exact (h (p,q) ⟨hp,hq⟩).comp (f := fun z : F1PhasePt => (p,z))
    (analyticAt_const.prod analyticAt_id)

private lemma gt_cut_edge (e : h912ForwardEdgeV1 B S U F A)
    (bo : IsOpen Ω) (bs : Ω ⊆ B) (no : IsOpen N) (nc : f1IsConic N) (ns : N ⊆ S)
    (to' : IsOpen T) (tc : f1IsConic T) (tu : T ⊆ U)
    (fm : ∀ p ∈ Ω, MapsTo (F p) T N) : h912ForwardEdgeV1 Ω N T F A := by
  refine ⟨bo,no,nc,to',tc,e.cont.mono (prod_mono bs tu),
    fun p hp q hq => e.homog p (bs hp) q (tu hq),fm,?_,?_⟩
  · exact fun p hp D I do' dc ds io ic is' =>
      e.sheaf p (bs hp) D I do' dc (ds.trans ns) io ic (is'.trans tu)
  · exact fun P D I po ps do' dc ds io ic is' =>
      e.transport P D I po (ps.trans bs) do' dc (ds.trans ns) io ic (is'.trans tu)

-- Both cancellations are inherited from H.2 on the SAME pair A, R.
private lemma gt_cut (e : h912InverseEdgeV1 B S U X Y F G A R)
    (bo : IsOpen Ω) (bs : Ω ⊆ B) (no : IsOpen N) (nc : f1IsConic N) (nx : N ⊆ X)
    (to' : IsOpen T) (tc : f1IsConic T) (ty : T ⊆ Y)
    (lo : IsOpen L) (lc : f1IsConic L) (ln : L ⊆ N)
    (wo : IsOpen W) (wc : f1IsConic W) (wt : W ⊆ T)
    (fm : ∀ p ∈ Ω, MapsTo (F p) T N) (gm : ∀ p ∈ Ω, MapsTo (G p) L T)
    (im : ∀ p ∈ Ω, MapsTo (F p) W L) :
    h912InverseEdgeV1 Ω N T L W F G A R := by
  have ns := nx.trans e.revSub
  have tu := ty.trans e.innerSub
  have lx := ln.trans nx
  refine ⟨gt_cut_edge e.fwd bo bs no nc ns to' tc tu fm,
    gt_cut_edge e.rev bo bs to' tc tu lo lc lx gm,ln,wo,wc,wt,im,
    fun p hp q hq => e.left p (bs hp) q (tu hq),?_,?_⟩
  · exact fun p hp D I Z do' dc ds io ic is' zo zc zs =>
      e.cancelSrc p (bs hp) D I Z do' dc (ds.trans ns) io ic (is'.trans tu)
        zo zc (zs.trans lx)
  · exact fun p hp D I Z do' dc ds io ic is' zo zc zs =>
      e.cancelTgt p (bs hp) D I Z do' dc (ds.trans tu) io ic (is'.trans lx)
        zo zc (zs.trans (wt.trans ty))

private lemma gt_conic_pull {D I : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (dc : f1IsConic D) (ic : f1IsConic I)
    (hf : ∀ p ∈ D, ∀ t : ℂ, t ≠ 0 → f (p.1,t • p.2) = ((f p).1,t • (f p).2)) :
    f1IsConic (D ∩ f ⁻¹' I) := by
  intro p hp t ht
  refine ⟨dc p hp.1 t ht,?_⟩
  rw [mem_preimage,hf p hp.1 t ht]
  exact ic _ hp.2 t ht

-- The phases are constant in the passive variables. Shrink the source
-- tube once and take its exact image as the reverse domain, preserving
-- the original H.2 operator pair and all its restriction identities.
private lemma dt_image (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    {f g : F1PhasePt → F1PhasePt} {p : E} {q : H3ModQ}
    (e : h912InverseEdgeV1 B S U X Y (fun _ => f) (fun _ => g) A R)
    (hp : p ∈ B) (no : IsOpen N) (nc : f1IsConic N) (nx : N ⊆ X)
    (hx : h1ChosenStraighteningAxisV1 q 1 ∈ Y)
    (hz : f (h1ChosenStraighteningAxisV1 q 1) ∈ N)
    (af : AnalyticOnNhd ℂ f U) (ag : AnalyticOnNhd ℂ g N)
    (right : ∀ z ∈ N, f (g z) = z) :
    ∃ (ρ a b : ℝ) (L : Set F1PhasePt),
      let T := h3Tube (ball q ρ) a b
      0 < ρ ∧ 0 < a ∧ 0 < b ∧ T ⊆ U ∧ L = f '' T ∧
      h912InverseEdgeV1 B N T L T (fun _ => f) (fun _ => g) A R := by
  let H := Y ∩ f ⁻¹' N
  have ho : IsOpen H := (af.mono e.innerSub).continuousOn.isOpen_inter_preimage e.innerOpen no
  have hc : f1IsConic H := gt_conic_pull e.innerConic nc
    (fun z h => e.fwd.homog p hp z (e.innerSub h))
  have xh : h1ChosenStraighteningAxisV1 q 1 ∈ H := ⟨hx,hz⟩
  obtain ⟨_,ρ,a,b,_,p',_,hρ,_,ha,_,hb,_,sub⟩ :=
    tube.1.2 (f := fun (_ : E) z => z) (q₀ := q) e.fwd.paramOpen
      isOpen_univ (show (0 : ℝ) < 1 from zero_lt_one) (show (0 : ℝ) < 1 from zero_lt_one)
      ho hc continuous_snd.continuousOn (fun _ _ _ _ _ _ => rfl) hp (mem_univ _) xh
  let T := h3Tube (ball q ρ) a b
  have th : T ⊆ H := sub p p'
  have ty : T ⊆ Y := th.trans inter_subset_left
  have tu := ty.trans e.innerSub
  have to' : IsOpen T := gt_tube_open isOpen_ball
  have tc : f1IsConic T := gt_tube_conic _ _ _
  have fm : MapsTo f T N := fun _ h => (th h).2
  let L := N ∩ g ⁻¹' T
  have lo : IsOpen L := ag.continuousOn.isOpen_inter_preimage no to'
  have lc : f1IsConic L := gt_conic_pull nc tc (fun z h => e.rev.homog p hp z (nx h))
  have into : MapsTo f T L := by
    intro z h
    exact ⟨fm h,show g (f z) ∈ T from (e.left p hp z (tu h)).symm ▸ h⟩
  have back : MapsTo g L T := fun _ h => h.2
  refine ⟨ρ,a,b,L,hρ,ha,hb,tu,?_,gt_cut e e.fwd.paramOpen Subset.rfl no nc nx
    to' tc ty lo lc inter_subset_left to' tc Subset.rfl
    (fun _ _ => fm) (fun _ _ => back) (fun _ _ => into)⟩
  exact Subset.antisymm (fun z h => ⟨g z,back h,right z h.1⟩) (image_subset_iff.mpr into)
end

/-- Read the diagonal of the generated edge on its actual chart.
Quantize the constant exchange with the given passive parameters and
use its fixed phase image for the reverse sheaf. -/
private theorem S_9_12_generated_disk_tube_v1_projective_v1_v1
    (axes : T_9_12_generated_disk_axes_v1_projective_v1)
    (quant : T_9_12_darboux_inverse_edge_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (liou : T_9_7_contact_lift_liouville_v1) :
    T_9_12_generated_disk_tube_v1_projective_v1 := by
  intro P src k a ha u v pick B Ω E M U Z A pt J L ψ ξ i q₀ hq₀ hq₁ μ₀ hμ
  obtain ⟨om,_,exchange,pair⟩ := axes src a ha u v
  have diag := pair i i q₀ q₀ hq₀ hq₁ hq₀ hq₁
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have parent : IsOpen (U i) ∧ f1IsConic (U i) ∧ pt q₀ 1 ∈ U i := by
    obtain ⟨_,V,_,r,h⟩ := diag.2.2 μ₀ hμ
    have e := h.2.2.2.2.2.1
    have rest := h.2.2.2.2.2.2.2.2.2
    have hr : 0 < r := rest.1
    have actual := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have old := (actual q₀ (mem_ball_self hr)).2.2.2 μ₀ hμ
    have hv := (old.2.2.2.2.2.2 1 one_ne_zero).2.1
    rw [diag.1] at hv
    exact ⟨e.fwd.srcOpen,e.fwd.srcConic,e.revSub hv⟩
  have aj : AnalyticOnNhd ℂ (fun z : E × P9Pt => J z.2) (M ×ˢ ball (Z q₀) 1) :=
    fun z _ => (gsJA z.2).comp analyticAt_snd
  have al : AnalyticOnNhd ℂ (fun z : E × P9Pt => L z.2) (M ×ˢ ball (J (Z q₀)) 1) :=
    fun z _ => (gsLA z.2).comp analyticAt_snd
  obtain ⟨Δ,_,_,S,T₁,X,Y,kQ,kInv,h⟩ :=
    quant M μ₀ (Z q₀) 1 (fun _ => J) (fun _ => L) (fun _ _ => 1)
      om hμ zero_lt_one aj al (fun _ _ => analyticAt_const) one_ne_zero
      (fun _ _ y _ w => by rw [one_mul]; exact (gsStrictExchange y w).1)
      (Eventually.of_forall fun z => gsLJ z.2) (Eventually.of_forall fun z => gsJL z.2)
  have dμ := h.2.1
  have sub := h.2.2.1
  have data := h.2.2.2.2.2.2.2.2.2.2.2
  have checked : h912InverseEdgeV1 Δ S T₁ X Y ψ ξ kQ kInv ∧
      (∀ p ∈ Δ, ∀ x ∈ X, ψ p (ξ p x) = x) ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ψ u.1 u.2) (Δ ×ˢ T₁) ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ξ u.1 u.2) (Δ ×ˢ X) := by
    have hξ : (fun _ : E => f1ContactSymplect L (fun _ => (1 : ℂ)⁻¹)) = ξ := by
      rw [inv_one]
    rw [← hξ]
    exact ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1⟩
  obtain ⟨e,right,af,ag⟩ := checked
  let N := X ∩ U i
  have no : IsOpen N := e.rev.tgtOpen.inter parent.1
  have nc : f1IsConic N := fun z hz t ht =>
    ⟨e.rev.tgtConic z hz.1 t ht,parent.2.1 z hz.2 t ht⟩
  have nx : N ⊆ X := inter_subset_left
  have hx : h1ChosenStraighteningAxisV1 q₀ 1 ∈ Y := by
    rw [gt_axis_lift]
    exact (data.2.2.2.2.2 1 one_ne_zero).1
  have hz : ψ μ₀ (h1ChosenStraighteningAxisV1 q₀ 1) ∈ N := by
    refine ⟨e.innerMaps μ₀ dμ hx,?_⟩
    have hit : ψ μ₀ (h1ChosenStraighteningAxisV1 q₀ 1) = pt q₀ 1 :=
      ((exchange q₀).2.2 μ₀ 1 one_ne_zero).1
    rw [hit]
    exact parent.2.2
  have jg := ag.mono (prod_mono (Subset.rfl : Δ ⊆ Δ) nx)
  have rr : ∀ p ∈ Δ, ∀ x ∈ N, ψ p (ξ p x) = x :=
    fun p hp x h => right p hp x (nx h)
  obtain ⟨ρ,a',b,L₀,hρ,ha',hb,tu,image,edge⟩ :=
    dt_image (f := ψ μ₀) (g := ξ μ₀) tube e dμ no nc nx hx hz
      (gt_slice (F := ψ) dμ af) (gt_slice (F := ξ) dμ jg) (rr μ₀ dμ)
  let T := h3Tube (ball q₀ ρ) a' b
  have lj := dt_liouville liou J gsJA (fun y w => (gsStrictExchange y w).1)
  have ll := dt_liouville liou L gsLA (fun y w => (gsStrictExchange y w).2)
  have center : q₀ ∈ ball q₀ ρ := mem_ball_self hρ
  refine ⟨Δ,ρ,a',b,N,L₀,T,kQ,kInv,h.1,dμ,sub,hρ,isOpen_ball,
    (convex_ball q₀ ρ).isPreconnected,center,ha',hb,inter_subset_right,
    edge,af.mono (prod_mono Subset.rfl tu),jg,rr,gt_axis center ha' hb one_ne_zero,
    ⟨Δ,1,h.1,dμ,zero_lt_one,fun _ _ x hx => lj x hx.1⟩,
    rfl,fun _ _ => image,fun _ _ => ⟨fun x hx => lj x hx.1,fun x hx => ll x hx.2.1⟩,?_⟩
  intro q hq t ht
  have axis : h1ChosenStraighteningAxisV1 q t ∈ T := gt_axis hq ha' hb ht
  refine ⟨axis,?_,fun p _ => (exchange q).2.2 p t ht⟩
  rw [image]
  exact ⟨_,axis,((exchange q).2.2 μ₀ t ht).1⟩


end ProjectiveStep1
end

-- Proof adapted from S_9_12_generated_disk_joint_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix BigOperators

-- Normalize at a single angle. The mark is the value of the signed
-- root itself, so the quotient contributes no residual scalar.
private lemma diskPrincipal {V : Set H3ModQ} {q₀ : H3ModQ} {R : H3ModQ → ℂ}
    {w : OpModSec} (hn : R q₀ ≠ 0)
    (h : ∀ p ∈ h1SymbolCone V, opModPrincipal 0 w p.1 p.2 =
      (R q₀ / R q₀) * R ![p.1.1,p.1.2]) :
    (∀ p ∈ h1SymbolCone V, opModPrincipal 0 w p.1 p.2 = R ![p.1.1,p.1.2]) ∧
    (∀ q ∈ V, ∀ s : ℂ, s ≠ 0 → opModPrincipal 0 w (q 0,q 1) s = R q) := by
  have h' : ∀ p ∈ h1SymbolCone V, opModPrincipal 0 w p.1 p.2 = R ![p.1.1,p.1.2] :=
    fun p hp => by rw [h p hp, div_self hn, one_mul]
  refine ⟨h', ?_⟩
  intro q hq s hs
  have eq : (![q 0,q 1] : H3ModQ) = q := funext fun l => by fin_cases l <;> rfl
  have hp : ((q 0,q 1),s) ∈ h1SymbolCone V := ⟨by simpa only [eq] using hq, hs⟩
  exact (h' _ hp).trans (congrArg R eq)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
/-- Take both standard charts at the prescribed parameter, apply the
variable-height tube theorem to the original directed edge and apply
the pointed intertwiner theorem to precisely the resulting words. -/
private theorem S_9_12_generated_disk_joint_v1_projective_v1_v1
    (axes : T_9_12_generated_disk_axes_v1_projective_v1)
    (tube : T_9_12_generated_disk_tube_v1_projective_v1)
    (height : T_9_12_variable_height_edge_tubes_v1)
    (pointed : T_9_12_pointed_standard_intertwiner_v1) :
    T_9_12_generated_disk_joint_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E M U b Z A pt J L ψ ξ point C f op chart
  obtain ⟨om,keep,exchange,pair⟩ := axes src a ha u v
  refine ⟨om,keep,exchange,?_⟩
  intro i j σ τ χ η R α lam β comparison q₀ r₀ hq₀ hq₁ hr₀ hr₁ same
  have common := pair i j q₀ r₀ hq₀ hq₁ hr₀ hr₁ same
  have eq : χ q₀ = r₀ := common.1
  refine ⟨eq,common.2.1,?_⟩
  intro μ₀ hμ
  obtain ⟨Δ,V,W,ρ,old⟩ := common.2.2 μ₀ hμ
  have edge := old.2.2.2.2.2
  have angle := edge.2.2.2.2
  have analytic := angle.2.2.2.2
  have inverse := analytic.2.2.2.2.2.2
  have center : q₀ ∈ ball q₀ ρ := mem_ball_self angle.1
  have hn : R q₀ ≠ 0 := (inverse.2.2.1 q₀ center).1
  obtain ⟨Bi,ρi,ai,bi,Ni,Li,Wi,ki,kiInv,hi⟩ := tube src a ha u v i q₀ hq₀ hq₁ μ₀ hμ
  obtain ⟨Bj,ρj,aj,bj,Nj,Lj,Wj,kj,kjInv,hj⟩ :=
    tube src a ha u v j (χ q₀) (eq.symm ▸ hr₀) (eq.symm ▸ hr₁) μ₀ hμ
  have vi := hi.2.2.2.2
  have vj := hj.2.2.2.2
  have ei := vi.2.2.2.2.2.2
  have ej := vj.2.2.2.2.2.2
  -- The height factor comes from the central edge, independently of
  -- either fixed exchange. Keep the full cone data for both parents.
  obtain ⟨Λ,ρt,ρs,zt,ht,zs,hs,X,Y,M₁,N₁,joined⟩ :=
    height μ₀ q₀ χ η R lam M (ball q₀ ρ) (χ '' ball q₀ ρ)
      (ball q₀ ρi) (ball (χ q₀) ρj) ai bi aj bj
      om hμ isOpen_ball center angle.2.1 angle.2.2.2.1
      analytic.1 analytic.2.1 analytic.2.2.1 analytic.2.2.2.2.1 inverse.1 inverse.2.2.1
      vi.1 vi.2.2.1 vi.2.2.2.1 vi.2.2.2.2.1 hi.2.1
      ei.1 ei.2.1 ei.2.2.1 ei.2.2.2.1 ei.2.2.2.2.1 ei.2.2.2.2.2.1
      vj.1 vj.2.2.1 vj.2.2.2.1 vj.2.2.2.2.1 hj.2.1
      ej.1 ej.2.1 ej.2.2.1 ej.2.2.2.1 ej.2.2.2.2.1 ej.2.2.2.2.2.1
      old.2.1 edge.1 edge.2.1 edge.2.2.1 edge.2.2.2.1
      inverse.2.2.2.1 inverse.2.2.2.2.1
  have sub := joined.2.2.2.2.2
  have windows := sub.2.2.2.2.2.2.2.2.2.2
  have dom := windows.2.2.2
  have sizes := dom.2.2.2.2.2.2.2
  have holo := sizes.2.2.2.2
  have sym := holo.2.2.2.2.2.2
  let Φ := h912RechartPhaseV1 ψ (f i j) ξ
  let ΦInv := h912RechartPhaseV1 ψ (f j i) ξ
  let K := h912RechartOpV1 ki (op i j) kjInv
  let KInv := h912RechartOpV1 kj (op j i) kiInv
  obtain ⟨Ω',St,Ss,z,t,F,G,h⟩ :=
    pointed E Λ μ₀ (ball (χ q₀) ρs) (ball q₀ ρt) q₀ zs hs zt ht
      Φ ΦInv χ η lam (fun _ => R) K KInv (fun _ => R q₀)
      dom.1 dom.2.1 dom.2.2.1 dom.2.2.2.1 dom.2.2.2.2.1
      dom.2.2.2.2.2.1 dom.2.2.2.2.2.2.1
      sizes.1 sizes.2.1 sizes.2.2.1 sizes.2.2.2.1
      holo.1 holo.2.1 holo.2.2.1 holo.2.2.2.1 holo.2.2.2.2.1 holo.2.2.2.2.2.1
      sym.1 sym.2.1 sym.2.2.1 sym.2.2.2.1 sym.2.2.2.2.1 sym.2.2.2.2.2.1 sym.2.2.2.2.2.2
      (fun _ _ => analyticAt_const) (fun _ _ => hn)
  have tgt := h.2.2.2
  have orig := tgt.2.2.2.2
  have both := orig.2.2.2.2
  have act := both.2.2.2.2.2.2
  have semi := act.2.2.2.2
  refine ⟨Ω',St,Ss,z,t,F,G,h.1,h.2.1,h.2.2.1.trans joined.1,tgt.1,tgt.2.1,tgt.2.2.1,
    orig.1,orig.2.1,orig.2.2.1,both.1,both.2.1,both.2.2.1,both.2.2.2.2.1,?_,
    act.2.1,act.2.2.1,act.2.2.2.1,?_,?_⟩
  · intro μ hμ'
    have value := act.1 μ hμ'
    have principal := diskPrincipal (V := St) (R := R) (w := F μ opModGen0) hn value.2
    refine ⟨value.1,principal.1,?_⟩
    intro he q hq s hne
    have inside : q ∈ ball q₀ ρ := sub.1 (tgt.2.2.2.1 hq)
    have actual := (inverse.2.2.2.2.2 q inside).2.2.2 μ (joined.1 (h.2.2.1 hμ'))
    exact (principal.2 q hq s hne).trans (actual.2.2.2.2.2.1 he).2
  · exact fun μ hμ' X' Y' ox sx oy sy => (semi.1 μ hμ' X' Y' ox sx oy sy).2.2
  · exact ⟨Δ,V,W,ρ,Bi,ρi,ai,bi,Ni,Li,Wi,ki,kiInv,Bj,ρj,aj,bj,Nj,Lj,Wj,kj,kjInv,
      Λ,ρt,ρs,zt,ht,zs,hs,X,Y,M₁,N₁,h.2.2.1,tgt.2.2.2.1,orig.2.2.2.1,
      both.2.2.2.1,both.2.2.2.2.2.1,hi,hj,old,joined,semi⟩


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_generated_disk_joint_v1_projective_v1_v1
    (arg0 : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (arg1 : T_9_12_generated_ray_germ_v1)
    (arg2 : T_9_12_generated_inverse_edges_v1_projective_v1)
    (arg3 : T_9_12_darboux_inverse_edge_v1)
    (arg4 : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (arg5 : T_9_7_contact_lift_liouville_v1)
    (arg6 : T_9_12_variable_height_edge_tubes_v1)
    (arg7 : T_9_12_pointed_standard_intertwiner_v1) :
    T_9_12_generated_disk_joint_v1_projective_v1 := by
  have aux0 : T_9_12_generated_disk_axes_v1_projective_v1 := @ProjectiveStep0.S_9_12_generated_disk_axes_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2)
  have aux1 : T_9_12_generated_disk_tube_v1_projective_v1 := @ProjectiveStep1.S_9_12_generated_disk_tube_v1_projective_v1_v1 (@aux0) (@arg3) (@arg4) (@arg5)
  exact @ProjectiveStep2.S_9_12_generated_disk_joint_v1_projective_v1_v1 (@aux0) (@aux1) (@arg6) (@arg7)

end ProjectiveTwistorEinsteinGerms.Cards
end
