module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_root_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_nonzero_descent_v5
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c1_rootTrans_cocycle (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0)
    (h1' : σ.1 ≠ γ.1 → q.1 ≠ 0) (h2' : σ.2 ≠ γ.2 → q.2 ≠ 0) :
    h4P1RootTrans σ τ q * h4P1RootTrans τ γ (p1p1Coord σ τ q) = h4P1RootTrans σ γ q := by
  have h1d : ∀ (a b c : Bool) (z : ℂ), (a ≠ b → z ≠ 0) → (a ≠ c → z ≠ 0) →
      (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) *
      (if b = c then (1 : ℂ) else (h4P1Phase b / h4P1Phase c) * (if a = b then z else z⁻¹)⁻¹) =
      (if a = c then (1 : ℂ) else (h4P1Phase a / h4P1Phase c) * z⁻¹) := by
    intro a b c z hab hac
    cases a <;> cases b <;> cases c <;> simp [h4P1Phase, inv_inv]
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  unfold h4P1RootTrans p1p1Coord p1FactorCoord
  have e1 := h1d σ.1 τ.1 γ.1 q.1 h1 h1'
  have e2 := h1d σ.2 τ.2 γ.2 q.2 h2 h2'
  calc _ = ((if σ.1 = τ.1 then (1 : ℂ) else (h4P1Phase σ.1 / h4P1Phase τ.1) * q.1⁻¹) *
            (if τ.1 = γ.1 then (1 : ℂ) else (h4P1Phase τ.1 / h4P1Phase γ.1) * (if σ.1 = τ.1 then q.1 else q.1⁻¹)⁻¹)) *
           ((if σ.2 = τ.2 then (1 : ℂ) else (h4P1Phase σ.2 / h4P1Phase τ.2) * q.2⁻¹) *
            (if τ.2 = γ.2 then (1 : ℂ) else (h4P1Phase τ.2 / h4P1Phase γ.2) * (if σ.2 = τ.2 then q.2 else q.2⁻¹)⁻¹)) := by ring
    _ = _ := by rw [e1, e2]


private lemma rootIn {σ τ : P1P1Chart} {q : ℂ × ℂ} (nz : h4P1RootTrans σ τ q ≠ 0) :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) := by
  constructor
  · intro a b
    exact nz (by simp [h4P1RootTrans,a,b])
  · intro a b
    exact nz (by simp [h4P1RootTrans,a,b])

private lemma phaseAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : E → H3ModQ} {μ : E} (aw : AnalyticAt ℂ w μ)
    (σ τ : P1P1Chart) (nz : h4P1RootTrans σ τ (w μ 0,w μ 1) ≠ 0) :
    AnalyticAt ℂ (fun s => h4P1RootTrans σ τ (w s 0,w s 1)) μ := by
  have ax (i : Fin 2) : AnalyticAt ℂ (fun y => w y i) μ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt (w μ)).comp aw
  unfold h4P1RootTrans
  apply AnalyticAt.mul
  · by_cases h : σ.1 = τ.1
    · simp only [h,ite_true]
      exact analyticAt_const
    · simp only [ite_eq_right h]
      exact analyticAt_const.mul ((ax 0).inv ((rootIn nz).1 h))
  · by_cases h : σ.2 = τ.2
    · simp only [h,ite_true]
      exact analyticAt_const
    · simp only [ite_eq_right h]
      exact analyticAt_const.mul ((ax 1).inv ((rootIn nz).2 h))

theorem S_h_4_relative_root_descent_v6_v1
    (desc : T_h_3_nonzero_descent_v5) :
    T_h_4_relative_root_descent_v6 := by
  intro E α _ _ S Z σ w J U R c solves op shape cov lc aw aj eq mult
  have an (i j) (z) (hz : z ∈ U i ∩ U j) : AnalyticOnNhd ℂ (fun μ => c μ i j z) S := by
    intro μ hm
    have e := eq _ hm i j _ hz
    have ar : AnalyticAt ℂ (fun y => R y i j z) μ := by
      refine (phaseAt (aw i z hz.1 μ hm) (σ μ i) (σ μ j) e.1).congr ?_
      filter_upwards [lc i μ hm,lc j μ hm] with y a b
      dsimp only [R]
      rw [a,b]
    exact ar.div (aj i j z hz μ hm) e.2.1
  have prod (μ) (hm : μ ∈ S) (i j k) (z) (hz : z ∈ U i ∩ U j ∩ U k) :
      c μ i j z * c μ j k z = c μ i k z := by
    obtain ⟨nz,_,e,_⟩ := eq μ hm i j _ hz.1
    have first := rootIn nz
    have last := rootIn (eq μ hm i k z ⟨hz.1.1,hz.2⟩).1
    have idr := h4c1_rootTrans_cocycle (σ μ i) (σ μ j) (σ μ k) _ first.1 first.2 last.1 last.2
    rw [e] at idr
    dsimp only [c,R]
    rw [div_mul_div_comm,idr,mult μ hm i j k z hz]
  refine ⟨an,prod,?_⟩
  intro o r ar rn
  obtain ⟨a,aa,atμ⟩ := desc S Z o c op shape cov (fun μ hm i j =>
    ⟨fun z hz => div_ne_zero (eq μ hm i j z hz).1 (eq μ hm i j z hz).2.1,
      fun z hz => (eq μ hm i j z hz).2.2.2, prod μ hm i j⟩) an
  refine ⟨fun μ i => r μ * a μ i,fun i μ h => (ar μ h).mul (aa i μ h),?_⟩
  intro μ hm
  obtain ⟨e,ne,act,un⟩ := atμ μ hm
  refine ⟨(congrArg (r μ * ·) e).trans (mul_one _),fun i => mul_ne_zero (rn _ hm) (ne i),?_,?_⟩
  · intro i j z hz
    change r μ * a μ i * c μ i j z = r μ * a μ j
    rw [mul_assoc,act i j z hz]
  · intro f hf i
    rw [← mul_assoc,div_mul_cancel₀ _ (rn _ hm)]
    exact un f hf i

end ProjectiveTwistorEinsteinGerms.Cards
end
