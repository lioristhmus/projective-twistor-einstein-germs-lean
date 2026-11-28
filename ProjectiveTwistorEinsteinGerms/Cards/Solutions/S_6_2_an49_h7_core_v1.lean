module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_h7_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an35_sky_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an46_hvel
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Tactic.FinCases

/-!
# Proof card: clause (7) (`h7`) ray equation from the AN7 core (Section 6.2, Supplier #9)

Self-contained proof of `T_6_2_an49_h7_core` from `T_4_2_sky_branch`, `T_4_2_hit_estimates`,
`T_4_2_sky_kodaira`, `T_6_2_an35_sky_hit`, `T_6_2_an32_time_clock`, `T_6_2_an49_density_group`,
and `T_6_2_an46_hvel`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology Classical

private def an49h7PhysSky (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (x : MPt) (a b : Bool) (u : ℂ × ℂ) : K5Chart × P9Pt :=
  Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)

private def an49h7PhysRead (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) (i : K5Chart) (a b : Bool) (u : ℂ × ℂ)
    (y : MPt) : P9Pt :=
  φ₀ (Q₀ y (!a) (!b) (-u.1, -u.2)).1 i (Q₀ y (!a) (!b) (-u.1, -u.2)).2

private theorem an49h7_ite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem an49h7_ite_neg {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem an49h7_dite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a : p → α} {b : ¬p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem an49h7_pullbackPair (χ : Point → Point) (g : MetricField) (x u v : Point) :
    metricPair (ActualNonlinearMetricPullback.pullback χ g x) u v =
      metricPair (g (χ x)) (fderiv ℂ χ x u) (fderiv ℂ χ x v) := by
  unfold metricPair ActualNonlinearMetricPullback.pullback
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_mulVec,
    ContinuousLinearMap.coe_coe]

private theorem an49h7_scalar {a σ P : ℂ} (hσ : σ ≠ 0) :
    σ ^ 2 * ((a * σ ^ 2)⁻¹ * P) = a⁻¹ * P := by
  have h2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_comm (σ ^ 2) a⁻¹, mul_assoc a⁻¹,
    mul_inv_cancel₀ h2, mul_one]

private theorem an49h7_rayEqLeft (Y : StoredRayTuple ℂ) (g : MetricField) (Γ : ℂ → Point)
    (T : ℂ → ℂ) {a s : ℂ} {Γ' : Point} {L : Point →L[ℂ] Point}
    (hX : HasDerivAt (an18Ray (storedEval Y false) Γ T a)
      ((a * Y (.density false) (storedEval Y false (Γ (T (s / a)))) ^ 2)⁻¹ • L Γ') s)
    (hL : HasFDerivAt (storedEval Y false) L (Γ (T (s / a))))
    (hI : DifferentiableAt ℂ (storedEval Y true) (storedEval Y false (Γ (T (s / a)))))
    (hIE : ∀ᶠ y in 𝓝 (Γ (T (s / a))), storedEval Y true (storedEval Y false y) = y)
    (hσ : Y (.density false) (storedEval Y false (Γ (T (s / a)))) ≠ 0) (v : MPt) :
    metricPair (generationAuxMetric Y g (an18Ray (storedEval Y false) Γ T a s))
        (deriv (an18Ray (storedEval Y false) Γ T a) s) v =
      a⁻¹ * metricPair (g (Γ (T (s / a)))) Γ'
        (fderiv ℂ (storedEval Y true) (an18Ray (storedEval Y false) Γ T a s) v) := by
  have hXs : an18Ray (storedEval Y false) Γ T a s = storedEval Y false (Γ (T (s / a))) := rfl
  have hid : (fderiv ℂ (storedEval Y true) (storedEval Y false (Γ (T (s / a))))).comp L =
      ContinuousLinearMap.id ℂ Point := by
    have h1 : HasFDerivAt (storedEval Y true ∘ storedEval Y false)
        ((fderiv ℂ (storedEval Y true) (storedEval Y false (Γ (T (s / a))))).comp L)
        (Γ (T (s / a))) :=
      HasFDerivAt.comp (g := storedEval Y true) (f := storedEval Y false) (Γ (T (s / a)))
        hI.hasFDerivAt hL
    have h2 : HasFDerivAt (storedEval Y true ∘ storedEval Y false)
        (ContinuousLinearMap.id ℂ Point) (Γ (T (s / a))) :=
      (hasFDerivAt_id (Γ (T (s / a)))).congr_of_eventuallyEq hIE
    exact h1.unique h2
  have hIx : storedEval Y true (storedEval Y false (Γ (T (s / a)))) = Γ (T (s / a)) :=
    hIE.self_of_nhds
  have hLΓ : fderiv ℂ (storedEval Y true) (storedEval Y false (Γ (T (s / a)))) (L Γ') = Γ' := by
    have h := congrArg (fun M : Point →L[ℂ] Point => M Γ') hid
    simpa using h
  have hp := an49h7_pullbackPair (storedEval Y true) g (storedEval Y false (Γ (T (s / a))))
    ((a * Y (.density false) (storedEval Y false (Γ (T (s / a)))) ^ 2)⁻¹ • L Γ') v
  rw [hX.deriv, hXs]
  unfold generationAuxMetric
  unfold metricPair at hp ⊢
  rw [Matrix.smul_mulVec, dotProduct_smul, hp, hIx, map_smul, hLΓ, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  exact an49h7_scalar hσ

private theorem an49h7_skyKod_pulled {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (x v : MPt) (a b : Bool)
    (z : ℂ × ℂ) (i : ι) (I : MPt → MPt) (Φ : MPt → (Fin 5 → ℂ)) (M' : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₀ : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (g : MetricField) (N : MPt) (lam κ : ℂ)
    (hQ : ∀ᶠ x' in 𝓝 x, atlasCoord φ (Q x' a b z) i = M' (Φ (I x')))
    (hI : DifferentiableAt ℂ I x) (hΦ : DifferentiableAt ℂ Φ (I x))
    (hM : DifferentiableAt ℂ M' (Φ (I x)))
    (hmoser : ∀ ξ, α i (M' (Φ (I x))) (fderiv ℂ M' (Φ (I x)) ξ) = lam * α₀ (Φ (I x)) ξ)
    (hkod : ∀ u : MPt, α₀ (Φ (I x)) (fderiv ℂ Φ (I x) u) = κ * metricPair (g (I x)) N u) :
    skyKod φ α Q x v a b z i = lam * κ * metricPair (g (I x)) N (fderiv ℂ I x v) := by
  have hx : atlasCoord φ (Q x a b z) i = M' (Φ (I x)) := hQ.self_of_nhds
  have hcomp : HasFDerivAt (fun x' => M' (Φ (I x')))
      ((fderiv ℂ M' (Φ (I x))).comp ((fderiv ℂ Φ (I x)).comp (fderiv ℂ I x))) x := by
    have h1 : HasFDerivAt (Φ ∘ I) ((fderiv ℂ Φ (I x)).comp (fderiv ℂ I x)) x :=
      HasFDerivAt.comp (g := Φ) (f := I) x hΦ.hasFDerivAt hI.hasFDerivAt
    exact HasFDerivAt.comp (g := M') (f := Φ ∘ I) x hM.hasFDerivAt h1
  have hd : fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i) x =
      (fderiv ℂ M' (Φ (I x))).comp ((fderiv ℂ Φ (I x)).comp (fderiv ℂ I x)) :=
    (hcomp.congr_of_eventuallyEq hQ).fderiv
  unfold skyKod
  rw [hd, hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hmoser, hkod,
    mul_assoc]

private theorem an49h7_rayEquation (Y : StoredRayTuple ℂ) (g : MetricField) (Γ : ℂ → Point)
    (T : ℂ → ℂ) {a s : ℂ} {Γ' : Point} {L : Point →L[ℂ] Point}
    (hX : HasDerivAt (an18Ray (storedEval Y false) Γ T a)
      ((a * Y (.density false) (storedEval Y false (Γ (T (s / a)))) ^ 2)⁻¹ • L Γ') s)
    (hL : HasFDerivAt (storedEval Y false) L (Γ (T (s / a))))
    (hI : DifferentiableAt ℂ (storedEval Y true) (storedEval Y false (Γ (T (s / a)))))
    (hIE : ∀ᶠ y in 𝓝 (Γ (T (s / a))), storedEval Y true (storedEval Y false y) = y)
    (hσ : Y (.density false) (storedEval Y false (Γ (T (s / a)))) ≠ 0)
    {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (A B : Bool) (z : ℂ × ℂ) (i : ι)
    (Φ : MPt → (Fin 5 → ℂ)) (M' : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₀ : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (N : MPt) (lam κ : ℂ)
    (hQ : ∀ᶠ x' in 𝓝 (an18Ray (storedEval Y false) Γ T a s),
      atlasCoord φ (Q x' A B z) i = M' (Φ (storedEval Y true x')))
    (hΦ : DifferentiableAt ℂ Φ (Γ (T (s / a))))
    (hM : DifferentiableAt ℂ M' (Φ (Γ (T (s / a)))))
    (hmoser : ∀ ξ, α i (M' (Φ (Γ (T (s / a))))) (fderiv ℂ M' (Φ (Γ (T (s / a)))) ξ) =
      lam * α₀ (Φ (Γ (T (s / a)))) ξ)
    (hkod : ∀ w : MPt, α₀ (Φ (Γ (T (s / a)))) (fderiv ℂ Φ (Γ (T (s / a))) w) =
      κ * metricPair (g (Γ (T (s / a)))) N w)
    (hvel : κ • N = Γ') (hlam : lam = a⁻¹) (v : MPt) :
    metricPair (generationAuxMetric Y g (an18Ray (storedEval Y false) Γ T a s))
        (deriv (an18Ray (storedEval Y false) Γ T a) s) v =
      skyKod φ α Q (an18Ray (storedEval Y false) Γ T a s) v A B z i := by
  have hIx : storedEval Y true (an18Ray (storedEval Y false) Γ T a s) = Γ (T (s / a)) :=
    hIE.self_of_nhds
  have hmatch : (lam * κ) • N = a⁻¹ • Γ' := by rw [mul_smul, hvel, hlam]
  have hK : skyKod φ α Q (an18Ray (storedEval Y false) Γ T a s) v A B z i =
      (lam * κ) * metricPair (g (Γ (T (s / a)))) N
        (fderiv ℂ (storedEval Y true) (an18Ray (storedEval Y false) Γ T a s) v) := by
    have hI' : DifferentiableAt ℂ (storedEval Y true) (an18Ray (storedEval Y false) Γ T a s) := hI
    rw [← hIx] at hΦ hM hmoser hkod
    have h := an49h7_skyKod_pulled φ α Q (an18Ray (storedEval Y false) Γ T a s) v A B z i
      (storedEval Y true) Φ M' α₀ g N lam κ hQ hI' hΦ hM hmoser hkod
    rw [h, hIx]
  rw [an49h7_rayEqLeft Y g Γ T hX hL hI hIE hσ v, hK]
  unfold metricPair
  rw [← smul_eq_mul (lam * κ), ← smul_dotProduct, hmatch, smul_dotProduct, smul_eq_mul]

private theorem an49h7_pulledSkyRep_spec {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (x : MPt) (a b : Bool) (u : ℂ × ℂ)
    (hex : ∃ k, (an49h7PhysSky Y Q₀ x a b u).2 ∈ O₀ (an49h7PhysSky Y Q₀ x a b u).1 k ∧
      φ₀ (an49h7PhysSky Y Q₀ x a b u).1 k (an49h7PhysSky Y Q₀ x a b u).2 ∈
        storedMoser Y k false '' V k) :
    ∃ k p, p ∈ storedMoser Y k false '' V k ∧
      an49PulledSkyRep Y V O₀ φ₀ Q₀ x a b u = (k, storedMoser Y k true p) ∧
      ((k = (an49h7PhysSky Y Q₀ x a b u).1 ∧ p = (an49h7PhysSky Y Q₀ x a b u).2) ∨
        ((an49h7PhysSky Y Q₀ x a b u).2 ∈ O₀ (an49h7PhysSky Y Q₀ x a b u).1 k ∧
          p = φ₀ (an49h7PhysSky Y Q₀ x a b u).1 k (an49h7PhysSky Y Q₀ x a b u).2)) := by
  by_cases h1 : (an49h7PhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (an49h7PhysSky Y Q₀ x a b u).1 false '' V (an49h7PhysSky Y Q₀ x a b u).1
  · exact ⟨_, _, h1, an49h7_ite_pos h1, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨hex.choose, _, hex.choose_spec.2, ?_, Or.inr ⟨hex.choose_spec.1, rfl⟩⟩
    exact (an49h7_ite_neg h1).trans (an49h7_dite_pos hex)

private theorem an49h7_rep_read {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    (s1 : K5Chart) (s2 : P9Pt) (k j : K5Chart) (p : P9Pt)
    (hp : p ∈ storedMoser Y k false '' V k)
    (hcase : (k = s1 ∧ p = s2) ∨ (s2 ∈ O₀ s1 k ∧ p = φ₀ s1 k s2))
    (hj : s2 ∈ O₀ s1 j) (himg : φ₀ s1 j s2 ∈ storedMoser Y j false '' V j) :
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀) (k, storedMoser Y k true p) j ∧
      atlasCoord (launchConjugateTransition Y φ₀) (k, storedMoser Y k true p) j =
        storedMoser Y j true (φ₀ s1 j s2) := by
  obtain ⟨v, hv, hMv⟩ := hp
  have hMi : storedMoser Y k true p = v := by
    rw [← hMv]
    exact left k v hv
  have hback : storedMoser Y k false (storedMoser Y k true p) = p := by
    rw [hMi, hMv]
  have hkj : p ∈ O₀ k j ∧ φ₀ k j p = φ₀ s1 j s2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
    · exact ⟨hj, rfl⟩
    · have hmap : φ₀ s1 k s2 ∈ O₀ k s1 := hatlas.2.2.2.2.1 s1 k hk
      have hinv : φ₀ k s1 (φ₀ s1 k s2) = s2 := hatlas.2.2.2.2.2.1 s1 k s2 hk
      have hco := hatlas.2.2.2.2.2.2.1 k s1 j (φ₀ s1 k s2) hmap (by rw [hinv]; exact hj)
      rw [hinv] at hco
      exact ⟨hco.1, hco.2.symm⟩
  refine ⟨?_, ?_⟩
  · show storedMoser Y k true p ∈ launchConjugateOverlap Y V O₀ φ₀ k j
    refine ⟨?_, ?_, ?_⟩
    · show storedMoser Y k true p ∈ V k
      rw [hMi]
      exact hv
    · show storedMoser Y k false (storedMoser Y k true p) ∈ O₀ k j
      rw [hback]
      exact hkj.1
    · show φ₀ k j (storedMoser Y k false (storedMoser Y k true p)) ∈
        storedMoser Y j false '' V j
      rw [hback, hkj.2]
      exact himg
  · show storedMoser Y j true (φ₀ k j (storedMoser Y k false (storedMoser Y k true p))) =
      storedMoser Y j true (φ₀ s1 j s2)
    rw [hback, hkj.2]

private theorem an49h7_hQ_swap {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    (i : K5Chart) (a b : Bool) (u : ℂ × ℂ) (x : MPt)
    (hnear : ∀ᶠ x' in 𝓝 x,
      (x' ∈ Metric.ball (0 : MPt) r → (an49h7PhysSky Y Q₀ x' a b u).2 ∈
        storedMoser Y (an49h7PhysSky Y Q₀ x' a b u).1 false '' V (an49h7PhysSky Y Q₀ x' a b u).1) ∧
      (an49h7PhysSky Y Q₀ x' a b u).2 ∈ O₀ (an49h7PhysSky Y Q₀ x' a b u).1 i ∧
      φ₀ (an49h7PhysSky Y Q₀ x' a b u).1 i (an49h7PhysSky Y Q₀ x' a b u).2 ∈
        storedMoser Y i false '' V i) :
    ∀ᶠ x' in 𝓝 x,
      atlasCoord (launchConjugateTransition Y φ₀)
          (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x' a b u) i =
        storedMoser Y i true (an49h7PhysRead φ₀ Q₀ i a b u (storedEval Y true x')) := by
  filter_upwards [hnear] with x' hx'
  by_cases hx : x' ∈ Metric.ball (0 : MPt) r
  · have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x' a b u =
        ((an49h7PhysSky Y Q₀ x' a b u).1,
          storedMoser Y (an49h7PhysSky Y Q₀ x' a b u).1 true (an49h7PhysSky Y Q₀ x' a b u).2) :=
      an49h7_ite_pos hx
    rw [e]
    exact (an49h7_rep_read hatlas left _ _ _ i _ (hx'.1 hx) (Or.inl ⟨rfl, rfl⟩) hx'.2.1 hx'.2.2).2
  · obtain ⟨k, p, hp, heq, hcase⟩ :=
      an49h7_pulledSkyRep_spec (V := V) (O₀ := O₀) (φ₀ := φ₀) x' a b u ⟨i, hx'.2.1, hx'.2.2⟩
    have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x' a b u =
        (k, storedMoser Y k true p) :=
      (an49h7_ite_neg hx).trans heq
    rw [e]
    exact (an49h7_rep_read hatlas left _ _ k i p hp hcase hx'.2.1 hx'.2.2).2

private theorem an49h7_left_of_prescribed {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P α D Y) :
    ∀ k, ∀ v ∈ D.chart k, storedMoser Y k true (storedMoser Y k false v) = v := by
  obtain ⟨_, _, hPj⟩ := hP
  exact fun k v hv => (hPj k v hv).2.2.1

private theorem an49h7_hatlas_of_witness {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) :
    IsHoloAtlas 5 (fun i => canonChart W.chartRadius (P.physicalChart i))
      (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart i) (P.physicalChart j))
      (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart) := by
  obtain ⟨-, -, -, -, -, hall⟩ := hW
  obtain ⟨-, -, -, -, -, -, hray, -, hobj, -⟩ := hall p hp ε hε
  rw [hray] at hobj
  exact hobj.1.1.1

private theorem an49h7_hin_of_same {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₁ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} (hatlas : IsHoloAtlas 5 U₁ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    (old : K5Chart × P9Pt) (j : K5Chart) (z : P9Pt)
    (hold : AtlasInChart O₀ old j) (hco : atlasCoord φ₀ old j = storedMoser Y j false z)
    (hsame : AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀)
      (old.1, storedMoser Y old.1 true old.2) (j, z)) :
    old.2 ∈ storedMoser Y old.1 false '' V old.1 := by
  have h1 : storedMoser Y old.1 true old.2 ∈ V old.1 ∧
      storedMoser Y old.1 false (storedMoser Y old.1 true old.2) ∈ O₀ old.1 j ∧
      φ₀ old.1 j (storedMoser Y old.1 false (storedMoser Y old.1 true old.2)) ∈
        storedMoser Y j false '' V j := hsame.1
  have h2 : storedMoser Y j true (φ₀ old.1 j (storedMoser Y old.1 false
      (storedMoser Y old.1 true old.2))) = z := hsame.2
  obtain ⟨hv, hMv, z'', hz'', hz''eq⟩ := h1
  have hzz : z'' = z := by
    rw [← hz''eq, left j z'' hz''] at h2
    exact h2
  have hφ : φ₀ old.1 j (storedMoser Y old.1 false (storedMoser Y old.1 true old.2)) =
      φ₀ old.1 j old.2 := by
    rw [← hz''eq, hzz]
    exact hco.symm
  have hold' : old.2 ∈ O₀ old.1 j := hold
  have hback := congrArg (φ₀ j old.1) hφ
  rw [hatlas.2.2.2.2.2.1 old.1 j _ hMv, hatlas.2.2.2.2.2.1 old.1 j _ hold'] at hback
  exact ⟨_, hv, hback⟩

private theorem an49h7_hin_of_core {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hW : IsCartanGenerationWitness P a W) (core : AN49LaunchCore P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc)
    {c₁ : K5Chart → K5Chart → P9Pt → ℂ} {G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {I X T : K5Chart → P9Pt → (Fin 6 → ℂ)}
    (hray : B.ray p ε = an49NormalizedRay B.D (B.Y p ε)
      (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart i) (P.physicalChart j))
      (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
      c₁ (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
      G H I X T) :
    ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
          W.chartRadius P.physicalChart) x a b u).2 ∈
        storedMoser (B.Y p ε) (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
          W.timeRadius W.chartRadius P.physicalChart) x a b u).1 false ''
          B.D.chart (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
            W.timeRadius W.chartRadius P.physicalChart) x a b u).1 := by
  have hpb : p ∈ a.base := core.1.2.2 hp
  have hεW : ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    (Metric.mem_closedBall.mp hε).trans core.2.2.2.1.le
  have hP := (core.2.2.2.2.2 p hp ε hε).2.1
  have hpush := (core.2.2.2.2.2 p hp ε hε).2.2.2.2.2.1
  have hWray := (hW.2.2.2.2.2 p hpb ε hεW).2.2.2.2.2.2.1
  rw [hWray, hray] at hpush
  unfold IsPushedForwardSkies an49NormalizedRay at hpush
  intro x hx a b u
  obtain ⟨j, z, _, hold, hco, hsame⟩ := hpush x hx a b u
  exact an49h7_hin_of_same (an49h7_hatlas_of_witness hW hpb hεW)
    (an49h7_left_of_prescribed hP) (an49h7PhysSky (B.Y p ε) _ x a b u) j z hold hco hsame

private theorem an49h7_analyticLocalRightOfLeft {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (F J : E → E) (a : E)
    (af : AnalyticAt ℂ F a) (aj : AnalyticAt ℂ J (F a))
    (left : ∀ᶠ x in 𝓝 a, J (F x) = x) :
    ∀ᶠ y in 𝓝 (F a), F (J y) = y := by
  have d := (aj.differentiableAt.hasFDerivAt.comp a af.differentiableAt.hasFDerivAt)
  have h : HasFDerivAt (id : E → E) ((fderiv ℂ J (F a)).comp (fderiv ℂ F a)) a :=
    d.congr_of_eventuallyEq (left.mono fun x hx => hx.symm)
  have e := h.unique (hasFDerivAt_id a)
  have inj : Function.Injective (fderiv ℂ F a) := by
    intro x y eq
    have l (v : E) : fderiv ℂ J (F a) (fderiv ℂ F a v) = v :=
      congrArg (fun L : E →L[ℂ] E => L v) e
    exact (l x).symm.trans ((congrArg (fderiv ℂ J (F a)) eq).trans (l y))
  have surj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℂ F a).toLinearMap) rfl).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ F a)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have strict : HasStrictFDerivAt F (L : E →L[ℂ] E) a := af.hasStrictFDerivAt
  rw [← strict.map_nhds_eq_of_equiv]
  exact left.mono fun x hx => congrArg F hx

private theorem an49h7_moser_local {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P α D Y) (j : K5Chart) {z : P9Pt} (hz : z ∈ D.chart j)
    (hopen : IsOpen (D.chart j))
    (hMfA : AnalyticAt ℂ (storedMoser Y j false) z)
    (hMiA : AnalyticAt ℂ (storedMoser Y j true) (storedMoser Y j false z)) :
    (∀ᶠ y in 𝓝 (storedMoser Y j false z), storedMoser Y j true y ∈ D.chart j) ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z),
      storedMoser Y j false (storedMoser Y j true y) = y) := by
  obtain ⟨_, _, hPj⟩ := hP
  have hleft : ∀ᶠ x in 𝓝 z, storedMoser Y j true (storedMoser Y j false x) = x := by
    filter_upwards [hopen.mem_nhds hz] with x hx
    exact (hPj j x hx).2.2.1
  have hzz : storedMoser Y j true (storedMoser Y j false z) = z := hleft.self_of_nhds
  have hcont : Tendsto (storedMoser Y j true) (𝓝 (storedMoser Y j false z)) (𝓝 z) := by
    have h := hMiA.continuousAt.tendsto
    rwa [hzz] at h
  exact ⟨hcont.eventually_mem (hopen.mem_nhds hz),
    an49h7_analyticLocalRightOfLeft _ _ z hMfA hMiA hleft⟩

private theorem an49h7_p1Normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split
  · rename_i h
    exact h
  · rename_i h
    show ‖ζ⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem an49h7_skyRead_differentiableAt (sbr : T_4_2_sky_branch)
    (hSkyHit : T_6_2_an35_sky_hit) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {r Tm : ℝ} (hr0 : 0 < r) (hr : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T)
    {ι : Type} (e : ι ≃ Bool × Bool) {U₀ : ι → Set (Fin 5 → ℂ)}
    {O₀ : ι → ι → Set (Fin 5 → ℂ)} {φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (hO : ∀ k l, O₀ k l = hitOverlap F γ Tm r (e k) (e l)) (j : ι) (A B : Bool)
    (he : e j = (A, B)) {y : MPt} (hy : ‖y‖ < r / 5) {z : ℂ × ℂ} (hz1 : ‖z.1‖ < 5 / 4)
    (hz2 : ‖z.2‖ < 5 / 4) :
    DifferentiableAt ℂ (fun y' : MPt => atlasCoord φ₀ (skyFamily F γ Tm r e y' A B z) j) y := by
  unfold T_6_2_an35_sky_hit at hSkyHit
  have hζ1 : ‖(skyCoord A B z).1‖ < 5 / 4 :=
    lt_of_le_of_lt (an49h7_p1Normal_le A z.1) (by norm_num)
  have hζ2 : ‖(skyCoord A B z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (an49h7_p1Normal_le B z.2) (by norm_num)
  obtain ⟨-, hdiff⟩ := sbr g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm
  have hS : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hmem : ((y : Point), skyCoord A B z) ∈
      {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
    ⟨hy, hζ1, hζ2⟩
  have hc1 : DifferentiableAt ℂ
      (fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 (skyChart A B z) q.2)
      ((y : Point), skyCoord A B z) :=
    (hdiff (skyChart A B z) _ hmem).differentiableAt (hS.mem_nhds hmem)
  have hc2' : HasFDerivAt (fun y' : Point => (y', skyCoord A B z))
      (ContinuousLinearMap.inl ℂ Point (ℂ × ℂ)) (y : Point) :=
    hasFDerivAt_prodMk_left (y : Point) (skyCoord A B z)
  have hc3 : DifferentiableAt ℂ
      (fun y' : Point => skyBranch F γ Tm r y' (skyChart A B z) (skyCoord A B z)) (y : Point) :=
    DifferentiableAt.comp
      (g := fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 (skyChart A B z) q.2)
      (f := fun y' : Point => (y', skyCoord A B z)) (y : Point) hc1 hc2'.differentiableAt
  have hc4 : DifferentiableAt ℂ
      (fun y' : Point => (skyBranch F γ Tm r y' (skyChart A B z) (skyCoord A B z)).1)
      (y : Point) :=
    hc3.fst
  have hin : (skyBranch F γ Tm r y (skyChart A B z) (skyCoord A B z)).1 ∈
      O₀ (e.symm (skyChart A B z)) j :=
    hSkyHit.2.1 hflow hr0 hr h3 hTm e hO j A B he hy hz1 hz2
  have hφ : DifferentiableAt ℂ (φ₀ (e.symm (skyChart A B z)) j)
      (skyBranch F γ Tm r y (skyChart A B z) (skyCoord A B z)).1 :=
    (hatlas.2.2.2.1 (e.symm (skyChart A B z)) j).differentiableAt
      ((hatlas.2.1 (e.symm (skyChart A B z)) j).1.mem_nhds hin)
  exact DifferentiableAt.comp (g := φ₀ (e.symm (skyChart A B z)) j)
    (f := fun y' : Point => (skyBranch F γ Tm r y' (skyChart A B z) (skyCoord A B z)).1)
    (y : Point) hφ hc4

private theorem an49h7_hQ (sbr : T_4_2_sky_branch) (hSkyHit : T_6_2_an35_sky_hit)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hW : IsCartanGenerationWitness P a W) (core : AN49LaunchCore P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc)
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hO : O₀ = fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      (P.physicalChart i) (P.physicalChart j))
    (hφ : φ₀ = hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      P.physicalChart)
    (hQ : Q₀ = skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      P.physicalChart)
    {c₁ : K5Chart → K5Chart → P9Pt → ℂ} {G₁ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {H₁ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {I₁ X₁ T₁ : K5Chart → P9Pt → (Fin 6 → ℂ)}
    (hray : B.ray p ε = an49NormalizedRay B.D (B.Y p ε) O₀ φ₀ c₁ Q₀ G₁ H₁ I₁ X₁ T₁)
    (i : K5Chart) (A Bb : Bool) (he : P.physicalChart i = (!A, !Bb)) {z : P9Pt}
    (hz : z ∈ B.D.chart i) (hopen : IsOpen (B.D.chart i))
    (hMfA : AnalyticAt ℂ (storedMoser (B.Y p ε) i false) z)
    (hMiA : AnalyticAt ℂ (storedMoser (B.Y p ε) i true) (storedMoser (B.Y p ε) i false z))
    {x₀ : ℂ → MPt} {w₀ : ℂ → ℂ × ℂ} {e₀ f₀ : Fin 2 → P9Pt} {Dp : Set ℂ}
    {M : ℂ → Fin 2 → Fin 2 → ℂ}
    (hphys : IsTangentSkyGraph O₀ φ₀ (generationRayForms (W.ray p ε)) Q₀ i
      (storedMoser (B.Y p ε) i false z) (!A) (!Bb) x₀ w₀ e₀ f₀ Dp M)
    {s : ℂ} (hs : s ∈ Dp) (hlab : ‖(w₀ s).1‖ < 5 / 4 ∧ ‖(w₀ s).2‖ < 5 / 4)
    (hxr : ‖x₀ s‖ < W.chartRadius / 5) {x : MPt}
    (hI : ContinuousAt (storedEval (B.Y p ε) true) x)
    (hev : storedEval (B.Y p ε) true x = x₀ s) :
    ∀ᶠ x' in 𝓝 x,
      atlasCoord (launchConjugateTransition (B.Y p ε) φ₀)
          (an49MixSky B.D.pointRadius (launchPulledSky (B.Y p ε) Q₀)
            (an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀) x' A Bb (-w₀ s)) i =
        storedMoser (B.Y p ε) i true
          (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ s) (storedEval (B.Y p ε) true x')) := by
  unfold T_6_2_an35_sky_hit at hSkyHit
  subst hO hφ hQ
  have hpb : p ∈ a.base := core.1.2.2 hp
  have hεW : ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    (Metric.mem_closedBall.mp hε).trans core.2.2.2.1.le
  have hP := (core.2.2.2.2.2 p hp ε hε).2.1
  have hflow := (hW.2.2.2.2.2 p hpb ε hεW).2.2.2.1
  have hatlas := an49h7_hatlas_of_witness hW hpb hεW
  obtain ⟨hchart, hright⟩ := an49h7_moser_local hP i hz hopen hMfA hMiA
  have hu : (-(-w₀ s).1, -(-w₀ s).2) = w₀ s := by simp
  have hval : atlasCoord (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius
      W.chartRadius P.physicalChart) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
        W.chartRadius P.physicalChart (storedEval (B.Y p ε) true x) (!A) (!Bb)
        (-(-w₀ s).1, -(-w₀ s).2)) i = storedMoser (B.Y p ε) i false z := by
    rw [hu, hev]
    exact (hphys.2.2.2.2.2.2 s hs).2.1
  have hin := an49h7_hin_of_core hW core hp hε hray
  have hz1 : ‖(-(-w₀ s).1, -(-w₀ s).2).1‖ < 5 / 4 := by simpa using hlab.1
  have hz2 : ‖(-(-w₀ s).1, -(-w₀ s).2).2‖ < 5 / 4 := by simpa using hlab.2
  have hmem := hSkyHit.2.2.2 hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart
    (O₀ := fun k' l' => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      (P.physicalChart k') (P.physicalChart l')) (fun _ _ => rfl) i (!A) (!Bb) he
    (storedEval (B.Y p ε) true) hI (by rw [hev]; exact hxr) hz1 hz2
  have hcont : ContinuousAt
      (fun x' => atlasCoord (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart (storedEval (B.Y p ε) true x') (!A) (!Bb) (-(-w₀ s).1, -(-w₀ s).2)) i)
      x := by
    have hdiff := an49h7_skyRead_differentiableAt sbr hSkyHit hflow hflow.1 le_rfl hflow.2.1 le_rfl
      P.physicalChart hatlas (fun _ _ => rfl) i (!A) (!Bb) he (y := storedEval (B.Y p ε) true x)
      (by rw [hev]; exact hxr) hz1 hz2
    exact ContinuousAt.comp_of_eq (f := storedEval (B.Y p ε) true) hdiff.continuousAt hI rfl
  have himg : ∀ᶠ x' in 𝓝 x,
      hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
          (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
            (storedEval (B.Y p ε) true x') (!A) (!Bb) (-(-w₀ s).1, -(-w₀ s).2)).1 i
          (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
            (storedEval (B.Y p ε) true x') (!A) (!Bb) (-(-w₀ s).1, -(-w₀ s).2)).2 ∈
        storedMoser (B.Y p ε) i false '' B.D.chart i := by
    have ht : Tendsto (fun x' => atlasCoord (hitTransition (W.frame p ε) (W.geodesic p ε)
        W.timeRadius W.chartRadius P.physicalChart)
        (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
          (storedEval (B.Y p ε) true x') (!A) (!Bb) (-(-w₀ s).1, -(-w₀ s).2)) i)
        (𝓝 x) (𝓝 (storedMoser (B.Y p ε) i false z)) := by
      rw [← hval]
      exact hcont.tendsto
    filter_upwards [ht.eventually hchart, ht.eventually hright] with x' h1 h2
    exact ⟨storedMoser (B.Y p ε) i true _, h1, h2⟩
  have hnear : ∀ᶠ x' in 𝓝 x,
      (x' ∈ Metric.ball (0 : MPt) B.D.pointRadius →
        (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
            W.chartRadius P.physicalChart) x' A Bb (-w₀ s)).2 ∈
          storedMoser (B.Y p ε) (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
              W.timeRadius W.chartRadius P.physicalChart) x' A Bb (-w₀ s)).1 false ''
            B.D.chart (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
              W.timeRadius W.chartRadius P.physicalChart) x' A Bb (-w₀ s)).1) ∧
      (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
          W.chartRadius P.physicalChart) x' A Bb (-w₀ s)).2 ∈
        hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          (P.physicalChart (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
            W.timeRadius W.chartRadius P.physicalChart) x' A Bb (-w₀ s)).1)
          (P.physicalChart i) ∧
      hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
          (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
            W.chartRadius P.physicalChart) x' A Bb (-w₀ s)).1 i
          (an49h7PhysSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
            W.chartRadius P.physicalChart) x' A Bb (-w₀ s)).2 ∈
        storedMoser (B.Y p ε) i false '' B.D.chart i := by
    filter_upwards [hmem, himg] with x' h2 h3'
    exact ⟨fun hb => hin x' hb A Bb (-w₀ s), h2, h3'⟩
  exact an49h7_hQ_swap (r := B.D.pointRadius)
    (Q₀ := skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
    hatlas (an49h7_left_of_prescribed hP) i A Bb (-w₀ s) x hnear

private theorem an49h7_partialD {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) (q : Q) (y : MPt) (h : AnalyticAt ℂ F (q, y)) :
    DifferentiableAt ℂ (fun x => F (q, x)) y := by
  have hg : HasFDerivAt F (fderiv ℂ F (q, y)) (q, y) := h.differentiableAt.hasFDerivAt
  have hf : HasFDerivAt (fun x : MPt => ((q, x) : Q × MPt)) (ContinuousLinearMap.inr ℂ Q MPt) y :=
    hasFDerivAt_prodMk_right q y
  exact (HasFDerivAt.comp (f := fun x : MPt => ((q, x) : Q × MPt)) y hg hf).differentiableAt

private theorem an49h7_rayEval_inputs {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (Y : StoredRayTuple ℂ) (I E4 : Q × MPt → MPt) (dens : Q × MPt → ℂ) (q : Q) (ρE : ℝ)
    (hev : ∀ x, storedEval Y true x = I (q, x) ∧ storedEval Y false x = E4 (q, x))
    (hY : ∀ x, Y (.density false) x = dens (q, x)) (hdne : ∀ x, dens (q, x) ≠ 0)
    (hball : ∀ y ∈ ball (0 : MPt) ρE, AnalyticAt ℂ I (q, y) ∧ AnalyticAt ℂ E4 (q, y) ∧
      AnalyticAt ℂ I (q, E4 (q, y)) ∧ AnalyticAt ℂ E4 (q, I (q, y)) ∧
      I (q, E4 (q, y)) = y ∧ E4 (q, I (q, y)) = y)
    (x : MPt) (hx : ‖x‖ < ρE) :
    HasFDerivAt (storedEval Y false) (fderiv ℂ (storedEval Y false) x) x ∧
      DifferentiableAt ℂ (storedEval Y true) (storedEval Y false x) ∧
      (∀ᶠ y in 𝓝 x, storedEval Y true (storedEval Y false y) = y) ∧
      Y (.density false) (storedEval Y false x) ≠ 0 := by
  have eE : storedEval Y false = fun x => E4 (q, x) := funext fun x => (hev x).2
  have eI : storedEval Y true = fun x => I (q, x) := funext fun x => (hev x).1
  have hxb : x ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr hx
  have hEd : DifferentiableAt ℂ (storedEval Y false) x := by
    rw [eE]
    exact an49h7_partialD E4 q x (hball x hxb).2.1
  have hId : DifferentiableAt ℂ (storedEval Y true) (storedEval Y false x) := by
    rw [eI, (hev x).2]
    exact an49h7_partialD I q (E4 (q, x)) (hball x hxb).2.2.1
  refine ⟨hEd.hasFDerivAt, hId, ?_, fun h0 => hdne _ ((hY _).symm.trans h0)⟩
  filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
  rw [(hev y).2, (hev (E4 (q, y))).1]
  exact (hball y hy).2.2.2.2.1

private theorem an49h7_sign_sq (i : K5Chart) :
    generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
  have hc : generationHilbertFrameSign i = 1 ∨ generationHilbertFrameSign i = -1 := by
    by_cases h : i.1 = i.2
    · left
      simp [generationHilbertFrameSign, h]
    · right
      simp [generationHilbertFrameSign, h]
  rcases hc with h | h <;> simp [h]

private theorem an49h7_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem an49h7_moser_inverse (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (M M' : P9Pt → P9Pt) (z : P9Pt)
    {sgn μ : ℂ} (hμ : μ ≠ 0) (hleft : ∀ᶠ y in 𝓝 z, M' (M y) = y)
    (hM : DifferentiableAt ℂ M z) (hM' : DifferentiableAt ℂ M' (M z))
    (hid : ∀ v, sgn * α (M z) (fderiv ℂ M z v) = μ * k5AlphaCLM z v) (ξ : P9Pt) :
    k5AlphaCLM (M' (M z)) (fderiv ℂ M' (M z) ξ) = sgn / μ * α (M z) ξ := by
  have hB : (fderiv ℂ M' (M z)).comp (fderiv ℂ M z) = ContinuousLinearMap.id ℂ P9Pt := by
    have h1 : HasFDerivAt (M' ∘ M) ((fderiv ℂ M' (M z)).comp (fderiv ℂ M z)) z :=
      HasFDerivAt.comp (g := M') (f := M) z hM'.hasFDerivAt hM.hasFDerivAt
    have h2 : HasFDerivAt (M' ∘ M) (ContinuousLinearMap.id ℂ P9Pt) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq hleft
    exact h1.unique h2
  have hlin : (fderiv ℂ M' (M z)).toLinearMap ∘ₗ (fderiv ℂ M z).toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => by simpa using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) hB
  have hAB := (LinearMap.comp_eq_id_comm ℂ P9Pt).mp hlin
  have hξ : fderiv ℂ M z (fderiv ℂ M' (M z) ξ) = ξ := by
    simpa using LinearMap.congr_fun hAB ξ
  have hz : M' (M z) = z := hleft.self_of_nhds
  have h := hid (fderiv ℂ M' (M z) ξ)
  rw [hξ] at h
  rw [hz, div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ hμ]

private theorem an49h7_hphysRay (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (e : K5Chart ≃ Bool × Bool)
    (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    {δ₁ R₁ ρE : ℝ}
    (hV : ∀ l, ∀ y ∈ V l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ R)
    (_hR₁ : R₁ ≤ 65 / 64) (h18 : 18 * δ₁ < R / 5) (h18E : 18 * δ₁ ≤ ρE) :
    ∀ i j, ∀ z ∈ launchConjugateOverlap Y V O₀ φ₀ i j, ∀ τ ∈ ball (0 : ℂ) (4 * δ₁),
      ‖an20PhysRay e F γ Y i z τ‖ < R / 5 ∧ ‖an20PhysRay e F γ Y i z τ‖ < ρE ∧
        DifferentiableAt ℂ (an20PhysRay e F γ Y i z) τ := by
  intro i j z hz τ hτ
  have hz' : z ∈ V i ∧ storedMoser Y i false z ∈ O₀ i j ∧
      φ₀ i j (storedMoser Y i false z) ∈ storedMoser Y j false '' V j := hz
  have htube := hV i z hz'.1
  have hcc0 := hcanon (e i) htube
  have hwc : storedMoser Y i false z ∈ canonChart R (e i) :=
    ⟨lt_of_lt_of_le hcc0.1 hδR, hcc0.2.1, hcc0.2.2⟩
  have hb : ‖hitBase (e i) (storedMoser Y i false z)‖ < δ₁ := hcc0.1
  have hR : 0 < R := hflow.1
  have hT3 : 3 * R ≤ T := hflow.2.1
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have hτ4 : ‖τ‖ < 4 * δ₁ := mem_ball_zero_iff.mp hτ
  have hτT : ‖τ‖ < T := by linarith
  have hest := est g F γ ρ₀ R K T hflow
  have hk3 := hest.1 (e i) (storedMoser Y i false z) hwc.1 hwc.2.1 hwc.2.2
  have hpos := hest.2.1 (hitBase (e i) (storedMoser Y i false z))
    (canonDir F (e i) (storedMoser Y i false z)) τ hwc.1 hk3.2.2 hτT
  have eeq : an20PhysRay e F γ Y i z τ =
      hitBase (e i) (storedMoser Y i false z) + τ • canonDir F (e i) (storedMoser Y i false z) +
      (an20PhysRay e F γ Y i z τ - hitBase (e i) (storedMoser Y i false z) -
        τ • canonDir F (e i) (storedMoser Y i false z)) := by abel
  have h1 : ‖an20PhysRay e F γ Y i z τ‖ ≤
      ‖hitBase (e i) (storedMoser Y i false z)‖ +
        ‖τ‖ * ‖canonDir F (e i) (storedMoser Y i false z)‖ + ‖τ‖ / 100 := by
    rw [eeq]
    calc _ ≤ ‖hitBase (e i) (storedMoser Y i false z) +
              τ • canonDir F (e i) (storedMoser Y i false z)‖ +
          ‖an20PhysRay e F γ Y i z τ - hitBase (e i) (storedMoser Y i false z) -
            τ • canonDir F (e i) (storedMoser Y i false z)‖ := norm_add_le _ _
      _ ≤ ‖hitBase (e i) (storedMoser Y i false z)‖ +
          ‖τ • canonDir F (e i) (storedMoser Y i false z)‖ + ‖τ‖ / 100 :=
          add_le_add (norm_add_le _ _) hpos
      _ = ‖hitBase (e i) (storedMoser Y i false z)‖ +
          ‖τ‖ * ‖canonDir F (e i) (storedMoser Y i false z)‖ + ‖τ‖ / 100 := by rw [norm_smul]
  have h2 : ‖τ‖ * ‖canonDir F (e i) (storedMoser Y i false z)‖ ≤ 4 * δ₁ * (104 / 25) :=
    mul_le_mul hτ4.le hk3.1 (norm_nonneg _) (by linarith)
  have hn : ‖an20PhysRay e F γ Y i z τ‖ < 18 * δ₁ := by linarith
  have hmem : (hitBase (e i) (storedMoser Y i false z),
      canonDir F (e i) (storedMoser Y i false z), τ) ∈ flowDom R K T :=
    ⟨hwc.1, hk3.2.2, hτT⟩
  have hA := hflow.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hin : AnalyticAt ℂ (fun s : ℂ => (hitBase (e i) (storedMoser Y i false z),
      canonDir F (e i) (storedMoser Y i false z), s)) τ :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hΓA : AnalyticAt ℂ (an20PhysRay e F γ Y i z) τ :=
    AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (hitBase (e i) (storedMoser Y i false z),
        canonDir F (e i) (storedMoser Y i false z), s)) hA hin
  exact ⟨by linarith, by linarith, hΓA.differentiableAt⟩

set_option maxHeartbeats 800000 in
theorem S_6_2_an49_h7_core_v1 :
    T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_kodaira → T_6_2_an35_sky_hit →
    T_6_2_an32_time_clock → T_6_2_an49_density_group → T_6_2_an46_hvel →
      T_6_2_an49_h7_core := by
  intro sbr estH hSkyKod hSkyHit hTimeClock hDensGroup hVel
  unfold T_4_2_sky_kodaira at hSkyKod
  unfold T_6_2_an32_time_clock at hTimeClock
  unfold T_6_2_an49_density_group at hDensGroup
  unfold T_6_2_an46_hvel at hVel
  intro k P a₀ W B hW core p hp ε hε O₀ φ₀ Q₀ hO hφ hQ c₁ G₁ H₁ I₁ X₁ T₁ hray
    ρX δ₁ R₁ Q _ _ I E4 dens tr q ρE S hev hY hdne hball hda hσS htb hSN hE2
    hV hcanon hδ h4 hδR hR₁ hρT h2E h18 h18E h5076 hMA
    i j z hz A Bb w₀ e₀ f₀ M he hphys hlab t ht v
  have hpa : p ∈ a₀.base := core.1.2.2 hp
  have hεW : ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    (Metric.mem_closedBall.mp hε).trans core.2.2.2.1.le
  have hopen : ∀ l, IsOpen (B.D.chart l) := core.2.1.2.2.2.1
  have hWray := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.2.1
  have hflow := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.1
  have htrans := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.1
  have hP : IsPrescribedMoser P (generationRayForms (W.ray p ε)) B.D (B.Y p ε) :=
    (core.2.2.2.2.2 p hp ε hε).2.1
  have hforms : generationRayForms (W.ray p ε) =
      hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart := by
    rw [hWray]
    rfl
  rw [hforms] at hP
  obtain ⟨_, _, hmos⟩ := hP
  have hμV : ∀ l, ∀ y ∈ B.D.chart l, (B.Y p ε) (.moserMultiplier l false) y ≠ 0 :=
    fun l y hy => left_ne_zero_of_mul_eq_one (hmos l y hy).2.2.2.2.1
  have hz' : z ∈ B.D.chart i ∧ storedMoser (B.Y p ε) i false z ∈ O₀ i j ∧
      φ₀ i j (storedMoser (B.Y p ε) i false z) ∈
        storedMoser (B.Y p ε) j false '' B.D.chart j := hz
  have ha : an20ChartUnit (B.Y p ε) i z ≠ 0 := by
    unfold an20ChartUnit an20Unit
    exact mul_ne_zero (an49h7_sign_ne i) (hμV i z hz'.1)
  have hdens_i := hDensGroup hW hpa hεW (B.Y p ε) hcanon hδR hR₁ hρT h2E q E4 dens tr
    (fun x => (hev x).2) hY hda hσS htb hSN (fun y hy => (hball y hy).2.1) hE2 i (hV i z hz'.1)
  obtain ⟨-, -, -, -, -, hmap, -, -, hloc, -⟩ :=
    hTimeClock (Φ := fun s => (B.Y p ε) (.density false) (storedEval (B.Y p ε) false
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s)))
      ha hδ h4 (fun s hs => (hdens_i s hs).1) (fun s hs => (hdens_i s hs).2)
  let Γ : ℂ → Point := an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z
  let Tinv : ℂ → ℂ := an20ClockInv1 (an20Rate (B.Y p ε) Γ) ρX
  let a : ℂ := an20ChartUnit (B.Y p ε) i z
  let τ : ℂ := Tinv (t / a)
  have hs : τ ∈ Metric.ball (0 : ℂ) (4 * δ₁) := hmap ht
  have htD : HasDerivAt (fun s => Tinv (s / a))
      ((a * (B.Y p ε) (.density false) (storedEval (B.Y p ε) false (Γ τ)) ^ 2)⁻¹) t :=
    (hloc t ht).2.2.2.self_of_nhds
  obtain ⟨hxr, hxE, hΓd⟩ :=
    an49h7_hphysRay estH hflow P.physicalChart (B.Y p ε) B.D.chart O₀ φ₀
      hV hcanon hδR hR₁ h18 h18E i j z hz τ hs
  obtain ⟨hL, hI, hIE, hσ⟩ :=
    an49h7_rayEval_inputs (B.Y p ε) I E4 dens q ρE hev hY hdne hball (Γ τ) hxE
  have h1 : HasDerivAt (fun s => storedEval (B.Y p ε) false (Γ s))
      (fderiv ℂ (storedEval (B.Y p ε) false) (Γ τ) (deriv Γ τ)) τ :=
    HasFDerivAt.comp_hasDerivAt (x := τ) hL hΓd.hasDerivAt
  have hX : HasDerivAt (an18Ray (storedEval (B.Y p ε) false) Γ Tinv a)
      ((a * (B.Y p ε) (.density false) (storedEval (B.Y p ε) false (Γ τ)) ^ 2)⁻¹ •
        fderiv ℂ (storedEval (B.Y p ε) false) (Γ τ) (deriv Γ τ)) t :=
    HasDerivAt.scomp (x := t) (h := fun s => Tinv (s / a)) h1 htD
  have hread : an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ) =
      fun y => atlasCoord φ₀ (Q₀ y (!A) (!Bb) (w₀ τ)) i := by
    funext y
    simp [an49h7PhysRead, atlasCoord]
  have hΦ : DifferentiableAt ℂ (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ)) (Γ τ) := by
    rw [hread, hQ, hφ]
    exact an49h7_skyRead_differentiableAt sbr hSkyHit hflow hflow.1 le_rfl hflow.2.1 le_rfl
      P.physicalChart (an49h7_hatlas_of_witness hW hpa hεW) (fun _ _ => rfl) i (!A) (!Bb) he hxr
      (hlab τ hs).1 (hlab τ hs).2
  have hpt : an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ) (Γ τ) = storedMoser (B.Y p ε) i false z := by
    rw [hread]
    exact (hphys.2.2.2.2.2.2 τ hs).2.1
  have hM : DifferentiableAt ℂ (storedMoser (B.Y p ε) i true)
      (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ) (Γ τ)) := by
    rw [hpt]
    exact (hMA i j z hz).2.differentiableAt
  have hmoser : ∀ ξ, k5AlphaCLM (storedMoser (B.Y p ε) i true
        (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ) (Γ τ)))
        (fderiv ℂ (storedMoser (B.Y p ε) i true)
          (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ) (Γ τ)) ξ) =
      a⁻¹ * hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart i
        (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ) (Γ τ)) ξ := by
    rw [hpt]
    intro ξ
    have hl : ∀ᶠ y in 𝓝 z,
        storedMoser (B.Y p ε) i true (storedMoser (B.Y p ε) i false y) = y :=
      Filter.eventually_of_mem ((hopen i).mem_nhds hz'.1) (fun y hy => (hmos i y hy).2.2.1)
    have hinv := an49h7_moser_inverse (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart i)
      (storedMoser (B.Y p ε) i false) (storedMoser (B.Y p ε) i true) z (hμV i z hz'.1) hl
      (hMA i j z hz).1.differentiableAt (hMA i j z hz).2.differentiableAt
      (hmos i z hz'.1).2.2.2.1 ξ
    have hlam : generationHilbertFrameSign i / (B.Y p ε) (.moserMultiplier i false) z = a⁻¹ := by
      show generationHilbertFrameSign i / (B.Y p ε) (.moserMultiplier i false) z =
        (generationHilbertFrameSign i * (B.Y p ε) (.moserMultiplier i false) z)⁻¹
      rw [mul_inv, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (an49h7_sign_sq i)]
    rw [hinv, hlam]
  have hin := (hphys.2.2.2.2.2.2 τ hs).1
  have hkod : ∀ w : MPt, hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart i
      (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ) (Γ τ))
      (fderiv ℂ (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ)) (Γ τ) w) =
      skyTwist (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
        φ₀ (Γ τ) (!A) (!Bb) (w₀ τ) i *
        metricPair (W.metric p ε (Γ τ))
          ((W.frame p ε (Γ τ)).mulVec (nullDir (!A, !Bb) (w₀ τ))) w := by
    intro w
    rw [hread]
    subst hO hφ hQ
    exact hSkyKod (W.metric p ε) (W.frame p ε) (W.geodesic p ε) W.radius
      W.chartRadius W.velocityBound W.timeRadius W.chartRadius W.timeRadius K5Chart
      P.physicalChart _ hflow hflow.1 le_rfl hflow.2.1 le_rfl htrans (Γ τ) hxr w
      (!A) (!Bb) (w₀ τ) i hin
  have hvel : skyTwist (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
      φ₀ (Γ τ) (!A) (!Bb) (w₀ τ) i •
      (W.frame p ε (Γ τ)).mulVec (nullDir (!A, !Bb) (w₀ τ)) = deriv Γ τ :=
    hVel hflow P.physicalChart (B.Y p ε) B.D.chart hO hφ hQ (generationRayForms (W.ray p ε))
      hV hcanon hδR hR₁ h18 h5076 i j z hz A Bb w₀ e₀ f₀ M he hphys hlab τ hs
  have hev' : storedEval (B.Y p ε) true (an18Ray (storedEval (B.Y p ε) false) Γ Tinv a t) = Γ τ :=
    hIE.self_of_nhds
  have hQ' := an49h7_hQ sbr hSkyHit hW core hp hε hO hφ hQ hray i A Bb he hz'.1 (hopen i)
    (hMA i j z hz).1 (hMA i j z hz).2 hphys hs (hlab τ hs) hxr
    (x := an18Ray (storedEval (B.Y p ε) false) Γ Tinv a t) hI.continuousAt hev'
  exact an49h7_rayEquation (B.Y p ε) (W.metric p ε) Γ Tinv hX hL hI hIE hσ
    (launchConjugateTransition (B.Y p ε) φ₀) (fun _ z' => k5AlphaCLM z')
    (an49MixSky B.D.pointRadius (launchPulledSky (B.Y p ε) Q₀)
      (an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀))
    A Bb (-w₀ τ) i (an49h7PhysRead φ₀ Q₀ i A Bb (-w₀ τ)) (storedMoser (B.Y p ε) i true)
    (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart i)
    ((W.frame p ε (Γ τ)).mulVec (nullDir (!A, !Bb) (w₀ τ))) a⁻¹
    (skyTwist (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
      φ₀ (Γ τ) (!A) (!Bb) (w₀ τ) i)
    hQ' hΦ hM hmoser hkod hvel rfl v

end ProjectiveTwistorEinsteinGerms.Cards
