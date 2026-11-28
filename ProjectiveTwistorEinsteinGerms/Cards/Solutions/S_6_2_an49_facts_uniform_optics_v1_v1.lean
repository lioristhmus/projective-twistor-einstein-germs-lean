module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_facts_uniform_optics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_optics_first
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an35_sky_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_geom_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_ray_clock_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_moser_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_affine_optical_solution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_conf_uniform_v1
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Proof solution for `T_6_2_an49_facts_uniform_optics_v1` (Section 6.2, Track 6.2-N3)

Constructs `IsUniformLaunchFreshStoredOptics` with explicit `(p, ε, i, j, z)`-uniform constants
`ℓ = min (lam * δ₁ / 2) (lam * D.pointRadius / 50)`, `ℓMax = 2 * Mμ * δ₁`, `K = 16 / (lam * δ₁)^2`:
1. Uses `T_6_2_an39_conf_uniform_v1` for the explicit convex open ray tube `U` containing
   `Metric.ball (s * τ) ℓ` for all `s ∈ [0, 1]` and contained in `U₀ = ball 0 (2 * ‖a‖ * δ₁) ⊆ ball 0 ℓMax`.
2. Uses two-step 1-variable Cauchy estimates on `σX = Φ ∘ an32Time Φ ρX a` together with
   `T_5_3_clocked_affine_optical_solution` (at `a = 1, b = 0`) to prove `‖opticalPotential G u‖ ≤ K`.
3. Uses Grönwall's inequality (`dist_le_of_trajectories_ODE_of_mem`) on `Fin 2 → ℂ` (whose default
   `pi` norm is `ℓ∞`) along `[0, u]` and `[u, 0]` to prove
   `p57OpNorm (F u) ≤ exp (ℓMax * (1 + K))` and `p57OpNorm (F u)⁻¹ ≤ exp (ℓMax * (1 + K))`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators Classical NNReal

/-! ### Algebraic optics helpers -/

private theorem uo_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem uo_sign_norm (i : K5Chart) : ‖generationHilbertFrameSign i‖ = 1 := by
  unfold generationHilbertFrameSign
  split_ifs <;> simp

private theorem uo_chartUnit_norm (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt) :
    ‖an20ChartUnit Y i z‖ = ‖Y (.moserMultiplier i false) z‖ := by
  unfold an20ChartUnit an20Unit
  rw [norm_mul, uo_sign_norm, one_mul]

private theorem uo_state_col (v : Fin 2 → ℂ) (h : v 0 ≠ 0) : p57Column (an17State v) = v := by
  funext q
  fin_cases q
  · simp [p57Column, an17State, h]
  · simp [p57Column, an17State]

private theorem uo_optics_storedOpticalFalse (Y : StoredRayTuple ℂ)
    (X : K5Chart → P9Pt → ℂ → MPt) (τ : K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ) (cu : K5Chart → K5Chart → P9Pt → ℂˣ)
    (i j : K5Chart) :
    storedOptical (an17Optics Y X τ Fm cu) i j false = an17OpticalMatrix τ Fm cu i j :=
  funext fun _ => Matrix.ext fun _ _ => rfl

private theorem uo_optics_opticalHit (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (z : P9Pt) :
    storedOptical (an17Optics Y X τ Fm cu) i j false z =
      opticalHitMatrix (fun _ : P9Pt => cu i j z)
        (fun _ => an17Optics Y X τ Fm cu (.hitTime i j) z) (fun t _ => Fm i j z t) z :=
  Matrix.ext fun _ _ => rfl

private theorem uo_optics_cauchy (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i : K5Chart) (z : P9Pt)
    (hσ : Y (.density false) (X i z 0) ≠ 0) :
    p57Column (an17State (an17Jet Y X i z)) = opticalCauchyJet (Y (.density false) ∘ X i z) 0 ∧
    p57Column (an17State (an17Jet Y X i z)) = fun q => an17Optics Y X τ Fm cu (.cauchy i q) z := by
  have h : p57Column (an17State (an17Jet Y X i z)) =
      opticalCauchyJet (Y (.density false) ∘ X i z) 0 :=
    uo_state_col (an17Jet Y X i z) hσ
  exact ⟨h, h⟩

private theorem uo_frame_inv (s : P57State ℂ) :
    (p57Frame s)⁻¹ = !![(↑s.1⁻¹ : ℂ), 0; -s.2, (s.1 : ℂ)] := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem uo_adapt01 (s t : P57State ℂ) (c : ℂˣ) (F : P57Matrix ℂ) :
    ((p57Frame t)⁻¹ * (!![1, 0; 0, (c : ℂ)] * F) * p57Frame s) 0 1 =
      generationAffineDisplacement F s.1 t.1 := by
  rw [uo_frame_inv]
  have key : ((!![(↑t.1⁻¹ : ℂ), 0; -t.2, (t.1 : ℂ)] * (!![1, 0; 0, (c : ℂ)] * F) *
      p57Frame s) 0 1) = (t.1 : ℂ)⁻¹ * F 0 1 * (s.1 : ℂ)⁻¹ := by
    simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [key, generationAffineDisplacement]
  ring

private theorem uo_optics_adapt01 (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (si sj : P9Pt → P57State ℂ) (i j : K5Chart) (z : P9Pt) :
    (p57Adapt (φ i j) sj si (storedOptical (an17Optics Y X τ Fm cu) i j false) z) 0 1 =
      generationAffineDisplacement (Fm i j z (τ i j z)) (si z).1 (sj (φ i j z)).1 := by
  rw [uo_optics_storedOpticalFalse]
  exact uo_adapt01 (si z) (sj (φ i j z)) (cu i j z) (Fm i j z (τ i j z))

private theorem uo_optics_affine (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (i j : K5Chart) (z : P9Pt) (hφ : φ i j z = storedPoint Y i j z) (t : ℂ) :
    (∀ q : Fin 5, an17Optics Y X τ Fm cu (.affine i j q.castSucc) (z, t) =
      (p57AffineMap (φ i j) (fun _ => cu i j z) (fun _ => p57Translation
        ((p57Adapt (φ i j) (fun w => an17State (an17Jet Y X j w))
          (fun w => an17State (an17Jet Y X i w))
          (storedOptical (an17Optics Y X τ Fm cu) i j false) z) 0 1) (cu i j z)) (z, t)).1 q) ∧
    an17Optics Y X τ Fm cu (.affine i j (Fin.last 5)) (z, t) =
      (p57AffineMap (φ i j) (fun _ => cu i j z) (fun _ => p57Translation
        ((p57Adapt (φ i j) (fun w => an17State (an17Jet Y X j w))
          (fun w => an17State (an17Jet Y X i w))
          (storedOptical (an17Optics Y X τ Fm cu) i j false) z) 0 1) (cu i j z)) (z, t)).2 := by
  have hA : p57Adapt (φ i j) (fun w => an17State (an17Jet Y X j w))
      (fun w => an17State (an17Jet Y X i w))
      (storedOptical (an17Optics Y X τ Fm cu) i j false) z =
      p57Adapt (storedPoint Y i j) (fun w => an17State (an17Jet Y X j w))
        (fun w => an17State (an17Jet Y X i w)) (an17OpticalMatrix τ Fm cu i j) z := by
    rw [uo_optics_storedOpticalFalse]
    show (p57Frame (an17State (an17Jet Y X j (φ i j z))))⁻¹ * an17OpticalMatrix τ Fm cu i j z *
        p57Frame (an17State (an17Jet Y X i z)) =
      (p57Frame (an17State (an17Jet Y X j (storedPoint Y i j z))))⁻¹ *
        an17OpticalMatrix τ Fm cu i j z * p57Frame (an17State (an17Jet Y X i z))
    rw [hφ]
  have hP : ∀ (c : P9Pt → ℂˣ) (b : P9Pt → ℂ),
      p57AffineMap (φ i j) c b (z, t) = p57AffineMap (storedPoint Y i j) c b (z, t) := by
    intro c b
    show (φ i j z, (↑(c z)⁻¹ : ℂ) * t + b z) = (storedPoint Y i j z, (↑(c z)⁻¹ : ℂ) * t + b z)
    rw [hφ]
  rw [hA, hP]
  have hval : ∀ q : Fin 6, an17Optics Y X τ Fm cu (.affine i j q) (z, t) =
      an17AffineValue Y X τ Fm cu i j q (z, t) := fun _ => rfl
  refine ⟨fun q => ?_, ?_⟩
  · rw [hval]; simp [an17AffineValue]
  · rw [hval]; simp [an17AffineValue]

private theorem uo_tsg_mono {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {j : ι} {zc : Fin 5 → ℂ} {a b : Bool}
    {x : ℂ → MPt} {w : ℂ → ℂ × ℂ} {e f : Fin 2 → (Fin 5 → ℂ)} {U V : Set ℂ}
    {S : ℂ → Fin 2 → Fin 2 → ℂ} (h : IsTangentSkyGraph O φ α Q j zc a b x w e f U S)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsTangentSkyGraph O φ α Q j zc a b x w e f V S := by
  obtain ⟨h1, h2, _, hx, hw, hS, h7⟩ := h
  exact ⟨h1, h2, hV, hx.mono hVU, hw.mono hVU, hS.mono hVU, fun u hu => h7 u (hVU hu)⟩

private theorem uo_fund_mono {U V : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsOpticalFundamentalOn U κ F) (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V) (hVU : V ⊆ U) :
    IsOpticalFundamentalOn V κ F := by
  obtain ⟨_, _, hF0, hd⟩ := h
  exact ⟨hV, h0, hF0, fun t ht => hd t (hVU ht)⟩

private theorem uo_fundamental_det {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → P57Matrix ℂ}
    (h : IsOpticalFundamentalOn U κ F) (hU : IsPreconnected U) {τ : ℂ} (hτ : τ ∈ U) :
    (F τ).det = 1 := by
  obtain ⟨hUo, h0, hF0, hd⟩ := h
  have e : (fun s => (F s).det) = fun s => F s 0 0 * F s 1 1 - F s 0 1 * F s 1 0 :=
    funext fun s => Matrix.det_fin_two (F s)
  have hD : ∀ t ∈ U, HasDerivAt (fun s => (F s).det) 0 t := by
    intro t ht
    have key := ((hd t ht 0).1.mul (hd t ht 1).2).sub ((hd t ht 1).1.mul (hd t ht 0).2)
    rw [e]
    convert key using 1
    ring
  have hdiff : DifferentiableOn ℂ (fun s => (F s).det) U :=
    fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  have hzero : U.EqOn (deriv fun s => (F s).det) 0 := fun t ht => (hD t ht).deriv
  have hc : (F τ).det = (F 0).det := hUo.is_const_of_deriv_eq_zero hU hdiff hzero hτ h0
  rw [hc, hF0, Matrix.det_one]

/-! ### Sky & ray endpoint helpers -/

private def uo_physSky (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (x : MPt) (a b : Bool) (u : ℂ × ℂ) : K5Chart × P9Pt :=
  Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)

private theorem uo_ite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem uo_ite_neg {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem uo_dite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a : p → α} {b : ¬p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem uo_pulledSkyRep_spec {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (x : MPt) (a b : Bool) (u : ℂ × ℂ)
    (hex : ∃ k, (uo_physSky Y Q₀ x a b u).2 ∈ O₀ (uo_physSky Y Q₀ x a b u).1 k ∧
      φ₀ (uo_physSky Y Q₀ x a b u).1 k (uo_physSky Y Q₀ x a b u).2 ∈
        storedMoser Y k false '' V k) :
    ∃ k p, p ∈ storedMoser Y k false '' V k ∧
      an49PulledSkyRep Y V O₀ φ₀ Q₀ x a b u = (k, storedMoser Y k true p) ∧
      ((k = (uo_physSky Y Q₀ x a b u).1 ∧ p = (uo_physSky Y Q₀ x a b u).2) ∨
        ((uo_physSky Y Q₀ x a b u).2 ∈ O₀ (uo_physSky Y Q₀ x a b u).1 k ∧
          p = φ₀ (uo_physSky Y Q₀ x a b u).1 k (uo_physSky Y Q₀ x a b u).2)) := by
  by_cases h1 : (uo_physSky Y Q₀ x a b u).2 ∈
      storedMoser Y (uo_physSky Y Q₀ x a b u).1 false ''
        V (uo_physSky Y Q₀ x a b u).1
  · exact ⟨_, _, h1, uo_ite_pos h1, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨hex.choose, _, hex.choose_spec.2, ?_, Or.inr ⟨hex.choose_spec.1, rfl⟩⟩
    exact (uo_ite_neg h1).trans (uo_dite_pos hex)

private theorem uo_rep_read {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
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
    rw [← hMv]; exact left k v hv
  have hback : storedMoser Y k false (storedMoser Y k true p) = p := by rw [hMi, hMv]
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
    · show storedMoser Y k true p ∈ V k; rw [hMi]; exact hv
    · show storedMoser Y k false (storedMoser Y k true p) ∈ O₀ k j; rw [hback]; exact hkj.1
    · show φ₀ k j (storedMoser Y k false (storedMoser Y k true p)) ∈
        storedMoser Y j false '' V j
      rw [hback, hkj.2]; exact himg
  · show storedMoser Y j true (φ₀ k j (storedMoser Y k false (storedMoser Y k true p))) =
      storedMoser Y j true (φ₀ s1 j s2)
    rw [hback, hkj.2]

private theorem uo_pulledSky_read {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    {x : MPt} {a b : Bool} {u : ℂ × ℂ} (j : K5Chart)
    (hin : x ∈ Metric.ball (0 : MPt) r → (uo_physSky Y Q₀ x a b u).2 ∈
      storedMoser Y (uo_physSky Y Q₀ x a b u).1 false '' V (uo_physSky Y Q₀ x a b u).1)
    (hj : (uo_physSky Y Q₀ x a b u).2 ∈ O₀ (uo_physSky Y Q₀ x a b u).1 j)
    (himg : φ₀ (uo_physSky Y Q₀ x a b u).1 j (uo_physSky Y Q₀ x a b u).2 ∈
      storedMoser Y j false '' V j) :
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀)
        (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j ∧
      atlasCoord (launchConjugateTransition Y φ₀)
          (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j =
        storedMoser Y j true
          (φ₀ (uo_physSky Y Q₀ x a b u).1 j (uo_physSky Y Q₀ x a b u).2) := by
  by_cases hx : x ∈ Metric.ball (0 : MPt) r
  · have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u =
        ((uo_physSky Y Q₀ x a b u).1,
          storedMoser Y (uo_physSky Y Q₀ x a b u).1 true (uo_physSky Y Q₀ x a b u).2) :=
      uo_ite_pos hx
    rw [e]
    exact uo_rep_read hatlas left _ _ _ j _ (hin hx) (Or.inl ⟨rfl, rfl⟩) hj himg
  · obtain ⟨k, p, hp, heq, hcase⟩ :=
      uo_pulledSkyRep_spec (V := V) (O₀ := O₀) (φ₀ := φ₀) x a b u ⟨j, hj, himg⟩
    have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u =
        (k, storedMoser Y k true p) :=
      (uo_ite_neg hx).trans heq
    rw [e]
    exact uo_rep_read hatlas left _ _ k j p hp hcase hj himg

private theorem uo_hit_contact {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    {x : MPt} {a b : Bool} {u : ℂ × ℂ} (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ launchConjugateOverlap Y V O₀ φ₀ i j)
    (hin : x ∈ Metric.ball (0 : MPt) r → (uo_physSky Y Q₀ x a b u).2 ∈
      storedMoser Y (uo_physSky Y Q₀ x a b u).1 false '' V (uo_physSky Y Q₀ x a b u).1)
    (hi : (uo_physSky Y Q₀ x a b u).2 ∈ O₀ (uo_physSky Y Q₀ x a b u).1 i)
    (hval : φ₀ (uo_physSky Y Q₀ x a b u).1 i (uo_physSky Y Q₀ x a b u).2 =
      storedMoser Y i false z)
    (hφ : launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z) :
    ∀ s, Y (.contact i j s) z =
      atlasCoord (launchConjugateTransition Y φ₀)
        (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j s := by
  obtain ⟨_, hzO, hzimg⟩ := hz
  have hco := hatlas.2.2.2.2.2.2.1 (uo_physSky Y Q₀ x a b u).1 i j
    (uo_physSky Y Q₀ x a b u).2 hi (by rw [hval]; exact hzO)
  rw [hval] at hco
  have himg : φ₀ (uo_physSky Y Q₀ x a b u).1 j (uo_physSky Y Q₀ x a b u).2 ∈
      storedMoser Y j false '' V j := by
    rw [← hco.2]; exact hzimg
  have h2 : atlasCoord (launchConjugateTransition Y φ₀)
      (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j =
      launchConjugateTransition Y φ₀ i j z := by
    have h := (uo_pulledSky_read (r := r) hatlas left j hin hco.1 himg).2
    refine h.trans ?_
    show storedMoser Y j true _ = storedMoser Y j true (φ₀ i j (storedMoser Y i false z))
    rw [hco.2]
  rw [hφ] at h2
  intro s
  exact (congrFun h2 s).symm

private theorem uo_hitPhys {ι : Type} {O₀ : ι → ι → Set (Fin 5 → ℂ)}
    {φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α₀ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {i : ι} {zc : Fin 5 → ℂ}
    {A B : Bool} {x₀ : ℂ → MPt} {w₀ : ℂ → ℂ × ℂ} {e₀ f₀ : Fin 2 → (Fin 5 → ℂ)} {Dp : Set ℂ}
    {M : ℂ → Fin 2 → Fin 2 → ℂ}
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ i zc A B x₀ w₀ e₀ f₀ Dp M) {t : ℂ} (ht : t ∈ Dp)
    (Y : StoredRayTuple ℂ) (x : MPt) (wl : ℂ × ℂ) (hev : storedEval Y true x = x₀ t)
    (hww : w₀ t = -wl) :
    (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).2 ∈
        O₀ (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).1 i ∧
      φ₀ (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).1 i
        (Q₀ (storedEval Y true x) A B (-wl.1, -wl.2)).2 = zc := by
  obtain ⟨h1, h2, -⟩ := hphys.2.2.2.2.2.2 t ht
  rw [hww] at h1 h2
  rw [hev]
  exact ⟨h1, h2⟩

private theorem uo_hin_of_same {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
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
  have hzz : z'' = z := by rw [← hz''eq, left j z'' hz''] at h2; exact h2
  have hφ : φ₀ old.1 j (storedMoser Y old.1 false (storedMoser Y old.1 true old.2)) =
      φ₀ old.1 j old.2 := by rw [← hz''eq, hzz]; exact hco.symm
  have hold' : old.2 ∈ O₀ old.1 j := hold
  have hback := congrArg (φ₀ j old.1) hφ
  rw [hatlas.2.2.2.2.2.1 old.1 j _ hMv, hatlas.2.2.2.2.2.1 old.1 j _ hold'] at hback
  exact ⟨_, hv, hback⟩

private theorem uo_hin_of_core {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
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
      (uo_physSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius
          W.chartRadius P.physicalChart) x a b u).2 ∈
        storedMoser (B.Y p ε) (uo_physSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
          W.timeRadius W.chartRadius P.physicalChart) x a b u).1 false ''
          B.D.chart (uo_physSky (B.Y p ε) (skyFamily (W.frame p ε) (W.geodesic p ε)
            W.timeRadius W.chartRadius P.physicalChart) x a b u).1 := by
  have hpb : p ∈ a.base := core.1.2.2 hp
  have hεW : ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    Metric.closedBall_subset_closedBall core.2.2.2.1.le hε
  obtain ⟨_, _, hP⟩ := (core.2.2.2.2.2 p hp ε hε).2.1
  have hpush := (core.2.2.2.2.2 p hp ε hε).2.2.2.2.2.1
  have hWray := (hW.2.2.2.2.2 p hpb ε hεW).2.2.2.2.2.2.1
  have hobj := (hW.2.2.2.2.2 p hpb ε hεW).2.2.2.2.2.2.2.2.1
  rw [hWray] at hobj
  have hatlas : IsHoloAtlas 5 (fun i => canonChart W.chartRadius (P.physicalChart i))
      (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart i) (P.physicalChart j))
      (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart) :=
    hobj.1.1.1
  have left : ∀ l, ∀ v ∈ B.D.chart l,
      storedMoser (B.Y p ε) l true (storedMoser (B.Y p ε) l false v) = v :=
    fun l v hv => (hP l v hv).2.2.1
  rw [hWray, hray] at hpush
  intro x hx a' b' u
  obtain ⟨j, z, _, hold, hco, hsame⟩ := hpush x hx a' b' u
  exact uo_hin_of_same hatlas left _ j z hold hco hsame

private theorem uo_hin_shift {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt} {x₀ : ℂ → MPt} {time : ℂ → ℂ}
    {U : Set ℂ} {x : ℂ → MPt} (A Bb : Bool)
    (hev : ∀ u ∈ U, storedEval Y true (x u) = x₀ (time u))
    (hin0 : ∀ y ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      (uo_physSky Y Q₀ y a b u).2 ∈ storedMoser Y (uo_physSky Y Q₀ y a b u).1 false ''
        D.chart (uo_physSky Y Q₀ y a b u).1) :
    ∀ u ∈ U, x u ∈ Metric.ball (0 : MPt) D.pointRadius → ∀ w' : ℂ × ℂ,
      (Q₀ (x₀ (time u)) (!A) (!Bb) (-w')).2 ∈
        storedMoser Y (Q₀ (x₀ (time u)) (!A) (!Bb) (-w')).1 false ''
          D.chart (Q₀ (x₀ (time u)) (!A) (!Bb) (-w')).1 := by
  intro u hu hb w'
  have h1 := hin0 (x u) hb A Bb w'
  have e : uo_physSky Y Q₀ (x u) A Bb w' = Q₀ (x₀ (time u)) (!A) (!Bb) (-w') := by
    show Q₀ (storedEval Y true (x u)) (!A) (!Bb) (-w'.1, -w'.2) = _
    rw [hev u hu]; rfl
  rw [e] at h1
  exact h1

private theorem uo_rayEndpoints {M P : Type} (Ev : P → M) (Γ : ℂ → P) (u T : ℂ → ℂ)
    {a : ℂ} {ρ : ℝ} (ha : a ≠ 0) (hρ : 0 < ρ) (hu0 : u 0 = 0)
    (_hT : ∀ w ∈ ball (0 : ℂ) (ρ / 2), T w ∈ ball (0 : ℂ) ρ ∧ u (T w) = w)
    (hTu : ∀ t ∈ ball (0 : ℂ) (ρ / 3), u t ∈ ball (0 : ℂ) (ρ / 2) ∧ T (u t) = t) :
    an18Ray Ev Γ T a 0 = Ev (Γ 0) ∧
    (∀ τ₀ ∈ ball (0 : ℂ) (ρ / 3), an18Ray Ev Γ T a (a * u τ₀) = Ev (Γ τ₀)) := by
  have h03 : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 3) := mem_ball_self (by linarith)
  have hT0 : T 0 = 0 := by
    have h := (hTu 0 h03).2; rwa [hu0] at h
  refine ⟨?_, fun τ₀ hτ₀ => ?_⟩
  · show Ev (Γ (T (0 / a))) = Ev (Γ 0)
    rw [zero_div, hT0]
  · show Ev (Γ (T (a * u τ₀ / a))) = Ev (Γ τ₀)
    rw [mul_div_cancel_left₀ _ ha, (hTu τ₀ hτ₀).2]

private theorem uo_rayEnds (hClock1 : T_6_2_an20_clock1)
    {e : K5Chart ≃ Bool × Bool} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {Y : StoredRayTuple ℂ} {ρX : ℝ} (hρX : 0 < ρX)
    (i : K5Chart) (z : P9Pt)
    (hf : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y i z)) (ball (0 : ℂ) ρX))
    (hb : ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e F γ Y i z) t - 1‖ ≤ 1 / 2)
    (hμ : Y (.moserMultiplier i false) z ≠ 0)
    (hΓ0 : an20PhysRay e F γ Y i z 0 = hitBase (e i) (storedMoser Y i false z))
    (hIE0 : storedEval Y true (storedEval Y false (an20PhysRay e F γ Y i z 0)) =
      an20PhysRay e F γ Y i z 0)
    (t₀ : ℂ) (ht₀ : t₀ ∈ ball (0 : ℂ) (ρX / 3)) (y₁ : Point)
    (hΓ1 : an20PhysRay e F γ Y i z t₀ = y₁)
    (hIE1 : storedEval Y true (storedEval Y false (an20PhysRay e F γ Y i z t₀)) =
      an20PhysRay e F γ Y i z t₀) :
    storedEval Y true (an20Ray e F γ Y ρX i z 0) = hitBase (e i) (storedMoser Y i false z) ∧
    storedEval Y true (an20Ray e F γ Y ρX i z
      (an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) t₀)) = y₁ ∧
    Y (.density false) (an20Ray e F γ Y ρX i z 0) ≠ 0 := by
  have ha : an20ChartUnit Y i z ≠ 0 := by
    unfold an20ChartUnit an20Unit
    exact mul_ne_zero (uo_sign_ne i) hμ
  obtain ⟨hu0, -, -, -, hT, hTu⟩ := hClock1 hρX hf hb
  obtain ⟨hE0, hE1⟩ := uo_rayEndpoints (storedEval Y false)
    (an20PhysRay e F γ Y i z) (an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)))
    (an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y i z)) ρX) ha hρX hu0 hT hTu
  have hX0 : an20Ray e F γ Y ρX i z 0 = storedEval Y false (an20PhysRay e F γ Y i z 0) := hE0
  have hX1 : an20Ray e F γ Y ρX i z
      (an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) t₀) =
      storedEval Y false (an20PhysRay e F γ Y i z t₀) := hE1 t₀ ht₀
  refine ⟨by rw [hX0, hIE0, hΓ0], by rw [hX1, hIE1, hΓ1], ?_⟩
  rw [hX0]
  intro h0
  have hb0 := hb 0 (mem_ball_self hρX)
  have hr0 : an20Rate Y (an20PhysRay e F γ Y i z) 0 = 0 := by
    show Y (.density false) (storedEval Y false (an20PhysRay e F γ Y i z 0)) ^ 2 = 0
    rw [h0]; norm_num
  rw [hr0, zero_sub, norm_neg, norm_one] at hb0
  norm_num at hb0

/-! ### N3 Uniform Optical Potential Bound (1-variable Cauchy Estimates) -/

private theorem uo_cauchy_deriv_bound {f : ℂ → ℂ} {z : ℂ} {r M : ℝ}
    (hr : 0 < r) (hdiff : DifferentiableOn ℂ f (Metric.closedBall z r))
    (hbd : ∀ w ∈ Metric.closedBall z r, ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ M / r := by
  let g : ℂ → ℂ := fun w => f (z + w)
  have hmap : Set.MapsTo (fun u : ℂ => z + u) (Metric.closedBall (0 : ℂ) r) (Metric.closedBall z r) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hu
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) r) :=
    hdiff.comp (differentiableOn_id.const_add z) hmap
  have hci : circleIntegral (fun w : ℂ => (1 / (w - 0) ^ 2) • g w) 0 r =
      (2 * (Real.pi : ℂ) * Complex.I) • deriv g 0 :=
    DifferentiableOn.deriv_eq_smul_circleIntegral hr hg_diff
  have hshift : deriv g 0 = deriv f z := by
    have hfz : DifferentiableAt ℂ f z :=
      hdiff.differentiableAt (Metric.closedBall_mem_nhds z hr)
    have hadd : HasDerivAt (fun u : ℂ => z + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add z
    have hfz' : HasDerivAt f (deriv f z) (z + 0) := by
      simpa only [add_zero] using hfz.hasDerivAt
    have hcomp : HasDerivAt g (deriv f z * 1) 0 := hfz'.comp (0 : ℂ) hadd
    simpa only [mul_one] using hcomp.deriv
  have hderiv_eq : deriv f z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun w : ℂ => (1 / (w - 0) ^ 2) • g w) 0 r := by
    rw [← hshift, hci, smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  rw [hderiv_eq]
  have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun w : ℂ => (1 / (w - 0) ^ 2) • g w) (c := (0 : ℂ)) (R := r) (C := M / r ^ 2)
    hr.le (fun w hw => by
      have hwn : ‖w‖ = r := by simpa using hw
      have hmem : z + w ∈ Metric.closedBall z r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwn]
      rw [sub_zero, smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hwn]
      have hgw : ‖g w‖ ≤ M := hbd (z + w) hmem
      have hr2 : 0 ≤ (r ^ 2)⁻¹ := by positivity
      calc 1 / r ^ 2 * ‖g w‖ = (r ^ 2)⁻¹ * ‖g w‖ := by ring
        _ ≤ (r ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left hgw hr2
        _ = M / r ^ 2 := by ring)
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          circleIntegral (fun w : ℂ => (1 / (w - 0) ^ 2) • g w) 0 r‖
      ≤ r * (M / r ^ 2) := hbound
    _ = M / r := by field_simp [hr.ne']

private theorem uo_sq_near_one_bounds {z : ℂ} (h : ‖z ^ 2 - 1‖ ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
  have hsq_le : ‖z‖ ^ 2 ≤ 3 / 2 := by
    have h1 : ‖z ^ 2‖ ≤ ‖z ^ 2 - 1‖ + ‖(1 : ℂ)‖ := by
      have e : z ^ 2 = (z ^ 2 - 1) + 1 := by ring
      calc ‖z ^ 2‖ = ‖(z ^ 2 - 1) + (1 : ℂ)‖ := by rw [← e]
        _ ≤ ‖z ^ 2 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le (z ^ 2 - 1) (1 : ℂ)
    rw [norm_pow, norm_one] at h1
    linarith
  have hsq_ge : 1 / 2 ≤ ‖z‖ ^ 2 := by
    have h1 : ‖(1 : ℂ)‖ - ‖z ^ 2‖ ≤ ‖(1 : ℂ) - z ^ 2‖ := norm_sub_norm_le 1 (z ^ 2)
    rw [norm_one, norm_pow, norm_sub_rev] at h1
    linarith
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  exact ⟨by nlinarith, by nlinarith⟩

private theorem uo_potential_bound
    (hClock1 : T_6_2_an20_clock1) (hClocked : T_5_3_clocked_affine_optical_solution)
    {Φ : ℂ → ℂ} {ρX δ₁ lam : ℝ} {a : ℂ} {M : ℂ → Fin 2 → Fin 2 → ℂ} {Dp : Set ℂ}
    (hδ₁ : 0 < δ₁) (h6 : 6 * δ₁ ≤ ρX) (hlam : 0 < lam) (hlam_lt : lam < ‖a‖)
    (hΦ : ∀ t ∈ Metric.ball (0 : ℂ) ρX, AnalyticAt ℂ Φ t)
    (hb : ∀ t ∈ Metric.ball (0 : ℂ) ρX, ‖Φ t ^ 2 - 1‖ ≤ 1 / 2)
    (hDp : IsOpen Dp) (hMdiff : DifferentiableOn ℂ M Dp)
    (hMdet : ∀ s ∈ Dp, (matDeriv 1 M s).det ≠ 0)
    (hκ : ∀ s ∈ Dp, opticalPotential M s = 0)
    (hmap : Set.MapsTo (an32Time Φ ρX a) (Metric.ball (0 : ℂ) (2 * ‖a‖ * δ₁)) Dp)
    (hclock : ∀ u ∈ Metric.ball (0 : ℂ) (2 * ‖a‖ * δ₁),
      AnalyticAt ℂ (an32Time Φ ρX a) u ∧
      AnalyticAt ℂ (fun s => Φ (an32Time Φ ρX a s)) u ∧
      Φ (an32Time Φ ρX a u) ≠ 0 ∧
      ∀ᶠ s in 𝓝 u, HasDerivAt (an32Time Φ ρX a)
        ((a * (fun s => Φ (an32Time Φ ρX a s)) s ^ 2)⁻¹) s) :
    ∀ u ∈ Metric.ball (0 : ℂ) (2 * ‖a‖ * δ₁),
      ‖opticalPotential (M ∘ an32Time Φ ρX a) u‖ ≤ 16 / (lam * δ₁) ^ 2 := by
  have ha0 : 0 < ‖a‖ := hlam.trans hlam_lt
  have ha : a ≠ 0 := norm_pos_iff.mp ha0
  have hρX : 0 < ρX := by linarith
  have hf : DifferentiableOn ℂ (fun t => Φ t ^ 2) (Metric.ball (0 : ℂ) ρX) :=
    fun t ht => ((hΦ t ht).differentiableAt.pow 2).differentiableWithinAt
  obtain ⟨-, -, -, hTan, hT, -⟩ := hClock1 hρX hf hb
  let σX : ℂ → ℂ := fun s => Φ (an32Time Φ ρX a s)
  have hσX_big : ∀ s ∈ Metric.ball (0 : ℂ) (3 * ‖a‖ * δ₁),
      AnalyticAt ℂ σX s ∧ (1 / 2 : ℝ) ≤ ‖σX s‖ ∧ ‖σX s‖ ≤ 2 := by
    intro s hs
    have hsa : s / a ∈ Metric.ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff] at hs ⊢
      rw [norm_div, div_lt_iff₀ ha0]
      have h3 : 3 * ‖a‖ * δ₁ ≤ ρX / 2 * ‖a‖ := by nlinarith
      linarith
    have htb : an32Time Φ ρX a s ∈ Metric.ball (0 : ℂ) ρX := (hT (s / a) hsa).1
    have hdivA : AnalyticAt ℂ (fun w : ℂ => w / a) s := analyticAt_id.div analyticAt_const ha
    have htA : AnalyticAt ℂ (an32Time Φ ρX a) s :=
      AnalyticAt.comp (g := an20ClockInv1 (fun t => Φ t ^ 2) ρX) (f := fun w => w / a)
        (hTan (s / a) hsa) hdivA
    have hσA : AnalyticAt ℂ σX s :=
      AnalyticAt.comp (g := Φ) (f := an32Time Φ ρX a) (hΦ _ htb) htA
    exact ⟨hσA, uo_sq_near_one_bounds (hb _ htb)⟩
  have hderiv_diff : ∀ s ∈ Metric.ball (0 : ℂ) (3 * ‖a‖ * δ₁), DifferentiableAt ℂ (deriv σX) s := by
    intro s hs
    have hfd : DifferentiableAt ℂ (fderiv ℂ σX) s := (hσX_big s hs).1.fderiv.differentiableAt
    have hcomp : DifferentiableAt ℂ
        (fun w => (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) (fderiv ℂ σX w)) s :=
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt).comp s hfd
    have hev : (fun w => (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)) (fderiv ℂ σX w)) =ᶠ[𝓝 s]
        deriv σX := by
      filter_upwards [isOpen_ball.mem_nhds hs] with w _
      simp
    exact hcomp.congr_of_eventuallyEq hev.symm
  intro u hu
  let r₀ : ℝ := lam * δ₁ / 2
  have hr₀ : 0 < r₀ := by positivity
  have hball_sub : ∀ w ∈ Metric.closedBall u r₀,
      Metric.closedBall w r₀ ⊆ Metric.ball (0 : ℂ) (3 * ‖a‖ * δ₁) := by
    intro w hw ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hw hζ
    rw [mem_ball_zero_iff] at hu ⊢
    have h1 : ‖ζ‖ ≤ ‖ζ - w‖ + ‖w - u‖ + ‖u‖ := by
      have e : ζ = (ζ - w) + (w - u) + u := by ring
      calc ‖ζ‖ = ‖(ζ - w) + (w - u) + u‖ := by rw [← e]
        _ ≤ ‖(ζ - w) + (w - u)‖ + ‖u‖ := norm_add_le _ _
        _ ≤ ‖ζ - w‖ + ‖w - u‖ + ‖u‖ := add_le_add (norm_add_le (ζ - w) (w - u)) le_rfl
    have h2 : 2 * r₀ < ‖a‖ * δ₁ := by
      dsimp only [r₀]; nlinarith
    linarith
  have hd1_bd : ∀ w ∈ Metric.closedBall u r₀, ‖deriv σX w‖ ≤ 2 / r₀ := by
    intro w hw
    exact uo_cauchy_deriv_bound hr₀
      (fun ζ hζ => (hσX_big ζ (hball_sub w hw hζ)).1.differentiableAt.differentiableWithinAt)
      (fun ζ hζ => (hσX_big ζ (hball_sub w hw hζ)).2.2)
  have hd2_bd : ‖deriv (deriv σX) u‖ ≤ (2 / r₀) / r₀ := by
    refine uo_cauchy_deriv_bound hr₀ ?_ hd1_bd
    intro w hw
    have hwbig : w ∈ Metric.ball (0 : ℂ) (3 * ‖a‖ * δ₁) :=
      hball_sub w hw (Metric.mem_closedBall_self hr₀.le)
    exact (hderiv_diff w hwbig).differentiableWithinAt
  have hd2_eq : ‖deriv (deriv σX) u‖ ≤ 8 / (lam * δ₁) ^ 2 := by
    calc ‖deriv (deriv σX) u‖ ≤ (2 / r₀) / r₀ := hd2_bd
      _ = 8 / (lam * δ₁) ^ 2 := by dsimp only [r₀]; field_simp [hlam.ne', hδ₁.ne']; ring
  obtain ⟨htA, hσA, hσne, htd⟩ := hclock u hu
  have hsol := hClocked (M ∘ an32Time Φ ρX a) M (an32Time Φ ρX a) σX a u 1 0
    (hMdiff.analyticAt (hDp.mem_nhds (hmap hu))) (hMdet _ (hmap hu)) (hκ _ (hmap hu))
    Filter.EventuallyEq.rfl htA hσA hσne ha htd
  have hyeq : (fun s => σX s * (1 + 0 * an32Time Φ ρX a s)) = σX := by
    funext s; ring
  have hyu : σX u * (1 + 0 * an32Time Φ ρX a u) = σX u := by ring
  have hdd : HasDerivAt (deriv σX) (-(opticalPotential (M ∘ an32Time Φ ρX a) u * σX u)) u := by
    have hsol2 : HasDerivAt (deriv (fun s => σX s * (1 + 0 * an32Time Φ ρX a s)))
        (-(opticalPotential (M ∘ an32Time Φ ρX a) u * (σX u * (1 + 0 * an32Time Φ ρX a u)))) u :=
      hsol.2
    rw [hyeq, hyu] at hsol2
    exact hsol2
  have hprod : ‖opticalPotential (M ∘ an32Time Φ ρX a) u‖ * ‖σX u‖ = ‖deriv (deriv σX) u‖ := by
    rw [hdd.deriv, norm_neg, norm_mul]
  have hu_big : u ∈ Metric.ball (0 : ℂ) (3 * ‖a‖ * δ₁) :=
    Metric.ball_subset_ball (by nlinarith) hu
  have hσlow : (1 / 2 : ℝ) ≤ ‖σX u‖ := (hσX_big u hu_big).2.1
  have hkn0 : 0 ≤ ‖opticalPotential (M ∘ an32Time Φ ρX a) u‖ := norm_nonneg _
  have hhalf : (1 / 2 : ℝ) * ‖opticalPotential (M ∘ an32Time Φ ρX a) u‖ ≤ 8 / (lam * δ₁) ^ 2 := by
    calc (1 / 2 : ℝ) * ‖opticalPotential (M ∘ an32Time Φ ρX a) u‖
        ≤ ‖σX u‖ * ‖opticalPotential (M ∘ an32Time Φ ρX a) u‖ :=
          mul_le_mul_of_nonneg_right hσlow hkn0
      _ = ‖deriv (deriv σX) u‖ := by rw [mul_comm, hprod]
      _ ≤ 8 / (lam * δ₁) ^ 2 := hd2_eq
  have h16 : 2 * (8 / (lam * δ₁) ^ 2) = 16 / (lam * δ₁) ^ 2 := by ring
  linarith

/-! ### N3 Grönwall Matrix Operator Norm Bounds -/

private theorem uo_hasDerivAt_pi {f : ℝ → Fin 2 → ℂ} {f' : Fin 2 → ℂ} {t : ℝ}
    (h : ∀ r : Fin 2, HasDerivAt (fun s => f s r) (f' r) t) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt f
      (ContinuousLinearMap.pi fun r => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' r)) t :=
    hasFDerivAt_pi.mpr fun r => hasDerivAt_iff_hasFDerivAt.mp (h r)
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun x => funext fun r => ?_)
  simp

private def uo_phase (z : ℂ) : ℂ :=
  if z = 0 then 0 else z⁻¹ * (‖z‖ : ℂ)

private theorem uo_phase_norm_le_one (z : ℂ) : ‖uo_phase z‖ ≤ 1 := by
  unfold uo_phase
  split_ifs with hz
  · rw [norm_zero]; norm_num
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem uo_mul_phase (z : ℂ) : z * uo_phase z = (‖z‖ : ℂ) := by
  unfold uo_phase
  split_ifs with hz
  · simp [hz]
  · rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]

private theorem uo_p57OpNorm_of_mulVec_le (M : P57Matrix ℂ) {B : ℝ}
    (h : ∀ v : Fin 2 → ℂ, ‖v‖ ≤ 1 → ‖M.mulVec v‖ ≤ B) :
    p57OpNorm M ≤ B := by
  have hrow : ∀ r : Fin 2, ‖M r 0‖ + ‖M r 1‖ ≤ B := by
    intro r
    let v : Fin 2 → ℂ := ![uo_phase (M r 0), uo_phase (M r 1)]
    have hv : ‖v‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro c
      fin_cases c
      · exact uo_phase_norm_le_one (M r 0)
      · exact uo_phase_norm_le_one (M r 1)
    have hmv : M.mulVec v r = ((‖M r 0‖ + ‖M r 1‖ : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, uo_mul_phase, Complex.ofReal_add]
    have hnorm : ‖M r 0‖ + ‖M r 1‖ = ‖M.mulVec v r‖ := by
      rw [hmv, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hnorm]
    exact (norm_le_pi_norm (M.mulVec v) r).trans (h v hv)
  exact max_le (hrow 0) (hrow 1)

private theorem uo_gronwall_shifted {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → P57Matrix ℂ}
    {ℓMax K : ℝ} (hℓMax : 0 ≤ ℓMax) (hK : 0 ≤ K)
    (hFund : IsOpticalFundamentalOn U κ F) (hκbd : ∀ w ∈ U, ‖κ w‖ ≤ K)
    {z₀ c : ℂ} (hc : ‖c‖ ≤ ℓMax) (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z₀ + (t : ℂ) * c ∈ U)
    {C₀ : P57Matrix ℂ} (hinit : F z₀ * C₀ = 1) :
    p57OpNorm (F (z₀ + c) * C₀) ≤ Real.exp (ℓMax * (1 + K)) := by
  refine uo_p57OpNorm_of_mulVec_le (F (z₀ + c) * C₀) fun v₀ hv₀ => ?_
  let w₀ : Fin 2 → ℂ := C₀.mulVec v₀
  let y : ℝ → Fin 2 → ℂ := fun t => (F (z₀ + (t : ℂ) * c)).mulVec w₀
  let V : ℝ → (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
    fun t v => ![c * v 1, c * (-(κ (z₀ + (t : ℂ) * c) * v 0))]
  have hpath : ∀ t : ℝ, HasDerivAt (fun r : ℝ => z₀ + (r : ℂ) * c) c t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    have h2 : HasDerivAt (fun r : ℝ => z₀ + (r : ℂ) * c) (1 * c) t :=
      (h1.mul_const c).const_add z₀
    simpa only [one_mul] using h2
  have hyd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (V t (y t)) t := by
    intro t ht
    have hmem : z₀ + (t : ℂ) * c ∈ U := hseg t ht
    refine uo_hasDerivAt_pi fun r => ?_
    fin_cases r
    · change HasDerivAt (fun s => y s 0) (V t (y t) 0) t
      have hterm : ∀ j : Fin 2,
          HasDerivAt (fun s : ℝ => F (z₀ + (s : ℂ) * c) 0 j * w₀ j)
            ((c * F (z₀ + (t : ℂ) * c) 1 j) * w₀ j) t := fun j =>
        (((hFund.2.2.2 _ hmem j).1.scomp_of_eq t (hpath t) rfl).mul_const (w₀ j))
      have hsum := (hterm 0).add (hterm 1)
      have heq : (fun s : ℝ => y s 0) = fun s : ℝ =>
          F (z₀ + (s : ℂ) * c) 0 0 * w₀ 0 + F (z₀ + (s : ℂ) * c) 0 1 * w₀ 1 := by
        funext s; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      refine hsum.congr_deriv ?_
      simp only [V, y, Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · change HasDerivAt (fun s => y s 1) (V t (y t) 1) t
      have hterm : ∀ j : Fin 2,
          HasDerivAt (fun s : ℝ => F (z₀ + (s : ℂ) * c) 1 j * w₀ j)
            ((c * -(κ (z₀ + (t : ℂ) * c) * F (z₀ + (t : ℂ) * c) 0 j)) * w₀ j) t := fun j =>
        (((hFund.2.2.2 _ hmem j).2.scomp_of_eq t (hpath t) rfl).mul_const (w₀ j))
      have hsum := (hterm 0).add (hterm 1)
      have heq : (fun s : ℝ => y s 1) = fun s : ℝ =>
          F (z₀ + (s : ℂ) * c) 1 0 * w₀ 0 + F (z₀ + (s : ℂ) * c) 1 1 * w₀ 1 := by
        funext s; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      refine hsum.congr_deriv ?_
      simp only [V, y, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
  let L : ℝ≥0 := ⟨ℓMax * (1 + K), by positivity⟩
  have hL : ∀ t ∈ Set.Ico (0 : ℝ) 1, LipschitzOnWith L (V t) Set.univ := by
    intro t ht
    have hκt : ‖κ (z₀ + (t : ℂ) * c)‖ ≤ K := hκbd _ (hseg t (Set.Ico_subset_Icc_self ht))
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro v₁ _ v₂ _
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    fin_cases r
    · show ‖c * v₁ 1 - c * v₂ 1‖ ≤ (L : ℝ) * ‖v₁ - v₂‖
      rw [← mul_sub, norm_mul]
      have hv1 : ‖v₁ 1 - v₂ 1‖ ≤ ‖v₁ - v₂‖ := norm_le_pi_norm (v₁ - v₂) 1
      calc ‖c‖ * ‖v₁ 1 - v₂ 1‖ ≤ ℓMax * ‖v₁ - v₂‖ :=
            mul_le_mul hc hv1 (norm_nonneg _) hℓMax
        _ ≤ ℓMax * (1 + K) * ‖v₁ - v₂‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    · show ‖c * -(κ (z₀ + (t : ℂ) * c) * v₁ 0) - c * -(κ (z₀ + (t : ℂ) * c) * v₂ 0)‖ ≤
          (L : ℝ) * ‖v₁ - v₂‖
      have e : c * -(κ (z₀ + (t : ℂ) * c) * v₁ 0) - c * -(κ (z₀ + (t : ℂ) * c) * v₂ 0) =
          -(c * κ (z₀ + (t : ℂ) * c) * (v₁ 0 - v₂ 0)) := by ring
      rw [e, norm_neg, norm_mul, norm_mul]
      have hv0 : ‖v₁ 0 - v₂ 0‖ ≤ ‖v₁ - v₂‖ := norm_le_pi_norm (v₁ - v₂) 0
      have hck : ‖c‖ * ‖κ (z₀ + (t : ℂ) * c)‖ ≤ ℓMax * K :=
        mul_le_mul hc hκt (norm_nonneg _) hℓMax
      calc ‖c‖ * ‖κ (z₀ + (t : ℂ) * c)‖ * ‖v₁ 0 - v₂ 0‖
          ≤ (ℓMax * K) * ‖v₁ - v₂‖ := mul_le_mul hck hv0 (norm_nonneg _) (by positivity)
        _ ≤ ℓMax * (1 + K) * ‖v₁ - v₂‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun _ : ℝ => (0 : Fin 2 → ℂ)) (V t 0) t := by
    intro t _
    have hV0 : V t 0 = 0 := by
      funext r; fin_cases r <;> simp [V]
    rw [hV0]
    exact hasDerivAt_const t (0 : Fin 2 → ℂ)
  have hy0 : dist (y 0) 0 ≤ 1 := by
    rw [dist_zero_right]
    have e0 : y 0 = v₀ := by
      dsimp only [y, w₀]
      rw [Complex.ofReal_zero, zero_mul, add_zero, Matrix.mulVec_mulVec, hinit, Matrix.one_mulVec]
    rw [e0]
    exact hv₀
  have hkey := dist_le_of_trajectories_ODE_of_mem (v := V) (s := fun _ => Set.univ) (K := L)
    (f := y) (g := fun _ => (0 : Fin 2 → ℂ)) (a := 0) (b := 1) (δ := 1)
    hL
    (fun t ht => (hyd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hyd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _)
    continuousOn_const
    (fun t ht => (hgd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _)
    hy0 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hy1 : y 1 = (F (z₀ + c) * C₀).mulVec v₀ := by
    dsimp only [y, w₀]
    rw [Complex.ofReal_one, one_mul, Matrix.mulVec_mulVec]
  rw [dist_zero_right, hy1, sub_zero, mul_one, one_mul] at hkey
  exact hkey

private theorem uo_fundamental_opNorm_bounds {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → P57Matrix ℂ}
    {ℓMax K : ℝ} (hℓMax : 0 ≤ ℓMax) (hK : 0 ≤ K)
    (hConv : Convex ℝ U) (hFund : IsOpticalFundamentalOn U κ F)
    (hUbd : U ⊆ Metric.ball (0 : ℂ) ℓMax) (hκbd : ∀ w ∈ U, ‖κ w‖ ≤ K) :
    ∀ u ∈ U, p57OpNorm (F u) ≤ Real.exp (ℓMax * (1 + K)) ∧
      p57OpNorm (F u)⁻¹ ≤ Real.exp (ℓMax * (1 + K)) := by
  intro u hu
  have hu_le : ‖u‖ ≤ ℓMax := (mem_ball_zero_iff.mp (hUbd hu)).le
  have h0U : (0 : ℂ) ∈ U := hFund.2.1
  have hseg_fwd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) + (t : ℂ) * u ∈ U := by
    intro t ht
    have hmem := hConv h0U hu (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    simpa [smul_zero, zero_add, Complex.real_smul] using hmem
  have hseg_bwd : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + (t : ℂ) * (-u) ∈ U := by
    intro t ht
    have hmem := hConv hu h0U (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    have e : (1 - t) • u + t • (0 : ℂ) = u + (t : ℂ) * (-u) := by
      rw [smul_zero, add_zero, Complex.real_smul]
      push_cast
      ring
    rwa [e] at hmem
  have hfwd : p57OpNorm (F u) ≤ Real.exp (ℓMax * (1 + K)) := by
    have h := uo_gronwall_shifted hℓMax hK hFund hκbd hu_le hseg_fwd
      (C₀ := 1) (by rw [hFund.2.2.1, mul_one])
    simpa only [zero_add, mul_one] using h
  have hdet : (F u).det = 1 := uo_fundamental_det hFund hConv.isPreconnected hu
  have hmulInv : F u * (F u)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv (F u) ?_
    rw [hdet]
    exact isUnit_one
  have hbwd : p57OpNorm (F u)⁻¹ ≤ Real.exp (ℓMax * (1 + K)) := by
    have h := uo_gronwall_shifted hℓMax hK hFund hκbd (by rwa [norm_neg]) hseg_bwd
      (C₀ := (F u)⁻¹) hmulInv
    simpa only [add_neg_cancel, hFund.2.2.1, one_mul] using h
  exact ⟨hfwd, hbwd⟩

/-! ### Main assembly of `T_6_2_an49_facts_uniform_optics_v1` -/

theorem S_6_2_an49_facts_uniform_optics_v1_v1
    (hOF : T_6_2_an49_optics_first)
    (hSkyHit : T_6_2_an35_sky_hit)
    (hTimeClock : T_6_2_an32_time_clock)
    (hClock1 : T_6_2_an20_clock1)
    (hG1 : T_6_2_an39_geom_group)
    (hG2 : T_6_2_an49_density_group)
    (hGx : T_6_2_an39_ray_clock_group)
    (hGm : T_6_2_an39_moser_local)
    (hClocked : T_5_3_clocked_affine_optical_solution)
    (hConfU : T_6_2_an39_conf_uniform_v1) :
    T_6_2_an49_facts_uniform_optics_v1 := by
  intro k P a W B hW core p hp ε hε hpa hεW O₀ φ₀ Q₀ hO hφ hQ c₁ G₁ H₁ I₁ X₁ T₁ hray
    Qout hQout ρX ρ δ₁ δ R₁ ρE lam Mμ cu g hcontact hcu hV hcanon hlam hlamM hμbd hIE hDens hEd
    hconf hEv hIv hcap left hwit hopen hAn hpar hH h7 D hDpos hDle
  obtain ⟨E4, dens, tr, Sd, hev, hY, hda, hσS, htb, hSN, hEa, hE2⟩ := hDens
  obtain ⟨hδ₁, hR₁, hδR, h6, h4δ, h18, h18E, h5, hρT, hρXT, h2E, h600⟩ := hcap
  subst hO hφ hQ
  have h4 : 4 * δ₁ ≤ ρX := by linarith
  have hρX : 0 < ρX := by linarith
  have hMμ_pos : 0 < Mμ := hlam.trans_le hlamM
  have hμV : ∀ l, ∀ y ∈ B.D.chart l, (B.Y p ε) (.moserMultiplier l false) y ≠ 0 :=
    fun l y hy => norm_pos_iff.mp (hlam.trans (hμbd l y hy).1)
  have hflow := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.1
  have hP := (core.2.2.2.2.2 p hp ε hε).2.1
  have hWray := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.2.1
  have hobj := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.2.2.2.1
  rw [hWray] at hobj
  have hatlas : IsHoloAtlas 5 (fun i => canonChart W.chartRadius (P.physicalChart i))
      (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart i) (P.physicalChart j))
      (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart) :=
    hobj.1.1.1
  have hin := uo_hin_of_core hW core hp hε hray
  have hswapEq : (an49SwapSky B Qout).ray p ε =
      (B.D.chart,
        launchConjugateOverlap (B.Y p ε) B.D.chart
          (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            (P.physicalChart i) (P.physicalChart j))
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart),
        launchConjugateTransition (B.Y p ε)
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart),
        fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier (B.Y p ε)
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
          c₁,
        an49MixSky B.D.pointRadius
          (launchPulledSky (B.Y p ε)
            (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart))
          (an49PulledSkyRep (B.Y p ε) B.D.chart
            (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
              (P.physicalChart i) (P.physicalChart j))
            (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
            (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)),
        G₁, H₁, I₁, X₁, T₁) := by
    show an49ReplaceSky (B.ray p ε)
      (an49MixSky B.D.pointRadius (an49SkyOf (B.ray p ε)) (Qout p ε)) = _
    rw [hray, hQout]; rfl
  let X : K5Chart → P9Pt → ℂ → MPt :=
    fun i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z
  let τ : K5Chart → K5Chart → P9Pt → ℂ :=
    fun i j z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) ρ (B.Y p ε) i j z
  let Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
    fun i _ z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) ρX (B.Y p ε) i z
  let ℓ : ℝ := min (lam * δ₁ / 2) (lam * D.pointRadius / 50)
  let ℓMax : ℝ := 2 * Mμ * δ₁
  let K : ℝ := 16 / (lam * δ₁) ^ 2
  have hℓ_pos : 0 < ℓ := lt_min (by positivity) (by positivity)
  have hℓ_le_ℓMax : ℓ ≤ ℓMax :=
    (min_le_left _ _).trans (by dsimp only [ℓMax]; nlinarith)
  have hK_nonneg : 0 ≤ K := by positivity
  rw [hswapEq]
  unfold IsUniformLaunchFreshStoredOptics
  refine ⟨hℓ_pos, hℓ_le_ℓMax, hK_nonneg, ?_⟩
  intro i j z hz
  have hzc : z ∈ B.D.chart i := hz.1
  have h4pos : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * δ₁) := Metric.mem_ball_self (by linarith)
  obtain ⟨A, Bb, w₀, e₀, f₀, M, he, hphys, hκ, hw₀, hlab, hxr, -, htube, hμ, hIEi, hΓ0, ht₀,
    hΓ1, hz'V, hμj, hΓ0j, hIEj⟩ :=
    hG1 hW hpa hεW (B.Y p ε) B.D.chart hV hcanon hδR hR₁ left hμV hwit h4δ h18 hIE h18E h5
      hρT i j hz
  have hd := hG2 hW hpa hεW (B.Y p ε) hcanon hδR hR₁ hρXT h2E (p, ε) E4 dens tr hev hY hda
    hσS htb hSN hEa hE2 i htube
  have hdj := hG2 hW hpa hεW (B.Y p ε) hcanon hδR hR₁ hρXT h2E (p, ε) E4 dens tr hev hY hda
    hσS htb hSN hEa hE2 j (hV j _ hz'V)
  have hΦ : ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => (B.Y p ε) (.density false) (storedEval (B.Y p ε) false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s))) t :=
    fun t ht => (hd t ht).1
  have hb : ∀ t ∈ Metric.ball (0 : ℂ) ρX,
      ‖(B.Y p ε) (.density false) (storedEval (B.Y p ε) false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z t)) ^ 2 - 1‖ ≤
        1 / 2 :=
    fun t ht => (hd t ht).2
  have ht₀4 : (Classical.epsilon fun s : ℂ => s ∈ Metric.ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
      Metric.ball (0 : ℂ) (4 * δ₁) :=
    Metric.ball_subset_ball (by linarith) ht₀
  obtain ⟨hx, hevx⟩ := hGx hW hpa hεW (B.Y p ε) hδ₁ h4 hcanon hδR hR₁ hρXT h2E
    hEd i htube hμ hΦ hb hIEi
  obtain ⟨hzf, hzi, hzμ⟩ := hpar i j z hz
  obtain ⟨hMfA, hMiA, hμd, hα₀⟩ :=
    hGm hW hpa hεW hAn hp hε i hzf hzi hzμ (hH i _ htube)
  have hfj : DifferentiableOn ℂ (an20Rate (B.Y p ε) (an20PhysRay P.physicalChart (W.frame p ε)
      (W.geodesic p ε) (B.Y p ε) j (launchConjugateTransition (B.Y p ε)
        (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart) i j z)))
      (Metric.ball (0 : ℂ) ρX) :=
    fun t ht => (((hdj t ht).1).differentiableAt.pow 2).differentiableWithinAt
  have h7' := h7 i j z hz A Bb w₀ e₀ f₀ M he hphys hlab
  rw [hQout] at h7'
  have ha : an20ChartUnit (B.Y p ε) i z ≠ 0 := by
    unfold an20ChartUnit an20Unit; exact mul_ne_zero (uo_sign_ne i) hμ
  have hnorm_a_gt : lam < ‖an20ChartUnit (B.Y p ε) i z‖ := by
    rw [uo_chartUnit_norm]; exact (hμbd i z hzc).1
  have hnorm_a_le : ‖an20ChartUnit (B.Y p ε) i z‖ ≤ Mμ := by
    rw [uo_chartUnit_norm]; exact (hμbd i z hzc).2
  let Φi : ℂ → ℂ := fun t => (B.Y p ε) (.density false) (storedEval (B.Y p ε) false
    (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z t))
  let U₀ : Set ℂ := Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁)
  let time := an32Time Φi ρX (an20ChartUnit (B.Y p ε) i z)
  let σX := fun s => Φi (time s)
  obtain ⟨hUo, hUc, h0U, ht0, hσ0, hmap, hdiff, hne, hclock, hτmem⟩ :=
    hTimeClock (Φ := Φi) ha hδ₁ h4 hΦ hb
  have hfi : DifferentiableOn ℂ (an20Rate (B.Y p ε)
      (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z))
      (Metric.ball (0 : ℂ) ρX) :=
    fun t ht => ((hΦ t ht).differentiableAt.pow 2).differentiableWithinAt
  have ht₀3 : (Classical.epsilon fun s : ℂ => s ∈ Metric.ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z s
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
      Metric.ball (0 : ℂ) (ρX / 3) := by
    rw [Metric.mem_ball, dist_zero_right] at ht₀ ⊢; linarith
  obtain ⟨e0, e1, d0⟩ := uo_rayEnds hClock1 hρX i z hfi hb hμ hΓ0 (hIEi 0 h4pos) _ ht₀3 _
    hΓ1 (hIEi _ ht₀4)
  have h03 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (ρX / 3) := Metric.mem_ball_self (by linarith)
  have d12 := (uo_rayEnds hClock1 hρX j _ hfj (fun t ht => (hdj t ht).2) hμj hΓ0j
    (hIEj 0 h4pos) 0 h03 _ rfl (hIEj 0 h4pos)).2.2
  have hjin : ∀ u ∈ U₀, ∀ᶠ w' in 𝓝 (-w₀ (time u)),
      (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z (time u))
          (!A) (!Bb) (-w')).2 ∈
        hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          (P.physicalChart (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart
            (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z (time u))
            (!A) (!Bb) (-w')).1)
          (P.physicalChart i) := by
    intro u hu
    have hlab_u := hlab _ (hmap hu)
    exact hSkyHit.2.2.1 hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart
      (O₀ := fun k' l' => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart k') (P.physicalChart l'))
      (fun _ _ => rfl) i (!A) (!Bb) he (hxr _ (hmap hu))
      (by simpa [norm_neg] using hlab_u.1) (by simpa [norm_neg] using hlab_u.2)
  obtain ⟨h1_U₀, h4_U₀⟩ := hOF hP _ _ _ hatlas _ i z A Bb
    (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z) w₀ e₀ f₀
    (Metric.ball (0 : ℂ) (4 * δ₁)) M hphys hκ time U₀ hUo h0U hmap hdiff hne σX ha ht0 hσ0
    hclock (X i z) (fun u => -w₀ (time u)) hzc (hopen i) hMfA hMiA hμd hα₀ hx
    ((hw₀.comp hdiff hmap).neg) hevx (fun u _ => (neg_neg _).symm)
    (uo_hin_shift A Bb hevx hin) hjin
  have hτU₀ : τ i j z ∈ U₀ := hτmem _ ht₀
  have hhit : ∀ s, (B.Y p ε) (.contact i j s) z =
      atlasCoord (launchConjugateTransition (B.Y p ε)
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart))
        (an49MixSky B.D.pointRadius
          (launchPulledSky (B.Y p ε)
            (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart))
          (an49PulledSkyRep (B.Y p ε) B.D.chart
            (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
              (P.physicalChart i) (P.physicalChart j))
            (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
            (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart))
          (X i z (τ i j z)) A Bb (-w₀ (time (τ i j z)))) j s := by
    obtain ⟨hi_p, hval_p⟩ := uo_hitPhys hphys (hmap hτU₀) (B.Y p ε) (X i z (τ i j z))
      (-w₀ (time (τ i j z))) (hevx _ hτU₀) (neg_neg _).symm
    exact uo_hit_contact hatlas left i j z hz (fun hb' => hin _ hb' A Bb _) hi_p hval_p
      (hcontact i j z).symm
  have hU₀_sub_ℓMax : U₀ ⊆ Metric.ball (0 : ℂ) ℓMax :=
    Metric.ball_subset_ball (by dsimp only [ℓMax]; nlinarith)
  have hκ_U₀ : ∀ u ∈ U₀, ‖opticalPotential (M ∘ time) u‖ ≤ K :=
    uo_potential_bound hClock1 hClocked hδ₁ h6 hlam hnorm_a_gt hΦ hb isOpen_ball
      hphys.2.2.2.2.2.1 (fun s hs => (hphys.2.2.2.2.2.2 s hs).2.2.2.1) hκ hmap hclock
  have hℓ_le_δ : ℓ ≤ ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁ / 2 :=
    (min_le_left _ _).trans (by nlinarith)
  have hℓ_le_rP : ℓ ≤ ‖an20ChartUnit (B.Y p ε) i z‖ * D.pointRadius / 50 :=
    (min_le_right _ _).trans (by nlinarith)
  have hEvD : ∀ y : MPt, ‖y‖ < D.pointRadius → ‖storedEval (B.Y p ε) false y - y‖ ≤ ‖y‖ / 100 :=
    fun y hy => hEv y (lt_of_lt_of_le hy hDle)
  have hIvD : ∀ y : MPt, ‖y‖ < D.pointRadius → ‖storedEval (B.Y p ε) true y - y‖ ≤ ‖y‖ / 100 :=
    fun y hy => hIv y (lt_of_lt_of_le hy hDle)
  obtain ⟨hunconf, hconf_case⟩ := hConfU hW hpa hεW (B.Y p ε) hδ₁ h4 hcanon hδR hR₁ hρXT h600
    hconf hEvD hIvD i j htube hμ hΦ hb hΓ0 (hIEi 0 h4pos) ht₀ hΓ1 (hIEi _ ht₀4) hℓ_pos hℓ_le_δ
  obtain ⟨c11, c12⟩ := uo_optics_cauchy (B.Y p ε) X τ Fm cu i z d0
  obtain ⟨-, c13⟩ := uo_optics_cauchy (B.Y p ε) X τ Fm cu j _ d12
  have hFm_eq : Fm i j z = an21Fund σX time (an20ChartUnit (B.Y p ε) i z) := rfl
  rw [← hFm_eq] at h4_U₀
  by_cases hsmall :
      ‖storedEval (B.Y p ε) false
          (hitBase (P.physicalChart i) (storedMoser (B.Y p ε) i false z))‖ < D.pointRadius / 2 ∧
      ‖storedEval (B.Y p ε) false (hitBase (P.physicalChart j) (storedMoser (B.Y p ε) j false
          (launchConjugateTransition (B.Y p ε)
            (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
            i j z)))‖ < D.pointRadius / 2
  · obtain ⟨U', hU'o, hU'c, hU'sub, h0U', hτU', hU'balls, hU'ball⟩ :=
      hconf_case hℓ_le_rP hsmall.1 hsmall.2
    have h4_U' := uo_fund_mono h4_U₀ hU'o h0U' hU'sub
    have hU'_ℓMax : U' ⊆ Metric.ball (0 : ℂ) ℓMax := hU'sub.trans hU₀_sub_ℓMax
    have hκ_U' : ∀ u ∈ U', ‖opticalPotential (M ∘ time) u‖ ≤ K := fun u hu => hκ_U₀ u (hU'sub hu)
    refine ⟨A, Bb, X i z, fun u => -w₀ (time u), _, _, U', M ∘ time, Fm i j z, cu i j z,
      fun w => an17State (an17Jet (B.Y p ε) X i w),
      fun w => an17State (an17Jet (B.Y p ε) X j w),
      uo_tsg_mono h1_U₀ hU'o hU'sub, hτU', hU'c.isPreconnected, h4_U',
      e0, e1, fun t ht v => h7' t (hU'sub ht) v, hcu i j z hz, hhit,
      uo_optics_opticalHit (B.Y p ε) X τ Fm cu i j z, c11, c12, c13,
      uo_optics_adapt01 (B.Y p ε) X τ Fm cu _ _ _ i j z,
      fun t _ => uo_optics_affine (B.Y p ε) X τ Fm cu _ i j z (hcontact i j z).symm t,
      fun _ _ => ⟨hU'c, hU'ball⟩, hU'balls, hU'_ℓMax, hκ_U',
      uo_fundamental_opNorm_bounds (by positivity) hK_nonneg hU'c h4_U' hU'_ℓMax hκ_U'⟩
  · refine ⟨A, Bb, X i z, fun u => -w₀ (time u), _, _, U₀, M ∘ time, Fm i j z, cu i j z,
      fun w => an17State (an17Jet (B.Y p ε) X i w),
      fun w => an17State (an17Jet (B.Y p ε) X j w),
      h1_U₀, hτU₀, hUc.isPreconnected, h4_U₀,
      e0, e1, h7', hcu i j z hz, hhit,
      uo_optics_opticalHit (B.Y p ε) X τ Fm cu i j z, c11, c12, c13,
      uo_optics_adapt01 (B.Y p ε) X τ Fm cu _ _ _ i j z,
      fun t _ => uo_optics_affine (B.Y p ε) X τ Fm cu _ i j z (hcontact i j z).symm t,
      fun h0 h1 => absurd ⟨h0, h1⟩ hsmall, hunconf, hU₀_sub_ℓMax, hκ_U₀,
      uo_fundamental_opNorm_bounds (by positivity) hK_nonneg hUc h4_U₀ hU₀_sub_ℓMax hκ_U₀⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
