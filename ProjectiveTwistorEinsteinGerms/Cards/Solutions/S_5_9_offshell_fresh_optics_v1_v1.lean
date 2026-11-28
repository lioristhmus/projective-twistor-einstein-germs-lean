module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_fresh_optics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_launch_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_physical_jacobi_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an35_sky_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an46_hvel
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_5_9_offshell_fresh_optics_v1` (Block I-B Card B5b1)

`W`-free off-shell assembly of fresh stored optics (`IsLaunchFreshStoredOptics`) and central
hit-time storage (`CentralHitTimeStorage`) from B4b2 (`T_5_9_offshell_launch_core_v1`) and
B5a (`T_5_9_offshell_physical_jacobi_v1`):
1. Normalized tangent-sky graph (without requiring zero potential),
2. Off-shell `h7` ray equation via `T_4_2_sky_kodaira`, `T_6_2_an35_sky_hit`, `T_6_2_an32_time_clock`,
   and `T_6_2_an46_hvel`,
3. Landing hit root, `h9` hit contact, thin-convex ray confinement, and `AN17OpticsAnalyticFacts`,
4. `CentralHitTimeStorage` via hyperplane injectivity on `ModelSkyOverlap`,
5. Domain `r`-shrinking (`r := min r_orig (ρE / 100)`) preserving all B4b2 launch clauses.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields Amplitude Pointwise
open scoped Topology BigOperators Classical

/-! ### Part 1: Basic algebraic & `an17Optics` helpers -/

private theorem b5b_ite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem b5b_ite_neg {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem b5b_dite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a : p → α} {b : ¬p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem b5b_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign; split_ifs <;> norm_num

private theorem b5b_sign_sq (i : K5Chart) :
    generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
  unfold generationHilbertFrameSign; split_ifs <;> norm_num

private theorem b5b_withOptics_an17 (Yb : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) :
    an49WithOptics Yb (an17Optics Yb X τ Fm cu) = an17Optics Yb X τ Fm cu := by
  funext s; cases s <;> rfl

private theorem b5b_state_col (v : Fin 2 → ℂ) (h : v 0 ≠ 0) : p57Column (an17State v) = v := by
  funext q; fin_cases q <;> simp [p57Column, an17State, h]

private theorem b5b_frame_inv (s : P57State ℂ) :
    (p57Frame s)⁻¹ = !![(↑s.1⁻¹ : ℂ), 0; -s.2, (s.1 : ℂ)] := by
  apply Matrix.inv_eq_left_inv
  ext a b; fin_cases a <;> fin_cases b <;> simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem b5b_adapt01 (s t : P57State ℂ) (c : ℂˣ) (F : P57Matrix ℂ) :
    ((p57Frame t)⁻¹ * (!![1, 0; 0, (c : ℂ)] * F) * p57Frame s) 0 1 =
      generationAffineDisplacement F s.1 t.1 := by
  rw [b5b_frame_inv]
  have key : ((!![(↑t.1⁻¹ : ℂ), 0; -t.2, (t.1 : ℂ)] * (!![1, 0; 0, (c : ℂ)] * F) *
      p57Frame s) 0 1) = (t.1 : ℂ)⁻¹ * F 0 1 * (s.1 : ℂ)⁻¹ := by
    simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [key, generationAffineDisplacement]; ring

private theorem b5b_freshOptics_of_facts {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {X : K5Chart → P9Pt → ℂ → MPt}
    {τ : K5Chart → K5Chart → P9Pt → ℂ} {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {S : RayTuple K5Chart} {g : MetricField}
    (h : AN17OpticsAnalyticFacts P D Y X τ Fm cu S g) :
    IsLaunchFreshStoredOptics P D (an17Optics Y X τ Fm cu) S g := by
  obtain ⟨U₀, O, φ, α, c, Q, t₁, t₂, t₃, t₄, t₅⟩ := S
  unfold IsLaunchFreshStoredOptics
  intro i j z hz
  obtain ⟨A, B, w, e, f, U, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, hφ, hσi, hσj, h16⟩ :=
    h i j z hz
  have hst : storedOptical (an17Optics Y X τ Fm cu) i j false = an17OpticalMatrix τ Fm cu i j :=
    funext fun _ => Matrix.ext fun _ _ => rfl
  have c11 : p57Column (an17State (an17Jet Y X i z)) = opticalCauchyJet (Y (.density false) ∘ X i z) 0 :=
    b5b_state_col _ hσi
  have c13 : p57Column (an17State (an17Jet Y X j (φ i j z))) =
      fun q => an17Optics Y X τ Fm cu (.cauchy j q) (φ i j z) :=
    b5b_state_col _ hσj
  refine ⟨A, B, X i z, w, e, f, U, G, Fm i j z, cu i j z,
    fun z => an17State (an17Jet Y X i z), fun z => an17State (an17Jet Y X j z),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, Matrix.ext fun _ _ => rfl, c11, c11, c13, ?_, ?_, h16⟩
  · rw [p57Adapt, hst]
    exact b5b_adapt01 _ _ (cu i j z) (Fm i j z (τ i j z))
  · intro t _
    have hA : p57Adapt (φ i j) (fun w => an17State (an17Jet Y X j w))
        (fun w => an17State (an17Jet Y X i w))
        (storedOptical (an17Optics Y X τ Fm cu) i j false) z =
        p57Adapt (storedPoint Y i j) (fun w => an17State (an17Jet Y X j w))
          (fun w => an17State (an17Jet Y X i w)) (an17OpticalMatrix τ Fm cu i j) z := by
      rw [hst]; unfold p57Adapt; rw [hφ]
    have hP : ∀ (c' : P9Pt → ℂˣ) (b : P9Pt → ℂ),
        p57AffineMap (φ i j) c' b (z, t) = p57AffineMap (storedPoint Y i j) c' b (z, t) := by
      intro c' b; show (φ i j z, _) = (storedPoint Y i j z, _); rw [hφ]
    dsimp only
    rw [hA, hP]
    refine ⟨fun q => ?_, ?_⟩
    · dsimp only [an17Optics, an17AffineValue]; split
      · rfl
      · exact absurd q.isLt ‹_›
    · dsimp only [an17Optics, an17AffineValue]; split
      · exfalso; exact absurd ‹_› (by decide)
      · rfl

/-! ### Part 2: Normalized tangent-sky graph (off-shell, no zero-potential assumption) -/

private def b5bSkyDeriv {ι : Type} (φ : ι → ι → P9Pt → P9Pt)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (j : ι) (a b : Bool)
    (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (u : ℂ) : (ℂ × ℂ) →L[ℂ] P9Pt :=
  fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') j) (w u)

private def b5bSkyRead {ι : Type} (φ₀ : ι → ι → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (j : ι) (a b : Bool) (x : MPt) :
    ℂ × ℂ → P9Pt :=
  fun w' => atlasCoord φ₀ (Q₀ x a b w') j

private def b5bPhysSky (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (x : MPt) (a b : Bool) (u : ℂ × ℂ) : K5Chart × P9Pt :=
  Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)

private theorem b5b_graph_linIndep (α : P9Pt → (P9Pt →L[ℂ] ℂ))
    (zc : P9Pt) (e f : Fin 2 → P9Pt) (μ : ℂ) (hμ : μ ≠ 0)
    (hsymp : ∀ k l, formDeriv α zc (e k) (e l) = 0 ∧ formDeriv α zc (f k) (f l) = 0 ∧
      formDeriv α zc (e k) (f l) = if k = l then μ else 0)
    (S : Fin 2 → Fin 2 → ℂ) :
    LinearIndependent ℂ (fun k => e k + ∑ l, S k l • f l) := by
  let Λ : Fin 2 → P9Pt →L[ℂ] ℂ := fun l => (fderiv ℂ α zc).flip (f l) - fderiv ℂ α zc (f l)
  have hΛ : ∀ l v, Λ l v = formDeriv α zc v (f l) := fun _ _ => by simp [Λ, formDeriv]
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h := congrArg (Λ l) hc
  rw [map_zero] at h
  have key : Λ l (∑ k, c k • (e k + ∑ m, S k m • f m)) = c l * μ := by
    fin_cases l <;>
    · simp only [Fin.sum_univ_two, map_add, map_smul]
      simp [hΛ, fun k m => (hsymp k m).2.2, fun k m => (hsymp k m).2.1]
  rw [key] at h
  exact (mul_eq_zero.mp h).resolve_right hμ

private theorem b5b_tsg_transport {ι κ : Type}
    (O₀ : κ → κ → Set P9Pt) (φ₀ : κ → κ → P9Pt → P9Pt) (α₀ : κ → P9Pt → (P9Pt →L[ℂ] ℂ))
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → κ × P9Pt) (j₀ : κ) (zc₀ : P9Pt)
    (a₀ b₀ : Bool) (x₀ : ℂ → MPt) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt)
    (O : ι → ι → Set P9Pt) (φ : ι → ι → P9Pt → P9Pt) (α : ι → P9Pt → (P9Pt →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (j : ι) (zc : P9Pt)
    (a b : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (D : Set ℂ) (S : ℂ → Fin 2 → Fin 2 → ℂ)
    (A : P9Pt →L[ℂ] P9Pt) (N Ninv : ℂ × ℂ → ℂ × ℂ) (hN : ∀ t, N (Ninv t) = t)
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ j₀ zc₀ a₀ b₀ x₀ w₀ e₀ f₀ D S)
    (hframe : ∀ k, α j zc (A (e₀ k)) = 0 ∧ α j zc (A (f₀ k)) = 0)
    (hsymp : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k l, formDeriv (α j) zc (A (e₀ k)) (A (e₀ l)) = 0 ∧
      formDeriv (α j) zc (A (f₀ k)) (A (f₀ l)) = 0 ∧
      formDeriv (α j) zc (A (e₀ k)) (A (f₀ l)) = if k = l then μ else 0)
    (hx : DifferentiableOn ℂ x D) (hw : DifferentiableOn ℂ w D)
    (hpt : ∀ u ∈ D, AtlasInChart O (Q (x u) a b (w u)) j ∧ atlasCoord φ (Q (x u) a b (w u)) j = zc)
    (hD : ∀ u ∈ D, ∀ t, b5bSkyDeriv φ Q j a b x w u t =
      A (b5bSkyDeriv φ₀ Q₀ j₀ a₀ b₀ x₀ w₀ u (N t))) :
    IsTangentSkyGraph O φ α Q j zc a b x w (fun k => A (e₀ k)) (fun k => A (f₀ k)) D S := by
  obtain ⟨-, -, hDo, -, -, hS, hpu⟩ := hphys
  refine ⟨hframe, hsymp, hDo, hx, hw, hS, fun u hu => ?_⟩
  obtain ⟨-, -, hsym, hreg, h7, h8⟩ := hpu u hu
  refine ⟨(hpt u hu).1, (hpt u hu).2, hsym, hreg, ?_, ?_⟩
  · intro k
    obtain ⟨t, ht⟩ := h7 k
    refine ⟨Ninv t, ?_⟩
    have ht' : b5bSkyDeriv φ₀ Q₀ j₀ a₀ b₀ x₀ w₀ u t = e₀ k + ∑ l, S u k l • f₀ l := ht
    show b5bSkyDeriv φ Q j a b x w u (Ninv t) = _
    rw [hD u hu, hN, ht', map_add, map_sum]; simp only [map_smul]
  · intro t
    obtain ⟨c, hc⟩ := h8 (N t)
    refine ⟨c, ?_⟩
    have hc' : b5bSkyDeriv φ₀ Q₀ j₀ a₀ b₀ x₀ w₀ u (N t) = ∑ k, c k • (e₀ k + ∑ l, S u k l • f₀ l) := hc
    show b5bSkyDeriv φ Q j a b x w u t = _
    rw [hD u hu, hc']; simp only [map_sum, map_smul, map_add]

private theorem b5b_tsg_reparam {ι : Type} (O : ι → ι → Set P9Pt) (φ : ι → ι → P9Pt → P9Pt)
    (α : ι → P9Pt → (P9Pt →L[ℂ] ℂ)) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt)
    (j : ι) (zc : P9Pt) (a b : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt)
    (D : Set ℂ) (S : ℂ → Fin 2 → Fin 2 → ℂ)
    (h : IsTangentSkyGraph O φ α Q j zc a b x w e f D S)
    (time : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hmap : Set.MapsTo time U D)
    (hdiff : DifferentiableOn ℂ time U) (hne : ∀ u ∈ U, deriv time u ≠ 0) :
    IsTangentSkyGraph O φ α Q j zc a b (x ∘ time) (w ∘ time) e f U (S ∘ time) := by
  obtain ⟨h1, h2, hD, hx, hw, hS, hp⟩ := h
  have hdt : ∀ u ∈ U, DifferentiableAt ℂ time u := fun u hu => hdiff.differentiableAt (hU.mem_nhds hu)
  refine ⟨h1, h2, hU, hx.comp hdiff hmap, hw.comp hdiff hmap, hS.comp hdiff hmap, fun u hu => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp (time u) (hmap hu)
  have hSd : DifferentiableAt ℂ S (time u) := hS.differentiableAt (hD.mem_nhds (hmap hu))
  have hm : matDeriv 1 (S ∘ time) u = deriv time u • matDeriv 1 S (time u) := by
    simp only [matDeriv, iteratedDeriv_one]; rw [deriv.scomp u hSd (hdt u hu)]; rfl
  refine ⟨p1, p2, p3, ?_, p5, p6⟩
  rw [hm, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (hne u hu)) p4

private theorem b5b_moser_inverse (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (M M' : P9Pt → P9Pt) (z : P9Pt)
    {sgn μ : ℂ} (hμ : μ ≠ 0) (hleft : ∀ᶠ y in 𝓝 z, M' (M y) = y)
    (hM : DifferentiableAt ℂ M z) (hM' : DifferentiableAt ℂ M' (M z))
    (hid : ∀ v, sgn * α (M z) (fderiv ℂ M z v) = μ * k5AlphaCLM z v) (ξ : P9Pt) :
    k5AlphaCLM (M' (M z)) (fderiv ℂ M' (M z) ξ) = sgn / μ * α (M z) ξ := by
  have hB : (fderiv ℂ M' (M z)).comp (fderiv ℂ M z) = ContinuousLinearMap.id ℂ P9Pt := by
    have h1 := HasFDerivAt.comp (g := M') (f := M) z hM'.hasFDerivAt hM.hasFDerivAt
    exact h1.unique ((hasFDerivAt_id z).congr_of_eventuallyEq hleft)
  have hlin : (fderiv ℂ M' (M z)).toLinearMap ∘ₗ (fderiv ℂ M z).toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => by simpa using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) hB
  have hξ : fderiv ℂ M z (fderiv ℂ M' (M z) ξ) = ξ := by
    simpa using LinearMap.congr_fun ((LinearMap.comp_eq_id_comm ℂ P9Pt).mp hlin) ξ
  have h := hid (fderiv ℂ M' (M z) ξ)
  rw [hξ] at h
  rw [hleft.self_of_nhds, div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ hμ]

private theorem b5b_k5Alpha_diff (z : P9Pt) : DifferentiableAt ℂ k5AlphaCLM z := by
  have h : k5AlphaCLM = fun x : P9Pt => (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) +
      x 2 • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
      x 3 • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) := rfl
  rw [h]; fun_prop

private theorem b5b_formDeriv_pullback (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (Mi : P9Pt → P9Pt) (y : P9Pt)
    (hα : DifferentiableAt ℂ α (Mi y)) (hMi : AnalyticAt ℂ Mi y) (v w : P9Pt) :
    formDeriv (fun y' => (α (Mi y')).comp (fderiv ℂ Mi y')) y v w =
      formDeriv α (Mi y) (fderiv ℂ Mi y v) (fderiv ℂ Mi y w) := by
  have hsym : IsSymmSndFDerivAt ℂ Mi y := (hMi.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top
  have hc : HasFDerivAt (fun y' => α (Mi y')) ((fderiv ℂ α (Mi y)).comp (fderiv ℂ Mi y)) y :=
    HasFDerivAt.comp (g := α) (f := Mi) y hα.hasFDerivAt hMi.differentiableAt.hasFDerivAt
  have hβ := hc.clm_comp hMi.fderiv.differentiableAt.hasFDerivAt
  have key : ∀ v' w' : P9Pt, fderiv ℂ (fun y' => (α (Mi y')).comp (fderiv ℂ Mi y')) y v' w' =
      α (Mi y) (fderiv ℂ (fderiv ℂ Mi) y v' w') +
        fderiv ℂ α (Mi y) (fderiv ℂ Mi y v') (fderiv ℂ Mi y w') := fun v' w' => by
    rw [hβ.fderiv]; rfl
  unfold formDeriv; rw [key, key, hsym w v]; ring

private theorem b5b_formDeriv_smul (h : P9Pt → ℂ) (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (y : P9Pt)
    (hh : DifferentiableAt ℂ h y) (hα : DifferentiableAt ℂ α y) (v w : P9Pt) :
    formDeriv (fun y' => h y' • α y') y v w =
      fderiv ℂ h y v * α y w - fderiv ℂ h y w * α y v + h y * formDeriv α y v w := by
  have hs : HasFDerivAt (fun y' => h y' • α y')
      (h y • fderiv ℂ α y + (fderiv ℂ h y).smulRight (α y)) y :=
    hh.hasFDerivAt.smul hα.hasFDerivAt
  have key : ∀ v' w' : P9Pt, fderiv ℂ (fun y' => h y' • α y') y v' w' =
      h y * fderiv ℂ α y v' w' + fderiv ℂ h y v' * α y w' := fun v' w' => by
    rw [hs.fderiv]; rfl
  unfold formDeriv; rw [key, key]; ring

private theorem b5b_pullback_frame (α₀ α : P9Pt → (P9Pt →L[ℂ] ℂ)) (Mi : P9Pt → P9Pt)
    (h : P9Pt → ℂ) (zc₀ : P9Pt) (hα : DifferentiableAt ℂ α (Mi zc₀)) (hMi : AnalyticAt ℂ Mi zc₀)
    (hh : DifferentiableAt ℂ h zc₀) (hα₀ : DifferentiableAt ℂ α₀ zc₀) (hh0 : h zc₀ ≠ 0)
    (hnear : ∀ᶠ y in 𝓝 zc₀, (α (Mi y)).comp (fderiv ℂ Mi y) = h y • α₀ y)
    (e₀ f₀ : Fin 2 → P9Pt)
    (hframe₀ : ∀ k, α₀ zc₀ (e₀ k) = 0 ∧ α₀ zc₀ (f₀ k) = 0)
    (hsymp₀ : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k l, formDeriv α₀ zc₀ (e₀ k) (e₀ l) = 0 ∧
      formDeriv α₀ zc₀ (f₀ k) (f₀ l) = 0 ∧
      formDeriv α₀ zc₀ (e₀ k) (f₀ l) = if k = l then μ else 0) :
    (∀ k, α (Mi zc₀) (fderiv ℂ Mi zc₀ (e₀ k)) = 0 ∧ α (Mi zc₀) (fderiv ℂ Mi zc₀ (f₀ k)) = 0) ∧
    (∃ μ : ℂ, μ ≠ 0 ∧ ∀ k l,
      formDeriv α (Mi zc₀) (fderiv ℂ Mi zc₀ (e₀ k)) (fderiv ℂ Mi zc₀ (e₀ l)) = 0 ∧
      formDeriv α (Mi zc₀) (fderiv ℂ Mi zc₀ (f₀ k)) (fderiv ℂ Mi zc₀ (f₀ l)) = 0 ∧
      formDeriv α (Mi zc₀) (fderiv ℂ Mi zc₀ (e₀ k)) (fderiv ℂ Mi zc₀ (f₀ l)) =
        if k = l then μ else 0) := by
  have hval : ∀ v, α (Mi zc₀) (fderiv ℂ Mi zc₀ v) = h zc₀ * α₀ zc₀ v := fun v => by
    simpa using congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) hnear.self_of_nhds
  have hfd : fderiv ℂ (fun y => (α (Mi y)).comp (fderiv ℂ Mi y)) zc₀ =
      fderiv ℂ (fun y => h y • α₀ y) zc₀ := Filter.EventuallyEq.fderiv_eq hnear
  have hgen : ∀ v w, α₀ zc₀ v = 0 → α₀ zc₀ w = 0 →
      formDeriv α (Mi zc₀) (fderiv ℂ Mi zc₀ v) (fderiv ℂ Mi zc₀ w) = h zc₀ * formDeriv α₀ zc₀ v w := by
    intro v w hv hw
    rw [← b5b_formDeriv_pullback α Mi zc₀ hα hMi v w]
    have e1 : formDeriv (fun y' => (α (Mi y')).comp (fderiv ℂ Mi y')) zc₀ v w =
        formDeriv (fun y' => h y' • α₀ y') zc₀ v w := by unfold formDeriv; rw [hfd]
    rw [e1, b5b_formDeriv_smul h α₀ zc₀ hh hα₀ v w, hv, hw]; ring
  obtain ⟨μ, hμ, hs⟩ := hsymp₀
  refine ⟨fun k => ⟨by rw [hval, (hframe₀ k).1, mul_zero], by rw [hval, (hframe₀ k).2, mul_zero]⟩,
    h zc₀ * μ, mul_ne_zero hh0 hμ, fun k l => ⟨?_, ?_, ?_⟩⟩
  · rw [hgen _ _ (hframe₀ k).1 (hframe₀ l).1, (hs k l).1, mul_zero]
  · rw [hgen _ _ (hframe₀ k).2 (hframe₀ l).2, (hs k l).2.1, mul_zero]
  · rw [hgen _ _ (hframe₀ k).1 (hframe₀ l).2, (hs k l).2.2, mul_ite, mul_zero]

private theorem b5b_analyticLocalRightOfLeft {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (F J : E → E) (a : E)
    (af : AnalyticAt ℂ F a) (aj : AnalyticAt ℂ J (F a))
    (left : ∀ᶠ x in 𝓝 a, J (F x) = x) : ∀ᶠ y in 𝓝 (F a), F (J y) = y := by
  have d := aj.differentiableAt.hasFDerivAt.comp a af.differentiableAt.hasFDerivAt
  have e := (d.congr_of_eventuallyEq (left.mono fun x hx => hx.symm)).unique (hasFDerivAt_id a)
  have inj : Function.Injective (fderiv ℂ F a) := fun x y eq => by
    have l (v : E) : fderiv ℂ J (F a) (fderiv ℂ F a v) = v := congrArg (fun L : E →L[ℂ] E => L v) e
    exact (l x).symm.trans ((congrArg (fderiv ℂ J (F a)) eq).trans (l y))
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ F a).toLinearMap) rfl).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ F a)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have strict : HasStrictFDerivAt F (L : E →L[ℂ] E) a := af.hasStrictFDerivAt
  rw [← strict.map_nhds_eq_of_equiv]
  exact left.mono fun x hx => congrArg F hx

private theorem b5b_moser_local {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P α D Y) (j : K5Chart) {z : P9Pt} (hz : z ∈ D.chart j)
    (hopen : IsOpen (D.chart j))
    (hMfA : AnalyticAt ℂ (storedMoser Y j false) z)
    (hMiA : AnalyticAt ℂ (storedMoser Y j true) (storedMoser Y j false z)) :
    storedMoser Y j true (storedMoser Y j false z) = z ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z), storedMoser Y j true y ∈ D.chart j) ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z), storedMoser Y j false (storedMoser Y j true y) = y) ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z),
      DifferentiableAt ℂ (storedMoser Y j false) (storedMoser Y j true y)) ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z), DifferentiableAt ℂ (storedMoser Y j true) y) := by
  obtain ⟨_, _, hPj⟩ := hP
  have hleft : ∀ᶠ x in 𝓝 z, storedMoser Y j true (storedMoser Y j false x) = x :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) fun x hx => (hPj j x hx).2.2.1
  have hzz : storedMoser Y j true (storedMoser Y j false z) = z := hleft.self_of_nhds
  have hcont : Tendsto (storedMoser Y j true) (𝓝 (storedMoser Y j false z)) (𝓝 z) := by
    have h := hMiA.continuousAt.tendsto; rwa [hzz] at h
  refine ⟨hzz, hcont.eventually_mem (hopen.mem_nhds hz),
    b5b_analyticLocalRightOfLeft _ _ z hMfA hMiA hleft,
    (hcont.eventually hMfA.eventually_analyticAt).mono fun _ hy => hy.differentiableAt,
    hMiA.eventually_analyticAt.mono fun _ hy => hy.differentiableAt⟩

private theorem b5b_pulledSkyRep_spec {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (x : MPt) (a b : Bool) (u : ℂ × ℂ)
    (hex : ∃ k, (b5bPhysSky Y Q₀ x a b u).2 ∈ O₀ (b5bPhysSky Y Q₀ x a b u).1 k ∧
      φ₀ (b5bPhysSky Y Q₀ x a b u).1 k (b5bPhysSky Y Q₀ x a b u).2 ∈
        storedMoser Y k false '' V k) :
    ∃ k p, p ∈ storedMoser Y k false '' V k ∧
      an49PulledSkyRep Y V O₀ φ₀ Q₀ x a b u = (k, storedMoser Y k true p) ∧
      ((k = (b5bPhysSky Y Q₀ x a b u).1 ∧ p = (b5bPhysSky Y Q₀ x a b u).2) ∨
        ((b5bPhysSky Y Q₀ x a b u).2 ∈ O₀ (b5bPhysSky Y Q₀ x a b u).1 k ∧
          p = φ₀ (b5bPhysSky Y Q₀ x a b u).1 k (b5bPhysSky Y Q₀ x a b u).2)) := by
  by_cases h1 : (b5bPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 false '' V (b5bPhysSky Y Q₀ x a b u).1
  · exact ⟨_, _, h1, b5b_ite_pos h1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨hex.choose, _, hex.choose_spec.2,
      (b5b_ite_neg h1).trans (b5b_dite_pos hex), Or.inr ⟨hex.choose_spec.1, rfl⟩⟩

private theorem b5b_rep_read {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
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
  have hMi : storedMoser Y k true p = v := by rw [← hMv]; exact left k v hv
  have hback : storedMoser Y k false (storedMoser Y k true p) = p := by rw [hMi, hMv]
  have hkj : p ∈ O₀ k j ∧ φ₀ k j p = φ₀ s1 j s2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
    · exact ⟨hj, rfl⟩
    · have hmap := hatlas.2.2.2.2.1 s1 k hk
      have hinv := hatlas.2.2.2.2.2.1 s1 k s2 hk
      have hco := hatlas.2.2.2.2.2.2.1 k s1 j (φ₀ s1 k s2) hmap (by rw [hinv]; exact hj)
      rw [hinv] at hco; exact ⟨hco.1, hco.2.symm⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show storedMoser Y k true p ∈ V k; rw [hMi]; exact hv
  · show storedMoser Y k false (storedMoser Y k true p) ∈ O₀ k j; rw [hback]; exact hkj.1
  · show φ₀ k j (storedMoser Y k false (storedMoser Y k true p)) ∈ storedMoser Y j false '' V j
    rw [hback, hkj.2]; exact himg
  · show storedMoser Y j true (φ₀ k j (storedMoser Y k false (storedMoser Y k true p))) =
      storedMoser Y j true (φ₀ s1 j s2); rw [hback, hkj.2]

private theorem b5b_pulledSky_read {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    {x : MPt} {a b : Bool} {u : ℂ × ℂ} (j : K5Chart)
    (hin : x ∈ Metric.ball (0 : MPt) r → (b5bPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 false '' V (b5bPhysSky Y Q₀ x a b u).1)
    (hj : (b5bPhysSky Y Q₀ x a b u).2 ∈ O₀ (b5bPhysSky Y Q₀ x a b u).1 j)
    (himg : φ₀ (b5bPhysSky Y Q₀ x a b u).1 j (b5bPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y j false '' V j) :
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀)
        (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j ∧
      atlasCoord (launchConjugateTransition Y φ₀)
          (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j =
        storedMoser Y j true (φ₀ (b5bPhysSky Y Q₀ x a b u).1 j (b5bPhysSky Y Q₀ x a b u).2) := by
  by_cases hx : x ∈ Metric.ball (0 : MPt) r
  · have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u =
        ((b5bPhysSky Y Q₀ x a b u).1, storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 true
          (b5bPhysSky Y Q₀ x a b u).2) := b5b_ite_pos hx
    rw [e]; exact b5b_rep_read hatlas left _ _ _ j _ (hin hx) (Or.inl ⟨rfl, rfl⟩) hj himg
  · obtain ⟨k, p, hp, heq, hcase⟩ :=
      b5b_pulledSkyRep_spec (V := V) (O₀ := O₀) (φ₀ := φ₀) x a b u ⟨j, hj, himg⟩
    simp only [an49MixSky, hx, ↓reduceIte, heq]
    exact b5b_rep_read hatlas left _ _ k j p hp hcase hj himg

private theorem b5b_normalized_tsg_offshell {P : GenerationPresentation}
    {α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P α₀ D Y)
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt} {j : K5Chart} {z : P9Pt} {a b : Bool}
    {x₀ : ℂ → MPt} {w₀ : ℂ → ℂ × ℂ} {e₀ f₀ : Fin 2 → P9Pt} {Dp : Set ℂ}
    {M : ℂ → Fin 2 → Fin 2 → ℂ}
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ j (storedMoser Y j false z) (!a) (!b) x₀ w₀ e₀ f₀ Dp M)
    {time : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hmap : Set.MapsTo time U Dp)
    (hdiff : DifferentiableOn ℂ time U) (hne : ∀ u ∈ U, deriv time u ≠ 0)
    {x : ℂ → MPt} {w : ℂ → ℂ × ℂ}
    (hz : z ∈ D.chart j) (hopen : IsOpen (D.chart j))
    (hMfA : AnalyticAt ℂ (storedMoser Y j false) z)
    (hMiA : AnalyticAt ℂ (storedMoser Y j true) (storedMoser Y j false z))
    (hμd : DifferentiableAt ℂ (fun z' : P9Pt => Y (.moserMultiplier j false) z') z)
    (hα₀ : DifferentiableAt ℂ (α₀ j) (storedMoser Y j false z))
    (hx : DifferentiableOn ℂ x U) (hw : DifferentiableOn ℂ w U)
    (hev : ∀ u ∈ U, storedEval Y true (x u) = x₀ (time u))
    (hww : ∀ u ∈ U, w₀ (time u) = -w u)
    (hin : ∀ u ∈ U, x u ∈ Metric.ball (0 : MPt) D.pointRadius → ∀ w' : ℂ × ℂ,
      (Q₀ (x₀ (time u)) (!a) (!b) (-w')).2 ∈
        storedMoser Y (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1 false ''
          D.chart (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1)
    (hjin : ∀ u ∈ U, ∀ᶠ w' in 𝓝 (w u),
      (Q₀ (x₀ (time u)) (!a) (!b) (-w')).2 ∈ O₀ (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1 j) :
    IsTangentSkyGraph (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀)
      (fun _ z' => k5AlphaCLM z')
      (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀))
      j z a b x w
      (fun k => fderiv ℂ (storedMoser Y j true) (storedMoser Y j false z) (e₀ k))
      (fun k => fderiv ℂ (storedMoser Y j true) (storedMoser Y j false z) (f₀ k)) U
      (M ∘ time) := by
  obtain ⟨hzz, hchart, hright, hMf, hMi⟩ := b5b_moser_local hP j hz hopen hMfA hMiA
  obtain ⟨_, _, hPj⟩ := hP
  have left : ∀ k, ∀ v ∈ D.chart k, storedMoser Y k true (storedMoser Y k false v) = v :=
    fun k v hv => (hPj k v hv).2.2.1
  have hμ0 : Y (.moserMultiplier j false) (storedMoser Y j true (storedMoser Y j false z)) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (hPj j _ hchart.self_of_nhds).2.2.2.2.1
  have hnear : ∀ᶠ y in 𝓝 (storedMoser Y j false z),
      (k5AlphaCLM (storedMoser Y j true y)).comp (fderiv ℂ (storedMoser Y j true) y) =
        (generationHilbertFrameSign j / Y (.moserMultiplier j false) (storedMoser Y j true y)) •
          α₀ j y := by
    filter_upwards [hchart, hright, hMf, hMi] with y hch hr hmf hmi
    refine ContinuousLinearMap.ext fun ξ => ?_
    have hl : ∀ᶠ z' in 𝓝 (storedMoser Y j true y), storedMoser Y j true (storedMoser Y j false z') = z' :=
      Filter.eventually_of_mem (hopen.mem_nhds hch) fun z' hz' => left j z' hz'
    have hmi' : DifferentiableAt ℂ (storedMoser Y j true) (storedMoser Y j false (storedMoser Y j true y)) := by
      rw [hr]; exact hmi
    have key := b5b_moser_inverse (α₀ j) (storedMoser Y j false) (storedMoser Y j true)
      (storedMoser Y j true y) (left_ne_zero_of_mul_eq_one (hPj j _ hch).2.2.2.2.1)
      hl hmf hmi' (hPj j _ hch).2.2.2.1 ξ
    rw [hr] at key; simpa using key
  have hh : DifferentiableAt ℂ (fun y : P9Pt => generationHilbertFrameSign j /
      Y (.moserMultiplier j false) (storedMoser Y j true y)) (storedMoser Y j false z) := by
    have hμc : DifferentiableAt ℂ (fun y : P9Pt => Y (.moserMultiplier j false) (storedMoser Y j true y))
        (storedMoser Y j false z) :=
      DifferentiableAt.comp (g := fun z' : P9Pt => Y (.moserMultiplier j false) z')
        (f := storedMoser Y j true) (storedMoser Y j false z) (by rwa [hzz]) hMiA.differentiableAt
    simpa only [div_eq_mul_inv] using
      (differentiableAt_const (generationHilbertFrameSign j)).fun_mul (hμc.fun_inv hμ0)
  have hg : ∀ u ∈ U, DifferentiableAt ℂ (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (w₀ (time u)) := by
    intro u hu; by_contra hnd
    obtain ⟨μ, hμ, hsy⟩ := hphys.2.1
    obtain ⟨t, ht⟩ := (hphys.2.2.2.2.2.2 (time u) (hmap hu)).2.2.2.2.1 0
    have h0 : fderiv ℂ (fun w' => atlasCoord φ₀ (Q₀ (x₀ (time u)) (!a) (!b) w') j) (w₀ (time u)) = 0 :=
      fderiv_zero_of_not_differentiableAt hnd
    apply (b5b_graph_linIndep (α₀ j) _ e₀ f₀ μ hμ hsy (M (time u))).ne_zero 0
    show e₀ 0 + ∑ l, M (time u) 0 l • f₀ l = 0; rw [← ht, h0]; rfl
  have hval : ∀ u ∈ U, b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w u) = storedMoser Y j false z := by
    intro u hu; have h := (hphys.2.2.2.2.2.2 (time u) (hmap hu)).2.1; rwa [hww u hu] at h
  have hps : ∀ u ∈ U, ∀ w' : ℂ × ℂ, b5bPhysSky Y Q₀ (x u) a b w' = Q₀ (x₀ (time u)) (!a) (!b) (-w') := by
    intro u hu w'; show Q₀ (storedEval Y true (x u)) (!a) (!b) (-w'.1, -w'.2) = _; rw [hev u hu]; rfl
  have hread : ∀ u ∈ U, ∀ᶠ w' in 𝓝 (w u),
      AtlasInChart (launchConjugateOverlap Y D.chart O₀ φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
          (x u) a b w') j ∧
      atlasCoord (launchConjugateTransition Y φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
          (x u) a b w') j =
        storedMoser Y j true (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) := by
    intro u hu
    have hgu := hg u hu; rw [hww u hu] at hgu
    have hc : ContinuousAt (fun w' : ℂ × ℂ => b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) (w u) :=
      ContinuousAt.comp (g := b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)))
        (f := fun w' : ℂ × ℂ => -w') hgu.continuousAt continuous_neg.continuousAt
    have hnb : ∀ᶠ y in 𝓝 (storedMoser Y j false z), y ∈ storedMoser Y j false '' D.chart j := by
      filter_upwards [hchart, hright] with y h1 h2 using ⟨_, h1, h2⟩
    rw [← hval u hu] at hnb
    filter_upwards [hjin u hu, hc.eventually hnb] with w' hj hi
    unfold b5bSkyRead at hi; rw [← hps u hu w'] at hj hi
    have hin' : x u ∈ Metric.ball (0 : MPt) D.pointRadius →
        (b5bPhysSky Y Q₀ (x u) a b w').2 ∈ storedMoser Y (b5bPhysSky Y Q₀ (x u) a b w').1 false ''
          D.chart (b5bPhysSky Y Q₀ (x u) a b w').1 := fun hb => by rw [hps u hu w']; exact hin u hu hb w'
    have h := b5b_pulledSky_read (r := D.pointRadius) hatlas left j hin' hj hi
    show _ ∧ _ = storedMoser Y j true (φ₀ (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1 j _); rw [← hps u hu w']; exact h
  obtain ⟨hfr, hsy⟩ := b5b_pullback_frame (α₀ j) k5AlphaCLM (storedMoser Y j true)
    (fun y : P9Pt => generationHilbertFrameSign j / Y (.moserMultiplier j false) (storedMoser Y j true y))
    (storedMoser Y j false z) (b5b_k5Alpha_diff _) hMiA hh hα₀
    (div_ne_zero (b5b_sign_ne j) hμ0) hnear e₀ f₀ hphys.1 hphys.2.1
  have htsg := b5b_tsg_transport O₀ φ₀ α₀ Q₀ j (storedMoser Y j false z) (!a) (!b)
    (x₀ ∘ time) (w₀ ∘ time) e₀ f₀ (launchConjugateOverlap Y D.chart O₀ φ₀)
    (launchConjugateTransition Y φ₀) (fun _ z' => k5AlphaCLM z')
    (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀))
    j (storedMoser Y j true (storedMoser Y j false z)) a b x w U (M ∘ time)
    (fderiv ℂ (storedMoser Y j true) (storedMoser Y j false z)) (fun t => -t) (fun t => -t) neg_neg
    (b5b_tsg_reparam O₀ φ₀ α₀ Q₀ j _ (!a) (!b) x₀ w₀ e₀ f₀ Dp M hphys time U hU hmap hdiff hne)
    hfr hsy hx hw
    (fun u hu => let ⟨h1, h2⟩ := (hread u hu).self_of_nhds; ⟨h1, by rw [h2, hval u hu]⟩)
    (fun u hu t => by
      have hQ : (fun w' => atlasCoord (launchConjugateTransition Y φ₀)
          (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
            (x u) a b w') j) =ᶠ[𝓝 (w u)]
          fun w' => storedMoser Y j true (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) :=
        (hread u hu).mono fun _ h => h.2
      have hg' : HasFDerivAt (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)))
          (fderiv ℂ (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (-w u)) (-w u) := by
        rw [← hww u hu]; exact (hg u hu).hasFDerivAt
      have hMi' : HasFDerivAt (storedMoser Y j true) (fderiv ℂ (storedMoser Y j true) (storedMoser Y j false z))
          (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w u)) := by
        rw [hval u hu]; exact hMiA.differentiableAt.hasFDerivAt
      have hcomp := HasFDerivAt.comp (g := storedMoser Y j true)
        (f := fun w' : ℂ × ℂ => b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) (w u) hMi'
        (HasFDerivAt.comp (g := b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)))
          (f := fun w' : ℂ × ℂ => -w') (w u) hg' (hasFDerivAt_id (w u)).neg)
      have h1 : b5bSkyDeriv (launchConjugateTransition Y φ₀)
          (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀))
          j a b x w u = fderiv ℂ (fun w' => storedMoser Y j true
            (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w'))) (w u) := hQ.fderiv_eq
      have h2 : b5bSkyDeriv φ₀ Q₀ j (!a) (!b) (x₀ ∘ time) (w₀ ∘ time) u =
          fderiv ℂ (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (-w u) := by rw [← hww u hu]; rfl
      rw [h1, show (fun w' => storedMoser Y j true (b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w'))) =
          storedMoser Y j true ∘ fun w' => b5bSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w') from rfl,
        hcomp.fderiv, h2]; rfl)
  rwa [hzz] at htsg

/-! ### Part 3: Off-shell `h7` ray equation and `h9` hit contact -/

private theorem b5b_hin_of_pushed {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ D.chart k, storedMoser Y k true (storedMoser Y k false v) = v)
    (hpush : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      let old := b5bPhysSky Y Q₀ x a b u
      ∃ j, ∃ z ∈ D.chart j, AtlasInChart O₀ old j ∧ atlasCoord φ₀ old j = storedMoser Y j false z ∧
        AtlasSame (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀)
          (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀) x a b u)
          (j, z)) :
    ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      (b5bPhysSky Y Q₀ x a b u).2 ∈
        storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 false '' D.chart (b5bPhysSky Y Q₀ x a b u).1 := by
  intro x hx a b u
  obtain ⟨j, z, _, hold, hco, hsame⟩ := hpush x hx a b u
  have he : an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀) x a b u =
      ((b5bPhysSky Y Q₀ x a b u).1, storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 true
        (b5bPhysSky Y Q₀ x a b u).2) := b5b_ite_pos hx
  rw [he] at hsame
  obtain ⟨⟨hv, hMv, z'', hz'', hz''eq⟩, h2⟩ := hsame
  have hzz : z'' = z := by unfold launchConjugateTransition at h2; rw [← hz''eq, left j z'' hz''] at h2; exact h2
  have hφ : φ₀ (b5bPhysSky Y Q₀ x a b u).1 j
      (storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 false
        (storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 true (b5bPhysSky Y Q₀ x a b u).2)) =
      φ₀ (b5bPhysSky Y Q₀ x a b u).1 j (b5bPhysSky Y Q₀ x a b u).2 := by
    rw [← hz''eq, hzz]; exact hco.symm
  have hback := congrArg (φ₀ j (b5bPhysSky Y Q₀ x a b u).1) hφ
  rw [hatlas.2.2.2.2.2.1 _ j _ hMv, hatlas.2.2.2.2.2.1 _ j _ hold] at hback
  exact ⟨_, hv, hback⟩

private theorem b5b_p1Normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal; split
  · assumption
  · rename_i h; show ‖ζ⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem b5b_skyRead_diffAt (sbr : T_4_2_sky_branch) (hSkyHit : T_6_2_an35_sky_hit)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {r Tm : ℝ} (hr0 : 0 < r) (hr : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T)
    {ι : Type} (e : ι ≃ Bool × Bool) {U₀ : ι → Set P9Pt} {O₀ : ι → ι → Set P9Pt}
    {φ₀ : ι → ι → P9Pt → P9Pt} (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (hO : ∀ k l, O₀ k l = hitOverlap F γ Tm r (e k) (e l)) (j : ι) (A B : Bool)
    (he : e j = (A, B)) {y : MPt} (hy : ‖y‖ < r / 5) {z : ℂ × ℂ} (hz1 : ‖z.1‖ < 5 / 4)
    (hz2 : ‖z.2‖ < 5 / 4) :
    DifferentiableAt ℂ (fun y' : MPt => atlasCoord φ₀ (skyFamily F γ Tm r e y' A B z) j) y := by
  have hζ1 : ‖(skyCoord A B z).1‖ < 5 / 4 := lt_of_le_of_lt (b5b_p1Normal_le A z.1) (by norm_num)
  have hζ2 : ‖(skyCoord A B z).2‖ < 5 / 4 := lt_of_le_of_lt (b5b_p1Normal_le B z.2) (by norm_num)
  obtain ⟨-, hdiff⟩ := sbr g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm
  have hS : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hc1 := (hdiff (skyChart A B z) (y, skyCoord A B z) ⟨hy, hζ1, hζ2⟩).differentiableAt
    (hS.mem_nhds ⟨hy, hζ1, hζ2⟩)
  have hc4 : DifferentiableAt ℂ
      (fun y' : Point => (skyBranch F γ Tm r y' (skyChart A B z) (skyCoord A B z)).1) y :=
    (DifferentiableAt.comp
      (g := fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 (skyChart A B z) q.2)
      (f := fun y' : Point => (y', skyCoord A B z)) y hc1 (hasFDerivAt_prodMk_left y _).differentiableAt).fst
  have hin := hSkyHit.2.1 hflow hr0 hr h3 hTm e hO j A B he hy hz1 hz2
  have hφ := (hatlas.2.2.2.1 (e.symm (skyChart A B z)) j).differentiableAt
    ((hatlas.2.1 (e.symm (skyChart A B z)) j).1.mem_nhds hin)
  exact DifferentiableAt.comp (g := φ₀ (e.symm (skyChart A B z)) j)
    (f := fun y' : Point => (skyBranch F γ Tm r y' (skyChart A B z) (skyCoord A B z)).1) y hφ hc4

private theorem b5b_pullbackPair (χ : Point → Point) (g : MetricField) (x u v : Point) :
    metricPair (ActualNonlinearMetricPullback.pullback χ g x) u v =
      metricPair (g (χ x)) (fderiv ℂ χ x u) (fderiv ℂ χ x v) := by
  unfold metricPair ActualNonlinearMetricPullback.pullback
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]

private theorem b5b_rayEquation_offshell (sbr : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (hSkyKod : T_4_2_sky_kodaira) (hSkyHit : T_6_2_an35_sky_hit)
    (hTimeClock : T_6_2_an32_time_clock) (hVel : T_6_2_an46_hvel)
    {P : GenerationPresentation} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R_hit T_hit ρX δ₁ R₁ ρE : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (htrans : IsHitTransition F γ T_hit R_hit P.physicalChart
      (hitTransition F γ T_hit R_hit P.physicalChart))
    (hatlas : IsHoloAtlas 5 (fun i => canonChart R_hit (P.physicalChart i))
      (fun i j => hitOverlap F γ T_hit R_hit (P.physicalChart i) (P.physicalChart j))
      (hitTransition F γ T_hit R_hit P.physicalChart))
    {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P (hilbertForm g F P.physicalChart) D Y)
    (hopen : ∀ l, IsOpen (D.chart l))
    (hin : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      (b5bPhysSky Y (skyFamily F γ T_hit R_hit P.physicalChart) x a b u).2 ∈
        storedMoser Y (b5bPhysSky Y (skyFamily F γ T_hit R_hit P.physicalChart) x a b u).1 false ''
          D.chart (b5bPhysSky Y (skyFamily F γ T_hit R_hit P.physicalChart) x a b u).1)
    (hEvA : ∀ y ∈ ball (0 : MPt) ρE, DifferentiableAt ℂ (storedEval Y false) y ∧
      DifferentiableAt ℂ (storedEval Y true) (storedEval Y false y) ∧
      storedEval Y true (storedEval Y false y) = y)
    (hσne : ∀ x, Y (.density false) x ≠ 0)
    (hV : ∀ l, ∀ y ∈ D.chart l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hδ : 0 < δ₁) (h4 : 4 * δ₁ ≤ ρX) (hδR : δ₁ ≤ R_hit) (hR₁ : R₁ ≤ 65 / 64)
    (h18 : 18 * δ₁ < R_hit / 5) (h18E : 18 * δ₁ ≤ ρE) (h5076 : 5076 * δ₁ ≤ T_hit)
    {i j : K5Chart} {z : P9Pt}
    (hz : z ∈ launchConjugateOverlap Y D.chart
      (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
      (hitTransition F γ T_hit R_hit P.physicalChart) i j)
    (hMfA : AnalyticAt ℂ (storedMoser Y i false) z)
    (hMiA : AnalyticAt ℂ (storedMoser Y i true) (storedMoser Y i false z))
    (hdens : ∀ s ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s' => Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart F γ Y i z s'))) s ∧
      ‖Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart F γ Y i z s)) ^ 2 - 1‖ ≤ 1 / 2)
    {A Bb : Bool} {w₀ : ℂ → ℂ × ℂ} {e₀ f₀ : Fin 2 → P9Pt} {M : ℂ → Fin 2 → Fin 2 → ℂ}
    (he : P.physicalChart i = (!A, !Bb))
    (hphys : IsTangentSkyGraph
      (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
      (hitTransition F γ T_hit R_hit P.physicalChart) (hilbertForm g F P.physicalChart)
      (skyFamily F γ T_hit R_hit P.physicalChart) i (storedMoser Y i false z) (!A) (!Bb)
      (an20PhysRay P.physicalChart F γ Y i z) w₀ e₀ f₀ (ball (0 : ℂ) (4 * δ₁)) M)
    (hlab : ∀ s ∈ ball (0 : ℂ) (4 * δ₁), ‖(w₀ s).1‖ < 5 / 4 ∧ ‖(w₀ s).2‖ < 5 / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit Y i z‖ * δ₁)) (v : MPt) :
    let O₀ := fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m)
    let φ₀ := hitTransition F γ T_hit R_hit P.physicalChart
    let Q₀ := skyFamily F γ T_hit R_hit P.physicalChart
    let τ := an32Time (fun s => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart F γ Y i z s))) ρX (an20ChartUnit Y i z) t
    metricPair (generationAuxMetric Y g (an20Ray P.physicalChart F γ Y ρX i z t))
      (deriv (an20Ray P.physicalChart F γ Y ρX i z) t) v =
      skyKod (launchConjugateTransition Y φ₀) (fun _ z' => k5AlphaCLM z')
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀))
        (an20Ray P.physicalChart F γ Y ρX i z t) v A Bb (-w₀ τ) i := by
  intro O₀ φ₀ Q₀ τ
  have ⟨_, _, hmos⟩ := hP
  have left : ∀ k, ∀ y ∈ D.chart k, storedMoser Y k true (storedMoser Y k false y) = y :=
    fun k y hy => (hmos k y hy).2.2.1
  have hzV : z ∈ D.chart i := hz.1
  have hμi : Y (.moserMultiplier i false) z ≠ 0 :=
    left_ne_zero_of_mul_eq_one (hmos i z hzV).2.2.2.2.1
  have ha : an20ChartUnit Y i z ≠ 0 := mul_ne_zero (b5b_sign_ne i) hμi
  obtain ⟨-, -, -, -, -, hmap, -, -, hloc, -⟩ :=
    hTimeClock (Φ := fun s => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart F γ Y i z s))) ha hδ h4
      (fun s hs => (hdens s hs).1) (fun s hs => (hdens s hs).2)
  set Γ := an20PhysRay P.physicalChart F γ Y i z
  set Tinv := an20ClockInv1 (an20Rate Y Γ) ρX
  set a := an20ChartUnit Y i z
  have hs : τ ∈ ball (0 : ℂ) (4 * δ₁) := hmap ht
  have htD : HasDerivAt (fun s => Tinv (s / a))
      ((a * Y (.density false) (storedEval Y false (Γ τ)) ^ 2)⁻¹) t := (hloc t ht).2.2.2.self_of_nhds
  -- Bound on Γ τ and differentiability of Γ at τ
  have hcc0 := hcanon (P.physicalChart i) (hV i z hzV)
  have hwc : storedMoser Y i false z ∈ canonChart R_hit (P.physicalChart i) :=
    ⟨hcc0.1.trans_le hδR, hcc0.2.1, hcc0.2.2⟩
  have hest := est g F γ ρ₀ R_hit 5 T_hit hflow
  have hk3 := hest.1 (P.physicalChart i) (storedMoser Y i false z) hwc.1 hwc.2.1 hwc.2.2
  have hτ4 : ‖τ‖ < 4 * δ₁ := mem_ball_zero_iff.mp hs
  have hτT : ‖τ‖ < T_hit := by linarith [hflow.1, hflow.2.1]
  have hpos := hest.2.1 _ _ τ hwc.1 hk3.2.2 hτT
  have hΓ_le : ‖Γ τ‖ < 18 * δ₁ := by
    have e : Γ τ = hitBase (P.physicalChart i) (storedMoser Y i false z) +
        τ • canonDir F (P.physicalChart i) (storedMoser Y i false z) +
        (Γ τ - hitBase (P.physicalChart i) (storedMoser Y i false z) -
          τ • canonDir F (P.physicalChart i) (storedMoser Y i false z)) := by abel
    have h1 : ‖Γ τ‖ ≤ ‖hitBase (P.physicalChart i) (storedMoser Y i false z)‖ +
        ‖τ‖ * ‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ + ‖τ‖ / 100 := by
      rw [e]
      calc _ ≤ ‖hitBase (P.physicalChart i) (storedMoser Y i false z) +
              τ • canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ +
            ‖Γ τ - hitBase (P.physicalChart i) (storedMoser Y i false z) -
              τ • canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ := norm_add_le _ _
        _ ≤ ‖hitBase (P.physicalChart i) (storedMoser Y i false z)‖ +
            ‖τ • canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ + ‖τ‖ / 100 :=
            add_le_add (norm_add_le _ _) hpos
        _ = _ := by rw [norm_smul]
    have h2 : ‖τ‖ * ‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ ≤ 4 * δ₁ * (104 / 25) :=
      mul_le_mul hτ4.le hk3.1 (norm_nonneg _) (by linarith)
    linarith [hcc0.1]
  have hxr : ‖Γ τ‖ < R_hit / 5 := lt_trans hΓ_le h18
  have hxE : Γ τ ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (lt_of_lt_of_le hΓ_le h18E)
  have hΓd : DifferentiableAt ℂ Γ τ :=
    (AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (hitBase (P.physicalChart i) (storedMoser Y i false z),
        canonDir F (P.physicalChart i) (storedMoser Y i false z), s))
      (hflow.2.2.2.2.2.2.2.2.2.1 _ ⟨hwc.1, hk3.2.2, hτT⟩)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  obtain ⟨hEd, hId, hIE0⟩ := hEvA (Γ τ) hxE
  have hIE : ∀ᶠ y in 𝓝 (Γ τ), storedEval Y true (storedEval Y false y) = y :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hxE) fun y hy => (hEvA y hy).2.2
  have hX : HasDerivAt (an18Ray (storedEval Y false) Γ Tinv a)
      ((a * Y (.density false) (storedEval Y false (Γ τ)) ^ 2)⁻¹ •
        fderiv ℂ (storedEval Y false) (Γ τ) (deriv Γ τ)) t :=
    HasDerivAt.scomp (x := t) (h := fun s => Tinv (s / a))
      (HasFDerivAt.comp_hasDerivAt (x := τ) hEd.hasFDerivAt hΓd.hasDerivAt) htD
  -- LHS via pullbackPair
  have hLHS : metricPair (generationAuxMetric Y g (an20Ray P.physicalChart F γ Y ρX i z t))
      (deriv (an20Ray P.physicalChart F γ Y ρX i z) t) v =
      a⁻¹ * metricPair (g (Γ τ)) (deriv Γ τ)
        (fderiv ℂ (storedEval Y true) (an20Ray P.physicalChart F γ Y ρX i z t) v) := by
    have hid : (fderiv ℂ (storedEval Y true) (storedEval Y false (Γ τ))).comp
        (fderiv ℂ (storedEval Y false) (Γ τ)) = ContinuousLinearMap.id ℂ Point :=
      (HasFDerivAt.comp (g := storedEval Y true) (f := storedEval Y false) (Γ τ)
        hId.hasFDerivAt hEd.hasFDerivAt).unique ((hasFDerivAt_id (Γ τ)).congr_of_eventuallyEq hIE)
    have hLΓ : fderiv ℂ (storedEval Y true) (storedEval Y false (Γ τ))
        (fderiv ℂ (storedEval Y false) (Γ τ) (deriv Γ τ)) = deriv Γ τ := by
      simpa using congrArg (fun M' : Point →L[ℂ] Point => M' (deriv Γ τ)) hid
    have hσ := hσne (storedEval Y false (Γ τ))
    have hσ2 : Y (.density false) (storedEval Y false (Γ τ)) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have hp := b5b_pullbackPair (storedEval Y true) g (storedEval Y false (Γ τ))
      ((a * Y (.density false) (storedEval Y false (Γ τ)) ^ 2)⁻¹ •
        fderiv ℂ (storedEval Y false) (Γ τ) (deriv Γ τ)) v
    change metricPair (generationAuxMetric Y g (an18Ray (storedEval Y false) Γ Tinv a t))
      (deriv (an18Ray (storedEval Y false) Γ Tinv a) t) v = _
    rw [hX.deriv]
    show metricPair (generationAuxMetric Y g (storedEval Y false (Γ τ))) _ v = _
    unfold generationAuxMetric metricPair at hp ⊢
    rw [Matrix.smul_mulVec, dotProduct_smul, hp, hIE0, map_smul, hLΓ, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, mul_inv, ← mul_assoc, ← mul_assoc,
      mul_comm (Y (.density false) (storedEval Y false (Γ τ)) ^ 2) a⁻¹,
      mul_assoc a⁻¹, mul_inv_cancel₀ hσ2, mul_one]
    rfl
  -- RHS via skyKod pullback + Moser inverse + T_4_2_sky_kodaira + T_6_2_an46_hvel
  let Φ : MPt → P9Pt := fun y => atlasCoord φ₀ (Q₀ y (!A) (!Bb) (w₀ τ)) i
  have hΦd : DifferentiableAt ℂ Φ (Γ τ) :=
    b5b_skyRead_diffAt sbr hSkyHit hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart
      hatlas (fun _ _ => rfl) i (!A) (!Bb) he hxr (hlab τ hs).1 (hlab τ hs).2
  have hpt : Φ (Γ τ) = storedMoser Y i false z := (hphys.2.2.2.2.2.2 τ hs).2.1
  have hQev : ∀ᶠ x' in 𝓝 (an20Ray P.physicalChart F γ Y ρX i z t),
      atlasCoord (launchConjugateTransition Y φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀)
          (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀) x' A Bb (-w₀ τ)) i =
        storedMoser Y i true (Φ (storedEval Y true x')) := by
    obtain ⟨_, hchart, hright, _, _⟩ := b5b_moser_local hP i hzV (hopen i) hMfA hMiA
    have hu : (-(-w₀ τ).1, -(-w₀ τ).2) = w₀ τ := by simp
    have hmem := hSkyHit.2.2.2 hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart
      (O₀ := O₀) (fun _ _ => rfl) i (!A) (!Bb) he (storedEval Y true) hId.continuousAt
      (by show ‖storedEval Y true (storedEval Y false (Γ τ))‖ < R_hit / 5; rw [hIE0]; exact hxr)
      (by simpa using (hlab τ hs).1) (by simpa using (hlab τ hs).2)
    have hcont : ContinuousAt (fun x' => Φ (storedEval Y true x')) (storedEval Y false (Γ τ)) :=
      ContinuousAt.comp_of_eq (f := storedEval Y true) hΦd.continuousAt hId.continuousAt hIE0
    have hval : Φ (storedEval Y true (storedEval Y false (Γ τ))) = storedMoser Y i false z := by
      rw [hIE0, hpt]
    have himg : ∀ᶠ x' in 𝓝 (storedEval Y false (Γ τ)),
        Φ (storedEval Y true x') ∈ storedMoser Y i false '' D.chart i := by
      have ht' : Tendsto (fun x' => Φ (storedEval Y true x'))
          (𝓝 (storedEval Y false (Γ τ))) (𝓝 (storedMoser Y i false z)) := by
        rw [← hval]; exact hcont.tendsto
      filter_upwards [ht'.eventually hchart, ht'.eventually hright] with x' h1 h2 using ⟨_, h1, h2⟩
    filter_upwards [hmem, himg] with x' h2 h3'
    have hps_eq : b5bPhysSky Y Q₀ x' A Bb (-w₀ τ) = Q₀ (storedEval Y true x') (!A) (!Bb) (w₀ τ) := by
      show Q₀ (storedEval Y true x') (!A) (!Bb) (-(-w₀ τ).1, -(-w₀ τ).2) = _; rw [hu]
    have h2' : (b5bPhysSky Y Q₀ x' A Bb (-w₀ τ)).2 ∈ O₀ (b5bPhysSky Y Q₀ x' A Bb (-w₀ τ)).1 i := by
      rw [hps_eq]; exact h2
    have h3'' : φ₀ (b5bPhysSky Y Q₀ x' A Bb (-w₀ τ)).1 i (b5bPhysSky Y Q₀ x' A Bb (-w₀ τ)).2 ∈
        storedMoser Y i false '' D.chart i := by rw [hps_eq]; exact h3'
    have hread := (b5b_pulledSky_read (r := D.pointRadius) hatlas left i
      (fun hb => hin x' hb A Bb (-w₀ τ)) h2' h3'').2
    rw [hps_eq] at hread; exact hread
  have hmoser : ∀ ξ, k5AlphaCLM (storedMoser Y i true (Φ (Γ τ)))
      (fderiv ℂ (storedMoser Y i true) (Φ (Γ τ)) ξ) =
      a⁻¹ * hilbertForm g F P.physicalChart i (Φ (Γ τ)) ξ := by
    rw [hpt]; intro ξ
    have hl : ∀ᶠ y in 𝓝 z, storedMoser Y i true (storedMoser Y i false y) = y :=
      Filter.eventually_of_mem ((hopen i).mem_nhds hzV) fun y hy => left i y hy
    have hinv := b5b_moser_inverse (hilbertForm g F P.physicalChart i)
      (storedMoser Y i false) (storedMoser Y i true) z hμi hl
      hMfA.differentiableAt hMiA.differentiableAt (hmos i z hzV).2.2.2.1 ξ
    have hlam : generationHilbertFrameSign i / Y (.moserMultiplier i false) z = a⁻¹ := by
      show generationHilbertFrameSign i / Y (.moserMultiplier i false) z =
        (generationHilbertFrameSign i * Y (.moserMultiplier i false) z)⁻¹
      rw [mul_inv, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (b5b_sign_sq i)]
    rw [hinv, hlam]
  have hkod : ∀ w' : MPt, hilbertForm g F P.physicalChart i (Φ (Γ τ)) (fderiv ℂ Φ (Γ τ) w') =
      skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!A) (!Bb) (w₀ τ) i *
        metricPair (g (Γ τ)) ((F (Γ τ)).mulVec (nullDir (!A, !Bb) (w₀ τ))) w' := fun w' =>
    hSkyKod g F γ ρ₀ R_hit 5 T_hit R_hit T_hit K5Chart P.physicalChart φ₀ hflow hflow.1 le_rfl
      hflow.2.1 le_rfl htrans (Γ τ) hxr w' (!A) (!Bb) (w₀ τ) i (hphys.2.2.2.2.2.2 τ hs).1
  have hvel : skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!A) (!Bb) (w₀ τ) i •
      (F (Γ τ)).mulVec (nullDir (!A, !Bb) (w₀ τ)) = deriv Γ τ :=
    hVel hflow P.physicalChart Y D.chart rfl rfl rfl (hilbertForm g F P.physicalChart)
      hV hcanon hδR hR₁ h18 h5076 i j z hz A Bb w₀ e₀ f₀ M he hphys hlab τ hs
  have hM' : DifferentiableAt ℂ (storedMoser Y i true) (Φ (Γ τ)) := by rw [hpt]; exact hMiA.differentiableAt
  have hcomp : HasFDerivAt (fun x' => storedMoser Y i true (Φ (storedEval Y true x')))
      ((fderiv ℂ (storedMoser Y i true) (Φ (Γ τ))).comp
        ((fderiv ℂ Φ (Γ τ)).comp (fderiv ℂ (storedEval Y true) (storedEval Y false (Γ τ)))))
      (storedEval Y false (Γ τ)) := by
    have h1 := HasFDerivAt.comp (g := Φ) (f := storedEval Y true) (storedEval Y false (Γ τ))
      (by rw [hIE0]; exact hΦd.hasFDerivAt) hId.hasFDerivAt
    exact HasFDerivAt.comp (g := storedMoser Y i true) (f := Φ ∘ storedEval Y true)
      (storedEval Y false (Γ τ)) (by rw [Function.comp_apply, hIE0]; exact hM'.hasFDerivAt) h1
  have hRHS : skyKod (launchConjugateTransition Y φ₀) (fun _ z' => k5AlphaCLM z')
      (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀))
      (an20Ray P.physicalChart F γ Y ρX i z t) v A Bb (-w₀ τ) i =
      (a⁻¹ * skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!A) (!Bb) (w₀ τ) i) *
        metricPair (g (Γ τ)) ((F (Γ τ)).mulVec (nullDir (!A, !Bb) (w₀ τ)))
          (fderiv ℂ (storedEval Y true) (an20Ray P.physicalChart F γ Y ρX i z t) v) := by
    unfold skyKod
    have hx0 := hQev.self_of_nhds
    have hfd := (hcomp.congr_of_eventuallyEq hQev).fderiv
    rw [show an20Ray P.physicalChart F γ Y ρX i z t = storedEval Y false (Γ τ) from rfl] at hx0 ⊢
    rw [hfd, hx0, hIE0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hmoser, hkod, mul_assoc]
  rw [hLHS, hRHS]
  unfold metricPair
  have hmatch : (a⁻¹ * skyTwist F γ T_hit R_hit P.physicalChart φ₀ (Γ τ) (!A) (!Bb) (w₀ τ) i) •
      (F (Γ τ)).mulVec (nullDir (!A, !Bb) (w₀ τ)) = a⁻¹ • deriv Γ τ := by rw [mul_smul, hvel]
  rw [← smul_eq_mul (a⁻¹ * _), ← smul_dotProduct, hmatch, smul_dotProduct, smul_eq_mul]

private theorem b5b_hit_contact {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    {x : MPt} {a b : Bool} {u : ℂ × ℂ} (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ launchConjugateOverlap Y V O₀ φ₀ i j)
    (hin : x ∈ Metric.ball (0 : MPt) r → (b5bPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (b5bPhysSky Y Q₀ x a b u).1 false '' V (b5bPhysSky Y Q₀ x a b u).1)
    (hi : (b5bPhysSky Y Q₀ x a b u).2 ∈ O₀ (b5bPhysSky Y Q₀ x a b u).1 i)
    (hval : φ₀ (b5bPhysSky Y Q₀ x a b u).1 i (b5bPhysSky Y Q₀ x a b u).2 =
      storedMoser Y i false z)
    (hφ : launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z) :
    ∀ s, Y (.contact i j s) z =
      atlasCoord (launchConjugateTransition Y φ₀)
        (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j s := by
  obtain ⟨_, hzO, hzimg⟩ := hz
  have hco := hatlas.2.2.2.2.2.2.1 (b5bPhysSky Y Q₀ x a b u).1 i j
    (b5bPhysSky Y Q₀ x a b u).2 hi (by rw [hval]; exact hzO)
  rw [hval] at hco
  have himg : φ₀ (b5bPhysSky Y Q₀ x a b u).1 j (b5bPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y j false '' V j := by rw [← hco.2]; exact hzimg
  have h2 : atlasCoord (launchConjugateTransition Y φ₀)
      (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j =
      launchConjugateTransition Y φ₀ i j z := by
    have h := (b5b_pulledSky_read (r := r) hatlas left j hin hco.1 himg).2
    refine h.trans ?_
    show storedMoser Y j true _ = storedMoser Y j true (φ₀ i j (storedMoser Y i false z))
    rw [hco.2]
  rw [hφ] at h2; intro s; exact (congrFun h2 s).symm

/-! ### Part 4: Ray conditions, landing root, thin-convex confinement, and `CentralHitTimeStorage` -/

private theorem b5b_ray_lab_bounds (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : P9Pt}
    (hw : w ∈ canonChart R c) {δ₁ : ℝ} (hb : ‖hitBase c w‖ < δ₁) (h18 : 18 * δ₁ < R / 5)
    (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) :
    ∀ u ∈ Metric.ball (0 : ℂ) (4 * δ₁), AnalyticAt ℂ (an49Lab F γ c w) u ∧
      ‖γ (hitBase c w) (canonDir F c w) u‖ < 18 * δ₁ ∧
      ‖(an49Lab F γ c w u).1‖ < 5 / 4 ∧ ‖(an49Lab F γ c w u).2‖ < 5 / 4 := by
  intro t htb
  have ht4 : ‖t‖ < 4 * δ₁ := mem_ball_zero_iff.mp htb
  have hest := est g F γ ρ₀ R K T hflow
  have hbR : ‖hitBase c w‖ < R := hw.1
  have hk3 := hest.1 c w hbR hw.2.1 hw.2.2
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have htT : ‖t‖ < T := by linarith [hflow.1, hflow.2.1]
  set b := hitBase c w
  set k := canonDir F c w
  set η := γ b k
  have hpos := hest.2.1 b k t hbR hk3.2.2 htT
  have hη18 : ‖η t‖ < 18 * δ₁ := by
    have e : η t = b + t • k + (η t - b - t • k) := by abel
    have h1 : ‖η t‖ ≤ ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by
      calc ‖η t‖ = ‖b + t • k + (η t - b - t • k)‖ := congrArg norm e
        _ ≤ ‖b + t • k‖ + ‖η t - b - t • k‖ := norm_add_le _ _
        _ ≤ ‖b‖ + ‖t • k‖ + ‖t‖ / 100 := add_le_add (norm_add_le _ _) hpos
        _ = ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by rw [norm_smul]
    have h2 : ‖t‖ * ‖k‖ ≤ 4 * δ₁ * (104 / 25) := mul_le_mul ht4.le hk3.1 (norm_nonneg _) (by linarith)
    linarith
  have hηR : ‖η t‖ < R := by linarith [hflow.1]
  set n := nullDir c (hitDir w)
  have hN : ‖n‖ ≤ 65 / 64 * (65 / 64) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
    show ‖p1Spinor c.1 (w 3) p.1 * p1Spinor c.2 (w 4) p.2‖ ≤ 65 / 64 * (65 / 64)
    rw [norm_mul]
    have hs1 : ‖p1Spinor c.1 (w 3) p.1‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact hd1
    have hs2 : ‖p1Spinor c.2 (w 4) p.2‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact hd2
    exact mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)
  have hmv : ∀ (M : Matrix Index Index ℂ) (x : Point),
      (∀ i j, ‖M i j - (1 : Matrix Index Index ℂ) i j‖ ≤ 1 / 100) →
      ‖M.mulVec x - x‖ ≤ 4 * (1 / 100) * ‖x‖ := fun M x hM => by
    rw [show M.mulVec x - x = (M - 1).mulVec x by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    calc ‖∑ j, (M i j - (1 : Matrix Index Index ℂ) i j) * x j‖
        ≤ ∑ j, ‖(M i j - (1 : Matrix Index Index ℂ) i j) * x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Index, (1 / 100 : ℝ) * ‖x‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) (by norm_num)
      _ = 4 * (1 / 100) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h4 : Fintype.card Index = 4 := by decide
          rw [h4]; push_cast; ring
  have hkn : ‖k - n‖ ≤ 4 * (1 / 100) * ‖n‖ :=
    hmv (F b) n fun i j => (hflow.2.2.2.2.2.2.2.2.2.2.1 _ hbR i j).1
  have hdk : ‖deriv η t - k‖ ≤ 1 / 100 := (hflow.2.2.2.2.2.2.2.2.2.2.2.1 _ _ t hbR hk3.2.2 htT).1
  have hun : ‖deriv η t - n‖ ≤ 1 / 100 + 4 * (1 / 100) * ‖n‖ := by
    have e : deriv η t - n = (deriv η t - k) + (k - n) := by abel
    rw [e]; exact (norm_add_le _ _).trans (add_le_add hdk hkn)
  have hu' : ‖deriv η t‖ ≤ ‖n‖ + ‖deriv η t - n‖ := by
    have e : deriv η t = n + (deriv η t - n) := by abel
    calc ‖deriv η t‖ = ‖n + (deriv η t - n)‖ := congrArg norm e
      _ ≤ ‖n‖ + ‖deriv η t - n‖ := norm_add_le _ _
  have hAu : ‖(F (η t))⁻¹.mulVec (deriv η t) - deriv η t‖ ≤ 4 * (1 / 100) * ‖deriv η t‖ :=
    hmv _ _ fun i j => (hflow.2.2.2.2.2.2.2.2.2.2.1 _ hηR i j).2
  set vel : Point := (F (η t))⁻¹.mulVec (deriv η t)
  have hvn : ‖vel - n‖ ≤ 1 / 10 := by
    have e : vel - n = (vel - deriv η t) + (deriv η t - n) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith [norm_nonneg n])
  have hcomp (p : Index) : ‖vel p - n p‖ ≤ 1 / 10 := (norm_le_pi_norm (vel - n) p).trans hvn
  have hnhh : n (p1Hat c.1, p1Hat c.2) = 1 := by rcases c with ⟨a, b'⟩; cases a <;> cases b' <;> simp [n, nullDir, p1Spinor, p1Hat]
  have hnoh : n (p1Other c.1, p1Hat c.2) = w 3 := by rcases c with ⟨a, b'⟩; cases a <;> cases b' <;> simp [n, nullDir, p1Spinor, p1Hat, p1Other, hitDir]
  have hnho : n (p1Hat c.1, p1Other c.2) = w 4 := by rcases c with ⟨a, b'⟩; cases a <;> cases b' <;> simp [n, nullDir, p1Spinor, p1Hat, p1Other, hitDir]
  have ha1 : ‖vel (p1Hat c.1, p1Hat c.2) - 1‖ ≤ 1 / 10 := by simpa [hnhh] using hcomp (p1Hat c.1, p1Hat c.2)
  have halow : 9 / 10 ≤ ‖vel (p1Hat c.1, p1Hat c.2)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (vel (p1Hat c.1, p1Hat c.2)); rw [norm_sub_rev, norm_one] at h; linarith
  have ha0 : vel (p1Hat c.1, p1Hat c.2) ≠ 0 := fun h => by rw [h, norm_zero] at halow; linarith
  have hapos : 0 < ‖vel (p1Hat c.1, p1Hat c.2)‖ := by linarith
  have hq1 : ‖(an49Lab F γ c w t).1‖ < 5 / 4 := by
    have h := hcomp (p1Other c.1, p1Hat c.2); rw [hnoh] at h
    have h' : ‖vel (p1Other c.1, p1Hat c.2)‖ ≤ ‖w 3‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (vel (p1Other c.1, p1Hat c.2)) (w 3); linarith
    change ‖vel (p1Other c.1, p1Hat c.2) / vel (p1Hat c.1, p1Hat c.2)‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]; linarith
  have hq2 : ‖(an49Lab F γ c w t).2‖ < 5 / 4 := by
    have h := hcomp (p1Hat c.1, p1Other c.2); rw [hnho] at h
    have h' : ‖vel (p1Hat c.1, p1Other c.2)‖ ≤ ‖w 4‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (vel (p1Hat c.1, p1Other c.2)) (w 4); linarith
    change ‖vel (p1Hat c.1, p1Other c.2) / vel (p1Hat c.1, p1Hat c.2)‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]; linarith
  have detF : (F (η t)).det ≠ 0 := by
    have gram := (hflow.2.2.2.2.2.1.2 (η t) (mem_ball_zero_iff.mpr hηR)).2.1
    have dets := congrArg Matrix.det gram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at dets
    intro h; rw [h, zero_mul, zero_mul] at dets
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero dets.symm
  have ηA : AnalyticAt ℂ η t :=
    AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (b, k, s)) (hflow.2.2.2.2.2.2.2.2.2.1 (b, k, t) ⟨hbR, hk3.2.2, htT⟩)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have current (j : Index) : AnalyticAt ℂ (fun s => deriv η s j) t :=
    ((ContinuousLinearMap.proj j : Point →L[ℂ] ℂ).analyticAt _).comp ηA.deriv
  have regularF (i j : Index) : AnalyticAt ℂ (fun s => F (η s) i j) t :=
    AnalyticAt.comp (g := fun y => F y i j) (f := η)
      ((hflow.2.2.2.2.2.1.2 (η t) (mem_ball_zero_iff.mpr hηR)).1 i j) ηA
  have vA (i : Index) : AnalyticAt ℂ (fun s => (F (η s))⁻¹.mulVec (deriv η s) i) t := by
    change AnalyticAt ℂ (fun s => ∑ j, (F (η s))⁻¹ i j * deriv η s j) t
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component (fun s => F (η s)) regularF detF i j).fun_mul (current j)
  have qA : AnalyticAt ℂ (an49Lab F γ c w) t :=
    ((vA (p1Other c.1, p1Hat c.2)).div (vA (p1Hat c.1, p1Hat c.2)) ha0).prod
      ((vA (p1Hat c.1, p1Other c.2)).div (vA (p1Hat c.1, p1Hat c.2)) ha0)
  exact ⟨qA, hη18, hq1, hq2⟩

private theorem b5b_hypTime_landing (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R_hit T_hit : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit) {P : GenerationPresentation}
    (htr : IsHitTransition F γ T_hit R_hit P.physicalChart
      (hitTransition F γ T_hit R_hit P.physicalChart))
    {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt} {δ₁ R₁ ρ : ℝ}
    (hV : ∀ l, ∀ y ∈ V l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) (hδR : δ₁ ≤ R_hit)
    (left : ∀ l, ∀ v ∈ V l, storedMoser Y l true (storedMoser Y l false v) = v)
    (h5 : 5 / 4 * δ₁ ≤ ρ) (hρT : ρ ≤ T_hit) {i j : K5Chart} {z : P9Pt}
    (hz : z ∈ launchConjugateOverlap Y V
      (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
      (hitTransition F γ T_hit R_hit P.physicalChart) i j) :
    let φ₀ := hitTransition F γ T_hit R_hit P.physicalChart
    let t₀ := Classical.epsilon (fun t : ℂ => t ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart F γ Y i z t (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0)
    launchConjugateTransition Y φ₀ i j z ∈ V j ∧
    storedMoser Y j false (launchConjugateTransition Y φ₀ i j z) = φ₀ i j (storedMoser Y i false z) ∧
    t₀ ∈ ball (0 : ℂ) (5 / 4 * δ₁) ∧
    an20PhysRay P.physicalChart F γ Y i z t₀ =
      hitBase (P.physicalChart j) (storedMoser Y j false (launchConjugateTransition Y φ₀ i j z)) := by
  intro φ₀ t₀
  obtain ⟨hzV, hov, z'', hz''V, hz''eq⟩ := hz
  have hinv : launchConjugateTransition Y φ₀ i j z = z'' := by
    change storedMoser Y j true (hitTransition F γ T_hit R_hit P.physicalChart i j (storedMoser Y i false z)) = z''
    rw [← hz''eq, left j z'' hz''V]
  have hMM : storedMoser Y j false (launchConjugateTransition Y φ₀ i j z) = φ₀ i j (storedMoser Y i false z) := by
    rw [hinv, hz''eq]
  have hw := hcanon (P.physicalChart i) (hV i z hzV)
  have hw' : hitTransition F γ T_hit R_hit P.physicalChart i j (storedMoser Y i false z) ∈
      canonChart δ₁ (P.physicalChart j) := by
    rw [← hz''eq]; exact hcanon (P.physicalChart j) (hV j z'' hz''V)
  obtain ⟨-, s, τ, hhit, -⟩ := htr i j (storedMoser Y i false z) hov
  obtain ⟨hi, _, hiii⟩ := est g F γ ρ₀ R_hit 5 T_hit hflow
  obtain ⟨hτ, _, _, hν⟩ := hiii δ₁ T_hit hδR le_rfl (P.physicalChart i) (P.physicalChart j) _ _ s τ hw hw' hhit
  have hb : ‖hitBase (P.physicalChart i) (storedMoser Y i false z)‖ < R_hit := hw.1.trans_le hδR
  have hk : ‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ < 5 :=
    (hi _ _ hb hw.2.1 hw.2.2).2.2
  have hinj := hflow.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
    (hitBase (P.physicalChart i) (storedMoser Y i false z))
    (canonDir F (P.physicalChart i) (storedMoser Y i false z)) hb hk (lt_trans (by norm_num) hν)
  have h0 : an20PhysRay P.physicalChart F γ Y i z τ
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 := by
    show γ _ _ τ _ = 0; rw [hhit.2.1]; simp [hitBase]
  have hex : ∃ t : ℂ, t ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart F γ Y i z t
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 :=
    ⟨τ, mem_ball_zero_iff.mpr (lt_of_lt_of_le hτ h5), h0⟩
  obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
  have heq : t₀ = τ := hinj t₀ τ ((mem_ball_zero_iff.mp he1).trans_le hρT) hhit.1 (he2.trans h0.symm)
  refine ⟨by rw [hinv]; exact hz''V, hMM, by rw [heq]; exact mem_ball_zero_iff.mpr hτ, ?_⟩
  rw [heq, hMM]; exact hhit.2.1

private theorem b5b_near (a b : MPt) : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have e : a = b + (a - b) := by abel
  calc ‖a‖ = ‖b + (a - b)‖ := by rw [← e]
    _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _

private theorem b5b_nearC (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  have e : a = b + (a - b) := by ring
  calc ‖a‖ = ‖b + (a - b)‖ := by rw [← e]
    _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _

private theorem b5b_chordConf (Γ : ℂ → MPt) (k : MPt) (Tt ρ : ℝ) (hk : 21 / 25 ≤ ‖k‖)
    (hk' : ‖k‖ ≤ 104 / 25) (hrem : ∀ t : ℂ, ‖t‖ < Tt → ‖Γ t - Γ 0 - t • k‖ ≤ ‖t‖ / 100)
    (Ev Iv : MPt → MPt) (hEv : ∀ y : MPt, ‖y‖ < ρ → ‖Ev y - y‖ ≤ ‖y‖ / 100)
    (hIv : ∀ y : MPt, ‖y‖ < ρ → ‖Iv y - y‖ ≤ ‖y‖ / 100)
    (τ₀ : ℂ) (hτ₀ : ‖τ₀‖ < Tt) (hIE0 : Iv (Ev (Γ 0)) = Γ 0) (hIE1 : Iv (Ev (Γ τ₀)) = Γ τ₀)
    (h0 : ‖Ev (Γ 0)‖ < ρ / 2) (h1 : ‖Ev (Γ τ₀)‖ < ρ / 2)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℂ) (ht : ‖t‖ < Tt)
    (hclock : ‖t - (s : ℂ) * τ₀‖ ≤ ‖τ₀‖ / 100) : ‖Ev (Γ t)‖ < ρ := by
  have hρ : 0 < ρ := by linarith [norm_nonneg (Ev (Γ 0))]
  have hphys : ∀ y : MPt, Iv (Ev y) = y → ‖Ev y‖ < ρ / 2 → ‖y‖ < 101 / 200 * ρ := by
    intro y hy hlt; have hb := hIv (Ev y) (by linarith); rw [hy] at hb
    have h := b5b_near y (Ev y); linarith
  have hp0 := hphys _ hIE0 h0
  have hp1 := hphys _ hIE1 h1
  have eτ := hrem τ₀ hτ₀
  have hyτ : ‖Γ 0 + τ₀ • k‖ ≤ ‖Γ τ₀‖ + ‖τ₀‖ / 100 := by
    have e : Γ 0 + τ₀ • k = Γ τ₀ - (Γ τ₀ - Γ 0 - τ₀ • k) := by abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have hτb : ‖τ₀‖ < 200 / 83 * (101 / 200 * ρ) := by
    have hτk : ‖τ₀‖ * ‖k‖ ≤ ‖Γ 0 + τ₀ • k‖ + ‖Γ 0‖ := by
      have h2 := norm_sub_le (Γ 0 + τ₀ • k) (Γ 0)
      rw [show Γ 0 + τ₀ • k - Γ 0 = τ₀ • k by abel, norm_smul] at h2; exact h2
    have hmul : ‖τ₀‖ * (21 / 25) ≤ ‖τ₀‖ * ‖k‖ := mul_le_mul_of_nonneg_left hk (norm_nonneg τ₀)
    linarith
  have et := hrem t ht
  have n1 : ‖(1 - (s : ℂ))‖ = 1 - s := by
    have e : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by simp
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hdecomp : Γ 0 + t • k =
      ((1 - (s : ℂ)) • Γ 0 + (s : ℂ) • (Γ 0 + τ₀ • k)) + (t - (s : ℂ) * τ₀) • k := by
    simp only [smul_add, sub_smul, mul_smul, one_smul]; abel
  have hlin : ‖Γ 0 + t • k‖ ≤ (1 - s) * ‖Γ 0‖ + s * ‖Γ 0 + τ₀ • k‖ + ‖t - (s : ℂ) * τ₀‖ * ‖k‖ := by
    rw [hdecomp]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h2 := norm_add_le ((1 - (s : ℂ)) • Γ 0) ((s : ℂ) • (Γ 0 + τ₀ • k))
    rw [norm_smul, norm_smul, n1, n2] at h2; linarith
  have ht' : ‖t‖ ≤ ‖τ₀‖ + ‖t - (s : ℂ) * τ₀‖ := by
    have h3 := norm_add_le ((s : ℂ) * τ₀) (t - (s : ℂ) * τ₀)
    rw [show (s : ℂ) * τ₀ + (t - (s : ℂ) * τ₀) = t by ring, norm_mul, n2] at h3
    have h4 : s * ‖τ₀‖ ≤ ‖τ₀‖ := mul_le_of_le_one_left (norm_nonneg τ₀) hs1; linarith
  have hγ : ‖Γ t‖ ≤ ‖Γ 0 + t • k‖ + ‖t‖ / 100 := by
    have e : Γ t = (Γ 0 + t • k) + (Γ t - Γ 0 - t • k) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by linarith)
  have hA : (1 - s) * ‖Γ 0‖ ≤ (1 - s) * (101 / 200 * ρ) := mul_le_mul_of_nonneg_left hp0.le (by linarith)
  have hB : s * ‖Γ 0 + τ₀ • k‖ ≤ s * (101 / 200 * ρ + ‖τ₀‖ / 100) := mul_le_mul_of_nonneg_left (by linarith) hs0
  have hC : s * ‖τ₀‖ ≤ ‖τ₀‖ := mul_le_of_le_one_left (norm_nonneg τ₀) hs1
  have hprod : ‖t - (s : ℂ) * τ₀‖ * (‖k‖ + 1 / 100) ≤ ‖τ₀‖ / 100 * (104 / 25 + 1 / 100) :=
    mul_le_mul hclock (by linarith) (by positivity) (by positivity)
  have hΓ : ‖Γ t‖ < 3 / 5 * ρ := by linarith [norm_nonneg τ₀]
  have hEb := hEv (Γ t) (by linarith)
  have h := b5b_near (Ev (Γ t)) (Γ t); linarith [norm_nonneg (Γ t)]

private theorem b5b_confinement (est : T_4_2_hit_estimates) (hClock1 : T_6_2_an20_clock1)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R_hit T_hit δ₁ R₁ ρX rP : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (e : K5Chart ≃ Bool × Bool) {Y : StoredRayTuple ℂ} {i : K5Chart} {z : P9Pt}
    (htube : storedMoser Y i false z ∈ launchPhysicalTube δ₁ R₁)
    (hcanon : ∀ d, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ d) (hδR : δ₁ ≤ R_hit) (_hR₁ : R₁ ≤ 65 / 64)
    (hρX : 0 < ρX) (hρT : ρX ≤ T_hit) (hμ : Y (.moserMultiplier i false) z ≠ 0)
    (hRateD : DifferentiableOn ℂ (an20Rate Y (an20PhysRay e F γ Y i z)) (ball (0 : ℂ) ρX))
    (hRateB : ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e F γ Y i z) t - 1‖ ≤ 1 / 300)
    (hXc : ContinuousOn (an20Ray e F γ Y ρX i z)
      (ball (0 : ℂ) (‖an20ChartUnit Y i z‖ * ρX / 2)))
    (hEv : ∀ y : MPt, ‖y‖ < rP → ‖storedEval Y false y - y‖ ≤ ‖y‖ / 100)
    (hIv : ∀ y : MPt, ‖y‖ < rP → ‖storedEval Y true y - y‖ ≤ ‖y‖ / 100)
    {τ₀ : ℂ} (hτ₀ : τ₀ ∈ ball (0 : ℂ) (ρX / 3))
    (hIE0 : storedEval Y true (storedEval Y false (an20PhysRay e F γ Y i z 0)) =
      an20PhysRay e F γ Y i z 0)
    (hIE1 : storedEval Y true (storedEval Y false (an20PhysRay e F γ Y i z τ₀)) =
      an20PhysRay e F γ Y i z τ₀)
    (h0 : ‖storedEval Y false (an20PhysRay e F γ Y i z 0)‖ < rP / 2)
    (h1 : ‖storedEval Y false (an20PhysRay e F γ Y i z τ₀)‖ < rP / 2) :
    ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧ (0 : ℂ) ∈ U ∧
      an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay e F γ Y i z)) τ₀ ∈ U ∧
      ∀ s ∈ U, an20Ray e F γ Y ρX i z s ∈ ball (0 : MPt) rP := by
  set c := e i
  set Γ := an20PhysRay e F γ Y i z
  set f := an20Rate Y Γ
  set u := an20Clock1 f
  set Tinv := an20ClockInv1 f ρX
  set a := an20ChartUnit Y i z
  have ha : a ≠ 0 := mul_ne_zero (b5b_sign_ne i) hμ
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨hu0, hud, -, -, hT, -⟩ := hClock1 hρX hRateD fun t ht => (hRateB t ht).trans (by norm_num)
  have hcl : ∀ t ∈ ball (0 : ℂ) ρX, ‖u t - t‖ ≤ (1 / 300 : ℝ) * ‖t‖ := by
    intro t ht
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) ρX := mem_ball_self hρX
    have hg : ∀ x ∈ ball (0 : ℂ) ρX, HasDerivWithinAt (fun x => u x - x) (f x - 1) (ball (0 : ℂ) ρX) x :=
      fun x hx => ((hud x hx).sub (hasDerivAt_id x)).hasDerivWithinAt
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hRateB (convex_ball 0 ρX) h0b ht
    have hu0' : u 0 = 0 := hu0
    simp only [sub_zero, hu0'] at hm
    exact hm
  have hτ₀' : ‖τ₀‖ < ρX / 3 := mem_ball_zero_iff.mp hτ₀
  have hu1 := hcl τ₀ (mem_ball_zero_iff.mpr (by linarith))
  have hunorm : ‖u τ₀‖ < ρX / 2 := by have := b5b_nearC (u τ₀) τ₀; linarith [norm_nonneg τ₀]
  have hτU : a * u τ₀ ∈ ball (0 : ℂ) (‖a‖ * ρX / 2) := by
    rw [mem_ball_zero_iff, norm_mul, mul_div_assoc]; exact mul_lt_mul_of_pos_left hunorm ha0
  have hseg : segment ℝ (0 : ℂ) (a * u τ₀) ⊆ ball (0 : ℂ) (‖a‖ * ρX / 2) :=
    (convex_ball _ _).segment_subset (mem_ball_self (div_pos (mul_pos ha0 hρX) two_pos)) hτU
  have hcc := hcanon c htube
  have hbR : ‖hitBase c (storedMoser Y i false z)‖ < R_hit := hcc.1.trans_le hδR
  have hest := est g F γ ρ₀ R_hit 5 T_hit hflow
  obtain ⟨hk1, hkp, hkK⟩ := hest.1 c (storedMoser Y i false z) hbR hcc.2.1 hcc.2.2
  have hk_low : 21 / 25 ≤ ‖canonDir F c (storedMoser Y i false z)‖ := by
    have h1' := norm_sub_norm_le (1 : ℂ) (canonDir F c (storedMoser Y i false z) (p1Hat c.1, p1Hat c.2))
    rw [norm_sub_rev, norm_one] at h1'
    have h2' := norm_le_pi_norm (canonDir F c (storedMoser Y i false z)) (p1Hat c.1, p1Hat c.2); linarith
  have hrem : ∀ t : ℂ, ‖t‖ < T_hit →
      ‖Γ t - Γ 0 - t • canonDir F c (storedMoser Y i false z)‖ ≤ ‖t‖ / 100 := fun t ht => by
    have hstart : Γ 0 = hitBase c (storedMoser Y i false z) := (hflow.2.2.2.2.2.2.1.2 _ _ hbR hkK).1
    rw [hstart]; exact hest.2.1 _ _ t hbR hkK ht
  have himg : ∀ w ∈ segment ℝ (0 : ℂ) (a * u τ₀), an20Ray e F γ Y ρX i z w ∈ ball (0 : MPt) rP := by
    intro w hw
    obtain ⟨c', b, _, hb0, hcb, rfl⟩ := hw
    have hb1 : b ≤ 1 := by linarith
    have hv : (c' • (0 : ℂ) + b • (a * u τ₀)) / a = (b : ℂ) * u τ₀ := by
      rw [smul_zero, zero_add, Complex.real_smul, mul_left_comm, mul_div_cancel_left₀ _ ha]
    have n2 : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb0]
    have hvb : (b : ℂ) * u τ₀ ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_mul, n2]
      have := mul_le_of_le_one_left (norm_nonneg (u τ₀)) hb1; linarith
    obtain ⟨htb, hut⟩ := hT _ hvb
    have hdev : ‖Tinv ((b : ℂ) * u τ₀) - (b : ℂ) * τ₀‖ ≤ ‖τ₀‖ / 100 := by
      have huT := hcl _ htb
      have hut' : u (Tinv ((b : ℂ) * u τ₀)) = (b : ℂ) * u τ₀ := hut
      rw [hut'] at huT
      have hv_le : ‖(b : ℂ) * u τ₀‖ ≤ ‖u τ₀‖ := by
        rw [norm_mul, n2]; exact mul_le_of_le_one_left (norm_nonneg _) hb1
      have huτ := b5b_nearC (u τ₀) τ₀
      have hw' := b5b_nearC (Tinv ((b : ℂ) * u τ₀)) ((b : ℂ) * u τ₀)
      have hwv : ‖Tinv ((b : ℂ) * u τ₀) - (b : ℂ) * u τ₀‖ ≤ 1 / 300 * ‖Tinv ((b : ℂ) * u τ₀)‖ := by
        rw [norm_sub_rev]; exact huT
      have hvs : ‖(b : ℂ) * u τ₀ - (b : ℂ) * τ₀‖ ≤ 1 / 300 * ‖τ₀‖ := by
        rw [← mul_sub, norm_mul, n2]; exact (mul_le_of_le_one_left (norm_nonneg _) hb1).trans hu1
      have htri : ‖Tinv ((b : ℂ) * u τ₀) - (b : ℂ) * τ₀‖ ≤
          ‖Tinv ((b : ℂ) * u τ₀) - (b : ℂ) * u τ₀‖ + ‖(b : ℂ) * u τ₀ - (b : ℂ) * τ₀‖ := by
        have e : Tinv ((b : ℂ) * u τ₀) - (b : ℂ) * τ₀ =
            (Tinv ((b : ℂ) * u τ₀) - (b : ℂ) * u τ₀) + ((b : ℂ) * u τ₀ - (b : ℂ) * τ₀) := by ring
        rw [e]; exact norm_add_le _ _
      linarith [norm_nonneg τ₀]
    show storedEval Y false (Γ (Tinv ((c' • (0 : ℂ) + b • (a * u τ₀)) / a))) ∈ ball (0 : MPt) rP
    rw [hv, mem_ball_zero_iff]
    exact b5b_chordConf Γ (canonDir F c (storedMoser Y i false z)) T_hit rP hk_low hk1 hrem
      (storedEval Y false) (storedEval Y true) hEv hIv τ₀ (by linarith) hIE0 hIE1 h0 h1
      b hb0 hb1 _ ((mem_ball_zero_iff.mp htb).trans_le hρT) hdev
  have hK : IsCompact (segment ℝ (0 : ℂ) (a * u τ₀)) := by
    rw [segment_eq_image ℝ]; exact isCompact_Icc.image (by fun_prop)
  have hW := hXc.isOpen_inter_preimage isOpen_ball (isOpen_ball (x := (0 : MPt)) (ε := rP))
  obtain ⟨δ_s, hδ_s, hsub⟩ := hK.exists_thickening_subset_open hW (fun w hw => ⟨hseg hw, himg w hw⟩)
  refine ⟨segment ℝ (0 : ℂ) (a * u τ₀) + ball (0 : ℂ) δ_s, isOpen_ball.add_left,
    (convex_segment _ _).add (convex_ball _ _),
    Set.mem_add.mpr ⟨0, left_mem_segment ℝ 0 _, 0, mem_ball_self hδ_s, add_zero 0⟩,
    Set.mem_add.mpr ⟨a * u τ₀, right_mem_segment ℝ 0 _, 0, mem_ball_self hδ_s, add_zero _⟩,
    fun s hs => ?_⟩
  obtain ⟨p, hp, b, hb', rfl⟩ := Set.mem_add.mp hs
  exact (hsub (mem_thickening_iff.mpr ⟨p, hp, by rw [dist_eq_norm, add_sub_cancel_left]; simpa using hb'⟩)).2

private theorem b5b_dir_lower {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T) (i j : K5Chart) {w : P9Pt}
    (hx : ‖hitBase (P.physicalChart i) w‖ < R) (h3u : ‖w 3‖ < 65 / 64) (h4u : ‖w 4‖ < 65 / 64)
    (h3l : i.2 ≠ j.2 → 1 / 2 < ‖w 3‖) (h4l : i.1 ≠ j.1 → 1 / 2 < ‖w 4‖) :
    1 / 50 < ‖canonDir F (P.physicalChart i) w
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ := by
  let ν : Index := (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
  let d : Point := nullDir (P.physicalChart i) (hitDir w)
  have he := hP.2.2.2.1
  have hf1 : 1 / 2 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1)‖ := by
    by_cases hij : i.2 = j.2
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).1 ≠ p1Hat (P.physicalChart i).1 := by
        rw [he i, he j]; cases h1 : i.2 <;> cases h2 : j.2 <;> simp_all [p1Hat]
      have h := h3l hij; simp [p1Spinor, hne]; linarith
  have hf2 : 1 / 2 < ‖p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖ := by
    by_cases hij : i.1 = j.1
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).2 ≠ p1Hat (P.physicalChart i).2 := by
        rw [he i, he j]; cases h1 : i.1 <;> cases h2 : j.1 <;> simp_all [p1Hat]
      have h := h4l hij; simp [p1Spinor, hne]; linarith
  have hdν : 1 / 4 < ‖d ν‖ := by
    show 1 / 4 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1) *
      p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖
    rw [norm_mul]; nlinarith
  have hd_le : ∀ b : Index, ‖d b‖ ≤ 2 := fun b => by
    have hs1 : ‖p1Spinor (P.physicalChart i).1 (w 3) b.1‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact h3u.le
    have hs2 : ‖p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact h4u.le
    show ‖p1Spinor (P.physicalChart i).1 (w 3) b.1 * p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 2
    rw [norm_mul]
    calc _ ≤ (65 / 64) * (65 / 64) := mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)
      _ ≤ 2 := by norm_num
  have hF := hflow.2.2.2.2.2.2.2.2.2.2.1 (hitBase (P.physicalChart i) w) hx
  have hdiff : ‖canonDir F (P.physicalChart i) w ν - d ν‖ ≤ 2 / 25 := by
    have hmul : canonDir F (P.physicalChart i) w ν - d ν =
        ∑ b : Index, (F (hitBase (P.physicalChart i) w) ν b - (1 : Matrix Index Index ℂ) ν b) * d b := by
      have h1 : d ν = ∑ b : Index, (1 : Matrix Index Index ℂ) ν b * d b :=
        (congrFun (Matrix.one_mulVec d) ν).symm
      show ∑ b : Index, F (hitBase (P.physicalChart i) w) ν b * d b - d ν = _
      rw [h1, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul]
    calc _ ≤ ∑ b : Index, ‖(F (hitBase (P.physicalChart i) w) ν b - (1 : Matrix Index Index ℂ) ν b) * d b‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _b : Index, ((1 / 100 : ℝ) * 2) := Finset.sum_le_sum fun b _ => by
          rw [norm_mul]; exact mul_le_mul (hF ν b).1 (hd_le b) (norm_nonneg _) (by norm_num)
      _ = 2 / 25 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h4 : Fintype.card Index = 4 := by decide
          rw [h4]; norm_num
  have hsub := norm_sub_norm_le (d ν) (canonDir F (P.physicalChart i) w ν)
  rw [norm_sub_rev] at hsub; linarith

private theorem b5b_central_hit_time (hClock1 : T_6_2_an20_clock1)
    {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η m ρ ρX : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (hδ : 0 < δ) (hRd54 : Rd ≤ 5 / 4) (_hδ₁R : δ₁ ≤ R_hit) (hR₁ : R₁ ≤ 65 / 64)
    (hρ : 0 < ρ) (hρT : ρ ≤ T_hit) (hρX : 0 < ρX)
    {Y_base : StoredRayTuple ℂ}
    (hFlat : ∀ i, ∀ z ∈ k5Tube δ Rd ∩ k5Sky, storedMoser Y_base i false z = generationFlatToPhysical z)
    (hTube : ∀ i, ∀ z ∈ k5Tube δ Rd, storedMoser Y_base i false z ∈ launchPhysicalTube δ₁ R₁)
    (hRate : ∀ i, ∀ z ∈ k5Tube δ Rd,
      DifferentiableOn ℂ (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z)) (ball (0 : ℂ) ρX) ∧
      ∀ t ∈ ball (0 : ℂ) ρX,
        ‖an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z) t - 1‖ ≤ 1 / 2)
    (X : K5Chart → P9Pt → ℂ → MPt) (Fu : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) :
    CentralHitTimeStorage (an11Domains δ Rd r rg aff δ₁ R₁ η m)
      (an17Optics Y_base X (an49HypHitTime P.physicalChart F γ ρ Y_base) Fu cu) := by
  intro i j z hM
  obtain ⟨⟨hzSky, hz2, hz4⟩, hOv, ⟨_, htr2, htr4⟩⟩ := hM
  have hzTube : z ∈ k5Tube δ Rd :=
    ⟨by rw [hzSky.1, norm_zero]; exact hδ, by rw [hzSky.2.1, norm_zero]; exact hδ,
     by rw [hzSky.2.2, norm_zero]; exact hδ, hz2, hz4⟩
  have hMz : storedMoser Y_base i false z = generationFlatToPhysical z := hFlat i z ⟨hzTube, hzSky⟩
  have hMt : storedMoser Y_base i false z ∈ launchPhysicalTube δ₁ R₁ := hTube i z hzTube
  have hbase0 : hitBase (P.physicalChart i) (storedMoser Y_base i false z) = 0 := by
    rw [hMz]; ext p; unfold hitBase generationFlatToPhysical
    split_ifs <;> simp [hzSky.1, hzSky.2.1, hzSky.2.2]
  have h3l : i.2 ≠ j.2 → 1 / 2 < ‖storedMoser Y_base i false z 3‖ := by
    intro hne
    have h2ne : z 2 ≠ 0 := hOv.2 hne
    have htr2' : (k5Transition i j z) 2 = (z 2)⁻¹ := by
      by_cases h1 : i.1 = j.1 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, hne, h1]
    rw [htr2', norm_inv] at htr2
    have hinv_lt : (‖z 2‖)⁻¹ < 5 / 4 := lt_of_lt_of_le htr2 hRd54
    have hz2pos : 0 < ‖z 2‖ := norm_pos_iff.mpr h2ne
    have hgt : 4 / 5 < ‖z 2‖ := by
      have hmul := (inv_lt_iff_one_lt_mul₀ hz2pos).mp hinv_lt; linarith
    have h3 : (generationFlatToPhysical z) 3 = -z 2 := rfl
    rw [hMz, h3, norm_neg]; linarith
  have h4l : i.1 ≠ j.1 → 1 / 2 < ‖storedMoser Y_base i false z 4‖ := by
    intro hne
    have h4ne : z 4 ≠ 0 := hOv.1 hne
    have htr4' : (k5Transition i j z) 4 = (z 4)⁻¹ := by
      by_cases h2 : i.2 = j.2 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, hne, h2]
    rw [htr4', norm_inv] at htr4
    have hinv_lt : (‖z 4‖)⁻¹ < 5 / 4 := lt_of_lt_of_le htr4 hRd54
    have hz4pos : 0 < ‖z 4‖ := norm_pos_iff.mpr h4ne
    have hgt : 4 / 5 < ‖z 4‖ := by
      have hmul := (inv_lt_iff_one_lt_mul₀ hz4pos).mp hinv_lt; linarith
    have h4 : (generationFlatToPhysical z) 4 = -z 4 := rfl
    rw [hMz, h4, norm_neg]; linarith
  have hbR : ‖hitBase (P.physicalChart i) (storedMoser Y_base i false z)‖ < R_hit := by
    rw [hbase0, norm_zero]; exact hflow.1
  have hkK : ‖canonDir F (P.physicalChart i) (storedMoser Y_base i false z)‖ < 5 :=
    hflow.2.2.2.2.2.2.2.1 _ _ _ hbR (hMt.2.2.2.1.trans_le (by linarith)) (hMt.2.2.2.2.trans_le (by linarith))
  have hdir_gt : 1 / 50 < ‖canonDir F (P.physicalChart i) (storedMoser Y_base i false z)
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ :=
    b5b_dir_lower hP hflow i j hbR (hMt.2.2.2.1.trans_le hR₁) (hMt.2.2.2.2.trans_le hR₁) h3l h4l
  have hγ0 : an20PhysRay P.physicalChart F γ Y_base i z 0 = 0 := by
    show γ (hitBase _ _) _ 0 = 0
    rw [(hflow.2.2.2.2.2.2.1.2 _ _ hbR hkK).1, hbase0]
  have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart F γ Y_base i z s
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 :=
    ⟨0, mem_ball_self hρ, by rw [hγ0]; rfl⟩
  obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
  have hinj := hflow.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
    (hitBase (P.physicalChart i) (storedMoser Y_base i false z))
    (canonDir F (P.physicalChart i) (storedMoser Y_base i false z)) hbR hkK hdir_gt
  have heps0 : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart F γ Y_base i z s
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) = 0 :=
    hinj _ 0 ((mem_ball_zero_iff.mp he1).trans_le hρT) (by rw [norm_zero]; linarith [hflow.1, hflow.2.1])
      (he2.trans (by change (0 : ℂ) = an20PhysRay P.physicalChart F γ Y_base i z 0 _; rw [hγ0]; rfl))
  have hclk0 := (hClock1 hρX (hRate i z hzTube).1 (hRate i z hzTube).2).1
  show an20ChartUnit Y_base i z * an20Clock1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z)) _ = 0
  rw [heps0, hclk0, mul_zero]

/-! ### Part 5: Domain `r`-shrinking and per-point fresh optics assembly -/

private theorem b5b_hasCommonSkyBuffer {δ Rd r rg aff δ₁ R₁ η m : ℝ}
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrrg : r ≤ rg) (haff : 0 < aff) (hm : 0 < m) :
    HasCommonSkyBuffer (an11Domains δ Rd r rg aff δ₁ R₁ η m) := by
  have hk5o : ∀ d R, IsOpen (k5Tube d R) := fun d R =>
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
          ((isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const).inter
            (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))))
  have hpo : IsOpen (launchPhysicalTube δ₁ R₁) :=
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const).inter
          ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
            (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))))
  have hlo : ∀ i j, IsOpen (launchOverlapCore δ Rd η i j) := fun i j => by
    have h2 : IsOpen {x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} := by
      by_cases h : i.2 = j.2
      · simp [h]
      · simpa [h] using isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (2 : Fin 5)))
    have h4 : IsOpen {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖} := by
      by_cases h : i.1 = j.1
      · simp [h]
      · simpa [h] using isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 5)))
    show IsOpen (k5Tube δ Rd ∩ ({x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} ∩
      {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖}))
    exact (hk5o δ Rd).inter (h2.inter h4)
  refine ⟨hr, hRd, haff, fun _ => hk5o δ Rd, ⟨δ, hδ, fun _ => subset_rfl⟩,
    fun _ _ => subset_rfl, fun _ _ => subset_rfl, fun x hx => ⟨fun _ _ => hx, fun _ => hx,
      fun _ _ hq => ⟨⟨hx, mem_ball_zero_iff.mpr hq⟩,
        ⟨ball_subset_ball hrrg hx, mem_ball_zero_iff.mpr hq⟩,
        fun _ => ⟨hx, mem_ball_zero_iff.mpr hq⟩⟩⟩,
    m, hm, fun s => ⟨isOpen_thickening, ?_, self_subset_thickening hm _,
      fun x hx y hy => mem_thickening_iff.mpr ⟨x, hx, by rwa [Metric.mem_ball] at hy⟩⟩⟩
  cases s with
  | moser _ inv _ => cases inv; exact hk5o δ Rd; exact hpo
  | moserMultiplier _ _ => exact hk5o δ Rd
  | cauchy _ _ => exact hk5o δ Rd
  | contact i j _ => exact hlo i j
  | multiplier i j _ => exact hlo i j
  | hit i j _ => exact hlo i j
  | hitTime i j => exact hlo i j
  | optical i j _ _ _ => exact hlo i j
  | graph _ => exact isOpen_ball.prod isOpen_ball
  | graphBeforeEvaluation _ => exact isOpen_ball.prod isOpen_ball
  | graphDirectionInverse _ _ => exact isOpen_ball.prod isOpen_ball
  | evaluation _ _ => exact isOpen_ball
  | density _ => exact isOpen_ball
  | affine i j _ => exact (hlo i j).prod isOpen_ball

private theorem b5b_storedSkyCore {δ Rd r rg aff δ₁ R₁ η m : ℝ}
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrrg : r ≤ rg) (haff : 0 < aff)
    (hδ₁ : 0 < δ₁) (hR₁ : 1 < R₁) (hη1 : η < 1) :
    ∀ s, StoredSkyCore s ⊆ (an11Domains δ Rd r rg aff δ₁ R₁ η m).core s := by
  have hk5 : ∀ z, CompactModelSky z → z ∈ k5Tube δ Rd := fun z hz =>
    ⟨by simp [hz.1.1, hδ], by simp [hz.1.2.1, hδ], by simp [hz.1.2.2, hδ],
     lt_of_le_of_lt hz.2.1 hRd, lt_of_le_of_lt hz.2.2 hRd⟩
  have hlo : ∀ i j z, CompactModelSkyOverlap i j z → z ∈ launchOverlapCore δ Rd η i j := by
    intro i j z ⟨h1, h2, h3⟩
    refine ⟨hk5 z h1, fun hne => ?_, fun hne => ?_⟩
    · have h2' : (k5Transition i j z) 2 = (z 2)⁻¹ := by
        by_cases h1c : i.1 = j.1 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, hne, h1c]
      have hle : ‖(z 2)⁻¹‖ ≤ 1 := by rw [← h2']; exact h3.2.1
      rw [norm_inv] at hle
      have hge : 1 ≤ ‖z 2‖ := (inv_le_one₀ (norm_pos_iff.mpr (h2.2 hne))).mp hle
      linarith
    · have h4 : (k5Transition i j z) 4 = (z 4)⁻¹ := by
        by_cases h2c : i.2 = j.2 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, hne, h2c]
      have hle : ‖(z 4)⁻¹‖ ≤ 1 := by rw [← h4]; exact h3.2.2
      rw [norm_inv] at hle
      have hge : 1 ≤ ‖z 4‖ := (inv_le_one₀ (norm_pos_iff.mpr (h2.1 hne))).mp hle
      linarith
  intro s x hx
  cases s with
  | moser _ inv _ =>
    cases inv
    · exact hk5 x hx
    · obtain ⟨h0, h1, h2, h3, h4⟩ := hx
      exact ⟨by rw [h0, norm_zero]; exact hδ₁, by rw [h1, norm_zero]; exact hδ₁,
        by rw [h2, norm_zero]; exact hδ₁, h3.trans_lt hR₁, h4.trans_lt hR₁⟩
  | moserMultiplier _ _ => exact hk5 x hx
  | cauchy _ _ => exact hk5 x hx
  | contact i j _ => exact hlo i j x hx
  | multiplier i j _ => exact hlo i j x hx
  | hit i j _ => exact hlo i j x hx
  | hitTime i j => exact hlo i j x hx
  | optical i j _ _ _ => exact hlo i j x hx
  | graph _ => exact ⟨mem_ball_zero_iff.mpr (by rw [hx.1, norm_zero]; exact hr), mem_ball_zero_iff.mpr (hx.2.trans_lt hRd)⟩
  | graphBeforeEvaluation _ =>
    exact ⟨mem_ball_zero_iff.mpr (by rw [hx.1, norm_zero]; exact lt_of_lt_of_le hr hrrg), mem_ball_zero_iff.mpr (hx.2.trans_lt hRd)⟩
  | graphDirectionInverse _ _ =>
    exact ⟨mem_ball_zero_iff.mpr (by rw [hx.1, norm_zero]; exact hr), mem_ball_zero_iff.mpr (hx.2.trans_lt hRd)⟩
  | evaluation _ _ => exact mem_ball_zero_iff.mpr (by rw [hx, norm_zero]; exact hr)
  | density _ => exact mem_ball_zero_iff.mpr (by rw [hx, norm_zero]; exact hr)
  | affine i j _ => exact ⟨hlo i j x.1 hx.1, mem_ball_zero_iff.mpr (by rw [hx.2, norm_zero]; exact haff)⟩

private theorem b5b_parent_mono {δ Rd r r₀ rg aff δ₁ R₁ η m : ℝ} (hrr : r ≤ r₀) (s : StoredRayComponent) :
    (an11Domains δ Rd r rg aff δ₁ R₁ η m).parent s ⊆
      (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).parent s := by
  refine thickening_subset_of_subset m ?_
  cases s with
  | moser _ inv _ => cases inv <;> exact subset_rfl
  | moserMultiplier _ _ => exact subset_rfl
  | cauchy _ _ => exact subset_rfl
  | contact _ _ _ => exact subset_rfl
  | multiplier _ _ _ => exact subset_rfl
  | hit _ _ _ => exact subset_rfl
  | hitTime _ _ => exact subset_rfl
  | optical _ _ _ _ _ => exact subset_rfl
  | graph _ => exact prod_mono (ball_subset_ball hrr) subset_rfl
  | graphBeforeEvaluation _ => exact subset_rfl
  | graphDirectionInverse _ _ => exact prod_mono (ball_subset_ball hrr) subset_rfl
  | evaluation _ _ => exact ball_subset_ball hrr
  | density _ => exact ball_subset_ball hrr
  | affine _ _ _ => exact subset_rfl

private theorem b5b_shrink_launch_clauses {P : GenerationPresentation}
    {δ Rd r r₀ rg aff δ₁ R₁ η m : ℝ} (hr : 0 < r) (hrr : r ≤ r₀)
    {Y : StoredRayTuple ℂ} {physical : RayTuple K5Chart} {g : MetricField}
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {c₀ : K5Chart → K5Chart → P9Pt → ℂ} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hChart : IsLaunchChartNormalization P (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m) Y physical
      ((an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart,
        launchConjugateOverlap Y (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart O₀ φ₀,
        launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier Y φ₀ c₀,
        an49MixSky r₀ (launchPulledSky Y Q₀)
          (an49PulledSkyRep Y (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart O₀ φ₀ Q₀),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0))
    (hAux : IsPrescribedAuxiliaryMetric (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m) Y g)
    (hCen : IsActualCentralStorage (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m) Y
      ((an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart,
        launchConjugateOverlap Y (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart O₀ φ₀,
        launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier Y φ₀ c₀,
        an49MixSky r₀ (launchPulledSky Y Q₀)
          (an49PulledSkyRep Y (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart O₀ φ₀ Q₀),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0))
    (hPush : IsPushedForwardSkies (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m) Y physical
      ((an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart,
        launchConjugateOverlap Y (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart O₀ φ₀,
        launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier Y φ₀ c₀,
        an49MixSky r₀ (launchPulledSky Y Q₀)
          (an49PulledSkyRep Y (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart O₀ φ₀ Q₀),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    let norm : RayTuple K5Chart :=
      (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
        fun _ z => k5AlphaCLM z, an49NormalizedMultiplier Y φ₀ c₀,
        an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    IsLaunchChartNormalization P D Y physical norm ∧
    IsPrescribedAuxiliaryMetric D Y g ∧
    IsActualCentralStorage D Y norm ∧
    IsPushedForwardSkies D Y physical norm := by
  intro D norm
  have hmix : ∀ x ∈ ball (0 : MPt) r, ∀ a b u,
      an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀) x a b u =
        an49MixSky r₀ (launchPulledSky Y Q₀)
          (an49PulledSkyRep Y (an11Domains δ Rd r₀ rg aff δ₁ R₁ η m).chart O₀ φ₀ Q₀) x a b u := by
    intro x hx a b u
    rw [an49MixSky, an49MixSky, b5b_ite_pos hx, b5b_ite_pos (ball_subset_ball hrr hx)]
  obtain ⟨U_p, O_p, φ_p, α_p, c_p, Q_p, t1, t2, t3, t4, t5⟩ := physical
  refine ⟨⟨hChart.1, hChart.2.1, fun x hx => ?_⟩,
    fun x hx => hAux x (ball_subset_ball hrr hx),
    ⟨hCen.1, hCen.2.1, hCen.2.2.1, hCen.2.2.2.1, fun i q hq => ?_, hCen.2.2.2.2.2.1, hCen.2.2.2.2.2.2⟩,
    fun x hx a b u => ?_⟩
  · have hc := hChart.2.2 x (ball_subset_ball hrr hx)
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun i q hq => ?_⟩
    have hci := hc.2.2.2.2 i q hq
    refine ⟨hci.1, ?_, hci.2.2⟩
    rw [hmix x hx]; exact hci.2.1
  · have hc := hCen.2.2.2.2.1 i q hq
    show AtlasInChart _ (an49MixSky r _ _ 0 _ _ _) i ∧ atlasCoord _ (an49MixSky r _ _ 0 _ _ _) i = _
    rw [hmix 0 (mem_ball_self hr)]; exact hc
  · have hp := hPush x (ball_subset_ball hrr hx) a b u
    obtain ⟨j, z, hz, hold, hco, hsame⟩ := hp
    refine ⟨j, z, hz, hold, hco, ?_⟩
    show AtlasSame _ _ (an49MixSky r _ _ x a b u) (j, z)
    rw [hmix x hx]; exact hsame

private theorem b5b_fresh_optics_pointwise
    (hitAtlas : T_4_2_hit_atlas_core) (est : T_4_2_hit_estimates)
    (sbr : T_4_2_sky_branch) (hSkyKod : T_4_2_sky_kodaira)
    (hClock1 : T_6_2_an20_clock1) (hTimeClock : T_6_2_an32_time_clock)
    (hSkyHit : T_6_2_an35_sky_hit) (hVel : T_6_2_an46_hvel)
    {P : GenerationPresentation} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η m ρ ρX ρE : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (htr : IsHitTransition F γ T_hit R_hit P.physicalChart
      (hitTransition F γ T_hit R_hit P.physicalChart))
    (hδ₁ : 0 < δ₁) (hR₁ : R₁ ≤ 65 / 64) (hδ₁R : δ₁ ≤ R_hit) (h18 : 18 * δ₁ < R_hit / 5)
    (h5076 : 5076 * δ₁ ≤ T_hit) (hρ : ρ = 200 * δ₁) (hρX : ρX = 600 * δ₁)
    (hρXT : ρX ≤ T_hit) (h2503 : 2503 * δ₁ < ρE / 600) (hrE : r ≤ ρE / 100)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    {Y_base : StoredRayTuple ℂ}
    {F_0 : K5Chart → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {M_jac : K5Chart → P9Pt → ℂ → Fin 2 → Fin 2 → ℂ}
    (hTSG : ∀ i, ∀ w ∈ launchPhysicalTube δ₁ R₁,
      ∃ ef fr : Fin 2 → P9Pt,
        IsTangentSkyGraph
          (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
          (hitTransition F γ T_hit R_hit P.physicalChart)
          (hilbertForm g F P.physicalChart) (skyFamily F γ T_hit R_hit P.physicalChart)
          i w (P.physicalChart i).1 (P.physicalChart i).2
          (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w))
          (an49Lab F γ (P.physicalChart i) w) ef fr (ball (0 : ℂ) (4 * δ₁)) (M_jac i w))
    (hFund : ∀ i, ∀ w ∈ launchPhysicalTube δ₁ R₁, ∀ a_u : ℂ, a_u ≠ 0 →
      IsOpticalFundamentalOn (ball (0 : ℂ) (2 * ‖a_u‖ * δ₁))
        (opticalPotential (fun u => M_jac i w
          (an32Time (fun t => Y_base (.density false) (storedEval Y_base false
            (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w) t))) ρX a_u u)))
        (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i w (u / a_u) * !![(1 : ℂ), 0; 0, a_u]))
    (hDensA : ∀ i, ∀ w ∈ launchPhysicalTube δ₁ R₁, ∀ t ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => Y_base (.density false) (storedEval Y_base false
        (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w) s))) t)
    (hEvA : ∀ y ∈ ball (0 : MPt) ρE, DifferentiableAt ℂ (storedEval Y_base false) y ∧
      DifferentiableAt ℂ (storedEval Y_base true) (storedEval Y_base false y) ∧
      storedEval Y_base true (storedEval Y_base false y) = y ∧
      ‖storedEval Y_base false y‖ ≤ 2 * ‖y‖ ∧
      ‖storedEval Y_base false y - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
      ‖storedEval Y_base true y - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
      ‖Y_base (.density false) y ^ 2 - 1‖ ≤ ‖y‖ / ρE)
    (hσne : ∀ x, Y_base (.density false) x ≠ 0)
    (hV : ∀ i, ∀ z ∈ k5Tube δ Rd,
      storedMoser Y_base i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      AnalyticAt ℂ (storedMoser Y_base i false) z ∧
      AnalyticAt ℂ (storedMoser Y_base i true) (storedMoser Y_base i false z) ∧
      DifferentiableAt ℂ (fun z' : P9Pt => Y_base (.moserMultiplier i false) z') z)
    (hopen : ∀ i, IsOpen ((an11Domains δ Rd r rg aff δ₁ R₁ η m).chart i))
    (hP : IsPrescribedMoser P (hilbertForm g F P.physicalChart)
      (an11Domains δ Rd r rg aff δ₁ R₁ η m) Y_base)
    (hPush : ∀ x ∈ ball (0 : MPt) r, ∀ (a b : Bool) (u : ℂ × ℂ),
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
      let O₀ := fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m)
      let φ₀ := hitTransition F γ T_hit R_hit P.physicalChart
      let Q₀ := skyFamily F γ T_hit R_hit P.physicalChart
      let old := b5bPhysSky Y_base Q₀ x a b u
      ∃ j, ∃ z ∈ D.chart j, AtlasInChart O₀ old j ∧
        atlasCoord φ₀ old j = storedMoser Y_base j false z ∧
        AtlasSame (launchConjugateOverlap Y_base D.chart O₀ φ₀) (launchConjugateTransition Y_base φ₀)
          (an49MixSky r (launchPulledSky Y_base Q₀) (an49PulledSkyRep Y_base D.chart O₀ φ₀ Q₀) x a b u)
          (j, z))
    (hConjEq : ∀ i j, ∀ z ∈ launchConjugateOverlap Y_base (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
        (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
        (hitTransition F γ T_hit R_hit P.physicalChart) i j,
      launchConjugateTransition Y_base (hitTransition F γ T_hit R_hit P.physicalChart) i j z =
        storedPoint Y_base i j z ∧
      an49NormalizedMultiplier Y_base (hitTransition F γ T_hit R_hit P.physicalChart)
        (hitContactScale F γ T_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart)) i j z =
        Y_base (.multiplier i j false) z ∧
      Y_base (.multiplier i j false) z ≠ 0) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    let O₀ := fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m)
    let φ₀ := hitTransition F γ T_hit R_hit P.physicalChart
    let c₀ := hitContactScale F γ T_hit P.physicalChart φ₀
    let Q₀ := skyFamily F γ T_hit R_hit P.physicalChart
    let X := an20Ray P.physicalChart F γ Y_base ρX
    let τ := an49HypHitTime P.physicalChart F γ ρ Y_base
    let Fu : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ := fun i _ z u =>
      !![(1 : ℂ), 0; 0, (an20ChartUnit Y_base i z)⁻¹] *
        F_0 i (storedMoser Y_base i false z) (u / an20ChartUnit Y_base i z) *
        !![(1 : ℂ), 0; 0, an20ChartUnit Y_base i z]
    let cu : K5Chart → K5Chart → P9Pt → ℂˣ := fun i j z =>
      if h : Y_base (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
    let Y := an17Optics Y_base X τ Fu cu
    let norm : RayTuple K5Chart :=
      (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
        fun _ z => k5AlphaCLM z, an49NormalizedMultiplier Y φ₀ c₀,
        an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    IsLaunchFreshStoredOptics P D Y norm g := by
  intro D O₀ φ₀ c₀ Q₀ X τ Fu cu Y norm
  have hatlas : IsHoloAtlas 5 (fun i => canonChart R_hit (P.physicalChart i)) O₀ φ₀ :=
    hitAtlas g F γ ρ₀ R_hit 5 T_hit R_hit T_hit K5Chart P.physicalChart φ₀
      hflow hflow.1 le_rfl hflow.2.1 le_rfl htr
  have ⟨_, _, hmos⟩ := hP
  have left : ∀ k, ∀ v ∈ D.chart k, storedMoser Y_base k true (storedMoser Y_base k false v) = v :=
    fun k v hv => (hmos k v hv).2.2.1
  have hin_all := b5b_hin_of_pushed hatlas left hPush
  have hρE_pos : 0 < ρE := by linarith
  have h18E : 18 * δ₁ ≤ ρE := by linarith
  have h4ρX : 4 * δ₁ ≤ ρX := by linarith
  have h5ρ : 5 / 4 * δ₁ ≤ ρ := by linarith
  have hρT : ρ ≤ T_hit := by linarith
  have hρX0 : 0 < ρX := by linarith
  refine b5b_freshOptics_of_facts (P := P) (D := D) (Y := Y_base) (X := X) (τ := τ) (Fm := Fu) (cu := cu)
    (S := norm) (g := g) ?_
  intro i j z hz
  have hz' : z ∈ launchConjugateOverlap Y_base D.chart O₀ φ₀ i j := hz
  have hzV : z ∈ D.chart i := hz'.1
  obtain ⟨htube, hMfA, hMiA, hμd⟩ := hV i z hzV
  have hμi : Y_base (.moserMultiplier i false) z ≠ 0 :=
    left_ne_zero_of_mul_eq_one (hmos i z hzV).2.2.2.2.1
  have ha : an20ChartUnit Y_base i z ≠ 0 := mul_ne_zero (b5b_sign_ne i) hμi
  have ha0 : 0 < ‖an20ChartUnit Y_base i z‖ := norm_pos_iff.mpr ha
  set w := storedMoser Y_base i false z
  have hcc0 := hcanon (P.physicalChart i) htube
  have hwc : w ∈ canonChart R_hit (P.physicalChart i) := ⟨hcc0.1.trans_le hδ₁R, hcc0.2.1, hcc0.2.2⟩
  have hlab_all := b5b_ray_lab_bounds est hflow (P.physicalChart i) hwc hcc0.1 h18
    (htube.2.2.2.1.le.trans hR₁) (htube.2.2.2.2.le.trans hR₁)
  obtain ⟨ef, fr, hphys0⟩ := hTSG i w htube
  let A : Bool := !(P.physicalChart i).1
  let Bb : Bool := !(P.physicalChart i).2
  have he : P.physicalChart i = (!A, !Bb) := Prod.ext (Bool.not_not _).symm (Bool.not_not _).symm
  have hphys : IsTangentSkyGraph O₀ φ₀ (hilbertForm g F P.physicalChart) Q₀ i w (!A) (!Bb)
      (an20PhysRay P.physicalChart F γ Y_base i z) (an49Lab F γ (P.physicalChart i) w) ef fr
      (ball (0 : ℂ) (4 * δ₁)) (M_jac i w) := by
    dsimp only [A, Bb]; rw [Bool.not_not, Bool.not_not]; exact hphys0
  -- Rate bounds on ball 0 ρX (≤ 1 / 300!)
  have hray_norm : ∀ t ∈ ball (0 : ℂ) ρX, ‖an20PhysRay P.physicalChart F γ Y_base i z t‖ ≤ 2503 * δ₁ := by
    intro t ht
    have ht' : ‖t‖ < ρX := mem_ball_zero_iff.mp ht
    have hest := est g F γ ρ₀ R_hit 5 T_hit hflow
    have hk3 := hest.1 (P.physicalChart i) w hwc.1 hwc.2.1 hwc.2.2
    have hpos := hest.2.1 _ _ t hwc.1 hk3.2.2 (ht'.trans_le hρXT)
    have e : an20PhysRay P.physicalChart F γ Y_base i z t =
        hitBase (P.physicalChart i) w + t • canonDir F (P.physicalChart i) w +
        (an20PhysRay P.physicalChart F γ Y_base i z t - hitBase (P.physicalChart i) w -
          t • canonDir F (P.physicalChart i) w) := by abel
    have h1 : ‖an20PhysRay P.physicalChart F γ Y_base i z t‖ ≤
        ‖hitBase (P.physicalChart i) w‖ + ‖t‖ * ‖canonDir F (P.physicalChart i) w‖ + ‖t‖ / 100 := by
      rw [e]; calc _ ≤ ‖hitBase (P.physicalChart i) w + t • canonDir F (P.physicalChart i) w‖ +
            ‖an20PhysRay P.physicalChart F γ Y_base i z t - hitBase (P.physicalChart i) w -
              t • canonDir F (P.physicalChart i) w‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) hpos
        _ = _ := by rw [norm_smul]
    have h2 : ‖t‖ * ‖canonDir F (P.physicalChart i) w‖ ≤ ρX * (104 / 25) :=
      mul_le_mul ht'.le hk3.1 (norm_nonneg _) hρX0.le
    linarith [hcc0.1]
  have hRate300 : ∀ t ∈ ball (0 : ℂ) ρX,
      ‖an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z) t - 1‖ ≤ 1 / 300 := by
    intro t ht
    have hn := hray_norm t ht
    have hγE : an20PhysRay P.physicalChart F γ Y_base i z t ∈ ball (0 : MPt) ρE :=
      mem_ball_zero_iff.mpr (by linarith)
    have hE2 := (hEvA _ hγE).2.2.2.1
    have hEE : storedEval Y_base false (an20PhysRay P.physicalChart F γ Y_base i z t) ∈ ball (0 : MPt) ρE :=
      mem_ball_zero_iff.mpr (by linarith)
    have hdb := (hEvA _ hEE).2.2.2.2.2.2
    have hdiv : ‖storedEval Y_base false (an20PhysRay P.physicalChart F γ Y_base i z t)‖ / ρE ≤ 1 / 300 :=
      (div_le_iff₀ hρE_pos).mpr (by linarith)
    exact hdb.trans hdiv
  have hRate5 : ∀ t ∈ ball (0 : ℂ) ρX,
      ‖an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z) t - 1‖ ≤ 1 / 2 :=
    fun t ht => (hRate300 t ht).trans (by norm_num)
  have hRateD : DifferentiableOn ℂ (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z))
      (ball (0 : ℂ) ρX) := fun t ht => ((hDensA i w htube t ht).pow 2).differentiableAt.differentiableWithinAt
  -- Clock & normalized ray domain Ub = ball 0 (2 * ‖a‖ * δ₁)
  set Ub : Set ℂ := ball (0 : ℂ) (2 * ‖an20ChartUnit Y_base i z‖ * δ₁)
  let time : ℂ → ℂ := an32Time (fun t => Y_base (.density false) (storedEval Y_base false
    (an20PhysRay P.physicalChart F γ Y_base i z t))) ρX (an20ChartUnit Y_base i z)
  obtain ⟨hUbo, hUbc, h0Ub, htime0, _, hmap, htdiff, htne, _, hτ_in⟩ :=
    hTimeClock (Φ := fun t => Y_base (.density false) (storedEval Y_base false
      (an20PhysRay P.physicalChart F γ Y_base i z t))) ha hδ₁ h4ρX (hDensA i w htube) hRate5
  -- Landing root t₀
  obtain ⟨_, hMM, ht₀_mem, hΓ1⟩ :=
    b5b_hypTime_landing est hflow htr (fun l y hy => (hV l y hy).1) hcanon hδ₁R left h5ρ hρT hz'
  set t₀ := Classical.epsilon (fun t : ℂ => t ∈ ball (0 : ℂ) ρ ∧
    an20PhysRay P.physicalChart F γ Y_base i z t
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0)
  have hτUb : τ i j z ∈ Ub := hτ_in t₀ ht₀_mem
  -- Differentiability of X i z on Ub and w_norm = -an49Lab ∘ time on Ub
  have hXdiff : DifferentiableOn ℂ (X i z) Ub := by
    intro u hu
    have htu : time u ∈ ball (0 : ℂ) (4 * δ₁) := hmap hu
    have htX : time u ∈ ball (0 : ℂ) ρX := ball_subset_ball h4ρX htu
    have hγE : an20PhysRay P.physicalChart F γ Y_base i z (time u) ∈ ball (0 : MPt) ρE :=
      mem_ball_zero_iff.mpr (by linarith [hray_norm _ htX])
    have hest := est g F γ ρ₀ R_hit 5 T_hit hflow
    have hk3 := hest.1 (P.physicalChart i) w hwc.1 hwc.2.1 hwc.2.2
    have hΓa : AnalyticAt ℂ (an20PhysRay P.physicalChart F γ Y_base i z) (time u) :=
      AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
        (f := fun s : ℂ => (hitBase (P.physicalChart i) w, canonDir F (P.physicalChart i) w, s))
        (hflow.2.2.2.2.2.2.2.2.2.1 _ ⟨hwc.1, hk3.2.2, (mem_ball_zero_iff.mp htX).trans_le hρXT⟩)
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    exact DifferentiableAt.comp_differentiableWithinAt (g := storedEval Y_base false) u
      (hEvA _ hγE).1 (DifferentiableAt.comp_differentiableWithinAt
        (g := an20PhysRay P.physicalChart F γ Y_base i z) u hΓa.differentiableAt (htdiff u hu))
  have hlab_d : DifferentiableOn ℂ (an49Lab F γ (P.physicalChart i) w) (ball (0 : ℂ) (4 * δ₁)) :=
    fun s hs => (hlab_all s hs).1.differentiableAt.differentiableWithinAt
  have hw_norm_diff : DifferentiableOn ℂ (fun u => -an49Lab F γ (P.physicalChart i) w (time u)) Ub :=
    (hlab_d.comp htdiff hmap).neg
  have hIE_Ub : ∀ u ∈ Ub, storedEval Y_base true (X i z u) =
      an20PhysRay P.physicalChart F γ Y_base i z (time u) := by
    intro u hu
    have htu : time u ∈ ball (0 : ℂ) ρX := ball_subset_ball h4ρX (hmap hu)
    have hn := hray_norm (time u) htu
    have hγE : an20PhysRay P.physicalChart F γ Y_base i z (time u) ∈ ball (0 : MPt) ρE :=
      mem_ball_zero_iff.mpr (by linarith)
    exact (hEvA _ hγE).2.2.1
  have hα₀_diff : DifferentiableAt ℂ (hilbertForm g F P.physicalChart i) w := by
    have hhb : DifferentiableAt ℂ (hitBase (P.physicalChart i)) w := by
      rw [differentiableAt_pi]; intro p; unfold hitBase
      split_ifs <;> fun_prop
    have hnd : DifferentiableAt ℂ (fun u : P9Pt => nullDir (P.physicalChart i) (u 3, u 4)) w := by
      rw [differentiableAt_pi]; intro p
      have hs : ∀ (a : Bool) (q : SpinIndex) (s : ℂ), DifferentiableAt ℂ (fun t => p1Spinor a t q) s := by
        intro a q s; unfold p1Spinor; split_ifs <;> fun_prop
      have hl3 : DifferentiableAt ℂ (fun u : P9Pt => u 3) w := differentiableAt_pi.mp differentiableAt_id 3
      have hl4 : DifferentiableAt ℂ (fun u : P9Pt => u 4) w := differentiableAt_pi.mp differentiableAt_id 4
      exact ((hs _ p.1 (w 3)).comp w hl3).mul ((hs _ p.2 (w 4)).comp w hl4)
    have hdK : DifferentiableAt ℂ (canonDir F (P.physicalChart i)) w := by
      have hf : canonDir F (P.physicalChart i) = fun u => (F (hitBase (P.physicalChart i) u)).mulVec
          (nullDir (P.physicalChart i) (u 3, u 4)) := rfl
      rw [hf, differentiableAt_pi]; intro m
      simp only [Matrix.mulVec, dotProduct]
      refine DifferentiableAt.fun_sum fun b _ => ?_
      have h1 := ((hflow.2.2.2.2.2.1.2 _ (mem_ball_zero_iff.mpr hwc.1)).1 m b).differentiableAt.comp w hhb
      exact h1.mul (differentiableAt_pi.mp hnd b)
    have hcov : ∀ q : Index, DifferentiableAt ℂ (fun u => hilbertCovec g F (P.physicalChart i) u q) w := by
      intro q; unfold hilbertCovec
      refine DifferentiableAt.fun_sum fun p _ => ?_
      have h1 := differentiableAt_pi.mp hdK p
      have h2 := ((hflow.2.2.2.2.1 _ (lt_trans hwc.1 hflow.2.2.1)).1 p q).differentiableAt.comp w hhb
      exact h1.mul h2
    have hfun : hilbertForm g F P.physicalChart i =
        fun u => ∑ q : Index, hilbertCovec g F (P.physicalChart i) u q • hitCoordCLM (P.physicalChart i) q := rfl
    rw [hfun]
    exact DifferentiableAt.fun_sum fun q _ => (hcov q).smul_const (hitCoordCLM (P.physicalChart i) q)
  have htsg_norm : IsTangentSkyGraph (launchConjugateOverlap Y_base D.chart O₀ φ₀)
      (launchConjugateTransition Y_base φ₀) (fun _ z' => k5AlphaCLM z')
      (an49MixSky D.pointRadius (launchPulledSky Y_base Q₀) (an49PulledSkyRep Y_base D.chart O₀ φ₀ Q₀))
      i z A Bb (X i z) (fun u => -an49Lab F γ (P.physicalChart i) w (time u))
      (fun k => fderiv ℂ (storedMoser Y_base i true) w (ef k))
      (fun k => fderiv ℂ (storedMoser Y_base i true) w (fr k)) Ub (M_jac i w ∘ time) :=
    b5b_normalized_tsg_offshell hP hatlas hphys hUbo hmap htdiff htne hzV (hopen i) hMfA hMiA hμd
      hα₀_diff hXdiff hw_norm_diff hIE_Ub (fun _ _ => (neg_neg _).symm)
      (fun u hu hb w' => by
        have h := hin_all (X i z u) hb A Bb w'
        have heq : b5bPhysSky Y_base Q₀ (X i z u) A Bb w' =
            Q₀ (an20PhysRay P.physicalChart F γ Y_base i z (time u)) (!A) (!Bb) (-w') := by
          show Q₀ (storedEval Y_base true (X i z u)) (!A) (!Bb) (-w'.1, -w'.2) = _
          rw [hIE_Ub u hu]; rfl
        rwa [heq] at h)
      (fun u hu => by
        have hs := hmap hu
        exact hSkyHit.2.2.1 hflow hflow.1 le_rfl hflow.2.1 le_rfl P.physicalChart
          (O₀ := O₀) (fun _ _ => rfl) i (!A) (!Bb) he
          (lt_trans (hlab_all _ hs).2.1 h18)
          (w := -an49Lab F γ (P.physicalChart i) w (time u))
          (by simpa using (hlab_all _ hs).2.2.1) (by simpa using (hlab_all _ hs).2.2.2))
  -- Endpoint identities h5, h6
  have hΓ0 : an20PhysRay P.physicalChart F γ Y_base i z 0 = hitBase (P.physicalChart i) w := by
    have hk := hflow.2.2.2.2.2.2.2.1 (P.physicalChart i) (hitBase (P.physicalChart i) w) (hitDir w)
      hwc.1 hwc.2.1 hwc.2.2
    exact (hflow.2.2.2.2.2.2.1.2 _ _ hwc.1 hk).1
  have h5 : storedEval Y_base true (X i z 0) = hitBase (P.physicalChart i) w := by
    rw [hIE_Ub 0 h0Ub]; dsimp only [time]; rw [htime0, hΓ0]
  have htime_τ : time (τ i j z) = t₀ := by
    have ht₀_3 : t₀ ∈ ball (0 : ℂ) (ρX / 3) := ball_subset_ball (by linarith) ht₀_mem
    have hclk := (hClock1 hρX0 hRateD hRate5).2.2.2.2.2 t₀ ht₀_3
    show an20ClockInv1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z)) ρX
      (an20ChartUnit Y_base i z * an20Clock1 _ t₀ / an20ChartUnit Y_base i z) = t₀
    rw [mul_div_cancel_left₀ _ ha]; exact hclk.2
  have h6 : storedEval Y_base true (X i z (τ i j z)) =
      hitBase (P.physicalChart j) (storedMoser Y_base j false (launchConjugateTransition Y_base φ₀ i j z)) := by
    rw [hIE_Ub (τ i j z) hτUb, htime_τ, hΓ1]
  -- h7 ray equation on Ub
  have h7 : ∀ u ∈ Ub, ∀ v : MPt,
      metricPair (generationAuxMetric Y_base g (X i z u)) (deriv (X i z) u) v =
        skyKod (launchConjugateTransition Y_base φ₀) (fun _ z' => k5AlphaCLM z')
          (an49MixSky D.pointRadius (launchPulledSky Y_base Q₀) (an49PulledSkyRep Y_base D.chart O₀ φ₀ Q₀))
          (X i z u) v A Bb (-an49Lab F γ (P.physicalChart i) w (time u)) i := fun u hu v =>
    b5b_rayEquation_offshell sbr est hSkyKod hSkyHit hTimeClock hVel hflow htr hatlas hP hopen
      hin_all (fun y hy => ⟨(hEvA y hy).1, (hEvA y hy).2.1, (hEvA y hy).2.2.1⟩) hσne
      (fun l y hy => (hV l y hy).1) hcanon hδ₁ h4ρX hδ₁R hR₁ h18 h18E h5076 hz' hMfA hMiA
      (fun s hs => ⟨hDensA i w htube s hs, hRate5 s hs⟩) he hphys
      (fun s hs => ⟨(hlab_all s hs).2.2.1, (hlab_all s hs).2.2.2⟩) hu v
  -- h8, hφ, h9
  obtain ⟨hφeq, hceq, hmulne⟩ := hConjEq i j z hz'
  have h8 : (cu i j z : ℂ) = an49NormalizedMultiplier Y_base φ₀ c₀ i j z := by
    rw [hceq]; simp [cu, hmulne]
  have h9 : ∀ s, Y_base (.contact i j s) z =
      atlasCoord (launchConjugateTransition Y_base φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y_base Q₀) (an49PulledSkyRep Y_base D.chart O₀ φ₀ Q₀)
          (X i z (τ i j z)) A Bb (-an49Lab F γ (P.physicalChart i) w (time (τ i j z)))) j s := by
    have hps_τ : b5bPhysSky Y_base Q₀ (X i z (τ i j z)) A Bb
        (-an49Lab F γ (P.physicalChart i) w (time (τ i j z))) =
        Q₀ (an20PhysRay P.physicalChart F γ Y_base i z (time (τ i j z))) (!A) (!Bb)
          (an49Lab F γ (P.physicalChart i) w (time (τ i j z))) := by
      unfold b5bPhysSky
      rw [hIE_Ub (τ i j z) hτUb]
      simp
    have hpt_τ := hphys.2.2.2.2.2.2 (time (τ i j z)) (hmap hτUb)
    exact b5b_hit_contact (r := D.pointRadius) hatlas left i j z hz'
      (fun hb => hin_all _ hb A Bb _)
      (by rw [hps_τ]; exact hpt_τ.1) (by rw [hps_τ]; exact hpt_τ.2.1) hφeq
  -- Confinement (clause 16)
  have hConf : ‖storedEval Y_base false (hitBase (P.physicalChart i) w)‖ < r / 2 →
      ‖storedEval Y_base false (hitBase (P.physicalChart j)
        (storedMoser Y_base j false (launchConjugateTransition Y_base φ₀ i j z)))‖ < r / 2 →
      ∃ U' : Set ℂ, IsOpen U' ∧ Convex ℝ U' ∧ (0 : ℂ) ∈ U' ∧ τ i j z ∈ U' ∧
        ∀ u ∈ U', X i z u ∈ ball (0 : MPt) r := by
    intro h0r h1r
    have hXc : ContinuousOn (an20Ray P.physicalChart F γ Y_base ρX i z)
        (ball (0 : ℂ) (‖an20ChartUnit Y_base i z‖ * ρX / 2)) := by
      intro u hu
      have hdiv : u / an20ChartUnit Y_base i z ∈ ball (0 : ℂ) (ρX / 2) := by
        rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ ha0]; exact (mem_ball_zero_iff.mp hu).trans_le (by linarith)
      have hclk := hClock1 hρX0 hRateD hRate5
      let t_u : ℂ := an20ClockInv1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z))
        ρX (u / an20ChartUnit Y_base i z)
      have hT_a : AnalyticAt ℂ (fun s => an20ClockInv1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z))
          ρX (s / an20ChartUnit Y_base i z)) u :=
        AnalyticAt.comp (g := an20ClockInv1 _ ρX) (f := fun s => s / an20ChartUnit Y_base i z)
          (hclk.2.2.2.1 _ hdiv) (analyticAt_id.div analyticAt_const ha)
      have ht_mem : t_u ∈ ball (0 : ℂ) ρX := (hclk.2.2.2.2.1 _ hdiv).1
      have hγE : an20PhysRay P.physicalChart F γ Y_base i z t_u ∈ ball (0 : MPt) ρE :=
        mem_ball_zero_iff.mpr (by linarith [hray_norm t_u ht_mem])
      have hest := est g F γ ρ₀ R_hit 5 T_hit hflow
      have hk3 := hest.1 (P.physicalChart i) w hwc.1 hwc.2.1 hwc.2.2
      have hΓa : AnalyticAt ℂ (an20PhysRay P.physicalChart F γ Y_base i z) t_u :=
        AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
          (f := fun s : ℂ => (hitBase (P.physicalChart i) w, canonDir F (P.physicalChart i) w, s))
          (hflow.2.2.2.2.2.2.2.2.2.1 _ ⟨hwc.1, hk3.2.2, (mem_ball_zero_iff.mp ht_mem).trans_le hρXT⟩)
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hcomp : ContinuousAt (fun s => storedEval Y_base false
          (an20PhysRay P.physicalChart F γ Y_base i z
            (an20ClockInv1 (an20Rate Y_base (an20PhysRay P.physicalChart F γ Y_base i z))
              ρX (s / an20ChartUnit Y_base i z)))) u :=
        ContinuousAt.comp (g := storedEval Y_base false) (hEvA _ hγE).1.continuousAt
          (ContinuousAt.comp (g := an20PhysRay P.physicalChart F γ Y_base i z)
            hΓa.continuousAt hT_a.continuousAt)
      exact hcomp.continuousWithinAt
    have hEv_r : ∀ y : MPt, ‖y‖ < r → ‖storedEval Y_base false y - y‖ ≤ ‖y‖ / 100 := fun y hy => by
      have hyE : y ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith)
      have hq := (hEvA y hyE).2.2.2.2.1
      have hle : ‖y‖ ^ 2 / ρE ≤ ‖y‖ / 100 := by
        rw [div_le_div_iff₀ hρE_pos (by norm_num : (0 : ℝ) < 100)]; nlinarith [norm_nonneg y]
      exact hq.trans hle
    have hIv_r : ∀ y : MPt, ‖y‖ < r → ‖storedEval Y_base true y - y‖ ≤ ‖y‖ / 100 := fun y hy => by
      have hyE : y ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr (by linarith)
      have hq := (hEvA y hyE).2.2.2.2.2.1
      have hle : ‖y‖ ^ 2 / ρE ≤ ‖y‖ / 100 := by
        rw [div_le_div_iff₀ hρE_pos (by norm_num : (0 : ℝ) < 100)]; nlinarith [norm_nonneg y]
      exact hq.trans hle
    have hIE0' : storedEval Y_base true (storedEval Y_base false (an20PhysRay P.physicalChart F γ Y_base i z 0)) =
        an20PhysRay P.physicalChart F γ Y_base i z 0 :=
      (hEvA _ (mem_ball_zero_iff.mpr (by linarith [hray_norm 0 (mem_ball_self hρX0)]))).2.2.1
    have hIE1' : storedEval Y_base true (storedEval Y_base false (an20PhysRay P.physicalChart F γ Y_base i z t₀)) =
        an20PhysRay P.physicalChart F γ Y_base i z t₀ :=
      (hEvA _ (mem_ball_zero_iff.mpr (by linarith [hray_norm t₀ (ball_subset_ball (by linarith) ht₀_mem)]))).2.2.1
    exact b5b_confinement est hClock1 hflow P.physicalChart htube hcanon hδ₁R hR₁ hρX0 hρXT hμi
      hRateD hRate300 hXc hEv_r hIv_r (ball_subset_ball (by linarith) ht₀_mem) hIE0' hIE1'
      (by rwa [hΓ0]) (by rwa [hΓ1])
  -- Assemble AN17OpticsAnalyticFacts (intersecting with U' when both endpoints are < r/2)
  have h4F : IsOpticalFundamentalOn Ub (opticalPotential (M_jac i w ∘ time)) (Fu i j z) :=
    hFund i w htube (an20ChartUnit Y_base i z) ha
  by_cases hsmall :
      ‖storedEval Y_base false (hitBase (P.physicalChart i) w)‖ < r / 2 ∧
      ‖storedEval Y_base false (hitBase (P.physicalChart j)
        (storedMoser Y_base j false (launchConjugateTransition Y_base φ₀ i j z)))‖ < r / 2
  · obtain ⟨U', hU'o, hU'c, h0U', hτU', hU'in⟩ := hConf hsmall.1 hsmall.2
    have hVo : IsOpen (Ub ∩ U') := hUbo.inter hU'o
    have hVc : Convex ℝ (Ub ∩ U') := hUbc.inter hU'c
    refine ⟨A, Bb, fun u => -an49Lab F γ (P.physicalChart i) w (time u),
      fun k => fderiv ℂ (storedMoser Y_base i true) w (ef k),
      fun k => fderiv ℂ (storedMoser Y_base i true) w (fr k), Ub ∩ U', M_jac i w ∘ time,
      ⟨htsg_norm.1, htsg_norm.2.1, hVo, htsg_norm.2.2.2.1.mono inter_subset_left,
        htsg_norm.2.2.2.2.1.mono inter_subset_left, htsg_norm.2.2.2.2.2.1.mono inter_subset_left,
        fun u hu => htsg_norm.2.2.2.2.2.2 u hu.1⟩,
      ⟨hτUb, hτU'⟩, hVc.isPreconnected,
      ⟨hVo, ⟨h0Ub, h0U'⟩, h4F.2.2.1, fun s hs => h4F.2.2.2 s hs.1⟩,
      h5, h6, fun s hs => h7 s hs.1, h8, h9, hφeq, hσne _, hσne _,
      fun _ _ => ⟨hVc, fun u hu => hU'in u hu.2⟩⟩
  · exact ⟨A, Bb, fun u => -an49Lab F γ (P.physicalChart i) w (time u),
      fun k => fderiv ℂ (storedMoser Y_base i true) w (ef k),
      fun k => fderiv ℂ (storedMoser Y_base i true) w (fr k), Ub, M_jac i w ∘ time,
      htsg_norm, hτUb, hUbc.isPreconnected, h4F, h5, h6, h7, h8, h9, hφeq, hσne _, hσne _,
      fun h0' h1' => absurd ⟨h0', h1'⟩ hsmall⟩

/-! ### Part 6: Main assembly (`S_5_9_offshell_fresh_optics_v1_v1`) -/

private theorem b5b_open_eta_sub {k : ℕ} {U₀ : Set (GenerationParam k)}
    (hKcl : IsCompact (closure U₀)) {Ω : Set (GenerationParam k × ℂ)}
    (hΩ : IsOpen Ω) (hCΩ : closure U₀ ×ˢ {(0 : ℂ)} ⊆ Ω) :
    ∃ η_m : ℝ, 0 < η_m ∧ U₀ ×ˢ ball (0 : ℂ) η_m ⊆ Ω := by
  obtain ⟨u, v, _, hvo, hCu, h0v, huv⟩ := generalized_tube_lemma hKcl isCompact_singleton hΩ hCΩ
  obtain ⟨η_m, hη_m, hv⟩ := Metric.isOpen_iff.mp hvo 0 (h0v (mem_singleton 0))
  exact ⟨η_m, hη_m, fun ⟨p, ε⟩ ⟨hp, hε⟩ => huv ⟨hCu (subset_closure hp), hv hε⟩⟩

private theorem b5b_affine_congr {Y : StoredRayTuple ℂ} {X : K5Chart → P9Pt → ℂ → MPt}
    {τ : K5Chart → K5Chart → P9Pt → ℂ} {Fm₁ Fm₂ : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {i j : K5Chart} {z : P9Pt} {t : ℂ} {q : Fin 6}
    (hFm : Fm₁ i j z (τ i j z) = Fm₂ i j z (τ i j z)) :
    an17Optics Y X τ Fm₁ cu (.affine i j q) (z, t) =
      an17Optics Y X τ Fm₂ cu (.affine i j q) (z, t) := by
  unfold an17Optics an17AffineValue p57Adapt an17OpticalMatrix
  dsimp only
  rw [hFm]

private theorem b5b_fresh_transfer_Fu {P : GenerationPresentation} {D : GenerationDomains}
    {Y_base : StoredRayTuple ℂ} {X : K5Chart → P9Pt → ℂ → MPt}
    {τ : K5Chart → K5Chart → P9Pt → ℂ} {Fm₁ Fm₂ : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : K5Chart → K5Chart → P9Pt → ℂˣ}
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {c₀ : K5Chart → K5Chart → P9Pt → ℂ} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    {g : MetricField}
    (hFm : ∀ i j, ∀ z ∈ D.chart i, Fm₁ i j z (τ i j z) = Fm₂ i j z (τ i j z))
    (hF : IsLaunchFreshStoredOptics P D (an17Optics Y_base X τ Fm₂ cu)
      (D.chart, launchConjugateOverlap (an17Optics Y_base X τ Fm₂ cu) D.chart O₀ φ₀,
        launchConjugateTransition (an17Optics Y_base X τ Fm₂ cu) φ₀,
        fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier (an17Optics Y_base X τ Fm₂ cu) φ₀ c₀,
        an49MixSky D.pointRadius (launchPulledSky (an17Optics Y_base X τ Fm₂ cu) Q₀)
          (an49PulledSkyRep (an17Optics Y_base X τ Fm₂ cu) D.chart O₀ φ₀ Q₀),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0) g) :
    IsLaunchFreshStoredOptics P D (an17Optics Y_base X τ Fm₁ cu)
      (D.chart, launchConjugateOverlap (an17Optics Y_base X τ Fm₁ cu) D.chart O₀ φ₀,
        launchConjugateTransition (an17Optics Y_base X τ Fm₁ cu) φ₀,
        fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier (an17Optics Y_base X τ Fm₁ cu) φ₀ c₀,
        an49MixSky D.pointRadius (launchPulledSky (an17Optics Y_base X τ Fm₁ cu) Q₀)
          (an49PulledSkyRep (an17Optics Y_base X τ Fm₁ cu) D.chart O₀ φ₀ Q₀),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0) g := by
  intro i j z hz
  obtain ⟨A', B', x', w', e', f', U', G', F', u', si', sj',
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hF i j z hz
  have hEq : Fm₁ i j z (τ i j z) = Fm₂ i j z (τ i j z) := hFm i j z hz.1
  have hOpt : storedOptical (an17Optics Y_base X τ Fm₁ cu) i j false z =
      storedOptical (an17Optics Y_base X τ Fm₂ cu) i j false z := by
    ext a' b'
    unfold storedOptical an17Optics an17OpticalMatrix
    dsimp only
    rw [hEq]
  refine ⟨A', B', x', w', e', f', U', G', F', u', si', sj',
    h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, h12, h13, ?_, ?_, h16⟩
  · rw [hOpt]; exact h10
  · change (p57Adapt _ sj' si' (storedOptical (an17Optics Y_base X τ Fm₁ cu) i j false) z) 0 1 = _
    unfold p57Adapt; rw [hOpt]; exact h14
  · intro t ht
    have h15t := h15 t ht
    refine ⟨fun q => ?_, ?_⟩
    · rw [b5b_affine_congr hEq]; unfold p57Adapt at h15t ⊢; rw [hOpt]; exact h15t.1 q
    · rw [b5b_affine_congr hEq]; unfold p57Adapt at h15t ⊢; rw [hOpt]; exact h15t.2

private theorem b5b_assemble_pointwise
    (hitAtlas : T_4_2_hit_atlas_core)
    (est : T_4_2_hit_estimates)
    (sbr : T_4_2_sky_branch)
    (hSkyKod : T_4_2_sky_kodaira)
    (hClock1 : T_6_2_an20_clock1)
    (hTimeClock : T_6_2_an32_time_clock)
    (hSkyHit : T_6_2_an35_sky_hit)
    (hVel : T_6_2_an46_hvel)
    {k : ℕ} {P : GenerationPresentation} (present : IsGenerationPresentation P)
    {a : GenerationInput k} {U₀ U_mid U₁ : Set (GenerationParam k)}
    {η₁ ρ₀ R_hit T_hit η_e ρE η_4 η_5b η_m δ Rd r₀ r rg aff δ₁ R₁ η m ρ_jac r_ode nR dR : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {Ω_m : Set (GenerationParam k × ℂ)}
    {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {I E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    {Y_j Z_j F_0 : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (hU₀Mid : U₀ ⊆ U_mid) (hMidU₁ : U_mid ⊆ U₁) (hU₀m : U₀ ×ˢ ball (0 : ℂ) η_m ⊆ Ω_m)
    (hη_5b_4 : η_5b ≤ η_4) (hη_5b_m : η_5b ≤ η_m) (hη_5b_e : η_5b ≤ η_e) (hη_5b_1 : η_5b ≤ η₁)
    (hδ : 0 < δ) (hδn : δ ≤ nR) (hRd1 : 1 < Rd) (hRddR : Rd ≤ dR) (hRd54 : Rd ≤ 5 / 4)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) (hrrg : r ≤ rg) (hrE : r ≤ ρE / 100) (haff : 0 < aff)
    (hm : 0 < m) (hδ₁ : 0 < δ₁) (hR₁65 : R₁ ≤ 65 / 64)
    (hδ₁R : δ₁ ≤ R_hit) (h18R : 18 * δ₁ < R_hit / 5) (h5076T : 5076 * δ₁ ≤ T_hit)
    (h600_jac : 600 * δ₁ ≤ ρ_jac)
    (h300_ode : 300 * δ₁ ≤ r_ode) (h2503E : 2503 * δ₁ < ρE / 600)
    (hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hHitAt : ∀ q ∈ U₁ ×ˢ ball (0 : ℂ) η₁,
      IsHitFlowData (g_off q.1 q.2) (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit R_hit P.physicalChart
        (hitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
          T_hit R_hit P.physicalChart))
    (hMoserCen : ∀ i, ∀ q ∈ Ω_m, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
      M i (q, z) = generationFlatToPhysical z)
    (hEvInv : ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
      AnalyticAt ℂ E4 ((p, ε), y) ∧ AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧
      I ((p, ε), E4 ((p, ε), y)) = y)
    (hdensNe : ∀ q x, dens (q, x) ≠ 0)
    (hEvBds : ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
      ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧ ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
      ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ ≤ ‖y‖ / ρE)
    (hK5nR : ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i, ∀ z ∈ k5Tube nR dR,
      storedMoser (Y_base p ε) i false z = M i ((p, ε), z))
    (hThk : ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
      storedMoser (Y_base p ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      AnalyticAt ℂ (storedMoser (Y_base p ε) i false) z ∧
      AnalyticAt ℂ (storedMoser (Y_base p ε) i true) (storedMoser (Y_base p ε) i false z))
    (hEvEq : ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ x,
      storedEval (Y_base p ε) true x = I ((p, ε), x) ∧
      storedEval (Y_base p ε) false x = E4 ((p, ε), x) ∧
      Y_base p ε (.density false) x = dens ((p, ε), x))
    (hOv : ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
      Y_base p ε (.multiplier i j false) z ≠ 0)
    (hAnMM : ∀ i, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moserMultiplier i false) v.2.2)
      (U_mid ×ˢ (ball (0 : ℂ) η_4 ×ˢ (thickening m (k5Tube δ Rd) : Set P9Pt))))
    (hPhysPt : ∀ i, ∀ q ∈ (U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ launchPhysicalTube δ₁ R₁,
      (∀ t ∈ ball (0 : ℂ) ρ_jac,
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2) ∧
      (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (ρX r_u : ℝ),
        0 < ρX → ρX ≤ ρ_jac → 0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 → r_u ≤ ‖a_u‖ * r_ode →
        IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
          (opticalPotential (fun u =>
            (Y_j i (q, an32Time (fun t => dens (q.1, E4 (q.1, γ_hit (q.1, hitBase (P.physicalChart i) q.2,
              canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)))) ρX a_u u))⁻¹ *
            Z_j i (q, an32Time (fun t => dens (q.1, E4 (q.1, γ_hit (q.1, hitBase (P.physicalChart i) q.2,
              canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)))) ρX a_u u)))
          (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u])) ∧
      (∀ δ₁' : ℝ, 0 < δ₁' → 4 * δ₁' ≤ ρ_jac → 18 * δ₁' < R_hit / 5 →
        ‖hitBase (P.physicalChart i) q.2‖ < δ₁' → ‖q.2 3‖ ≤ 65 / 64 → ‖q.2 4‖ ≤ 65 / 64 →
        ∃ ef fr : Fin 2 → P9Pt,
          IsTangentSkyGraph
            (fun l m => hitOverlap (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              T_hit R_hit (P.physicalChart l) (P.physicalChart m))
            (hitTransition (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              T_hit R_hit P.physicalChart)
            (hilbertForm (g_off q.1.1 q.1.2) (fun x => F_hit (q.1, x)) P.physicalChart)
            (skyFamily (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              T_hit R_hit P.physicalChart)
            i q.2 (P.physicalChart i).1 (P.physicalChart i).2
            (fun t => γ_hit (q.1, hitBase (P.physicalChart i) q.2,
              canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t))
            (an49Lab (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              (P.physicalChart i) q.2)
            ef fr (ball (0 : ℂ) (4 * δ₁')) (fun t => (Y_j i (q, t))⁻¹ * Z_j i (q, t))))
    (hPtAll : ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ)
       (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
       (G_t : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
       (H_t : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
       (I_t X_t T_t : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ)),
      ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_4,
        let D₀ := an11Domains δ Rd r₀ rg aff δ₁ R₁ η m
        let physical := generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
          (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
        let Y := an49WithOptics (Y_base p ε) (opt p ε)
        let O₀ := fun i j => hitOverlap (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
        let φ₀ := hitTransition (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
        let c₀ := hitContactScale (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit P.physicalChart φ₀
        let Q₀ := skyFamily (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
        let normalized : RayTuple K5Chart :=
          (D₀.chart, launchConjugateOverlap Y D₀.chart O₀ φ₀,
            launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
            an49NormalizedMultiplier Y φ₀ c₀,
            an49MixSky D₀.pointRadius (launchPulledSky Y Q₀) (Qout p ε),
            G_t p ε, H_t p ε, I_t p ε, X_t p ε, T_t p ε)
        IsHoloAtlas 5 D₀.chart (launchConjugateOverlap Y D₀.chart O₀ φ₀)
          (launchConjugateTransition Y φ₀) ∧
        (∀ i j, launchConjugateOverlap Y D₀.chart O₀ φ₀ i j ⊆ launchOverlapCore δ Rd η i j) ∧
        (∀ i j, ∀ z ∈ launchConjugateOverlap Y D₀.chart O₀ φ₀ i j,
          launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z ∧
          an49NormalizedMultiplier Y φ₀ c₀ i j z = Y (.multiplier i j false) z) ∧
        IsPrescribedMoser P (generationRayForms physical) D₀ Y ∧
        IsLaunchChartNormalization P D₀ Y physical normalized ∧
        IsPrescribedAuxiliaryMetric D₀ Y (g_off p ε) ∧
        IsActualCentralStorage D₀ Y normalized ∧
        IsPushedForwardSkies D₀ Y physical normalized ∧
        IsConjugateNormalizedOverlaps D₀ Y physical normalized ∧
        CentralDirectionStorage Y)
    {p : GenerationParam k} (hp : p ∈ U₀) {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) η_5b) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    let X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt := fun p' ε' =>
      an20Ray P.physicalChart (fun x => F_hit ((p', ε'), x))
        (fun x v t => γ_hit ((p', ε'), x, v, t)) (Y_base p' ε') (600 * δ₁)
    let τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun p' ε' =>
      an49HypHitTime P.physicalChart (fun x => F_hit ((p', ε'), x))
        (fun x v t => γ_hit ((p', ε'), x, v, t)) (200 * δ₁) (Y_base p' ε')
    let Fu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
      fun p' ε' i _ z u =>
        !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base p' ε') i z)⁻¹] *
          F_0 i (((p', ε'), M i ((p', ε'), z)), u / an20ChartUnit (Y_base p' ε') i z) *
          !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base p' ε') i z]
    let cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ := fun p' ε' i j z =>
      if h : Y_base p' ε' (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
    let Y : GenerationParam k → ℂ → StoredRayTuple ℂ := fun p' ε' =>
      an17Optics (Y_base p' ε') (X p' ε') (τ p' ε') (Fu p' ε') (cu p' ε')
    let O₀p := fun i j => hitOverlap (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
    let φ₀p := hitTransition (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
    let c₀p := hitContactScale (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit P.physicalChart φ₀p
    let Q₀p := skyFamily (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
    let physical := generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
      (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
      (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
    let normalized : RayTuple K5Chart :=
      (D.chart, launchConjugateOverlap (Y p ε) D.chart O₀p φ₀p,
        launchConjugateTransition (Y p ε) φ₀p, fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier (Y p ε) φ₀p c₀p,
        an49MixSky D.pointRadius (launchPulledSky (Y p ε) Q₀p)
          (an49PulledSkyRep (Y p ε) D.chart O₀p φ₀p Q₀p),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    IsHoloAtlas 5 D.chart (launchConjugateOverlap (Y p ε) D.chart O₀p φ₀p)
      (launchConjugateTransition (Y p ε) φ₀p) ∧
    (∀ i j, launchConjugateOverlap (Y p ε) D.chart O₀p φ₀p i j ⊆ launchOverlapCore δ Rd η i j) ∧
    (∀ i j, ∀ z ∈ launchConjugateOverlap (Y p ε) D.chart O₀p φ₀p i j,
      launchConjugateTransition (Y p ε) φ₀p i j z = storedPoint (Y p ε) i j z ∧
      an49NormalizedMultiplier (Y p ε) φ₀p c₀p i j z = Y p ε (.multiplier i j false) z) ∧
    IsPrescribedMoser P (generationRayForms physical) D (Y p ε) ∧
    IsLaunchChartNormalization P D (Y p ε) physical normalized ∧
    IsPrescribedAuxiliaryMetric D (Y p ε) (g_off p ε) ∧
    IsLaunchFreshStoredOptics P D (Y p ε) normalized (g_off p ε) ∧
    IsActualCentralStorage D (Y p ε) normalized ∧
    IsPushedForwardSkies D (Y p ε) physical normalized ∧
    IsConjugateNormalizedOverlaps D (Y p ε) physical normalized ∧
    CentralDirectionStorage (Y p ε) ∧
    CentralHitTimeStorage D (Y p ε) := by
  intro D X τ Fu cu Y O₀p φ₀p c₀p Q₀p physical normalized
  have hpMid : p ∈ U_mid := hU₀Mid hp
  have hε4 : ε ∈ ball (0 : ℂ) η_4 := ball_subset_ball hη_5b_4 hε
  have hεe : ε ∈ ball (0 : ℂ) η_e := ball_subset_ball hη_5b_e hε
  have hε1 : ε ∈ ball (0 : ℂ) η₁ := ball_subset_ball hη_5b_1 hε
  have hp1 : p ∈ U₁ := hMidU₁ hpMid
  let Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun p' ε' =>
    an49PulledSkyRep (Y p' ε') D.chart
      (fun i j => hitOverlap (fun x => F_hit ((p', ε'), x))
        (fun x v t => γ_hit ((p', ε'), x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j))
      (hitTransition (fun x => F_hit ((p', ε'), x))
        (fun x v t => γ_hit ((p', ε'), x, v, t)) T_hit R_hit P.physicalChart)
      (skyFamily (fun x => F_hit ((p', ε'), x))
        (fun x v t => γ_hit ((p', ε'), x, v, t)) T_hit R_hit P.physicalChart)
  have hpt := hPtAll Y Qout (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) p hpMid ε hε4
  have hw_eq : an49WithOptics (Y_base p ε) (Y p ε) = Y p ε := b5b_withOptics_an17 _ _ _ _ _
  rw [hw_eq] at hpt
  obtain ⟨hAt, hOsub, hOeq, hPM, hCh0, hAux0, hCen0, hPush0, hConj0, hCD0⟩ := hpt
  obtain ⟨hCh2, hAux2, hCen2, hPush2⟩ := b5b_shrink_launch_clauses hr hrr₀ hCh0 hAux0 hCen0 hPush0
  obtain ⟨hfl, htr⟩ := hHitAt (p, ε) ⟨hp1, hε1⟩
  have hV_pt : ∀ i, ∀ z ∈ k5Tube δ Rd,
      storedMoser (Y_base p ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      AnalyticAt ℂ (storedMoser (Y_base p ε) i false) z ∧
      AnalyticAt ℂ (storedMoser (Y_base p ε) i true) (storedMoser (Y_base p ε) i false z) ∧
      DifferentiableAt ℂ (fun z' : P9Pt => Y_base p ε (.moserMultiplier i false) z') z := by
    intro i z hz
    have hzt := self_subset_thickening hm _ hz
    have hth := hThk p hpMid ε hε4 i z hzt
    have hμA := (hAnMM i (p, ε, z) ⟨hpMid, hε4, hzt⟩).comp
      (f := fun z' : P9Pt => (p, ε, z')) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    exact ⟨hth.2.1, hth.2.2.1, hth.2.2.2, hμA.differentiableAt⟩
  have hEv_pt : ∀ y ∈ ball (0 : MPt) ρE,
      DifferentiableAt ℂ (storedEval (Y_base p ε) false) y ∧
      DifferentiableAt ℂ (storedEval (Y_base p ε) true) (storedEval (Y_base p ε) false y) ∧
      storedEval (Y_base p ε) true (storedEval (Y_base p ε) false y) = y ∧
      ‖storedEval (Y_base p ε) false y‖ ≤ 2 * ‖y‖ ∧
      ‖storedEval (Y_base p ε) false y - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
      ‖storedEval (Y_base p ε) true y - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
      ‖Y_base p ε (.density false) y ^ 2 - 1‖ ≤ ‖y‖ / ρE := by
    intro y hy
    have hb := hEvInv p hpMid ε hεe y hy
    have hn := hEvBds p hpMid ε hεe y hy
    have hEf : storedEval (Y_base p ε) false = fun x => E4 ((p, ε), x) :=
      funext fun x => (hEvEq p hpMid ε hε4 x).2.1
    have hIf : storedEval (Y_base p ε) true = fun x => I ((p, ε), x) :=
      funext fun x => (hEvEq p hpMid ε hε4 x).1
    have hEd : DifferentiableAt ℂ (storedEval (Y_base p ε) false) y := by
      rw [hEf]; exact (hb.1.comp (f := fun x : MPt => ((p, ε), x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hId : DifferentiableAt ℂ (storedEval (Y_base p ε) true) (storedEval (Y_base p ε) false y) := by
      rw [hIf, (hEvEq p hpMid ε hε4 y).2.1]
      exact (hb.2.1.comp (f := fun x : MPt => ((p, ε), x))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    refine ⟨hEd, hId, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hEvEq p hpMid ε hε4 y).2.1, (hEvEq p hpMid ε hε4 _).1]; exact hb.2.2
    · rw [(hEvEq p hpMid ε hε4 y).2.1]; exact hn.1
    · rw [(hEvEq p hpMid ε hε4 y).2.1]; exact hn.2.1
    · rw [(hEvEq p hpMid ε hε4 y).1]; exact hn.2.2.1
    · rw [(hEvEq p hpMid ε hε4 y).2.2]; exact hn.2.2.2
  have hFresh : IsLaunchFreshStoredOptics P D (Y p ε) normalized (g_off p ε) := by
    have hF' := b5b_fresh_optics_pointwise hitAtlas est sbr hSkyKod hClock1 hTimeClock hSkyHit hVel
      hfl htr hδ₁ hR₁65 hδ₁R h18R h5076T rfl rfl (by linarith) h2503E hrE hcanonδ
      (Y_base := Y_base p ε) (F_0 := fun i w v => F_0 i (((p, ε), w), v))
      (M_jac := fun i w t => (Y_j i (((p, ε), w), t))⁻¹ * Z_j i (((p, ε), w), t))
      (fun i w hw => by
        have hpj := hPhysPt i ((p, ε), w) ⟨⟨hp, hε⟩, hw⟩
        have hcc := hcanonδ (P.physicalChart i) hw
        exact hpj.2.2 δ₁ hδ₁ (by linarith) h18R hcc.1
          (hw.2.2.2.1.le.trans hR₁65) (hw.2.2.2.2.le.trans hR₁65))
      (fun i w hw a_u ha_u => by
        have hpj := hPhysPt i ((p, ε), w) ⟨⟨hp, hε⟩, hw⟩
        have hΦeq : (fun t => Y_base p ε (.density false) (storedEval (Y_base p ε) false
            (γ_hit ((p, ε), hitBase (P.physicalChart i) w,
              canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) w, t)))) =
            fun t => dens ((p, ε), E4 ((p, ε), γ_hit ((p, ε), hitBase (P.physicalChart i) w,
              canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) w, t))) :=
          funext fun t => by rw [(hEvEq p hpMid ε hε4 _).2.1, (hEvEq p hpMid ε hε4 _).2.2]
        rw [hΦeq]
        exact hpj.2.1 a_u ha_u (600 * δ₁) (2 * ‖a_u‖ * δ₁) (by linarith) h600_jac
          (mul_pos (mul_pos two_pos (norm_pos_iff.mpr ha_u)) hδ₁)
          (by nlinarith [norm_nonneg a_u]) (by nlinarith [norm_nonneg a_u]))
      (fun i w hw t ht => by
        have hpj := hPhysPt i ((p, ε), w) ⟨⟨hp, hε⟩, hw⟩
        have hΦeq : (fun s => Y_base p ε (.density false) (storedEval (Y_base p ε) false
            (γ_hit ((p, ε), hitBase (P.physicalChart i) w,
              canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) w, s)))) =
            fun s => dens ((p, ε), E4 ((p, ε), γ_hit ((p, ε), hitBase (P.physicalChart i) w,
              canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) w, s))) :=
          funext fun s => by rw [(hEvEq p hpMid ε hε4 _).2.1, (hEvEq p hpMid ε hε4 _).2.2]
        rw [hΦeq]; exact (hpj.1 t (ball_subset_ball h600_jac ht)).1)
      hEv_pt (fun x => by rw [(hEvEq p hpMid ε hε4 x).2.2]; exact hdensNe _ _)
      hV_pt (b5b_hasCommonSkyBuffer hδ hRd1 hr hrrg haff hm).2.2.2.1 hPM hPush2
      (fun i j z hz =>
        have hcore := hOsub i j hz
        ⟨(hOeq i j z hz).1, (hOeq i j z hz).2, hOv p hpMid ε hε4 i j z (self_subset_thickening hm _ hcore)⟩)
    exact b5b_fresh_transfer_Fu
      (fun i j z hz => by
        have hMeq : storedMoser (Y_base p ε) i false z = M i ((p, ε), z) :=
          (hThk p hpMid ε hε4 i z (self_subset_thickening hm _ hz)).1
        dsimp only [Fu]
        rw [hMeq])
      hF'
  have hCenHT : CentralHitTimeStorage D (Y p ε) :=
    b5b_central_hit_time (ρX := 600 * δ₁) hClock1 present hfl hδ hRd54 hδ₁R hR₁65 (by linarith) (by linarith) (by linarith)
      (fun i z ⟨hzt, hzS⟩ => by
        have hznR : z ∈ k5Tube nR dR :=
          ⟨hzt.1.trans_le hδn, hzt.2.1.trans_le hδn, hzt.2.2.1.trans_le hδn,
           hzt.2.2.2.1.trans_le hRddR, hzt.2.2.2.2.trans_le hRddR⟩
        rw [hK5nR p hpMid ε hε4 i z hznR]
        exact hMoserCen i (p, ε) (hU₀m ⟨hp, ball_subset_ball hη_5b_m hε⟩) z ⟨hznR, hzS⟩)
      (fun i z hz => (hV_pt i z hz).1)
      (fun i z hz => by
        have hw := (hV_pt i z hz).1
        have hpj := hPhysPt i ((p, ε), storedMoser (Y_base p ε) i false z) ⟨⟨hp, hε⟩, hw⟩
        have hReq : an20Rate (Y_base p ε) (an20PhysRay P.physicalChart (fun x => F_hit ((p, ε), x))
            (fun x v t => γ_hit ((p, ε), x, v, t)) (Y_base p ε) i z) =
            fun t => dens ((p, ε), E4 ((p, ε), γ_hit ((p, ε),
              hitBase (P.physicalChart i) (storedMoser (Y_base p ε) i false z),
              canonDir (fun x => F_hit ((p, ε), x)) (P.physicalChart i) (storedMoser (Y_base p ε) i false z),
              t))) ^ 2 :=
          funext fun t => by
            show (Y_base p ε (.density false) (storedEval (Y_base p ε) false _)) ^ 2 = _
            rw [(hEvEq p hpMid ε hε4 _).2.1, (hEvEq p hpMid ε hε4 _).2.2]; rfl
        rw [hReq]
        exact ⟨fun t ht => ((hpj.1 t (ball_subset_ball h600_jac ht)).1.pow 2).differentiableAt.differentiableWithinAt,
          fun t ht => (hpj.1 t (ball_subset_ball h600_jac ht)).2⟩)
      (X p ε) (Fu p ε) (cu p ε)
  exact ⟨hAt, hOsub, hOeq, hPM, hCh2, hAux2, hFresh, hCen2, hPush2, hConj0, hCD0, hCenHT⟩

/-- Proof of `T_5_9_offshell_fresh_optics_v1` (Block I-B Card B5b1). -/
theorem S_5_9_offshell_fresh_optics_v1_v1
    (launchCore : T_5_9_offshell_launch_core_v1)
    (physJac : T_5_9_offshell_physical_jacobi_v1)
    (hitAtlas : T_4_2_hit_atlas_core)
    (est : T_4_2_hit_estimates)
    (sbr : T_4_2_sky_branch)
    (hSkyKod : T_4_2_sky_kodaira)
    (hClock1 : T_6_2_an20_clock1)
    (hTimeClock : T_6_2_an32_time_clock)
    (hSkyHit : T_6_2_an35_sky_hit)
    (hVel : T_6_2_an46_hvel) :
    T_5_9_offshell_fresh_optics_v1 := by
  intro k P present a ha U₀ U_mid U₁ hU₀ hret hclMid hKcl hU_mid hclU₁ hKclMid
    η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr hHitFlow hgA hg0
    Ω_m nR dR M μ hΩ_mSub hMoser rPt_cap rDir_cap hrPt_cap hrDir_cap
  have hU₀Mid : U₀ ⊆ U_mid := subset_closure.trans hclMid
  have hMidU₁ : U_mid ⊆ U₁ := subset_closure.trans hclU₁
  have hretMid : a.retained ⊆ U_mid := hret.trans hU₀Mid
  obtain ⟨hHitU₁, hη₁, hR_hit, h3RT, hRρ₀, hFA, hγA, hAA, hMS, hF0, hγ0, hHitAt⟩ := hHitFlow
  have hT_hit : 0 < T_hit := by linarith
  have hHitMid : IsOffshellHitFlow P a U_mid η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr :=
    ⟨hU_mid, hη₁, hR_hit, h3RT, hRρ₀,
      fun i j => (hFA i j).mono (prod_mono (prod_mono hMidU₁ subset_rfl) subset_rfl),
      hγA.mono (prod_mono (prod_mono hMidU₁ subset_rfl) subset_rfl),
      fun l m => (hAA l m).mono (prod_mono (prod_mono hMidU₁ subset_rfl) subset_rfl),
      fun i => (hMS i).mono fun w hw => ⟨⟨hMidU₁ hw.1.1, hw.1.2⟩, hw.2⟩,
      fun p hp => hF0 p (hMidU₁ hp), fun p hp => hγ0 p (hMidU₁ hp),
      fun q hq => hHitAt q ⟨hMidU₁ hq.1, hq.2⟩⟩
  obtain ⟨η_e, I, E4, dens, ρE, hη_e, hη_e1, hρE, hEvInv, _hEv0, hdensA, hdensNe, _hdens0, hEvBds, hCap⟩ :=
    launchCore P present a ha U_mid U₁ hU_mid hretMid hclU₁ hKclMid
      η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr
      ⟨hHitU₁, hη₁, hR_hit, h3RT, hRρ₀, hFA, hγA, hAA, hMS, hF0, hγ0, hHitAt⟩
      hgA hg0 Ω_m nR dR M μ hΩ_mSub hMoser rPt_cap rDir_cap hrPt_cap hrDir_cap
  have hE4A : AnalyticOnNhd ℂ E4 ((U_mid ×ˢ ball (0 : ℂ) η_e) ×ˢ ball (0 : MPt) ρE) :=
    fun w hw => (hEvInv w.1.1 hw.1.1 w.1.2 hw.1.2 w.2 hw.2).2.1
  obtain ⟨η_5a, δ_phys, ρ_jac, r_ode, Y_j, Z_j, F_0,
    hη_5a, _hη_5ae, hδ_phys, hρ_jac, hρ_jacT, hr_ode, hr_ode2, _hcan5a, hMjac_an, hF0_an, hPhysAll⟩ :=
    physJac P present a ha U₀ U_mid hU₀ hU_mid hclMid hKcl η₁ ρ₀ R_hit T_hit
      g_off F_hit γ_hit A_tr hHitMid
      (fun i j => (hgA i j).mono (prod_mono (prod_mono hMidU₁ subset_rfl) subset_rfl))
      η_e ρE E4 dens hη_e hη_e1 hρE hE4A hdensA
      (fun p hp ε hε y hy =>
        let hb := hEvBds p hp ε hε y hy
        ⟨hb.2.1, hb.2.2.2.2.1⟩)
  let cap : ℝ := min δ_phys (min (ρ_jac / 600) (min (r_ode / 300)
    (min (R_hit / 100) (min (T_hit / 5100) (min (ρE / 2000000) (1 / 64))))))
  have hcap : 0 < cap := lt_min hδ_phys (lt_min (div_pos hρ_jac (by norm_num))
    (lt_min (div_pos hr_ode (by norm_num)) (lt_min (div_pos hR_hit (by norm_num))
      (lt_min (div_pos hT_hit (by norm_num)) (lt_min (div_pos hρE (by norm_num)) (by norm_num))))))
  obtain ⟨η_4, δ, Rd, r₀, rg, aff, δ₁, R₁, η, m, Y_base,
    hη_4, hη_4e, hδ, hδn, hRd1, hRddR, hRd54, hRdCap,
    hr₀, hr₀rg, _hr₀E, hr₀Pt, hr₀mE, haff, hm, hδ₁, hR₁1, hη1, hηm,
    hδ₁_cap, _h12δ₁, _hδ₁R₀, hR₁_cap, _hδm, _hRdm, hcanonR, hcanonδ,
    _hBuf₀, _hSkyCore₀, hK5nR, hThk, hEvEq, hOv,
    hmo, hmm, hcon, hmul, hgr, hgb, hgd, hevA, hde, hPtAll⟩ := hCap cap hcap
  obtain ⟨η_m, hη_m, hU₀m⟩ := b5b_open_eta_sub hKcl hMoser.1
    ((prod_mono (hclMid.trans subset_closure) subset_rfl).trans hMoser.2.1)
  let η_5b : ℝ := min η_5a (min η_4 η_m)
  let r : ℝ := min r₀ (ρE / 100)
  have hη_5b : 0 < η_5b := lt_min hη_5a (lt_min hη_4 hη_m)
  have hη_5b_5a : η_5b ≤ η_5a := min_le_left _ _
  have hη_5b_4 : η_5b ≤ η_4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_5b_m : η_5b ≤ η_m := (min_le_right _ _).trans (min_le_right _ _)
  have hη_5b_e : η_5b ≤ η_e := hη_5b_4.trans hη_4e
  have hη_5b_1 : η_5b ≤ η₁ := hη_5b_e.trans hη_e1
  have hδ₁_phys : δ₁ ≤ δ_phys := hδ₁_cap.trans (min_le_left _ _)
  have hδ₁_jac : δ₁ ≤ ρ_jac / 600 := hδ₁_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁_ode : δ₁ ≤ r_ode / 300 :=
    hδ₁_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₁_R100 : δ₁ ≤ R_hit / 100 :=
    hδ₁_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ₁_T5100 : δ₁ ≤ T_hit / 5100 :=
    hδ₁_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδ₁_E2M : δ₁ ≤ ρE / 2000000 :=
    hδ₁_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hcap64 : cap ≤ 1 / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hR₁_65 : R₁ ≤ 65 / 64 := by linarith
  have hr : 0 < r := lt_min hr₀ (div_pos hρE (by norm_num))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrrg : r ≤ rg := hrr₀.trans hr₀rg
  have htube_sub : launchPhysicalTube δ₁ R₁ ⊆ launchPhysicalTube δ_phys (5 / 4) := fun w hw =>
    ⟨hw.1.trans_le hδ₁_phys, hw.2.1.trans_le hδ₁_phys, hw.2.2.1.trans_le hδ₁_phys,
     by linarith [hw.2.2.2.1], by linarith [hw.2.2.2.2]⟩
  have hΩ_sub : (U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ launchPhysicalTube δ₁ R₁ ⊆
      (U₀ ×ˢ ball (0 : ℂ) η_5a) ×ˢ launchPhysicalTube δ_phys (5 / 4) :=
    prod_mono (prod_mono subset_rfl (ball_subset_ball hη_5b_5a)) htube_sub
  refine ⟨η_5b, δ, Rd, r, rg, aff, δ₁, R₁, η, m, 200 * δ₁, 600 * δ₁, ρ_jac, r_ode, ρE,
    I, E4, dens, Y_j, Z_j, F_0, Y_base,
    hη_5b, hη_5b_1, fun ⟨p, ε⟩ ⟨hp, hε⟩ => hU₀m ⟨hp, ball_subset_ball hη_5b_m hε⟩,
    hδ, hδn, hRd1, hRddR, hRd54, hRdCap,
    hr, hrrg, min_le_right _ _, hrr₀.trans hr₀Pt, by linarith, haff, hm, hδ₁, hR₁1, hR₁_65,
    by linarith, hη1, hηm, hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2,
    rfl, rfl, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, hcanonR, hcanonδ,
    b5b_hasCommonSkyBuffer hδ hRd1 hr hrrg haff hm,
    b5b_storedSkyCore hδ hRd1 hr hrrg haff hδ₁ hR₁1 hη1,
    fun i a' b' => (hMjac_an i a' b').mono (prod_mono hΩ_sub subset_rfl),
    fun i a' b' => (hF0_an i a' b').mono (prod_mono hΩ_sub subset_rfl),
    hE4A.mono (prod_mono (prod_mono hU₀Mid (ball_subset_ball hη_5b_e)) subset_rfl),
    hdensA.mono (prod_mono (prod_mono hU₀Mid (ball_subset_ball hη_5b_e)) subset_rfl),
    fun p hp ε hε y hy =>
      let hb := hEvInv p (hU₀Mid hp) ε (ball_subset_ball hη_5b_e hε) y hy
      let hn := hEvBds p (hU₀Mid hp) ε (ball_subset_ball hη_5b_e hε) y hy
      ⟨hb.2.2.2.2.1, hb.2.2.2.2.2, hn.2.1, hn.2.2.2.2.1⟩,
    fun i inv q => (hmo i inv q).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun i inv => (hmm i inv).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun i j q => (hcon i j q).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun i j inv => (hmul i j inv).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun i => (hgr i).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun i => (hgb i).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun i q => (hgd i q).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun inv q => (hevA inv q).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    fun inv => (hde inv).mono (prod_mono hU₀Mid (prod_mono (ball_subset_ball hη_5b_4) (b5b_parent_mono hrr₀ _))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i q hq
    have hpj := hPhysAll i q (hΩ_sub hq)
    refine ⟨hpj.1, fun a_u ha_u r_u hr_u hru => ?_⟩
    have hru2 : r_u ≤ ‖a_u‖ * r_ode := hru.trans (by nlinarith [norm_nonneg a_u])
    exact hpj.2.2.2.1 a_u ha_u (600 * δ₁) r_u (by linarith) (by linarith) hr_u hru hru2
  · exact fun p hp ε hε => hK5nR p (hU₀Mid hp) ε (ball_subset_ball hη_5b_4 hε)
  · intro p hp ε hε i z hz
    have h := hThk p (hU₀Mid hp) ε (ball_subset_ball hη_5b_4 hε) i z hz
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · exact fun p hp ε hε => hEvEq p (hU₀Mid hp) ε (ball_subset_ball hη_5b_4 hε)
  · exact fun p hp ε hε => hOv p (hU₀Mid hp) ε (ball_subset_ball hη_5b_4 hε)
  · exact fun p hp ε hε =>
      b5b_assemble_pointwise hitAtlas est sbr hSkyKod hClock1 hTimeClock hSkyHit hVel present
        hU₀Mid hMidU₁ hU₀m hη_5b_4 hη_5b_m hη_5b_e hη_5b_1
        hδ hδn hRd1 hRddR hRd54 hr hrr₀ hrrg (min_le_right _ _) haff hm hδ₁ hR₁_65
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        hcanonδ (fun q hq => ⟨(hHitAt q hq).1, (hHitAt q hq).2.2⟩)
        (fun i q hq z hz => (hMoser.2.2.2.2.2.2.2.1 i q hq z hz).1)
        (fun p' hp' ε' hε' y hy =>
          let hb := hEvInv p' hp' ε' hε' y hy
          ⟨hb.2.1, hb.2.2.1, hb.2.2.2.2.1⟩)
        hdensNe
        (fun p' hp' ε' hε' y hy =>
          let hn := hEvBds p' hp' ε' hε' y hy
          ⟨hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.2⟩)
        (fun p' hp' ε' hε' i z hz => (hK5nR p' hp' ε' hε' i z hz).1)
        (fun p' hp' ε' hε' i z hz =>
          let h := hThk p' hp' ε' hε' i z hz
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        (fun p' hp' ε' hε' x =>
          let h := hEvEq p' hp' ε' hε' x
          ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun p' hp' ε' hε' i j z hz => (hOv p' hp' ε' hε' i j z hz).2.2.2.1)
        (fun i => hmm i false)
        (fun i q hq =>
          let hpj := hPhysAll i q (hΩ_sub hq)
          ⟨fun t ht => ⟨(hpj.1 t ht).2.2.2.1, (hpj.1 t ht).2.2.2.2.1⟩,
           hpj.2.2.2.1, hpj.2.2.2.2⟩)
        hPtAll hp hε

end ProjectiveTwistorEinsteinGerms.Cards

end
