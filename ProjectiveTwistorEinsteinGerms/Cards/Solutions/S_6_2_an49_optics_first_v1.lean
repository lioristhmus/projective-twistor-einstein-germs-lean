module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_optics_first
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_affine_optical_solution
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Proof card: normalized tangent-sky graph and fundamental matrix for replaced skies (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators Classical

private def an49ofSkyDeriv {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (j : ι) (a b : Bool)
    (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (u : ℂ) : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) :=
  fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') j) (w u)

private def an49ofSkyRead {ι : Type} (φ₀ : ι → ι → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (j : ι) (a b : Bool) (x : MPt) :
    ℂ × ℂ → P9Pt :=
  fun w' => atlasCoord φ₀ (Q₀ x a b w') j

private def an49ofPhysSky (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (x : MPt) (a b : Bool) (u : ℂ × ℂ) : K5Chart × P9Pt :=
  Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)

private theorem an49of_ite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem an49of_ite_neg {α : Sort*} {p : Prop} [d : Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem an49of_dite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a : p → α} {b : ¬p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem an49of_graph_linearIndependent (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (zc : Fin 5 → ℂ) (e f : Fin 2 → (Fin 5 → ℂ)) (μ : ℂ) (hμ : μ ≠ 0)
    (hsymp : ∀ k l, formDeriv α zc (e k) (e l) = 0 ∧ formDeriv α zc (f k) (f l) = 0 ∧
      formDeriv α zc (e k) (f l) = if k = l then μ else 0)
    (S : Fin 2 → Fin 2 → ℂ) :
    LinearIndependent ℂ (fun k => e k + ∑ l, S k l • f l) := by
  let Λ : Fin 2 → (Fin 5 → ℂ) →L[ℂ] ℂ := fun l =>
    (fderiv ℂ α zc).flip (f l) - fderiv ℂ α zc (f l)
  have hΛ : ∀ l v, Λ l v = formDeriv α zc v (f l) := by
    intro l v
    simp [Λ, formDeriv]
  have h1 : ∀ k l, formDeriv α zc (e k) (f l) = if k = l then μ else 0 :=
    fun k l => (hsymp k l).2.2
  have h2 : ∀ k l, formDeriv α zc (f k) (f l) = 0 := fun k l => (hsymp k l).2.1
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h := congrArg (Λ l) hc
  rw [map_zero] at h
  have key : Λ l (∑ k, c k • (e k + ∑ m, S k m • f m)) = c l * μ := by
    fin_cases l <;>
    · simp only [Fin.sum_univ_two, map_add, map_smul]
      simp [hΛ, h1, h2]
  rw [key] at h
  exact (mul_eq_zero.mp h).resolve_right hμ

private theorem an49of_tangentSkyGraph_transport {ι κ : Type}
    (O₀ : κ → κ → Set (Fin 5 → ℂ)) (φ₀ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₀ : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)) (j₀ : κ) (zc₀ : Fin 5 → ℂ)
    (a₀ b₀ : Bool) (x₀ : ℂ → MPt) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (j : ι) (zc : Fin 5 → ℂ)
    (a b : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ)
    (D : Set ℂ) (S : ℂ → Fin 2 → Fin 2 → ℂ)
    (A : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) (N Ninv : ℂ × ℂ → ℂ × ℂ)
    (hN : ∀ t, N (Ninv t) = t)
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ j₀ zc₀ a₀ b₀ x₀ w₀ e₀ f₀ D S)
    (hframe : ∀ k, α j zc (A (e₀ k)) = 0 ∧ α j zc (A (f₀ k)) = 0)
    (hsymp : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k l, formDeriv (α j) zc (A (e₀ k)) (A (e₀ l)) = 0 ∧
      formDeriv (α j) zc (A (f₀ k)) (A (f₀ l)) = 0 ∧
      formDeriv (α j) zc (A (e₀ k)) (A (f₀ l)) = if k = l then μ else 0)
    (hx : DifferentiableOn ℂ x D) (hw : DifferentiableOn ℂ w D)
    (hpt : ∀ u ∈ D, AtlasInChart O (Q (x u) a b (w u)) j ∧
      atlasCoord φ (Q (x u) a b (w u)) j = zc)
    (hD : ∀ u ∈ D, ∀ t, an49ofSkyDeriv φ Q j a b x w u t =
      A (an49ofSkyDeriv φ₀ Q₀ j₀ a₀ b₀ x₀ w₀ u (N t))) :
    IsTangentSkyGraph O φ α Q j zc a b x w (fun k => A (e₀ k)) (fun k => A (f₀ k)) D S := by
  obtain ⟨-, -, hDo, -, -, hS, hpu⟩ := hphys
  refine ⟨hframe, hsymp, hDo, hx, hw, hS, fun u hu => ?_⟩
  obtain ⟨-, -, hsym, hreg, h7, h8⟩ := hpu u hu
  refine ⟨(hpt u hu).1, (hpt u hu).2, hsym, hreg, ?_, ?_⟩
  · intro k
    obtain ⟨t, ht⟩ := h7 k
    refine ⟨Ninv t, ?_⟩
    have ht' : an49ofSkyDeriv φ₀ Q₀ j₀ a₀ b₀ x₀ w₀ u t = e₀ k + ∑ l, S u k l • f₀ l := ht
    show an49ofSkyDeriv φ Q j a b x w u (Ninv t) = _
    rw [hD u hu, hN, ht', map_add, map_sum]
    simp only [map_smul]
  · intro t
    obtain ⟨c, hc⟩ := h8 (N t)
    refine ⟨c, ?_⟩
    have hc' : an49ofSkyDeriv φ₀ Q₀ j₀ a₀ b₀ x₀ w₀ u (N t) =
        ∑ k, c k • (e₀ k + ∑ l, S u k l • f₀ l) := hc
    show an49ofSkyDeriv φ Q j a b x w u t = _
    rw [hD u hu, hc']
    simp only [map_sum, map_smul, map_add]

private theorem an49of_tangentSkyGraph_reparam {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (j : ι) (zc : Fin 5 → ℂ)
    (a b : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → (Fin 5 → ℂ))
    (D : Set ℂ) (S : ℂ → Fin 2 → Fin 2 → ℂ)
    (h : IsTangentSkyGraph O φ α Q j zc a b x w e f D S)
    (time : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hmap : Set.MapsTo time U D)
    (hdiff : DifferentiableOn ℂ time U) (hne : ∀ u ∈ U, deriv time u ≠ 0) :
    IsTangentSkyGraph O φ α Q j zc a b (x ∘ time) (w ∘ time) e f U (S ∘ time) := by
  obtain ⟨h1, h2, hD, hx, hw, hS, hp⟩ := h
  have hdt : ∀ u ∈ U, DifferentiableAt ℂ time u :=
    fun u hu => hdiff.differentiableAt (hU.mem_nhds hu)
  refine ⟨h1, h2, hU, hx.comp hdiff hmap, hw.comp hdiff hmap, hS.comp hdiff hmap,
    fun u hu => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp (time u) (hmap hu)
  have hSd : DifferentiableAt ℂ S (time u) := hS.differentiableAt (hD.mem_nhds (hmap hu))
  have hm : matDeriv 1 (S ∘ time) u = deriv time u • matDeriv 1 S (time u) := by
    simp only [matDeriv, iteratedDeriv_one]
    rw [deriv.scomp u hSd (hdt u hu)]
    rfl
  refine ⟨p1, p2, p3, ?_, p5, p6⟩
  rw [hm, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (hne u hu)) p4

private theorem an49of_moser_inverse (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (M M' : P9Pt → P9Pt) (z : P9Pt)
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

private theorem an49of_k5Alpha_differentiable (z : P9Pt) : DifferentiableAt ℂ k5AlphaCLM z := by
  have h : k5AlphaCLM = fun x : P9Pt => (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) +
      x 2 • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
      x 3 • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) := rfl
  rw [h]
  fun_prop

private theorem an49of_formDeriv_pullback (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (Mi : P9Pt → P9Pt) (y : P9Pt)
    (hα : DifferentiableAt ℂ α (Mi y)) (hMi : AnalyticAt ℂ Mi y) (v w : P9Pt) :
    formDeriv (fun y' => (α (Mi y')).comp (fderiv ℂ Mi y')) y v w =
      formDeriv α (Mi y) (fderiv ℂ Mi y v) (fderiv ℂ Mi y w) := by
  have hMid : DifferentiableAt ℂ Mi y := hMi.differentiableAt
  have hD2 : DifferentiableAt ℂ (fderiv ℂ Mi) y := hMi.fderiv.differentiableAt
  have hsym : IsSymmSndFDerivAt ℂ Mi y :=
    (hMi.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top
  have hc : HasFDerivAt (fun y' => α (Mi y')) ((fderiv ℂ α (Mi y)).comp (fderiv ℂ Mi y)) y :=
    HasFDerivAt.comp (g := α) (f := Mi) y hα.hasFDerivAt hMid.hasFDerivAt
  have hd : HasFDerivAt (fderiv ℂ Mi) (fderiv ℂ (fderiv ℂ Mi) y) y := hD2.hasFDerivAt
  have hβ := hc.clm_comp hd
  have key : ∀ v' w' : P9Pt,
      fderiv ℂ (fun y' => (α (Mi y')).comp (fderiv ℂ Mi y')) y v' w' =
        α (Mi y) (fderiv ℂ (fderiv ℂ Mi) y v' w') +
          fderiv ℂ α (Mi y) (fderiv ℂ Mi y v') (fderiv ℂ Mi y w') := by
    intro v' w'
    rw [hβ.fderiv]
    rfl
  unfold formDeriv
  rw [key, key, hsym w v]
  ring

private theorem an49of_formDeriv_smul (h : P9Pt → ℂ) (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (y : P9Pt)
    (hh : DifferentiableAt ℂ h y) (hα : DifferentiableAt ℂ α y) (v w : P9Pt) :
    formDeriv (fun y' => h y' • α y') y v w =
      fderiv ℂ h y v * α y w - fderiv ℂ h y w * α y v + h y * formDeriv α y v w := by
  have hs : HasFDerivAt (fun y' => h y' • α y')
      (h y • fderiv ℂ α y + (fderiv ℂ h y).smulRight (α y)) y :=
    hh.hasFDerivAt.smul hα.hasFDerivAt
  have key : ∀ v' w' : P9Pt, fderiv ℂ (fun y' => h y' • α y') y v' w' =
      h y * fderiv ℂ α y v' w' + fderiv ℂ h y v' * α y w' := by
    intro v' w'
    rw [hs.fderiv]
    rfl
  unfold formDeriv
  rw [key, key]
  ring

private theorem an49of_pullback_frame (α₀ α : P9Pt → (P9Pt →L[ℂ] ℂ)) (Mi : P9Pt → P9Pt)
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
  have h0 : (α (Mi zc₀)).comp (fderiv ℂ Mi zc₀) = h zc₀ • α₀ zc₀ := hnear.self_of_nhds
  have hval : ∀ v, α (Mi zc₀) (fderiv ℂ Mi zc₀ v) = h zc₀ * α₀ zc₀ v := by
    intro v
    have hv := congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) h0
    simpa using hv
  have hfd : fderiv ℂ (fun y' => (α (Mi y')).comp (fderiv ℂ Mi y')) zc₀ =
      fderiv ℂ (fun y' => h y' • α₀ y') zc₀ := Filter.EventuallyEq.fderiv_eq hnear
  have hgen : ∀ v w, α₀ zc₀ v = 0 → α₀ zc₀ w = 0 →
      formDeriv α (Mi zc₀) (fderiv ℂ Mi zc₀ v) (fderiv ℂ Mi zc₀ w) =
        h zc₀ * formDeriv α₀ zc₀ v w := by
    intro v w hv hw
    rw [← an49of_formDeriv_pullback α Mi zc₀ hα hMi v w]
    have e1 : formDeriv (fun y' => (α (Mi y')).comp (fderiv ℂ Mi y')) zc₀ v w =
        formDeriv (fun y' => h y' • α₀ y') zc₀ v w := by
      unfold formDeriv
      rw [hfd]
    rw [e1, an49of_formDeriv_smul h α₀ zc₀ hh hα₀ v w, hv, hw]
    ring
  obtain ⟨μ, hμ, hs⟩ := hsymp₀
  refine ⟨fun k => ⟨by rw [hval, (hframe₀ k).1, mul_zero], by rw [hval, (hframe₀ k).2, mul_zero]⟩,
    h zc₀ * μ, mul_ne_zero hh0 hμ, fun k l => ⟨?_, ?_, ?_⟩⟩
  · rw [hgen _ _ (hframe₀ k).1 (hframe₀ l).1, (hs k l).1, mul_zero]
  · rw [hgen _ _ (hframe₀ k).2 (hframe₀ l).2, (hs k l).2.1, mul_zero]
  · rw [hgen _ _ (hframe₀ k).1 (hframe₀ l).2, (hs k l).2.2, mul_ite, mul_zero]

private theorem an49of_moser_near (α₀ : P9Pt → (P9Pt →L[ℂ] ℂ)) (Mf Mi : P9Pt → P9Pt)
    (μf : P9Pt → ℂ) {sgn : ℂ} (zc₀ : P9Pt)
    (hright : ∀ᶠ y in 𝓝 zc₀, Mf (Mi y) = y)
    (hleft : ∀ᶠ y in 𝓝 zc₀, ∀ᶠ z in 𝓝 (Mi y), Mi (Mf z) = z)
    (hMf : ∀ᶠ y in 𝓝 zc₀, DifferentiableAt ℂ Mf (Mi y))
    (hMi : ∀ᶠ y in 𝓝 zc₀, DifferentiableAt ℂ Mi y)
    (hμ : ∀ᶠ y in 𝓝 zc₀, μf (Mi y) ≠ 0)
    (hid : ∀ᶠ y in 𝓝 zc₀, ∀ v, sgn * α₀ (Mf (Mi y)) (fderiv ℂ Mf (Mi y) v) =
      μf (Mi y) * k5AlphaCLM (Mi y) v) :
    ∀ᶠ y in 𝓝 zc₀, (k5AlphaCLM (Mi y)).comp (fderiv ℂ Mi y) = (sgn / μf (Mi y)) • α₀ y := by
  filter_upwards [hright, hleft, hMf, hMi, hμ, hid] with y hr hl hf hi hm hd
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hi' : DifferentiableAt ℂ Mi (Mf (Mi y)) := by
    rw [hr]
    exact hi
  have key := an49of_moser_inverse α₀ Mf Mi (Mi y) hm hl hf hi' hd ξ
  rw [hr] at key
  simpa using key

private theorem an49of_hD {ι : Type} (φ₀ φ : ι → ι → P9Pt → P9Pt)
    (Q₀ Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (j : ι) (a b : Bool)
    (x x₀ : ℂ → MPt) (w w₀ : ℂ → ℂ × ℂ) (time : ℂ → ℂ) (Mi : P9Pt → P9Pt) (z₀ : P9Pt)
    (u : ℂ)
    (hQ : (fun w' => atlasCoord φ (Q (x u) a b w') j) =ᶠ[𝓝 (w u)]
      fun w' => Mi (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')))
    (hww : w₀ (time u) = -w u)
    (hz : an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (w₀ (time u)) = z₀)
    (hMi : DifferentiableAt ℂ Mi z₀)
    (hg : DifferentiableAt ℂ (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (w₀ (time u)))
    (t : ℂ × ℂ) :
    an49ofSkyDeriv φ Q j a b x w u t =
      fderiv ℂ Mi z₀ (an49ofSkyDeriv φ₀ Q₀ j (!a) (!b) (x₀ ∘ time) (w₀ ∘ time) u (-t)) := by
  have hg' : HasFDerivAt (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)))
      (fderiv ℂ (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (-w u)) (-w u) := by
    rw [← hww]
    exact hg.hasFDerivAt
  have hz' : an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w u) = z₀ := by
    rw [← hww]
    exact hz
  have hMi' : HasFDerivAt Mi (fderiv ℂ Mi z₀)
      (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w u)) := by
    rw [hz']
    exact hMi.hasFDerivAt
  have hneg : HasFDerivAt (fun w' : ℂ × ℂ => -w') (-ContinuousLinearMap.id ℂ (ℂ × ℂ)) (w u) :=
    (hasFDerivAt_id (w u)).neg
  have hin : HasFDerivAt (fun w' : ℂ × ℂ => an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w'))
      ((fderiv ℂ (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (-w u)).comp
        (-ContinuousLinearMap.id ℂ (ℂ × ℂ))) (w u) :=
    HasFDerivAt.comp (g := an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)))
      (f := fun w' : ℂ × ℂ => -w') (w u) hg' hneg
  have hcomp : HasFDerivAt
      (fun w' : ℂ × ℂ => Mi (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')))
      ((fderiv ℂ Mi z₀).comp ((fderiv ℂ (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)))
        (-w u)).comp (-ContinuousLinearMap.id ℂ (ℂ × ℂ)))) (w u) :=
    HasFDerivAt.comp (g := Mi)
      (f := fun w' : ℂ × ℂ => an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) (w u) hMi' hin
  have h1 : an49ofSkyDeriv φ Q j a b x w u =
      fderiv ℂ (fun w' : ℂ × ℂ => Mi (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w'))) (w u) :=
    Filter.EventuallyEq.fderiv_eq hQ
  have h2 : an49ofSkyDeriv φ₀ Q₀ j (!a) (!b) (x₀ ∘ time) (w₀ ∘ time) u =
      fderiv ℂ (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (-w u) := by
    rw [← hww]
    rfl
  rw [h1, hcomp.fderiv, h2]
  rfl

private theorem an49of_normalized_tangentSkyGraph {ι : Type}
    (O₀ : ι → ι → Set P9Pt) (φ₀ : ι → ι → P9Pt → P9Pt) (α₀ : ι → P9Pt → (P9Pt →L[ℂ] ℂ))
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (j : ι) (zc₀ : P9Pt) (a b : Bool)
    (x₀ : ℂ → MPt) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (D : Set ℂ)
    (M : ℂ → Fin 2 → Fin 2 → ℂ)
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ j zc₀ (!a) (!b) x₀ w₀ e₀ f₀ D M)
    (time : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hmap : Set.MapsTo time U D)
    (hdiff : DifferentiableOn ℂ time U) (hne : ∀ u ∈ U, deriv time u ≠ 0)
    (O : ι → ι → Set P9Pt) (φ : ι → ι → P9Pt → P9Pt)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ)
    (Mi : P9Pt → P9Pt) (h : P9Pt → ℂ)
    (hMi : AnalyticAt ℂ Mi zc₀) (hh : DifferentiableAt ℂ h zc₀) (hh0 : h zc₀ ≠ 0)
    (hα₀ : DifferentiableAt ℂ (α₀ j) zc₀)
    (hnear : ∀ᶠ y in 𝓝 zc₀, (k5AlphaCLM (Mi y)).comp (fderiv ℂ Mi y) = h y • α₀ j y)
    (hx : DifferentiableOn ℂ x U) (hw : DifferentiableOn ℂ w U)
    (hpt : ∀ u ∈ U, AtlasInChart O (Q (x u) a b (w u)) j ∧
      atlasCoord φ (Q (x u) a b (w u)) j = Mi zc₀)
    (hQ : ∀ u ∈ U, (fun w' => atlasCoord φ (Q (x u) a b w') j) =ᶠ[𝓝 (w u)]
      fun w' => Mi (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')))
    (hww : ∀ u ∈ U, w₀ (time u) = -w u)
    (hg : ∀ u ∈ U,
      DifferentiableAt ℂ (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (w₀ (time u))) :
    IsTangentSkyGraph O φ (fun _ z => k5AlphaCLM z) Q j (Mi zc₀) a b x w
      (fun k => fderiv ℂ Mi zc₀ (e₀ k)) (fun k => fderiv ℂ Mi zc₀ (f₀ k)) U (M ∘ time) := by
  obtain ⟨hfr, hsy⟩ := an49of_pullback_frame (α₀ j) k5AlphaCLM Mi h zc₀
    (an49of_k5Alpha_differentiable _) hMi hh hα₀ hh0 hnear e₀ f₀ hphys.1 hphys.2.1
  have hpt₀ := hphys.2.2.2.2.2.2
  exact an49of_tangentSkyGraph_transport O₀ φ₀ α₀ Q₀ j zc₀ (!a) (!b) (x₀ ∘ time) (w₀ ∘ time) e₀ f₀
    O φ (fun _ z => k5AlphaCLM z) Q j (Mi zc₀) a b x w U (M ∘ time)
    (fderiv ℂ Mi zc₀) (fun t => -t) (fun t => -t) (fun t => neg_neg t)
    (an49of_tangentSkyGraph_reparam O₀ φ₀ α₀ Q₀ j zc₀ (!a) (!b) x₀ w₀ e₀ f₀ D M hphys
      time U hU hmap hdiff hne)
    hfr hsy hx hw hpt
    (fun u hu t => an49of_hD φ₀ φ Q₀ Q j a b x x₀ w w₀ time Mi zc₀ u (hQ u hu) (hww u hu)
      (hpt₀ (time u) (hmap hu)).2.1 hMi.differentiableAt (hg u hu) t)

private theorem an49of_hilbertSign_ne_zero (j : K5Chart) : generationHilbertFrameSign j ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem an49of_prescribed_near {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P α D Y) (j : K5Chart) (zc₀ : P9Pt) (hopen : IsOpen (D.chart j))
    (hchart : ∀ᶠ y in 𝓝 zc₀, storedMoser Y j true y ∈ D.chart j)
    (hright : ∀ᶠ y in 𝓝 zc₀, storedMoser Y j false (storedMoser Y j true y) = y)
    (hMf : ∀ᶠ y in 𝓝 zc₀,
      DifferentiableAt ℂ (storedMoser Y j false) (storedMoser Y j true y))
    (hMi : ∀ᶠ y in 𝓝 zc₀, DifferentiableAt ℂ (storedMoser Y j true) y) :
    ∀ᶠ y in 𝓝 zc₀,
      (k5AlphaCLM (storedMoser Y j true y)).comp (fderiv ℂ (storedMoser Y j true) y) =
        (generationHilbertFrameSign j /
          Y (.moserMultiplier j false) (storedMoser Y j true y)) • α j y := by
  obtain ⟨_, _, hPj⟩ := hP
  refine an49of_moser_near (α j) (storedMoser Y j false) (storedMoser Y j true)
    (fun z : P9Pt => Y (.moserMultiplier j false) z) zc₀ hright ?_ hMf hMi ?_ ?_
  · filter_upwards [hchart] with y hy
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact (hPj j z hz).2.2.1
  · filter_upwards [hchart] with y hy
    intro h0
    have h1 := (hPj j _ hy).2.2.2.2.1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · filter_upwards [hchart] with y hy
    exact (hPj j _ hy).2.2.2.1

private theorem an49of_skyRead_differentiable {ι : Type}
    (O₀ : ι → ι → Set P9Pt) (φ₀ : ι → ι → P9Pt → P9Pt) (α₀ : ι → P9Pt → (P9Pt →L[ℂ] ℂ))
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt) (j : ι) (zc₀ : P9Pt) (a₀ b₀ : Bool)
    (x₀ : ℂ → MPt) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (D : Set ℂ)
    (M : ℂ → Fin 2 → Fin 2 → ℂ)
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ j zc₀ a₀ b₀ x₀ w₀ e₀ f₀ D M) (s : ℂ) (hs : s ∈ D) :
    DifferentiableAt ℂ (an49ofSkyRead φ₀ Q₀ j a₀ b₀ (x₀ s)) (w₀ s) := by
  by_contra hnd
  obtain ⟨μ, hμ, hsy⟩ := hphys.2.1
  obtain ⟨t, ht⟩ := (hphys.2.2.2.2.2.2 s hs).2.2.2.2.1 0
  have h0 : fderiv ℂ (fun w' => atlasCoord φ₀ (Q₀ (x₀ s) a₀ b₀ w') j) (w₀ s) = 0 :=
    fderiv_zero_of_not_differentiableAt hnd
  have hli := an49of_graph_linearIndependent (α₀ j) zc₀ e₀ f₀ μ hμ hsy (M s)
  apply hli.ne_zero 0
  show e₀ 0 + ∑ l, M s 0 l • f₀ l = 0
  rw [← ht, h0]
  rfl

private theorem an49of_analyticLocalRightOfLeft {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem an49of_moser_local {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (hP : IsPrescribedMoser P α D Y) (j : K5Chart) {z : P9Pt} (hz : z ∈ D.chart j)
    (hopen : IsOpen (D.chart j))
    (hMfA : AnalyticAt ℂ (storedMoser Y j false) z)
    (hMiA : AnalyticAt ℂ (storedMoser Y j true) (storedMoser Y j false z)) :
    storedMoser Y j true (storedMoser Y j false z) = z ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z), storedMoser Y j true y ∈ D.chart j) ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z),
      storedMoser Y j false (storedMoser Y j true y) = y) ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z),
      DifferentiableAt ℂ (storedMoser Y j false) (storedMoser Y j true y)) ∧
    (∀ᶠ y in 𝓝 (storedMoser Y j false z), DifferentiableAt ℂ (storedMoser Y j true) y) := by
  obtain ⟨_, _, hPj⟩ := hP
  have hleft : ∀ᶠ x in 𝓝 z, storedMoser Y j true (storedMoser Y j false x) = x := by
    filter_upwards [hopen.mem_nhds hz] with x hx
    exact (hPj j x hx).2.2.1
  have hzz : storedMoser Y j true (storedMoser Y j false z) = z := hleft.self_of_nhds
  have hcont : Tendsto (storedMoser Y j true) (𝓝 (storedMoser Y j false z)) (𝓝 z) := by
    have h := hMiA.continuousAt.tendsto
    rwa [hzz] at h
  have hfz : ∀ᶠ x in 𝓝 z, AnalyticAt ℂ (storedMoser Y j false) x :=
    hMfA.eventually_analyticAt
  refine ⟨hzz, hcont.eventually_mem (hopen.mem_nhds hz),
    an49of_analyticLocalRightOfLeft _ _ z hMfA hMiA hleft, ?_, ?_⟩
  · exact (hcont.eventually hfz).mono fun _ hy => hy.differentiableAt
  · exact hMiA.eventually_analyticAt.mono fun _ hy => hy.differentiableAt

private theorem an49of_fundamental (clocked : T_5_3_clocked_affine_optical_solution) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U) (S M : ℂ → Fin 2 → Fin 2 → ℂ) (time σX : ℂ → ℂ)
    {m : ℂ} (hm : m ≠ 0) (htime0 : time 0 = 0) (hσ0 : σX 0 ≠ 0)
    (h : ∀ u ∈ U, AnalyticAt ℂ M (time u) ∧ (matDeriv 1 M (time u)).det ≠ 0 ∧
      opticalPotential M (time u) = 0 ∧ S =ᶠ[𝓝 u] M ∘ time ∧ AnalyticAt ℂ time u ∧
      AnalyticAt ℂ σX u ∧ σX u ≠ 0 ∧
      ∀ᶠ s in 𝓝 u, HasDerivAt time ((m * σX s ^ 2)⁻¹) s) :
    IsOpticalFundamentalOn U (opticalPotential S) (an21Fund σX time m) := by
  refine ⟨hU, h0U, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, hσa, -, ht⟩ := h 0 h0U
    have hσd : HasDerivAt σX (deriv σX 0) 0 := hσa.differentiableAt.hasDerivAt
    have htd : HasDerivAt time ((m * σX 0 ^ 2)⁻¹) 0 := ht.self_of_nhds
    have hy : ∀ a b : ℂ, HasDerivAt (an21FundY σX time a b)
        (deriv σX 0 * (a + b * time 0) + σX 0 * (0 + b * (m * σX 0 ^ 2)⁻¹)) 0 :=
      fun a b => hσd.mul ((hasDerivAt_const 0 a).add (htd.const_mul b))
    have e00 : an21FundY σX time (σX 0)⁻¹ (-(m * deriv σX 0)) 0 = 1 := by
      simp only [an21FundY, htime0, mul_zero, add_zero]
      exact mul_inv_cancel₀ hσ0
    have e01 : an21FundY σX time 0 (m * σX 0) 0 = 0 := by
      simp only [an21FundY, htime0, mul_zero, add_zero]
    have e10 : deriv (an21FundY σX time (σX 0)⁻¹ (-(m * deriv σX 0))) 0 = 0 := by
      rw [(hy _ _).deriv, htime0]
      field_simp
      ring
    have e11 : deriv (an21FundY σX time 0 (m * σX 0)) 0 = 1 := by
      rw [(hy _ _).deriv, htime0]
      field_simp
      ring
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [an21Fund, an21FundSol, e00, e01, e10, e11]
  · intro t ht j
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h t ht
    have key : ∀ a b : ℂ,
        HasDerivAt (an21FundY σX time a b) (deriv (an21FundY σX time a b) t) t ∧
        HasDerivAt (deriv (an21FundY σX time a b))
          (-(opticalPotential S t * an21FundY σX time a b t)) t :=
      fun a b => clocked S M time σX m t a b h1 h2 h3 h4 h5 h6 h7 hm h8
    fin_cases j
    · exact key _ _
    · exact key _ _

private theorem an49of_fundamental_of_graph (clocked : T_5_3_clocked_affine_optical_solution)
    {ι : Type} {O₀ : ι → ι → Set (Fin 5 → ℂ)} {φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α₀ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {j : ι} {zc₀ : Fin 5 → ℂ}
    {a₀ b₀ : Bool} {x₀ : ℂ → MPt} {w₀ : ℂ → ℂ × ℂ} {e₀ f₀ : Fin 2 → (Fin 5 → ℂ)}
    {D : Set ℂ} {M : ℂ → Fin 2 → Fin 2 → ℂ}
    (hphys : IsTangentSkyGraph O₀ φ₀ α₀ Q₀ j zc₀ a₀ b₀ x₀ w₀ e₀ f₀ D M)
    (hκ : ∀ s ∈ D, opticalPotential M s = 0)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0 : ℂ) ∈ U) (time σX : ℂ → ℂ) {m : ℂ} (hm : m ≠ 0)
    (htime0 : time 0 = 0) (hσ0 : σX 0 ≠ 0) (hmap : Set.MapsTo time U D)
    (hclock : ∀ u ∈ U, AnalyticAt ℂ time u ∧ AnalyticAt ℂ σX u ∧ σX u ≠ 0 ∧
      ∀ᶠ s in 𝓝 u, HasDerivAt time ((m * σX s ^ 2)⁻¹) s) :
    IsOpticalFundamentalOn U (opticalPotential (M ∘ time)) (an21Fund σX time m) := by
  have hD : IsOpen D := hphys.2.2.1
  have hM : DifferentiableOn ℂ M D := hphys.2.2.2.2.2.1
  refine an49of_fundamental clocked hU h0U (M ∘ time) M time σX hm htime0 hσ0 fun u hu => ?_
  have hs : time u ∈ D := hmap hu
  obtain ⟨h1, h2, h3, h4⟩ := hclock u hu
  exact ⟨hM.analyticAt (hD.mem_nhds hs), (hphys.2.2.2.2.2.2 _ hs).2.2.2.1, hκ _ hs,
    Filter.EventuallyEq.rfl, h1, h2, h3, h4⟩

private theorem an49of_pulledSkyRep_spec {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (x : MPt) (a b : Bool) (u : ℂ × ℂ)
    (hex : ∃ k, (an49ofPhysSky Y Q₀ x a b u).2 ∈ O₀ (an49ofPhysSky Y Q₀ x a b u).1 k ∧
      φ₀ (an49ofPhysSky Y Q₀ x a b u).1 k (an49ofPhysSky Y Q₀ x a b u).2 ∈
        storedMoser Y k false '' V k) :
    ∃ k p, p ∈ storedMoser Y k false '' V k ∧
      an49PulledSkyRep Y V O₀ φ₀ Q₀ x a b u = (k, storedMoser Y k true p) ∧
      ((k = (an49ofPhysSky Y Q₀ x a b u).1 ∧ p = (an49ofPhysSky Y Q₀ x a b u).2) ∨
        ((an49ofPhysSky Y Q₀ x a b u).2 ∈ O₀ (an49ofPhysSky Y Q₀ x a b u).1 k ∧
          p = φ₀ (an49ofPhysSky Y Q₀ x a b u).1 k (an49ofPhysSky Y Q₀ x a b u).2)) := by
  by_cases h1 : (an49ofPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (an49ofPhysSky Y Q₀ x a b u).1 false ''
        V (an49ofPhysSky Y Q₀ x a b u).1
  · exact ⟨_, _, h1, an49of_ite_pos h1, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨hex.choose, _, hex.choose_spec.2, ?_, Or.inr ⟨hex.choose_spec.1, rfl⟩⟩
    exact (an49of_ite_neg h1).trans (an49of_dite_pos hex)

private theorem an49of_rep_read {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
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

private theorem an49of_pulledSky_read {r : ℝ} {Y : StoredRayTuple ℂ} {V : K5Chart → Set P9Pt}
    {U₀ : K5Chart → Set P9Pt} {O₀ : K5Chart → K5Chart → Set P9Pt}
    {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt} {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt}
    (hatlas : IsHoloAtlas 5 U₀ O₀ φ₀)
    (left : ∀ k, ∀ v ∈ V k, storedMoser Y k true (storedMoser Y k false v) = v)
    {x : MPt} {a b : Bool} {u : ℂ × ℂ} (j : K5Chart)
    (hin : x ∈ Metric.ball (0 : MPt) r → (an49ofPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y (an49ofPhysSky Y Q₀ x a b u).1 false '' V (an49ofPhysSky Y Q₀ x a b u).1)
    (hj : (an49ofPhysSky Y Q₀ x a b u).2 ∈ O₀ (an49ofPhysSky Y Q₀ x a b u).1 j)
    (himg : φ₀ (an49ofPhysSky Y Q₀ x a b u).1 j (an49ofPhysSky Y Q₀ x a b u).2 ∈
      storedMoser Y j false '' V j) :
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀)
        (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j ∧
      atlasCoord (launchConjugateTransition Y φ₀)
          (an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u) j =
        storedMoser Y j true
          (φ₀ (an49ofPhysSky Y Q₀ x a b u).1 j (an49ofPhysSky Y Q₀ x a b u).2) := by
  by_cases hx : x ∈ Metric.ball (0 : MPt) r
  · have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u =
        ((an49ofPhysSky Y Q₀ x a b u).1,
          storedMoser Y (an49ofPhysSky Y Q₀ x a b u).1 true (an49ofPhysSky Y Q₀ x a b u).2) :=
      an49of_ite_pos hx
    rw [e]
    exact an49of_rep_read hatlas left _ _ _ j _ (hin hx) (Or.inl ⟨rfl, rfl⟩) hj himg
  · obtain ⟨k, p, hp, heq, hcase⟩ :=
      an49of_pulledSkyRep_spec (V := V) (O₀ := O₀) (φ₀ := φ₀) x a b u ⟨j, hj, himg⟩
    have e : an49MixSky r (launchPulledSky Y Q₀) (an49PulledSkyRep Y V O₀ φ₀ Q₀) x a b u =
        (k, storedMoser Y k true p) :=
      (an49of_ite_neg hx).trans heq
    rw [e]
    exact an49of_rep_read hatlas left _ _ k j p hp hcase hj himg

theorem S_6_2_an49_optics_first_v1 :
    T_5_3_clocked_affine_optical_solution → T_6_2_an49_optics_first := by
  intro clocked P α₀ D Y hP U₀ O₀ φ₀ hatlas Q₀ j z a b x₀ w₀ e₀ f₀ Dp M hphys hκ
    time U hU h0U hmap hdiff hne σX m hm htime0 hσ0 hclock x w hz hopen hMfA hMiA hμd hα₀
    hx hw hev hww hin hjin
  obtain ⟨hzz, hchart, hright, hMf, hMi⟩ := an49of_moser_local hP j hz hopen hMfA hMiA
  have left : ∀ k, ∀ v ∈ D.chart k, storedMoser Y k true (storedMoser Y k false v) = v := by
    obtain ⟨_, _, hPj⟩ := hP
    exact fun k v hv => (hPj k v hv).2.2.1
  have hμd' : DifferentiableAt ℂ (fun z' : P9Pt => Y (.moserMultiplier j false) z')
      (storedMoser Y j true (storedMoser Y j false z)) := by
    rw [hzz]
    exact hμd
  have hnear := an49of_prescribed_near hP j (storedMoser Y j false z) hopen hchart hright hMf hMi
  have hμ0 : Y (.moserMultiplier j false) (storedMoser Y j true (storedMoser Y j false z)) ≠ 0 := by
    obtain ⟨_, _, hPj⟩ := hP
    intro h0
    have h1 := (hPj j _ hchart.self_of_nhds).2.2.2.2.1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hμc : DifferentiableAt ℂ
      (fun y : P9Pt => Y (.moserMultiplier j false) (storedMoser Y j true y))
      (storedMoser Y j false z) :=
    DifferentiableAt.comp (g := fun z' : P9Pt => Y (.moserMultiplier j false) z')
      (f := storedMoser Y j true) (storedMoser Y j false z) hμd' hMiA.differentiableAt
  have hh : DifferentiableAt ℂ (fun y : P9Pt => generationHilbertFrameSign j /
      Y (.moserMultiplier j false) (storedMoser Y j true y)) (storedMoser Y j false z) := by
    have h2 : DifferentiableAt ℂ (fun y : P9Pt => generationHilbertFrameSign j *
        (Y (.moserMultiplier j false) (storedMoser Y j true y))⁻¹) (storedMoser Y j false z) :=
      (differentiableAt_const _).mul (hμc.fun_inv hμ0)
    simpa only [div_eq_mul_inv] using h2
  have hval : ∀ u ∈ U,
      an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w u) = storedMoser Y j false z := by
    intro u hu
    have h := (hphys.2.2.2.2.2.2 (time u) (hmap hu)).2.1
    rw [hww u hu] at h
    exact h
  have hg : ∀ u ∈ U,
      DifferentiableAt ℂ (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u))) (w₀ (time u)) :=
    fun u hu => an49of_skyRead_differentiable O₀ φ₀ α₀ Q₀ j (storedMoser Y j false z) (!a) (!b)
      x₀ w₀ e₀ f₀ Dp M hphys (time u) (hmap hu)
  have himg : ∀ u ∈ U, ∀ᶠ w' in 𝓝 (w u),
      φ₀ (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1 j (Q₀ (x₀ (time u)) (!a) (!b) (-w')).2 ∈
        storedMoser Y j false '' D.chart j := by
    intro u hu
    have hgu := hg u hu
    rw [hww u hu] at hgu
    have hc : ContinuousAt
        (fun w' : ℂ × ℂ => an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) (w u) :=
      ContinuousAt.comp (g := an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)))
        (f := fun w' : ℂ × ℂ => -w') hgu.continuousAt continuous_neg.continuousAt
    have hnb : ∀ᶠ y in 𝓝 (storedMoser Y j false z), y ∈ storedMoser Y j false '' D.chart j := by
      filter_upwards [hchart, hright] with y h1 h2
      exact ⟨_, h1, h2⟩
    rw [← hval u hu] at hnb
    filter_upwards [hc.eventually hnb] with w' hw'
    exact hw'
  have hps : ∀ u ∈ U, ∀ w' : ℂ × ℂ,
      an49ofPhysSky Y Q₀ (x u) a b w' = Q₀ (x₀ (time u)) (!a) (!b) (-w') := by
    intro u hu w'
    show Q₀ (storedEval Y true (x u)) (!a) (!b) (-w'.1, -w'.2) = Q₀ (x₀ (time u)) (!a) (!b) (-w')
    rw [hev u hu]
    rfl
  have hread : ∀ u ∈ U, ∀ᶠ w' in 𝓝 (w u),
      AtlasInChart (launchConjugateOverlap Y D.chart O₀ φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
          (x u) a b w') j ∧
      atlasCoord (launchConjugateTransition Y φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
          (x u) a b w') j =
        storedMoser Y j true (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) := by
    intro u hu
    filter_upwards [hjin u hu, himg u hu] with w' hj hi
    rw [← hps u hu w'] at hj hi
    have hin' : x u ∈ Metric.ball (0 : MPt) D.pointRadius →
        (an49ofPhysSky Y Q₀ (x u) a b w').2 ∈ storedMoser Y (an49ofPhysSky Y Q₀ (x u) a b w').1
          false '' D.chart (an49ofPhysSky Y Q₀ (x u) a b w').1 := by
      intro hb
      rw [hps u hu w']
      exact hin u hu hb w'
    have h := an49of_pulledSky_read (r := D.pointRadius) hatlas left j hin' hj hi
    show _ ∧ _ = storedMoser Y j true
      (φ₀ (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1 j (Q₀ (x₀ (time u)) (!a) (!b) (-w')).2)
    rw [← hps u hu w']
    exact h
  have hpt : ∀ u ∈ U,
      AtlasInChart (launchConjugateOverlap Y D.chart O₀ φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
          (x u) a b (w u)) j ∧
      atlasCoord (launchConjugateTransition Y φ₀)
        (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
          (x u) a b (w u)) j =
        storedMoser Y j true (storedMoser Y j false z) := by
    intro u hu
    obtain ⟨h1, h2⟩ := (hread u hu).self_of_nhds
    refine ⟨h1, ?_⟩
    rw [h2, hval u hu]
  have hQ : ∀ u ∈ U, (fun w' => atlasCoord (launchConjugateTransition Y φ₀)
      (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
        (x u) a b w') j) =ᶠ[𝓝 (w u)]
      fun w' => storedMoser Y j true (an49ofSkyRead φ₀ Q₀ j (!a) (!b) (x₀ (time u)) (-w')) :=
    fun u hu => (hread u hu).mono fun _ h => h.2
  have h := an49of_normalized_tangentSkyGraph O₀ φ₀ α₀ Q₀ j (storedMoser Y j false z) a b x₀ w₀
    e₀ f₀ Dp M hphys time U hU hmap hdiff hne (launchConjugateOverlap Y D.chart O₀ φ₀)
    (launchConjugateTransition Y φ₀)
    (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)) x w
    (storedMoser Y j true)
    (fun y : P9Pt => generationHilbertFrameSign j /
      Y (.moserMultiplier j false) (storedMoser Y j true y))
    hMiA hh (div_ne_zero (an49of_hilbertSign_ne_zero j) hμ0) hα₀ hnear hx hw hpt hQ hww hg
  rw [hzz] at h
  exact ⟨h, an49of_fundamental_of_graph clocked hphys hκ hU h0U time σX hm htime0 hσ0 hmap
    hclock⟩

end ProjectiveTwistorEinsteinGerms.Cards
