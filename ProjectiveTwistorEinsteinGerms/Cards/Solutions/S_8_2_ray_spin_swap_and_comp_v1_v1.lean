module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_ray_spin_swap_and_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_2_ray_spin_swap_and_comp_v1` (Theorem 8.2 Block CL-C2)

Proves:
1. Strict involutivity and functoriality of `spinSwapRayTuple` and `spinSwapRayHom` on
   `IsFixedMarkIsometryVia`, `IsRayObjectT`, `RayRecoversT`, `IsRayComparisonT`,
   `IsContactDualTranslation`, and `IsProp81ChartComparison`;
2. Conversion of any `IsRayComparisonT` into an `IsContactSkyComparison` with the canonical
   multiplier `rayComparisonContactMult`;
3. General composition of `IsContactSkyComparison`s along the compact central sky;
4. Transport of `IsContactSkyComparison` across `spinSwapRayTuple` to `curvedConormalSkySwapped`;
5. Holomorphic `P81SourceComparison` chart lifts `IsCotangentChartLift` from any
   `IsContactSkyComparison`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Elementary linear-algebra and calculus helpers for `spinSwapPoint` -/

private def spinSwapCLE : Point ≃L[ℂ] Point :=
  { toFun := spinSwapPoint
    invFun := spinSwapPoint
    left_inv := fun x => by ext i; rcases i with ⟨a, b⟩; rfl
    right_inv := fun x => by ext i; rcases i with ⟨a, b⟩; rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := continuous_pi fun i => continuous_apply (spinSwapIdx i)
    continuous_invFun := continuous_pi fun i => continuous_apply (spinSwapIdx i) }

private def prodSwapCLE : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  { toFun := fun z => (z.2, z.1)
    invFun := fun z => (z.2, z.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := continuous_snd.prodMk continuous_fst
    continuous_invFun := continuous_snd.prodMk continuous_fst }

private lemma spinSwapPoint_inv (x : Point) : spinSwapPoint (spinSwapPoint x) = x := by
  ext i; rcases i with ⟨a, b⟩; rfl

private lemma spinSwapPoint_zero : spinSwapPoint 0 = 0 := rfl

private lemma spinSwapPoint_continuous : Continuous spinSwapPoint :=
  continuous_pi fun i => continuous_apply (spinSwapIdx i)

private def mptProdSwapCLE : (MPt × (ℂ × ℂ)) ≃L[ℂ] (MPt × (ℂ × ℂ)) :=
  { toFun := fun y => (spinSwapPoint y.1, (y.2.2, y.2.1))
    invFun := fun y => (spinSwapPoint y.1, (y.2.2, y.2.1))
    left_inv := fun y => Prod.ext (spinSwapPoint_inv y.1) rfl
    right_inv := fun y => Prod.ext (spinSwapPoint_inv y.1) rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := (spinSwapPoint_continuous.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
    continuous_invFun := (spinSwapPoint_continuous.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)) }

private lemma spinSwapCLE_apply (v : Point) : spinSwapCLE.toContinuousLinearMap v = spinSwapPoint v :=
  rfl

private lemma spinSwapPoint_single (i : Index) (c : ℂ) :
    spinSwapPoint (Pi.single i c) = Pi.single (spinSwapIdx i) c := by
  ext j
  rcases i with ⟨a, b⟩
  rcases j with ⟨d, e⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    simp [spinSwapPoint, spinSwapIdx]

private lemma spinSwapPoint_hasFDerivAt (x : Point) :
    HasFDerivAt spinSwapPoint spinSwapCLE.toContinuousLinearMap x :=
  spinSwapCLE.toContinuousLinearMap.hasFDerivAt

private lemma prodSwap_hasFDerivAt (z : ℂ × ℂ) :
    HasFDerivAt (fun w : ℂ × ℂ => (w.2, w.1)) prodSwapCLE.toContinuousLinearMap z :=
  prodSwapCLE.toContinuousLinearMap.hasFDerivAt

private lemma mptProdSwap_hasFDerivAt (y : MPt × (ℂ × ℂ)) :
    HasFDerivAt (fun w : MPt × (ℂ × ℂ) => (spinSwapPoint w.1, (w.2.2, w.2.1)))
      mptProdSwapCLE.toContinuousLinearMap y :=
  mptProdSwapCLE.toContinuousLinearMap.hasFDerivAt

private lemma spinSwapPoint_analyticAt (x : Point) : AnalyticAt ℂ spinSwapPoint x :=
  spinSwapCLE.toContinuousLinearMap.analyticAt x

private lemma spinSwapPoint_tendsto (x : Point) :
    Tendsto spinSwapPoint (𝓝 (spinSwapPoint x)) (𝓝 x) := by
  simpa only [spinSwapPoint_inv] using
    (spinSwapPoint_continuous.continuousAt (x := spinSwapPoint x)).tendsto

private lemma spinSwap_conj_hasFDerivAt_id {ψ : Point → Point}
    (hD0 : HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) 0) :
    HasFDerivAt (fun x => spinSwapPoint (ψ (spinSwapPoint x)))
      (ContinuousLinearMap.id ℂ Point) 0 := by
  have h1 : HasFDerivAt (fun x => ψ (spinSwapPoint x))
      ((ContinuousLinearMap.id ℂ Point).comp spinSwapCLE.toContinuousLinearMap) 0 :=
    hD0.comp (0 : Point) (spinSwapPoint_hasFDerivAt 0)
  have h2 : HasFDerivAt spinSwapPoint spinSwapCLE.toContinuousLinearMap
      ((fun x => ψ (spinSwapPoint x)) 0) :=
    spinSwapPoint_hasFDerivAt _
  have h3 := h2.comp (f := fun x => ψ (spinSwapPoint x)) (0 : Point) h1
  have hcomp :
      spinSwapCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℂ Point).comp spinSwapCLE.toContinuousLinearMap) =
        ContinuousLinearMap.id ℂ Point := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, spinSwapCLE_apply]
    exact congrFun (spinSwapPoint_inv v) i
  simpa only [Function.comp_def, hcomp] using h3

private lemma spinSwapMatrix_metric : spinSwapMatrix FixedTangent.metric = FixedTangent.metric := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  simp only [spinSwapMatrix, spinSwapIdx, FixedTangent.metric]
  ring

private lemma spinSwapMatrix_mulVec (M : Matrix Index Index ℂ) (v : Point) :
    (spinSwapMatrix M).mulVec v = spinSwapPoint (M.mulVec (spinSwapPoint v)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, spinSwapMatrix, spinSwapPoint]
  exact Fintype.sum_equiv spinSwapEquiv _ _ fun j => rfl

private lemma spinSwapMatrix_trace (M : Matrix Index Index ℂ) :
    (spinSwapMatrix M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, spinSwapMatrix]
  exact Fintype.sum_equiv spinSwapEquiv _ _ fun j => rfl

private lemma rayKodModel_spinSwap (lam π : Fin 2 → ℂ) (v : MPt) :
    rayKodModel lam π (spinSwapPoint v) = rayKodModel π lam v := by
  unfold rayKodModel spinSwapPoint
  refine Fintype.sum_equiv spinSwapEquiv _ _ fun p => ?_
  refine Fintype.sum_equiv spinSwapEquiv _ _ fun q => ?_
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  simp only [spinSwapEquiv, Equiv.coe_fn_mk, spinSwapIdx, FixedTangent.metric]
  ring

private lemma p1p1Same_swap {a b a' b' : Bool} {z z' : ℂ × ℂ} :
    P1P1Same a b z a' b' z' ↔ P1P1Same b a (z.2, z.1) b' a' (z'.2, z'.1) :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

private lemma clc_atlas_overlap_mem {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ)
    {p : ι × (Fin n → ℂ)} {j₀ j : ι}
    (hj₀ : AtlasInChart O p j₀) (hj : AtlasInChart O p j) :
    atlasCoord φ p j₀ ∈ O j₀ j := by
  have h1 : φ p.1 j₀ p.2 ∈ O j₀ p.1 := hAtlas.2.2.2.2.1 p.1 j₀ hj₀
  have h2 : φ j₀ p.1 (φ p.1 j₀ p.2) = p.2 := hAtlas.2.2.2.2.2.1 p.1 j₀ p.2 hj₀
  have h3 := hAtlas.2.2.2.2.2.2.1 j₀ p.1 j (φ p.1 j₀ p.2) h1 (by rwa [h2])
  exact h3.1

private lemma clc_spinSwapRayTuple_inv {ι : Type} (S : RayTuple ι) :
    spinSwapRayTuple (spinSwapRayTuple S) = S := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  simp only [spinSwapRayTuple, spinSwapPoint_inv, Prod.mk.eta]

private lemma clc_spinSwapRayHom_inv {ι κ : Type} (h : RayHom ι κ) :
    spinSwapRayHom (spinSwapRayHom h) = h := by
  rcases h with ⟨ψ, V, V', f, f', B⟩
  simp only [spinSwapRayHom, spinSwapPoint_inv]

private lemma clc_isFixedMarkIsometryVia_swap (F : Point → Point) (g h : MetricField)
    (hF : IsFixedMarkIsometryVia F g h) :
    IsFixedMarkIsometryVia (fun x => spinSwapPoint (F (spinSwapPoint x)))
      (spinSwapMetric g) (spinSwapMetric h) := by
  rcases hF with ⟨hAna, h0, hD0, hPull⟩
  let Fsw : Point → Point := fun x => spinSwapPoint (F (spinSwapPoint x))
  have hAna_sw : AnalyticAt ℂ Fsw 0 :=
    (spinSwapPoint_analyticAt 0).comp_of_eq
      (hAna.comp_of_eq (spinSwapPoint_analyticAt 0) rfl) h0
  have h0_sw : Fsw 0 = 0 := by simp only [Fsw, spinSwapPoint_zero, h0]
  have hD0_sw : HasFDerivAt Fsw (ContinuousLinearMap.id ℂ Point) 0 :=
    spinSwap_conj_hasFDerivAt_id hD0
  have hDiff_ev : ∀ᶠ x in 𝓝 (0 : Point), DifferentiableAt ℂ F x :=
    hAna.eventually_analyticAt.mono fun x hx => hx.differentiableAt
  have hPull_sw :
      ActualNonlinearMetricPullback.pullback Fsw (spinSwapMetric h) =ᶠ[𝓝 (0 : Point)]
        spinSwapMetric g := by
    have hEv := (spinSwapPoint_tendsto 0).eventually (hPull.and hDiff_ev)
    filter_upwards [hEv] with x ⟨hxPull, hxDiff⟩
    have hD_Fsw : fderiv ℂ Fsw x =
        spinSwapCLE.toContinuousLinearMap.comp
          ((fderiv ℂ F (spinSwapPoint x)).comp spinSwapCLE.toContinuousLinearMap) := by
      have hcomp := (spinSwapPoint_hasFDerivAt (F (spinSwapPoint x))).comp x
        (hxDiff.hasFDerivAt.comp x (spinSwapPoint_hasFDerivAt x))
      exact hcomp.fderiv
    have hJac : ∀ a i, ActualNonlinearMetricPullback.jacobian Fsw x a i =
        ActualNonlinearMetricPullback.jacobian F (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx i) := by
      intro a i
      rw [ActualNonlinearMetricPullback.jacobian_apply, ActualNonlinearMetricPullback.jacobian_apply,
        hD_Fsw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        spinSwapCLE_apply, spinSwapCLE_apply, spinSwapPoint_single]
      rfl
    ext i j
    have hEq := congrFun (congrFun hxPull (spinSwapIdx i)) (spinSwapIdx j)
    simp only [ActualNonlinearMetricPullback.pullback, Matrix.mul_apply, Matrix.transpose_apply,
      spinSwapMetric, spinSwapMatrix] at hEq ⊢
    rw [← hEq]
    refine Fintype.sum_equiv spinSwapEquiv _ _ fun b => ?_
    rw [hJac b j]
    congr 1
    refine Fintype.sum_equiv spinSwapEquiv _ _ fun a => ?_
    rw [hJac a i]
    have hFx : spinSwapPoint (Fsw x) = F (spinSwapPoint x) := spinSwapPoint_inv _
    rw [hFx]
    rfl
  exact ⟨hAna_sw, h0_sw, hD0_sw, hPull_sw⟩

/-! ### Part 1: Functoriality of `spinSwapRayTuple` and `spinSwapRayHom` -/

private lemma clc_skyVecSection_swap {ι : Type} {n r : ℕ}
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) (k l : ℤ)
    (s : Bool → Bool → ℂ × ℂ → ι → (Fin r → ℂ))
    (hs : IsSkyVecSection O φ G σ k l s) :
    IsSkyVecSection O φ G (fun a b z => σ b a (z.2, z.1)) l k
      (fun a b z i => s b a (z.2, z.1) i) := by
  rcases hs with ⟨hDiff, hTrans, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b i z hz
    have hD : DifferentiableWithinAt ℂ (fun w : ℂ × ℂ => s b a w i)
        {w | AtlasInChart O (σ b a w) i} (prodSwapCLE z) := hDiff b a i (z.2, z.1) hz
    exact hD.comp z prodSwapCLE.differentiableAt.differentiableWithinAt (fun w hw => hw)
  · intro a b z i j hi hj
    exact hTrans b a (z.2, z.1) i j hi hj
  · intro b z i hz1 hi1 hi2
    exact h2 b (z.2, z.1) i hz1 hi1 hi2
  · intro a z i hz2 hi1 hi2
    exact h1 a (z.2, z.1) i hz2 hi1 hi2

private lemma clc_skyLineSection_swap {ι : Type} {n : ℕ}
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (lam : ι → ι → (Fin n → ℂ) → ℂ)
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) (k l : ℤ)
    (s : Bool → Bool → ℂ × ℂ → ι → ℂ)
    (hs : IsSkyLineSection O φ lam σ k l s) :
    IsSkyLineSection O φ lam (fun a b z => σ b a (z.2, z.1)) l k
      (fun a b z i => s b a (z.2, z.1) i) := by
  rcases hs with ⟨hDiff, hTrans, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b i z hz
    have hD : DifferentiableWithinAt ℂ (fun w : ℂ × ℂ => s b a w i)
        {w | AtlasInChart O (σ b a w) i} (prodSwapCLE z) := hDiff b a i (z.2, z.1) hz
    exact hD.comp z prodSwapCLE.differentiableAt.differentiableWithinAt (fun w hw => hw)
  · intro a b z i j hi hj
    exact hTrans b a (z.2, z.1) i j hi hj
  · intro b z i hz1 hi1 hi2
    exact h2 b (z.2, z.1) i hz1 hi1 hi2
  · intro a z i hz2 hi1 hi2
    exact h1 a (z.2, z.1) i hz2 hi1 hi2

private lemma clc_skyKod_swap {ι : Type}
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (x v : MPt) (a b : Bool) (z : ℂ × ℂ) (j : ι)
    (hDiff : DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' b a (z.2, z.1)) j) (spinSwapPoint x)) :
    skyKod φ α (fun x' a' b' z' => Q (spinSwapPoint x') b' a' (z'.2, z'.1)) x v a b z j =
      skyKod φ α Q (spinSwapPoint x) (spinSwapPoint v) b a (z.2, z.1) j := by
  unfold skyKod
  have hcomp :
      fderiv ℂ (fun x' => atlasCoord φ (Q (spinSwapPoint x') b a (z.2, z.1)) j) x =
        (fderiv ℂ (fun x' => atlasCoord φ (Q x' b a (z.2, z.1)) j) (spinSwapPoint x)).comp
          spinSwapCLE.toContinuousLinearMap :=
    (hDiff.hasFDerivAt.comp x (spinSwapPoint_hasFDerivAt x)).fderiv
  rw [hcomp]
  rfl

private lemma clc_isSkyIncidence_swap {ι : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (hInc : IsSkyIncidence U O φ α c Q) :
    IsSkyIncidence U O φ α c (fun x a b z => Q (spinSwapPoint x) b a (z.2, z.1)) := by
  rcases hInc with ⟨hAtlas, hCont, ⟨W, hW, hHol⟩, hSkyEv⟩
  let Qsw : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) :=
    fun x a b z => Q (spinSwapPoint x) b a (z.2, z.1)
  have hWsw : spinSwapPoint ⁻¹' W ∈ 𝓝 (0 : MPt) :=
    (spinSwapPoint_tendsto 0) (by simpa only [spinSwapPoint_zero] using hW)
  refine ⟨hAtlas, hCont, ⟨spinSwapPoint ⁻¹' W, hWsw, ?_⟩, ?_⟩
  · intro a b y hy
    obtain ⟨j, hIn, hDiff⟩ := hHol b a (spinSwapPoint y.1, (y.2.2, y.2.1)) ⟨hy.1, Set.mem_univ _⟩
    refine ⟨j, ?_, ?_⟩
    · exact (mptProdSwapCLE.continuous.continuousAt (x := y)).tendsto.eventually hIn
    · exact hDiff.comp y mptProdSwapCLE.differentiableAt
  · have hWopen : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ spinSwapPoint ⁻¹' W := hWsw
    have hEv := ((spinSwapPoint_tendsto 0).eventually hSkyEv).and hWopen
    filter_upwards [hEv] with x ⟨hxSky, hxW⟩
    rcases hxSky with ⟨hCompat, ⟨hInj, hDInj⟩, hLeg, ⟨s, hs, hsNZ⟩, hKodInj, hKodSurj, hSubm⟩
    have hDiffAt : ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι),
        AtlasInChart O (Q (spinSwapPoint x) b a (z.2, z.1)) j →
        DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) j)
          (spinSwapPoint x, (z.2, z.1)) := by
      intro a b z j hj
      obtain ⟨j₀, hIn₀, hDiff₀⟩ := hHol b a (spinSwapPoint x, (z.2, z.1)) ⟨hxW, Set.mem_univ _⟩
      have hj₀ : AtlasInChart O (Q (spinSwapPoint x) b a (z.2, z.1)) j₀ := hIn₀.self_of_nhds
      have hMemO₀ : atlasCoord φ (Q (spinSwapPoint x) b a (z.2, z.1)) j₀ ∈ O j₀ j :=
        clc_atlas_overlap_mem hAtlas hj₀ hj
      have hOpenO : O j₀ j ∈ 𝓝 (atlasCoord φ (Q (spinSwapPoint x) b a (z.2, z.1)) j₀) :=
        (hAtlas.2.1 j₀ j).1.mem_nhds hMemO₀
      have hEqEv : ∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (spinSwapPoint x, (z.2, z.1)),
          atlasCoord φ (Q y.1 b a y.2) j = φ j₀ j (atlasCoord φ (Q y.1 b a y.2) j₀) := by
        have hMemO : ∀ᶠ y in 𝓝 (spinSwapPoint x, (z.2, z.1)),
            atlasCoord φ (Q y.1 b a y.2) j₀ ∈ O j₀ j :=
          hDiff₀.continuousAt.eventually hOpenO
        filter_upwards [hIn₀, hMemO] with y hyIn hyO
        exact (hAtlas.2.2.2.2.2.2.1 _ j₀ j _ hyIn hyO).2.symm
      have hφDiff : DifferentiableAt ℂ (φ j₀ j) (atlasCoord φ (Q (spinSwapPoint x) b a (z.2, z.1)) j₀) :=
        (hAtlas.2.2.2.1 j₀ j).differentiableAt hOpenO
      have hComp : DifferentiableAt ℂ
          (fun y' : MPt × (ℂ × ℂ) => φ j₀ j (atlasCoord φ (Q y'.1 b a y'.2) j₀))
          (spinSwapPoint x, (z.2, z.1)) :=
        hφDiff.comp (f := fun y' : MPt × (ℂ × ℂ) => atlasCoord φ (Q y'.1 b a y'.2) j₀)
          (spinSwapPoint x, (z.2, z.1)) hDiff₀
      exact hComp.congr_of_eventuallyEq hEqEv
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨fun a b z i => s b a (z.2, z.1) i, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a b z a' b' z' hSame
      exact hCompat b a (z.2, z.1) b' a' (z'.2, z'.1) (p1p1Same_swap.mp hSame)
    · intro a b z a' b' z' hSame
      exact p1p1Same_swap.mpr (hInj b a (z.2, z.1) b' a' (z'.2, z'.1) hSame)
    · intro a b z j hj
      have hDz : DifferentiableAt ℂ (fun z' => atlasCoord φ (Q (spinSwapPoint x) b a z') j) (z.2, z.1) :=
        (hDiffAt a b z j hj).comp (f := fun z' : ℂ × ℂ => (spinSwapPoint x, z')) (z.2, z.1)
          ((differentiableAt_const (spinSwapPoint x)).prodMk differentiableAt_id)
      have hEq : fderiv ℂ (fun z' => atlasCoord φ (Qsw x a b z') j) z =
          (fderiv ℂ (fun z' => atlasCoord φ (Q (spinSwapPoint x) b a z') j) (z.2, z.1)).comp
            prodSwapCLE.toContinuousLinearMap := by
        have hFD := hDz.hasFDerivAt.comp z (prodSwap_hasFDerivAt z)
        exact hFD.fderiv
      rw [hEq]
      exact (hDInj b a (z.2, z.1) j hj).comp prodSwapCLE.injective
    · intro a b z j hj w
      have hDz : DifferentiableAt ℂ (fun z' => atlasCoord φ (Q (spinSwapPoint x) b a z') j) (z.2, z.1) :=
        (hDiffAt a b z j hj).comp (f := fun z' : ℂ × ℂ => (spinSwapPoint x, z')) (z.2, z.1)
          ((differentiableAt_const (spinSwapPoint x)).prodMk differentiableAt_id)
      have hEq : fderiv ℂ (fun z' => atlasCoord φ (Qsw x a b z') j) z =
          (fderiv ℂ (fun z' => atlasCoord φ (Q (spinSwapPoint x) b a z') j) (z.2, z.1)).comp
            prodSwapCLE.toContinuousLinearMap := by
        have hFD := hDz.hasFDerivAt.comp z (prodSwap_hasFDerivAt z)
        exact hFD.fderiv
      rw [hEq]
      exact hLeg b a (z.2, z.1) j hj (w.2, w.1)
    · exact clc_skyLineSection_swap O φ c (Q (spinSwapPoint x)) (-1) (-1) s hs
    · intro a b z i hi
      exact hsNZ b a (z.2, z.1) i hi
    · intro v hv
      have hv' : spinSwapPoint v = 0 := by
        apply hKodInj (spinSwapPoint v)
        intro b a z j hj
        have hDx : DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' b a z) j) (spinSwapPoint x) :=
          (hDiffAt a b (z.2, z.1) j hj).comp (f := fun x' : MPt => (x', z)) (spinSwapPoint x)
            (differentiableAt_id.prodMk (differentiableAt_const z))
        have hEq := clc_skyKod_swap φ α Q x v a b (z.2, z.1) j hDx
        simpa only [hEq] using hv a b (z.2, z.1) j hj
      calc v = spinSwapPoint (spinSwapPoint v) := (spinSwapPoint_inv v).symm
        _ = 0 := by rw [hv']; rfl
    · intro s₀ hs₀
      obtain ⟨v₀, hv₀⟩ := hKodSurj (fun b a z j => s₀ a b (z.2, z.1) j)
        (clc_skyLineSection_swap O φ c (Qsw x) 0 0 s₀ hs₀)
      refine ⟨spinSwapPoint v₀, fun a b z j hj => ?_⟩
      have hDx : DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' b a (z.2, z.1)) j) (spinSwapPoint x) :=
        (hDiffAt a b z j hj).comp (f := fun x' : MPt => (x', (z.2, z.1))) (spinSwapPoint x)
          (differentiableAt_id.prodMk (differentiableAt_const (z.2, z.1)))
      rw [clc_skyKod_swap φ α Q x (spinSwapPoint v₀) a b z j hDx, spinSwapPoint_inv]
      exact hv₀ b a (z.2, z.1) j hj
    · intro a b z j hj
      have hEq : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Qsw y.1 a b y.2) j) (x, z) =
          (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) j)
              (spinSwapPoint x, (z.2, z.1))).comp mptProdSwapCLE.toContinuousLinearMap := by
        have hFD := (hDiffAt a b z j hj).hasFDerivAt.comp (x, z) (mptProdSwap_hasFDerivAt (x, z))
        exact hFD.fderiv
      rw [hEq]
      exact (hSubm b a (z.2, z.1) j hj).comp mptProdSwapCLE.surjective

private lemma clc_isRayFrameAt_swap {ι : Type}
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ)
    (x : MPt)
    (hF : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm (spinSwapPoint x)) :
    let Qsw : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) :=
      fun x' a b z => Q (spinSwapPoint x') b a (z.2, z.1)
    let Esw : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
      fun x' k a b z i => E (spinSwapPoint x') k b a (z.2, z.1) i
    let Asw : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
      fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
    IsRayFrameAt O φ Qsw G H I Y T Esw Asw (fun x' => ιI (spinSwapPoint x'))
      (fun x' => ξ (spinSwapPoint x')) (fun x' => Hm (spinSwapPoint x')) x := by
  intro Qsw Esw Asw
  rcases hF with ⟨hSec, hDξ, hDA, hPt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact clc_skyVecSection_swap O φ G (Q (spinSwapPoint x)) 0 0 (E (spinSwapPoint x) k) (hSec k)
  · exact hDξ.comp x spinSwapCLE.differentiableAt
  · intro l k
    have hPost : DifferentiableAt ℂ
        (fun L : MPt →L[ℂ] ℂ => L.comp spinSwapCLE.toContinuousLinearMap) (A (spinSwapPoint x) l k) :=
      (ContinuousLinearMap.compL ℂ MPt MPt ℂ |>.flip spinSwapCLE.toContinuousLinearMap).differentiableAt
    exact hPost.comp x ((hDA l k).comp x spinSwapCLE.differentiableAt)
  · intro a b z i hi
    rcases hPt b a (z.2, z.1) i hi with ⟨hLI, hDE, hI, hY, hHm, hKer⟩
    refine ⟨hLI, ?_, hI, hY, hHm, ?_⟩
    · intro k
      exact (hDE k).comp (x, z) mptProdSwapCLE.differentiableAt
    · intro v w hQker k
      have hQcomp :
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Qsw y.1 a b y.2) i) (x, z) (v, w) =
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) i)
            (spinSwapPoint x, (z.2, z.1)) (spinSwapPoint v, (w.2, w.1)) := by
        by_cases hD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) i)
            (spinSwapPoint x, (z.2, z.1))
        · have hc : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Qsw y.1 a b y.2) i) (x, z) =
              (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) i)
                (spinSwapPoint x, (z.2, z.1))).comp mptProdSwapCLE.toContinuousLinearMap := by
            have hFD := hD.hasFDerivAt.comp (x, z) (mptProdSwap_hasFDerivAt (x, z))
            exact hFD.fderiv
          rw [hc]; rfl
        · have hD' : ¬ DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Qsw y.1 a b y.2) i)
              (x, z) := by
            intro h'
            apply hD
            have hc : DifferentiableAt ℂ
                ((fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Qsw y.1 a b y.2) i) ∘ mptProdSwapCLE)
                (spinSwapPoint x, (z.2, z.1)) :=
              h'.comp (spinSwapPoint x, (z.2, z.1)) mptProdSwapCLE.differentiableAt
            have heq :
                ((fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Qsw y.1 a b y.2) i) ∘ mptProdSwapCLE) =
                (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 b a y.2) i) := by
              funext y
              change atlasCoord φ (Q (spinSwapPoint (spinSwapPoint y.1)) b a ((y.2.2, y.2.1).2, (y.2.2, y.2.1).1)) i = _
              rw [spinSwapPoint_inv]
            rwa [heq] at hc
          rw [fderiv_zero_of_not_differentiableAt hD, fderiv_zero_of_not_differentiableAt hD']
          rfl
      have hEcomp :
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => Esw y.1 k a b y.2 i) (x, z) (v, w) =
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => E y.1 k b a y.2 i)
            (spinSwapPoint x, (z.2, z.1)) (spinSwapPoint v, (w.2, w.1)) := by
        have hc : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => Esw y.1 k a b y.2 i) (x, z) =
            (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => E y.1 k b a y.2 i)
              (spinSwapPoint x, (z.2, z.1))).comp mptProdSwapCLE.toContinuousLinearMap := by
          have hFD := (hDE k).hasFDerivAt.comp (x, z) (mptProdSwap_hasFDerivAt (x, z))
          exact hFD.fderiv
        rw [hc]; rfl
      rw [hEcomp]
      exact hKer (spinSwapPoint v) (w.2, w.1) (by rw [← hQcomp]; exact hQker) k

private lemma clc_rayTheta_swap
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ)) (x v : MPt)
    (hDξ : DifferentiableAt ℂ ξ (spinSwapPoint x)) :
    let Asw : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
      fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
    rayTheta Asw (fun x' => ξ (spinSwapPoint x')) x v =
      rayTheta A ξ (spinSwapPoint x) (spinSwapPoint v) := by
  intro Asw
  ext l
  unfold rayTheta
  have hc : fderiv ℂ (fun x' => ξ (spinSwapPoint x')) x =
      (fderiv ℂ ξ (spinSwapPoint x)).comp spinSwapCLE.toContinuousLinearMap :=
    (hDξ.hasFDerivAt.comp x (spinSwapPoint_hasFDerivAt x)).fderiv
  rw [hc]
  rfl

private lemma clc_rayCurv_swap
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (x v w : MPt)
    (hDA : ∀ l k, DifferentiableAt ℂ (fun y => A y l k) (spinSwapPoint x)) :
    let Asw : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
      fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
    rayCurv Asw x v w = rayCurv A (spinSwapPoint x) (spinSwapPoint v) (spinSwapPoint w) := by
  intro Asw
  ext l k
  simp only [rayCurv, Matrix.of_apply]
  have hDcomp : ∀ u : MPt,
      fderiv ℂ (fun y => Asw y l k) x u =
        (fderiv ℂ (fun y => A y l k) (spinSwapPoint x) (spinSwapPoint u)).comp
          spinSwapCLE.toContinuousLinearMap := by
    intro u
    let P : (MPt →L[ℂ] ℂ) →L[ℂ] (MPt →L[ℂ] ℂ) :=
      (ContinuousLinearMap.compL ℂ MPt MPt ℂ).flip spinSwapCLE.toContinuousLinearMap
    have h1 : HasFDerivAt (fun y => Asw y l k)
        (P.comp ((fderiv ℂ (fun y => A y l k) (spinSwapPoint x)).comp
          spinSwapCLE.toContinuousLinearMap)) x :=
      P.hasFDerivAt.comp x ((hDA l k).hasFDerivAt.comp x (spinSwapPoint_hasFDerivAt x))
    rw [h1.fderiv]
    rfl
  rw [hDcomp v, hDcomp w]
  rfl

private lemma clc_rayMetric_swap
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt)
    (hDξ : DifferentiableAt ℂ ξ (spinSwapPoint x)) :
    let Asw : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
      fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
    rayMetric Asw (fun x' => ξ (spinSwapPoint x')) (fun x' => Hm (spinSwapPoint x')) x =
      spinSwapMetric (rayMetric A ξ Hm) x := by
  intro Asw
  ext a b
  simp only [rayMetric, Matrix.of_apply, spinSwapMetric, spinSwapMatrix]
  rw [clc_rayTheta_swap A ξ x (Pi.single a 1) hDξ,
    clc_rayTheta_swap A ξ x (Pi.single b 1) hDξ,
    spinSwapPoint_single, spinSwapPoint_single]

private lemma clc_isRegularNormalAt_swap
    (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt)
    (hDξ : DifferentiableAt ℂ ξ (spinSwapPoint x))
    (hDA : ∀ l k, DifferentiableAt ℂ (fun y => A y l k) (spinSwapPoint x))
    (hRN : IsRegularNormalAt Λ A ιI ξ Hm (spinSwapPoint x)) :
    let Asw : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
      fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
    IsRegularNormalAt Λ Asw (fun x' => ιI (spinSwapPoint x'))
      (fun x' => ξ (spinSwapPoint x')) (fun x' => Hm (spinSwapPoint x')) x := by
  intro Asw
  rcases hRN with ⟨hInj, hOrth, hCurvX, hRic⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ hv
    have h1 : rayTheta A ξ (spinSwapPoint x) (spinSwapPoint v₁) =
        rayTheta A ξ (spinSwapPoint x) (spinSwapPoint v₂) := by
      rw [clc_rayTheta_swap A ξ x v₁ hDξ, clc_rayTheta_swap A ξ x v₂ hDξ] at hv
      exact hv
    have h2 := hInj h1
    calc v₁ = spinSwapPoint (spinSwapPoint v₁) := (spinSwapPoint_inv v₁).symm
      _ = spinSwapPoint (spinSwapPoint v₂) := congrArg spinSwapPoint h2
      _ = v₂ := spinSwapPoint_inv v₂
  · intro v
    rw [clc_rayTheta_swap A ξ x v hDξ]
    exact hOrth (spinSwapPoint v)
  · intro v w
    rw [clc_rayCurv_swap A x v w hDA]
    exact hCurvX (spinSwapPoint v) (spinSwapPoint w)
  · intro w u
    obtain ⟨L, hL, hTr⟩ := hRic (spinSwapPoint w) (spinSwapPoint u)
    refine ⟨spinSwapMatrix L, ?_, by rw [spinSwapMatrix_trace]; exact hTr⟩
    intro v
    rw [clc_rayTheta_swap A ξ x _ hDξ, spinSwapMatrix_mulVec, spinSwapPoint_inv,
      clc_rayCurv_swap A x v w hDA, clc_rayTheta_swap A ξ x u hDξ]
    exact hL (spinSwapPoint v)

private lemma clc_isRayObjectT_swap {ι : Type} (Λ : ℂ) (S : RayTuple ι)
    (hS : IsRayObjectT Λ S) : IsRayObjectT Λ (spinSwapRayTuple S) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases hS with ⟨⟨hInc, hBun, hQ, hI, hAff, hII, hPair, ⟨E0, hE0Sec, hE0LI⟩, hTransl⟩,
    ⟨E, A, ιI, ξ, Hm, hFrameEv, hMet0⟩, hRulB, hRulA⟩
  have hInc_sw := clc_isSkyIncidence_swap U O φ α c Q hInc
  have hHolQ : ∃ W ∈ 𝓝 (0 : MPt), ∀ a b,
      IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2) := hInc.2.2.1
  have hDxAt0 : ∀ (a b : Bool) (z₁ z₂ : ℂ) (j : ι),
      AtlasInChart O (Q 0 b a (z₂, z₁)) j →
      DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' b a (z₂, z₁)) j) 0 := by
    intro a b z₁ z₂ j hj
    rcases hHolQ with ⟨W, hW, hHol⟩
    obtain ⟨j₀, hIn₀, hDiff₀⟩ := hHol b a (0, (z₂, z₁)) ⟨mem_of_mem_nhds hW, Set.mem_univ _⟩
    have hj₀ : AtlasInChart O (Q 0 b a (z₂, z₁)) j₀ := hIn₀.self_of_nhds
    have hMemO₀ : atlasCoord φ (Q 0 b a (z₂, z₁)) j₀ ∈ O j₀ j :=
      clc_atlas_overlap_mem hInc.1 hj₀ hj
    have hOpenO : O j₀ j ∈ 𝓝 (atlasCoord φ (Q 0 b a (z₂, z₁)) j₀) :=
      (hInc.1.2.1 j₀ j).1.mem_nhds hMemO₀
    have hDx0 : DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' b a (z₂, z₁)) j₀) 0 :=
      hDiff₀.comp (f := fun x' : MPt => (x', (z₂, z₁))) (0 : MPt)
        (differentiableAt_id.prodMk (differentiableAt_const (z₂, z₁)))
    have hEqEv : ∀ᶠ x' in 𝓝 (0 : MPt),
        atlasCoord φ (Q x' b a (z₂, z₁)) j = φ j₀ j (atlasCoord φ (Q x' b a (z₂, z₁)) j₀) := by
      have hInx : ∀ᶠ x' in 𝓝 (0 : MPt), AtlasInChart O (Q x' b a (z₂, z₁)) j₀ :=
        ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : MPt))).tendsto.eventually hIn₀
      filter_upwards [hInx, hDx0.continuousAt.eventually hOpenO] with x' hxIn hxO
      exact (hInc.1.2.2.2.2.2.2.1 _ j₀ j _ hxIn hxO).2.symm
    exact (((hInc.1.2.2.2.1 j₀ j).differentiableAt hOpenO).comp (0 : MPt) hDx0).congr_of_eventuallyEq hEqEv
  refine ⟨⟨hInc_sw, hBun, hQ, hI, hAff, hII, hPair, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun k a b z i => E0 k b a (z.2, z.1) i,
      fun k => clc_skyVecSection_swap O φ G (Q 0) 0 0 (E0 k) (hE0Sec k),
      fun a b z i hi => hE0LI b a (z.2, z.1) i hi⟩
  · filter_upwards [(spinSwapPoint_tendsto 0).eventually hTransl] with x ⟨t, htSec, htNZ, htProp⟩
    refine ⟨fun a b z i => t b a (z.2, z.1) i,
      clc_skyVecSection_swap O φ G (Q (spinSwapPoint x)) 1 1 t htSec,
      fun a b z i hi => htNZ b a (z.2, z.1) i hi,
      fun a b z i hi => htProp b a (z.2, z.1) i hi⟩
  · refine ⟨fun x' k a b z i => E (spinSwapPoint x') k b a (z.2, z.1) i,
      fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap,
      fun x' => ιI (spinSwapPoint x'),
      fun x' => ξ (spinSwapPoint x'),
      fun x' => Hm (spinSwapPoint x'), ?_, ?_⟩
    · filter_upwards [(spinSwapPoint_tendsto 0).eventually hFrameEv] with x ⟨hFx, hRNx⟩
      exact ⟨clc_isRayFrameAt_swap O φ Q G H I Y T E A ιI ξ Hm x hFx,
        clc_isRegularNormalAt_swap Λ A ιI ξ Hm x hFx.2.1 hFx.2.2.1 hRNx⟩
    · have hF0 := hFrameEv.self_of_nhds.1
      rw [clc_rayMetric_swap A ξ Hm 0 (by simpa only [spinSwapPoint_zero] using hF0.2.1)]
      simp only [spinSwapMetric, spinSwapPoint_zero, hMet0, spinSwapMatrix_metric]
  · intro b z₂
    obtain ⟨lam, hlamNZ, hlam⟩ := hRulA b z₂
    refine ⟨lam, hlamNZ, fun a z₁ j hj => ?_⟩
    obtain ⟨π, hπ⟩ := hlam a z₁ j hj
    refine ⟨π, fun v => ?_⟩
    rw [clc_skyKod_swap φ α Q 0 v a b (z₁, z₂) j
      (by simpa only [spinSwapPoint_zero] using hDxAt0 a b z₁ z₂ j hj)]
    simp only [spinSwapPoint_zero]
    rw [hπ (spinSwapPoint v), rayKodModel_spinSwap]
  · intro a z₁
    obtain ⟨π, hπNZ, hπ⟩ := hRulB a z₁
    refine ⟨π, hπNZ, fun b z₂ j hj => ?_⟩
    obtain ⟨lam, hlam⟩ := hπ b z₂ j hj
    refine ⟨lam, fun v => ?_⟩
    rw [clc_skyKod_swap φ α Q 0 v a b (z₁, z₂) j
      (by simpa only [spinSwapPoint_zero] using hDxAt0 a b z₁ z₂ j hj)]
    simp only [spinSwapPoint_zero]
    rw [hlam (spinSwapPoint v), rayKodModel_spinSwap]

private lemma clc_rayRecoversT_swap {ι : Type} (S : RayTuple ι) (g : MetricField)
    (hg : RayRecoversT S g) : RayRecoversT (spinSwapRayTuple S) (spinSwapMetric g) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases hg with ⟨E, A, ιI, ξ, Hm, hFrameEv, hMetEv⟩
  refine ⟨fun x' k a b z i => E (spinSwapPoint x') k b a (z.2, z.1) i,
    fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap,
    fun x' => ιI (spinSwapPoint x'),
    fun x' => ξ (spinSwapPoint x'),
    fun x' => Hm (spinSwapPoint x'), ?_, ?_⟩
  · filter_upwards [(spinSwapPoint_tendsto 0).eventually hFrameEv] with x hx
    exact clc_isRayFrameAt_swap O φ Q G H I Y T E A ιI ξ Hm x hx
  · filter_upwards [(spinSwapPoint_tendsto 0).eventually (hFrameEv.and hMetEv)] with x ⟨hxF, hxM⟩
    rw [clc_rayMetric_swap A ξ Hm x hxF.2.1]
    simp only [spinSwapMetric, hxM]

private lemma clc_isRayComparisonT_swap {ι κ : Type}
    (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ)
    (hh : IsRayComparisonT S₁ S₂ h) :
    IsRayComparisonT (spinSwapRayTuple S₁) (spinSwapRayTuple S₂) (spinSwapRayHom h) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  rcases hh with ⟨hAna, h0, hD0, hNb, hNb', hMap, hMap', hInv1, hInv2, hCont, hSky, hBDiff, hBTrans, hBData⟩
  have hAna_sw : AnalyticAt ℂ (fun x => spinSwapPoint (ψ (spinSwapPoint x))) 0 :=
    (spinSwapPoint_analyticAt 0).comp_of_eq
      (hAna.comp_of_eq (spinSwapPoint_analyticAt 0) rfl) h0
  have h0_sw : spinSwapPoint (ψ (spinSwapPoint 0)) = 0 := by simp only [spinSwapPoint_zero, h0]
  have hD0_sw : HasFDerivAt (fun x => spinSwapPoint (ψ (spinSwapPoint x)))
      (ContinuousLinearMap.id ℂ MPt) 0 := spinSwap_conj_hasFDerivAt_id hD0
  have hSet1 : {p | ∃ (a b : Bool) (z : ℂ × ℂ), p = Q₁ (spinSwapPoint 0) b a (z.2, z.1)} =
      {p | ∃ (a b : Bool) (z : ℂ × ℂ), p = Q₁ 0 a b z} := by
    ext p; simp only [Set.mem_ofPred_eq, spinSwapPoint_zero]
    exact ⟨fun ⟨a, b, z, hp⟩ => ⟨b, a, (z.2, z.1), hp⟩, fun ⟨a, b, z, hp⟩ => ⟨b, a, (z.2, z.1), hp⟩⟩
  have hSet2 : {q | ∃ (a b : Bool) (z : ℂ × ℂ), q = Q₂ (spinSwapPoint 0) b a (z.2, z.1)} =
      {q | ∃ (a b : Bool) (z : ℂ × ℂ), q = Q₂ 0 a b z} := by
    ext q; simp only [Set.mem_ofPred_eq, spinSwapPoint_zero]
    exact ⟨fun ⟨a, b, z, hq⟩ => ⟨b, a, (z.2, z.1), hq⟩, fun ⟨a, b, z, hq⟩ => ⟨b, a, (z.2, z.1), hq⟩⟩
  refine ⟨hAna_sw, h0_sw, hD0_sw, ?_, ?_, hMap, hMap', hInv1, hInv2, hCont, ?_, hBDiff, hBTrans, hBData⟩
  · simpa only [hSet1] using hNb
  · simpa only [hSet2] using hNb'
  · filter_upwards [(spinSwapPoint_tendsto 0).eventually hSky] with x ⟨r₁, r₂, hr⟩
    refine ⟨r₂, r₁, fun a b z => ?_⟩
    simpa only [spinSwapPoint_inv] using hr b a (z.2, z.1)

private lemma clc_isContactDualTranslation_swap {ι : Type}
    (S : RayTuple ι) (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (hCal : IsContactDualTranslation S V Tcal) :
    IsContactDualTranslation (spinSwapRayTuple S) V Tcal := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases hCal with ⟨hNb, hr, hPair⟩
  have hSet : {p | ∃ (a b : Bool) (z : ℂ × ℂ), p = Q (spinSwapPoint 0) b a (z.2, z.1)} =
      {p | ∃ (a b : Bool) (z : ℂ × ℂ), p = Q 0 a b z} := by
    ext p; simp only [Set.mem_ofPred_eq, spinSwapPoint_zero]
    exact ⟨fun ⟨a, b, z, hp⟩ => ⟨b, a, (z.2, z.1), hp⟩, fun ⟨a, b, z, hp⟩ => ⟨b, a, (z.2, z.1), hp⟩⟩
  refine ⟨by simpa only [hSet] using hNb, hr, ?_⟩
  intro E A ιI ξ Hm hFrameEv
  let E' : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
    fun x' k a b z i => E (spinSwapPoint x') k b a (z.2, z.1) i
  let A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
    fun x' l k => (A (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
  have hFrame' : ∀ᶠ x in 𝓝 (0 : MPt),
      IsRayFrameAt O φ Q G H I Y T E' A' (fun x' => ιI (spinSwapPoint x'))
        (fun x' => ξ (spinSwapPoint x')) (fun x' => Hm (spinSwapPoint x')) x := by
    filter_upwards [(spinSwapPoint_tendsto 0).eventually hFrameEv] with x hx
    have h := clc_isRayFrameAt_swap O φ
      (fun x' a b z => Q (spinSwapPoint x') b a (z.2, z.1)) G H I Y T E A ιI ξ Hm x hx
    simpa only [spinSwapPoint_inv] using h
  have hPair' := hPair E' A' (fun x' => ιI (spinSwapPoint x'))
    (fun x' => ξ (spinSwapPoint x')) (fun x' => Hm (spinSwapPoint x')) hFrame'
  filter_upwards [(spinSwapPoint_tendsto 0).eventually hPair', hFrameEv] with x hxPair hxFrame
  intro a b z i hi hy v
  have hEq := hxPair b a (z.2, z.1) i hi hy (spinSwapPoint v)
  have hTh : rayTheta A' (fun x' => ξ (spinSwapPoint x')) (spinSwapPoint x) (spinSwapPoint v) =
      rayTheta A ξ x v := by
    have h := clc_rayTheta_swap A ξ (spinSwapPoint x) (spinSwapPoint v)
      (by simpa only [spinSwapPoint_inv] using hxFrame.2.1)
    simpa only [spinSwapPoint_inv] using h
  have hQsw_diff : ∀ (u : MPt),
      fderiv ℂ (fun x' => atlasCoord φ (Q (spinSwapPoint x') b a (z.2, z.1)) i) x u =
      fderiv ℂ (fun x' => atlasCoord φ (Q x' b a (z.2, z.1)) i) (spinSwapPoint x) (spinSwapPoint u) := by
    intro u
    by_cases hD : DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' b a (z.2, z.1)) i) (spinSwapPoint x)
    · have hc : fderiv ℂ (fun x' => atlasCoord φ (Q (spinSwapPoint x') b a (z.2, z.1)) i) x =
          (fderiv ℂ (fun x' => atlasCoord φ (Q x' b a (z.2, z.1)) i) (spinSwapPoint x)).comp
            spinSwapCLE.toContinuousLinearMap :=
        (hD.hasFDerivAt.comp x (spinSwapPoint_hasFDerivAt x)).fderiv
      rw [hc]; rfl
    · have hD' : ¬ DifferentiableAt ℂ (fun x' => atlasCoord φ (Q (spinSwapPoint x') b a (z.2, z.1)) i) x := by
        intro h'
        apply hD
        have hc : DifferentiableAt ℂ
            ((fun x' => atlasCoord φ (Q (spinSwapPoint x') b a (z.2, z.1)) i) ∘ spinSwapCLE)
            (spinSwapPoint x) := h'.comp (spinSwapPoint x) spinSwapCLE.differentiableAt
        have heq :
            ((fun x' => atlasCoord φ (Q (spinSwapPoint x') b a (z.2, z.1)) i) ∘ spinSwapCLE) =
            (fun x' => atlasCoord φ (Q x' b a (z.2, z.1)) i) := by
          funext x'; change atlasCoord φ (Q (spinSwapPoint (spinSwapPoint x')) b a (z.2, z.1)) i = _
          rw [spinSwapPoint_inv]
        rwa [heq] at hc
      rw [fderiv_zero_of_not_differentiableAt hD, fderiv_zero_of_not_differentiableAt hD']
      rfl
  have hKod : skyKod φ α (fun x' a' b' z' => Q (spinSwapPoint x') b' a' (z'.2, z'.1)) x v a b z i =
      skyKod φ α Q (spinSwapPoint x) (spinSwapPoint v) b a (z.2, z.1) i := by
    unfold skyKod; rw [hQsw_diff v]
  rw [hKod, ← hEq, hTh]
  simp only [E', spinSwapPoint_inv]

private lemma clc_isProp81ChartComparison_swap {ι κ : Type}
    (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (h : RayHom ι κ) (i : ι) (j : κ) (A : P81SourceComparison)
    (hP : IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A) :
    IsProp81ChartComparison (spinSwapRayTuple S₁) (spinSwapRayTuple S₂)
      V₁ Tcal₁ V₂ Tcal₂ (spinSwapRayHom h) i j A := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  rcases hP with ⟨hCA, hAffAna, hPt, hAffFrame⟩
  refine ⟨hCA, hAffAna, hPt, ?_⟩
  intro E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hF₁ hF₂
  let E₁' : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
    fun x' k a b z r => E₁ (spinSwapPoint x') k b a (z.2, z.1) r
  let A₁' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
    fun x' l k => (A₁ (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
  let E₂' : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ) :=
    fun x' k a b z r => E₂ (spinSwapPoint x') k b a (z.2, z.1) r
  let A₂' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ) :=
    fun x' l k => (A₂ (spinSwapPoint x') l k).comp spinSwapCLE.toContinuousLinearMap
  have hF₁' : ∀ᶠ x in 𝓝 (0 : MPt),
      IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁ E₁' A₁' (fun x' => ιI₁ (spinSwapPoint x'))
        (fun x' => ξ₁ (spinSwapPoint x')) (fun x' => Hm₁ (spinSwapPoint x')) x := by
    filter_upwards [(spinSwapPoint_tendsto 0).eventually hF₁] with x hx
    have h := clc_isRayFrameAt_swap O₁ φ₁
      (fun x' a b z => Q₁ (spinSwapPoint x') b a (z.2, z.1)) G₁ H₁ I₁ Y₁ T₁ E₁ A₁ ιI₁ ξ₁ Hm₁ x hx
    simpa only [spinSwapPoint_inv] using h
  have hF₂' : ∀ᶠ x in 𝓝 (0 : MPt),
      IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂ E₂' A₂' (fun x' => ιI₂ (spinSwapPoint x'))
        (fun x' => ξ₂ (spinSwapPoint x')) (fun x' => Hm₂ (spinSwapPoint x')) x := by
    filter_upwards [(spinSwapPoint_tendsto 0).eventually hF₂] with x hx
    have h := clc_isRayFrameAt_swap O₂ φ₂
      (fun x' a b z => Q₂ (spinSwapPoint x') b a (z.2, z.1)) G₂ H₂ I₂ Y₂ T₂ E₂ A₂ ιI₂ ξ₂ Hm₂ x hx
    simpa only [spinSwapPoint_inv] using h
  have hEv := hAffFrame E₁' A₁' (fun x' => ιI₁ (spinSwapPoint x'))
    (fun x' => ξ₁ (spinSwapPoint x')) (fun x' => Hm₁ (spinSwapPoint x'))
    E₂' A₂' (fun x' => ιI₂ (spinSwapPoint x'))
    (fun x' => ξ₂ (spinSwapPoint x')) (fun x' => Hm₂ (spinSwapPoint x')) hF₁' hF₂'
  filter_upwards [(spinSwapPoint_tendsto 0).eventually hEv] with x hx
  intro a b z hi hySrc
  obtain ⟨a', b', z', hSame, hIn, hAff⟩ := hx b a (z.2, z.1) hi hySrc
  refine ⟨b', a', (z'.2, z'.1), ?_, ?_, ?_⟩
  · simpa only [spinSwapPoint_inv] using hSame
  · simpa only [spinSwapPoint_inv] using hIn
  · intro τ₁ τ₂ h1 h2
    exact hAff τ₁ τ₂
      (by simpa only [E₁', spinSwapPoint_inv] using h1)
      (by simpa only [E₂', spinSwapPoint_inv] using h2)

/-! ### Part 2: Atlas helpers, canonical multiplier extraction, and `IsRayComparisonT → IsContactSkyComparison` -/

private lemma clc_atlas_chart_coord_holo {ι κ : Type} {n m : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {U' : κ → Set (Fin m → ℂ)} {O' : κ → κ → Set (Fin m → ℂ)}
    {φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    (hAtlas' : IsHoloAtlas m U' O' φ')
    (hMap : IsAtlasMapOn O φ O' φ' V f)
    {i : ι} {y : Fin n → ℂ} {j : κ}
    (hy : y ∈ V i) (hj : AtlasInChart O' (f (i, y)) j) :
    IsAtlasHolAt O' φ' (fun y' => f (i, y')) y j := by
  obtain ⟨j₀, hIn₀, hDiff₀⟩ := hMap.2 (i, y) hy
  have hj₀ : AtlasInChart O' (f (i, y)) j₀ := hIn₀.self_of_nhds
  have hMemO₀ : atlasCoord φ' (f (i, y)) j₀ ∈ O' j₀ j :=
    clc_atlas_overlap_mem hAtlas' hj₀ hj
  have hOpenO : O' j₀ j ∈ 𝓝 (atlasCoord φ' (f (i, y)) j₀) := (hAtlas'.2.1 j₀ j).1.mem_nhds hMemO₀
  have hMemO : ∀ᶠ y' in 𝓝 y, atlasCoord φ' (f (i, y')) j₀ ∈ O' j₀ j :=
    hDiff₀.continuousAt.eventually hOpenO
  refine ⟨?_, ?_⟩
  · filter_upwards [hIn₀, hMemO] with y' hyIn hyO
    exact (hAtlas'.2.2.2.2.2.2.1 _ j₀ j _ hyIn hyO).1
  · have hEqEv : ∀ᶠ y' in 𝓝 y,
        atlasCoord φ' (f (i, y')) j = φ' j₀ j (atlasCoord φ' (f (i, y')) j₀) := by
      filter_upwards [hIn₀, hMemO] with y' hyIn hyO
      exact (hAtlas'.2.2.2.2.2.2.1 _ j₀ j _ hyIn hyO).2.symm
    exact (((hAtlas'.2.2.2.1 j₀ j).differentiableAt hOpenO).comp y hDiff₀).congr_of_eventuallyEq hEqEv

private lemma clc_contact_mult_intertwine {ι κ : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {U' : κ → Set (Fin 5 → ℂ)} {O' : κ → κ → Set (Fin 5 → ℂ)}
    {φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c' : κ → κ → (Fin 5 → ℂ) → ℂ}
    {V : ι → Set (Fin 5 → ℂ)} {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    {μ : ι → κ → (Fin 5 → ℂ) → ℂ}
    (hAtlas : IsHoloAtlas 5 U O φ) (hCont : IsHoloContact U O φ α c)
    (hAtlas' : IsHoloAtlas 5 U' O' φ') (hCont' : IsHoloContact U' O' φ' α' c')
    (hVopen : ∀ i, IsOpen (V i) ∧ V i ⊆ U i)
    (hMap : IsAtlasMapOn O φ O' φ' V f)
    (hPull : ∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O' (f (i, y)) j →
      ∀ w, α' j (atlasCoord φ' (f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y w) = μ i j y * α i y w)
    {i₁ i₂ : ι} {j₁ j₂ : κ} {y₁ y₂ : Fin 5 → ℂ}
    (hy₁ : y₁ ∈ V i₁) (hy₂ : y₂ ∈ V i₂)
    (hSame : AtlasSame O φ (i₁, y₁) (i₂, y₂))
    (hj₁ : AtlasInChart O' (f (i₁, y₁)) j₁) (hj₂ : AtlasInChart O' (f (i₂, y₂)) j₂) :
    μ i₂ j₂ y₂ * c i₁ i₂ y₁ = c' j₁ j₂ (atlasCoord φ' (f (i₁, y₁)) j₁) * μ i₁ j₁ y₁ := by
  have hHol₁ := clc_atlas_chart_coord_holo hAtlas' hMap hy₁ hj₁
  have hHol₂ := clc_atlas_chart_coord_holo hAtlas' hMap hy₂ hj₂
  have hSameF : AtlasSame O' φ' (f (i₁, y₁)) (f (i₂, y₂)) := hMap.1 (i₁, y₁) (i₂, y₂) hy₁ hy₂ hSame
  have hIn₂ : AtlasInChart O' (f (i₁, y₁)) j₂ :=
    (hAtlas'.2.2.2.2.2.2.1 _ _ _ _ hSameF.1 (by rwa [hSameF.2])).1
  have hy₁'O : atlasCoord φ' (f (i₁, y₁)) j₁ ∈ O' j₁ j₂ :=
    clc_atlas_overlap_mem hAtlas' hj₁ hIn₂
  have hφDiff : DifferentiableAt ℂ (φ i₁ i₂) y₁ :=
    (hAtlas.2.2.2.1 i₁ i₂).differentiableAt ((hAtlas.2.1 i₁ i₂).1.mem_nhds hSame.1)
  have hφ'Diff : DifferentiableAt ℂ (φ' j₁ j₂) (atlasCoord φ' (f (i₁, y₁)) j₁) :=
    (hAtlas'.2.2.2.1 j₁ j₂).differentiableAt ((hAtlas'.2.1 j₁ j₂).1.mem_nhds hy₁'O)
  have hEqEv :
      (fun y' => atlasCoord φ' (f (i₂, φ i₁ i₂ y')) j₂) =ᶠ[𝓝 y₁]
        (fun y' => φ' j₁ j₂ (atlasCoord φ' (f (i₁, y')) j₁)) := by
    have hV₁ev : ∀ᶠ y' in 𝓝 y₁, y' ∈ V i₁ := (hVopen i₁).1.mem_nhds hy₁
    have hOev : ∀ᶠ y' in 𝓝 y₁, y' ∈ O i₁ i₂ := (hAtlas.2.1 i₁ i₂).1.mem_nhds hSame.1
    have hV₂ev : ∀ᶠ y' in 𝓝 y₁, φ i₁ i₂ y' ∈ V i₂ :=
      hφDiff.continuousAt.eventually ((hVopen i₂).1.mem_nhds (by rwa [hSame.2]))
    have hIn₂ev : ∀ᶠ y' in 𝓝 y₁, AtlasInChart O' (f (i₂, φ i₁ i₂ y')) j₂ :=
      hφDiff.continuousAt.eventually (by simpa only [hSame.2] using hHol₂.1)
    have hO'ev : ∀ᶠ y' in 𝓝 y₁, atlasCoord φ' (f (i₁, y')) j₁ ∈ O' j₁ j₂ :=
      hHol₁.2.continuousAt.eventually ((hAtlas'.2.1 j₁ j₂).1.mem_nhds hy₁'O)
    filter_upwards [hV₁ev, hOev, hV₂ev, hHol₁.1, hIn₂ev, hO'ev] with y' hy'1 hy'O hy'2 h1' h2' hO'
    have hS : AtlasSame O' φ' (f (i₁, y')) (f (i₂, φ i₁ i₂ y')) :=
      hMap.1 (i₁, y') (i₂, φ i₁ i₂ y') hy'1 hy'2 ⟨hy'O, rfl⟩
    have hEq1 : atlasCoord φ' (f (i₁, y')) j₂ = atlasCoord φ' (f (i₂, φ i₁ i₂ y')) j₂ := by
      have hcoc := (hAtlas'.2.2.2.2.2.2.1 (f (i₁, y')).1 (f (i₂, φ i₁ i₂ y')).1 j₂ (f (i₁, y')).2
        hS.1 (by rwa [hS.2])).2
      rw [hS.2] at hcoc
      exact hcoc.symm
    have hEq2 : φ' j₁ j₂ (atlasCoord φ' (f (i₁, y')) j₁) = atlasCoord φ' (f (i₁, y')) j₂ :=
      (hAtlas'.2.2.2.2.2.2.1 _ j₁ j₂ _ h1' hO').2
    rw [← hEq1, hEq2]
  have hD_lhs :
      HasFDerivAt (fun y' => atlasCoord φ' (f (i₂, φ i₁ i₂ y')) j₂)
        ((fderiv ℂ (fun u => atlasCoord φ' (f (i₂, u)) j₂) y₂).comp (fderiv ℂ (φ i₁ i₂) y₁)) y₁ := by
    have h2 : HasFDerivAt (fun u => atlasCoord φ' (f (i₂, u)) j₂)
        (fderiv ℂ (fun u => atlasCoord φ' (f (i₂, u)) j₂) y₂) (φ i₁ i₂ y₁) := by
      rw [hSame.2]; exact hHol₂.2.hasFDerivAt
    exact h2.comp y₁ hφDiff.hasFDerivAt
  have hD_rhs :
      HasFDerivAt (fun y' => φ' j₁ j₂ (atlasCoord φ' (f (i₁, y')) j₁))
        ((fderiv ℂ (φ' j₁ j₂) (atlasCoord φ' (f (i₁, y₁)) j₁)).comp
          (fderiv ℂ (fun y' => atlasCoord φ' (f (i₁, y')) j₁) y₁)) y₁ :=
    hφ'Diff.hasFDerivAt.comp y₁ hHol₁.2.hasFDerivAt
  have hD_eq :
      (fderiv ℂ (fun u => atlasCoord φ' (f (i₂, u)) j₂) y₂).comp (fderiv ℂ (φ i₁ i₂) y₁) =
        (fderiv ℂ (φ' j₁ j₂) (atlasCoord φ' (f (i₁, y₁)) j₁)).comp
          (fderiv ℂ (fun y' => atlasCoord φ' (f (i₁, y')) j₁) y₁) :=
    hD_lhs.unique (hD_rhs.congr_of_eventuallyEq hEqEv)
  have hαNZ : α i₁ y₁ ≠ 0 := hCont.2.2.1 i₁ y₁ ((hVopen i₁).2 hy₁)
  obtain ⟨w, hw⟩ : ∃ w : Fin 5 → ℂ, α i₁ y₁ w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hαNZ (ContinuousLinearMap.ext hall)
  have hpt : atlasCoord φ' (f (i₂, y₂)) j₂ = φ' j₁ j₂ (atlasCoord φ' (f (i₁, y₁)) j₁) := by
    have h := hEqEv.self_of_nhds
    simpa only [hSame.2] using h
  have hLHS : α' j₂ (atlasCoord φ' (f (i₂, y₂)) j₂)
      (fderiv ℂ (fun u => atlasCoord φ' (f (i₂, u)) j₂) y₂ (fderiv ℂ (φ i₁ i₂) y₁ w)) =
      (μ i₂ j₂ y₂ * c i₁ i₂ y₁) * α i₁ y₁ w := by
    have hy₂Eq : φ i₁ i₂ y₁ = y₂ := hSame.2
    rw [hPull i₂ y₂ j₂ hy₂ hj₂, ← hy₂Eq, hCont.2.2.2.2 i₁ i₂ y₁ hSame.1 w]
    ring
  have hRHS : α' j₂ (φ' j₁ j₂ (atlasCoord φ' (f (i₁, y₁)) j₁))
      (fderiv ℂ (φ' j₁ j₂) (atlasCoord φ' (f (i₁, y₁)) j₁)
        (fderiv ℂ (fun y' => atlasCoord φ' (f (i₁, y')) j₁) y₁ w)) =
      (c' j₁ j₂ (atlasCoord φ' (f (i₁, y₁)) j₁) * μ i₁ j₁ y₁) * α i₁ y₁ w := by
    rw [hCont'.2.2.2.2 j₁ j₂ _ hy₁'O, hPull i₁ y₁ j₁ hy₁ hj₁ w]
    ring
  have hApp : fderiv ℂ (fun u => atlasCoord φ' (f (i₂, u)) j₂) y₂ (fderiv ℂ (φ i₁ i₂) y₁ w) =
      fderiv ℂ (φ' j₁ j₂) (atlasCoord φ' (f (i₁, y₁)) j₁)
        (fderiv ℂ (fun y' => atlasCoord φ' (f (i₁, y')) j₁) y₁ w) :=
    congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L w) hD_eq
  have hEqVal : (μ i₂ j₂ y₂ * c i₁ i₂ y₁) * α i₁ y₁ w =
      (c' j₁ j₂ (atlasCoord φ' (f (i₁, y₁)) j₁) * μ i₁ j₁ y₁) * α i₁ y₁ w := by
    rw [← hLHS, ← hRHS, hpt, hApp]
  exact mul_right_cancel₀ hw hEqVal

private lemma clc_rayComparison_to_contactSky {ι κ : Type} (Λ : ℂ)
    (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂) (hh : IsRayComparisonT S₁ S₂ h) :
    match S₁, S₂, h with
    | (U₁, O₁, φ₁, α₁, c₁, Q₁, _, _, _, _, _),
      (U₂, O₂, φ₂, α₂, c₂, Q₂, _, _, _, _, _),
      (ψ, V, V', f, f', _) =>
      IsContactSkyComparison
        U₁ O₁ φ₁ α₁ c₁ Q₁
        U₂ O₂ φ₂ α₂ c₂ Q₂
        ψ V V' f f' (rayComparisonContactMult α₁ φ₂ α₂ f) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  rcases hh with ⟨hAna, h0, hD0, hNb, hNb', hMap, hMap', hInv1, hInv2, hCont, hSky, _, _, _⟩
  have hMult : ∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O₂ (f (i, y)) j →
      rayComparisonContactMult α₁ φ₂ α₂ f i j y ≠ 0 ∧
      ∀ w, α₂ j (atlasCoord φ₂ (f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord φ₂ (f (i, y')) j) y w) =
          rayComparisonContactMult α₁ φ₂ α₂ f i j y * α₁ i y w :=
    fun i y j hy hj => Classical.epsilon_spec (hCont i y j hy hj)
  refine ⟨hAna, h0, hD0, hNb, hNb', hMap, hMap', hInv1, hInv2, hMult, ?_, hSky⟩
  intro i₁ i₂ j₁ j₂ y₁ y₂ hy₁ hy₂ hSame hj₁ hj₂
  exact clc_contact_mult_intertwine hS₁.1.1.1 hS₁.1.1.2.1 hS₂.1.1.1 hS₂.1.1.2.1
    hNb.1 hMap (fun i y j hy hj => (hMult i y j hy hj).2) hy₁ hy₂ hSame hj₁ hj₂

/-! ### Part 3: General composition of `IsContactSkyComparison` along the central sky -/

private lemma clc_atlasMapsTo_unique {ι κ : Type} {n m : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {U' : κ → Set (Fin m → ℂ)} {O' : κ → κ → Set (Fin m → ℂ)}
    {φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    (hTrans : T_holo_atlas_same_trans)
    (hAtlas' : IsHoloAtlas m U' O' φ')
    (hMap : IsAtlasMapOn O φ O' φ' V f)
    {p : ι × (Fin n → ℂ)} {q : κ × (Fin m → ℂ)}
    (hp : p.2 ∈ V p.1) (hm : AtlasMapsTo O φ O' φ' V f p q) :
    AtlasSame O' φ' (f p) q := by
  rcases hm with ⟨p₀, hp₀Same, hp₀V, hfq⟩
  exact hTrans hAtlas' (hMap.1 p p₀ hp hp₀V hp₀Same) hfq

private lemma clc_atlasMapsTo_of_mem {ι κ : Type} {n m : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {O' : κ → κ → Set (Fin m → ℂ)} {φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) (hVsub : ∀ i, V i ⊆ U i)
    {p : ι × (Fin n → ℂ)} {q : κ × (Fin m → ℂ)}
    (hp : p.2 ∈ V p.1) (hSame : AtlasSame O' φ' (f p) q) :
    AtlasMapsTo O φ O' φ' V f p q :=
  ⟨p, ⟨(hAtlas.2.2.1 p.1).1.symm ▸ hVsub p.1 hp, (hAtlas.2.2.1 p.1).2 p.2 (hVsub p.1 hp)⟩, hp, hSame⟩

private lemma clc_contactSky_comp {ι κ ν : Type}
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
    (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₁ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c₁ : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q₁ : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ))
    (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₂ : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c₂ : κ → κ → (Fin 5 → ℂ) → ℂ)
    (Q₂ : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (U₃ : ν → Set (Fin 5 → ℂ)) (O₃ : ν → ν → Set (Fin 5 → ℂ))
    (φ₃ : ν → ν → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₃ : ν → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c₃ : ν → ν → (Fin 5 → ℂ) → ℂ)
    (Q₃ : MPt → Bool → Bool → ℂ × ℂ → ν × (Fin 5 → ℂ))
    (ψ₁₂ ψ₂₃ : MPt → MPt)
    (V₁ : ι → Set (Fin 5 → ℂ)) (V₂ W₂ : κ → Set (Fin 5 → ℂ)) (W₃ : ν → Set (Fin 5 → ℂ))
    (f₁₂ : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (f₂₁ : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (f₂₃ : κ × (Fin 5 → ℂ) → ν × (Fin 5 → ℂ)) (f₃₂ : ν × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (μ₁₂ : ι → κ → (Fin 5 → ℂ) → ℂ) (μ₂₃ : κ → ν → (Fin 5 → ℂ) → ℂ)
    (hA₁ : IsHoloAtlas 5 U₁ O₁ φ₁) (hC₁ : IsHoloContact U₁ O₁ φ₁ α₁ c₁)
    (hA₂ : IsHoloAtlas 5 U₂ O₂ φ₂) (_hC₂ : IsHoloContact U₂ O₂ φ₂ α₂ c₂)
    (hA₃ : IsHoloAtlas 5 U₃ O₃ φ₃) (hC₃ : IsHoloContact U₃ O₃ φ₃ α₃ c₃)
    (h₁₂ : IsContactSkyComparison U₁ O₁ φ₁ α₁ c₁ Q₁ U₂ O₂ φ₂ α₂ c₂ Q₂ ψ₁₂ V₁ V₂ f₁₂ f₂₁ μ₁₂)
    (h₂₃ : IsContactSkyComparison U₂ O₂ φ₂ α₂ c₂ Q₂ U₃ O₃ φ₃ α₃ c₃ Q₃ ψ₂₃ W₂ W₃ f₂₃ f₃₂ μ₂₃)
    (hSurj0 : ∀ a b z, ∃ a' b' z',
      AtlasMapsTo O₂ φ₂ O₃ φ₃ W₂ f₂₃ (Q₂ 0 a' b' z') (Q₃ 0 a b z)) :
    ∃ (V₁' : ι → Set (Fin 5 → ℂ)) (W₃' : ν → Set (Fin 5 → ℂ))
      (f₁₃ : ι × (Fin 5 → ℂ) → ν × (Fin 5 → ℂ)) (f₃₁ : ν × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
      (μ₁₃ : ι → ν → (Fin 5 → ℂ) → ℂ),
      (∀ i, V₁' i ⊆ V₁ i) ∧ (∀ k, W₃' k ⊆ W₃ k) ∧
      (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ) (k : ν),
        y ∈ V₁' i → AtlasInChart O₂ (f₁₂ (i, y)) j →
        atlasCoord φ₂ (f₁₂ (i, y)) j ∈ W₂ j →
        AtlasInChart O₃ (f₁₃ (i, y)) k →
        AtlasSame O₃ φ₃ (f₁₃ (i, y)) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) ∧
        μ₁₃ i k y = μ₂₃ j k (atlasCoord φ₂ (f₁₂ (i, y)) j) * μ₁₂ i j y) ∧
      IsContactSkyComparison U₁ O₁ φ₁ α₁ c₁ Q₁ U₃ O₃ φ₃ α₃ c₃ Q₃
        (ψ₂₃ ∘ ψ₁₂) V₁' W₃' f₁₃ f₃₁ μ₁₃ := by
  have : Nonempty κ := ⟨(Q₂ 0 false false (0, 0)).1⟩
  rcases h₁₂ with ⟨hAna₁, h0₁, hD0₁, hNb₁, hNb₂, hMap₁₂, hMap₂₁, hInv₁₂, hInv₂₁, hPull₁₂, _, hSky₁₂⟩
  rcases h₂₃ with ⟨hAna₂, h0₂, hD0₂, hNb₂', hNb₃, hMap₂₃, hMap₃₂, hInv₂₃, hInv₃₂, hPull₂₃, _, hSky₂₃⟩
  let V₁' : ι → Set (Fin 5 → ℂ) :=
    fun i => {y | y ∈ V₁ i ∧ AtlasIn O₂ φ₂ W₂ (f₁₂ (i, y))}
  let W₃' : ν → Set (Fin 5 → ℂ) :=
    fun k => {w | w ∈ W₃ k ∧ AtlasIn O₂ φ₂ V₂ (f₃₂ (k, w))}
  let pickMid : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ) :=
    fun p => Classical.epsilon fun q => AtlasSame O₂ φ₂ (f₁₂ p) q ∧ q.2 ∈ W₂ q.1
  let pickMid' : ν × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ) :=
    fun r => Classical.epsilon fun q => AtlasSame O₂ φ₂ (f₃₂ r) q ∧ q.2 ∈ V₂ q.1
  let f₁₃ : ι × (Fin 5 → ℂ) → ν × (Fin 5 → ℂ) := fun p => f₂₃ (pickMid p)
  let f₃₁ : ν × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ) := fun r => f₂₁ (pickMid' r)
  let μ₁₃ : ι → ν → (Fin 5 → ℂ) → ℂ := rayComparisonContactMult α₁ φ₃ α₃ f₁₃
  have hPick : ∀ p : ι × (Fin 5 → ℂ), p.2 ∈ V₁' p.1 →
      AtlasSame O₂ φ₂ (f₁₂ p) (pickMid p) ∧ (pickMid p).2 ∈ W₂ (pickMid p).1 := by
    intro p hp
    have hEx : ∃ q, AtlasSame O₂ φ₂ (f₁₂ p) q ∧ q.2 ∈ W₂ q.1 := by
      rcases hp.2 with ⟨q, hS, hW⟩; exact ⟨q, hS, hW⟩
    exact Classical.epsilon_spec hEx
  have hPick' : ∀ r : ν × (Fin 5 → ℂ), r.2 ∈ W₃' r.1 →
      AtlasSame O₂ φ₂ (f₃₂ r) (pickMid' r) ∧ (pickMid' r).2 ∈ V₂ (pickMid' r).1 := by
    intro r hr
    have hEx : ∃ q, AtlasSame O₂ φ₂ (f₃₂ r) q ∧ q.2 ∈ V₂ q.1 := by
      rcases hr.2 with ⟨q, hS, hV⟩; exact ⟨q, hS, hV⟩
    exact Classical.epsilon_spec hEx
  have hV₁'open : ∀ i, IsOpen (V₁' i) ∧ V₁' i ⊆ U₁ i := by
    intro i
    refine ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_, fun y hy => (hNb₁.1 i).2 hy.1⟩
    rcases hy.2 with ⟨⟨j, z⟩, hSame, hzW⟩
    have hHol := clc_atlas_chart_coord_holo hA₂ hMap₁₂ hy.1 hSame.1
    have hCoord : atlasCoord φ₂ (f₁₂ (i, y)) j = z := hSame.2
    have hWmem : ∀ᶠ y' in 𝓝 y, atlasCoord φ₂ (f₁₂ (i, y')) j ∈ W₂ j :=
      hHol.2.continuousAt.eventually ((hNb₂'.1 j).1.mem_nhds (by dsimp only; rw [hCoord]; exact hzW))
    filter_upwards [(hNb₁.1 i).1.mem_nhds hy.1, hHol.1, hWmem] with y' hy'V hIn' hW'
    exact ⟨hy'V, ⟨(j, atlasCoord φ₂ (f₁₂ (i, y')) j), ⟨hIn', rfl⟩, hW'⟩⟩
  have hW₃'open : ∀ k, IsOpen (W₃' k) ∧ W₃' k ⊆ U₃ k := by
    intro k
    refine ⟨isOpen_iff_mem_nhds.mpr fun w hw => ?_, fun w hw => (hNb₃.1 k).2 hw.1⟩
    rcases hw.2 with ⟨⟨j, z⟩, hSame, hzV⟩
    have hHol := clc_atlas_chart_coord_holo hA₂ hMap₃₂ hw.1 hSame.1
    have hCoord : atlasCoord φ₂ (f₃₂ (k, w)) j = z := hSame.2
    have hVmem : ∀ᶠ w' in 𝓝 w, atlasCoord φ₂ (f₃₂ (k, w')) j ∈ V₂ j :=
      hHol.2.continuousAt.eventually ((hNb₂.1 j).1.mem_nhds (by dsimp only; rw [hCoord]; exact hzV))
    filter_upwards [(hNb₃.1 k).1.mem_nhds hw.1, hHol.1, hVmem] with w' hw'W hIn' hV'
    exact ⟨hw'W, ⟨(j, atlasCoord φ₂ (f₃₂ (k, w')) j), ⟨hIn', rfl⟩, hV'⟩⟩
  have hNb₁' : IsAtlasNbhd U₁ O₁ φ₁ V₁' {p | ∃ a b z, p = Q₁ 0 a b z} := by
    refine ⟨hV₁'open, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    obtain ⟨r₁, r₂, hr⟩ := hSky₁₂.self_of_nhds
    rcases hr a b z with ⟨p₀, hp₀Same, hp₀V, hp₀Map⟩
    have hq2In : AtlasIn O₂ φ₂ W₂ (Q₂ 0 (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)) :=
      hNb₂'.2 _ ⟨_, _, _, rfl⟩
    rcases hq2In with ⟨q, hqSame, hqW⟩
    rw [h0₁] at hp₀Map
    refine ⟨p₀, hp₀Same, hp₀V, ⟨q, hTrans hA₂ hp₀Map hqSame, hqW⟩⟩
  have hNb₃' : IsAtlasNbhd U₃ O₃ φ₃ W₃' {r | ∃ a b z, r = Q₃ 0 a b z} := by
    refine ⟨hW₃'open, ?_⟩
    rintro r ⟨a, b, z, rfl⟩
    obtain ⟨a', b', z', hMap23⟩ := hSurj0 a b z
    have hMap32 := hInv₂₃ _ _ hMap23
    rcases hMap32 with ⟨r₀, hr₀Same, hr₀W, hr₀Map⟩
    rcases hNb₂.2 (Q₂ 0 a' b' z') ⟨a', b', z', rfl⟩ with ⟨q, hqSame, hqV⟩
    exact ⟨r₀, hr₀Same, hr₀W, ⟨q, hTrans hA₂ hr₀Map hqSame, hqV⟩⟩
  have hMap₁₃ : IsAtlasMapOn O₁ φ₁ O₃ φ₃ V₁' f₁₃ := by
    refine ⟨?_, ?_⟩
    · intro p q hp hq hSame
      have hpM := hPick p hp
      have hqM := hPick q hq
      have hMid : AtlasSame O₂ φ₂ (pickMid p) (pickMid q) :=
        hTrans hA₂ (hSymm hA₂ hpM.1) (hTrans hA₂ (hMap₁₂.1 p q hp.1 hq.1 hSame) hqM.1)
      exact hMap₂₃.1 (pickMid p) (pickMid q) hpM.2 hqM.2 hMid
    · intro p hp
      have hpM := hPick p hp
      let j := (pickMid p).1
      have hHol₁₂ := clc_atlas_chart_coord_holo hA₂ hMap₁₂ hp.1 hpM.1.1
      obtain ⟨k, hIn₂₃, hDiff₂₃⟩ := hMap₂₃.2 (pickMid p) hpM.2
      have hCoord : atlasCoord φ₂ (f₁₂ (p.1, p.2)) j = (pickMid p).2 := hpM.1.2
      have hWmem : ∀ᶠ y' in 𝓝 p.2, atlasCoord φ₂ (f₁₂ (p.1, y')) j ∈ W₂ j :=
        hHol₁₂.2.continuousAt.eventually ((hNb₂'.1 j).1.mem_nhds (by dsimp only; rw [hCoord]; exact hpM.2))
      have hIn₂₃' : ∀ᶠ u in 𝓝 (atlasCoord φ₂ (f₁₂ (p.1, p.2)) j),
          AtlasInChart O₃ (f₂₃ (j, u)) k := by
        rw [hCoord]; exact hIn₂₃
      have hInK : ∀ᶠ y' in 𝓝 p.2,
          AtlasInChart O₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) k :=
        hHol₁₂.2.continuousAt.eventually hIn₂₃'
      refine ⟨k, ?_, ?_⟩
      · filter_upwards [(hV₁'open p.1).1.mem_nhds hp, hHol₁₂.1, hWmem, hInK] with y' hy' hIn2 hW2 hK3
        have hM := hPick (p.1, y') hy'
        have hSame2 : AtlasSame O₂ φ₂ (pickMid (p.1, y')) (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j) :=
          hTrans hA₂ (hSymm hA₂ hM.1) ⟨hIn2, rfl⟩
        have hSame3 : AtlasSame O₃ φ₃ (f₁₃ (p.1, y')) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) :=
          hMap₂₃.1 _ _ hM.2 hW2 hSame2
        exact (hA₃.2.2.2.2.2.2.1 _ _ _ _ hSame3.1 (by rwa [hSame3.2])).1
      · have hEqEv : ∀ᶠ y' in 𝓝 p.2,
            atlasCoord φ₃ (f₁₃ (p.1, y')) k =
              atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) k := by
          filter_upwards [(hV₁'open p.1).1.mem_nhds hp, hHol₁₂.1, hWmem, hInK] with y' hy' hIn2 hW2 hK3
          have hM := hPick (p.1, y') hy'
          have hSame2 : AtlasSame O₂ φ₂ (pickMid (p.1, y')) (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j) :=
            hTrans hA₂ (hSymm hA₂ hM.1) ⟨hIn2, rfl⟩
          have hSame3 : AtlasSame O₃ φ₃ (f₁₃ (p.1, y')) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) :=
            hMap₂₃.1 _ _ hM.2 hW2 hSame2
          have hcoc := (hA₃.2.2.2.2.2.2.1 (f₁₃ (p.1, y')).1
            (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)).1 k (f₁₃ (p.1, y')).2
            hSame3.1 (by rwa [hSame3.2])).2
          rw [hSame3.2] at hcoc
          exact hcoc.symm
        have hDiff₂₃' : DifferentiableAt ℂ (fun u => atlasCoord φ₃ (f₂₃ (j, u)) k)
            (atlasCoord φ₂ (f₁₂ (p.1, p.2)) j) := by
          rw [hCoord]; exact hDiff₂₃
        have hComp : DifferentiableAt ℂ
            (fun y' => atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (p.1, y')) j)) k) p.2 :=
          hDiff₂₃'.comp (f := fun y' => atlasCoord φ₂ (f₁₂ (p.1, y')) j) p.2 hHol₁₂.2
        exact hComp.congr_of_eventuallyEq hEqEv
  have hMap₃₁ : IsAtlasMapOn O₃ φ₃ O₁ φ₁ W₃' f₃₁ := by
    refine ⟨?_, ?_⟩
    · intro p q hp hq hSame
      have hpM := hPick' p hp
      have hqM := hPick' q hq
      have hMid : AtlasSame O₂ φ₂ (pickMid' p) (pickMid' q) :=
        hTrans hA₂ (hSymm hA₂ hpM.1) (hTrans hA₂ (hMap₃₂.1 p q hp.1 hq.1 hSame) hqM.1)
      exact hMap₂₁.1 (pickMid' p) (pickMid' q) hpM.2 hqM.2 hMid
    · intro r hr
      have hrM := hPick' r hr
      let j := (pickMid' r).1
      have hHol₃₂ := clc_atlas_chart_coord_holo hA₂ hMap₃₂ hr.1 hrM.1.1
      obtain ⟨i, hIn₂₁, hDiff₂₁⟩ := hMap₂₁.2 (pickMid' r) hrM.2
      have hCoord : atlasCoord φ₂ (f₃₂ (r.1, r.2)) j = (pickMid' r).2 := hrM.1.2
      have hVmem : ∀ᶠ w' in 𝓝 r.2, atlasCoord φ₂ (f₃₂ (r.1, w')) j ∈ V₂ j :=
        hHol₃₂.2.continuousAt.eventually ((hNb₂.1 j).1.mem_nhds (by dsimp only; rw [hCoord]; exact hrM.2))
      have hIn₂₁' : ∀ᶠ u in 𝓝 (atlasCoord φ₂ (f₃₂ (r.1, r.2)) j),
          AtlasInChart O₁ (f₂₁ (j, u)) i := by
        rw [hCoord]; exact hIn₂₁
      have hInI : ∀ᶠ w' in 𝓝 r.2,
          AtlasInChart O₁ (f₂₁ (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j)) i :=
        hHol₃₂.2.continuousAt.eventually hIn₂₁'
      refine ⟨i, ?_, ?_⟩
      · filter_upwards [(hW₃'open r.1).1.mem_nhds hr, hHol₃₂.1, hVmem, hInI] with w' hw' hIn2 hV2 hI1
        have hM := hPick' (r.1, w') hw'
        have hSame2 : AtlasSame O₂ φ₂ (pickMid' (r.1, w')) (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j) :=
          hTrans hA₂ (hSymm hA₂ hM.1) ⟨hIn2, rfl⟩
        have hSame1 : AtlasSame O₁ φ₁ (f₃₁ (r.1, w')) (f₂₁ (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j)) :=
          hMap₂₁.1 _ _ hM.2 hV2 hSame2
        exact (hA₁.2.2.2.2.2.2.1 _ _ _ _ hSame1.1 (by rwa [hSame1.2])).1
      · have hEqEv : ∀ᶠ w' in 𝓝 r.2,
            atlasCoord φ₁ (f₃₁ (r.1, w')) i =
              atlasCoord φ₁ (f₂₁ (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j)) i := by
          filter_upwards [(hW₃'open r.1).1.mem_nhds hr, hHol₃₂.1, hVmem, hInI] with w' hw' hIn2 hV2 hI1
          have hM := hPick' (r.1, w') hw'
          have hSame2 : AtlasSame O₂ φ₂ (pickMid' (r.1, w')) (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j) :=
            hTrans hA₂ (hSymm hA₂ hM.1) ⟨hIn2, rfl⟩
          have hSame1 : AtlasSame O₁ φ₁ (f₃₁ (r.1, w')) (f₂₁ (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j)) :=
            hMap₂₁.1 _ _ hM.2 hV2 hSame2
          have hcoc := (hA₁.2.2.2.2.2.2.1 (f₃₁ (r.1, w')).1
            (f₂₁ (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j)).1 i (f₃₁ (r.1, w')).2
            hSame1.1 (by rwa [hSame1.2])).2
          rw [hSame1.2] at hcoc
          exact hcoc.symm
        have hDiff₂₁' : DifferentiableAt ℂ (fun u => atlasCoord φ₁ (f₂₁ (j, u)) i)
            (atlasCoord φ₂ (f₃₂ (r.1, r.2)) j) := by
          rw [hCoord]; exact hDiff₂₁
        have hComp : DifferentiableAt ℂ
            (fun w' => atlasCoord φ₁ (f₂₁ (j, atlasCoord φ₂ (f₃₂ (r.1, w')) j)) i) r.2 :=
          hDiff₂₁'.comp (f := fun w' => atlasCoord φ₂ (f₃₂ (r.1, w')) j) r.2 hHol₃₂.2
        exact hComp.congr_of_eventuallyEq hEqEv
  have hInv₁₃ : ∀ p r, AtlasMapsTo O₁ φ₁ O₃ φ₃ V₁' f₁₃ p r → AtlasMapsTo O₃ φ₃ O₁ φ₁ W₃' f₃₁ r p := by
    intro p r ⟨p₀, hp₀S, hp₀V', hf₁₃r⟩
    have hp₀M := hPick p₀ hp₀V'
    have hMap23 : AtlasMapsTo O₂ φ₂ O₃ φ₃ W₂ f₂₃ (pickMid p₀) r :=
      clc_atlasMapsTo_of_mem hA₂ (fun j => (hNb₂'.1 j).2) hp₀M.2 hf₁₃r
    rcases hInv₂₃ _ _ hMap23 with ⟨r₀, hr₀S, hr₀W, hfr₀⟩
    have hMap12 : AtlasMapsTo O₁ φ₁ O₂ φ₂ V₁ f₁₂ p (pickMid p₀) :=
      ⟨p₀, hp₀S, hp₀V'.1, hp₀M.1⟩
    rcases hInv₁₂ _ _ hMap12 with ⟨q₀, hq₀S, hq₀V, hfq₀⟩
    have hr₀InV2 : AtlasIn O₂ φ₂ V₂ (f₃₂ r₀) := ⟨q₀, hTrans hA₂ hfr₀ hq₀S, hq₀V⟩
    have hr₀W' : r₀.2 ∈ W₃' r₀.1 := ⟨hr₀W, hr₀InV2⟩
    have hr₀M := hPick' r₀ hr₀W'
    have hMidEq : AtlasSame O₂ φ₂ (pickMid' r₀) q₀ :=
      hTrans hA₂ (hSymm hA₂ hr₀M.1) (hTrans hA₂ hfr₀ hq₀S)
    exact ⟨r₀, hr₀S, hr₀W', hTrans hA₁ (hMap₂₁.1 _ _ hr₀M.2 hq₀V hMidEq) hfq₀⟩
  have hInv₃₁ : ∀ p r, AtlasMapsTo O₃ φ₃ O₁ φ₁ W₃' f₃₁ r p → AtlasMapsTo O₁ φ₁ O₃ φ₃ V₁' f₁₃ p r := by
    intro p r ⟨r₀, hr₀S, hr₀W', hf₃₁p⟩
    have hr₀M := hPick' r₀ hr₀W'
    have hMap21 : AtlasMapsTo O₂ φ₂ O₁ φ₁ V₂ f₂₁ (pickMid' r₀) p :=
      clc_atlasMapsTo_of_mem hA₂ (fun j => (hNb₂.1 j).2) hr₀M.2 hf₃₁p
    rcases hInv₂₁ _ _ hMap21 with ⟨p₀, hp₀S, hp₀V, hfp₀⟩
    have hMap32 : AtlasMapsTo O₃ φ₃ O₂ φ₂ W₃ f₃₂ r (pickMid' r₀) :=
      ⟨r₀, hr₀S, hr₀W'.1, hr₀M.1⟩
    rcases hInv₃₂ _ _ hMap32 with ⟨q₀, hq₀S, hq₀W, hfq₀⟩
    have hp₀InW2 : AtlasIn O₂ φ₂ W₂ (f₁₂ p₀) := ⟨q₀, hTrans hA₂ hfp₀ hq₀S, hq₀W⟩
    have hp₀V' : p₀.2 ∈ V₁' p₀.1 := ⟨hp₀V, hp₀InW2⟩
    have hp₀M := hPick p₀ hp₀V'
    have hMidEq : AtlasSame O₂ φ₂ (pickMid p₀) q₀ :=
      hTrans hA₂ (hSymm hA₂ hp₀M.1) (hTrans hA₂ hfp₀ hq₀S)
    exact ⟨p₀, hp₀S, hp₀V', hTrans hA₃ (hMap₂₃.1 _ _ hp₀M.2 hq₀W hMidEq) hfq₀⟩
  have hPullChain : ∀ (i : ι) (y : Fin 5 → ℂ) (j : κ) (k : ν),
      y ∈ V₁' i → AtlasInChart O₂ (f₁₂ (i, y)) j →
      atlasCoord φ₂ (f₁₂ (i, y)) j ∈ W₂ j →
      AtlasInChart O₃ (f₁₃ (i, y)) k →
      AtlasSame O₃ φ₃ (f₁₃ (i, y)) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) ∧
      (μ₂₃ j k (atlasCoord φ₂ (f₁₂ (i, y)) j) * μ₁₂ i j y ≠ 0 ∧
        ∀ w, α₃ k (atlasCoord φ₃ (f₁₃ (i, y)) k)
          (fderiv ℂ (fun y' => atlasCoord φ₃ (f₁₃ (i, y')) k) y w) =
            (μ₂₃ j k (atlasCoord φ₂ (f₁₂ (i, y)) j) * μ₁₂ i j y) * α₁ i y w) := by
    intro i y j k hy hj hW2 hk
    have hM := hPick (i, y) hy
    have hSame2 : AtlasSame O₂ φ₂ (pickMid (i, y)) (j, atlasCoord φ₂ (f₁₂ (i, y)) j) :=
      hTrans hA₂ (hSymm hA₂ hM.1) ⟨hj, rfl⟩
    have hSame3 : AtlasSame O₃ φ₃ (f₁₃ (i, y)) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) :=
      hMap₂₃.1 _ _ hM.2 hW2 hSame2
    have hIn3' : AtlasInChart O₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) k :=
      (hA₃.2.2.2.2.2.2.1 _ _ _ _ (hSymm hA₃ hSame3).1 (by rwa [(hSymm hA₃ hSame3).2])).1
    have hHol₁₂ := clc_atlas_chart_coord_holo hA₂ hMap₁₂ hy.1 hj
    have hHol₂₃ := clc_atlas_chart_coord_holo hA₃ hMap₂₃ hW2 hIn3'
    have hEqEv :
        (fun y' => atlasCoord φ₃ (f₁₃ (i, y')) k) =ᶠ[𝓝 y]
          (fun y' => atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y')) j)) k) := by
      have hWmem : ∀ᶠ y' in 𝓝 y, atlasCoord φ₂ (f₁₂ (i, y')) j ∈ W₂ j :=
        hHol₁₂.2.continuousAt.eventually ((hNb₂'.1 j).1.mem_nhds hW2)
      have hKmem : ∀ᶠ y' in 𝓝 y,
          AtlasInChart O₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y')) j)) k :=
        hHol₁₂.2.continuousAt.eventually hHol₂₃.1
      filter_upwards [(hV₁'open i).1.mem_nhds hy, hHol₁₂.1, hWmem, hKmem] with y' hy' hj' hW' hk'
      have hM' := hPick (i, y') hy'
      have hS2' : AtlasSame O₂ φ₂ (pickMid (i, y')) (j, atlasCoord φ₂ (f₁₂ (i, y')) j) :=
        hTrans hA₂ (hSymm hA₂ hM'.1) ⟨hj', rfl⟩
      have hS3' : AtlasSame O₃ φ₃ (f₁₃ (i, y')) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y')) j)) :=
        hMap₂₃.1 _ _ hM'.2 hW' hS2'
      have hcoc := (hA₃.2.2.2.2.2.2.1 (f₁₃ (i, y')).1
        (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y')) j)).1 k (f₁₃ (i, y')).2
        hS3'.1 (by rwa [hS3'.2])).2
      rw [hS3'.2] at hcoc
      exact hcoc.symm
    have hD_comp : HasFDerivAt
        (fun y' => atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y')) j)) k)
        ((fderiv ℂ (fun u => atlasCoord φ₃ (f₂₃ (j, u)) k) (atlasCoord φ₂ (f₁₂ (i, y)) j)).comp
          (fderiv ℂ (fun y' => atlasCoord φ₂ (f₁₂ (i, y')) j) y)) y :=
      hHol₂₃.2.hasFDerivAt.comp (f := fun y' => atlasCoord φ₂ (f₁₂ (i, y')) j) y hHol₁₂.2.hasFDerivAt
    have hD : fderiv ℂ (fun y' => atlasCoord φ₃ (f₁₃ (i, y')) k) y =
        (fderiv ℂ (fun u => atlasCoord φ₃ (f₂₃ (j, u)) k) (atlasCoord φ₂ (f₁₂ (i, y)) j)).comp
          (fderiv ℂ (fun y' => atlasCoord φ₂ (f₁₂ (i, y')) j) y) :=
      (hD_comp.congr_of_eventuallyEq hEqEv).fderiv
    have hpt : atlasCoord φ₃ (f₁₃ (i, y)) k =
        atlasCoord φ₃ (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) k := hEqEv.self_of_nhds
    have hP1 := hPull₁₂ i y j hy.1 hj
    have hP2 := hPull₂₃ j (atlasCoord φ₂ (f₁₂ (i, y)) j) k hW2 hIn3'
    refine ⟨hSame3, mul_ne_zero hP2.1 hP1.1, fun w => ?_⟩
    rw [hpt, hD, ContinuousLinearMap.comp_apply, hP2.2, hP1.2]
    ring
  have hPull₁₃ : ∀ (i : ι) (y : Fin 5 → ℂ) (k : ν), y ∈ V₁' i → AtlasInChart O₃ (f₁₃ (i, y)) k →
      μ₁₃ i k y ≠ 0 ∧ ∀ w, α₃ k (atlasCoord φ₃ (f₁₃ (i, y)) k)
        (fderiv ℂ (fun y' => atlasCoord φ₃ (f₁₃ (i, y')) k) y w) = μ₁₃ i k y * α₁ i y w := by
    intro i y k hy hk
    have hM := hPick (i, y) hy
    have hW2 : atlasCoord φ₂ (f₁₂ (i, y)) (pickMid (i, y)).1 ∈ W₂ (pickMid (i, y)).1 := by
      change φ₂ (f₁₂ (i, y)).1 (pickMid (i, y)).1 (f₁₂ (i, y)).2 ∈ W₂ (pickMid (i, y)).1
      rw [hM.1.2]
      exact hM.2
    have hChain := hPullChain i y (pickMid (i, y)).1 k hy hM.1.1 hW2 hk
    have hEx : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w : Fin 5 → ℂ,
        α₃ k (atlasCoord φ₃ (f₁₃ (i, y)) k)
          (fderiv ℂ (fun y' => atlasCoord φ₃ (f₁₃ (i, y')) k) y w) = μ * α₁ i y w :=
      ⟨μ₂₃ (pickMid (i, y)).1 k (atlasCoord φ₂ (f₁₂ (i, y)) (pickMid (i, y)).1) *
        μ₁₂ i (pickMid (i, y)).1 y, hChain.2⟩
    exact Classical.epsilon_spec hEx
  have hMultEq : ∀ (i : ι) (y : Fin 5 → ℂ) (j : κ) (k : ν),
      y ∈ V₁' i → AtlasInChart O₂ (f₁₂ (i, y)) j →
      atlasCoord φ₂ (f₁₂ (i, y)) j ∈ W₂ j →
      AtlasInChart O₃ (f₁₃ (i, y)) k →
      AtlasSame O₃ φ₃ (f₁₃ (i, y)) (f₂₃ (j, atlasCoord φ₂ (f₁₂ (i, y)) j)) ∧
      μ₁₃ i k y = μ₂₃ j k (atlasCoord φ₂ (f₁₂ (i, y)) j) * μ₁₂ i j y := by
    intro i y j k hy hj hW2 hk
    have hChain := hPullChain i y j k hy hj hW2 hk
    have hP := hPull₁₃ i y k hy hk
    refine ⟨hChain.1, ?_⟩
    have hαNZ : α₁ i y ≠ 0 := hC₁.2.2.1 i y ((hV₁'open i).2 hy)
    obtain ⟨w, hw⟩ : ∃ w : Fin 5 → ℂ, α₁ i y w ≠ 0 := by
      by_contra hall; push Not at hall; exact hαNZ (ContinuousLinearMap.ext hall)
    have hEq := (hP.2 w).symm.trans (hChain.2.2 w)
    exact mul_right_cancel₀ hw hEq
  have hSky₁₃ : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo O₁ φ₁ O₃ φ₃ V₁' f₁₃ (Q₁ x a b z)
        (Q₃ ((ψ₂₃ ∘ ψ₁₂) x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)) := by
    have hEv2 : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁' r₂' : Bool → ℂ → Bool × ℂ, ∀ a b z,
        AtlasMapsTo O₂ φ₂ O₃ φ₃ W₂ f₂₃ (Q₂ (ψ₁₂ x) a b z)
          (Q₃ (ψ₂₃ (ψ₁₂ x)) (r₁' a z.1).1 (r₂' b z.2).1 ((r₁' a z.1).2, (r₂' b z.2).2)) :=
      (by simpa only [h0₁] using hAna₁.continuousAt.tendsto : Tendsto ψ₁₂ (𝓝 0) (𝓝 0)).eventually hSky₂₃
    filter_upwards [hSky₁₂, hEv2] with x ⟨r₁, r₂, hr₁⟩ ⟨r₁', r₂', hr₂⟩
    refine ⟨fun a z => r₁' (r₁ a z).1 (r₁ a z).2, fun b z => r₂' (r₂ b z).1 (r₂ b z).2, ?_⟩
    intro a b z
    rcases hr₁ a b z with ⟨p₀, hp₀S, hp₀V, hp₀Map⟩
    rcases hr₂ (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2) with ⟨q₀, hq₀S, hq₀W, hq₀Map⟩
    have hp₀V' : p₀.2 ∈ V₁' p₀.1 := ⟨hp₀V, ⟨q₀, hTrans hA₂ hp₀Map hq₀S, hq₀W⟩⟩
    have hp₀M := hPick p₀ hp₀V'
    have hMid : AtlasSame O₂ φ₂ (pickMid p₀) q₀ :=
      hTrans hA₂ (hSymm hA₂ hp₀M.1) (hTrans hA₂ hp₀Map hq₀S)
    exact ⟨p₀, hp₀S, hp₀V', hTrans hA₃ (hMap₂₃.1 _ _ hp₀M.2 hq₀W hMid) hq₀Map⟩
  refine ⟨V₁', W₃', f₁₃, f₃₁, μ₁₃, fun _ _ hy => hy.1, fun _ _ hw => hw.1, hMultEq,
    hAna₂.comp_of_eq hAna₁ h0₁, by simp only [Function.comp_apply, h0₁, h0₂], ?_,
    hNb₁', hNb₃', hMap₁₃, hMap₃₁, hInv₁₃, hInv₃₁, hPull₁₃, ?_, hSky₁₃⟩
  · have hD0₂' : HasFDerivAt ψ₂₃ (ContinuousLinearMap.id ℂ MPt) (ψ₁₂ 0) := by
      rw [h0₁]; exact hD0₂
    have hc := hD0₂'.comp (0 : MPt) hD0₁
    simpa only [ContinuousLinearMap.comp_id] using hc
  · intro i₁ i₂ k₁ k₂ y₁ y₂ hy₁ hy₂ hSame hk₁ hk₂
    exact clc_contact_mult_intertwine hA₁ hC₁ hA₃ hC₃ hV₁'open hMap₁₃
      (fun i y k hy hk => (hPull₁₃ i y k hy hk).2) hy₁ hy₂ hSame hk₁ hk₂

/-! ### Part 4: Transport of `IsContactSkyComparison` to `curvedConormalSkySwapped` -/

private lemma clc_contactSky_to_swapped {ι : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (E_sw : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ_sw : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
    (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (μ : ι → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
    (hCmp : IsContactSkyComparison
      U O φ α c (fun x a b z => Q (spinSwapPoint x) b a (z.2, z.1))
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSky E_sw H Γ) ψ_sw V V' f f' μ) :
    IsContactSkyComparison
      U O φ α c Q
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSkySwapped E_sw H Γ)
      (fun x => spinSwapPoint (ψ_sw (spinSwapPoint x))) V V' f f' μ := by
  rcases hCmp with ⟨hAna, h0, hD0, hNb, hNb', hMap, hMap', hInv1, hInv2, hPull, hInt, hSky⟩
  have hAna_sw : AnalyticAt ℂ (fun x => spinSwapPoint (ψ_sw (spinSwapPoint x))) 0 :=
    (spinSwapPoint_analyticAt 0).comp_of_eq
      (hAna.comp_of_eq (spinSwapPoint_analyticAt 0) rfl) h0
  have h0_sw : spinSwapPoint (ψ_sw (spinSwapPoint 0)) = 0 := by simp only [spinSwapPoint_zero, h0]
  have hD0_sw : HasFDerivAt (fun x => spinSwapPoint (ψ_sw (spinSwapPoint x)))
      (ContinuousLinearMap.id ℂ MPt) 0 := spinSwap_conj_hasFDerivAt_id hD0
  have hSet1 : {p | ∃ (a b : Bool) (z : ℂ × ℂ), p = Q 0 a b z} =
      {p | ∃ (a b : Bool) (z : ℂ × ℂ), p = Q (spinSwapPoint 0) b a (z.2, z.1)} := by
    ext p; simp only [Set.mem_ofPred_eq, spinSwapPoint_zero]
    exact ⟨fun ⟨a, b, z, hp⟩ => ⟨b, a, (z.2, z.1), hp⟩, fun ⟨a, b, z, hp⟩ => ⟨b, a, (z.2, z.1), hp⟩⟩
  have hSet2 : {q | ∃ (a b : Bool) (z : ℂ × ℂ), q = curvedConormalSkySwapped E_sw H Γ 0 a b z} =
      {q | ∃ (a b : Bool) (z : ℂ × ℂ), q = curvedConormalSky E_sw H Γ 0 a b z} := by
    ext q; simp only [Set.mem_ofPred_eq, curvedConormalSkySwapped, spinSwapPoint_zero]
    exact ⟨fun ⟨a, b, z, hq⟩ => ⟨b, a, (z.2, z.1), hq⟩, fun ⟨a, b, z, hq⟩ => ⟨b, a, (z.2, z.1), hq⟩⟩
  refine ⟨hAna_sw, h0_sw, hD0_sw, ?_, ?_, hMap, hMap', hInv1, hInv2, hPull, hInt, ?_⟩
  · simpa only [hSet1] using hNb
  · simpa only [hSet2] using hNb'
  · filter_upwards [(spinSwapPoint_tendsto 0).eventually hSky] with x ⟨r₁, r₂, hr⟩
    refine ⟨r₂, r₁, fun a b z => ?_⟩
    simpa only [curvedConormalSkySwapped, spinSwapPoint_inv] using hr b a (z.2, z.1)

/-! ### Part 5: Local holomorphic `P81SourceComparison` chart lift from `IsContactSkyComparison` -/

private lemma clc_analyticOnNhd_vec {n m : ℕ} (hOsg : T_holo_osgood)
    {S : Set (Fin n → ℂ)} (hS : IsOpen S) {F : (Fin n → ℂ) → (Fin m → ℂ)}
    (hDiff : DifferentiableOn ℂ F S) : AnalyticOnNhd ℂ F S := by
  intro y hy
  have hComp : ∀ k : Fin m, AnalyticAt ℂ (fun x => F x k) y := fun k =>
    hOsg (Fin n → ℂ) S (fun x => F x k) hS
      (fun x hx =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) k).differentiableAt.differentiableWithinAt.comp
          x (hDiff x hx) (Set.mapsTo_univ _ _)) y hy
  exact analyticAt_pi_iff.mpr hComp

private lemma clc_cotangent_chart_lift {ι κ : Type}
    (hTrans : T_holo_atlas_same_trans) (hOsg : T_holo_osgood)
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c' : κ → κ → (Fin 5 → ℂ) → ℂ)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : κ → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (μ : ι → κ → (Fin 5 → ℂ) → ℂ)
    (hA : IsHoloAtlas 5 U O φ) (hC : IsHoloContact U O φ α c)
    (hA' : IsHoloAtlas 5 U' O' φ') (hC' : IsHoloContact U' O' φ' α' c')
    (hCmp : IsContactSkyComparison U O φ α c Q U' O' φ' α' c' Q' ψ V V' f f' μ)
    (i : ι) (y₀ : Fin 5 → ℂ) (j : κ)
    (hy₀ : y₀ ∈ V i) (hj₀ : AtlasInChart O' (f (i, y₀)) j)
    (hw₀ : atlasCoord φ' (f (i, y₀)) j ∈ V' j) :
    ∃ A : P81SourceComparison,
      y₀ ∈ A.ray.source ∧
      (∀ y ∈ A.ray.source, A.shift y = 0) ∧
      IsCotangentChartLift O' φ' α α' V f μ i j A := by
  rcases hCmp with ⟨_, _, _, hNb, hNb', hMap, hMap', hInv1, hInv2, hPull, _, _⟩
  let f_loc : P81RayChart → P81RayChart := fun y => atlasCoord φ' (f (i, y)) j
  let g_loc : P81RayChart → P81RayChart := fun w => atlasCoord φ (f' (j, w)) i
  let S₁ : Set P81RayChart := {y | y ∈ V i ∧ AtlasInChart O' (f (i, y)) j}
  let S₂ : Set P81RayChart := {w | w ∈ V' j ∧ AtlasInChart O (f' (j, w)) i}
  have hS₁open : IsOpen S₁ := isOpen_iff_mem_nhds.mpr fun y hy => by
    have hHol := clc_atlas_chart_coord_holo hA' hMap hy.1 hy.2
    filter_upwards [(hNb.1 i).1.mem_nhds hy.1, hHol.1] with y' hy' hj'
    exact ⟨hy', hj'⟩
  have hS₂open : IsOpen S₂ := isOpen_iff_mem_nhds.mpr fun w hw => by
    have hHol := clc_atlas_chart_coord_holo hA hMap' hw.1 hw.2
    filter_upwards [(hNb'.1 j).1.mem_nhds hw.1, hHol.1] with w' hw' hi'
    exact ⟨hw', hi'⟩
  have hfDiff : DifferentiableOn ℂ f_loc S₁ := fun y hy =>
    (clc_atlas_chart_coord_holo hA' hMap hy.1 hy.2).2.differentiableWithinAt
  have hgDiff : DifferentiableOn ℂ g_loc S₂ := fun w hw =>
    (clc_atlas_chart_coord_holo hA hMap' hw.1 hw.2).2.differentiableWithinAt
  let W_src : Set P81RayChart := S₁ ∩ f_loc ⁻¹' S₂
  let W_tgt : Set P81RayChart := S₂ ∩ g_loc ⁻¹' S₁
  have hWsrcOpen : IsOpen W_src :=
    hfDiff.continuousOn.isOpen_inter_preimage hS₁open hS₂open
  have hWtgtOpen : IsOpen W_tgt :=
    hgDiff.continuousOn.isOpen_inter_preimage hS₂open hS₁open
  have hLeft : ∀ y ∈ W_src, g_loc (f_loc y) = y := by
    intro y hy
    have hM1 : AtlasMapsTo O φ O' φ' V f (i, y) (j, f_loc y) :=
      clc_atlasMapsTo_of_mem hA (fun r => (hNb.1 r).2) hy.1.1 ⟨hy.1.2, rfl⟩
    have hM2 := hInv1 _ _ hM1
    have hSame := clc_atlasMapsTo_unique hTrans hA hMap' hy.2.1 hM2
    exact hSame.2
  have hRight : ∀ w ∈ W_tgt, f_loc (g_loc w) = w := by
    intro w hw
    have hM1 : AtlasMapsTo O' φ' O φ V' f' (j, w) (i, g_loc w) :=
      clc_atlasMapsTo_of_mem hA' (fun r => (hNb'.1 r).2) hw.1.1 ⟨hw.1.2, rfl⟩
    have hM2 := hInv2 _ _ hM1
    have hSame := clc_atlasMapsTo_unique hTrans hA' hMap hw.2.1 hM2
    exact hSame.2
  have hMapsTo : MapsTo f_loc W_src W_tgt := fun y hy =>
    ⟨hy.2, by change g_loc (f_loc y) ∈ S₁; rw [hLeft y hy]; exact hy.1⟩
  have hMapsTo' : MapsTo g_loc W_tgt W_src := fun w hw =>
    ⟨hw.2, by change f_loc (g_loc w) ∈ S₂; rw [hRight w hw]; exact hw.1⟩
  let rayOPH : OpenPartialHomeomorph P81RayChart P81RayChart :=
    { toFun := f_loc
      invFun := g_loc
      source := W_src
      target := W_tgt
      map_source' := hMapsTo
      map_target' := hMapsTo'
      left_inv' := hLeft
      right_inv' := hRight
      open_source := hWsrcOpen
      open_target := hWtgtOpen
      continuousOn_toFun := hfDiff.continuousOn.mono Set.inter_subset_left
      continuousOn_invFun := hgDiff.continuousOn.mono Set.inter_subset_left }
  let A : P81SourceComparison :=
    { ray := rayOPH
      unit := fun y => μ i j y
      shift := fun _ => 0 }
  have hy₀_mem : y₀ ∈ W_src := by
    refine ⟨⟨hy₀, hj₀⟩, hw₀, ?_⟩
    have hM1 : AtlasMapsTo O φ O' φ' V f (i, y₀) (j, f_loc y₀) :=
      clc_atlasMapsTo_of_mem hA (fun r => (hNb.1 r).2) hy₀ ⟨hj₀, rfl⟩
    have hSame := clc_atlasMapsTo_unique hTrans hA hMap' hw₀ (hInv1 _ _ hM1)
    exact hSame.1
  have hRayAna : AnalyticOnNhd ℂ (A.ray : P81RayChart → P81RayChart) A.ray.source :=
    clc_analyticOnNhd_vec hOsg hWsrcOpen (hfDiff.mono Set.inter_subset_left)
  have hSymmAna : AnalyticOnNhd ℂ (A.ray.symm : P81RayChart → P81RayChart) A.ray.target :=
    clc_analyticOnNhd_vec hOsg hWtgtOpen (hgDiff.mono Set.inter_subset_left)
  have hUnitAna : AnalyticOnNhd ℂ A.unit A.ray.source := by
    intro y hy
    have hαNZ : α i y ≠ 0 := hC.2.2.1 i y ((hNb.1 i).2 hy.1.1)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 5 → ℂ, α i y v₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hαNZ (ContinuousLinearMap.ext hall)
    have hαiAna : AnalyticAt ℂ (fun y' => α i y' v₀) y :=
      hOsg P81RayChart (U i) (fun y' => α i y' v₀) (hA.1 i)
        (fun y' hy' => ((ContinuousLinearMap.apply ℂ ℂ v₀).differentiableAt.differentiableWithinAt).comp
          y' (hC.2.1 i y' hy') (Set.mapsTo_univ _ _)) y ((hNb.1 i).2 hy.1.1)
    have hα'Ana : AnalyticOnNhd ℂ (fun p : P81RayChart × P81RayChart => α' j p.1 p.2)
        (U' j ×ˢ Set.univ) := by
      have hOpen : IsOpen (U' j ×ˢ (Set.univ : Set P81RayChart)) := (hA'.1 j).prod isOpen_univ
      have hDiffP : DifferentiableOn ℂ (fun p : P81RayChart × P81RayChart => α' j p.1 p.2)
          (U' j ×ˢ Set.univ) := fun p hp => by
        have h1 : DifferentiableAt ℂ (fun q : P81RayChart × P81RayChart => α' j q.1) p :=
          ((hC'.2.1 j).differentiableAt ((hA'.1 j).mem_nhds hp.1)).comp p differentiableAt_fst
        have h2 : DifferentiableAt ℂ (fun q : P81RayChart × P81RayChart => q.2) p :=
          differentiableAt_snd
        exact (h1.clm_apply h2).differentiableWithinAt
      exact hOsg (P81RayChart × P81RayChart) (U' j ×ˢ Set.univ)
        (fun p => α' j p.1 p.2) hOpen hDiffP
    have hDfAna : AnalyticAt ℂ (fun y' => fderiv ℂ f_loc y' v₀) y := by
      obtain ⟨p, r, hp⟩ := hRayAna y hy
      exact ((ContinuousLinearMap.apply ℂ P81RayChart v₀).comp_hasFPowerSeriesOnBall
        hp.fderiv).analyticAt
    have hNumAna : AnalyticAt ℂ (fun y' => α' j (f_loc y') (fderiv ℂ f_loc y' v₀)) y :=
      (hα'Ana (f_loc y, fderiv ℂ f_loc y v₀)
        ⟨(hNb'.1 j).2 hy.2.1, Set.mem_univ _⟩).comp_of_eq ((hRayAna y hy).prod hDfAna) rfl
    have hQuotAna : AnalyticAt ℂ
        (fun y' => α' j (f_loc y') (fderiv ℂ f_loc y' v₀) / α i y' v₀) y :=
      hNumAna.div hαiAna hv₀
    have hEqEv : A.unit =ᶠ[𝓝 y]
        fun y' => α' j (f_loc y') (fderiv ℂ f_loc y' v₀) / α i y' v₀ := by
      filter_upwards [hWsrcOpen.mem_nhds hy,
        hαiAna.continuousAt.eventually (isOpen_ne.mem_nhds hv₀)] with y' hy' hnz
      have hP := (hPull i y' j hy'.1.1 hy'.1.2).2 v₀
      exact (eq_div_iff hnz).mpr hP.symm
    exact hQuotAna.congr hEqEv.symm
  have hShiftAna : AnalyticOnNhd ℂ A.shift A.ray.source := fun _ _ => analyticAt_const
  have hAffAna : AnalyticOnNhd ℂ A.affine A.affineSource := by
    intro p hp
    have h1 : AnalyticAt ℂ (fun q : P81AffineChart => A.ray q.1) p :=
      (hRayAna p.1 hp.1).comp_of_eq analyticAt_fst rfl
    have h2 : AnalyticAt ℂ (fun q : P81AffineChart => (A.unit q.1)⁻¹ * q.2 + A.shift q.1) p := by
      have hu : AnalyticAt ℂ (fun q : P81AffineChart => A.unit q.1) p :=
        (hUnitAna p.1 hp.1).comp_of_eq analyticAt_fst rfl
      have hs : AnalyticAt ℂ (fun q : P81AffineChart => A.shift q.1) p :=
        (hShiftAna p.1 hp.1).comp_of_eq analyticAt_fst rfl
      exact ((hu.inv (hPull i p.1 j hp.1.1.1 hp.1.1.2).1).mul analyticAt_snd).add hs
    exact h1.prod h2
  refine ⟨A, hy₀_mem, fun _ _ => rfl, ?_, hAffAna, ?_⟩
  · refine ⟨hRayAna, hSymmAna, hUnitAna, hShiftAna,
      fun y hy => (hPull i y j hy.1.1 hy.1.2).1,
      fun y hy v => (hPull i y j hy.1.1 hy.1.2).2 v⟩
  · intro y hy
    exact ⟨hy.1.1, hy.1.2, rfl, rfl⟩

/-! ### Main Theorem Assembly -/

theorem S_8_2_ray_spin_swap_and_comp_v1_v1
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (hOsg : T_holo_osgood) :
    T_8_2_ray_spin_swap_and_comp_v1 := by
  refine ⟨⟨fun _ S => clc_spinSwapRayTuple_inv S,
      fun _ _ h => clc_spinSwapRayHom_inv h,
      clc_isFixedMarkIsometryVia_swap,
      fun Λ _ S hS => clc_isRayObjectT_swap Λ S hS,
      fun _ S g hg => clc_rayRecoversT_swap S g hg,
      fun _ _ S₁ S₂ h hh => clc_isRayComparisonT_swap S₁ S₂ h hh,
      fun _ S V Tcal hCal => clc_isContactDualTranslation_swap S V Tcal hCal,
      fun _ _ S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A hP =>
        clc_isProp81ChartComparison_swap S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A hP⟩,
    fun Λ _ _ S₁ S₂ h hS₁ hS₂ hh => clc_rayComparison_to_contactSky Λ S₁ S₂ h hS₁ hS₂ hh,
    fun _ _ _ U₁ O₁ φ₁ α₁ c₁ Q₁ U₂ O₂ φ₂ α₂ c₂ Q₂ U₃ O₃ φ₃ α₃ c₃ Q₃
        ψ₁₂ ψ₂₃ V₁ V₂ W₂ W₃ f₁₂ f₂₁ f₂₃ f₃₂ μ₁₂ μ₂₃
        hA₁ hC₁ hA₂ hC₂ hA₃ hC₃ h₁₂ h₂₃ hSurj0 =>
      clc_contactSky_comp hSymm hTrans U₁ O₁ φ₁ α₁ c₁ Q₁ U₂ O₂ φ₂ α₂ c₂ Q₂ U₃ O₃ φ₃ α₃ c₃ Q₃
        ψ₁₂ ψ₂₃ V₁ V₂ W₂ W₃ f₁₂ f₂₁ f₂₃ f₃₂ μ₁₂ μ₂₃
        hA₁ hC₁ hA₂ hC₂ hA₃ hC₃ h₁₂ h₂₃ hSurj0,
    fun _ U O φ α c Q U3 O3 φ3 E_sw H Γ ψ_sw V V' f f' μ hCmp =>
      clc_contactSky_to_swapped U O φ α c Q U3 O3 φ3 E_sw H Γ ψ_sw V V' f f' μ hCmp,
    fun _ _ U O φ α c Q U' O' φ' α' c' Q' ψ V V' f f' μ hA hC hA' hC' hCmp i y₀ j hy₀ hj₀ hw₀ =>
      clc_cotangent_chart_lift hTrans hOsg U O φ α c Q U' O' φ' α' c' Q' ψ V V' f f' μ
        hA hC hA' hC' hCmp i y₀ j hy₀ hj₀ hw₀⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
