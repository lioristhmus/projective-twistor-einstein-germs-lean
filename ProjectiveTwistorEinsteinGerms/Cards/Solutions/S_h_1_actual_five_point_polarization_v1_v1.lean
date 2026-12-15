module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_five_point_polarization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_affine_lift_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set
open scoped Matrix BigOperators

private theorem fpDetAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix Index Index ℂ} {s : E}
    (hF : ∀ i j, AnalyticAt ℂ (fun x => F x i j) s) :
    AnalyticAt ℂ (fun x => (F x).det) s := by
  have heq : (fun x => (F x).det) =
      fun x => ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Index, F x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hF (σ i) i)

private theorem fpInvAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix Index Index ℂ} {s : E}
    (hF : ∀ i j, AnalyticAt ℂ (fun x => F x i j) s) (hdet : (F s).det ≠ 0) :
    ∀ i j, AnalyticAt ℂ (fun x => (F x)⁻¹ i j) s := by
  intro i j
  have heq : (fun x => (F x)⁻¹ i j) =
      fun x => ((F x).det)⁻¹ *
        ((F x).updateRow j (Pi.single (M := fun _ : Index => ℂ) i (1 : ℂ))).det := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [heq]
  refine ((fpDetAnalytic hF).inv hdet).mul (fpDetAnalytic fun r c => ?_)
  by_cases hr : r = j
  · subst hr
    have he : (fun x => (F x).updateRow r (Pi.single (M := fun _ : Index => ℂ) i (1 : ℂ)) r c) =
        fun _ => Pi.single (M := fun _ : Index => ℂ) i (1 : ℂ) c := by
      funext x
      simp
    rw [he]
    exact analyticAt_const
  · have he : (fun x => (F x).updateRow j (Pi.single (M := fun _ : Index => ℂ) i (1 : ℂ)) r c) =
        fun x => F x r c := by
      funext x
      simp [Matrix.updateRow_ne hr]
    rw [he]
    exact hF r c

private theorem fpVecMulAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Index → ℂ} {F : E → Matrix Index Index ℂ} {s : E}
    (hf : ∀ i, AnalyticAt ℂ (fun x => f x i) s)
    (hF : ∀ i j, AnalyticAt ℂ (fun x => F x i j) s) (j : Index) :
    AnalyticAt ℂ (fun x => (f x ᵥ* F x) j) s := by
  change AnalyticAt ℂ (fun x => ∑ i : Index, f x i * F x i j) s
  exact Finset.analyticAt_fun_sum _ fun i _ => (hf i).mul (hF i j)

private theorem fpCorner (j k : Index) :
    nullDir (decide (j.1 = 1), decide (j.2 = 1)) (0,0) k = if j = k then 1 else 0 := by
  rcases j with ⟨j₁,j₂⟩
  rcases k with ⟨k₁,k₂⟩
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp [nullDir, p1Spinor, p1Hat, Prod.mk.injEq]

private theorem fpKodairaBasis {ι : Type} (C : CalibratedAffineTuple ι) (x : MPt)
    (L : MPt ≃ₗ[ℂ] MPt) (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : Index) :
    ((h1SkyKodRowV1 (fun _ : Unit => C) (fun _ => x) a b i ((),z)) ᵥ*
      LinearMap.toMatrix' L.toLinearMap) j =
      skyKod C.phi C.alpha C.Q x (L (Pi.single j 1)) a b z i := by
  let A : MPt →L[ℂ] ℂ := (C.alpha i (atlasCoord C.phi (C.Q x a b z) i)).comp
    (fderiv ℂ (fun y => atlasCoord C.phi (C.Q y a b z) i) x)
  let u : MPt := L (Pi.single j 1)
  have basis : (∑ k : Index, u k • (Pi.single k (1 : ℂ) : MPt)) = u := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro l _ hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · simp
  calc
    _ = ∑ k : Index, A (Pi.single k 1) * u k := rfl
    _ = ∑ k : Index, A (u k • Pi.single k 1) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = A (∑ k : Index, u k • Pi.single k 1) := (map_sum A _ _).symm
    _ = _ := by rw [basis]; rfl

private theorem fpFiber {E ι : Type} (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (corner : Index → ι) (ref : ι) (s : E)
    (hSegre : T_4_3_sky_segre_frame)
    (hSky : IsSkyAt (C s).O (C s).phi (C s).alpha (C s).c (C s).Q (site s))
    (hCorner : ∀ j : Index,
      AtlasInChart (C s).O ((C s).Q (site s) (decide (j.1 = 1)) (decide (j.2 = 1)) (0,0)) (corner j))
    (hRef : AtlasInChart (C s).O ((C s).Q (site s) false false (1,1)) ref) :
    let R := h1SkyKodCornersV1 C site corner s
    let μ := h1FivePointSkyPolarV1 C site corner ref
    R.det ≠ 0 ∧
      (∀ j, (h1SkyKodReferenceV1 C site ref s ᵥ* R⁻¹) j ≠ 0) ∧
      μ false false ref (s,(1,1)) = 1 ∧
      ∃ ξ : Bool → Bool → (ℂ × ℂ) → ι → ℂ,
        IsSkyLineSection (C s).O (C s).phi (C s).c ((C s).Q (site s)) (-1) (-1) ξ ∧
        SkyNowhereZero (C s).O ((C s).Q (site s)) ξ ∧
        ∀ a b z i, AtlasInChart (C s).O ((C s).Q (site s) a b z) i →
          μ a b i (s,z) = ξ a b z i / ξ false false (1,1) ref := by
  classical
  intro R μ
  obtain ⟨L, ξ, hξ, hξne, hL⟩ := hSegre ι (C s).O (C s).phi (C s).alpha (C s).c (C s).Q (site s) hSky
  let N : Matrix Index Index ℂ := LinearMap.toMatrix' L.toLinearMap
  let u (j : Index) := ξ (decide (j.1 = 1)) (decide (j.2 = 1)) (0,0) (corner j)
  have hu j : u j ≠ 0 := hξne _ _ _ _ (hCorner j)
  have hRow a b z i (hi : AtlasInChart (C s).O ((C s).Q (site s) a b z) i) j :
      (h1SkyKodRowV1 C site a b i (s,z) ᵥ* N) j = ξ a b z i * nullDir (a,b) z j := by
    calc
      _ = skyKod (C s).phi (C s).alpha (C s).Q (site s) (L (Pi.single j 1)) a b z i :=
        fpKodairaBasis (C s) (site s) L a b z i j
      _ = _ := by
        rw [hL _ a b z i hi]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · simp
  have hDiag : R * N = Matrix.diagonal u := by
    ext j k
    change (h1SkyKodRowV1 C site (decide (j.1 = 1)) (decide (j.2 = 1)) (corner j) (s,(0,0)) ᵥ* N) k =
      Matrix.diagonal u j k
    rw [hRow _ _ _ _ (hCorner j), fpCorner]
    by_cases h : j = k <;> simp [h, u]
  have hprod : (R * N).det ≠ 0 := by
    rw [hDiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hu j
  have hDet : R.det ≠ 0 := by
    rw [Matrix.det_mul] at hprod
    exact (mul_ne_zero_iff.mp hprod).1
  have hUnit : IsUnit R.det := isUnit_iff_ne_zero.mpr hDet
  have hSolve a b z i (hi : AtlasInChart (C s).O ((C s).Q (site s) a b z) i) j :
      (h1SkyKodRowV1 C site a b i (s,z) ᵥ* R⁻¹) j =
        ξ a b z i * nullDir (a,b) z j / u j := by
    let K := h1SkyKodRowV1 C site a b i (s,z)
    apply (eq_div_iff (hu j)).mpr
    calc
      (K ᵥ* R⁻¹) j * u j = ((K ᵥ* R⁻¹) ᵥ* (R * N)) j := by
        rw [hDiag, Matrix.vecMul_diagonal]
      _ = (K ᵥ* N) j := by
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mul]
      _ = _ := hRow a b z i hi j
  have hRefValue j : (h1SkyKodReferenceV1 C site ref s ᵥ* R⁻¹) j =
      ξ false false (1,1) ref / u j := by
    simpa [h1SkyKodReferenceV1, nullDir, p1Spinor] using hSolve false false (1,1) ref hRef j
  have hRefNe : ξ false false (1,1) ref ≠ 0 := hξne _ _ _ _ hRef
  have hRefRead j : (h1SkyKodReferenceV1 C site ref s ᵥ* R⁻¹) j ≠ 0 := by
    rw [hRefValue]
    exact div_ne_zero hRefNe (hu j)
  have hEq a b z i (hi : AtlasInChart (C s).O ((C s).Q (site s) a b z) i) :
      μ a b i (s,z) = ξ a b z i / ξ false false (1,1) ref := by
    let j := (p1Hat a,p1Hat b)
    change (h1SkyKodRowV1 C site a b i (s,z) ᵥ* R⁻¹) j /
      (h1SkyKodReferenceV1 C site ref s ᵥ* R⁻¹) j = _
    rw [hSolve _ _ _ _ hi, hRefValue]
    have hj : nullDir (a,b) z j = 1 := by simp [j, nullDir, p1Spinor]
    rw [hj, mul_one, div_div_div_cancel_right₀ (hu j)]
  refine ⟨hDet, hRefRead, ?_, ξ, hξ, hξne, hEq⟩
  rw [hEq _ _ _ _ hRef, div_self hRefNe]

theorem S_h_1_actual_five_point_polarization_v1_v1
    (hSegre : T_4_3_sky_segre_frame) (hD7 : T_h_1_actual_affine_lift_family_v1)
    (hOsgood : T_holo_osgood) :
    T_h_1_actual_five_point_polarization_v1 := by
  intro E ι _ _ _ P C site corner ref W hP hAtlas hSky hOpen hCorner hRef hK μ
  let R := h1SkyKodCornersV1 C site corner
  let ell := h1SkyKodReferenceV1 C site ref
  have hFib s (hs : s ∈ P) := fpFiber C site corner ref s hSegre (hSky s hs)
    (fun j => (hCorner s hs j).2) (hRef s hs).2
  have R_an s (hs : s ∈ P) j k : AnalyticAt ℂ (fun t => R t j k) s := by
    have hj : AnalyticAt ℂ (fun t : E => (t, ((0,0) : ℂ × ℂ))) s := analyticAt_id.prod analyticAt_const
    exact (hK _ _ _ k _ (hCorner s hs j)).comp_of_eq hj rfl
  have ell_an s (hs : s ∈ P) k : AnalyticAt ℂ (fun t => ell t k) s := by
    have hj : AnalyticAt ℂ (fun t : E => (t, ((1,1) : ℂ × ℂ))) s := analyticAt_id.prod analyticAt_const
    exact (hK _ _ _ k _ (hRef s hs)).comp_of_eq hj rfl
  have μ_an a b i : AnalyticOnNhd ℂ (μ a b i) (W a b i) := by
    intro p hp
    have hp₀ : p.1 ∈ P := hp.1
    let j := (p1Hat a,p1Hat b)
    have hRInv s (hs : s ∈ P) := fpInvAnalytic (R_an s hs) (hFib s hs).1
    have hInv r k : AnalyticAt ℂ (fun v : E × (ℂ × ℂ) => (R v.1)⁻¹ r k) p :=
      (hRInv p.1 hp₀ r k).comp analyticAt_fst
    have hNum := fpVecMulAnalytic (fun k => hK a b i k _ hp) hInv j
    have hDen := fpVecMulAnalytic (fun k => (ell_an p.1 hp₀ k).comp analyticAt_fst) hInv j
    exact hNum.div hDen ((hFib p.1 hp₀).2.1 j)
  have μ_at s (hs : s ∈ P) :
      IsSkyLineSection (C s).O (C s).phi (C s).c ((C s).Q (site s)) (-1) (-1)
        (fun a b z i => μ a b i (s,z)) ∧
      SkyNowhereZero (C s).O ((C s).Q (site s)) (fun a b z i => μ a b i (s,z)) := by
    obtain ⟨_, _, _, ξ, hξ, hξne, he⟩ := hFib s hs
    change ∀ a b z i, AtlasInChart (C s).O ((C s).Q (site s) a b z) i →
      μ a b i (s,z) = ξ a b z i / ξ false false (1,1) ref at he
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a b i
      exact (μ_an a b i).differentiableOn.comp ((differentiableOn_const s).prodMk differentiableOn_id)
        (fun z hz => ⟨hs,hz⟩)
    · intro a b z i j hi hj
      change μ a b j (s,z) = (C s).c i j _ * μ a b i (s,z)
      rw [he a b z j hj, he a b z i hi, hξ.2.1 a b z i j hi hj, mul_div_assoc]
    · intro b z i hz hi hj
      change μ false b i (s,z) = z.1 ^ (-1 : ℤ) * μ true b i (s,(z.1⁻¹,z.2))
      rw [he false b z i hi, he true b (z.1⁻¹,z.2) i hj, hξ.2.2.1 b z i hz hi hj, mul_div_assoc]
    · intro a z i hz hi hj
      change μ a false i (s,z) = z.2 ^ (-1 : ℤ) * μ a true i (s,(z.1,z.2⁻¹))
      rw [he a false z i hi, he a true (z.1,z.2⁻¹) i hj, hξ.2.2.2 a z i hz hi hj, mul_div_assoc]
    · intro a b z i hi
      change μ a b i (s,z) ≠ 0
      rw [he a b z i hi]
      exact div_ne_zero (hξne a b z i hi) (hξne false false (1,1) ref (hRef s hs).2)
  refine ⟨fun s hs => ⟨(hFib s hs).1, (hFib s hs).2.1, (hFib s hs).2.2.1⟩, μ_an, μ_at, ?_⟩
  intro hTorsor hShift
  have hInput : H1ActualAffineSkyInputV1 P C site μ :=
    ⟨hP,hAtlas,fun s hs => (hSky s hs).1,hTorsor,hOpen,hShift,
      fun a b i => (μ_an a b i).differentiableOn,fun s hs => (μ_at s hs).1,fun s hs => (μ_at s hs).2⟩
  obtain ⟨T, hT, hAt, hEq, hOld⟩ := hD7 P C site μ hInput
  exact ⟨hInput, T, fun a b i => hOsgood _ (W a b i) (T a b i) (hOpen a b i) (hT a b i),
    hAt, hEq, hOld⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
