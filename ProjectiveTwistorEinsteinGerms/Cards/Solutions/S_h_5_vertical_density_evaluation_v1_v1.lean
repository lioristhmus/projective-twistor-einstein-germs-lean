module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_density_evaluation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_line_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Filter Set Matrix
open scoped Topology BigOperators

private lemma pairing_single (g : Matrix Index Index ℂ) (v : MPt) (k : Index) :
    metricPair g v (Pi.single k 1) = (g.transpose *ᵥ v) k := by
  classical
  simp [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

private lemma aux_pairing (g : Matrix Index Index ℂ) (c : ℂ) (v w : MPt) :
    metricPair (c • g) v w = metricPair g (c • v) w := by
  unfold metricPair Matrix.mulVec dotProduct
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem eq_verticalEval {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField)
    (x : MPt) (a b : Bool) (q : ℂ × ℂ) (i : ι)
    (hg : (g x).det ≠ 0) (v : MPt)
    (hv : ∀ w, metricPair (g x) v w = skyKod C.phi C.alpha C.Q x w a b q i) :
    h5VerticalDensityEval C g x a b q i = v := by
  classical
  have hm : IsUnit (g x).transpose.det := by rwa [Matrix.det_transpose, isUnit_iff_ne_zero]
  have hvec : (g x).transpose *ᵥ v = fun k => skyKod C.phi C.alpha C.Q x (Pi.single k 1) a b q i := by
    funext k
    rw [← pairing_single]
    exact hv _
  unfold h5VerticalDensityEval
  rw [← hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hm, Matrix.one_mulVec]

private theorem verticalEval_basis {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField)
    (x : MPt) (a b : Bool) (q : ℂ × ℂ) (i : ι) (k : Index) :
    h5VerticalDensityEval C g x a b q i k =
      skyKod C.phi C.alpha C.Q x (fun j => (g x).transpose⁻¹ k j) a b q i := by
  classical
  let L := (C.alpha i (atlasCoord C.phi (C.Q x a b q) i)).comp
    (fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' a b q) i) x)
  let row : MPt := fun j => (g x).transpose⁻¹ k j
  have hrow : row = ∑ j : Index, row j • Pi.single j 1 := by
    ext j
    simp [Pi.single_apply]
  change (∑ j : Index, row j * L (Pi.single j 1)) = L row
  conv_rhs => rw [hrow]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem verticalEval_analytic (hOsg : T_holo_osgood) {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField)
    (x : MPt) (a b : Bool) (q : ℂ × ℂ) (i : ι)
    (hg : ∀ j k, AnalyticAt ℂ (fun x => g x j k) x) (hdet : (g x).det ≠ 0)
    (hAtlas : IsHoloAtlas 5 C.U C.O C.phi) (hContact : IsHoloContact C.U C.O C.phi C.alpha C.c)
    (hi : AtlasInChart C.O (C.Q x a b q) i)
    (hQ : AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a b y.2) i) (x,q)) :
    AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) => h5VerticalDensityEval C g y.1 a b y.2 i) (x,q) := by
  classical
  let Q := fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a b y.2) i
  let α := fun y => C.alpha i (Q y)
  let G := fun y : MPt × (ℂ × ℂ) => (g y.1).transpose
  have hGa (j k : Index) : AnalyticAt ℂ (fun y => G y j k) (x,q) :=
    AnalyticAt.comp (g := fun w : MPt => g w k j)
      (f := fun w : MPt × (ℂ × ℂ) => w.1) (x := (x,q)) (hg k j) analyticAt_fst
  have hGn : (G (x,q)).det ≠ 0 := by change (g x).transpose.det ≠ 0; rwa [Matrix.det_transpose]
  have hMem : Q (x,q) ∈ C.U i :=
    (hAtlas.2.1 i (C.Q x a b q).1).2
      (hAtlas.2.2.2.2.1 (C.Q x a b q).1 i hi)
  have hαb (k : Fin 5) : AnalyticAt ℂ
      (fun y : Fin 5 → ℂ => C.alpha i y (Pi.single k 1)) (Q (x,q)) :=
    hOsg (Fin 5 → ℂ) (C.U i) (fun y => C.alpha i y (Pi.single k 1)) (hAtlas.1 i)
      (fun y hy =>
        let app : DifferentiableAt ℂ (fun L : (Fin 5 → ℂ) →L[ℂ] ℂ => L (Pi.single k 1))
            (C.alpha i y) := (ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)).differentiableAt
        app.comp_differentiableWithinAt y (hContact.2.1 i y hy)) _ hMem
  have hαa (k : Fin 5) : AnalyticAt ℂ (fun y => α y (Pi.single k 1)) (x,q) :=
    AnalyticAt.comp (g := fun y => C.alpha i y (Pi.single k 1)) (f := Q)
      (x := (x,q)) (hαb k) hQ
  have hKod (j : Index) : AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) =>
      skyKod C.phi C.alpha C.Q y.1 (Pi.single j 1) a b y.2 i) (x,q) := by
    let U := fun y => fderiv ℂ Q y (Pi.single j 1,0)
    let ev := ContinuousLinearMap.apply ℂ (Fin 5 → ℂ)
      ((Pi.single j (1 : ℂ) : MPt), (0 : ℂ × ℂ))
    have hUa : AnalyticAt ℂ U (x,q) :=
      AnalyticAt.comp (g := fun l => ev l) (f := fderiv ℂ Q) (x := (x,q))
        (ev.analyticAt _) hQ.fderiv
    have hSum : AnalyticAt ℂ
        (fun y => ∑ k : Fin 5, U y k * α y (Pi.single k 1)) (x,q) := by
      apply Finset.analyticAt_fun_sum
      intro k _
      exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt _).comp hUa).fun_mul
        (hαa k)
    refine hSum.congr ?_
    filter_upwards [hQ.eventually_analyticAt] with y hy
    have hIncl : HasFDerivAt (fun x' => (x',y.2))
        (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)) y.1 :=
      (hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)
    have hDer := congrArg (fun f => f (Pi.single j (1 : ℂ)))
      (hy.differentiableAt.hasFDerivAt.comp y.1 hIncl).fderiv
    change fderiv ℂ (fun x' => Q (x',y.2)) y.1 (Pi.single j 1) = U y at hDer
    change (∑ k : Fin 5, U y k * α y (Pi.single k 1)) =
      α y (fderiv ℂ (fun x' => Q (x',y.2)) y.1 (Pi.single j 1))
    rw [hDer]
    have hVec : U y = ∑ k : Fin 5, U y k • Pi.single k 1 := by ext k; simp [Pi.single_apply]
    conv_rhs => rw [hVec]
    simp only [map_sum, map_smul, smul_eq_mul]
  apply analyticAt_pi_iff.mpr
  intro k
  unfold h5VerticalDensityEval Matrix.mulVec dotProduct
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component G hGa hGn k j).fun_mul (hKod j)

private theorem jA_unit_vector {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {j : Y → (Fin 5 → ℂ) × ℂ} {p : Y}
    (e : OpenPartialHomeomorph Y ((Fin 5 → ℂ) × ℂ)) (hp : p ∈ e.source)
    (he : ∀ y, e y = j y) (hj : DifferentiableAt ℂ j p)
    (hd : DifferentiableAt ℂ e.symm (j p)) :
    fderiv ℂ j p (fderiv ℂ e.symm (j p) (0,1)) = (0,1) := by
  have hTarget : j p ∈ e.target := by rw [← he]; exact e.map_source hp
  have hLeft : e.symm (j p) = p := by rw [← he]; exact e.left_inv hp
  have hComp : j ∘ e.symm =ᶠ[𝓝 (j p)] id := by
    filter_upwards [e.open_target.mem_nhds hTarget] with y hy
    show j (e.symm y) = y
    rw [← he]
    exact e.right_inv hy
  have h := fderiv_comp (j p) (show DifferentiableAt ℂ j (e.symm (j p)) by rwa [hLeft]) hd
  rw [hLeft,hComp.fderiv_eq,fderiv_id] at h
  exact (congrArg (fun f => f (0,1)) h).symm

private theorem same_atlas_chart {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hAt : IsHoloAtlas 5 U O φ) {p q : ι × (Fin 5 → ℂ)} {i : ι}
    (hs : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i := by
  have hback : q.2 ∈ O q.1 p.1 := by rw [← hs.2]; exact hAt.2.2.2.2.1 p.1 q.1 hs.1
  have hinv : φ q.1 p.1 q.2 = p.2 := by rw [← hs.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 hs.1
  exact (hAt.2.2.2.2.2.2.1 q.1 p.1 i q.2 hback (by rwa [hinv])).1

private theorem scalar_eq_of_same_vector {v : MPt} (hv : v ≠ 0)
    {c d : ℂ} (h : c • v = d • v) : c = d := by
  apply sub_eq_zero.mp
  have hh : (c-d) • v = 0 := by rw [sub_smul,h,sub_self]
  exact (smul_eq_zero.mp hh).resolve_right hv

private theorem unique_sky_scalar
    (hGlue : T_4_3_sky_glue) (hConst : T_p1p1_section_O00)
    {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField) (x : MPt)
    (hAtlas : IsHoloAtlas 5 C.U C.O C.phi) (hSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    (hNear : ∀ a b q, ∃ i, ∀ᶠ q' in 𝓝 q, AtlasInChart C.O (C.Q x a b q') i)
    (hVn : ∀ a b q i, AtlasInChart C.O (C.Q x a b q) i → h5VerticalDensityEval C g x a b q i ≠ 0)
    (hV : h5IsProjectedDensitySection C g x (h5VerticalDensityEval C g x))
    (S : Bool → Bool → ℂ × ℂ → ι → MPt) (hS : h5IsProjectedDensitySection C g x S) :
    ∃! c : ℂ, ∀ a b q i, AtlasInChart C.O (C.Q x a b q) i →
      S a b q i = c • h5VerticalDensityEval C g x a b q i := by
  classical
  let V := h5VerticalDensityEval C g x
  let r := fun a b q i => if h : ∃ c : ℂ, S a b q i = c • V a b q i then h.choose else 0
  have hr (a b : Bool) (q : ℂ × ℂ) (i : ι) (hi : AtlasInChart C.O (C.Q x a b q) i) :
      S a b q i = r a b q i • V a b q i := by
    unfold r
    rw [dite_eq_left (hS.2 a b q i hi)]
    exact (hS.2 a b q i hi).choose_spec
  have hrLocal : ∀ a b q, ∃ i, (∀ᶠ q' in 𝓝 q, AtlasInChart C.O (C.Q x a b q') i) ∧
      DifferentiableAt ℂ (fun q' => r a b q' i) q := by
    intro a b q
    obtain ⟨i, hi⟩ := hNear a b q
    have hi₀ := hi.self_of_nhds
    have hv := hVn a b q i hi₀
    obtain ⟨k,hk⟩ : ∃ k : Index, V a b q i k ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    have hSd : DifferentiableAt ℂ (fun y : ℂ × ℂ => S a b y i k) q :=
      ((hS.1 k).1 a b i).differentiableAt hi
    have hVd : DifferentiableAt ℂ (fun y : ℂ × ℂ => V a b y i k) q :=
      ((hV.1 k).1 a b i).differentiableAt hi
    have hEq : (fun q' => S a b q' i k / V a b q' i k) =ᶠ[𝓝 q] fun q' => r a b q' i := by
      filter_upwards [hi,hVd.continuousAt.eventually_ne hk] with q' hq' hnon
      rw [hr a b q' i hq', Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hnon]
    have hDiv : DifferentiableAt ℂ (fun y : ℂ × ℂ => S a b y i k / V a b y i k) q := by
      let num : ℂ × ℂ → ℂ := fun y => S a b y i k
      let den : ℂ × ℂ → ℂ := fun y => V a b y i k
      have hInvD : DifferentiableAt ℂ (fun y => (den y)⁻¹) q := hVd.fun_inv hk
      have hMulD : DifferentiableAt ℂ (num * (fun y => (den y)⁻¹)) q := hSd.mul hInvD
      refine hMulD.congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun y => by change num y / den y = num y * (den y)⁻¹; rw [div_eq_mul_inv]
    exact ⟨i,hi,hDiv.congr_of_eventuallyEq hEq.symm⟩
  have hrOverlap : ∀ a b q i j, AtlasInChart C.O (C.Q x a b q) i →
      AtlasInChart C.O (C.Q x a b q) j → r a b q i = r a b q j := by
    intro a b q i j hi hj
    let c := C.c i j (atlasCoord C.phi (C.Q x a b q) i)
    have hSj : S a b q j = c • S a b q i := funext fun k => (hS.1 k).2.1 a b q i j hi hj
    have hVj : V a b q j = c • V a b q i := funext fun k => (hV.1 k).2.1 a b q i j hi hj
    apply scalar_eq_of_same_vector (hVn a b q j hj)
    calc
      r a b q i • V a b q j = c • (r a b q i • V a b q i) := by
        rw [hVj, smul_comm (r a b q i) c]
      _ = S a b q j := by rw [← hr a b q i hi, hSj]
      _ = r a b q j • V a b q j := hr a b q j hj
  obtain ⟨s,hsH,hs⟩ := hGlue ι 5 C.O (C.Q x) ℂ r hrLocal hrOverlap
  have hFlip1 : ∀ b (q : ℂ × ℂ), q.1 ≠ 0 → s false b q = s true b (q.1⁻¹,q.2) := by
    intro b q hn
    obtain ⟨i,hi⟩ := hNear false b q
    have h₁ := hi.self_of_nhds
    have hSame := hSky.1 false b q true b (q.1⁻¹,q.2)
      ⟨Or.inr ⟨Bool.false_ne_true, hn, rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    have h₂ := same_atlas_chart hAtlas hSame h₁
    have hEqS : S false b q i = S true b (q.1⁻¹,q.2) i := by
      funext k
      simpa using (hS.1 k).2.2.1 b q i hn h₁ h₂
    have hEqV : V false b q i = V true b (q.1⁻¹,q.2) i := by
      funext k
      simpa using (hV.1 k).2.2.1 b q i hn h₁ h₂
    rw [hs false b q i h₁,hs true b (q.1⁻¹,q.2) i h₂]
    apply scalar_eq_of_same_vector (hVn true b (q.1⁻¹,q.2) i h₂)
    change r false b q i • V true b (q.1⁻¹,q.2) i =
      r true b (q.1⁻¹,q.2) i • V true b (q.1⁻¹,q.2) i
    calc
      _ = r false b q i • V false b q i := by rw [hEqV]
      _ = S false b q i := (hr false b q i h₁).symm
      _ = S true b (q.1⁻¹,q.2) i := hEqS
      _ = _ := hr true b (q.1⁻¹,q.2) i h₂
  have hFlip2 : ∀ a (q : ℂ × ℂ), q.2 ≠ 0 → s a false q = s a true (q.1,q.2⁻¹) := by
    intro a q hn
    obtain ⟨i,hi⟩ := hNear a false q
    have h₁ := hi.self_of_nhds
    have hSame := hSky.1 a false q a true (q.1,q.2⁻¹)
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true, hn, rfl⟩⟩
    have h₂ := same_atlas_chart hAtlas hSame h₁
    have hEqS : S a false q i = S a true (q.1,q.2⁻¹) i := by
      funext k
      simpa using (hS.1 k).2.2.2 a q i hn h₁ h₂
    have hEqV : V a false q i = V a true (q.1,q.2⁻¹) i := by
      funext k
      simpa using (hV.1 k).2.2.2 a q i hn h₁ h₂
    rw [hs a false q i h₁,hs a true (q.1,q.2⁻¹) i h₂]
    apply scalar_eq_of_same_vector (hVn a true (q.1,q.2⁻¹) i h₂)
    change r a false q i • V a true (q.1,q.2⁻¹) i =
      r a true (q.1,q.2⁻¹) i • V a true (q.1,q.2⁻¹) i
    calc
      _ = r a false q i • V a false q i := by rw [hEqV]
      _ = S a false q i := (hr a false q i h₁).symm
      _ = S a true (q.1,q.2⁻¹) i := hEqS
      _ = _ := hr a true (q.1,q.2⁻¹) i h₂
  obtain ⟨c,hc⟩ := hConst s hsH hFlip1 hFlip2
  have hc' (a b : Bool) (q : ℂ × ℂ) (i : ι) (hi : AtlasInChart C.O (C.Q x a b q) i) :
      S a b q i = c • V a b q i := by rw [hr a b q i hi,← hs a b q i hi,hc]
  refine ⟨c,hc',?_⟩
  intro d hd
  obtain ⟨i,hi⟩ := hNear false false 0
  exact scalar_eq_of_same_vector (hVn false false 0 i hi.self_of_nhds)
    ((hd false false 0 i hi.self_of_nhds).symm.trans (hc' false false 0 i hi.self_of_nhds))

theorem S_h_5_vertical_density_evaluation_v1_v1
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hKod : T_4_3_kodaira_line_section) (hGlue : T_4_3_sky_glue)
    (hConst : T_p1p1_section_O00) (hOsg : T_holo_osgood) :
    T_h_5_vertical_density_evaluation_v1 := by
  classical
  intro ι Λ C g hC hg
  have hInc := hC.1
  have hLift := hC.2.2.2.2.1
  obtain ⟨W,hW,hHol⟩ := hInc.2.2.1
  have hLoc := hBridge.2.1 ι C hInc hLift
  have hK := hKod ι C.U C.O C.phi C.alpha C.c C.Q hInc
  have hgAna : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j k, AnalyticAt ℂ (fun x => g x j k) x :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (hg.1 j k).eventually_analyticAt
  filter_upwards [hLoc,hLift,hInc.2.2.2,hg.2,hK,hW,hgAna] with x hLocx hLx hSky hgx hKx hx hgxA
  intro V
  have hNear (a b : Bool) (q : ℂ × ℂ) : ∃ i, ∀ᶠ q' in 𝓝 q, AtlasInChart C.O (C.Q x a b q') i := by
    obtain ⟨i, hi, _⟩ := hHol a b (x,q) ⟨hx,Set.mem_univ q⟩
    have hIncl : ContinuousAt (fun q' : ℂ × ℂ => (x,q')) q :=
      continuousAt_const.prodMk continuousAt_id
    exact ⟨i,hIncl.tendsto.eventually hi⟩
  have hV (k : Index) : IsSkyLineSection C.O C.phi C.c (C.Q x) 0 0 (fun a b q i => V a b q i k) := by
    have hfun : (fun a b q i => V a b q i k) =
        fun a b q i => skyKod C.phi C.alpha C.Q x (fun j => (g x).transpose⁻¹ k j) a b q i := by
      funext a b q i
      exact verticalEval_basis C g x a b q i k
    rw [hfun]
    exact hKx _
  have hUnit (a b : Bool) (q : ℂ × ℂ) (i : ι) (hi : AtlasInChart C.O (C.Q x a b q) i) :
      let Q := fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a b y.2) i
      let τ := fun y : MPt × (ℂ × ℂ) => C.tau y.1 a b y.2 i
      V a b q i ≠ 0 ∧
      AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) => h5VerticalDensityEval C g y.1 a b y.2 i) (x,q) ∧
      ∃! v : MPt × (ℂ × ℂ), fderiv ℂ Q (x,q) v = 0 ∧
        fderiv ℂ τ (x,q) v = 1 ∧ v.1 = V a b q i ∧
        ∀ w : MPt × (ℂ × ℂ), fderiv ℂ Q (x,q) w = 0 →
          w = (fderiv ℂ τ (x,q) w) • v := by
    intro Q τ
    let j := fun y : MPt × (ℂ × ℂ) => (Q y,τ y)
    obtain ⟨hQ,hτ,e,heSource,he,_,hInvC,_,_,_⟩ := hLocx a b q i hi
    have hQa : AnalyticAt ℂ Q (x,q) := analyticAt_pi_iff.mpr hQ
    have hQd := hQa.differentiableAt
    have hτd := hτ.differentiableAt
    have hJd : DifferentiableAt ℂ j (x,q) := hQd.prodMk hτd
    let v := fderiv ℂ e.symm (j (x,q)) (0,1)
    have hfd := jA_unit_vector e heSource he hJd (hInvC.differentiableAt (by simp))
    rw [(hQd.hasFDerivAt.prodMk hτd.hasFDerivAt).fderiv] at hfd
    have hQ0 : fderiv ℂ Q (x,q) v = 0 := congrArg Prod.fst hfd
    have hτ1 : fderiv ℂ τ (x,q) v = 1 := congrArg Prod.snd hfd
    have hvEq : V a b q i = v.1 := by
      apply eq_verticalEval C g x a b q i hgx.2.1 v.1
      intro w
      have hh := hgx.2.2 a b q i hi v.1 v.2 hQ0 w
      unfold affineVerticalPairing at hh
      rwa [hτ1, one_mul] at hh
    have hvNZ : v.1 ≠ 0 := by
      intro hv0
      have hInit : HasFDerivAt (fun z' : ℂ × ℂ => (x,z'))
          (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) q :=
        (hasFDerivAt_const x q).prodMk (hasFDerivAt_id q)
      have hAngle := congrArg (fun f => f v.2) (hQd.hasFDerivAt.comp q hInit).fderiv
      change fderiv ℂ (fun z' => Q (x,z')) q v.2 = fderiv ℂ Q (x,q) (0,v.2) at hAngle
      have hv2 : v.2 = 0 := by
        apply hSky.2.1.2 a b q i hi
        rw [map_zero,hAngle,← hv0]
        exact hQ0
      have hvz : v = 0 := Prod.ext hv0 hv2
      rw [hvz,map_zero] at hτ1
      exact zero_ne_one hτ1
    have hGenerate (w : MPt × (ℂ × ℂ)) (hw : fderiv ℂ Q (x,q) w = 0) :
        w = (fderiv ℂ τ (x,q) w) • v := by
      let scale := fderiv ℂ τ (x,q) w
      let z := w - scale • v
      have hd : fderiv ℂ Q (x,q) z = 0 := by
        simp [z, map_sub, map_smul, hQ0, hw]
      have ht : fderiv ℂ τ (x,q) z = 0 := by
        simp [z, scale, map_sub, map_smul, hτ1, smul_eq_mul]
      apply sub_eq_zero.mp
      change z = 0
      by_contra hz
      exact (hLx.2.2.2.2 a b q i hi z.1 z.2 hd hz) ht
    refine ⟨by rwa [hvEq], verticalEval_analytic hOsg C g x a b q i hgxA hgx.2.1
      hInc.1 hInc.2.1 hi hQa, v, ⟨hQ0,hτ1,hvEq.symm,hGenerate⟩, ?_⟩
    intro w hw
    rw [hGenerate w hw.1, hw.2.1, one_smul]
  have hSection : h5IsProjectedDensitySection C g x V := ⟨hV,fun _ _ _ _ _ => ⟨1,(one_smul ℂ _).symm⟩⟩
  refine ⟨hUnit,hSection,?_,?_⟩
  · exact unique_sky_scalar hGlue hConst C g x hInc.1 hSky hNear
      (fun a b q i hi => (hUnit a b q i hi).1) hSection
  · intro a b q i _ d G D hG hD
    apply eq_verticalEval C g x a b q i hgx.2.1
    intro w
    rw [← aux_pairing,← hG]
    exact hD w

end ProjectiveTwistorEinsteinGerms.Cards
end
