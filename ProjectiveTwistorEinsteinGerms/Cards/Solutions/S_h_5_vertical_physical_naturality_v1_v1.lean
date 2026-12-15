module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_physical_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_density_evaluation_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Matrix Set Filter
open scoped Topology

private theorem h5_p1_scalar_agrees (A : Bool → ℂ → Prop) (f : Bool → ℂ → ℂ)
    (h : ∀ z, z ≠ 0 → A false z → A true z⁻¹ → f false z = f true z⁻¹)
    {a b : Bool} {z w : ℂ} (ha : A a z) (hb : A b w)
    (he : P1Same a z b w) : f a z = f b w := by
  rcases he with ⟨rfl,rfl⟩ | ⟨hab,hz,rfl⟩
  · rfl
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact h z hz ha hb
  · have h' := h z⁻¹ (inv_ne_zero hz) hb
    rw [inv_inv] at h'
    exact (h' ha).symm
  · exact (hab rfl).elim

private theorem h5_tau_same_angles (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    {κ : Type} (D : CalibratedAffineTuple κ) (x : MPt) (j : κ)
    (hAt : IsHoloAtlas 5 D.U D.O D.phi) (hSky : IsSkyAt D.O D.phi D.alpha D.c D.Q x)
    (hTau : (∀ (b : Bool) (z : ℂ × ℂ) (i : κ), z.1 ≠ 0 →
      AtlasInChart D.O (D.Q x false b z) i →
      AtlasInChart D.O (D.Q x true b (z.1⁻¹,z.2)) i →
      D.tau x false b z i = D.tau x true b (z.1⁻¹,z.2) i) ∧
      (∀ (a : Bool) (z : ℂ × ℂ) (i : κ), z.2 ≠ 0 →
        AtlasInChart D.O (D.Q x a false z) i →
        AtlasInChart D.O (D.Q x a true (z.1,z.2⁻¹)) i →
        D.tau x a false z i = D.tau x a true (z.1,z.2⁻¹) i))
    {a b a' b' : Bool} {z w : ℂ × ℂ}
    (he : AtlasSame D.O D.phi (D.Q x a b z) (D.Q x a' b' w))
    (hz : AtlasInChart D.O (D.Q x a b z) j)
    (hw : AtlasInChart D.O (D.Q x a' b' w) j) :
    D.tau x a b z j = D.tau x a' b' w j := by
  have hp := hSky.2.1.1 a b z a' b' w he
  have hi := hSky.1 a b z a' b (w.1,z.2) ⟨hp.1,Or.inl ⟨rfl,rfl⟩⟩
  have hj : AtlasInChart D.O (D.Q x a' b (w.1,z.2)) j :=
    (hTrans hAt (hSymm hAt hi) (show AtlasSame D.O D.phi (D.Q x a b z)
      (j,atlasCoord D.phi (D.Q x a b z) j) from ⟨hz,rfl⟩)).1
  calc
    D.tau x a b z j = D.tau x a' b (w.1,z.2) j :=
      h5_p1_scalar_agrees (fun e t => AtlasInChart D.O (D.Q x e b (t,z.2)) j)
        (fun e t => D.tau x e b (t,z.2) j)
        (fun t ht h1 h2 => hTau.1 b (t,z.2) j ht h1 h2) hz hj hp.1
    _ = D.tau x a' b' w j :=
      h5_p1_scalar_agrees (fun e t => AtlasInChart D.O (D.Q x a' e (w.1,t)) j)
        (fun e t => D.tau x a' e (w.1,t) j)
        (fun t ht h1 h2 => hTau.2 a' (w.1,t) j ht h1 h2) hj hw hp.2

private lemma pairing_single (g : Matrix Index Index ℂ) (v : MPt) (k : Index) :
    metricPair g v (Pi.single k 1) = (g.transpose *ᵥ v) k := by
  classical
  simp [metricPair, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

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


private lemma shift_base_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : MPt × (ℂ × ℂ) → F) (x₀ x : MPt) (q : ℂ × ℂ) :
    fderiv ℂ (fun p : MPt × (ℂ × ℂ) => P (p.1 + x₀,p.2)) (x,q) =
      fderiv ℂ P (x + x₀,q) := by
  have h : (fun p : MPt × (ℂ × ℂ) => P (p.1 + x₀,p.2)) =
      fun p => P (p + (x₀,0)) := by
    funext p
    change P (p.1+x₀,p.2) = P (p.1+x₀,p.2+0)
    rw [add_zero]
  have hD : fderiv ℂ (fun p : MPt × (ℂ × ℂ) => P (p+(x₀,0))) (x,q) =
      fderiv ℂ P ((x,q)+(x₀,0)) := fderiv_comp_add_right _
  rw [h,hD]
  change fderiv ℂ P (x+x₀,q+0) = _
  rw [add_zero]

private lemma shifted_eval {κ : Type} (D : CalibratedAffineTuple κ) (g : MetricField)
    (x₀ x : MPt) (A B : Bool) (q : ℂ × ℂ) (j : κ) :
    h5VerticalDensityEval (calibratedAffineBasePullback (fun y => y + x₀) D)
        (fun y => g (y + x₀)) x A B q j =
      h5VerticalDensityEval D g (x+x₀) A B q j := by
  unfold h5VerticalDensityEval
  apply congrArg (fun v => (g (x+x₀)).transpose⁻¹ *ᵥ v)
  funext k
  unfold skyKod
  change D.alpha j (atlasCoord D.phi (D.Q (x+x₀) A B q) j)
      (fderiv ℂ (fun y : MPt => atlasCoord D.phi (D.Q (y+x₀) A B q) j) x (Pi.single k 1)) =
    D.alpha j (atlasCoord D.phi (D.Q (x+x₀) A B q) j)
      (fderiv ℂ (fun y : MPt => atlasCoord D.phi (D.Q y A B q) j) (x+x₀) (Pi.single k 1))
  have hD : fderiv ℂ (fun y : MPt => atlasCoord D.phi (D.Q (y+x₀) A B q) j) x =
      fderiv ℂ (fun y : MPt => atlasCoord D.phi (D.Q y A B q) j) (x+x₀) :=
    @fderiv_comp_add_right ℂ _ MPt _ _ (Fin 5 → ℂ) _ _
      (fun y => atlasCoord D.phi (D.Q y A B q) j) x x₀
  rw [hD]

private lemma normalized_target
    (hLocal : T_5_7_d78_metric_ricci_bridge_v1)
    {κ : Type} (D : CalibratedAffineTuple κ) (g : MetricField)
    (hSky : IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q)
    (hLift : IsCalibratedAffineSkyLift D.O D.phi D.c D.Q D.a D.tau)
    (hRec : CalibratedAffineRecovers D g) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (A B : Bool) (Q : ℂ × ℂ) (j : κ),
      AtlasInChart D.O (D.Q x A B Q) j →
      let P := h5IncidencePoint D A B j
      let τ := h5IncidenceClock D A B j
      DifferentiableAt ℂ P (x,Q) ∧ DifferentiableAt ℂ τ (x,Q) ∧
      ∃ v : MPt × (ℂ × ℂ),
        fderiv ℂ P (x,Q) v = 0 ∧ fderiv ℂ τ (x,Q) v = 1 ∧
        v.1 = h5VerticalDensityEval D g x A B Q j ∧
        ∀ w, fderiv ℂ P (x,Q) w = 0 → w = (fderiv ℂ τ (x,Q) w) • v := by
  filter_upwards [hLocal.2.1 κ D hSky hLift, hLift, hRec.2] with x hLoc hLx hgx
  intro A B Q j hj P τ
  let J := fun p => (P p,τ p)
  obtain ⟨hP,hτ,e,heIn,he,_,hInv,_,_,_⟩ := hLoc A B Q j hj
  have hPd : DifferentiableAt ℂ P (x,Q) := (analyticAt_pi_iff.mpr hP).differentiableAt
  have hτd : DifferentiableAt ℂ τ (x,Q) := hτ.differentiableAt
  let v := fderiv ℂ e.symm (J (x,Q)) (0,1)
  have hv : fderiv ℂ (fun p => (P p,τ p)) (x,Q) v = (0,1) :=
    jA_unit_vector e heIn he (hPd.prodMk hτd) (hInv.differentiableAt (by simp))
  rw [(hPd.hasFDerivAt.prodMk hτd.hasFDerivAt).fderiv] at hv
  have hP0 : fderiv ℂ P (x,Q) v = 0 := congrArg Prod.fst hv
  have hτ1 : fderiv ℂ τ (x,Q) v = 1 := congrArg Prod.snd hv
  have hEval : h5VerticalDensityEval D g x A B Q j = v.1 := by
    apply eq_verticalEval D g x A B Q j hgx.2.1 v.1
    intro w
    have hh := hgx.2.2 A B Q j hj v.1 v.2 hP0 w
    unfold affineVerticalPairing at hh
    change metricPair (g x) v.1 w = fderiv ℂ τ (x,Q) v * _ at hh
    rwa [hτ1, one_mul] at hh
  refine ⟨hPd,hτd,v,hP0,hτ1,hEval.symm,?_⟩
  intro w hw
  let scale := fderiv ℂ τ (x,Q) w
  let z := w - scale • v
  have hdz : fderiv ℂ P (x,Q) z = 0 := by simp [z,hw,hP0]
  have htz : fderiv ℂ τ (x,Q) z = 0 := by simp [z,scale,hτ1,smul_eq_mul]
  apply sub_eq_zero.mp
  change z = 0
  by_contra hn
  exact (hLx.2.2.2.2 A B Q j hj z.1 z.2 hdz hn) htz

private lemma coordinate_fderivs
    {P P' : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)} {τ τ' : MPt × (ℂ × ℂ) → ℂ}
    {Ψ : MPt × (ℂ × ℂ) → MPt × (ℂ × ℂ)} {f : (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {c a : (Fin 5 → ℂ) → ℂ} {p : MPt × (ℂ × ℂ)}
    (hP : DifferentiableAt ℂ P p) (hτ : DifferentiableAt ℂ τ p)
    (hP' : DifferentiableAt ℂ P' (Ψ p)) (hτ' : DifferentiableAt ℂ τ' (Ψ p))
    (hΨ : DifferentiableAt ℂ Ψ p) (hf : DifferentiableAt ℂ f (P p))
    (hc : DifferentiableAt ℂ c (P p)) (ha : DifferentiableAt ℂ a (P p)) (hcn : c (P p) ≠ 0)
    (hPoint : P' ∘ Ψ =ᶠ[𝓝 p] f ∘ P)
    (hClock : τ' ∘ Ψ =ᶠ[𝓝 p] fun z => (c (P z))⁻¹ * τ z + a (P z))
    (v : MPt × (ℂ × ℂ)) (hv : fderiv ℂ P p v = 0) (hτv : fderiv ℂ τ p v = 1) :
    fderiv ℂ P' (Ψ p) (fderiv ℂ Ψ p v) = 0 ∧
      fderiv ℂ τ' (Ψ p) (fderiv ℂ Ψ p v) = (c (P p))⁻¹ := by
  constructor
  · have h := congrArg (fun L => L v)
      ((fderiv_comp p hP' hΨ).symm.trans (hPoint.fderiv_eq.trans (fderiv_comp p hf hP)))
    simpa only [ContinuousLinearMap.comp_apply,hv,map_zero] using h
  · have hci := hc.fun_inv hcn
    have hcP := hci.hasFDerivAt.comp p hP.hasFDerivAt
    have haP := ha.hasFDerivAt.comp p hP.hasFDerivAt
    have hca := (hcP.mul hτ.hasFDerivAt).add haP
    have h := congrArg (fun L => L v)
      ((fderiv_comp p hτ' hΨ).symm.trans (hClock.fderiv_eq.trans hca.fderiv))
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hv,hτv,map_zero,mul_one,mul_zero,add_zero,
      zero_add] using h

private lemma shift_base_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : MPt × (ℂ × ℂ) → F) (x₀ x : MPt) (q : ℂ × ℂ)
    (hP : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => P (p.1 + x₀,p.2)) (x-x₀,q)) :
    DifferentiableAt ℂ P (x,q) := by
  let S := fun p : MPt × (ℂ × ℂ) => (p.1 - x₀,p.2)
  have hSd : DifferentiableAt ℂ S (x,q) :=
    (differentiableAt_fst.sub_const _).prodMk differentiableAt_snd
  have h := hP.comp (x,q) hSd
  have hEq : ((fun p : MPt × (ℂ × ℂ) => P (p.1 + x₀,p.2)) ∘ S) = P := by
    funext p
    simp [Function.comp_apply,S]
  rwa [hEq] at h

private theorem actual_lift
    (hSym : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hChart : T_4_2_ray_atlas_chart) (hAngle : T_4_3_incidence_angular_lift)
    (hLocal : T_5_7_d78_metric_ricci_bridge_v1) (hEval : T_h_5_vertical_density_evaluation_v1)
    {ι κ : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (gS gT : MetricField) (h : CalibratedAffineHom ι κ)
    (hC : IsCalibratedAffineObject Λ C) (hgS : CalibratedAffineRecovers C gS)
    (hD : h5CalibratedTargetAt D gT (h.base 0))
    (hBase : AnalyticAt ℂ h.base 0)
    (hVsrc : ∀ i, IsOpen (h.Vsrc i))
    (hMaps : IsAtlasMapOn C.O C.phi D.O D.phi h.Vsrc h.f)
    (hDiff : ∀ (i : ι) (j : κ),
      DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart D.O (h.f (i,y)) j} ∧
      DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart D.O (h.f (i,y)) j})
    (hUnit : ∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ h.Vsrc i → AtlasInChart D.O (h.f (i,y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w, D.alpha j (atlasCoord D.phi (h.f (i,y)) j)
        (fderiv ℂ (fun z => atlasCoord D.phi (h.f (i,z)) j) y w) =
        h.unit i j y * C.alpha i y w)
    (hSky : ∀ᶠ x in 𝓝 (0 : MPt),
      ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ (a b : Bool) (q : ℂ × ℂ),
        let A := (r₁ a q.1).1
        let B := (r₂ b q.2).1
        let Q := ((r₁ a q.1).2,(r₂ b q.2).2)
        AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (C.Q x a b q) (D.Q (h.base x) A B Q) ∧
        ∀ (i : ι) (j : κ), AtlasInChart C.O (C.Q x a b q) i →
          let y := atlasCoord C.phi (C.Q x a b q) i
          y ∈ h.Vsrc i → AtlasInChart D.O (h.f (i,y)) j →
          AtlasInChart D.O (D.Q (h.base x) A B Q) j →
          D.tau (h.base x) A B Q j = (h.unit i j y)⁻¹ * C.tau x a b q i + h.shift i j y) :
    HasH5VerticalPhysicalNaturality C D gS gT h := by
  let x₀ := h.base 0
  let E := calibratedAffineBasePullback (fun x => x + x₀) D
  let gE := fun x => gT (x+x₀)
  obtain ⟨hEs,hEl,hEg⟩ : IsSkyIncidence E.U E.O E.phi E.alpha E.c E.Q ∧
      IsCalibratedAffineSkyLift E.O E.phi E.c E.Q E.a E.tau ∧ CalibratedAffineRecovers E gE := hD
  let B₀ := fun x => h.base x - x₀
  have hBa : AnalyticAt ℂ B₀ 0 := hBase.sub analyticAt_const
  have hB₀ : B₀ 0 = 0 := sub_self _
  have hB₀T : Tendsto B₀ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hB₀] using hBa.continuousAt.tendsto
  have hSkyC := hC.1
  have hLiftC := hC.2.2.2.2.1
  have hAtC := hSkyC.1
  have hAtD := hEs.1
  obtain ⟨W,hW,hWcharts⟩ := hSkyC.2.2.1
  have hW0 : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W := hW
  have hW' : ∀ᶠ x in 𝓝 (0 : MPt), W ∈ 𝓝 x := hW0.eventually_nhds
  have hAngular := hAngle κ E.U E.O E.phi E.alpha E.c E.Q hEs
  have hFrames := normalized_target hLocal E gE hEs hEl hEg
  have hFrameS := hEval Λ C gS hC hgS
  have hLiftS := hLocal.2.1 ι C hSkyC hLiftC
  filter_upwards [hW', hBase.eventually_analyticAt, hSky.eventually_nhds,
    hB₀T.eventually hAngular, hB₀T.eventually hFrames, hFrameS, hLiftS,
    hB₀T.eventually (hEs.2.2.2.and hEl).eventually_nhds]
    with x hxW hxBase hxSky hxAng hxFrames hxFrameS hxLiftS hxE
  intro a b q i hi P τ y f hy A B Q j hj hFj P' τ' u V V'
  let p := (x,q)
  let xt := B₀ x
  let Y := f y j
  let t := (xt,Q)
  have hxt : xt+x₀ = h.base x := sub_add_cancel _ _
  have hInE : AtlasInChart E.O (E.Q xt A B Q) j := by
    change AtlasInChart D.O (D.Q (xt+x₀) A B Q) j
    rw [hxt]; exact hj.1
  have hLabel : atlasCoord E.phi (E.Q xt A B Q) j = Y := by
    change atlasCoord D.phi (D.Q (xt+x₀) A B Q) j = Y
    rw [hxt]
    exact hj.2
  have hSourceHol : IsAtlasHolAt C.O C.phi (fun z : MPt × (ℂ × ℂ) => C.Q z.1 a b z.2) p i := by
    obtain ⟨j₀,hj₀⟩ := hWcharts a b p ⟨mem_of_mem_nhds hxW,mem_univ _⟩
    exact (hChart (MPt × (ℂ × ℂ)) ι 5 C.U C.O C.phi _ p i j₀ hAtC hj₀ hi).1
  have hPd : DifferentiableAt ℂ P p := hSourceHol.2
  have hτd : DifferentiableAt ℂ τ p := (hxLiftS a b q i hi).2.1.differentiableAt
  have hZ : IsAtlasHolAt D.O D.phi (fun z : Fin 5 → ℂ => h.f (i,z)) y j := by
    obtain ⟨j₀,hj₀⟩ := hMaps.2 (i,y) hy
    exact (hChart (Fin 5 → ℂ) κ 5 D.U D.O D.phi _ y j j₀ hAtD hj₀ hFj).1
  have hf : DifferentiableAt ℂ (fun z => f z j) y := hZ.2
  have hyNear : ∀ᶠ z in 𝓝 y, z ∈ h.Vsrc i ∧ AtlasInChart D.O (h.f (i,z)) j :=
    (show ∀ᶠ z in 𝓝 y, z ∈ h.Vsrc i from (hVsrc i).mem_nhds hy).and hZ.1
  have hc : DifferentiableAt ℂ (h.unit i j) y := (hDiff i j).1.differentiableAt hyNear
  have ha : DifferentiableAt ℂ (h.shift i j) y := (hDiff i j).2.differentiableAt hyNear
  obtain ⟨L,hL,hLd,hMatch⟩ := hxAng A B Q j hInE
  rw [hLabel] at hL hLd hMatch
  let bmap := fun z : MPt × (ℂ × ℂ) => h.base z.1
  let G := fun z : MPt × (ℂ × ℂ) => (B₀ z.1,f (P z) j)
  let η := fun z => L (G z)
  let Ψ := fun z : MPt × (ℂ × ℂ) => (h.base z.1,η z)
  have hG : G p = (xt,Y) := rfl
  have hbmap : DifferentiableAt ℂ bmap p :=
    hxBase.differentiableAt.comp p differentiableAt_fst
  have hBd : DifferentiableAt ℂ (fun z : MPt × (ℂ × ℂ) => B₀ z.1) p :=
    hbmap.sub_const _
  have hfP : DifferentiableAt ℂ (fun z => f (P z) j) p :=
    DifferentiableAt.comp (f := P) (g := fun z => f z j) p hf hPd
  have hGd : DifferentiableAt ℂ G p := hBd.prodMk hfP
  have hηd : DifferentiableAt ℂ η p := (show DifferentiableAt ℂ L (G p) by rwa [hG]).comp p hGd
  have hΨd : DifferentiableAt ℂ Ψ p := hbmap.prodMk hηd
  have hη : η p = Q := by rw [show η p = L (G p) from rfl,hG,hL]
  have hΨ : Ψ p = (h.base x,Q) := Prod.ext rfl hη
  have hParents : ∀ᶠ z : MPt × (ℂ × ℂ) in 𝓝 p,
      AtlasInChart C.O (C.Q z.1 a b z.2) i ∧ P z ∈ h.Vsrc i ∧
        AtlasInChart D.O (h.f (i,P z)) j :=
    hSourceHol.1.and (hPd.continuousAt.tendsto.eventually hyNear)
  have hRep : ∀ᶠ z : MPt × (ℂ × ℂ) in 𝓝 p,
      ∃ (a' b' : Bool) (w : ℂ × ℂ),
        AtlasSame D.O D.phi (D.Q (h.base z.1) a' b' w) (j,f (P z) j) ∧
        D.tau (h.base z.1) a' b' w j =
          (h.unit i j (P z))⁻¹ * τ z + h.shift i j (P z) := by
    have hFst : Tendsto Prod.fst (𝓝 p) (𝓝 x) := continuous_fst.continuousAt.tendsto
    filter_upwards [hParents,hFst.eventually hxSky] with z hpar hsky
    obtain ⟨r₁,r₂,hr⟩ := hsky
    let a' := (r₁ a z.2.1).1
    let b' := (r₂ b z.2.2).1
    let w := ((r₁ a z.2.1).2,(r₂ b z.2.2).2)
    obtain ⟨k,hk,hkV,hImg⟩ := (hr a b z.2).1
    have hStandard : AtlasSame C.O C.phi (C.Q z.1 a b z.2) (i,P z) := ⟨hpar.1,rfl⟩
    have hToK := hTrans hAtC (hSym hAtC hStandard) hk
    have hToImg := hTrans hAtD (hMaps.1 (i,P z) k hpar.2.1 hkV hToK) hImg
    have hRep := hTrans hAtD (hSym hAtD hToImg)
      (show AtlasSame D.O D.phi (h.f (i,P z)) (j,f (P z) j) from ⟨hpar.2.2,rfl⟩)
    exact ⟨a',b',w,hRep,(hr a b z.2).2 i j hpar.1 hpar.2.1 hpar.2.2 hRep.1⟩
  have hActual : ∀ᶠ z : MPt × (ℂ × ℂ) in 𝓝 p,
      AtlasSame D.O D.phi (D.Q (h.base z.1) A B (η z)) (j,f (P z) j) ∧
      τ' (Ψ z) = (h.unit i j (P z))⁻¹ * τ z + h.shift i j (P z) := by
    have hGmatch := hGd.continuousAt.tendsto.eventually (hG.symm ▸ hMatch)
    have hBpair : Tendsto (fun z : MPt × (ℂ × ℂ) => B₀ z.1) (𝓝 p) (𝓝 xt) :=
      hBd.continuousAt.tendsto
    filter_upwards [hRep,hGmatch,hBpair.eventually hxE] with z hz hM hLocx
    obtain ⟨a',b',w,hw,hτw⟩ := hz
    have hM' := hM ⟨a',b',w,by simpa only [G,E,calibratedAffineBasePullback,B₀,sub_add_cancel] using hw⟩
    have hA : AtlasSame D.O D.phi (D.Q (h.base z.1) A B (η z)) (j,f (P z) j) := by
      simpa only [G,E,η,calibratedAffineBasePullback,B₀,sub_add_cancel] using hM'
    have hSame := hTrans hAtD hA (hSym hAtD hw)
    obtain ⟨hSkyE,hτE⟩ := hLocx
    have hxEq : B₀ z.1 + x₀ = h.base z.1 := sub_add_cancel _ _
    have hSameE : AtlasSame E.O E.phi (E.Q (B₀ z.1) A B (η z)) (E.Q (B₀ z.1) a' b' w) := by
      change AtlasSame D.O D.phi (D.Q (B₀ z.1+x₀) A B (η z)) (D.Q (B₀ z.1+x₀) a' b' w)
      rwa [hxEq]
    have hτEq := h5_tau_same_angles hSym hTrans E (B₀ z.1) j hAtD hSkyE
      ⟨hτE.2.1,hτE.2.2.1⟩ hSameE
      (show AtlasInChart E.O (E.Q (B₀ z.1) A B (η z)) j from by
        change AtlasInChart D.O (D.Q (B₀ z.1+x₀) A B (η z)) j
        rw [hxEq]; exact hA.1)
      (show AtlasInChart E.O (E.Q (B₀ z.1) a' b' w) j from by
        change AtlasInChart D.O (D.Q (B₀ z.1+x₀) a' b' w) j
        rw [hxEq]; exact hw.1)
    change D.tau (B₀ z.1+x₀) A B (η z) j = D.tau (B₀ z.1+x₀) a' b' w j at hτEq
    rw [hxEq] at hτEq
    exact ⟨hA,hτEq.trans hτw⟩
  obtain ⟨_,_,v,hv,_⟩ := hxFrameS.1 a b q i hi
  obtain ⟨hPE,hτE,v',hv'Q,hv'τ,hv'P,hv'Gen⟩ := hxFrames A B Q j hInE
  have hMoveP := shift_base_fderiv P' x₀ xt Q
  have hMoveτ := shift_base_fderiv τ' x₀ xt Q
  rw [hxt] at hMoveP hMoveτ
  have hDiffP' : DifferentiableAt ℂ P' (h.base x,Q) :=
    shift_base_diff P' x₀ (h.base x) Q hPE
  have hDiffτ' : DifferentiableAt ℂ τ' (h.base x,Q) :=
    shift_base_diff τ' x₀ (h.base x) Q hτE
  have hv'Q' : fderiv ℂ P' (h.base x,Q) v' = 0 := by rw [← hMoveP]; exact hv'Q
  have hv'τ' : fderiv ℂ τ' (h.base x,Q) v' = 1 := by rw [← hMoveτ]; exact hv'τ
  have hv'P' : v'.1 = V' := by
    rw [hv'P,shifted_eval D gT x₀ xt A B Q j,hxt]
  have hDiffPa : DifferentiableAt ℂ P' (Ψ p) := by rwa [hΨ]
  have hDiffτa : DifferentiableAt ℂ τ' (Ψ p) := by rwa [hΨ]
  have hd := coordinate_fderivs hPd hτd hDiffPa hDiffτa hΨd hf hc ha
    (hUnit i y j hy hFj).1 (hActual.mono fun _ hz => hz.1.2)
    (hActual.mono fun _ hz => hz.2) v hv.1 hv.2.1
  rw [hΨ] at hd
  have hPush := hv'Gen (fderiv ℂ Ψ p v)
    (by change fderiv ℂ (fun z : MPt × (ℂ × ℂ) => P' (z.1+x₀,z.2)) (xt,Q) _ = 0
        rw [hMoveP]; exact hd.1)
  change fderiv ℂ Ψ p v =
    fderiv ℂ (fun z : MPt × (ℂ × ℂ) => τ' (z.1+x₀,z.2)) (xt,Q) (fderiv ℂ Ψ p v) • v' at hPush
  rw [hMoveτ,hd.2] at hPush
  have hBasePush : fderiv ℂ h.base x V = u⁻¹ • V' := by
    have hproj := congrArg Prod.fst hPush
    have hProd := (hbmap.hasFDerivAt.prodMk hηd.hasFDerivAt).fderiv
    rw [hProd] at hproj
    change fderiv ℂ bmap p v = u⁻¹ • v'.1 at hproj
    have hFirst := fderiv_comp p hxBase.differentiableAt
      (show DifferentiableAt ℂ (@Prod.fst MPt (ℂ × ℂ)) p from differentiableAt_fst)
    change fderiv ℂ bmap p = _ at hFirst
    rw [hFirst,fderiv_fst] at hproj
    change fderiv ℂ h.base x v.1 = u⁻¹ • v'.1 at hproj
    rwa [hv.2.2.1,hv'P'] at hproj
  exact ⟨(hUnit i y j hy hFj).1,η,v,v',hη,hΨd,hActual,hv.1,hv.2.1,hv.2.2.1,
    hv'Q',hv'τ',hv'P',hPush,hBasePush,(hUnit i y j hy hFj).2⟩

theorem S_h_5_vertical_physical_naturality_v1_v1
    (hSym : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hChart : T_4_2_ray_atlas_chart) (hAngle : T_4_3_incidence_angular_lift)
    (hLocal : T_5_7_d78_metric_ricci_bridge_v1) (hEval : T_h_5_vertical_density_evaluation_v1) :
    T_h_5_vertical_physical_naturality_v1 := by
  constructor
  · intro ι κ Λ C D gS gT h hC hD hgS hgT hCmp
    obtain ⟨hBase,hB0,_,hN,_,hMaps,_,_,_,hDiff,hU,_,hSky⟩ := hCmp
    have hTarget : h5CalibratedTargetAt D gT (h.base 0) := by
      rw [hB0]
      simpa only [h5CalibratedTargetAt,calibratedAffineBasePullback,add_zero] using
        And.intro hD.1 (And.intro hD.2.2.2.2.1 hgT)
    exact actual_lift hSym hTrans hChart hAngle hLocal hEval Λ C D gS gT h hC hgS hTarget
      hBase (fun i => (hN.1 i).1) hMaps hDiff hU hSky
  · intro ι κ Λ C D gS gT h rho E phi psi A hC hgS hD hCmp
    obtain ⟨hBase,_,_,_,hN,_,hMaps,_,_,_,hDiff,hU,_,hSky⟩ := hCmp
    exact actual_lift hSym hTrans hChart hAngle hLocal hEval Λ C D gS gT h hC hgS hD
      hBase (fun i => (hN.1 i).1) hMaps hDiff hU hSky

end ProjectiveTwistorEinsteinGerms.Cards
end
