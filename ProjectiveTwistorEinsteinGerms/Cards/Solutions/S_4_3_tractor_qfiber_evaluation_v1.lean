module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_qfiber_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_split_connection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_curve_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_frame_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

private theorem trConn_germ {g h : MetricField} {x : Point} (he : g =ᶠ[𝓝 x] h)
    (Λ : ℂ) (v : Point) (u : Fin 6 → ℂ) : trConn Λ g x v u = trConn Λ h x v u := by
  have hfirst : metricFirst g x = metricFirst h x := by
    funext i j k
    have ht : Tendsto (shift x i) (𝓝 (0 : ℂ)) (𝓝 x) := by
      simpa only [CoordinateFields.shift_zero] using
        ((CoordinateFields.continuous_shift x i).continuousAt (x := (0 : ℂ))).tendsto
    have hentry : (fun y => g y j k) =ᶠ[𝓝 x] fun y => h y j k :=
      he.mono fun y hy => congrFun (congrFun hy j) k
    exact (hentry.comp_tendsto ht).deriv_eq
  have hLC : connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x =
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x := by
    funext b c m
    unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hfirst, he.self_of_nhds]
  unfold trConn christoffelAction
  rw [hLC, he.self_of_nhds]

private theorem mulVec_by_columns (M : Matrix (Fin 6) (Fin 6) ℂ) (u : Fin 6 → ℂ) :
    M.mulVec u = ∑ j, u j • M.mulVec (Pi.single j 1) := by
  funext l
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem S_4_3_tractor_qfiber_evaluation_v1
    (hConn : T_4_3_tractor_split_connection) (hFiber : T_4_3_fiber_curve_transport)
    (hVel : T_4_3_fiber_frame_velocity) (hLin : T_4_2_tractor_linear) :
    T_4_3_tractor_qfiber_evaluation := by
  intro Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame hNormal g hg
  let J := rayTractorSplit Λ A ιI ξ
  have hC :=
    hConn Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame hNormal
  have hF :=
    hFiber Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame
  have hCG : ∀ᶠ x in 𝓝 (0 : MPt), ∀ u : Fin 6 → ℂ,
      DifferentiableAt ℂ (fun y => (J y).mulVec u) x ∧
        ∀ v : MPt, fderiv ℂ (fun y => (J y).mulVec u) x v +
          (Matrix.of fun l k => A x l k v).mulVec ((J x).mulVec u) =
          (J x).mulVec (trConn Λ g x v u) := by
    filter_upwards [hC, hg.eventually_nhds] with x hc hgx
    intro u
    refine ⟨(hc u).1, ?_⟩
    intro v
    rw [trConn_germ hgx]
    exact (hc u).2 v
  obtain ⟨W,hW,hWo,hW₀⟩ := eventually_nhds_iff.mp (hCG.and hF)
  refine ⟨W,hWo.mem_nhds hW₀,?_⟩
  intro γ P R K Tm hγ hP x k hx hk D hDo hDc hD₀ a b i y z hz
  let f := γ x k
  let M := fun t => Matrix.of fun l j => E (f t) j a b (z t) i l
  let N := fun t => M t * J (f t)
  have hflowOpen : IsOpen (flowDom R K Tm) := by
    unfold flowDom
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hflowDiff (t : ℂ) (ht : t ∈ D) : DifferentiableAt ℂ f t := by
    have hmem : ((x,k,t) : Point × Point × ℂ) ∈ flowDom R K Tm := ⟨hx,hk,(hz t ht).1⟩
    have h := (hγ.1 _ hmem).differentiableAt (hflowOpen.mem_nhds hmem)
    have harg : DifferentiableAt ℂ (fun s : ℂ => (x,k,s)) t :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
    exact DifferentiableAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (x,k,s)) t h harg
  have hM (t : ℂ) (u : Fin 6 → ℂ) :
      (M t).mulVec u = ∑ j, u j • E (f t) j a b (z t) i := by
    rw [mulVec_by_columns (M t) u]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun q => u j • q) (Matrix.mulVec_single_one (M t) j)
  have hNc (t : ℂ) (ht : t ∈ D) (j : Fin 6) :
      HasDerivAt (fun s => (N s).mulVec (Pi.single j 1))
        ((N t).mulVec (trConn Λ g (f t) (deriv f t) (Pi.single j 1))) t := by
    obtain ⟨_,hwt,hzd,hi⟩ := hz t ht
    obtain ⟨hCt,hFt⟩ := hW (f t) hwt
    have htq : ∀ᶠ r in 𝓝 t,
        atlasCoord φ (Q (f r) a b (z r)) i = atlasCoord φ (Q (f t) a b (z t)) i := by
      filter_upwards [show ∀ᶠ r in 𝓝 t, r ∈ D from hDo.mem_nhds ht] with r hr
      have hR : atlasCoord φ (Q (f r) a b (z r)) i = y := (hz r hr).2.2.2.2
      exact hR.trans hi.2.symm
    obtain ⟨_, hEv, _⟩ := hFt a b i f z t (deriv f t) (deriv z t) rfl hi.1
      (hflowDiff t ht).hasDerivAt hzd.hasDerivAt htq
    obtain ⟨hj,hdj⟩ := hCt (Pi.single j 1)
    have hd := hj.hasFDerivAt.comp_hasDerivAt t (hflowDiff t ht).hasDerivAt
    have h := hVel (fun j s => E (f s) j a b (z s) i)
      (fun s => (J (f s)).mulVec (Pi.single j 1)) (fun l j => A (f t) l j (deriv f t))
      _ t hd hEv
    have hvalue :
        (fun l => fderiv ℂ (fun y => (J y).mulVec (Pi.single j 1)) (f t) (deriv f t) l +
          ∑ k, A (f t) l k (deriv f t) * ((J (f t)).mulVec (Pi.single j 1)) k) =
          (J (f t)).mulVec (trConn Λ g (f t) (deriv f t) (Pi.single j 1)) :=
      hdj (deriv f t)
    change HasDerivAt (fun s => (M s * J (f s)).mulVec (Pi.single j 1))
      ((M t * J (f t)).mulVec (trConn Λ g (f t) (deriv f t) (Pi.single j 1))) t
    simp_rw [← Matrix.mulVec_mulVec, hM]
    rw [← hvalue]
    exact h
  have hP₀ := (hP.2 x k hx hk).1
  have hf₀ : f 0 = x := (hγ.2 x k hx hk).1
  intro _ _ t ht
  change N t * P x k t = M 0 * J x
  apply Matrix.ext
  intro l j
  let u : Fin 6 → ℂ := Pi.single j 1
  let s := fun t => (P x k t).mulVec u
  let bmap := fun r => (N r).mulVec (s r)
  have hz' (r : ℂ) (hr : r ∈ D) : HasDerivAt bmap 0 r := by
    let B := fun l j => trConn Λ g (f r) (deriv f r) (Pi.single j 1) l
    have hs : HasDerivAt s (-trConn Λ g (f r) (deriv f r) (s r)) r :=
      (hP.2 x k hx hk).2 r (hz r hr).1 u
    have hB (j : Fin 6) :
        (N r).mulVec (trConn Λ g (f r) (deriv f r) (Pi.single j 1)) =
          ∑ l, B l j • (N r).mulVec (Pi.single l 1) := by
      exact mulVec_by_columns _ _
    have hE : ∀ j, HasDerivAt (fun w => (N w).mulVec (Pi.single j 1))
        (∑ l, B l j • (N r).mulVec (Pi.single l 1)) r := by
      intro j
      rw [← hB]
      exact hNc r hr j
    have hc (l : Fin 6) : (-trConn Λ g (f r) (deriv f r) (s r)) l +
        ∑ j, B l j * (s r) j = 0 := by
      change -trConn Λ g (f r) (deriv f r) (s r) l + _ = 0
      rw [hLin.2.2.2.2.1 Λ g (f r) (deriv f r) (s r) l]
      exact neg_add_cancel _
    have hh := hVel (fun j w => (N w).mulVec (Pi.single j 1)) s B _ r hs hE
    have bmeq : bmap = (fun r => ∑ j, s r j • (N r).mulVec (Pi.single j 1)) :=
      funext fun r => mulVec_by_columns (N r) (s r)
    rw [bmeq]
    simpa only [hc, zero_smul, Finset.sum_const_zero] using hh
  have heq := hDo.is_const_of_deriv_eq_zero hDc.isPreconnected
    (fun r hr => (hz' r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hz' r hr).deriv) ht hD₀
  have h := congrFun heq l
  change (N t).mulVec ((P x k t).mulVec u) l = (N 0).mulVec ((P x k 0).mulVec u) l at h
  rw [Matrix.mulVec_mulVec, hP₀, Matrix.one_mulVec] at h
  change ((N t * P x k t).mulVec (Pi.single j 1)) l =
      ((M 0 * J (f 0)).mulVec (Pi.single j 1)) l at h
  simpa only [hf₀, Matrix.mulVec_single_one, Matrix.col_apply] using h

end ProjectiveTwistorEinsteinGerms.Cards
