module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_affine_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_line_section
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

private theorem backSlice {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hm,he⟩ := h
  exact ⟨he ▸ ha.2.2.2.2.1 _ _ hm, he ▸ ha.2.2.2.2.2.1 _ _ _ hm⟩

private theorem joinSlice {ι : Type} {U O φ}
    (ha : IsHoloAtlas (ι := ι) 5 U O φ) {p q r}
    (h : AtlasSame O φ p q) (h' : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm,he⟩ := h
  obtain ⟨hn,hf⟩ := h'
  obtain ⟨ho,hc⟩ := ha.2.2.2.2.2.2.1 _ _ _ _ hm (by rwa [he])
  exact ⟨ho,hc.symm.trans (by rwa [he])⟩

private theorem scaleSlice (k k' : MPt → ℂ) (x : MPt) (μ : ℂ)
    (hne : μ ≠ 0) (h : ∀ v, k' v = μ * k v) (e : Fin 4 ≃ Index) :
    thm912SliceCodeV1 e x (fun t => k' (Pi.single t 1)) =
      thm912SliceCodeV1 e x (fun t => k (Pi.single t 1)) ∧
    (k' (Pi.single (e 0) 1))⁻¹ * μ = (k (Pi.single (e 0) 1))⁻¹ := by
  constructor
  · simp only [thm912SliceCodeV1, h, mul_div_mul_left _ _ hne]
  · rw [h, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Retain one target chart j around the old centre. As in the ray
comparison, lift the angular variable by incidence. Keep the witness
from the affine comparison so the same point computes the clock. -/
private theorem compareSlice (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain) (hChart : T_4_3_sky_coord_chart)
    (hLine : T_4_3_kodaira_line_section)
    {ι κ : Type} (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ)
    (hSrc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hClock : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau)
    (hTgt : IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q)
    (hc : IsCalibratedAffineComparison C D h) : Thm912SliceTransportV1 C D h := by
  rcases hc with ⟨hψ,hψ0,_,hV,_,hf,_,hback,_,_,hContact,_,hMap⟩
  intro a b z₀ i hi₀
  have hΨ : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hψ0] using hψ.continuousAt.tendsto
  have hT := hΨ.eventually ((hLift κ _ _ _ _ _ _ hTgt).and
    ((hChart κ _ _ _ _ _ _ hTgt).and hTgt.2.2.2))
  have hCh := hChart ι _ _ _ _ _ _ hSrc
  have hLc := hLine ι _ _ _ _ _ _ hSrc
  obtain ⟨p₀,h₀,hV₀⟩ := hV.2 (C.Q 0 a b z₀) ⟨a,b,z₀,rfl⟩
  let l := p₀.1
  obtain ⟨j,hj₀⟩ := hf.2 p₀ hV₀
  refine ⟨l,j,?_⟩
  let W := fun n : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q n.1 a b n.2) l
  have hW₀ : W (0,z₀) = p₀.2 := h₀.2
  have hli := hCh.self_of_nhds a b z₀ i hi₀
  have hll := hCh.self_of_nhds a b z₀ l h₀.1
  have hW : Tendsto W (𝓝 (0,z₀)) (𝓝 p₀.2) := hW₀ ▸ hll.2.continuousAt.tendsto
  have ht : Tendsto Prod.fst (𝓝 ((0 : MPt),z₀)) (𝓝 (0 : MPt)) := continuous_fst.tendsto _
  filter_upwards [hli.1,hll.1,hW.eventually ((hV.1 l).1.mem_nhds hV₀),
    hW.eventually hj₀.1.eventually_nhds,ht.eventually hT,
    ht.eventually hψ.eventually_analyticAt,ht.eventually hCh,
    ht.eventually hMap.eventually_nhds,ht.eventually hClock,ht.eventually hLc]
    with n hi hl hv hj hx hψx hChartx hMapx hClockx hLcx
  let x := n.1
  let z := n.2
  let q := fun u : MPt => atlasCoord C.phi (C.Q u a b z) l
  let y := atlasCoord C.phi (C.Q x a b z) i
  let F := fun u : P9Pt => atlasCoord D.phi (h.f (l,u)) j
  let g := fun u : MPt => F (q u)
  have hfixZ : DifferentiableAt ℂ (fun u : MPt => (u,z)) x :=
    (hasFDerivAt_prodMk_left x z).differentiableAt
  obtain ⟨hqChart,hqd⟩ := hChartx a b z l hl
  have hq : DifferentiableAt ℂ q x :=
    (hqd.differentiableAt (by decide)).fun_comp' x hfixZ
  have hqLocal := hfixZ.continuousAt.tendsto.eventually hqChart
  have hVLocal : ∀ᶠ u in 𝓝 x, q u ∈ h.Vsrc l :=
    hq.continuousAt.tendsto.eventually ((hV.1 l).1.mem_nhds hv)
  have hFLocal := hq.continuousAt.tendsto.eventually hj
  have hExist : ∀ᶠ u in 𝓝 x, ∃ a' b' w,
      AtlasSame D.O D.phi (D.Q (h.base u) a' b' w) (j,g u) ∧
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (C.Q u a b z) (D.Q (h.base u) a' b' w) ∧
      D.tau (h.base u) a' b' w j =
        (h.unit l j (q u))⁻¹ * C.tau u a b z l + h.shift l j (q u) := by
    filter_upwards [hMapx,hqLocal,hVLocal,hFLocal] with u hu hqi hvi hfj
    obtain ⟨r₁,r₂,hr⟩ := hu
    obtain ⟨p,hp,hVp,hTarget⟩ := (hr a b z).1
    let P := D.Q (h.base u) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2)
    have huq : AtlasSame C.O C.phi (C.Q u a b z) (l,q u) := ⟨hqi,rfl⟩
    have hsp := joinSlice hSrc.1 (backSlice hSrc.1 hp) huq
    have hff := hf.1 p (l,q u) hVp hvi hsp
    have huj : AtlasSame D.O D.phi (h.f (l,q u)) (j,g u) := ⟨hfj,rfl⟩
    have hP : AtlasSame D.O D.phi P (j,g u) := joinSlice hTgt.1
      (backSlice hTgt.1 hTarget) (joinSlice hTgt.1 hff huj)
    exact ⟨_,_,_,hP,(hr a b z).1,(hr a b z).2 l j hqi hvi hfj hP.1⟩
  obtain ⟨a',b',w,hW',hMaps,hτ⟩ := hExist.self_of_nhds
  obtain ⟨L,hL0,hLd,hLocalL⟩ := hx.1 a' b' w j hW'.1
  have hwCoord : atlasCoord D.phi (D.Q (h.base x) a' b' w) j = g x := hW'.2
  change L (h.base x,atlasCoord D.phi (D.Q (h.base x) a' b' w) j) = w at hL0
  rw [hwCoord] at hL0
  let Z := fun u : MPt => L (h.base u,g u)
  have hZ0 : Z x = w := hL0
  obtain ⟨hunit,hcontact⟩ := hContact l (q x) j hv hj.self_of_nhds
  have hit : ∀ v, D.alpha j (g x) (fderiv ℂ F (q x) v) =
      h.unit l j (q x) * C.alpha l (q x) v := hcontact
  have hF : DifferentiableAt ℂ F (q x) := by
    by_contra hbad
    apply hSrc.2.1.2.2.1 l (q x) ((hV.1 l).2 hv)
    ext v
    have hkill := hit v
    rw [fderiv_zero_of_not_differentiableAt hbad,zero_apply,
      map_zero] at hkill
    exact (mul_eq_zero.mp hkill.symm).resolve_left hunit
  have hg : DifferentiableAt ℂ g x := hF.fun_comp' x hq
  have hψd : DifferentiableAt ℂ h.base x := hψx.differentiableAt
  have hPair := hψd.prodMk hg
  have hLd' : DifferentiableAt ℂ L (h.base x,g x) := hwCoord ▸ hLd
  have hZ : DifferentiableAt ℂ Z x := hLd'.fun_comp' x hPair
  have hPairLocal := hPair.continuousAt.tendsto.eventually
    (show ∀ᶠ p in 𝓝 (h.base x,g x),
      (∃ A B z', AtlasSame D.O D.phi (D.Q p.1 A B z') (j,p.2)) →
        AtlasSame D.O D.phi (D.Q p.1 a' b' (L p)) (j,p.2) from hwCoord ▸ hLocalL)
  let R := fun s : MPt × (ℂ × ℂ) => atlasCoord D.phi (D.Q s.1 a' b' s.2) j
  have hEq : (fun u => R (h.base u,Z u)) =ᶠ[𝓝 x] g := by
    filter_upwards [hExist,hPairLocal] with u hu hu'
    obtain ⟨A,B,z',hs,_⟩ := hu
    exact (hu' ⟨A,B,z',hs⟩).2
  have hFt : AtlasSame D.O D.phi (h.f (l,q x)) (j,g x) := ⟨hj.self_of_nhds,rfl⟩
  have hIm := joinSlice hTgt.1 hFt (backSlice hTgt.1 hW')
  have hR : DifferentiableAt ℂ R (h.base x,Z x) := by
    rw [hZ0]
    exact ((hx.2.1 a' b' w j hW'.1).2).differentiableAt (by decide)
  have hLegendrian : ∀ v, D.alpha j (g x)
      (fderiv ℂ (fun z' => R (h.base x,z')) (Z x) v) = 0 := by
    rw [hZ0,← hwCoord]
    exact hx.2.2.2.2.1 a' b' w j hW'.1
  have hK := hChain q F R h.base Z x (C.alpha l (q x)) (D.alpha j (g x))
    (h.unit l j (q x)) hq hF hR hψd hZ hEq hit hLegendrian
  rw [hZ0] at hK
  have hip : AtlasSame C.O C.phi (C.Q x a b z) (i,y) := ⟨hi,rfl⟩
  have hlp : AtlasSame C.O C.phi (C.Q x a b z) (l,q x) := ⟨hl,rfl⟩
  have hil := joinSlice hSrc.1 (backSlice hSrc.1 hip) hlp
  have hne : C.c i l y ≠ 0 := by
    have hline := hSrc.2.1.1
    have hiU := (hSrc.1.2.1 i l).2 hil.1
    have he := hline.2.2 i l i y hil.1 (hSrc.1.2.2.2.2.1 i l hil.1)
    intro hz
    rw [hz,mul_zero,hline.2.1 i y hiU] at he
    exact zero_ne_one he
  let μ := h.unit l j (q x) * C.c i l y
  have hm : μ ≠ 0 := mul_ne_zero hunit hne
  have hscale : ∀ v, skyKod D.phi D.alpha D.Q (h.base x) (fderiv ℂ h.base x v) a' b' w j =
      μ * skyKod C.phi C.alpha C.Q x v a b z i := by
    intro v
    have hk : skyKod D.phi D.alpha D.Q (h.base x) (fderiv ℂ h.base x v) a' b' w j =
        h.unit l j (q x) * skyKod C.phi C.alpha C.Q x v a b z l := by
      simpa only [skyKod,hwCoord,R,q] using hK v
    exact hk.trans ((congrArg (h.unit l j (q x) * ·)
      ((hLcx v).2.1 a b z i l hi hl)).trans (mul_assoc _ _ _).symm)
  refine ⟨hi,hl,hil,hv,hj.self_of_nhds,hm,a',b',w,hIm,hW'.1,hMaps,
    hback _ _ hMaps,?_,hscale,scaleSlice _ _ x μ hm hscale⟩
  rw [hτ,hClockx.2.2.2.1 a b z i l hi hl]

private theorem calSlice {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Apply the chart comparison to the ten fixed legs. No continuity
of the prechosen assignments is used. -/
theorem S_9_12_affine_slice_transport_v1_v1
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    (hLine : T_4_3_kodaira_line_section) : T_9_12_affine_slice_transport_v1 := by
  refine ⟨compareSlice hLift hChain hChart hLine,?_⟩
  intro Can β hCan hβ Λ ι α _ O root hO
  let B := β Λ O root hO
  have hB := hβ Λ O root hO
  have hJ := (hCan Λ B.gE B.hgE).2.2.1
  have hC := calSlice hO
  have hF := calSlice hB.2.2.2.2.1
  have hA := hJ.2.2.2.1
  have hQ := calSlice hJ.2.2.2.2.2.2.1
  have hcan := hJ.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrho := hB.2.2.2.2.2.2.2.2.2.2
  have htheta := hrho.2.2.2.2.2.2
  have hqt := htheta.2.2.2.2.2.2.2
  have hbeta := hqt.2.2.2.2.2.2.2
  have go : ∀ {I J : Type} {C : CalibratedAffineTuple I} {D : CalibratedAffineTuple J}
      {f : CalibratedAffineHom I J}, IsCalibratedAffineObject Λ C →
      IsCalibratedAffineObject Λ D → IsCalibratedAffineComparison C D f →
      Thm912SliceTransportV1 C D f :=
    by
      intro I J C D f hs ht
      exact compareSlice hLift hChain hChart hLine C D f hs.1 hs.2.2.2.2.1 ht.1
  exact ⟨hB,go hC hF hrho.1,go hF hC hrho.2.2.1,
    go hC hA htheta.1,go hA hC htheta.2.2.1,
    go hA hQ hcan.1,go hQ hA hcan.2.1,
    go hF hQ hqt.1,go hQ hF hqt.2.2.1,
    go hC hQ hbeta.1,go hQ hC hbeta.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
