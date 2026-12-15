module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_recovered_affine_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_canonical_phase_with_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_qfiber_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_scale_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_plaque_source_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_cut_tractor_identification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_metric_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- The actual affine coordinate of the recovered frame is affine in the
actual geodesic clock on the supplied lifted plaque. The whole plaque
uses one source chart, one frame, and the same fixed translation line. -/
private theorem sourceRayAffineClock
    (evaluation : T_4_3_tractor_qfiber_evaluation) (split : T_4_3_tractor_scale_split)
    (nullTransport : T_4_2_tractor_transport_null)
    (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (data : IsRayData Λ U O φ α c Q G H I Y T)
    (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ)
    (frame : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x)
    (normal : ∀ᶠ x in 𝓝 (0 : MPt), IsRegularNormalAt Λ A ιI ξ Hm x)
    (g : MetricField) (metricEq : g =ᶠ[𝓝 (0 : MPt)] rayMetric A ξ Hm) :
    ∃ W : Set MPt, W ∈ 𝓝 (0 : MPt) ∧
      ∀ (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
        (ρ R K Tm : ℝ),
        (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
          (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
        IsGeodesicFlowOn g R K Tm γ → IsTractorTransportOn Λ g R K Tm γ P →
        (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ) →
        ∀ (x k : Point), ‖x‖ < R → ‖k‖ < K → metricPair (g x) k k = 0 →
        ∀ (D : Set ℂ), IsOpen D → Convex ℝ D → (0 : ℂ) ∈ D →
        ∀ (a b : Bool) (i : ι) (y : Fin 5 → ℂ) (z : ℂ → ℂ × ℂ),
          y ∈ U i →
          (∀ t ∈ D, ‖t‖ < Tm ∧ γ x k t ∈ W ∧ DifferentiableAt ℂ z t ∧
            AtlasSame O φ (Q (γ x k t) a b (z t)) (i,y)) →
          ∀ (τ : ℂ → ℂ),
            (∀ t ∈ D, (∑ j, ξ (γ x k t) j • E (γ x k t) j a b (z t) i) =
              Y i y + τ t • T i y) →
            ∀ (s : ℂ), (∑ j, rayTheta A ξ x k j • E x j a b (z 0) i) = s • T i y →
              ∀ t ∈ D, τ t = τ 0 + t * s := by
  obtain ⟨W, hW, heval⟩ := evaluation Λ ι U O φ α c Q G H I Y T data E A ιI ξ Hm frame normal g metricEq
  refine ⟨W, hW, ?_⟩
  intro γ P ρ R K Tm hg hγ hP hbuff x k hx hk hnull D hOpen hConv h0 a b i y z hy hz τ hτ s hs t ht
  let M := fun t => Matrix.of fun l j => E (γ x k t) j a b (z t) i l
  let N := fun t => M t * rayTractorSplit Λ A ιI ξ (γ x k t)
  have hN : N t * P x k t = N 0 := by
    dsimp only [N]
    rw [(hγ.2 x k hx hk).1]
    exact heval γ P R K Tm hγ hP x k hx hk D hOpen hConv h0 a b i y z hz t ht
  obtain ⟨_, hθP, hXP⟩ := nullTransport Λ g γ P ρ R K Tm hg hγ hP hbuff
    x k hx hk hnull t (hz t ht).1
  have evalM (t' : ℂ) (v : Fin 6 → ℂ) :
      (M t').mulVec v = ∑ j, v j • E (γ x k t') j a b (z t') i := by
    funext l
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have evalX (t' : ℂ) : (N t').mulVec trX =
      ∑ j, ξ (γ x k t') j • E (γ x k t') j a b (z t') i := by
    dsimp only [N]
    rw [← Matrix.mulVec_mulVec, (split Λ A ιI ξ Hm (γ x k t')).2.2.2.1, evalM]
  have evalθ : (N 0).mulVec (trTheta k) = s • T i y := by
    dsimp only [N]
    rw [← Matrix.mulVec_mulVec, (split Λ A ιI ξ Hm (γ x k 0)).2.2.2.2.1, evalM,
      (hγ.2 x k hx hk).1, hs]
  have hθ : (N t).mulVec (trTheta (deriv (γ x k) t)) = (N 0).mulVec (trTheta k) := by
    rw [← hθP, Matrix.mulVec_mulVec, hN]
  have hAffine : (N t).mulVec trX = (N 0).mulVec trX + t • (N 0).mulVec (trTheta k) := by
    have h := congrArg (fun L : Matrix (Fin 6) (Fin 6) ℂ => L.mulVec trX) hN
    rw [← Matrix.mulVec_mulVec, hXP, Matrix.mulVec_sub, Matrix.mulVec_smul, hθ] at h
    exact sub_eq_iff_eq_add.mp h
  rw [evalX t, evalX 0, evalθ, hτ t ht, hτ 0 h0, smul_smul, add_assoc, ← add_smul] at hAffine
  exact smul_left_injective ℂ ((data.2.2.2.2.1).2.1 i y hy) (add_left_cancel hAffine)

/-- Recover the affine coefficient of the actual supplied evaluation on
a comparison cut and its lifted time disc. The frame and the transport
are obtained on the same metric germ and for the same launch. -/
private theorem sourceRecoveredAffineClockOnPatch
    (evaluation : T_4_3_tractor_qfiber_evaluation) (split : T_4_3_tractor_scale_split)
    (nullTransport : T_4_2_tractor_transport_null)
    (lift : T_4_3_affine_plaque_source_lift) (cut : T_4_3_cut_tractor_identification)
    (uniqueMetric : T_4_3_frame_metric_unique)
    (linear : T_4_2_tractor_linear) (slots : T_4_2_tractor_const_data)
    (nulldir : T_4_2_null_readout)
    (Λ : ℂ) (ι : Type) (S : RayTuple ι) (admitted : IsRayObjectT Λ S)
    (g : MetricField) (rec : RayRecoversT S g)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (tr : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ R K Tm : ℝ)
    (hR : 0 < R) (hρ : R < ρ) (hTm : 0 < Tm)
    (hF : IsRadialFrameOn g R F) (hFlow : IsGeodesicFlowOn g R K Tm γ)
    (hg : ∀ x : Point, ‖x‖ < ρ →
      (∀ m n, AnalyticAt ℂ (fun y => g y m n) x) ∧
        (∀ m n, g x m n = g x n m) ∧ (g x).det ≠ 0)
    (hk : ∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F x).mulVec (nullDir d z)‖ < K)
    (hBuff : ∀ x k t, ‖x‖ < R → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ)
    (hTr : IsTractorTransportOn Λ g R K Tm γ tr)
    (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)) (lab : κ → Bool × Bool)
    (hU : ∀ j, U' j = canonChart R (lab j))
    (W : Set MPt) (hW : W ∈ 𝓝 (0 : MPt))
    (P : RayIncidencePatch ι κ) (z₀ : ℂ × ℂ) :
    (match S with
    | (U,O,φ,α,_,Q,_,_,_,_,_) =>
      IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀) →
    SourceRecoveredAffineClockAt Λ S g F γ Tm lab W P z₀ := by
  classical
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  dsimp only [SourceRecoveredAffineClockAt]
  intro hp
  have obj : IsRayObject Λ U O φ α c Q G H I Y T := admitted
  have recovered : RayRecovers O φ Q G H I Y T g := rec
  obtain ⟨E,A,ιI,ξ,Hm,hFrameNormal,_⟩ := obj.2.1
  obtain ⟨E',A',ιI',ξ',Hm',hFrame',hMetric'⟩ := recovered
  have hFrame := hFrameNormal.mono fun _ h => h.1
  have hNormal := hFrameNormal.mono fun _ h => h.2
  have metricEq := hMetric'.trans
    (uniqueMetric Λ ι U O φ α c Q G H I Y T obj.1 E' E A' A ιI' ξ' ιI ξ Hm' Hm hFrame' hFrame)
  obtain ⟨W₀,hW₀,hAffine⟩ := sourceRayAffineClock evaluation split nullTransport Λ ι U O φ α c Q G H I Y T
    obj.1 E A ιI ξ Hm hFrame hNormal g metricEq
  let W' := W ∩ (W₀ ∩ {x | IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x})
  have hW' : W' ∈ 𝓝 (0 : MPt) := inter_mem hW (inter_mem hW₀ hFrame)
  have hG (x : Point) (hx : ‖x‖ < ρ) :
      (∀ m n, AnalyticAt ℂ (fun y => g y m n) x) ∧ (g x).det ≠ 0 :=
    ⟨(hg x hx).1,(hg x hx).2.2⟩
  have hRecoverNormal : RayRecovers O φ Q G H I Y T g :=
    ⟨E,A,ιI,ξ,Hm,hFrame,metricEq⟩
  obtain ⟨δ,hδ,hLift⟩ := lift Λ ι U O φ α c Q G H I Y T obj g hRecoverNormal
    F γ ρ R K Tm hR hρ hTm hF hFlow hG hk κ U' O' φ' α' Q' lab hU W' hW' P z₀ hp
  have hCut := cut Λ ι U O φ α c Q G H I Y T obj.1 E A ιI ξ Hm hFrame hNormal
    g metricEq F R hF κ U' O' φ' α' Q' lab hU P z₀ hp
  obtain ⟨_,_,_,_,_,hPatch,_⟩ := hp
  refine ⟨E,A,ιI,ξ,Hm,hFrameNormal,metricEq,δ,hδ,?_⟩
  filter_upwards [hLift,hCut,hPatch] with y hL hC hP
  let a := P.sourceSpin.1
  let b := P.sourceSpin.2
  let i := P.sourceChart
  let d := lab P.targetChart
  let p := (p1Hat d.1,p1Hat d.2)
  let x := hitBase d (P.forward y)
  let n := nullDir d (hitDir (P.forward y))
  let k := canonDir F d (P.forward y)
  let z := fun t : ℂ => (P.box.symm (y, γ x k t p)).2
  let D := ball (0 : ℂ) δ
  have h0 : (0 : ℂ) ∈ D := mem_ball_self hδ
  have hy : y ∈ U i := hC.1
  have hChart : P.forward y ∈ canonChart R d := hU P.targetChart ▸ hC.2.1
  have hx : ‖x‖ < R := hChart.1
  have hv : ‖k‖ < K := hk d x (hitDir (P.forward y)) hx hChart.2.1 hChart.2.2
  have hNull : metricPair (g x) k k = 0 := by
    have eq : metricPair ((F x).transpose * g x * F x) n n = metricPair (g x) k k := by
      change metricPair ((F x).transpose * g x * F x) n n = metricPair (g x) ((F x).mulVec n) ((F x).mulVec n)
      unfold metricPair
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [← eq,(hF.2 _ (mem_ball_zero_iff.mpr hx)).2.1]
    exact nulldir.1 d (hitDir (P.forward y))
  let X := fun t : ℂ => ∑ l, ξ (γ x k t) l • E (γ x k t) l a b (z t) i
  have read (t : ℂ) (ht : t ∈ D) : ∃ τ : ℂ, X t = Y i y + τ • T i y := by
    obtain ⟨_,hBase,_,hAtlas⟩ := hL.2 t ht
    have hf : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm (γ x k t) := hBase.2.2
    have ha : AtlasInChart O (Q (γ x k t) a b (z t)) i := hAtlas.1
    have hRead := (hf.2.2.2 a b (z t) i ha).2.2.2.1
    have hCoord : atlasCoord φ (Q (γ x k t) a b (z t)) i = y := hAtlas.2
    rw [hCoord] at hRead
    exact hRead
  obtain ⟨l,hT⟩ : ∃ l : Fin 6, T i y l ≠ 0 := by
    by_contra! h
    exact obj.1.2.2.2.2.1.2.1 i y hy (funext h)
  let τ := fun t => (X t l - Y i y l) / T i y l
  have hτ (t : ℂ) (ht : t ∈ D) : X t = Y i y + τ t • T i y := by
    obtain ⟨u,hu⟩ := read t ht
    have heq : τ t = u := by
      simp [τ, hu, hT]
    rwa [heq]
  obtain ⟨s,hs,hS⟩ := hC.2.2.2.2.2.2.1
  let M := Matrix.of fun l j => E x j a b (z 0) i l
  let J := rayTractorSplit Λ A ιI ξ x
  have hPos : x = (P.box.symm (y,0)).1 := hP.2.2.2.2.2.1
  have hSpin : z 0 = (P.box.symm (y,0)).2 := hL.1
  have hS' : (M * J * trFrameMat (F x)).mulVec (trTheta n) = s • T i y := by
    simp only [M,J,hPos,hSpin,n]
    exact hS
  have hν : (trFrameMat (F x)).mulVec (trTheta n) = trTheta k := by
    rw [linear.2.2.1,trTheta,slots.2.2.1]
    rfl
  have hEval (v : Fin 6 → ℂ) : M.mulVec v = ∑ j, v j • E x j a b (z 0) i := by
    funext l
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← Matrix.mulVec_mulVec,hν,← Matrix.mulVec_mulVec,
    (split Λ A ιI ξ Hm x).2.2.2.2.1,hEval] at hS'
  have hz (t : ℂ) (ht : t ∈ D) : ‖t‖ < Tm ∧ γ x k t ∈ W₀ ∧
      DifferentiableAt ℂ z t ∧ AtlasSame O φ (Q (γ x k t) a b (z t)) (i,y) := by
    obtain ⟨hTime,hBase,hDiff,hAtlas⟩ := hL.2 t ht
    exact ⟨hTime,hBase.2.1,hDiff,hAtlas⟩
  have hLaw := hAffine γ tr ρ R K Tm hg hFlow hTr hBuff x k hx hv hNull D isOpen_ball
    (convex_ball (0 : ℂ) δ) h0 a b i y z hy hz τ hτ s hS'
  refine ⟨hy,τ 0,s,hs,?_⟩
  intro t ht
  obtain ⟨hTime,hBase,_,hAtlas⟩ := hL.2 t ht
  exact ⟨hTime,hBase.1,hAtlas,(hτ t ht).trans (congrArg (fun u : ℂ => Y i y + u • T i y) (hLaw t ht))⟩

theorem S_8_1_recovered_affine_clock_v1
    (canonical : T_4_2_b_ray_object_exists) (phase : T_4_3_ray_canonical_phase_with_transport)
    (evaluation : T_4_3_tractor_qfiber_evaluation) (split : T_4_3_tractor_scale_split)
    (nullTransport : T_4_2_tractor_transport_null)
    (lift : T_4_3_affine_plaque_source_lift) (cut : T_4_3_cut_tractor_identification)
    (uniqueMetric : T_4_3_frame_metric_unique)
    (linear : T_4_2_tractor_linear) (slots : T_4_2_tractor_const_data)
    (nulldir : T_4_2_null_readout)
    : T_8_1_recovered_affine_clock := by
  intro Λ ι S admitted g rec einstein
  obtain ⟨κ,_,S',admitted',_,can⟩ := canonical Λ g einstein
  refine ⟨κ,S',admitted',can,?_⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  rcases S' with ⟨U',O',φ',α',c',Q',G',H',I',Y',T'⟩
  have obj : IsRayObject Λ U O φ α c Q G H I Y T := admitted
  have recovered : RayRecovers O φ Q G H I Y T g := rec
  have obj' : IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' := admitted'
  obtain ⟨lab,F,γ,tr,ρ,R,r₁,K,Tm,hr₁,h5,h3,hρ,hK,hF,hFlow,hg,hk,hU,hBuff,
    hHit,hSame,hAtlas,hP⟩ :=
    phase Λ ι U O φ α c Q G H I Y T obj g recovered κ U' O' φ' α' c' Q' G' H' I' Y' T' obj' can
  have hR : 0 < R := by linarith
  have hTm : 0 < Tm := by linarith
  have hTr : IsTractorTransportOn Λ g R K Tm γ tr := hAtlas.1
  refine ⟨lab,F,γ,tr,ρ,R,r₁,K,Tm,hr₁,h5,h3,hρ,hK,hg,hF,hFlow,hTr,hk,hBuff,
    hU,hHit,hSame,hAtlas,?_⟩
  intro a b z₀
  obtain ⟨P,_,_,hSpin,hPatch,_⟩ := hP a b z₀
  refine ⟨P,hSpin,hPatch,?_⟩
  intro W hW
  exact sourceRecoveredAffineClockOnPatch evaluation split nullTransport lift cut uniqueMetric linear slots
    nulldir Λ ι (U,O,φ,α,c,Q,G,H,I,Y,T) admitted g rec F γ tr ρ R K Tm hR hρ hTm hF hFlow
    hg hk hBuff hTr κ U' O' φ' α' Q' lab hU W hW P z₀ hPatch

end ProjectiveTwistorEinsteinGerms.Cards
