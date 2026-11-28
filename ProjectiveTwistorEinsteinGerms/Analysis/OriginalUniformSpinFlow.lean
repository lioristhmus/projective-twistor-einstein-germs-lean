module

public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinUniformDirectionBound
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinTransportedCurve
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalUniformAnalyticFlowData

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUniformSpinFlow

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters FullSpinUniformDirectionBound
open NormalizedQGroupedCoefficientBounds ActualGroupedAnalyticRecordSpace
open ActualRecordNonlinearMajorantSum ActualOriginalFieldUniformTail
open OriginalRadiusLossBanachFlow OriginalJointRecordSeries OriginalJointAnalyticFlow
open OriginalUniformAnalyticFlowData FiniteSpinRecordAction FullSpinRecordCompatibility
open OriginalSpinLeadingRecordCovariance OriginalSpinTransportedCurve

private theorem jointSum_analytic_on_ball (R t s d : ℝ) (hsd : d ≤ s)
    (X : Record R) (a : EuclideanSpace ℂ Index)
    (h : ∀ z : ℂ, ‖z‖ < s → AnalyticAt ℂ (jointSum R t) ((X,a),z)) :
    AnalyticOnNhd ℂ (fun z => jointSum R t ((X,a),z)) (Metric.ball 0 d) := by
  intro z hz
  have hz' : ‖z‖ < d := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hparam : AnalyticAt ℂ (fun w : ℂ => ((X,a),w)) z :=
    analyticAt_const.prod analyticAt_id
  exact (h z (hz'.trans_le hsd)).comp hparam

/-- Small numerical/curve attachment;the public theorem supplies all premises
from the EXISTING uniform actual jointSum data. -/
private theorem compare_bounded_curves (g : Spin) (t q p u v K J C C' : ℝ)
    (h : Admissible g t q K) (hp : 0 < p) (hpt : p < t)
    (hu : 0 < u) (huq : u < q) (hv : 0 < v) (huv : u < v)
    (h' : Admissible g p u J) (Y : ℂ → Record t) (Z : ℂ → Record v)
    (a : EuclideanSpace ℂ Index) (U : Set ℂ) (hU : IsOpen U)
    (hconnected : IsPreconnected U) (hzero : (0 : ℂ) ∈ U)
    (hY : AnalyticOnNhd ℂ Y U) (hZ : AnalyticOnNhd ℂ Z U)
    (hinitial : familyAction g (toFamily t (Y 0)) = toFamily v (Z 0))
    (hYbound : ∀ z, z ∈ U → ‖Y z‖ ≤ C) (hZbound : ∀ z, z ∈ U → ‖Z z‖ ≤ C')
    (hThetaP : theta groupedB p C < 1)
    (hThetaU : theta groupedB u (max (K^4*C) C') < 1)
    (hDY : ∀ z, z ∈ U → theta groupedB p ‖Y z‖ < 1 → HasDerivAt
      (fun w => restriction p t hp h.1 hpt.le (Y w))
      (ActualOriginalHorizontalField.horizontalRecord p t hp h.1 hpt (Y z) a) z)
    (hDZ : ∀ z, z ∈ U → theta groupedB u ‖Z z‖ < 1 → HasDerivAt
      (fun w => restriction u v hu hv huv.le (Z w))
      (ActualOriginalHorizontalField.horizontalRecord u v hu hv huv (Z z) (directionAction g a)) z) :
    Set.EqOn (fun z => familyAction g (toFamily t (Y z))) (fun z => toFamily v (Z z)) U := by
  have hThetaY : ∀ z, z ∈ U → theta groupedB p ‖Y z‖ < 1 := by
    intro z hz
    exact (theta_mono_mass p _ C (hYbound z hz)).trans_lt hThetaP
  have hThetaTransport : ∀ z, z ∈ U → theta groupedB u ‖transport g t q K h (Y z)‖ < 1 := by
    intro z hz
    have hn : ‖transport g t q K h (Y z)‖ ≤ max (K^4*C) C' :=
      (transported_norm_le g t q K h (Y z) C (hYbound z hz)).trans (le_max_left _ _)
    exact (theta_mono_mass u _ _ hn).trans_lt hThetaU
  have hThetaZ : ∀ z, z ∈ U → theta groupedB u ‖Z z‖ < 1 := by
    intro z hz
    exact (theta_mono_mass u _ _ ((hZbound z hz).trans (le_max_right _ _))).trans_lt hThetaU
  exact transported_family_unique_on g t q p u v K J h hp hpt hu huq hv huv h' Y Z a U
    hU hconnected hzero hY hZ hinitial hThetaY hThetaTransport hThetaZ
    (fun z hz => hDY z hz (hThetaY z hz)) (fun z hz => hDZ z hz (hThetaZ z hz))

/-- A short name for exactly the PROVED existing actual jointSum data,not a new solution. -/
private def FlowData (A M R s t C : ℝ) (ht : 0 < t) : Prop :=
  ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
    toFamily t (jointSum R t ((X,a),0)) = toFamily R X ∧
    (∀ z : ℂ, ‖z‖ ≤ s → ‖jointSum R t ((X,a),z)‖ ≤ C) ∧
    (∀ z : ℂ, ‖z‖ < s → AnalyticAt ℂ (jointSum R t) ((X,a),z)) ∧
    ∀ (u : ℝ) (hu : 0 < u) (hut : u < t) (z : ℂ), ‖z‖ < s →
      theta groupedB u ‖jointSum R t ((X,a),z)‖ < 1 →
      HasDerivAt (fun w => restriction u t hu ht hut.le (jointSum R t ((X,a),w)))
        (ActualOriginalHorizontalField.horizontalRecord u t hu ht hut (jointSum R t ((X,a),z)) a) z

private theorem exists_flow_data (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t C : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t), t < R ∧ 0 ≤ C ∧
      FlowData A M R s t C ht := by
  obtain ⟨s,t,C,hs,ht,htR,hC,h⟩ := uniform_original_flow_data A M R hA hM hR
  exact ⟨s,t,C,hs,ht,htR,hC,h⟩

private theorem fixed_domain_spin_flow
    (B A M R P t q v p u K L J s s0 s1 C C' : ℝ)
    (hB : 0 ≤ B) (hs : 0 < s) (ht : 0 < t) (hq : 0 < q) (hv : 0 < v)
    (hp : 0 < p) (hu : 0 < u) (hpt : p < t) (huq : u < q) (huv : u < v)
    (hss0 : s ≤ s0) (hss1 : s ≤ s1)
    (hInitial : ∀ g : Spin, EntriesBound g B → Admissible g R P K)
    (hEvolved : ∀ g : Spin, EntriesBound g B → Admissible g t q L)
    (hLower : ∀ g : Spin, EntriesBound g B → Admissible g p u J)
    (hThetaP : theta groupedB p C < 1)
    (hThetaU : theta groupedB u (max (L^4*C) C') < 1)
    (hOriginal : FlowData A M R s0 t C ht)
    (hTransformed : FlowData ((4*B^2)*A) (K^4*M) P s1 v C' hv) :
    ∀ (g : Spin) (hg : EntriesBound g B) (X : Record R) (a : EuclideanSpace ℂ Index),
      ‖X‖ ≤ M → ‖a‖ ≤ A → ∀ z : ℂ, ‖z‖ < s →
      restriction u q hu hq huq.le
          (transport g t q L (hEvolved g hg) (jointSum R t ((X,a),z))) =
        restriction u v hu hv huv.le
          (jointSum P v ((transport g R P K (hInitial g hg) X,directionAction g a),z)) := by
  intro g hg X a hX ha
  let Xg : Record P := transport g R P K (hInitial g hg) X
  let ag : EuclideanSpace ℂ Index := directionAction g a
  have hXg : ‖Xg‖ ≤ K^4*M := transported_norm_le g R P K (hInitial g hg) X M hX
  have hag : ‖ag‖ ≤ (4*B^2)*A := directionAction_uniform g B A hB hg a ha
  obtain ⟨hYinitial,hYbound,hYanalytic,hYderiv⟩ := hOriginal X a hX ha
  obtain ⟨hZinitial,hZbound,hZanalytic,hZderiv⟩ := hTransformed Xg ag hXg hag
  let Y : ℂ → Record t := fun w => jointSum R t ((X,a),w)
  let Z : ℂ → Record v := fun w => jointSum P v ((Xg,ag),w)
  let U : Set ℂ := Metric.ball 0 s
  have hz0 (w : ℂ) (hw : w ∈ U) : ‖w‖ < s0 := by
    have hw' : ‖w‖ < s := by simpa only [U,Metric.mem_ball,dist_zero_right] using hw
    exact hw'.trans_le hss0
  have hz1 (w : ℂ) (hw : w ∈ U) : ‖w‖ < s1 := by
    have hw' : ‖w‖ < s := by simpa only [U,Metric.mem_ball,dist_zero_right] using hw
    exact hw'.trans_le hss1
  have hY : AnalyticOnNhd ℂ Y U := jointSum_analytic_on_ball R t s0 s hss0 X a hYanalytic
  have hZ : AnalyticOnNhd ℂ Z U := jointSum_analytic_on_ball P v s1 s hss1 Xg ag hZanalytic
  have hinitial : familyAction g (toFamily t (Y 0)) = toFamily v (Z 0) := by
    exact (congrArg (familyAction g) hYinitial).trans
      ((transport_toFamily g R P K (hInitial g hg) X).symm.trans hZinitial.symm)
  have hDY : ∀ w, w ∈ U → theta groupedB p ‖Y w‖ < 1 → HasDerivAt
      (fun z => restriction p t hp (hEvolved g hg).1 hpt.le (Y z))
      (ActualOriginalHorizontalField.horizontalRecord p t hp (hEvolved g hg).1 hpt (Y w) a) w := by
    intro w hw hTheta
    exact hYderiv p hp hpt w (hz0 w hw) hTheta
  have hDZ : ∀ w, w ∈ U → theta groupedB u ‖Z w‖ < 1 → HasDerivAt
      (fun z => restriction u v hu hv huv.le (Z z))
      (ActualOriginalHorizontalField.horizontalRecord u v hu hv huv (Z w) (directionAction g a)) w := by
    intro w hw hTheta
    exact hZderiv u hu huv w (hz1 w hw) hTheta
  have he := compare_bounded_curves g t q p u v L J C C' (hEvolved g hg) hp hpt
    hu huq hv huv (hLower g hg) Y Z a U Metric.isOpen_ball
    (convex_ball (0 : ℂ) s).isPreconnected (by simpa [U] using hs)
    hY hZ hinitial (fun w hw => hYbound w (hz0 w hw).le)
    (fun w hw => hZbound w (hz1 w hw).le) hThetaP hThetaU hDY hDZ
  intro z hz
  have hzU : z ∈ U := by simpa only [U,Metric.mem_ball,dist_zero_right] using hz
  apply record_toFamily_injective u hu
  calc
    _ = toFamily q (transport g t q L (hEvolved g hg) (Y z)) :=
      restriction_toFamily u q hu hq huq.le _
    _ = familyAction g (toFamily t (Y z)) := transport_toFamily g t q L (hEvolved g hg) (Y z)
    _ = toFamily v (Z z) := he hzU
    _ = _ := (restriction_toFamily u v hu hv huv.le (Z z)).symm

private def FlowLaw (B A M R s P t q v u K L : ℝ)
    (hq : 0 < q) (hv : 0 < v) (hu : 0 < u) (huq : u < q) (huv : u < v)
    (hInitial : ∀ g : Spin, EntriesBound g B → Admissible g R P K)
    (hEvolved : ∀ g : Spin, EntriesBound g B → Admissible g t q L) : Prop :=
  ∀ (g : Spin) (hg : EntriesBound g B) (X : Record R) (a : EuclideanSpace ℂ Index),
    ‖X‖ ≤ M → ‖a‖ ≤ A → ∀ z : ℂ, ‖z‖ < s →
    restriction u q hu hq huq.le
        (transport g t q L (hEvolved g hg) (jointSum R t ((X,a),z))) =
      restriction u v hu hv huv.le
        (jointSum P v ((transport g R P K (hInitial g hg) X,directionAction g a),z))

private theorem packaged_uniform_spin_flow (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s P t q v u K L : ℝ,
    ∃ (_hP : 0 < P) (_ht : 0 < t) (hq : 0 < q) (hv : 0 < v) (hu : 0 < u)
      (huq : u < q) (huv : u < v),
      0 < s ∧ P < R ∧ t < R ∧ v < P ∧ q < t ∧ 1 ≤ K ∧ 1 ≤ L ∧
      ∃ hInitial : ∀ g : Spin, EntriesBound g B → Admissible g R P K,
      ∃ hEvolved : ∀ g : Spin, EntriesBound g B → Admissible g t q L,
        FlowLaw B A M R s P t q v u K L hq hv hu huq huv hInitial hEvolved := by
  obtain ⟨P,K,hP,hPR,hK,hInitialData⟩ := uniform_admissible_parent B R hB hR
  let hInitial : ∀ g : Spin, EntriesBound g B → Admissible g R P K :=
    fun g hg => (hInitialData g hg).1
  let D : ℝ := 4*B^2
  have hDA : 0 ≤ D*A := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hA
  have hKM : 0 ≤ K^4*M := mul_nonneg (pow_nonneg (zero_le_one.trans hK) 4) hM
  obtain ⟨s0,t,C,hs0,ht,htR,_hC,hOriginal⟩ :=
    exists_flow_data A M R hA hM hR
  obtain ⟨s1,v,C',hs1,hv,hvP,_hC',hTransformed⟩ :=
    exists_flow_data (D*A) (K^4*M) P hDA hKM hP
  obtain ⟨q,L,hq,hqt,hL,hEvolvedData⟩ := uniform_admissible_parent B t hB ht
  let hEvolved : ∀ g : Spin, EntriesBound g B → Admissible g t q L :=
    fun g hg => (hEvolvedData g hg).1
  obtain ⟨p,hp,hpt,hThetaP⟩ := common_output_radius t C ht
  obtain ⟨u0,J,hu0,_hu0p,_hJ,hLowerData⟩ := uniform_admissible_parent B p hB hp
  let V : ℝ := min q (min v u0)
  have hV : 0 < V := lt_min hq (lt_min hv hu0)
  let E : ℝ := max (L^4*C) C'
  obtain ⟨u,hu,huV,hThetaU⟩ := common_output_radius V E hV
  have huq : u < q := huV.trans_le (min_le_left q (min v u0))
  have huv : u < v := huV.trans_le
    ((min_le_right q (min v u0)).trans (min_le_left v u0))
  have huu0 : u < u0 := huV.trans_le
    ((min_le_right q (min v u0)).trans (min_le_right v u0))
  let hLower : ∀ g : Spin, EntriesBound g B → Admissible g p u J := fun g hg =>
    admissible_shrink_target g p u0 J u (hLowerData g hg).1 hu huu0.le
  let s : ℝ := min s0 s1
  have hs : 0 < s := lt_min hs0 hs1
  refine ⟨s,P,t,q,v,u,K,L,hP,ht,hq,hv,hu,huq,huv,hs,hPR,htR,hvP,hqt,hK,hL,
    hInitial,hEvolved,?_⟩
  exact fixed_domain_spin_flow B A M R P t q v p u K L J s s0 s1 C C' hB hs ht hq hv
    hp hu hpt huq huv (min_le_left s0 s1) (min_le_right s0 s1) hInitial hEvolved hLower
    hThetaP hThetaU hOriginal hTransformed

/-- ONE actual initialized-flow covariance domain is selected BEFORE ALL bounded g/X/a.
Both curves are the EXISTING jointSum;the conclusion compares true restrictions at positive u.
The existential transport certificates contain only PROVED numerical Admissible inequalities. -/
theorem uniform_original_spin_flow (B A M R : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s P t q v u K L : ℝ,
    ∃ (_hP : 0 < P) (_ht : 0 < t) (hq : 0 < q) (hv : 0 < v) (hu : 0 < u)
      (huq : u < q) (huv : u < v),
      0 < s ∧ P < R ∧ t < R ∧ v < P ∧ q < t ∧ 1 ≤ K ∧ 1 ≤ L ∧
      ∃ hInitial : ∀ g : Spin, EntriesBound g B → Admissible g R P K,
      ∃ hEvolved : ∀ g : Spin, EntriesBound g B → Admissible g t q L,
      ∀ (g : Spin) (hg : EntriesBound g B) (X : Record R) (a : EuclideanSpace ℂ Index),
        ‖X‖ ≤ M → ‖a‖ ≤ A → ∀ z : ℂ, ‖z‖ < s →
        restriction u q hu hq huq.le
            (transport g t q L (hEvolved g hg) (jointSum R t ((X,a),z))) =
          restriction u v hu hv huv.le
            (jointSum P v ((transport g R P K (hInitial g hg) X,directionAction g a),z)) :=
  packaged_uniform_spin_flow B A M R hB hA hM hR

end ProjectiveTwistorEinsteinGerms.OriginalUniformSpinFlow
