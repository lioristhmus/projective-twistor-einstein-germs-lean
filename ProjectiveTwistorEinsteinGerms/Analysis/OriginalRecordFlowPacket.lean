module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalSpinCovariance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordFlowPacket

open FixedTangent Spinor NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalRadiusLossBanachFlow OriginalFiniteStepDomains OriginalFiniteWords OriginalFiniteWordCancellation
open OriginalStrictFiniteDomains OriginalNormalFiniteDomains OriginalNormalSpinCovariance

/-- Only existing actual domain data,numbers and their proved laws. No chosen
solution,inverse map or alternate flow is supplied as a field. Existence is proved. -/
structure Domains (B A M R : ℝ) (n : ℕ) where
  primitive : StepDomain B A M R
  afterSpin : StepDomain B ((4*B^2)*A) primitive.bound primitive.radius
  words : InversePlan B A n R M
  primitive_normal : Normal primitive
  primitive_strict : primitive.radius*primitive.K^2 < R
  afterSpin_normal : Normal afterSpin
  afterSpin_strict : afterSpin.radius*afterSpin.K^2 < primitive.radius
  words_normal : NormalPlan words.forward ∧ NormalPlan words.backward
  words_strict : Strict words.forward ∧ Strict words.backward
  spin_law : SpinLaw primitive afterSpin
  time : ℝ
  time_pos : 0 < time
  time_primitive : time ≤ primitive.time
  time_afterSpin : time ≤ afterSpin.time
  time_words : time ≤ inverseTime words
  lower : ℝ
  lower_pos : 0 < lower
  lower_primitive : lower < primitive.radius
  lower_afterSpin : lower < afterSpin.radius
  lower_forward : lower < outputRadius words.forward
  lower_backward : lower < outputRadius words.backward
  theta_primitive : theta groupedB lower primitive.bound < 1
  theta_afterSpin : theta groupedB lower afterSpin.bound < 1
  equations_forward : AllEquationDomains words.forward lower
  equations_backward : AllEquationDomains words.backward lower

/-- The ENTIRE shared numerical packet precedes all g,X,a,times,words,parameter
spaces and local holomorphic families. Includes zero A/M and empty words. -/
theorem nonempty_domains (B A M R : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hR : 0 < R) (n : ℕ) : Nonempty (Domains B A M R n) := by
  obtain ⟨d,hnd,hd,e,hne,he,_hspinTime,hspin⟩ := uniform_normal_spin_domains B A M R hB hA hM hR
  obtain ⟨p,hpf,hpb,hnpf,hnpb⟩ := nonempty_normal_strict_inversePlan B A M R hB hA hM hR n
  let s : ℝ := min (spinTime d e) (inverseTime p)
  have hs : 0 < s := lt_min (lt_min d.time_pos e.time_pos) (inverseTime_pos p)
  have hsd : s ≤ d.time := (min_le_left _ _).trans (min_le_left d.time e.time)
  have hse : s ≤ e.time := (min_le_left _ _).trans (min_le_right d.time e.time)
  have hsp : s ≤ inverseTime p := min_le_right _ _
  let rcap : ℝ := min (min d.radius e.radius) (min (outputRadius p.forward) (outputRadius p.backward))
  let ccap : ℝ := max (max d.bound e.bound) (max (stageBound p.forward) (stageBound p.backward))
  have hr : 0 < rcap := lt_min (lt_min d.radius_pos e.radius_pos)
    (lt_min (outputRadius_pos p.forward) (outputRadius_pos p.backward))
  obtain ⟨u,hu,hur,htheta⟩ := common_output_radius rcap ccap hr
  have hude : u < min d.radius e.radius := hur.trans_le (min_le_left _ _)
  have hupp : u < min (outputRadius p.forward) (outputRadius p.backward) := hur.trans_le (min_le_right _ _)
  have hud : u < d.radius := hude.trans_le (min_le_left _ _)
  have hue : u < e.radius := hude.trans_le (min_le_right _ _)
  have huf : u < outputRadius p.forward := hupp.trans_le (min_le_left _ _)
  have hub : u < outputRadius p.backward := hupp.trans_le (min_le_right _ _)
  have hcd : d.bound ≤ ccap := (le_max_left d.bound e.bound).trans (le_max_left _ _)
  have hce : e.bound ≤ ccap := (le_max_right d.bound e.bound).trans (le_max_left _ _)
  have hcf : stageBound p.forward ≤ ccap :=
    (le_max_left (stageBound p.forward) (stageBound p.backward)).trans (le_max_right _ _)
  have hcb : stageBound p.backward ≤ ccap :=
    (le_max_right (stageBound p.forward) (stageBound p.backward)).trans (le_max_right _ _)
  exact ⟨{
    primitive := d
    afterSpin := e
    words := p
    primitive_normal := hnd
    primitive_strict := hd
    afterSpin_normal := hne
    afterSpin_strict := he
    words_normal := ⟨hnpf,hnpb⟩
    words_strict := ⟨hpf,hpb⟩
    spin_law := hspin
    time := s
    time_pos := hs
    time_primitive := hsd
    time_afterSpin := hse
    time_words := hsp
    lower := u
    lower_pos := hu
    lower_primitive := hud
    lower_afterSpin := hue
    lower_forward := huf
    lower_backward := hub
    theta_primitive := (theta_mono_mass u _ _ hcd).trans_lt htheta
    theta_afterSpin := (theta_mono_mass u _ _ hce).trans_lt htheta
    equations_forward := allEquationDomains_of_cap p.forward u huf
      ((theta_mono_mass u _ _ hcf).trans_lt htheta)
    equations_backward := allEquationDomains_of_cap p.backward u hub
      ((theta_mono_mass u _ _ hcb).trans_lt htheta) }⟩

end ProjectiveTwistorEinsteinGerms.OriginalRecordFlowPacket
