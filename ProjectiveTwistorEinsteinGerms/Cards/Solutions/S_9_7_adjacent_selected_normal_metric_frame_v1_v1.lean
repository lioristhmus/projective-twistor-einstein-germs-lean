module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_adjacent_selected_normal_metric_frame_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_metric_frame_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

theorem S_9_7_adjacent_selected_normal_metric_frame_v1_v1
    (hJoint : T_6_3_launch_joint_finite_metric_from_storage)
    (hBox : T_6_3_finite_cartan_metric_frame_jets_on_common_box)
    (hTrunc : T_6_jet_trunc_truncate) : T_9_7_adjacent_selected_normal_metric_frame_v1 := by
  intro k P a E F W J N p L L' A A' S S' Y Y' hPres hW hJ hFull hp hWit hWit'
  have hBase := hFull.1.2.2 hp
  have hCompare {m : ℕ} {Lₘ : FiniteSourceMetricLift} {Aₘ : FinitePhysicalRayFlow}
      {Sₘ : ℂ → RayTuple K5Chart} {Yₘ : ℂ → StoredRayTuple ℂ}
      (h : IsFiniteSixComponentProlongationWitness P a E F m p Lₘ Aₘ Sₘ Yₘ) := by
    have hBuffer := (hFull.2.2 m p hp).1
    have hFinite := (hFull.2.2 m p hp).2.1
    obtain ⟨_, _, _, hTransport, _, _, hCenter, hReg, hNorm, hFormal, _, _⟩ := h
    have hLaunch : IsLaunchFiniteMetricTransport m P (a.label p) (F.domain m p) Lₘ Aₘ :=
      ⟨hTransport.1, hTransport.2.1, hTransport.2.2.1⟩
    have hMetric := hJoint P hPres Yₘ Sₘ hBuffer hLaunch hCenter hReg
      (hNorm.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
        hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1⟩)
    exact hBox p hBase hW hJ hLaunch (F.formalMetric m p) hFinite hFormal hMetric
  obtain ⟨r, hr, hReg, hMatch⟩ := hCompare hWit
  obtain ⟨r', hr', hReg', hMatch'⟩ := hCompare hWit'
  refine ⟨min r r', lt_min hr hr', ?_, ?_⟩
  · intro i j
    have hU : (ball (0 : ℂ) (min r r') ×ˢ ball (0 : Point) (min r r')) ⊆
        (ball (0 : ℂ) r ×ˢ ball (0 : Point) r) :=
      Set.prod_mono (ball_subset_ball (min_le_left r r')) (ball_subset_ball (min_le_left r r'))
    have hU' : (ball (0 : ℂ) (min r r') ×ˢ ball (0 : Point) (min r r')) ⊆
        (ball (0 : ℂ) r' ×ˢ ball (0 : Point) r') :=
      Set.prod_mono (ball_subset_ball (min_le_right r r')) (ball_subset_ball (min_le_right r r'))
    exact ⟨(hReg i j).1.mono hU, (hReg' i j).1.mono hU',
      (hReg i j).2.2.1.mono hU, (hReg' i j).2.2.1.mono hU'⟩
  · intro x hx i j
    have hSmall := hMatch x (ball_subset_ball (min_le_left _ _) hx) i j
    have hLarge := hMatch' x (ball_subset_ball (min_le_right _ _) hx) i j
    have hReduce {f g : ℂ → ℂ} (h : jetTrunc (N + 1) f = jetTrunc (N + 1) g) :
        jetTrunc N f = jetTrunc N g :=
      ((hTrunc N (N + 1) (Nat.le_succ N) f).symm.trans (congrArg (restriction N) h)).trans
        (hTrunc N (N + 1) (Nat.le_succ N) g)
    exact ⟨hSmall.1.trans (hReduce hLarge.1).symm, hSmall.2.trans (hReduce hLarge.2).symm⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
