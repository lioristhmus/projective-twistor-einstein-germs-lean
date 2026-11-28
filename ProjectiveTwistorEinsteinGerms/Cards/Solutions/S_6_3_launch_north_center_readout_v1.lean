module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_north_center_readout

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

/-- Block TC (successor). At the mark, the successor graph clause (the launch label
`ℓ = -w(0,q)` glued by `AtlasSame`, and `M⁻¹ old = j¹f`) together with the central
storage at `ℓ` reads the stored inverse at the old physical point as the central model
point. The hypothesis `small` (the old angle is in the stored direction ball) is what the
central clause needs at the label `ℓ`; the old graph clause did not need it because its
label was `q` itself. -/
private theorem launchNorthCenterReadout
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (R T : ℝ) (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S) (q : K5Dir) (hq : ‖q‖ < D.directionRadius)
    (small : ‖storedNorthOldAngle Y 0 q‖ < D.directionRadius) :
    storedMoser Y storedNorthChart true (storedNorthPhysicalPoint P Y F γ R T 0 q) =
      ![0, 0, q 0, 0, q 1] ∧
    k5Jet1 (fun q' => Y (.graph storedNorthChart) (0, q')) q = ![0, 0, q 0, 0, q 1] := by
  have hpos : 0 < D.directionRadius := zero_lt_one.trans dom.2.1
  obtain ⟨U, O, φ, α, c, Q, G, H, I, X, T₀⟩ := S
  obtain ⟨_, _, atPoint⟩ := stored
  obtain ⟨_, _, _, _, centerQ, _, _⟩ := center
  obtain ⟨_, _, _, _, chart⟩ := atPoint 0 (Metric.mem_ball_self dom.1)
  obtain ⟨_, same, _, _, _, _, jet⟩ := chart storedNorthChart q hq
  have s0 : ‖Y (.graphDirectionInverse storedNorthChart 0) (0, q)‖ < D.directionRadius :=
    (norm_fst_le (storedNorthOldAngle Y 0 q)).trans_lt small
  have s1 : ‖Y (.graphDirectionInverse storedNorthChart 1) (0, q)‖ < D.directionRadius :=
    (norm_snd_le (storedNorthOldAngle Y 0 q)).trans_lt small
  let ℓ : ℂ × ℂ := generationLaunchLabel Y storedNorthChart 0 q
  let q' : K5Dir := ![ℓ.1, ℓ.2]
  have hq' : ‖q'‖ < D.directionRadius := by
    refine (pi_norm_lt_iff hpos).mpr fun s => ?_
    fin_cases s
    · simpa [q', ℓ, generationLaunchLabel] using s0
    · simpa [q', ℓ, generationLaunchLabel] using s1
  obtain ⟨_, ccoord⟩ := centerQ storedNorthChart q' hq'
  have hpair : (q' 0, q' 1) = ℓ := by simp [q']
  rw [hpair] at ccoord
  have hm : storedMoser Y storedNorthChart true (storedNorthPhysicalPoint P Y F γ R T 0 q) =
      ![0, 0, q' 0, 0, q' 1] :=
    same.2.symm.trans ccoord
  have hj : storedMoser Y storedNorthChart true (storedNorthPhysicalPoint P Y F γ R T 0 q) =
      k5Jet1 (fun q'' => Y (.graph storedNorthChart) (0, q'')) q := jet
  have c2 : q' 0 = q 0 := by simpa [k5Jet1] using congrFun (hm.symm.trans hj) 2
  have c4 : q' 1 = q 1 := by simpa [k5Jet1] using congrFun (hm.symm.trans hj) 4
  have final : (![0, 0, q' 0, 0, q' 1] : P9Pt) = ![0, 0, q 0, 0, q 1] := by rw [c2, c4]
  exact ⟨hm.trans final, hj.symm.trans (hm.trans final)⟩

/-- The card `T_6_3_launch_north_center_readout`. -/
theorem S_6_3_launch_north_center_readout_v1 :
    T_6_3_launch_north_center_readout := by
  unfold T_6_3_launch_north_center_readout
  intro P D Y S Λ g F γ A R T dom stored center q hq small
  exact @launchNorthCenterReadout P D Y S Λ g F γ A R T dom stored center q hq small

end ProjectiveTwistorEinsteinGerms.Cards
