module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_v2_flat_base_v1

/-!
# Proof of `T_5_9_to_launch_forgetful_v1`

Assembles both forgetful implications from Stage-1-closed `T_5_4_strict_v2_flat_base_v1`:
1. `HasFixedRuleSec5Transcript → HasStrictSec5ExecutionTranscriptV2 →
   HasStrictSec5ExecutionTranscript → HasSec5ExecutionTranscript` via `hFixed.1`,
   `hBase.2.2.1`, and `hBase.2.2.2.1`;
2. `IsFullFiniteSourceNormalizationV2 → IsLaunchFiniteSourceNormalization` by projecting out
   `IsLaunchFiniteMetricTransport` (first three conjuncts of `IsFinitePhysicalRayTransport`) and
   dropping `IsFiniteRehitOpticalComparison` and `IsFiniteStoredCauchySection`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proof of `T_5_9_to_launch_forgetful_v1`. -/
theorem S_5_9_to_launch_forgetful_v1_v1
    (hBase : T_5_4_strict_v2_flat_base_v1) :
    T_5_9_to_launch_forgetful_v1 := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ hFixed
    exact hBase.2.2.2.1 (hBase.2.2.1 hFixed.1)
  · intro _ _ _ _ _ h
    refine ⟨h.1, h.2.1, fun N p hp => ?_⟩
    obtain ⟨hBuf, hMet, L, A, normalized, Y, hLift, hPt, hDir, hPhys, _, _,
      hCent0, hHol, hGerm, hTay, hRead⟩ := h.2.2 N p hp
    exact ⟨hBuf, hMet, L, A, normalized, Y, hLift, hPt, hDir,
      ⟨hPhys.1, hPhys.2.1, hPhys.2.2.1⟩, hCent0, hHol, hGerm, hTay, hRead⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
