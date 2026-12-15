module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_fixed_source_transfer_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_counit_on_refined_finite_run_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem S_9_12_fixed_source_transfer_v6_v1 (transfer : T_9_10_counit_on_refined_finite_run_v6) :
    T_9_12_fixed_source_transfer_v6 := by
  intro P src Can β run old pick h₂ units
  constructor
  · have original : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
        HasSameRootedOriginalUnit P old a ha := h₂.1.2.2.2.2.1.1.2.1
    have hu {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
        HasSameRootedOriginalUnit P pick a ha ↔ HasSameRootedOriginalUnit P old a ha :=
      ⟨fun _ => original a ha, fun _ => units a ha⟩
    have hc (Λ : ℂ) {ι α : Type} (Q : IndependentOperatorTuple ι) (x : MPt → MPt)
        (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x) :
        HasSameRootedIndependentCounitAt P pick Λ Q x R ↔
        HasSameRootedIndependentCounitAt P old Λ Q x R :=
      ⟨transfer pick (@old.finite) h₂.1.1.1 (@original) Λ Q x R,
        transfer old (@run) h₂.1.1.1 (@units) Λ Q x R⟩
    refine ⟨?_,h₂.2.1,h₂.2.2.1,?_,h₂.2.2.2.2.1,h₂.2.2.2.2.2.1,h₂.2.2.2.2.2.2.1,
      h₂.2.2.2.2.2.2.2.1,h₂.2.2.2.2.2.2.2.2.1,?_,h₂.2.2.2.2.2.2.2.2.2.2.1,?_,?_⟩
    · have w := h₂.1
      have full := w.2.2.2.2
      refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, ⟨⟨full.1.1.1, ?_⟩, full.1.2⟩,
        full.2.1,full.2.2.1,?_⟩
      · have g := full.1.1.2
        refine ⟨@units,fun Λ a ha => units _ (sameRootedSingleInput Λ a ha),?_,?_,?_⟩
        · intro Λ ι α Q x R hQ hx st ang flat
          exact (hc Λ Q x R).mpr (g.2.2.1 Λ ι α Q x R hQ hx st ang flat)
        · intro k ι V E U C α δ _ _ _ _ _ _ _ a Tin R D L O sites B u hu'
          obtain ⟨m1,m2,m3,K,m4,m5,m6,m7,m8⟩ := g.2.2.2.1 B u hu'
          exact ⟨m1,m2,m3,K,m4,m5,m6,m7,(hc _ _ _ _).mpr m8⟩
        · intro ι Λ Q G
          obtain ⟨A,anchor,α,R,h1,h2,h3,h4,h5,h6,h7,h8⟩ := g.2.2.2.2 G
          exact ⟨A,anchor,α,R,h1,h2,h3,h4,h5,h6,h7,(hc _ _ _ _).mpr h8⟩
      · simp only [hc]
        exact full.2.2.2
    · simp only [D_9_12_original_selections_at_v2_projective_v1,hc]
      exact h₂.2.2.2.1
    · simp only [Thm912FixedGeometricRootAtV1,hc]
      exact h₂.2.2.2.2.2.2.2.2.2.1
    · simp only [Thm912CommonRegenerationAtV1,Thm912RegenerationOnV1,hu]
      exact h₂.2.2.2.2.2.2.2.2.2.2.2.1
    · simp only [Thm912RegenerationOnV1,hu]
      exact h₂.2.2.2.2.2.2.2.2.2.2.2.2
  · intro k a ha
    obtain ⟨h1,h2,h3,h4,h5,h6,_,h8⟩ := units a ha
    have all (req : SameSourceAnalyticRequest P a) :
        SameRootedClockSkyAnalyticSpec (run a ha).2 req (old.analytic a ha req) := by
      obtain ⟨J,ℓ,L,K,Cc,hW,hJ,hT,hN,hS,_,hB⟩ := tracedRootedSourceNormalizationSpec src a ha req
      obtain ⟨_,_,_,_,_,_,_,same,_⟩ := h8 req
      exact ⟨J,ℓ,L,K,Cc,hW,hJ,hT,hN,hS,same,hB⟩
    exact ⟨⟨h1,h2,h3,h4,h5,h6,fun req =>
      ⟨old.analytic a ha req,tracedRootedSourceClock src a ha req,all req⟩⟩,
      fun req => ⟨all req,tracedRootedSourceClock src a ha req,
        fun win => tracedRootedSourceOverlapSpec src a ha req win⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
