module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_joint_scalar_tower_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_normalized_scalar_graph_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_adjacent_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_cech_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_lifted_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_joint_correction_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_collar_support_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric

private theorem moserTower_joint_mono (liftedCorr : T_5_moser_lifted_correction_v1)
    {n : ℕ} {C : GenerationStage n} {f : SpatialFiniteScalarFamily n} {U V : Set MPt} {r R : ℝ}
    (h : IsJointNormalizedFiniteScalarFamilyOn C f V R) (inc : U ⊆ V) (hr : 1 < r) (shrink : r < R) :
    IsJointNormalizedFiniteScalarFamilyOn C f U r := by
  refine ⟨fun i m => (h.hol i m).mono
    (fun _ y => ⟨inc y.1, liftedCorr.1 shrink.le y.2⟩), ?_⟩
  intro x hx
  have old := h.normalized x (inc hx)
  exact ⟨fun i m => (old.hol i m).mono (liftedCorr.1 shrink.le),
    fun σ τ p hp => old.action σ τ p (liftedCorr.2.1 hr shrink hp), old.four⟩

private theorem moserTower_inductionStep_on
    (normPrim : T_5_normalized_scalar_graph_primitive)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    (liftedCorr : T_5_moser_lifted_correction_v1)
    (jointCorr : T_5_moser_joint_correction_data_v1)
    (collarSupp : T_5_moser_scalar_collar_support_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (b : GenerationParam k) (hb : b ∈ a.base)
    (n : ℕ) :
    let B := E.stage n b
    let C := E.stage (n + 1) b
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧
      ∀ r R : ℝ, 1 < r → r < R → R ≤ R₀ →
        ∀ U : Set MPt, IsOpen U → U ⊆ ball (0 : MPt) δ →
        ∀ f : SpatialFiniteScalarFamily n,
          (∀ i, JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2)
            (U ×ˢ finiteScalarDirectionDomain R)) →
          (∀ x ∈ U, IsNormalizedFiniteScalarFamilyOn B (fun i => f i x) x R) →
          (∀ x ∈ U, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
            jetTruncVec n (fun ε => finiteTrialScalarImage B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p)) =
            jetTruncVec n (fun ε => finiteTrialScalarTarget B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p))) →
          ∃ f' : SpatialFiniteScalarFamily (n + 1),
            (∀ i, JetHolomorphicOn (n + 1) (fun y : MPt × K5Dir => f' i y.1 y.2)
              (U ×ˢ finiteScalarDirectionDomain r)) ∧
            ∀ x ∈ U,
              IsNormalizedFiniteScalarFamilyOn C (fun i => f' i x) x r ∧
              (∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
                f' (false, false) x q = jetCoeffLift n (f (false, false) x q)) ∧
              ∀ i q, restriction n (f' i x q) = f i x q := by
  intro B C
  obtain ⟨δ, R₀, pos, big, collar⟩ := collarSupp.2.2.2 run b hb n
  refine ⟨δ, R₀, pos, big, ?_⟩
  intro r R hr shrink bound U openU inside f hol normalized previous
  have hR : 1 < R := hr.trans shrink
  let F := fun x : MPt => finiteTrialScalarOfLower (fun i => f i x)
  let residual := fun σ τ x p => finiteTrialScalarResidual n C (F x) σ τ p
  have keep (x : MPt) (hx : x ∈ U) (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
      finiteTrialScalarGraph (F x) σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap :=
    (collar R hR bound x (inside hx) (fun i => f i x) (normalized x hx) σ τ p hp).2.1
  have source := run.1.2.2.2 b hb
  have stage : IsFiniteContactStage C := source.1 (n + 1)
  have flatC (i j : K5Chart) (z : P9Pt) (hz : z ∈ C.overlap i j) :
      stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z :=
    funext fun d => adjRest.2.2.2.2.2.2.1 run (n + 1) b hb i j z hz d
  have trial (x : MPt) (hx : x ∈ U) :
      IsFiniteTrialScalarOn n C (F x) R ∧ IsP1P1Cocycle1 1 1 R (fun σ τ => residual σ τ x) := by
    have data := trialCech.2.2.2.2 run b hb n (fun i => f i x) R hR
      (normalized x hx).hol (keep x hx) (previous x hx)
    exact ⟨data.1, data.2.2⟩
  have joint : IsP1P1Family1 U R residual :=
    jointCorr.2.1 B C stage f U openU R hR hol flatC keep
  obtain ⟨g, regular, equation, zero⟩ := normPrim U openU R r hr
    shrink residual joint (fun x hx => (trial x hx).2)
  refine ⟨finiteJointScalarCorrectHighest f g,
    fun i => jointCorr.2.2.2 f g U shrink.le hol regular i, ?_⟩
  intro x hx
  let old := fun i => f i x
  let primitive := fun σ => g σ x
  have localHol := jointCorr.2.2.1 g regular hx
  have action (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r σ τ) :
      FiniteScalarFamilyActionAt C (finiteScalarCorrectHighest old primitive) σ τ p := by
    have wide := liftedCorr.2.1 hr shrink hp
    have edge := liftedCorr.2.2.2.2.2.2.1 C stage old R hR (trial x hx).1 flatC σ τ p wide
    exact liftedCorr.2.2.2.2.2.2.2 C stage old primitive r R hr shrink.le (normalized x hx).hol localHol
      flatC σ τ p hp edge (equation x hx σ τ p hp)
  refine ⟨⟨fun i => liftedCorr.2.2.2.1 old primitive shrink.le
    (normalized x hx).hol localHol i, action,
    liftedCorr.2.2.2.2.2.1 old primitive x (normalized x hx).four (zero x hx)⟩, ?_, ?_⟩
  · exact liftedCorr.2.2.2.2.1 old primitive (zero x hx)
  · exact liftedCorr.2.2.1 old primitive

private theorem moserTower_graphHistory
    (normPrim : T_5_normalized_scalar_graph_primitive)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    (liftedCorr : T_5_moser_lifted_correction_v1)
    (jointCorr : T_5_moser_joint_correction_data_v1)
    (collarSupp : T_5_moser_scalar_collar_support_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (b : GenerationParam k) (hb : b ∈ a.base)
    (N : ℕ)
    (base : ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∃ f : SpatialFiniteScalarFamily 0,
      IsJointNormalizedFiniteScalarFamilyOn (E.stage 0 b) f (ball (0 : MPt) δ) R)
    (full : ∀ m ≤ N, ∀ (f : FiniteScalarFamily m) (x : MPt) (R : ℝ), 1 < R →
      IsNormalizedFiniteScalarFamilyOn (E.stage m b) f x R → HasFiniteScalarGraphAction (E.stage m b) f R) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∃ F : (m : ℕ) → SpatialFiniteScalarFamily m,
      HasJointFiniteScalarGraphHistoryOn (fun m => E.stage m b) (ball (0 : MPt) δ) R N F := by
  revert full
  induction N with
  | zero =>
      intro full
      obtain ⟨δ, R, pos, wide, f, initial⟩ := base
      let F : (m : ℕ) → SpatialFiniteScalarFamily m :=
        fun m => if h : m = 0 then h.symm ▸ f else fun _ _ _ => 0
      have start : F 0 = f := by simp [F]
      have joint (m : ℕ) (hm : m ≤ 0) :
          IsJointNormalizedFiniteScalarFamilyOn (E.stage m b) (F m) (ball (0 : MPt) δ) R := by
        have eq : m = 0 := Nat.eq_zero_of_le_zero hm
        subst m
        rw [start]
        exact initial
      refine ⟨δ, R, pos, wide, F, ⟨joint, ?_, ?_⟩⟩
      · intro m hm x hx
        exact full m hm (fun i => F m i x) x R wide ((joint m hm).normalized x hx)
      · intro m hm
        exact (Nat.not_lt_zero m hm).elim
  | succ n ih =>
      intro full
      obtain ⟨δ, R, pos, wide, F, history⟩ := ih (fun m hm => full m (hm.trans (Nat.le_succ n)))
      obtain ⟨η, S, positive, big, advance⟩ := moserTower_inductionStep_on
        normPrim adjRest trialCech liftedCorr jointCorr collarSupp run b hb n
      obtain ⟨s, hs, outer⟩ := exists_between (lt_min wide big)
      obtain ⟨r, hr, shrink⟩ := exists_between hs
      let ρ := min δ η
      let U := ball (0 : MPt) ρ
      have subOld : U ⊆ ball (0 : MPt) δ := ball_subset_ball (min_le_left _ _)
      have subNew : U ⊆ ball (0 : MPt) η := ball_subset_ball (min_le_right _ _)
      have sR : s < R := outer.trans_le (min_le_left R S)
      have sS : s ≤ S := outer.le.trans (min_le_right R S)
      have previous := moserTower_joint_mono liftedCorr (history.joint n le_rfl) subOld hs sR
      have graph (x : MPt) (hx : x ∈ U) : HasFiniteScalarGraphAction (E.stage n b) (fun i => F n i x) s :=
        full n (Nat.le_succ n) (fun i => F n i x) x s hs (previous.normalized x hx)
      obtain ⟨g, hol, preserved⟩ := advance r s hr shrink sS U isOpen_ball subNew (F n)
        previous.hol previous.normalized graph
      let G : (m : ℕ) → SpatialFiniteScalarFamily m :=
        fun m => if eq : m = n + 1 then eq.symm ▸ g else F m
      have past (m : ℕ) (hm : m ≤ n) : G m = F m := by
        have ne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hm)
        simp [G, ne]
      have last : G (n + 1) = g := by simp [G]
      have joint (m : ℕ) (hm : m ≤ n + 1) :
          IsJointNormalizedFiniteScalarFamilyOn (E.stage m b) (G m) U r := by
        by_cases older : m ≤ n
        · rw [past m older]
          exact moserTower_joint_mono liftedCorr (history.joint m older) subOld hr (shrink.trans sR)
        · have eq : m = n + 1 := le_antisymm hm (Nat.succ_le_of_lt (lt_of_not_ge older))
          subst m
          rw [last]
          exact ⟨hol, fun x hx => (preserved x hx).1⟩
      refine ⟨ρ, r, lt_min pos positive, hr, G, ⟨joint, ?_, ?_⟩⟩
      · intro m hm x hx
        exact full m hm (fun i => G m i x) x r hr ((joint m hm).normalized x hx)
      · intro m hm x hx
        by_cases older : m < n
        · rw [past m older.le, past (m + 1) (Nat.succ_le_of_lt older)]
          exact history.adjacent m older x (subOld hx)
        · have eq : m = n := le_antisymm (Nat.lt_succ_iff.mp hm) (le_of_not_gt older)
          subst m
          rw [past n le_rfl, last]
          exact (preserved x hx).2

private theorem moserTower_germTower
    (normPrim : T_5_normalized_scalar_graph_primitive)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    (liftedCorr : T_5_moser_lifted_correction_v1)
    (jointCorr : T_5_moser_joint_correction_data_v1)
    (collarSupp : T_5_moser_scalar_collar_support_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    (run : HasSec5ExecutionTranscript P a E) (b : GenerationParam k) (hb : b ∈ a.base)
    (δ₀ R₀ : ℝ) (pos₀ : 0 < δ₀) (wide₀ : 1 < R₀) (seed : SpatialFiniteScalarFamily 0)
    (base : IsJointNormalizedFiniteScalarFamilyOn (E.stage 0 b) seed (ball (0 : MPt) δ₀) R₀)
    (full : ∀ m, ∀ (f : FiniteScalarFamily m) (x : MPt) (R : ℝ), 1 < R →
      IsNormalizedFiniteScalarFamilyOn (E.stage m b) f x R → HasFiniteScalarGraphAction (E.stage m b) f R) :
    ∃ F : (n : ℕ) → JointFiniteScalarRepresentative (E.stage n b),
      (F 0).baseRadius = δ₀ ∧ (F 0).directionRadius = R₀ ∧ (F 0).scalar = seed ∧
      ∀ n, HasJointFiniteScalarRestriction (F n) (F (n + 1)) := by
  let initial : JointFiniteScalarRepresentative (E.stage 0 b) :=
    ⟨δ₀, R₀, pos₀, wide₀, seed, base, fun x hx => full 0 (fun i => seed i x) x R₀ wide₀ (base.normalized x hx)⟩
  have extend (n : ℕ) (lower : JointFiniteScalarRepresentative (E.stage n b)) :
      ∃ upper : JointFiniteScalarRepresentative (E.stage (n + 1) b),
        HasJointFiniteScalarRestriction lower upper := by
    obtain ⟨η, S, positive, wide, advance⟩ := moserTower_inductionStep_on
      normPrim adjRest trialCech liftedCorr jointCorr collarSupp run b hb n
    obtain ⟨s, hs, outer⟩ := exists_between (lt_min lower.wide wide)
    obtain ⟨r, hr, shrink⟩ := exists_between hs
    let ρ := min lower.baseRadius η
    let U := ball (0 : MPt) ρ
    have subLower : U ⊆ ball (0 : MPt) lower.baseRadius := ball_subset_ball (min_le_left _ _)
    have subUpper : U ⊆ ball (0 : MPt) η := ball_subset_ball (min_le_right _ _)
    have sR : s < lower.directionRadius := outer.trans_le (min_le_left _ _)
    have sS : s ≤ S := outer.le.trans (min_le_right _ _)
    have previous := moserTower_joint_mono liftedCorr lower.joint subLower hs sR
    have lowerAction (x : MPt) (hx : x ∈ U) :
        HasFiniteScalarGraphAction (E.stage n b) (fun i => lower.scalar i x) s :=
      full n (fun i => lower.scalar i x) x s hs (previous.normalized x hx)
    obtain ⟨f, hol, keeps⟩ := advance r s hr shrink sS U isOpen_ball subUpper lower.scalar
      previous.hol previous.normalized lowerAction
    have joint : IsJointNormalizedFiniteScalarFamilyOn (E.stage (n + 1) b) f U r :=
      ⟨hol, fun x hx => (keeps x hx).1⟩
    let upper : JointFiniteScalarRepresentative (E.stage (n + 1) b) :=
      ⟨ρ, r, lt_min lower.positive positive, hr, f, joint,
        fun x hx => full (n + 1) (fun i => f i x) x r hr (joint.normalized x hx)⟩
    exact ⟨upper, ⟨min_le_left _ _, shrink.trans sR, fun x hx => (keeps x hx).2.1,
      fun x hx => (keeps x hx).2.2⟩⟩
  let next (n : ℕ) (lower : JointFiniteScalarRepresentative (E.stage n b)) :=
    Classical.choose (extend n lower)
  let F : (n : ℕ) → JointFiniteScalarRepresentative (E.stage n b) := Nat.rec initial next
  have successor (n : ℕ) : F (n + 1) = next n (F n) := rfl
  refine ⟨F, rfl, rfl, rfl, ?_⟩
  intro n
  rw [successor]
  exact Classical.choose_spec (extend n (F n))

private theorem moserTower_localTrialNormalizedScalarStep
    (normPrim : T_5_normalized_scalar_graph_primitive)
    (trialScalar : T_5_moser_trial_scalar_v1)
    (flatRef : T_5_moser_flat_reference_cover_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    (liftedCorr : T_5_moser_lifted_correction_v1)
    (jointCorr : T_5_moser_joint_correction_data_v1)
    (collarSupp : T_5_moser_scalar_collar_support_v1)
    (n : ℕ) (B : GenerationStage n) (C : GenerationStage (n + 1))
    (lowerStage : IsFiniteContactStage B) (stage : IsFiniteContactStage C)
    (nested : ∀ i j, C.overlap i j ⊆ B.overlap i j)
    (point : ∀ i j z, z ∈ C.overlap i j → ∀ d,
      restriction n (C.point i j z d) = B.point i j z d)
    (flatB : ∀ i j z, z ∈ B.overlap i j → stagePointJetBody n (B.point i j z) = k5Transition i j z)
    (flatC : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody (n + 1) (C.point i j z) = k5Transition i j z) :
    ∃ δ R₀ : ℝ, 0 < δ ∧ 1 < R₀ ∧
      ∀ r R : ℝ, 1 < r → r < R → R ≤ R₀ →
        ∀ U : Set MPt, IsOpen U → U ⊆ ball (0 : MPt) δ →
        ∀ f : SpatialFiniteScalarFamily n,
          (∀ i, JetHolomorphicOn n (fun y : MPt × K5Dir => f i y.1 y.2)
            (U ×ˢ finiteScalarDirectionDomain R)) →
          (∀ x ∈ U, IsNormalizedFiniteScalarFamilyOn B (fun i => f i x) x R) →
          (∀ x ∈ U, ∀ σ τ p, p ∈ p1p1Overlap R σ τ →
            jetTruncVec n (fun ε => finiteTrialScalarImage B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p)) =
            jetTruncVec n (fun ε => finiteTrialScalarTarget B
              (finiteTrialScalarOfLower (fun i => f i x)) σ.swap τ.swap (ε, trialDirection p))) →
          ∃ f' : SpatialFiniteScalarFamily (n + 1),
            (∀ i, JetHolomorphicOn (n + 1) (fun y : MPt × K5Dir => f' i y.1 y.2)
              (U ×ˢ finiteScalarDirectionDomain r)) ∧
            ∀ x ∈ U,
              IsNormalizedFiniteScalarFamilyOn C (fun i => f' i x) x r ∧
              (∀ a b : Bool, let q : K5Dir := ![(if a then 1 else 0), (if b then 1 else 0)]
                f' (false, false) x q = jetCoeffLift n (f (false, false) x q)) ∧
              ∀ i q, restriction n (f' i x q) = f i x q := by
  obtain ⟨δ, R₀, pos, big, collar⟩ := collarSupp.2.2.1 C stage
  refine ⟨δ, R₀, pos, big, ?_⟩
  intro r R hr shrink bound U openU inside f hol normalized previous
  have hR : 1 < R := hr.trans shrink
  let F := fun x : MPt => finiteTrialScalarOfLower (fun i => f i x)
  let residual := fun σ τ x p => finiteTrialScalarResidual n C (F x) σ τ p
  have keep (x : MPt) (hx : x ∈ U) (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
      finiteTrialScalarGraph (F x) σ.swap (0, trialDirection p) ∈ C.overlap σ.swap τ.swap :=
    (collar R hR bound x (inside hx) (fun i => f i x)
      (flatRef.2.2.2.2.1 B _ x R hR flatB (normalized x hx))
      σ τ p hp).2.1
  have trial (x : MPt) (hx : x ∈ U) :
      IsFiniteTrialScalarOn n C (F x) R ∧ IsP1P1Cocycle1 1 1 R (fun σ τ => residual σ τ x) := by
    have data := trialScalar.2.2.2.2.2.2.2.2.2.2.2.2.2
      n C B stage lowerStage nested point flatC (fun i => f i x) R hR (normalized x hx).hol
      (keep x hx) (previous x hx)
    exact ⟨data, (trialCech.2.2.2.1 n C stage (F x) R hR data flatC).2⟩
  have joint : IsP1P1Family1 U R residual :=
    jointCorr.2.1 B C stage f U openU R hR hol flatC keep
  obtain ⟨g, regular, equation, zero⟩ := normPrim U openU R r hr
    shrink residual joint (fun x hx => (trial x hx).2)
  refine ⟨finiteJointScalarCorrectHighest f g,
    fun i => jointCorr.2.2.2 f g U shrink.le hol regular i, ?_⟩
  intro x hx
  let old := fun i => f i x
  let primitive := fun σ => g σ x
  have localHol := jointCorr.2.2.1 g regular hx
  have action (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap r σ τ) :
      FiniteScalarFamilyActionAt C (finiteScalarCorrectHighest old primitive) σ τ p := by
    have wide := liftedCorr.2.1 hr shrink hp
    have edge := liftedCorr.2.2.2.2.2.2.1 C stage old R hR (trial x hx).1 flatC σ τ p wide
    exact liftedCorr.2.2.2.2.2.2.2 C stage old primitive r R hr shrink.le (normalized x hx).hol localHol
      flatC σ τ p hp edge (equation x hx σ τ p hp)
  refine ⟨⟨fun i => liftedCorr.2.2.2.1 old primitive shrink.le
    (normalized x hx).hol localHol i, action,
    liftedCorr.2.2.2.2.2.1 old primitive x (normalized x hx).four (zero x hx)⟩, ?_, ?_⟩
  · exact liftedCorr.2.2.2.2.1 old primitive (zero x hx)
  · exact liftedCorr.2.2.1 old primitive

theorem S_5_moser_joint_scalar_tower_v1_v1
    (normPrim : T_5_normalized_scalar_graph_primitive)
    (adjRest : T_5_moser_adjacent_point_restriction_v1)
    (trialScalar : T_5_moser_trial_scalar_v1)
    (flatRef : T_5_moser_flat_reference_cover_v1)
    (trialCech : T_5_moser_trial_scalar_cech_v1)
    (liftedCorr : T_5_moser_lifted_correction_v1)
    (jointCorr : T_5_moser_joint_correction_data_v1)
    (collarSupp : T_5_moser_scalar_collar_support_v1) :
    T_5_moser_joint_scalar_tower_v1 :=
  ⟨moserTower_inductionStep_on normPrim adjRest trialCech liftedCorr jointCorr collarSupp,
   moserTower_graphHistory normPrim adjRest trialCech liftedCorr jointCorr collarSupp,
   moserTower_germTower normPrim adjRest trialCech liftedCorr jointCorr collarSupp,
   moserTower_localTrialNormalizedScalarStep normPrim trialScalar flatRef trialCech liftedCorr
     jointCorr collarSupp⟩

end ProjectiveTwistorEinsteinGerms.Cards
