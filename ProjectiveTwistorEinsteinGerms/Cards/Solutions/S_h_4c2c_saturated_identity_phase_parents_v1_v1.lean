module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_saturated_identity_phase_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private lemma contact_phase_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma transition_of_phase_lift {ι : Type} (C : CalibratedAffineTuple ι) {Lam : ℂ}
    (hC : IsCalibratedAffineObject Lam C) {a b : ι} {q : F1PhasePt}
    (ht : q ∈ f1ConicSector) (hqab : f1PhaseToContact q ∈ C.O a b) :
    let z := f1ContactSymplect (C.phi a b) (C.c a b) q
    z ∈ f1ConicSector ∧
    f1PhaseToContact z = C.phi a b (f1PhaseToContact q) := by
  have hAt := hC.1.1
  have hCon := hC.1.2.1
  have hc : C.c a b (f1PhaseToContact q) ≠ 0 := by
    intro h0
    have h := hCon.1.2.2 a b a _ hqab (hAt.2.2.2.2.1 _ _ hqab)
    rw [h0, mul_zero, hCon.1.2.1 a _ ((hAt.2.1 a b).2 hqab)] at h
    exact one_ne_zero h.symm
  have hu : (C.c a b (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) ht
  refine ⟨?_, contact_phase_recovers _ hu⟩
  exact hu

private lemma overlap_after_transition {ι : Type} (C : CalibratedAffineTuple ι) {Lam : ℂ}
    (hC : IsCalibratedAffineObject Lam C) {a b c : ι} {y : P9Pt}
    (hab : y ∈ C.O a b) (hac : y ∈ C.O a c) :
    C.phi a b y ∈ C.O b c := by
  have hAt := hC.1.1
  have hba := hAt.2.2.2.2.1 a b hab
  have hinv := hAt.2.2.2.2.2.1 a b y hab
  exact (hAt.2.2.2.2.2.2.1 b a c _ hba (by rwa [hinv])).1

theorem S_h_4c2c_saturated_identity_phase_parents_v1_v1 :
    T_h_4c2c_saturated_identity_phase_parents_v1 := by
  intro Lam ι O hO lift h χ h2 h3 h4
  let C := opToCalibratedAffine O
  have hCal : IsCalibratedAffineObject Lam C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt := hCal.1.1
  have hCont := hCal.1.2.1
  have hPhase : ∀ a b q, f1PhaseToContact q ∈ O.OY b a →
      opCompPhaseMap O h a b q = χ b a q := by
    intro a b q hq
    have hc : O.cY a b (O.phiY b a (f1PhaseToContact q)) * O.cY b a (f1PhaseToContact q) = 1 :=
      (hCont.1.2.2 b a b _ hq (hAt.2.2.2.2.1 _ _ hq)).trans
        (hCont.1.2.1 b _ ((hAt.2.1 b a).2 hq))
    have hInv := eq_inv_of_mul_eq_one_left hc
    simp only [opCompPhaseMap,χ,f1ContactSymplect,h,idCalibratedAffineHom,opToCalibratedAffine,
      id_eq,atlasCoord]
    rw [hInv]
  have hCov : ∀ a b, opCompDtgt O O h a b = O.OOp b a := by
    intro a b
    ext q
    constructor
    · intro hq
      rw [h2 b a]
      exact ⟨(hO.2.2.2.2.1 b).1 hq.1,hq.2.2.1⟩
    · intro hq
      have hq' : q ∈ lift (O.OY b a) := h2 b a ▸ hq
      refine ⟨(hO.1.2.1 b a).2.2 hq,(hAt.2.1 b a).2 hq'.2,hq'.2,?_⟩
      rw [hPhase a b q hq'.2]
      exact (hO.1.2.1 a b).2.2 ((hO.2.2.2.2.2.1 b a).2 hq)
  refine ⟨fun a b => ⟨hCov a b,fun q hq => hPhase a b q (h2 b a ▸ hq).2⟩,?_,?_,?_,?_⟩
  · intro a a' b b' q hq
    have hq' : q ∈ lift (O.OY b b') := h2 b b' ▸ hq.1
    have h1 : f1PhaseToContact q ∈ O.OY b a := hq.2.2.2.1
    have h2' : O.phiY b b' (f1PhaseToContact q) ∈ O.OY b' a' := hq.2.2.2.2.1
    exact ⟨hq'.1,⟨hq'.2,h1⟩,(hAt.2.2.2.2.2.2.1 b b' a' _ hq'.2 h2').1⟩
  · intro a a' a'' b b' b'' q hq
    have hq' : q ∈ lift (O.OY b b' ∩ O.OY b b'') := h3 b b' b'' ▸ hq.1
    have h1 : f1PhaseToContact q ∈ O.OY b a := hq.2.2.2.2.1
    have h2' : O.phiY b b' (f1PhaseToContact q) ∈ O.OY b' a' := hq.2.2.2.2.2.1
    have h3' : O.phiY b b'' (f1PhaseToContact q) ∈ O.OY b'' a'' := hq.2.2.2.2.2.2.1
    exact ⟨hq'.1,⟨⟨hq'.2,h1⟩,(hAt.2.2.2.2.2.2.1 b b' a' _ hq'.2.1 h2').1⟩,
      (hAt.2.2.2.2.2.2.1 b b'' a'' _ hq'.2.2 h3').1⟩
  · intro i j k
    rw [h3 i j k]
    ext q
    exact ⟨fun hq => ⟨hq.1,hq.2.1,overlap_after_transition C hCal hq.2.1 hq.2.2,hq.2.2⟩,
      fun hq => ⟨hq.1,hq.2.1,hq.2.2.2⟩⟩
  · intro i j k l
    rw [h4 i j k l,h3 i j k,h3 i k l,h3 i j l,h3 j k l]
    ext q
    constructor
    · intro hq
      have hqj := transition_of_phase_lift C hCal hq.1 hq.2.1.1
      have hk := overlap_after_transition C hCal hq.2.1.1 hq.2.1.2
      have hl := overlap_after_transition C hCal hq.2.1.1 hq.2.2
      refine ⟨⟨hq.1,hq.2.1⟩,⟨hq.1,hq.2.1.2,hq.2.2⟩,
        ⟨hq.1,hq.2.1.1,hq.2.2⟩,hqj.1,?_⟩
      change f1PhaseToContact (f1ContactSymplect (C.phi i j) (C.c i j) q) ∈ O.OY j k ∩ O.OY j l
      rw [hqj.2]
      exact ⟨hk,hl⟩
    · intro hq
      exact ⟨hq.1.1,hq.1.2,hq.2.1.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
