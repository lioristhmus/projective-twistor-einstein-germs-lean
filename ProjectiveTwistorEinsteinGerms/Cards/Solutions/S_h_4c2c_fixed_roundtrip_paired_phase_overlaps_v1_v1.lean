module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_paired_phase_overlaps_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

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

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩


private lemma pullback_atlas_same {ι κ ν : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    (R S : IndependentOperatorTuple ν) (outer : ν → ι) (mid : ν → κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {spin : FullSpinGroup.Spin} {k : ι → κ → F1ZSym → F1ZSym}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hh : h4c2cIsQuantizedOperatorArrow O I rho E phi psi h spin k)
    (hIn : ∀ a b, R.OY a b = {x ∈ O.OY (outer a) (outer b) |
      x ∈ R.UY a ∧ O.phiY (outer a) (outer b) x ∈ R.UY b} ∧
      R.phiY a b = O.phiY (outer a) (outer b))
    (hOut : ∀ a b, S.OY a b = {y ∈ I.OY (mid a) (mid b) |
      y ∈ S.UY a ∧ I.phiY (mid a) (mid b) y ∈ S.UY b} ∧
      S.phiY a b = I.phiY (mid a) (mid b))
    (a b : ν) (q q' : F1PhasePt)
    (hy : q ∈ opCompDtgt O I h (outer a) (mid a))
    (hy' : q' ∈ opCompDtgt O I h (outer b) (mid b))
    (hx : f1PhaseToContact (opCompPhaseMap O h (outer a) (mid a) q) ∈ R.UY a)
    (hx' : f1PhaseToContact (opCompPhaseMap O h (outer b) (mid b) q') ∈ R.UY b)
    (hs : AtlasSame S.OY S.phiY (a,f1PhaseToContact q) (b,f1PhaseToContact q')) :
    AtlasSame R.OY R.phiY (a,f1PhaseToContact (opCompPhaseMap O h (outer a) (mid a) q))
      (b,f1PhaseToContact (opCompPhaseMap O h (outer b) (mid b) q')) := by
  have hOCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt := hOCal.1.1
  have hMap := hh.1.2.2.2.2.2.2.2.1
  let y := f1PhaseToContact q
  let y' := f1PhaseToContact q'
  let x := atlasCoord O.phiY (h.fInv (mid a,y)) (outer a)
  let x' := atlasCoord O.phiY (h.fInv (mid b,y')) (outer b)
  have hIrel : AtlasSame I.OY I.phiY (mid a,y) (mid b,y') := by
    have hm : y ∈ S.OY a b := hs.1
    rw [(hOut a b).1] at hm
    have heq : S.phiY a b y = y' := hs.2
    rw [(hOut a b).2] at heq
    exact ⟨hm.1,heq⟩
  have hMapRel := hMap.1 (mid a,y) (mid b,y') hy.2.1 hy'.2.1 hIrel
  have hOa : AtlasSame O.OY O.phiY (h.fInv (mid a,y)) (outer a,x) := ⟨hy.2.2.1,rfl⟩
  have hOb : AtlasSame O.OY O.phiY (h.fInv (mid b,y')) (outer b,x') := ⟨hy'.2.2.1,rfl⟩
  have hOrel := ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hOa)
    (ar_atlasSame_trans hAt hMapRel hOb)
  have hContact : ∀ a q, q ∈ opCompDtgt O I h (outer a) (mid a) →
      f1PhaseToContact (opCompPhaseMap O h (outer a) (mid a) q) =
        atlasCoord O.phiY (h.fInv (mid a,f1PhaseToContact q)) (outer a) := by
    intro a q hq
    have hsec := (hO.2.2.2.2.1 (outer a)).1 hq.2.2.2
    change h.unit (outer a) (mid a) (atlasCoord O.phiY (h.fInv (mid a,f1PhaseToContact q)) (outer a)) *
      q.2 0 ≠ 0 at hsec
    exact contact_phase_recovers _ hsec
  change f1PhaseToContact (opCompPhaseMap O h (outer a) (mid a) q) ∈ R.UY a at hx
  rw [hContact a q hy] at hx
  rw [hContact b q' hy'] at hx'
  rw [hContact a q hy,hContact b q' hy']
  refine ⟨?_,?_⟩
  · change x ∈ R.OY a b
    rw [(hIn a b).1]
    refine ⟨hOrel.1,hx,?_⟩
    have heq : O.phiY (outer a) (outer b) x = x' := hOrel.2
    rw [heq]
    exact hx'
  · change R.phiY a b x = x'
    rw [(hIn a b).2]
    exact hOrel.2

theorem S_h_4c2c_fixed_roundtrip_paired_phase_overlaps_v1_v1 :
    T_h_4c2c_fixed_roundtrip_paired_phase_overlaps_v1 := by
  intro Lam ι κ ν O I R S outer mid rho E phi psi h g k l hO hI hR hS hh hg L H G
    hPair hRcontact hScontact hOOp hO3Op hO4Op hDouble hTriple hQuad
  let C := opToCalibratedAffine S
  have hC : IsCalibratedAffineObject Lam C := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 S.UY S.OY S.phiY := hC.1.1
  have hG : ∀ a b q q', q ∈ L (S.UY a) → q' ∈ L (S.UY b) →
      AtlasSame S.OY S.phiY (a,f1PhaseToContact q) (b,f1PhaseToContact q') →
      AtlasSame R.OY R.phiY (a,f1PhaseToContact (G a q)) (b,f1PhaseToContact (G b q')) := by
    intro a b q q' hq hq' hs
    exact pullback_atlas_same R S outer mid hO hh hRcontact hScontact a b q q'
      ((hPair a).2.1 hq) ((hPair b).2.1 hq') ((hPair a).2.2.2.1 hq).2 ((hPair b).2.2.2.1 hq').2 hs
  have hH : ∀ a b q q', q ∈ L (R.UY a) → q' ∈ L (R.UY b) →
      AtlasSame R.OY R.phiY (a,f1PhaseToContact q) (b,f1PhaseToContact q') →
      AtlasSame S.OY S.phiY (a,f1PhaseToContact (H a q)) (b,f1PhaseToContact (H b q')) := by
    intro a b q q' hq hq' hs
    exact pullback_atlas_same S R mid outer hI hg hScontact hRcontact a b q q'
      ((hPair a).1 hq) ((hPair b).1 hq') ((hPair a).2.2.1 hq).2 ((hPair b).2.2.1 hq').2 hs
  have hActive : ∀ a b, (S.OY a b).Nonempty → (R.OY a b).Nonempty := by
    intro a b h
    obtain ⟨y,hy⟩ := h
    let z := S.phiY a b y
    let q := f1ContactToPhase y 1
    let q' := f1ContactToPhase z 1
    have heq : f1PhaseToContact q = y := contact_phase_recovers _ one_ne_zero
    have heq' : f1PhaseToContact q' = z := contact_phase_recovers _ one_ne_zero
    have hq : q ∈ L (S.UY a) := ⟨one_ne_zero,by rw [heq]; exact (hAt.2.1 a b).2 hy⟩
    have hq' : q' ∈ L (S.UY b) := ⟨one_ne_zero,by
      rw [heq']
      exact (hAt.2.1 b a).2 (hAt.2.2.2.2.1 _ _ hy)⟩
    have hs : AtlasSame S.OY S.phiY (a,f1PhaseToContact q) (b,f1PhaseToContact q') := by
      rw [heq,heq']
      exact ⟨hy,rfl⟩
    exact ⟨_,(hG a b q q' hq hq' hs).1⟩
  have old2 : ∀ a b (q : F1PhasePt), q ∈ L (S.UY a) → (S.OY a b).Nonempty →
      q ∈ I.OOp (mid a) (mid b) := by
    intro a b q hq hb
    have h := hDouble a b (hActive a b hb) ((hPair a).2.2.2.1 hq)
    rwa [(hPair a).2.2.2.2 q hq] at h
  have old3 : ∀ a b c (q : F1PhasePt), q ∈ L (S.UY a) → (S.OY a b).Nonempty →
      (S.OY a c).Nonempty → q ∈ I.O3Op (mid a) (mid b) (mid c) := by
    intro a b c q hq hb hc
    have h := hTriple a b c (hActive a b hb) (hActive a c hc) ((hPair a).2.2.2.1 hq)
    rwa [(hPair a).2.2.2.2 q hq] at h
  have old4 : ∀ a b c d (q : F1PhasePt), q ∈ L (S.UY a) → (S.OY a b).Nonempty →
      (S.OY a c).Nonempty → (S.OY a d).Nonempty → q ∈ I.O4Op (mid a) (mid b) (mid c) (mid d) := by
    intro a b c d q hq hb hc hd
    have h := hQuad a b c d (hActive a b hb) (hActive a c hc) (hActive a d hd)
      ((hPair a).2.2.2.1 hq)
    rwa [(hPair a).2.2.2.2 q hq] at h
  have hS2 : ∀ a b, S.OOp a b = L (S.OY a b) := by
    intro a b
    rw [hOOp a b]
    ext q
    exact ⟨fun h => ⟨(hI.2.2.2.2.1 (mid a)).1 ((hI.1.2.1 (mid a) (mid b)).2.2 h.1),h.2⟩,
      fun h => ⟨old2 a b q ⟨h.1,(hAt.2.1 a b).2 h.2⟩ ⟨_,h.2⟩,h.2⟩⟩
  have hS3 : ∀ a b c, S.O3Op a b c = L (S.OY a b ∩ S.OY a c) := by
    intro a b c
    rw [hO3Op a b c,hS2 a b,hS2 a c,hS2 b c]
    ext q
    constructor
    · intro h
      exact ⟨h.2.1.1,h.2.1.2,h.2.2.2.2⟩
    · intro h
      have hz := transition_of_phase_lift C hC h.1 h.2.1
      have hb_c := overlap_after_transition C hC h.2.1 h.2.2
      refine ⟨old3 a b c q ⟨h.1,(hAt.2.1 a b).2 h.2.1⟩ ⟨_,h.2.1⟩ ⟨_,h.2.2⟩,
        ⟨h.1,h.2.1⟩,⟨hz.1,?_⟩,⟨h.1,h.2.2⟩⟩
      change f1PhaseToContact (f1ContactSymplect (C.phi a b) (C.c a b) q) ∈ S.OY b c
      rwa [hz.2]
  have hS4 : ∀ a b c d, S.O4Op a b c d = L (S.OY a b ∩ S.OY a c ∩ S.OY a d) := by
    intro a b c d
    rw [hO4Op a b c d,hS3 a b c,hS3 a c d,hS3 a b d,hS3 b c d]
    ext q
    constructor
    · intro h
      exact ⟨h.2.1.1,⟨h.2.1.2.1,h.2.1.2.2⟩,h.2.2.1.2.2⟩
    · rintro ⟨hs,⟨hab,hac⟩,had⟩
      have hz := transition_of_phase_lift C hC hs hab
      have hbc := overlap_after_transition C hC hab hac
      have hbd := overlap_after_transition C hC hab had
      refine ⟨old4 a b c d q ⟨hs,(hAt.2.1 a b).2 hab⟩ ⟨_,hab⟩ ⟨_,hac⟩ ⟨_,had⟩,
        ⟨hs, hab, hac⟩,⟨hs, hac, had⟩,⟨hs, hab, had⟩,⟨hz.1,?_⟩⟩
      change f1PhaseToContact (f1ContactSymplect (C.phi a b) (C.c a b) q) ∈ S.OY b c ∩ S.OY b d
      rw [hz.2]
      exact ⟨hbc,hbd⟩
  exact ⟨hH,hG,hS2,hS3,hS4⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
