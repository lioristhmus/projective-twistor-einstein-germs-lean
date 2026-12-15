module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_tagged_operator_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

private lemma phase_one_continuous : Continuous (fun x : P9Pt => f1ContactToPhase x 1) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 4
  · fin_cases i
    · exact continuous_const
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 2)
      exact continuous_const.mul (continuous_apply 2)
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 3)
      exact continuous_const.mul (continuous_apply 3)

private lemma h4c2_f1ContactToPhase_phaseToContact_overlap {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])


private lemma h4c2_f1PhaseToContact_smul_overlap (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_overlap (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_continuousOn_f1PhaseToContact_overlap :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private theorem h4c2_f1PhaseToContact_contactToPhase_overlap (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


theorem S_h_4c2c_fixed_roundtrip_tagged_operator_atlas_v1_v1
    (hRestrict : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hWhole : T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1)
    (hGeom : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    (hTrans : T_holo_atlas_same_trans) :
    T_h_4c2c_fixed_roundtrip_tagged_operator_atlas_v1 := by
  classical
  intro Lam m n O I rho E phi psi h g k l C D hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ
    Φ Ψ A B X Y hParents Patch hPatch tag ref mid U lift
  have hRead := hWhole O I h g k l hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ
  have hIcal : IsCalibratedAffineObject Lam D := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSky := hIcal.1.2.2.2.self_of_nhds
  have hBackGeom := (hGeom hI hO hg).1
  obtain ⟨W1,hW1,_,hModI,_⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStdI := hModI 0 (mem_of_mem_nhds hW1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSkyImage⟩ := hCalh
  obtain ⟨r1,r2,hImage⟩ := hSkyImage.self_of_nhds
  have hPoint : ∀ b a d z, AtlasInChart O.OY (O.Q 0 a d z) b →
      let q := f1ContactToPhase (atlasCoord O.phiY (O.Q 0 a d z) b) 1
      ∃ c, q ∈ X b c ∧ f1PhaseToContact (Ψ c b q) ∈ Patch c := by
    intro b a d z hb
    let a' := (r1 a z.1).1
    let d' := (r2 d z.2).1
    let z' := ((r1 a z.1).2, (r2 d z.2).2)
    obtain ⟨c,ha,hd,hc⟩ := hStdI.2.2.2.1 a' d' z'
    let τ := I.modPatch c
    let zc := p1p1Coord (a',d') τ z'
    let r := I.Q 0 τ.1 τ.2 zc
    have hSame : P1P1Same a' d' z' τ.1 τ.2 zc := h4c1_p1p1Same_coord (a',d') τ z' ha hd
    have hRel := hSky.1 _ _ _ _ _ _ hSame
    have hF : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f (O.Q 0 a d z) r := by
      have hActual : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f
          (O.Q 0 a d z) (I.Q (h.base 0) a' d' z') := (hImage a d z).1
      rw [h0] at hActual
      obtain ⟨p,hp,hs,ht⟩ := hActual
      exact ⟨p,hp,hs,hTrans hIcal.1.1 ht hRel⟩
    have hAtPt := hRead b c a d z τ.1 τ.2 zc hb hc hF
    have hPt := hAtPt.2.2.2.2 1 one_ne_zero
    refine ⟨c,hPt.1,?_⟩
    change f1PhaseToContact (opCompPhaseMap I g c b
      (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 a d z) b) 1)) ∈ Patch c
    rw [hPt.2.2.2,h4c2_f1PhaseToContact_contactToPhase_overlap _
      (mul_ne_zero (inv_ne_zero hAtPt.2.1) one_ne_zero)]
    exact ((hPatch c).2 τ.1 τ.2 zc hc).2 ⟨fun e => (e rfl).elim,fun e => (e rfl).elim⟩
  obtain ⟨W0, hW0, _, hMod, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCov : h4c2c_chartsCoverSky O 0 ref U := by
    intro a b z
    obtain ⟨i,ha,hb,hi⟩ := (hMod 0 (mem_of_mem_nhds hW0)).2.2.2.1 a b z
    let τ := O.modPatch i
    let w := p1p1Coord (a,b) τ z
    obtain ⟨j,hj⟩ := hPoint i τ.1 τ.2 w hi
    let k : Fin (m * n) := (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)) (i,j)
    have hk : tag k = (i,j) := Equiv.symm_apply_apply _ _
    have hRef : ref k = i := congrArg Prod.fst hk
    have hMid : mid k = j := congrArg Prod.snd hk
    refine ⟨k,?_⟩
    rw [hRef]
    exact ⟨ha,hb,hi, by
      change f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 w) i) 1 ∈ X (ref k) (mid k) ∧
        f1PhaseToContact (Ψ (mid k) (ref k) (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 τ.1 τ.2 w) i) 1)) ∈ Patch (mid k)
      rw [hRef,hMid]
      exact hj⟩
  have hSub : ∀ a, U a ⊆ O.UY (ref a) := by
    intro a x hx
    have hx' := hParents (ref a) (mid a)
    have hxU : f1ContactToPhase x 1 ∈ X (ref a) (mid a) ∧
        f1PhaseToContact (Ψ (mid a) (ref a) (f1ContactToPhase x 1)) ∈ Patch (mid a) := hx
    have hX := hxU.1
    have hUO : f1ContactToPhase x 1 ∈ O.UOp (ref a) := (hx'.2.2.1 hX).1
    have hY := (hO.2.2.2.2.1 (ref a)).2 hUO
    have he : f1PhaseToContact (f1ContactToPhase x 1) = x := by
      ext i
      fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase]
    rwa [he] at hY
  have hSector : ∀ b c, MapsTo (Ψ c b) (X b c) f1ConicSector := by
    intro b c q hq
    have hy := (hParents b c).2.2.2.2.1 hq
    exact (hI.2.2.2.2.1 c).1 ((hParents b c).2.2.2.1 hy).1
  have hOpen : ∀ a, IsOpen (U a) := by
    intro a
    let B := (fun y : P9Pt => f1ContactToPhase y 1) ⁻¹' X (ref a) (mid a)
    have hOpenB : IsOpen B := (hParents (ref a) (mid a)).1.preimage phase_one_continuous
    have hCont : ContinuousOn (Ψ (mid a) (ref a)) (X (ref a) (mid a)) :=
      (hBackGeom (mid a) (ref a)).2.2.1.mono (hParents (ref a) (mid a)).2.2.1
    have hCont' : ContinuousOn (fun q => f1PhaseToContact (Ψ (mid a) (ref a) q))
        (X (ref a) (mid a)) := h4c2_continuousOn_f1PhaseToContact_overlap.comp hCont (hSector _ _)
    have hP : ContinuousOn (fun y : P9Pt =>
        f1PhaseToContact (Ψ (mid a) (ref a) (f1ContactToPhase y 1))) B :=
      hCont'.comp phase_one_continuous.continuousOn (fun _ h => h)
    exact hP.isOpen_inter_preimage hOpenB (hPatch (mid a)).1
  obtain ⟨Q,hOY,_,_,_,hC,hOp,hAssoc,hAct,hTau⟩ := hRestrict Lam (Fin m) (m * n) O ref U hO
    hOpen hSub hCov
  have hLift : ∀ a, ∀ q ∈ lift (Q.object.UY a),
      q ∈ X (ref a) (mid a) ∧ f1PhaseToContact (Ψ (mid a) (ref a) q) ∈ Patch (mid a) := by
    intro a q hq
    have hy : f1PhaseToContact q ∈ Q.object.UY a := hq.2
    rw [Q.chart] at hy
    let q1 := f1ContactToPhase (f1PhaseToContact q) 1
    have hY : q1 ∈ X (ref a) (mid a) ∧ f1PhaseToContact (Ψ (mid a) (ref a) q1) ∈ Patch (mid a) := hy
    have hq1 : (q1.1, (q.2 0) • q1.2) = q := by
      dsimp only [q1]
      rw [h4c2_f1ContactToPhase_smul_overlap,mul_one,h4c2_f1ContactToPhase_phaseToContact_overlap hq.1]
    have hm := (hParents (ref a) (mid a)).2.1 _ hY.1 _ hq.1
    rw [hq1] at hm
    refine ⟨hm,?_⟩
    change f1PhaseToContact (opCompPhaseMap I g (mid a) (ref a) q) ∈ Patch (mid a)
    rw [← hq1,(hBackGeom (mid a) (ref a)).2.2.2.1 q1
      ((hParents (ref a) (mid a)).2.2.1 hY.1) (q.2 0) hq.1,
      h4c2_f1PhaseToContact_smul_overlap _ hq.1]
    exact hY.2
  exact ⟨Q,fun a q hq => (hLift a q hq).1,hOY,hC,hOp,hAssoc,hAct,hTau,fun a =>
    ⟨fun _ hq => (hParents (ref a) (mid a)).2.2.2.2.1 (hLift a _ hq).1,
     fun q hq => ⟨(hParents (ref a) (mid a)).2.2.2.2.2 q (hLift a q hq).1,(hLift a q hq).2⟩⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
