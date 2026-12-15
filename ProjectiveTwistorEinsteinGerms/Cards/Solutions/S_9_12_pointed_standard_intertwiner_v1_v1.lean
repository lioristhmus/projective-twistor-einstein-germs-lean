module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_standard_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_standard_moving_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/- Use the H.4 tube geometry and the standard module scalar action.
   On matched angular sets, transverse radii can shrink pointwise. -/

private lemma tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply (0 : Fin 3)).comp continuous_snd
  have hq : Continuous (fun pt : F1PhasePt => h3BaseQ pt) := continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  have hy0 : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) :=
    continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp continuous_fst)
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hp0
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hVo.preimage hq
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage hy0
  have hr1 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div hp0.continuousOn fun _ h => h)
  have hr2 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div hp0.continuousOn fun _ h => h)
  have h4 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Iio rTh) :=
    hr1.isOpen_inter_preimage h1 isOpen_Iio
  have h5 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Iio rTh) :=
    hr2.isOpen_inter_preimage h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ((({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      {pt | ‖pt.1 0‖ < rZ}) ∩ ({pt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Iio rTh)) ∩
      ({pt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [hEq]; exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro pt hpt c hc
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma tube_mono {V1 V2 : Set H3ModQ} {rZ1 rZ2 rTh1 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 :=
  fun _ h => ⟨h.1, hV h.2.1, h.2.2.1.trans_le hZ, h.2.2.2.1.trans_le hTh, h.2.2.2.2.trans_le hTh⟩

private theorem local_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]
        ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem joint_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v : E → OpModSec} {c : E → ℂ}
    (hc : AnalyticOnNhd ℂ c Ω) (hv : h4JointModuleFamilyV1 Ω V d v) :
    h4JointModuleFamilyV1 Ω V d (fun μ => opModSmul (c μ) (v μ)) := by
  refine ⟨fun μ hμ => local_smul (c μ) (hv.1 μ hμ),?_,?_⟩
  · intro r x hx
    exact ((hc x.1 hx.1).comp analyticAt_fst).mul (hv.2.1 r x hx)
  · intro K W hKc hK hWc hW
    obtain ⟨L,hL⟩ := hKc.exists_bound_of_continuousOn (hc.continuousOn.mono hK)
    obtain ⟨M,A,hM,hA,hvbd⟩ := hv.2.2 K W hKc hK hWc hW
    let L' := max L 0
    have hL' : 0 ≤ L' := le_max_right _ _
    have hLM := mul_nonneg hL' hM
    refine ⟨L' * M,A,hLM,hA,fun μ hμ => ⟨hLM,hA,?_⟩⟩
    intro r z hz
    have hb := (hvbd μ hμ).2.2 r z hz
    change ‖c μ * opModToH3Form d (v μ) r z.1 z.2‖ ≤ L' * M * A ^ r * (r.factorial : ℝ)
    rw [norm_mul]
    calc
      _ ≤ L' * (M * A ^ r * (r.factorial : ℝ)) :=
        mul_le_mul ((hL μ hμ).trans (le_max_left _ _)) hb (norm_nonneg _) hL'
      _ = _ := by ring

private theorem generator_analytic {V : Set H3ModQ} (hV : IsOpen V) :
    opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  have hs : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
    ext p
    have hvec : (![p.1 0,p.1 1] : H3ModQ) = p.1 := by ext i; fin_cases i <;> rfl
    simp only [opModToH3Set, h1SymbolCone, h3ConeDom, Set.mem_ofPred_eq, hvec]
  have hForm (r : ℕ) (p : H3ModPt) :
      h3ModPiece (opModToH3Form 0 opModGen0) r p = if r = 0 then 1 else 0 := by
    simp [h3ModPiece, opModToH3Form, opModGen0]
  refine ⟨?_,?_⟩
  · intro d hd p _
    simp [opModGen0,ne_of_gt hd]
  rw [hs]
  refine ⟨hV.prod isOpen_ne,?_,fun _ hp => hp.2,?_,?_⟩
  · intro p hp c hc
    exact ⟨hp.1,mul_ne_zero hc hp.2⟩
  · intro r
    refine ⟨?_,?_⟩
    · have he : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => if r = 0 then 1 else 0 :=
        funext (hForm r)
      rw [he]
      exact analyticOnNhd_const
    · intro p hp c hc
      rw [hForm,hForm]
      by_cases hr : r = 0 <;> simp [hr]
  · intro K _ _
    refine ⟨1,1,zero_le_one,zero_lt_one,?_⟩
    intro r p _
    change ‖h3ModPiece (opModToH3Form 0 opModGen0) r p‖ ≤ _
    rw [hForm]
    by_cases hr : r = 0
    · simp [hr]
    · simp [hr]

private lemma compact_bound {X : Type} [TopologicalSpace X] (f : X → ℕ → ℂ)
    {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ L ∈ 𝓝[K] x, ∃ M A : ℝ, 0 ≤ M ∧ 0 < A ∧
      ∀ y ∈ L, ∀ r : ℕ, ‖f y r‖ ≤ M * A ^ r * (r.factorial : ℝ)) :
    ∃ M A : ℝ, 0 ≤ M ∧ 0 < A ∧
      ∀ y ∈ K, ∀ r : ℕ, ‖f y r‖ ≤ M * A ^ r * (r.factorial : ℝ) := by
  refine hK.induction_on (p := fun L => ∃ M A : ℝ, 0 ≤ M ∧ 0 < A ∧
      ∀ y ∈ L, ∀ r : ℕ, ‖f y r‖ ≤ M * A ^ r * (r.factorial : ℝ))
    ⟨0,1,le_rfl,zero_lt_one,fun _ hy => False.elim hy⟩ ?_ ?_ h
  · rintro S T hST ⟨M,A,hM,hA,hf⟩
    exact ⟨M,A,hM,hA,fun y hy => hf y (hST hy)⟩
  · rintro S T ⟨M,A,hM,hA,hf⟩ ⟨N,B,_hN,hB,hg⟩
    have hmax := hM.trans (le_max_left M N)
    refine ⟨max M N,max A B,hmax,hA.trans_le (le_max_left A B),?_⟩
    rintro y (hy|hy) r
    · exact (hf y hy r).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hA.le (le_max_left _ _) _)
          (pow_nonneg hA.le _) hmax) (Nat.cast_nonneg _))
    · exact (hg y hy r).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hB.le (le_max_right _ _) _)
          (pow_nonneg hB.le _) hmax) (Nat.cast_nonneg _))

private lemma compact_piece {X : Type} [MetricSpace X] {K V : Set X} {x : X}
    (hK : IsCompact K) (hV : IsOpen V) (hx : x ∈ V) :
    ∃ L ∈ 𝓝[K] x, IsCompact L ∧ L ⊆ V := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hV x hx
  have h : 0 < r / 2 := half_pos hr
  exact ⟨K ∩ closedBall x (r / 2), inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x h)), hK.inter_right isClosed_closedBall,
    inter_subset_right.trans ((closedBall_subset_ball (half_lt_self hr)).trans hb)⟩

private lemma vec_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  ext i
  fin_cases i <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext p
  simp only [opModToH3Set, h1SymbolCone, h3ConeDom, Set.mem_ofPred_eq, vec_eta]

private lemma local_to_mod {V : Set H3ModQ} {d : ℤ} {v : OpModSec} (hV : IsOpen V)
    (h : ∀ q ∈ V, ∃ Z : Set H3ModQ, IsOpen Z ∧ q ∈ Z ∧ opModIsAnalytic d (h1SymbolCone Z) v) :
    opModIsAnalytic d (h1SymbolCone V) v := by
  refine ⟨?_,?_⟩
  · intro k hk p hp
    obtain ⟨Z,_,hz,hv⟩ := h _ hp.1
    exact hv.1 k hk p ⟨hz,hp.2⟩
  have hloc (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      ∃ Z, p ∈ h3ConeDom Z ∧ h3ModIsAnalytic d (h3ConeDom Z) (opModToH3Form d v) := by
    obtain ⟨Z,_,hz,hv⟩ := h _ hp.1
    exact ⟨Z,⟨hz,hp.2⟩,cone_eq Z ▸ hv.2⟩
  rw [cone_eq]
  refine ⟨hV.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,?_,?_⟩
  · intro r
    constructor
    · intro p hp
      obtain ⟨Z,hz,hv⟩ := hloc p hp
      exact (hv.2.2.2.1 r).1 p hz
    · intro p hp
      obtain ⟨Z,hz,hv⟩ := hloc p hp
      exact (hv.2.2.2.1 r).2 p hz
  · intro K hK hsub
    obtain ⟨M,A,hM,hA,hf⟩ := compact_bound
        (fun p : H3ModPt => fun r => opModToH3Form d v r p.1 p.2) hK (by
      intro p hp
      obtain ⟨Z,hz,hv⟩ := hloc p (hsub hp)
      obtain ⟨L,hL,hc,hs⟩ := compact_piece hK hv.1 hz
      obtain ⟨M,A,hM,hA,hf⟩ := hv.2.2.2.2 L hc hs
      exact ⟨L,hL,M,A,hM,hA,fun y hy r => hf r y hy⟩)
    exact ⟨M,A,hM,hA,fun r y hy => hf y hy r⟩

private lemma local_to_semi {U : Set F1PhasePt} {X Y : Set H3ModQ}
    {ψ : F1ZSym → F1ZSym} {B : OpModSec → OpModSec}
    (hY : IsOpen Y)
    (h : ∀ q ∈ Y, ∃ Z : Set H3ModQ, IsOpen Z ∧ q ∈ Z ∧
      h4IsOpModSemiOn U (h1SymbolCone X) (h1SymbolCone Z)
        h4GermStdModAct h4GermStdModAct ψ B) :
    h4IsOpModSemiOn U (h1SymbolCone X) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ B := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d v w hv hw he k p hp
    obtain ⟨Z,_,hz,hs⟩ := h _ hp.1
    exact hs.1 d v w hv hw he k p ⟨hz,hp.2⟩
  · intro d v w hv hw k p hp
    obtain ⟨Z,_,hz,hs⟩ := h _ hp.1
    exact hs.2.1 d v w hv hw k p ⟨hz,hp.2⟩
  · intro d c v hv k p hp
    obtain ⟨Z,_,hz,hs⟩ := h _ hp.1
    exact hs.2.2.1 d c v hv k p ⟨hz,hp.2⟩
  · intro d v hv
    refine local_to_mod hY ?_
    intro q hq
    obtain ⟨Z,ho,hz,hs⟩ := h q hq
    exact ⟨Z,ho,hz,hs.2.2.2.1 d v hv⟩
  · intro m d P v hP hv k p hp
    obtain ⟨Z,_,hz,hs⟩ := h _ hp.1
    exact hs.2.2.2.2 m d P v hP hv k p ⟨hz,hp.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma local_to_joint {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v : E → OpModSec}
    (hV : IsOpen V)
    (h : ∀ μ ∈ Ω, ∀ q ∈ V, ∃ (Δ : Set E) (Z : Set H3ModQ),
      IsOpen Δ ∧ μ ∈ Δ ∧ IsOpen Z ∧ q ∈ Z ∧ h4JointModuleFamilyV1 Δ Z d v) :
    h4JointModuleFamilyV1 Ω V d v := by
  refine ⟨?_,?_,?_⟩
  · intro μ hμ
    refine local_to_mod hV ?_
    intro q hq
    obtain ⟨Δ,Z,_,hμ',ho,hz,hv⟩ := h μ hμ q hq
    exact ⟨Z,ho,hz,hv.1 μ hμ'⟩
  · intro r x hx
    obtain ⟨Δ,Z,_,hμ',_,hz,hv⟩ := h _ hx.1 _ hx.2.1
    exact hv.2.1 r x ⟨hμ',hz,hx.2.2⟩
  · intro K W hK hk hW hw
    obtain ⟨M,A,hM,hA,hf⟩ := compact_bound (fun x : E × H3ModPt =>
        fun r => opModToH3Form d (v x.1) r x.2.1 x.2.2) (hK.prod hW) (by
      intro x hx
      obtain ⟨Δ,Z,hΔ,hμ',ho,hz,hv⟩ := h _ (hk hx.1) _ (hw hx.2).1
      obtain ⟨L,hL,hLc,hLs⟩ := compact_piece hK hΔ hμ'
      have hz' : x.2 ∈ h3ConeDom Z := ⟨hz,(hw hx.2).2⟩
      have zo : IsOpen (h3ConeDom Z) := ho.prod isOpen_ne
      obtain ⟨D,hD,hDc,hDs⟩ := compact_piece hW zo hz'
      obtain ⟨M,A,hM,hA,hf⟩ := hv.2.2 L D hLc hLs hDc hDs
      refine ⟨L ×ˢ D,?_,M,A,hM,hA,fun y hy r => (hf y.1 hy.1).2.2 r y.2 hy.2⟩
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hL hD)
    exact ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,fun r p hp => hf (μ,p) ⟨hμ,hp⟩ r⟩⟩

private def axis (q : H3ModQ) (t : ℂ) : F1PhasePt := (![0,q 0,q 1], ![t,0,0])

private lemma axis_in {q : H3ModQ} {V : Set H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    axis q t ∈ h3Tube V z θ :=
  ⟨ht,by simpa [axis,h3BaseQ,vec_eta] using hq,by simpa [axis] using hz,
    by simpa [axis] using hθ,by simpa [axis] using hθ⟩

omit [NormedSpace ℂ E] in
/-- A scaled neighbourhood of one axis point contains a small product tube. -/
private lemma small_tube
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {μ₀ : E} {q₀ : H3ModQ}
    (hΩo : IsOpen Ω) (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hμ₀ : μ₀ ∈ Ω) (hq₀ : q₀ ∈ V)
    (hHit : ∀ᶠ p : E × F1PhasePt in 𝓝 (μ₀,axis q₀ 1),
      ∀ c : ℂ, c ≠ 0 → f p.1 (p.2.1,c • p.2.2) ∈ W) :
    ∃ (Δ : Set E) (Z : Set H3ModQ) (rZ' rTh' : ℝ),
      IsOpen Δ ∧ μ₀ ∈ Δ ∧ Δ ⊆ Ω ∧ IsOpen Z ∧ q₀ ∈ Z ∧ Z ⊆ V ∧
      0 < rZ' ∧ rZ' ≤ rZ ∧ 0 < rTh' ∧ rTh' ≤ rTh ∧
      ∀ μ ∈ Δ, Set.MapsTo (f μ) (h3Tube Z rZ' rTh') W := by
  let pt₀ : F1PhasePt := (![0, q₀ 0, q₀ 1], ![1, 0, 0])
  have hPre : {p : E × F1PhasePt | ∀ c : ℂ, c ≠ 0 → f p.1 (p.2.1,c • p.2.2) ∈ W} ∈
      𝓝 (μ₀,pt₀) := hHit
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hPre
  obtain ⟨S,hS,T,hT,hST⟩ := hPre
  obtain ⟨Ω',hΩ'S,hΩ'o,hμ₀'⟩ := _root_.mem_nhds_iff.mp (inter_mem hS (hΩo.mem_nhds hμ₀))
  obtain ⟨W0,hW0T,hW0o,hpt0W0⟩ := _root_.mem_nhds_iff.mp hT
  obtain ⟨ε, hε, hBε⟩ := Metric.isOpen_iff.mp hW0o pt₀ hpt0W0
  obtain ⟨ρV, hρV, hBV⟩ := Metric.isOpen_iff.mp hVo q₀ hq₀
  let ρ : ℝ := min (ε / 2) ρV
  let rZ' : ℝ := min (ε / 2) rZ
  let rTh' : ℝ := min (ε / 2) rTh
  refine ⟨Ω', ball q₀ ρ, rZ', rTh', hΩ'o, hμ₀', hΩ'S.trans inter_subset_right,
    isOpen_ball, mem_ball_self (lt_min (by linarith) hρV),
    (Metric.ball_subset_ball (min_le_right _ _)).trans hBV,
    lt_min (by linarith) hrZ, min_le_right _ _, lt_min (by linarith) hrTh, min_le_right _ _,
    fun μ hμ pt hpt => ?_⟩
  have h1 : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ Metric.ball pt₀ ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀] using lt_trans (lt_of_lt_of_le hpt.2.2.1 (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 0) hq) (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 1) hq) (min_le_left _ _)) (by linarith)
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀, inv_mul_cancel₀ hpt.1] using hε
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.1 (min_le_left _ _)) (by linarith)
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.2 (min_le_left _ _)) (by linarith)
  have h2 := hST (Set.mk_mem_prod (hΩ'S hμ).1 (hW0T (hBε h1))) (pt.2 0) hpt.1
  have hEq : pt.2 0 • (pt.2 0)⁻¹ • pt.2 = pt.2 := funext fun j => by
    simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpt.1]
  change f μ (pt.1,pt.2 0 • (pt.2 0)⁻¹ • pt.2) ∈ W at h2
  simpa only [hEq] using h2

private lemma inverse_hit [FiniteDimensional ℂ E]
    (hRight : T_6_3_analytic_local_right_of_left)
    {Ω : Set E} {U W : Set F1PhasePt}
    {f g : E → F1PhasePt → F1PhasePt} {μ : E} {x : F1PhasePt}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : f1IsConic U)
    (hW : IsOpen W) (hWc : f1IsConic W)
    (hμ : μ ∈ Ω) (hx : x ∈ U) (hxW : x ∈ W)
    (hf : AnalyticAt ℂ (fun y : E × F1PhasePt => f y.1 y.2) (μ,x))
    (hg : AnalyticAt ℂ (fun y : E × F1PhasePt => g y.1 y.2) (μ,f μ x))
    (hfg : ∀ ν ∈ Ω, ∀ pt ∈ U, g ν (f ν pt) = pt)
    (hh : ∀ ν ∈ Ω, ∀ pt ∈ U, ∀ c : ℂ, c ≠ 0 →
      f ν (pt.1,c • pt.2) = ((f ν pt).1,c • (f ν pt).2)) :
    ∀ᶠ p : E × F1PhasePt in 𝓝 (μ,f μ x), ∀ c : ℂ, c ≠ 0 → g p.1 (p.2.1,c • p.2.2) ∈ W := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let F : E × F1PhasePt → E × F1PhasePt := fun y => (y.1,f y.1 y.2)
  let G : E × F1PhasePt → E × F1PhasePt := fun y => (y.1,g y.1 y.2)
  have hr := hRight F G (μ,x) (analyticAt_fst.prod hf) (analyticAt_fst.prod hg) (by
    filter_upwards [(hΩ.prod hU).mem_nhds (show (μ,x) ∈ Ω ×ˢ U from ⟨hμ,hx⟩)] with y hy
    exact Prod.ext rfl (hfg y.1 hy.1 y.2 hy.2))
  have he : ∀ᶠ p : E × F1PhasePt in 𝓝 (μ,f μ x), G p ∈ Ω ×ˢ (U ∩ W) :=
    (show ContinuousAt G (μ,f μ x) from continuousAt_fst.prodMk hg.continuousAt)
      ((hΩ.prod (hU.inter hW)).mem_nhds (by
        change (μ,g μ (f μ x)) ∈ Ω ×ˢ (U ∩ W)
        rw [hfg _ hμ _ hx]
        exact ⟨hμ,hx,hxW⟩))
  filter_upwards [he,hr] with y hy heq c hc
  have heq' : f y.1 (g y.1 y.2) = y.2 := congrArg Prod.snd heq
  have hscale := hh y.1 hy.1 (g y.1 y.2) hy.2.1 c hc
  rw [heq'] at hscale
  rw [← hscale, hfg y.1 hy.1 _ (hUc _ hy.2.1 c hc)]
  exact hWc _ hy.2.2 c hc

private lemma joint_mono {Ω Δ : Set E} {V Z : Set H3ModQ} {d : ℤ} {v : E → OpModSec}
    (hv : h4JointModuleFamilyV1 Ω V d v) (hΔ : Δ ⊆ Ω) (hZ : IsOpen Z) (hz : Z ⊆ V) :
    h4JointModuleFamilyV1 Δ Z d v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  refine ⟨?_,fun r x hx => hv.2.1 r x ⟨hΔ hx.1,hs hx.2⟩,
    fun K W hK hk hW hw => hv.2.2 K W hK (hk.trans hΔ) hW (hw.trans hs)⟩
  intro μ hμ
  obtain ⟨hf,ha⟩ := hv.1 μ (hΔ hμ)
  refine ⟨fun k hk p hp => hf k hk p ⟨hz hp.1,hp.2⟩,?_⟩
  rw [cone_eq] at ha ⊢
  exact ⟨hZ.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(ha.2.2.2.1 r).1.mono hs,fun p hp => (ha.2.2.2.1 r).2 p (hs hp)⟩,
    fun K hK hk => ha.2.2.2.2 K hK (hk.trans hs)⟩


omit [NormedSpace ℂ E] in
/-- Assemble semilinearity on one fibre. No fixed image of the
angular restriction is needed. -/
private lemma fibre_semi {Ω : Set E} {X Y : Set H3ModQ} {s t u v : ℝ}
    (Φ : E → F1PhasePt → F1PhasePt) (ψ : F1ZSym → F1ZSym)
    (B : OpModSec → OpModSec) {μ : E}
    (hΩ : IsOpen Ω) (hμ : μ ∈ Ω) (hY : IsOpen Y) (hu : 0 < u) (hv : 0 < v)
    (hHit : ∀ q ∈ Y, ∀ᶠ p : E × F1PhasePt in 𝓝 (μ,axis q 1),
      ∀ c : ℂ, c ≠ 0 → Φ p.1 (p.2.1,c • p.2.2) ∈ h3Tube X s t)
    (hSemi : ∀ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z → Z ⊆ Y →
      0 < a → a ≤ u → 0 < b → b ≤ v →
      MapsTo (Φ μ) (h3Tube Z a b) (h3Tube X s t) →
      h4IsOpModSemiOn (h3Tube X s t) (h1SymbolCone X) (h1SymbolCone Z)
        h4GermStdModAct h4GermStdModAct ψ B) :
    h4IsOpModSemiOn (h3Tube X s t) (h1SymbolCone X) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ B := by
  refine local_to_semi hY ?_
  intro q hq
  obtain ⟨Δ,Z,a,b,_,hm,_,ho,hz,hh,ha,ha',hb,hb',hmap⟩ :=
    small_tube (f := Φ) hΩ hY hu hv hμ hq (hHit q hq)
  exact ⟨Z,ho,hz,hSemi Z a b ho hh ha ha' hb hb' (hmap μ hm)⟩

private lemma h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

/-- Scale a local standard map. Linearity of the target action is
used only on an open tube where the transported symbol is analytic. -/
private lemma scale_semi (hLin : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {X Z : Set H3ModQ} {a b : ℝ}
    {ψ : F1ZSym → F1ZSym} {A : OpModSec → OpModSec} (c : ℂ)
    (ho : IsOpen Z) (ha : 0 < a) (hb : 0 < b)
    (hop : ∀ m P, f1ZIsAnalytic m U P → f1ZIsAnalytic m (h3Tube Z a b) (ψ P))
    (hA : h4IsOpModSemiOn U (h1SymbolCone X) (h1SymbolCone Z)
        h4GermStdModAct h4GermStdModAct ψ A) :
    h4IsOpModSemiOn U (h1SymbolCone X) (h1SymbolCone Z)
      h4GermStdModAct h4GermStdModAct ψ (fun v => opModSmul c (A v)) := by
  refine ⟨?_,?_,?_,fun d v hv => local_smul c (hA.2.2.2.1 d v hv),?_⟩
  · intro d v w hv hw he k p hp
    exact congrArg (c * ·) (hA.1 d v w hv hw he k p hp)
  · intro d v w hv hw k p hp
    exact (congrArg (c * ·) (hA.2.1 d v w hv hw k p hp)).trans (mul_add c _ _)
  · intro d r v hv k p hp
    exact (congrArg (c * ·) (hA.2.2.1 d r v hv k p hp)).trans (mul_left_comm c r _)
  · intro m d P v hP hv k p hp
    have hact := hLin.2.2.1 (h3Tube Z a b) (h1SymbolCone Z)
      (tube_open ho _ _) (tube_conic _ _ _) (h1SymbolCone_open ho) h1SymbolCone_conic
      (fun _ h => axis_in h.1 ha hb h.2)
    have he := hact.2.2.2.2.2.2.2.1 m d c (ψ P) (A v)
      (hop m P hP) (hA.2.2.2.1 d v hv)
    exact (congrArg (c * ·) (hA.2.2.2.2 m d P v hP hv k p hp)).trans (he k p hp).symm

/-- The reciprocal scale acts on the inverse. -/
private lemma scale_cancel {U V : Set F1PhasePt} {X Y : Set H3ModQ}
    {ψ ψInv : F1ZSym → F1ZSym} {A AInv : OpModSec → OpModSec}
    {c : ℂ} (hc : c ≠ 0)
    (hA : h4IsOpModSemiOn U (h1SymbolCone X) (h1SymbolCone Y)
      h4GermStdModAct h4GermStdModAct ψ A)
    (hG : h4IsOpModSemiOn V (h1SymbolCone Y) (h1SymbolCone X)
      h4GermStdModAct h4GermStdModAct ψInv AInv)
    (hI : (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
             opModEqOn (h1SymbolCone X) (AInv (A v)) v) ∧
          ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
             opModEqOn (h1SymbolCone Y) (A (AInv w)) w) :
    (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
      opModEqOn (h1SymbolCone X) (opModSmul c⁻¹ (AInv (opModSmul c (A v)))) v) ∧
    ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
      opModEqOn (h1SymbolCone Y) (opModSmul c (A (opModSmul c⁻¹ (AInv w)))) w := by
  constructor
  · intro d v hv k p hp
    have e := hG.2.2.1 d c _ (hA.2.2.2.1 d v hv) k p hp
    refine (congrArg (c⁻¹ * ·) e).trans ?_
    change c⁻¹ * (c * AInv (A v) k p.1 p.2) = _
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    exact hI.1 d v hv k p hp
  · intro d w hw k p hp
    have e := hA.2.2.1 d c⁻¹ _ (hG.2.2.2.1 d w hw) k p hp
    refine (congrArg (c * ·) e).trans ?_
    change c * (c⁻¹ * A (AInv w) k p.1 p.2) = _
    rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
    exact hI.2 d w hw k p hp

/-- The two module maps are evaluated over the same angular pair. The
phase image of each small target tube lies in the source tube. The
target angle may vary from point to point in this argument. -/
private lemma one_direction
    (hMove : T_h_4c2b_hom_standard_moving_uniform_v1)
    {Ω : Set E} {X Y : Set H3ModQ} {s t u v : ℝ}
    (Φ : E → F1PhasePt → F1PhasePt) (ψ : E → F1ZSym → F1ZSym)
    (A B : E → OpModSec → OpModSec)
    (hΩ : IsOpen Ω) (hX : IsOpen X) (hY : IsOpen Y)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hHit : ∀ μ ∈ Ω, ∀ q ∈ Y, ∀ᶠ p : E × F1PhasePt in 𝓝 (μ,axis q 1),
      ∀ c : ℂ, c ≠ 0 → Φ p.1 (p.2.1,c • p.2.2) ∈ h3Tube X s t)
    (hSemi : ∀ μ ∈ Ω, ∀ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z → Z ⊆ Y →
      0 < a → a ≤ u → 0 < b → b ≤ v →
      MapsTo (Φ μ) (h3Tube Z a b) (h3Tube X s t) →
      h4IsOpModSemiOn (h3Tube X s t) (h1SymbolCone X) (h1SymbolCone Z)
        h4GermStdModAct h4GermStdModAct (ψ μ) (A μ) ∧
      h4IsOpModSemiOn (h3Tube X s t) (h1SymbolCone X) (h1SymbolCone Z)
        h4GermStdModAct h4GermStdModAct (ψ μ) (B μ))
    (hψ : ∀ (Δ : Set E) (Z : Set H3ModQ) (a b : ℝ), IsOpen Δ → Δ ⊆ Ω →
      IsOpen Z → Z ⊆ Y → 0 < a → a ≤ u → 0 < b → b ≤ v →
      (∀ μ ∈ Δ, MapsTo (Φ μ) (h3Tube Z a b) (h3Tube X s t)) →
      ∀ m (P : E → F1ZSym), h2FamilyIsAnalytic m Δ (h3Tube X s t) P →
        h2FamilyIsAnalytic m Δ (h3Tube Z a b) (fun μ => ψ μ (P μ))) :
    (∀ μ ∈ Ω,
      h4IsOpModSemiOn (h3Tube X s t) (h1SymbolCone X) (h1SymbolCone Y)
        h4GermStdModAct h4GermStdModAct (ψ μ) (A μ) ∧
      h4IsOpModSemiOn (h3Tube X s t) (h1SymbolCone X) (h1SymbolCone Y)
        h4GermStdModAct h4GermStdModAct (ψ μ) (B μ)) ∧
    (h4JointModuleFamilyV1 Ω Y 0 (fun μ => B μ opModGen0) →
      ∀ d w, h4JointModuleFamilyV1 Ω X d w →
        h4JointModuleFamilyV1 Ω Y d (fun μ => B μ (w μ))) := by
  have around (μ : E) (hμ : μ ∈ Ω) (q : H3ModQ) (hq : q ∈ Y) :=
    small_tube (f := Φ) hΩ hY hu hv hμ hq (hHit μ hμ q hq)
  constructor
  · intro μ hμ
    constructor
    · refine local_to_semi hY ?_
      intro q hq
      obtain ⟨Δ,Z,a,b,_,hm,_,ho,hz,hh,ha,ha',hb,hb',hmap⟩ := around μ hμ q hq
      exact ⟨Z,ho,hz,(hSemi μ hμ Z a b ho hh ha ha' hb hb' (hmap μ hm)).1⟩
    · refine local_to_semi hY ?_
      intro q hq
      obtain ⟨Δ,Z,a,b,_,hm,_,ho,hz,hh,ha,ha',hb,hb',hmap⟩ := around μ hμ q hq
      exact ⟨Z,ho,hz,(hSemi μ hμ Z a b ho hh ha ha' hb hb' (hmap μ hm)).2⟩
  · intro hGen d w hw
    refine local_to_joint hY ?_
    intro μ hμ q hq
    obtain ⟨Δ,Z,a,b,hΔ,hm,hd,ho,hz,hh,ha,ha',hb,hb',hmap⟩ := around μ hμ q hq
    have hG := joint_mono hGen hd ho hh
    have hW := joint_mono hw hd hX (Subset.refl X)
    have hB := fun ν hν => (hSemi ν (hd hν) Z a b ho hh ha ha' hb hb' (hmap ν hν)).2
    have hOut := hMove E Δ X Z s t a b ψ B d w hΔ hX ho hs ht ha hb hB
      (hψ Δ Z a b hΔ hd ho hh ha ha' hb hb' hmap)
      hW.1 hW.2.1 hW.2.2 hG.2.1 hG.2.2
    exact ⟨Δ,Z,hΔ,hm,ho,hz,fun ν hν => (hB ν hν).2.2.2.1 d _ (hW.1 ν hν),
      hOut.2.2.1,hOut.2.2.2⟩

/-- First choose the unscaled universal pair. Normalize it once and
transport sections locally in each direction. On a smaller paired
window, marked rigidity for the scaled forward map identifies any
single competing map. Cancel to read its right inverse there. -/
theorem S_9_12_pointed_standard_intertwiner_v1_v1
    (hUniversal : T_h_4b2b_universal_intertwiner_uniform_v1)
    (hLin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hMove : T_h_4c2b_hom_standard_moving_uniform_v1)
    (hRight : T_6_3_analytic_local_right_of_left) :
    T_9_12_pointed_standard_intertwiner_v1 := by
  intro E _ _ _ Ω μ0 Vs Vt q0 zs ts zt tt Φ ΦInv χ χInv lam J ψ ψInv m
    hΩ hμ0 hVs hcVs hVt hcVt hq0 hzs hts hzt htt hΦ hΦi hχ hχi hlam hJ hAng hGeom
    hSheaf hSheafi hOpInv hψ hψi hm hm0
  obtain ⟨D,St,R,z,t,A,AInv,hD,hμD,hd,hSt,hcSt,hqSt,hst,_,_,_,hr,hz,hz',ht,ht',
    hImage,_,hA,_,hGen,hGeni,hGev,hGevi⟩ :=
    hUniversal E Ω μ0 Vs Vt q0 zs ts zt tt Φ ΦInv (fun _ => χ) (fun _ => χInv)
      lam J ψ ψInv hΩ hμ0 hVs hcVs hVt hcVt hq0 hzs hts hzt htt
      hΦ hΦi hχ hχi hlam hJ hAng hGeom hSheaf hSheafi hOpInv
      (fun L M d P => hψ Ω L M d P hΩ (Subset.refl Ω))
      (fun L M d P => hψi Ω L M d P hΩ (Subset.refl Ω))
  let Ss := χ '' St
  have hssR : Ss ⊆ R := (hImage μ0 hμD).image_subset
  have hss := hssR.trans hr
  have hχSt : AnalyticOnNhd ℂ χ St := by
    intro q hq
    exact (hχ (μ0,q) ⟨hμ0,hst hq⟩).comp (f := fun x : H3ModQ => (μ0,x))
      (analyticAt_const.prod analyticAt_id)
  have hback (q : H3ModQ) (hq : q ∈ St) := (hAng μ0 hμ0 q (hst hq)).2.1
  have hmap : MapsTo χ St Ss := mapsTo_image χ St
  have hmapInv : MapsTo χInv Ss St := by
    rintro _ ⟨q,hq,rfl⟩
    rwa [hback q hq]
  have imageOpen (Y : Set H3ModQ) (hY : IsOpen Y) (hy : Y ⊆ St) : IsOpen (χ '' Y) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨q,hq,rfl⟩
    have hi : AnalyticAt ℂ χInv (χ q) :=
      (hχi (μ0,χ q) ⟨hμ0,hss (hmap (hy hq))⟩).comp (f := fun x : H3ModQ => (μ0,x))
        (analyticAt_const.prod analyticAt_id)
    have he := hRight χ χInv q (hχSt q (hy hq)) hi
      (Filter.eventually_of_mem (hY.mem_nhds hq) (fun p hp => hback p (hy hp)))
    have he' : ∀ᶠ p in 𝓝 (χ q), χInv p ∈ Y :=
      hi.continuousAt (hY.mem_nhds (by rwa [hback q (hy hq)]))
    exact (he.and he').mono fun y hy => ⟨χInv y,hy.2,hy.1⟩
  have hSs : IsOpen Ss := imageOpen St hSt (Subset.refl St)
  have hcSs : IsPreconnected Ss := hcSt.image χ hχSt.continuousOn
  have hqSs := hmap hqSt
  let c := fun μ => m μ / J μ q0
  have hc : AnalyticOnNhd ℂ c D := by
    intro μ hμ
    have hJ' : AnalyticAt ℂ (fun ν => J ν q0) μ :=
      (hJ (μ,q0) ⟨hd hμ,hq0⟩).comp (f := fun ν : E => (ν,q0)) (analyticAt_id.prod analyticAt_const)
    exact (hm μ (hd hμ)).div hJ' (hAng μ (hd hμ) q0 hq0).2.2.2.1
  have hci : AnalyticOnNhd ℂ (fun μ => (c μ)⁻¹) D := fun μ hμ =>
    (hc μ hμ).inv (div_ne_zero (hm0 μ (hd hμ)) (hAng μ (hd hμ) q0 hq0).2.2.2.1)
  have hc0 (μ : E) (hμ : μ ∈ D) : c μ ≠ 0 :=
    div_ne_zero (hm0 μ (hd hμ)) (hAng μ (hd hμ) q0 hq0).2.2.2.1
  let F := fun μ v => opModSmul (c μ) (A μ v)
  let G := fun μ w => opModSmul (c μ)⁻¹ (AInv μ w)
  have hmark (μ : E) (hμ : μ ∈ D) :
      opModPrincipal 0 (F μ opModGen0) (q0 0,q0 1) 1 = m μ := by
    have hp : ((q0 0,q0 1),(1 : ℂ)) ∈ h1SymbolCone St :=
      ⟨by simpa only [vec_eta] using hqSt,one_ne_zero⟩
    have e : opModPrincipal 0 (A μ opModGen0) (q0 0,q0 1) 1 = J μ q0 :=
      ((hA μ hμ).1 _ hp).trans (congrArg (J μ) (vec_eta q0))
    change (m μ / J μ q0) * opModPrincipal 0 (A μ opModGen0) (q0 0,q0 1) 1 = _
    rw [e,div_mul_cancel₀ _ (hAng μ (hd hμ) q0 hq0).2.2.2.1]
  have hit (X Y : Set H3ModQ) (hX : IsOpen X) (hy : Y ⊆ St) (hxy : MapsTo χ Y X)
      (s r : ℝ) (hs : 0 < s) (hr' : 0 < r) (μ : E) (hμ : μ ∈ D) (q) (hq : q ∈ Y) :
      ∀ᶠ p : E × F1PhasePt in 𝓝 (μ,axis q 1),
        ∀ b : ℂ, b ≠ 0 → Φ p.1 (p.2.1,b • p.2.2) ∈ h3Tube X s r := by
    have hμ' := hd hμ
    have hy' := hst (hy hq)
    have hp : (μ,axis q 1) ∈ Ω ×ˢ h3Tube Vt zt tt :=
      ⟨hμ',axis_in hy' hzt htt one_ne_zero⟩
    have ho := (hΩ.prod (tube_open hVt zt tt)).mem_nhds hp
    have haxis : Φ μ (axis q 1) ∈ h3Tube X s r := by
      rw [show Φ μ (axis q 1) = axis (χ q) (lam μ q * 1) from
        (hGeom μ hμ').2.2.2.2 q hy' 1 one_ne_zero]
      exact axis_in (hxy hq) hs hr' (mul_ne_zero (hAng μ hμ' q hy').2.2.1 one_ne_zero)
    have he : ∀ᶠ p : E × F1PhasePt in 𝓝 (μ,axis q 1), Φ p.1 p.2 ∈ h3Tube X s r :=
      (hΦ _ hp).continuousAt ((tube_open hX s r).mem_nhds haxis)
    filter_upwards [ho,he] with p hp' h b hb
    rw [(hGeom p.1 hp'.1).2.2.1 p.2 hp'.2 b hb]
    exact tube_conic X s r _ h b hb
  have forward (Δ : Set E) (X Y : Set H3ModQ) (hΔ : IsOpen Δ) (hd' : Δ ⊆ D)
      (hX : IsOpen X) (hx : X ⊆ Ss) (hY : IsOpen Y) (hy : Y ⊆ St) (hxy : MapsTo χ Y X)
      (s r : ℝ) (hs : 0 < s) (hs' : s ≤ zs) (hr' : 0 < r) (hr'' : r ≤ ts) :=
    one_direction hMove Φ ψ A F hΔ hX hY hs hr' hz ht
      (fun μ hμ => hit X Y hX hy hxy s r hs hr' μ (hd' hμ))
      (by
        intro μ hμ Z a b ho hZ ha ha' hb hb' hM
        have ha0 := (hA μ (hd' hμ)).2.1 X Z s r a b hX (hx.trans hssR) ho (hZ.trans hy)
          hs hs' hr' hr'' ha ha' hb hb' (fun _ h => hxy (hZ h)) hM
        have hop := hSheaf μ (hd (hd' hμ)) _ _
          (tube_open hX _ _) (tube_conic _ _ _) (tube_mono (hx.trans hss) hs' hr'')
          (tube_open ho _ _) (tube_conic _ _ _)
          (tube_mono ((hZ.trans hy).trans hst) (ha'.trans hz') (hb'.trans ht')) hM
        exact ⟨ha0,scale_semi hLin (c μ) ho ha hb (fun d P h => (hop.2.2.2.2.1 d P h).1) ha0⟩)
      (by
        intro L Z a b hL hl ho hZ _ ha _ hb hM d P
        exact hψ L _ _ d P hL ((hl.trans hd').trans hd)
          (tube_open hX _ _) (tube_conic _ _ _) (tube_mono (hx.trans hss) hs' hr'')
          (tube_open ho _ _) (tube_conic _ _ _)
          (tube_mono ((hZ.trans hy).trans hst) (ha.trans hz') (hb.trans ht')) hM)
  have backward (Δ : Set E) (X Y : Set H3ModQ) (hΔ : IsOpen Δ) (hd' : Δ ⊆ D)
      (hX : IsOpen X) (hx : X ⊆ Ss) (hY : IsOpen Y) (hy : Y ⊆ St) (hyx : MapsTo χInv X Y)
      (s r : ℝ) (hs : 0 < s) (hs' : s ≤ z) (hr' : 0 < r) (hr'' : r ≤ t) :=
    one_direction hMove ΦInv ψInv AInv G hΔ hY hX hs hr' hzs hts
      (by
        intro μ hμ q hq
        have hμ' := hd (hd' hμ)
        obtain ⟨w,hw,rfl⟩ := hx hq
        have hwY := hyx hq
        rw [hback w hw] at hwY
        have hl := (hAng μ hμ' w (hst hw)).2.2.1
        let pt := axis w (lam μ w)⁻¹
        have hp : pt ∈ h3Tube Vt zt tt := axis_in (hst hw) hzt htt (inv_ne_zero hl)
        have he : Φ μ pt = axis (χ w) 1 := by
          change Φ μ (![0,w 0,w 1], ![(lam μ w)⁻¹,0,0]) = _
          rw [(hGeom μ hμ').2.2.2.2 w (hst hw) _ (inv_ne_zero hl),mul_inv_cancel₀ hl]
          rfl
        rw [← he]
        exact inverse_hit (f := Φ) (g := ΦInv) hRight hΩ (tube_open hVt zt tt)
          (tube_conic _ _ _) (tube_open hY s r) (tube_conic _ _ _) hμ' hp
          (axis_in hwY hs hr' (inv_ne_zero hl)) (hΦ _ ⟨hμ',hp⟩)
          (hΦi _ ⟨hμ',(hGeom μ hμ').1 hp⟩)
          (fun ν hν => (hGeom ν hν).2.1) (fun ν hν => (hGeom ν hν).2.2.1))
      (by
        intro μ hμ Z a b ho hZ ha ha' hb hb' hM
        have ha0 := (hA μ (hd' hμ)).2.2.1 Z Y a b s r ho ((hZ.trans hx).trans hssR) hY hy
          ha ha' hb hb' hs hs' hr' hr'' (fun _ h => hyx (hZ h)) hM
        have hop := hSheafi μ (hd (hd' hμ)) _ _
          (tube_open hY _ _) (tube_conic _ _ _)
          (tube_mono (hy.trans hst) (hs'.trans hz') (hr''.trans ht'))
          (tube_open ho _ _) (tube_conic _ _ _) (tube_mono ((hZ.trans hx).trans hss) ha' hb') hM
        exact ⟨ha0,scale_semi hLin (c μ)⁻¹ ho ha hb (fun d P h => (hop.2.2.2.2.1 d P h).1) ha0⟩)
      (by
        intro L Z a b hL hl ho hZ _ ha _ hb hM d P
        exact hψi L _ _ d P hL ((hl.trans hd').trans hd)
          (tube_open ho _ _) (tube_conic _ _ _) (tube_mono ((hZ.trans hx).trans hss) ha hb)
          (tube_open hY _ _) (tube_conic _ _ _)
          (tube_mono (hy.trans hst) (hs'.trans hz') (hr''.trans ht')) hM)
  have hf := (forward D Ss St hD (Subset.refl D) hSs (Subset.refl Ss)
    hSt (Subset.refl St) hmap zs ts hzs le_rfl hts le_rfl).1
  have hg := (backward D Ss St hD (Subset.refl D) hSs (Subset.refl Ss)
    hSt (Subset.refl St) hmapInv z t hz le_rfl ht le_rfl).1
  have hAJ : h4JointModuleFamilyV1 D St 0 (fun μ => A μ opModGen0) :=
    ⟨fun μ hμ => (hf μ hμ).1.2.2.2.1 0 _ (generator_analytic hSs),hGen,hGev⟩
  have hAiJ : h4JointModuleFamilyV1 D Ss 0 (fun μ => AInv μ opModGen0) :=
    ⟨fun μ hμ => (hg μ hμ).1.2.2.2.1 0 _ (generator_analytic hSt),
     fun r x hx => hGeni r x ⟨hx.1,hssR hx.2.1,hx.2.2⟩,
     fun K W hK hk hW hw => hGevi K W hK hk hW (fun p hp => ⟨hssR (hw hp).1,(hw hp).2⟩)⟩
  have hFJ : h4JointModuleFamilyV1 D St 0 (fun μ => F μ opModGen0) := joint_smul hc hAJ
  have hGJ : h4JointModuleFamilyV1 D Ss 0 (fun μ => G μ opModGen0) := joint_smul hci hAiJ
  have cancel (μ : E) (hμ : μ ∈ D) (X Y : Set H3ModQ)
      (hX : IsOpen X) (hx : X ⊆ Ss) (hY : IsOpen Y) (hy : Y ⊆ St)
      (hxy : MapsTo χ Y X) (hyx : MapsTo χInv X Y) :=
    scale_cancel (hc0 μ hμ)
      (((forward D X Y hD (Subset.refl D) hX hx hY hy hxy zs ts hzs le_rfl hts le_rfl).1 μ hμ).1)
      (((backward D X Y hD (Subset.refl D) hX hx hY hy hyx z t hz le_rfl ht le_rfl).1 μ hμ).1)
      ((hA μ hμ).2.2.2 X Y hX (hx.trans hssR) hY hy hxy hyx)
  refine ⟨D,St,Ss,z,t,F,G,hD,hμD,hd,hSt,hcSt,hqSt,hst,hSs,hcSs,hqSs,hss,rfl,hmapInv,
    hz,hz',ht,ht',?_,hFJ,hGJ,?_,?_,?_⟩
  · intro μ hμ
    exact ⟨hmark μ hμ,fun p hp => congrArg (c μ * ·) ((hA μ hμ).1 p hp)⟩
  · intro Δ X Y hΔ hd' hX hx hY hy
    exact ⟨fun h => (forward Δ X Y hΔ hd' hX hx hY hy h zs ts hzs le_rfl hts le_rfl).2
        (joint_mono hFJ hd' hY hy),
      fun h => (backward Δ X Y hΔ hd' hX hx hY hy h z t hz le_rfl ht le_rfl).2
        (joint_mono hGJ hd' hX hx)⟩
  · intro μ hμ X Y hX hx hY hy
    exact ⟨fun h s r hs hs' hr' hr'' =>
        ((forward D X Y hD (Subset.refl D) hX hx hY hy h s r hs hs' hr' hr'').1 μ hμ).2,
      fun h s r hs hs' hr' hr'' =>
        ((backward D X Y hD (Subset.refl D) hX hx hY hy h s r hs hs' hr' hr'').1 μ hμ).2,
      cancel μ hμ X Y hX hx hY hy⟩
  · intro μ hμ Y hY hy hcY hq
    let X := χ '' Y
    have hX : IsOpen X := imageOpen Y hY hy
    have hcX : IsPreconnected X := hcY.image χ (hχSt.continuousOn.mono hy)
    have hxy : MapsTo χ Y X := mapsTo_image χ Y
    have hx : X ⊆ Ss := Set.image_mono hy
    have hyx : MapsTo χInv X Y := by
      rintro _ ⟨q,hq',rfl⟩
      rwa [hback q (hy hq')]
    refine ⟨hX,hcX,hxy hq,hx,hyx,?_⟩
    intro B s r hs hs' hr' hr'' hBmark htest
    have hB : h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
        h4GermStdModAct h4GermStdModAct (ψ μ) B := by
      rcases htest with h | ⟨u,v,hu,hv,h⟩
      · exact h
      exact fibre_semi Φ (ψ μ) B hD hμ hY hu hv (hit X Y hX hy hxy s r hs hr' μ hμ) h
    have hF := ((forward D X Y hD (Subset.refl D) hX hx hY hy hxy s r hs hs' hr' hr'').1 μ hμ).2
    have hG := ((backward D X Y hD (Subset.refl D) hX hx hY hy hyx z t hz le_rfl ht le_rfl).1 μ hμ).2
    have hI := cancel μ hμ X Y hX hx hY hy hxy hyx
    have hp : ((q0 0,q0 1),(1 : ℂ)) ∈ h1SymbolCone Y :=
      ⟨by simpa only [vec_eta] using hq,one_ne_zero⟩
    have uniq := hLin.2.1 X Y s r (ψ μ) (F μ) B (G μ) hX hcX ⟨_,hxy hq⟩ hY hs hr'
      hF hB hI.1 (fun d w hw => ⟨hG.2.2.2.1 d w hw,hI.2 d w hw⟩) hG.1 hG.2.2.1
      ⟨_,hp,(hmark μ hμ).trans_ne (hm0 μ (hd hμ)),hBmark.trans (hmark μ hμ).symm⟩
    refine ⟨uniq,?_⟩
    intro BInv d w hw hw' he
    have hFw : opModEqOn (h1SymbolCone Y) (F μ (BInv w)) w :=
      fun k p hp' => (uniq d _ hw' k p hp').symm.trans (he k p hp')
    have eq := hG.1 d _ _ (hF.2.2.2.1 d _ hw') hw hFw
    exact fun k p hp' => (hI.1 d _ hw' k p hp').symm.trans (eq k p hp')

end ProjectiveTwistorEinsteinGerms.Cards
end
