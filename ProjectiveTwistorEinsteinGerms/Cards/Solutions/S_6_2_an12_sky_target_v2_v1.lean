module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an12_sky_target_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch

/-!
# Solution card `S_6_2_an12_sky_target_v2_v1`
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology

private theorem isOpen_materialSkyDomain_local {E : Type} [TopologicalSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (r : ℝ) : IsOpen (materialSkyDomain Ω r) :=
  (hΩ.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.snd.fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.snd.snd.norm continuous_const)))

private theorem centralBaseZero (c : Bool × Bool) (z : ℂ × ℂ) :
    hitBase c ![0, 0, 0, z.1, z.2] = 0 := by
  funext j
  unfold hitBase
  split_ifs <;> rfl

private theorem centralSkyBranchValue (branch : T_4_2_sky_branch)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T) (c : Bool × Bool) (q : ℂ × ℂ)
    (hq₁ : ‖q.1‖ < 5 / 4) (hq₂ : ‖q.2‖ < 5 / 4) :
    skyBranch F γ T R 0 c q = (![0, 0, 0, q.1, q.2], 1, 0) := by
  have data' := data
  obtain ⟨hR, hRT, _, _, _, _, hγ, hdir, _, _, _, _, _⟩ := data'
  have hzero : ‖(0 : Point)‖ < R := by simpa using hR
  have hT : 0 < T := by linarith
  let w : Fin 5 → ℂ := ![0, 0, 0, q.1, q.2]
  let k := (F 0).mulVec (nullDir c q)
  have hbase : hitBase c w = 0 := centralBaseZero c q
  have hk : ‖k‖ < K := hdir c 0 q hzero (by linarith) (by linarith)
  have hc : canonDir F c w = k := by simp [canonDir, hbase, hitDir, w, k]
  have hw : w ∈ canonChart R c := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [hbase] using hR
    · change ‖q.1‖ < 2
      linarith
    · change ‖q.2‖ < 2
      linarith
  obtain ⟨hΓ0, hΓt, _⟩ := hγ.2 0 k hzero hk
  have hh : skyHits F γ T R 0 c q w 1 0 := by
    exact ⟨hw, one_ne_zero, by simpa using hT, hΓ0.trans hbase.symm, by simpa [hc] using hΓt⟩
  have hx : ‖(0 : Point)‖ < R / 5 := by simp; linarith
  obtain ⟨e₁, e₂, e₃⟩ := ((branch g F γ ρ R K T R T data hR le_rfl hRT le_rfl).1
    0 c q hx hq₁ hq₂).2 w 1 0 hh
  exact Prod.ext e₁.symm (Prod.ext e₂.symm e₃.symm)

private theorem launchPulledBranch_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (branch : T_4_2_sky_branch)
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) (g : E → MetricField)
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (first : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z → M i (p, z) = generationFlatToPhysical z)
    (i : K5Chart) {p : E} (hm : p ∈ (charts.moser i).base)
    {u : ℂ × ℂ} (h1 : ‖u.1‖ ≤ 1) (h2 : ‖u.2‖ ≤ 1) :
    (p, (0 : Point), u) ∈ materialSkyDomain Ω R ∧
    (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, 0, u)).1) ∈ (charts.moser i).target ∧
    (charts.moser i).pull (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, 0, u)).1) =
      ![0, 0, -u.1, 0, -u.2] := by
  have hΩ : p ∈ Ω := (charts.moser i).baseWithin hm
  have hR := (data p hΩ).1
  have zero : ‖(0 : Point)‖ < R / 5 := by simp; linarith
  have n1 : ‖u.1‖ < 5 / 4 := by linarith
  have n2 : ‖u.2‖ < 5 / 4 := by linarith
  have z1 : CompactModelSky (![0, 0, -u.1, 0, -u.2] : P9Pt) :=
    ⟨⟨rfl, rfl, rfl⟩, (norm_neg u.1).trans_le h1, (norm_neg u.2).trans_le h2⟩
  have flat : generationFlatToPhysical (![0, 0, -u.1, 0, -u.2] : P9Pt) = ![0, 0, 0, u.1, u.2] := by
    funext j
    fin_cases j <;> simp [generationFlatToPhysical]
  have hit : (materialSkyBranch F Γ T R (P.physicalChart i) (p, 0, u)).1 =
      M i (p, ![0, 0, -u.1, 0, -u.2]) := by
    rw [first i p hΩ _ z1, flat]
    exact congrArg Prod.fst (centralSkyBranchValue branch (g p) (fun y => F (p, y))
      (fun x k t => Γ (p, x, k, t)) ρ R K T (data p hΩ) (P.physicalChart i) u n1 n2)
  rw [hit]
  exact ⟨⟨hΩ, zero, n1, n2⟩, (charts.moser i).markedTarget p hm _ z1,
    (charts.moser i).left (p, _) ((charts.moser i).markedSource p hm _ z1)⟩

/-- Proof of `T_6_2_an12_sky_target_v2` (`AN12SkyTargetProp`) from `T_4_2_sky_branch`. -/
theorem S_6_2_an12_sky_target_v2_v1 (branch : T_4_2_sky_branch) : T_6_2_an12_sky_target_v2 := by
  intro E _ _ Ω C P F Γ ρ R K T M O charts compact g data first joint
  have openH : ∀ i, IsOpen (materialSkyDomain (charts.moser i).base R ∩
      (fun w : MaterialSkyParameter E =>
        (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1)) ⁻¹'
          (charts.moser i).target) := by
    intro i
    have sub : materialSkyDomain (charts.moser i).base R ⊆ materialSkyDomain Ω R :=
      fun w hw => ⟨(charts.moser i).baseWithin hw.1, hw.2⟩
    have cHit : ContinuousOn (fun w : MaterialSkyParameter E =>
        (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1))
        (materialSkyDomain (charts.moser i).base R) :=
      continuous_fst.continuousOn.prodMk
        (continuous_fst.comp_continuousOn ((joint i).continuousOn.mono sub))
    exact cHit.isOpen_inter_preimage
      (isOpen_materialSkyDomain_local (charts.moser i).openBase R) (charts.moser i).openTarget
  have coreH : C ×ˢ (({0} : Set Point) ×ˢ closedBall (0 : ℂ × ℂ) 1) ⊆
      ⋂ i, (materialSkyDomain (charts.moser i).base R ∩
        (fun w : MaterialSkyParameter E =>
          (w.1, (materialSkyBranch F Γ T R (P.physicalChart i) w).1)) ⁻¹'
            (charts.moser i).target) := by
    rintro ⟨p, x, u⟩ ⟨hp, hx, hu⟩
    obtain rfl : x = 0 := mem_singleton_iff.mp hx
    have hu' := mem_closedBall_zero_iff.mp hu
    rw [Prod.norm_def, max_le_iff] at hu'
    refine mem_iInter.mpr fun i => ?_
    have hm : p ∈ (charts.moser i).base := (charts.moser i).containsParams hp
    obtain ⟨dom, tgt, _⟩ := launchPulledBranch_center branch charts g data first i hm hu'.1 hu'.2
    exact ⟨⟨hm, dom.2⟩, tgt⟩
  obtain ⟨B₂, W₂, oB₂, oW₂, CB₂, KW₂, BW₂⟩ := generalized_tube_lemma compact
    ((isCompact_singleton (x := (0 : Point))).prod (isCompact_closedBall (0 : ℂ × ℂ) 1))
    (isOpen_iInter_of_finite openH) coreH
  obtain ⟨X₂, U₂, oX₂, _, X₂0, U₂K, XUW₂⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Point))) (isCompact_closedBall (0 : ℂ × ℂ) 1) oW₂ KW₂
  refine ⟨B₂, X₂, oB₂, CB₂, oX₂, X₂0 (mem_singleton 0), ?_⟩
  intro p hp x hx i u h1 h2
  have hu : u ∈ closedBall (0 : ℂ × ℂ) 1 := mem_closedBall_zero_iff.mpr
    (by rw [Prod.norm_def, max_le_iff]; exact ⟨h1, h2⟩)
  have hW : ((x : Point), u) ∈ W₂ := XUW₂ (mk_mem_prod hx (U₂K hu))
  exact (mem_iInter.mp (BW₂ (mk_mem_prod hp hW)) i).2

end ProjectiveTwistorEinsteinGerms.Cards
