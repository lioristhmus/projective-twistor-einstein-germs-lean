module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_projective_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_joint_operator_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_same_packet_quantization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_common_amplitude_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_quantized_atlas_to_relative_family_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix



set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private lemma gen_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (w : ℂ × ℂ),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' w := by
  have h1 : ∀ (a : Bool) (ζ : ℂ), ∃ (a' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same a ζ a' ξ := fun a ζ => by
    by_cases h : ‖ζ‖ ≤ 1
    · exact ⟨a, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h
      have hne : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
      refine ⟨!a, ζ⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hne, rfl⟩⟩
      rw [norm_inv, inv_le_one_iff₀]; exact Or.inr h.le
  obtain ⟨ab1', w1, hw1, hs1⟩ := h1 ab1 z.1
  obtain ⟨ab2', w2, hw2, hs2⟩ := h1 ab2 z.2
  exact ⟨ab1', ab2', (w1, w2), hw1, hw2, hs1, hs2⟩

private theorem gen_diag (p : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord (p.1,p.2) p q = q := by
  rcases p with ⟨a,b⟩
  simp [p1p1Coord,p1FactorCoord]

theorem S_9_12_generated_projective_entry_v1_v1
    (start : T_9_12_generated_joint_operator_chart_v1)
    (packet : T_9_12_generated_same_packet_quantization_v1)
    (shrink : T_h_1_common_amplitude_restriction_v1)
    (pack : T_h_1_quantized_atlas_to_relative_family_v1) :
    T_9_12_generated_projective_entry_v1 := by
  intro P hP src k a ha u v B D Ω F N M X φ α c aff I E Sp Φ Ψ H b lift G Assoc
  refine ⟨shrink.1 a,?_⟩
  obtain ⟨A,d,r,V,L,C,Y,n,ref,U,K,Z,frame,Op,hAll⟩ := start hP src a ha u v
  refine ⟨A,d,r,V,L,C,Y,n,ref,U,K,Z,frame,Op,?_,hAll⟩
  obtain ⟨hao,hMA,hAN,hd,hr,hcover,hcell,hlink,hC,hclock,hZ,hvis,hjoint,hframe,hop⟩ := hAll
  intro V' E' U' C' _ _ _ _ r₀ Δ hΔ
  obtain ⟨W,Tin,htin,htr,hw,ha₀,hΔ₀,hω,hM,haL⟩ := shrink.2 a r₀ Δ A ha hΔ hao hMA
  refine ⟨W,Tin,htin,htr,hw,ha₀,hΔ₀,hω,hM,?_⟩
  let a₀ : GenerationInput k := {a with base := W}
  let G₀ := W ×ˢ ball (0 : ℂ) Tin
  let O := fun p t => Op (p,t)
  let sites := M ×ˢ ({0} : Set MPt)
  let J := ball (0 : MPt) d
  let Pt := G₀ ×ˢ J
  let K₀ := fun i => sites ×ˢ ((fun q : ℂ × ℂ => (![q.1,q.2] : H3ModQ)) '' K i)
  let σ := fun j => ((ref j).2,(ref j).1)
  have og : IsOpen G₀ := ha₀.1.prod isOpen_ball
  have opt : IsOpen Pt := og.prod isOpen_ball
  have hPt : Pt ⊆ A ×ˢ J := prod_mono_left hω
  have hsite : sites ⊆ Pt := prod_mono hM (singleton_subset_iff.mpr (mem_ball_self hd))
  have hK : IsCompact sites := (ha.2.1.prod (isCompact_closedBall _ _)).prod isCompact_singleton
  have hEq (s) (h : s ∈ A) : opToCalibratedAffine (Op s) = Z s := by
    obtain ⟨_,_,he,_⟩ := hop s h
    exact he
  have hpatch (s) (h : s ∈ A) : ∀ i, (Op s).modPatch i = σ i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := hop s h
    exact hh
  have hAt (s) (h : s ∈ A) (i j) :
      (Op s).phiY i j = φ s (ref i) (ref j) ∧
      (Op s).cY i j = c s (ref i) (ref j) ∧
      (Op s).u1Shift i j = aff s (ref i) (ref j) := by
    obtain ⟨_,_,_,_,_,_,hφ,_,hc,hu,_⟩ := hZ s h
    obtain ⟨_,_,_,_,hφ',_,hc',hu',_⟩ := hC s h
    change (opToCalibratedAffine (Op s)).phi i j = _ ∧
      (opToCalibratedAffine (Op s)).c i j = _ ∧ (opToCalibratedAffine (Op s)).a i j = _
    rw [hEq s h,hφ,hc,hu,hφ',hc',hu']
    exact ⟨rfl,rfl,rfl⟩
  have hK₀ (i : Fin n) (z) (hz : z ∈ K₀ i) : z.1 ∈ sites ∧ (z.2 0,z.2 1) ∈ K i := by
    obtain ⟨q,hq,heq⟩ := hz.2
    exact ⟨hz.1,by rw [← heq]; exact hq⟩
  have hKo (s : F × MPt) (hs : s ∈ sites) (i : Fin n) (q) (hq : q ∈ K i) :
      AtlasInChart (Op s.1).OY ((Op s.1).Q s.2 (σ i).1 (σ i).2 q) i := by
    have h := hPt (hsite hs)
    change AtlasInChart (opToCalibratedAffine (Op s.1)).O
      ((opToCalibratedAffine (Op s.1)).Q s.2 (σ i).1 (σ i).2 q) i
    rw [hEq _ h.1]
    exact ((hvis s h _ _ q i).1).mpr ⟨q,closedBall_subset_ball hr ((hcell i).2.2.2.1 hq),
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,(hcell i).2.2.2.2 s h hq⟩
  obtain ⟨_,_,_,_,_,_,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hsp := tracedRootedSourceOverlapSpec src a ha u v
  obtain ⟨_,hPar,hOp,hAssoc,hstr⟩ := packet a u v B D ha hNorm.1 hTc hsp
  let MM := ball (0 : ℂ) v.Re ×ˢ Ω
  let dom := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ B.D.chart (ref i)}
  have hswa : MapsTo (fun s : F => (s.2,s.1)) G₀ MM :=
    fun _ hs => ⟨(hAN (hω hs)).2,(hAN (hω hs)).1⟩
  have hdom (i : Fin n) : IsOpen (dom i) ∧ f1IsConic (dom i) := by
    obtain ⟨p,hp⟩ := ha.2.2.1
    have hs : (p,0) ∈ G₀ := hM ⟨hp,mem_closedBall_self zero_le_one⟩
    exact (hstr _ (hswa hs)).1.1 (ref i)
  refine pack a₀ Tin 1 Δ (fun p t => t * a.label p) O ha₀ hΔ₀ le_rfl htin haL ?_ ?_
    Pt K₀ σ og hM opt (prod_mono_right (subset_univ _)) hsite
    (fun s hs => hpatch _ (hPt hs).1) ?_ ?_ ?_ ?_ ?_ U (fun i j => L (ref i) (ref j))
    (fun i => (hcell i).1) (fun i j => (hlink (ref i) (ref j)).1) ?_ ?_
    MM (fun s => (s.2,s.1)) dom (fun i j => D.O_par (ref i) (ref j))
    (fun i j l => D.O3 (ref i) (ref j) (ref l))
    (fun i j => D.op (ref i) (ref j)) (fun i j l => Assoc (ref i) (ref j) (ref l) 1)
    (isOpen_ball.prod hsp.1) (fun _ _ => analyticAt_snd.prod analyticAt_fst) hswa
    hdom (fun i j => hOp _ _) (fun i j l => (hAssoc _ _ _).1) ?_
  · intro s hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,had,_⟩ := hop s (hω hs)
    exact had
  · intro s hs
    apply (analyticAt_const (v := (1 : ℂ))).congr
    filter_upwards [og.mem_nhds hs] with t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := hZ t (hω ht)
    change 1 = (opToCalibratedAffine (Op t)).e0
    rw [hEq _ (hω ht),he]
    exact (hC t (hω ht)).2.2.2.2.2.2.2.2.1.symm
  · intro i
    have hc : Continuous (fun q : ℂ × ℂ => (![q.1,q.2] : H3ModQ)) := by
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
    exact hK.prod ((hcell i).2.2.1.image hc)
  · intro i z hz
    obtain ⟨hs,hq⟩ := hK₀ i z hz
    have hm := hKo z.1 hs i _ hq
    refine ⟨hs,hm,?_⟩
    have h := (hPt (hsite hs)).1
    obtain ⟨_,_,he,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,md,_⟩ := hop z.1.1 h
    change ((z.2 0,z.2 1),(1 : ℂ)) ∈ (Op z.1.1).modDom z.1.2 i
    rw [md,← he]
    exact ⟨one_ne_zero,hm⟩
  · intro s hs l m q
    obtain ⟨c',e',w,h₁,h₂,h⟩ := gen_unit_rep l m q
    have hw : w ∈ I := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le h₁ h₂
    obtain ⟨j,hj,hm⟩ := hcover (e',c') w hw
    refine ⟨j,![w.1,w.2],?_,hs,w,hm,rfl⟩
    change P1P1Same l m q (σ j).1 (σ j).2 w
    simpa [σ,hj] using h
  · intro s hs
    let X := Op s.1
    have h := (hPt hs).1
    obtain ⟨Fst,st,he,_,_,_,_,_,_,_,_,_,_,root,_,_,_,_,_,hcone,hcf,hbc,hsq,htc,_,hge⟩ := hop s.1 h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsky,_⟩ := hZ s.1 h
    have hy := hsky _ hs.2
    rw [← he] at hy
    obtain ⟨hom,hlaw,hstraight,hu⟩ := hge _ hs.2
    refine ⟨hy,congrFun hcone s.2,congrFun hcf s.2,
      fun i j => congrFun (congrFun (congrFun hbc i) j) s.2,?_,hom,hlaw,?_,fun i => (hu i).1⟩
    · intro i j q
      let x := s.2
      change (X.rootTrans i j x (X.modPatch i).1 (X.modPatch i).2 q = _) ∧ _
      refine ⟨?_,?_,?_⟩
      · change (Op s.1).rootTrans i j x ((Op s.1).modPatch i).1 ((Op s.1).modPatch i).2 q =
            h4P1RootTrans ((Op s.1).modPatch i) ((Op s.1).modPatch j) q
        rw [hpatch _ h,hpatch _ h,root,gen_diag]
      · change (Op s.1).rootSquareId i j s.2 _ _ _ = _
        rw [hsq]
      · change (Op s.1).totalCanonCocycle i j s.2 _ _ _ = _
        rw [htc]
    intro i q D' h1 h2 h3 h4 h5
    obtain ⟨r',θ,hch⟩ := hstraight i q D' h1 h2 h3 h4 h5
    exact ⟨r',θ,Fst i s.2,st i s.2,hch⟩
  · intro i
    let l := (σ i).1
    let m := (σ i).2
    let Bp := (F × MPt) × (ℂ × ℂ)
    let Vis := {p : Bp | p.1 ∈ Pt ∧ AtlasInChart (Op p.1.1).OY ((Op p.1.1).Q p.1.2 l m p.2) i}
    let Vis' := {p : Bp | p.1 ∈ A ×ˢ J ∧ AtlasInChart (Z p.1.1).O ((Z p.1.1).Q p.1.2 l m p.2) i}
    have hp (p : Bp) (h : p.1 ∈ Pt) : AtlasInChart (Op p.1.1).OY
        ((Op p.1.1).Q p.1.2 l m p.2) i ↔
        AtlasInChart (Z p.1.1).O ((Z p.1.1).Q p.1.2 l m p.2) i := by
      rw [← hEq _ (hPt h).1]
      rfl
    have e : Vis = Prod.fst ⁻¹' Pt ∩ Vis' := Set.ext fun p =>
      ⟨fun z => ⟨z.1,hPt z.1,(hp p z.1).mp z.2⟩,fun z => ⟨z.1,(hp p z.1).mpr z.2.2⟩⟩
    have ho : IsOpen Vis := by
      rw [e]
      exact (opt.preimage continuous_fst).inter (hjoint l m i).1
    have sub : Vis ⊆ Vis' := e.symm ▸ (show Prod.fst ⁻¹' Pt ∩ Vis' ⊆ Vis' from inter_subset_right)
    refine ⟨ho,?_,?_,?_⟩
    · intro p hz
      change p ∈ Vis at hz
      apply ((hjoint l m i).2 p (sub hz)).congr
      filter_upwards [ho.mem_nhds hz] with y hy
      rw [← hEq _ (hPt hy.1).1]
      rfl
    · intro p hz
      let g := fun u' : Bp => h5AN49PositionClock P u.W B (ref i) (u'.1.1,u'.1.2,u'.2)
      obtain ⟨hm,hq⟩ := hK₀ i p hz
      have hz₀ : p.1.2 = 0 := hm.2
      refine ⟨g,?_,?_⟩
      · have hc := (hclock (ref i) p.1.1 hm.1 _ ((hcell i).2.2.2.1 hq)).1
        let f := fun q : Bp => (q.1.1,q.1.2,q.2)
        have hf : AnalyticAt ℂ f (p.1,(p.2 0,p.2 1)) :=
          (analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).prod
            ((analyticAt_snd.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd)
        have hy : AnalyticAt ℂ (h5AN49PositionClock P u.W B (ref i)) (f (p.1,(p.2 0,p.2 1))) := by
          dsimp only [f]
          rw [hz₀]
          exact hc
        exact hy.comp (f := f) hf
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨hs,hj⟩ := hK₀ i y hy
      have h := hMA hs.1
      have hc := (hclock (ref i) y.1.1 hs.1 _ ((hcell i).2.2.2.1 hj)).2
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hτ,_⟩ := hZ y.1.1 h
      rw [← hEq _ h] at hτ
      have hy₀ : y.1.2 = 0 := hs.2
      rw [hy₀]
      filter_upwards [hc] with z h'
      exact (hτ _ _ _ _ i).trans h'
    intro p hz
    change p ∈ Vis at hz
    apply (hframe i p (sub hz)).congr
    filter_upwards [ho.mem_nhds hz] with y hy
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,fr,_⟩ := hop y.1.1 (hPt hy.1).1
    exact (fr _ _ _).symm
  · intro s hs
    have h := hω hs
    obtain ⟨_,_,he,_,_,_,h3,h4,_,_,_,_,_,_,h2,hu,_⟩ := hop s h
    obtain ⟨_,_,hcal,_,heU,heO,heφ,_⟩ := hZ s h
    rw [← he] at hcal heU heO heφ h3 h4
    refine ⟨hcal.1.1,hcal.1.2.1,heU,?_,hu,h2,h3,h4⟩
    intro i j
    have hy : (Op s).OY i j = _ := heO i j
    have hq : (Op s).phiY i j = _ := heφ i j
    obtain ⟨_,_,_,hO,hφ,_⟩ := hC s h
    change (Op s).OY i j = {z ∈ U i | z ∈ L (ref i) (ref j) ∧ (Op s).phiY i j z ∈ U j}
    rw [hy,hO,hq,hφ]
    ext z
    change ((z ∈ V ∧ z ∈ L (ref i) (ref j) ∧ φ s (ref i) (ref j) z ∈ V) ∧
        z ∈ U i ∧ φ s (ref i) (ref j) z ∈ U j) ↔ _
    exact ⟨fun hz => ⟨hz.2.1,hz.1.2.1,hz.2.2⟩,
      fun hz => ⟨⟨(hcell i).2.1 hz.1,hz.2.1,(hcell j).2.1 hz.2.2⟩,hz.1,hz.2.2⟩⟩
  · intro i j T
    obtain ⟨_,a1,a2,a3⟩ := hlink (ref i) (ref j)
    have sub : T ⊆ N ×ˢ closure (L (ref i) (ref j)) := prod_mono_left (hω.trans hAN)
    refine ⟨?_,?_,?_⟩
    · intro z hz
      apply (a1 z (sub hz)).congr
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (og.mem_nhds hz.1)] with y hy
      exact (congrFun (hAt y.1 (hω hy) i j).1 y.2).symm
    · intro z hz
      apply (a2 z (sub hz)).congr
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (og.mem_nhds hz.1)] with y hy
      exact (congrFun (hAt y.1 (hω hy) i j).2.1 y.2).symm
    intro z hz
    apply (a3 z (sub hz)).congr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (og.mem_nhds hz.1)] with y hy
    exact (congrFun (hAt y.1 (hω hy) i j).2.2 y.2).symm
  intro s hs
  obtain ⟨_,_,_,hs₁,hs₂,_,_,_,_,hed,ht,_⟩ := hop s (hω hs)
  exact ⟨fun i j => (hs₁ i j).trans (hPar _ _),hs₂,hed,ht⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
