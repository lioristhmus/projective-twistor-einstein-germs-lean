module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_refined_root_descent_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_bridge_family_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology
open scoped unitInterval

private theorem cancel_sign {a : ℂ} (ha : a ^ 2 = 1) (b : ℂ) : b * a * a = b := by
  rw [mul_assoc, ← sq, ha, mul_one]

private theorem sign_ne {a : ℂ} (ha : a ^ 2 = 1) : a ≠ 0 := by
  rintro rfl
  simp at ha

private theorem locallySign {X : Type} [TopologicalSpace X] {U : Set X} {c : X → ℂ}
    (h : ContinuousOn c U) (hc : ∀ x ∈ U, c x ^ 2 = 1) (x : X) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[U] x, c y = c x := by
  have hn : c x ≠ -c x := by
    intro he
    apply sign_ne (hc x hx)
    have hz : (2 : ℂ) * c x = 0 := by rw [two_mul, ← sub_neg_eq_add, ← he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  filter_upwards [(h x hx).eventually (eventually_ne_nhds hn), self_mem_nhdsWithin] with y hy hy'
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((hc y hy').trans (hc x hx).symm)).resolve_right hy

/- Continue signs along a path. Consistency along *every* segment in
one chart allows a neighbouring path to use the same subdivision, even
when its own chosen construction used different charts and cuts. -/
private theorem alongPath {α : Type} (V : α → Set I) (c : α → α → I → ℂ)
    (ho : ∀ i, IsOpen (V i)) (hc : ∀ x, ∃ i, x ∈ V i)
    (hh : ∀ i j, ContinuousOn (c i j) (V i ∩ V j) ∧
      (∀ x ∈ V i ∩ V j, c i j x ^ 2 = 1) ∧
      ∀ k, ∀ x ∈ V i ∩ V j ∩ V k, c i j x * c j k x = c i k x)
    (o : α) (h₀ : 0 ∈ V o) :
    ∃ d : I → α → ℂ,
      (∀ i, d 0 i = c o i 0) ∧
      (∀ t i, t ∈ V i → d t i ^ 2 = 1) ∧
      (∀ t i j, t ∈ V i ∩ V j → d t i * c i j t = d t j) ∧
      ∀ i a b, a ≤ b → Icc a b ⊆ V i → d a i = d b i := by
  have eqSeg i j a b (hab : a ≤ b) (h : Icc a b ⊆ V i ∩ V j) : c i j a = c i j b := by
    apply isPreconnected_Icc.induction₂ (fun x y => c i j x = c i j y) _
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    intro x hx
    exact (locallySign ((hh i j).1.mono h) (fun z hz => (hh i j).2.1 z (h hz)) x hx).mono
      fun _ e => e.symm
  obtain ⟨t,ht,hm,⟨N,hN⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun x _ => mem_iUnion.mpr (hc x))
  have run (n : ℕ) : ∃ d : I → α → ℂ,
      (∀ i, d 0 i = c o i 0) ∧
      (∀ u ≤ t n, ∀ i, u ∈ V i → d u i ^ 2 = 1) ∧
      (∀ u ≤ t n, ∀ i j, u ∈ V i ∩ V j → d u i * c i j u = d u j) ∧
      ∀ i a b, a ≤ b → b ≤ t n → Icc a b ⊆ V i → d a i = d b i := by
    induction n with
    | zero =>
      rw [ht]
      refine ⟨fun _ i => c o i 0, fun _ => rfl, ?_, ?_, fun _ _ _ _ _ _ => rfl⟩
      · intro u hu i hi
        obtain rfl : u = 0 := le_antisymm hu bot_le
        exact (hh o i).2.1 _ ⟨h₀,hi⟩
      · intro u hu i j hij
        obtain rfl : u = 0 := le_antisymm hu bot_le
        exact (hh o i).2.2 j _ ⟨⟨h₀,hij.1⟩,hij.2⟩
    | succ n ih =>
      obtain ⟨d,hd,hq,he,hr⟩ := ih
      obtain ⟨i,hi⟩ := hs n
      have h0 := hi (left_mem_Icc.mpr (hm (Nat.le_succ n)))
      let f := fun u j => if u ≤ t n then d u j else d (t n) i * c i j u
      have hF (u) (hu : u ∈ Icc (t n) (t (n+1))) (j) (hj : u ∈ V j) :
          f u j = d (t n) i * c i j u := by
        dsimp [f]
        split
        · rename_i h
          obtain rfl : u = t n := le_antisymm h hu.1
          exact (he _ le_rfl _ _ ⟨h0,hj⟩).symm
        · rfl
      refine ⟨f,fun j => (ite_eq_left (show (0 : I) ≤ t n from bot_le)).trans (hd j),?_,?_,?_⟩
      · intro u hu j hj
        by_cases h : u ≤ t n
        · simpa only [f,ite_eq_left h] using hq u h j hj
        have hu' := show u ∈ Icc (t n) (t (n+1)) from ⟨le_of_not_ge h,hu⟩
        rw [hF u hu' j hj,mul_pow,hq _ le_rfl _ h0,(hh i j).2.1 _ ⟨hi hu',hj⟩,one_mul]
      · intro u hu j k hjk
        by_cases h : u ≤ t n
        · simpa only [f,ite_eq_left h] using he u h j k hjk
        have hu' := show u ∈ Icc (t n) (t (n+1)) from ⟨le_of_not_ge h,hu⟩
        rw [hF u hu' j hjk.1,hF u hu' k hjk.2,mul_assoc,
          (hh i j).2.2 k u ⟨⟨hi hu',hjk.1⟩,hjk.2⟩]
      · intro j a b hab hb hj
        by_cases h : b ≤ t n
        · simpa only [f,ite_eq_left h,ite_eq_left (hab.trans h)] using hr j a b hab h hj
        have h' := le_of_not_ge h
        rw [hF b ⟨h',hb⟩ j (hj (right_mem_Icc.mpr hab))]
        rcases le_total a (t n) with ha | ha
        · have htn := hj ⟨ha,h'⟩
          have e := eqSeg i j _ _ h'
            (fun w hw => ⟨hi ⟨hw.1,hw.2.trans hb⟩,hj ⟨ha.trans hw.1,hw.2⟩⟩)
          rw [← e,he _ le_rfl _ _ ⟨h0,htn⟩]
          simpa only [f,ite_eq_left ha] using hr j a _ ha le_rfl (Icc_subset_Icc le_rfl h' |>.trans hj)
        · rw [hF a ⟨ha,hab.trans hb⟩ j (hj (left_mem_Icc.mpr hab)),
            eqSeg i j a b hab (fun _ hw => ⟨hi ⟨ha.trans hw.1,hw.2.trans hb⟩,hj hw⟩)]
  obtain ⟨d,hd,hq,he,hr⟩ := run N
  rw [hN _ le_rfl] at hq he hr
  exact ⟨d, hd, fun u => hq u le_top, fun u => he u le_top, fun i a b h => hr i a b h le_top⟩

private theorem liftSigns {X Y α : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (V : α → Set X) (c : α → α → X → ℂ)
    (ho : ∀ i, IsOpen (V i)) (hc : ∀ x, ∃ i, x ∈ V i)
    (hh : ∀ i j, ContinuousOn (c i j) (V i ∩ V j) ∧
      (∀ x ∈ V i ∩ V j, c i j x ^ 2 = 1) ∧
      ∀ k, ∀ x ∈ V i ∩ V j ∩ V k, c i j x * c j k x = c i k x)
    (H : I × Y → X) (hH : Continuous H) (x₀ : X) (h₀ : ∀ y, H (0,y) = x₀) :
    ∃ d : α → Y → ℂ, (∀ i y, H (1,y) ∈ V i → d i y ^ 2 = 1) ∧
      (∀ i y, H (1,y) ∈ V i → ∀ᶠ z in 𝓝 y, d i z = d i y) ∧
      ∀ i j y, H (1,y) ∈ V i ∩ V j → d i y * c i j (H (1,y)) = d j y := by
  obtain ⟨o,ho'⟩ := hc x₀
  let p := fun y t => H (t,y)
  have hp y : Continuous (p y) := hH.comp (continuous_id.prodMk continuous_const)
  have pull y := alongPath (fun i => p y ⁻¹' V i) (fun i j => c i j ∘ p y)
    (fun i => (ho i).preimage (hp y)) (fun t => hc (p y t))
    (fun i j => ⟨(hh i j).1.comp (hp y).continuousOn (fun _ h => h),
      fun _ h => (hh i j).2.1 _ h, fun k _ h => (hh i j).2.2 k _ h⟩)
    o (show H (0,y) ∈ V o by rw [h₀]; exact ho')
  choose d hd hq he hr using pull
  refine ⟨fun i y => d y 1 i,fun i y => hq y 1 i, ?_,fun i j y => he y 1 i j⟩
  intro i y hi
  obtain ⟨t,ht,hm,⟨N,hN⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun j => (ho j).preimage (hp y)) (fun a _ => mem_iUnion.mpr (hc (p y a)))
  have step (n : ℕ) (j : α) (hj : p y (t n) ∈ V j) : ∀ᶠ z in 𝓝 y, d z (t n) j = d y (t n) j := by
    induction n generalizing j with
    | zero =>
      rw [ht]
      exact Eventually.of_forall fun z => by
        rw [hd,hd]
        simp only [Function.comp_apply,p,h₀]
    | succ n ih =>
      obtain ⟨a,ha⟩ := hs n
      have hle := hm (Nat.le_succ n)
      have h₁ := ha (left_mem_Icc.mpr hle)
      have h₂ := ha (right_mem_Icc.mpr hle)
      have htube : Icc (t n) (t (n+1)) ×ˢ {y} ⊆ H ⁻¹' V a := by
        rintro ⟨w,z⟩ ⟨hw,hz⟩
        obtain rfl : z = y := hz
        exact ha hw
      obtain ⟨U,W,_,hW,hU,hy,huw⟩ := generalized_tube_lemma isClosed_Icc.isCompact
        isCompact_singleton ((ho a).preimage hH) htube
      have htgt : Continuous (fun z => p z (t (n+1))) :=
        hH.comp (continuous_const.prodMk continuous_id)
      have hop := (ho a).inter (ho j)
      have hmj : p y (t (n+1)) ∈ V a ∩ V j := ⟨h₂,hj⟩
      have hloc := locallySign (hh a j).1 (hh a j).2.1 _ hmj
      rw [hop.nhdsWithin_eq hmj] at hloc
      filter_upwards [ih a h₁, hW.mem_nhds (hy (mem_singleton y)),
        htgt.continuousAt.eventually hloc, htgt.continuousAt.eventually (hop.eventually_mem hmj)]
        with z hz hzW hc' hj'
      have ez := hr z a _ _ hle (fun w hw => huw (show (w,z) ∈ U ×ˢ W from ⟨hU hw,hzW⟩))
      rw [← he z _ a j hj',← he y _ a j hmj,← ez,← hr y a _ _ hle ha,hz]
      exact congrArg (_ * ·) hc'
  simpa only [hN _ le_rfl] using step N i (by rw [hN _ le_rfl]; exact hi)

private theorem slit_nonzero {b : Bool} {z : ℂ} (hz : z ∈ f1SlitPlane b) : z ≠ 0 := by
  intro he
  subst z
  cases b <;> exact hz ⟨rfl,le_rfl⟩

private theorem slit_segment (b : Bool) (t : I) (z : ℂ) (hz : z ∈ f1SlitPlane b) :
    (1 - ((t : ℝ) : ℂ)) * (if b then -1 else 1) + ((t : ℝ) : ℂ) * z ∈ f1SlitPlane b := by
  rcases t with ⟨t, ht, ht'⟩
  cases b <;> simp [f1SlitPlane,Complex.mul_re,Complex.mul_im] at hz ⊢
  all_goals
    intro h
    rcases h with h | h
    · subst t
      norm_num
    · specialize hz h
      by_cases e : t = 0
      · subst t
        norm_num
      have ht0 : 0 < t := lt_of_le_of_ne ht (Ne.symm e)
      first | linarith [mul_pos ht0 hz] | linarith [mul_neg_of_pos_of_neg ht0 hz]

private theorem slitOpen (J : F1ConeCoverIdx) (z : F1QuadricPt) (hz : z ∈ f1SkyConeSlitDom J) :
    ∀ᶠ w in 𝓝[f1SkyConeSet] z, w ∈ f1SkyConeSlitDom J := by
  have hs : IsOpen (f1SlitPlane J.2) := by
    cases J.2
    · exact (isClosed_eq Complex.continuous_im continuous_const |>.inter
        (isClosed_le Complex.continuous_re continuous_const)).isOpen_compl
    · exact (isClosed_eq Complex.continuous_im continuous_const |>.inter
        (isClosed_le continuous_const Complex.continuous_re)).isOpen_compl
  have hc : Continuous (f1SkyConeSlot J.1) := by
    change Continuous (fun x => f1SkyConeSlot J.1 x)
    rcases J with ⟨⟨_ | _,_ | _⟩,_⟩ <;> simp only [f1SkyConeSlot] <;> fun_prop
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((hs.preimage hc).mem_nhds hz.2)] with w hw he
  exact ⟨hw,he⟩

private theorem contractSlit (hF : T_f_3_fixed_quantization_and_sky_points_v1)
    (J : F1ConeCoverIdx) :
    ∃ (H : I × ↥(f1SkyConeSlitDom J) → ↥f1SkyConeSet) (z₀ : ↥f1SkyConeSet),
      Continuous H ∧ (∀ y, H (0,y) = z₀) ∧ (∀ y, (H (1,y)).val = y.val) := by
  let Y := ↥(f1SkyConeSlitDom J)
  let p : Y → ℂ × ℂ × ℂ := fun y => f1SkyConeChartCoord J.1 y.val
  have hslot (z : F1QuadricPt) : (f1SkyConeChartCoord J.1 z).2.2 = f1SkyConeSlot J.1 z := by
    rcases J with ⟨⟨_ | _,_ | _⟩,_⟩ <;> rfl
  have hp y : (p y).2.2 ∈ f1SlitPlane J.2 := by
    dsimp [p]; rw [hslot]; exact y.property.2
  have hpc : Continuous p := by
    have hne y := slit_nonzero (hp y)
    rcases J with ⟨⟨_ | _,_ | _⟩,_⟩ <;>
      simp only [p,f1SkyConeChartCoord] at hne ⊢ <;> fun_prop (disch := exact hne _)
  let a : ℂ := if J.2 then -1 else 1
  have ha : a ≠ 0 := by dsimp [a]; split <;> simp
  let R := f1SkyConeChartInv J.1
  have hR : Continuous R := by
    change Continuous (fun w => f1SkyConeChartInv J.1 w)
    rcases J with ⟨⟨_ | _,_ | _⟩,_⟩ <;> simp only [f1SkyConeChartInv] <;> fun_prop
  have hmem (w : ℂ × ℂ × ℂ) (hw : w.2.2 ≠ 0) : R w ∈ f1SkyConeSet :=
    (hF.2.2.2.2.2.1.2.2.1 J.1 w hw).1.1
  let L := fun x : I × Y =>
    let t := ((x.1 : ℝ) : ℂ)
    let w := p x.2
    (t * w.1,t * w.2.1,(1-t)*a + t*w.2.2)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have h x := hmem (L x) (slit_nonzero (slit_segment J.2 x.1 _ (hp x.2)))
  refine ⟨fun x => ⟨_,h x⟩, ⟨_,hmem (0,0,a) ha⟩, (hR.comp hL).subtype_mk h,?_,?_⟩
  · intro y
    apply Subtype.ext
    simp [L]
  · intro y
    have hy : y.val ∈ f1SkyConeChartDom J.1 := ⟨y.property.1,slit_nonzero y.property.2⟩
    simpa [L,p,R] using (hF.2.2.2.2.2.1.2.1 J.1 y.val hy).2

private theorem propagate {α T : Type} (hF : T_f_3_fixed_quantization_and_sky_points_v1)
    (Z : α → Set F1QuadricPt) (ho : ∀ i, IsOpen (Z i))
    (hne : ∀ i, (f1SkyConeSet ∩ Z i).Nonempty)
    (hc : ∀ z ∈ f1SkyConeSet, ∃ i, z ∈ f1SkyConeSet ∩ Z i)
    (l : Filter T) (a : α → T → ℂ)
    (he : ∀ i j, ∀ z ∈ (f1SkyConeSet ∩ Z i) ∩ (f1SkyConeSet ∩ Z j), a i =ᶠ[l] a j)
    (i j : α) : a i =ᶠ[l] a j := by
  obtain ⟨x,hx⟩ := hne i
  obtain ⟨y,hy⟩ := hne j
  obtain ⟨p,hp,h0,h1,hm⟩ := hF.2.2.2.2.2.2.1.2.2.1 _ hx.1 _ hy.1
  classical
  let ix := fun t => if h : t ∈ Icc (0 : ℝ) 1 then (hc _ (hm t h)).choose else i
  have hs t (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ f1SkyConeSet ∩ Z (ix t) := by
    simpa only [ix,dite_eq_left ht] using (hc _ (hm t ht)).choose_spec
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  apply (he i (ix 0) (p 0) ⟨h0.symm ▸ hx,hs _ h0'⟩).trans
  apply EventuallyEq.trans _ (he (ix 1) j (p 1) ⟨hs _ h1',h1.symm ▸ hy⟩)
  apply isPreconnected_Icc.induction₂ (fun s t => a (ix s) =ᶠ[l] a (ix t)) _
    (fun _ _ _ _ _ _ => EventuallyEq.trans) (fun _ _ _ _ => EventuallyEq.symm) h0' h1'
  intro t ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (((ho (ix t)).preimage hp).mem_nhds (hs _ ht).2)] with u hu hmem
  exact he _ _ (p u) ⟨⟨hm u hu,hmem⟩,hs _ hu⟩

private theorem fixedSigns (hF : T_f_3_fixed_quantization_and_sky_points_v1)
    (hB : T_h_4c2b_hom_bridge_family_v1)
    {α : Type} (Z : α → Set F1QuadricPt) (c : α → α → F1QuadricPt → ℂ)
    (o : α)
    (ho : ∀ i, IsOpen (Z i) ∧ (f1SkyConeSet ∩ Z i).Nonempty ∧ IsPreconnected (f1SkyConeSet ∩ Z i))
    (hc : ∀ z ∈ f1SkyConeSet, ∃ i, z ∈ f1SkyConeSet ∩ Z i)
    (hh : ∀ i j, ContinuousOn (c i j) ((f1SkyConeSet ∩ Z i) ∩ (f1SkyConeSet ∩ Z j)) ∧
      (∀ z ∈ (f1SkyConeSet ∩ Z i) ∩ (f1SkyConeSet ∩ Z j), c i j z ^ 2 = 1) ∧
      ∀ k, ∀ z ∈ (f1SkyConeSet ∩ Z i) ∩ (f1SkyConeSet ∩ Z j) ∩ (f1SkyConeSet ∩ Z k),
        c i j z * c j k z = c i k z) :
    ∃ b : α → ℂ, b o = 1 ∧ (∀ i, b i ^ 2 = 1) ∧
      ∀ i j, ∀ z ∈ (f1SkyConeSet ∩ Z i) ∩ (f1SkyConeSet ∩ Z j), b i * c i j z = b j := by
  classical
  let U := fun i => f1SkyConeSet ∩ Z i
  let V := fun i => {z : ↥f1SkyConeSet | z.val ∈ Z i}
  let W := f1SkyConeSlitDom
  have hin {z : ↥f1SkyConeSet} {i} (h : z ∈ V i) : z.val ∈ U i := ⟨z.property,h⟩
  have localFrame (J : F1ConeCoverIdx) : ∃ d : α → F1QuadricPt → ℂ,
      (∀ i, ∀ z ∈ W J ∩ U i, d i z ^ 2 = 1) ∧
      (∀ i, ∀ z ∈ W J ∩ U i, ∀ᶠ w in 𝓝[W J] z, d i w = d i z) ∧
      ∀ i j, ∀ z ∈ W J ∩ (U i ∩ U j), d i z * c i j z = d j z := by
    obtain ⟨H,x,hH,h₀,h₁⟩ := contractSlit hF J
    obtain ⟨d,hq,hl,he⟩ := liftSigns V (fun i j z => c i j z.val)
      (fun i => (ho i).1.preimage continuous_subtype_val)
      (fun z => (hc z.val z.property).imp fun _ h => h.2)
      (fun i j => ⟨(hh i j).1.comp continuous_subtype_val.continuousOn
          (fun _ h => ⟨hin h.1,hin h.2⟩),
        fun _ h => (hh i j).2.1 _ ⟨hin h.1,hin h.2⟩,
        fun k _ h => (hh i j).2.2 k _ ⟨⟨hin h.1.1,hin h.1.2⟩,hin h.2⟩⟩) H hH x h₀
    have mem i (y : ↥(W J)) (hy : y.val ∈ U i) : H (1,y) ∈ V i := by
      change (H (1,y)).val ∈ Z i
      rw [h₁]
      exact hy.2
    let f := fun i z => if h : z ∈ W J then d i ⟨z,h⟩ else 1
    have val i (y : ↥(W J)) : f i y.val = d i y := by simp [f,y.property]
    refine ⟨f,?_,?_,?_⟩
    · intro i z hz
      rw [val i ⟨z,hz.1⟩]
      exact hq i _ (mem i _ hz.2)
    · intro i z hz
      rw [nhdsWithin_eq_map_subtype_coe hz.1, eventually_map]
      filter_upwards [hl i ⟨z,hz.1⟩ (mem i _ hz.2)] with w hw
      rw [val i w,val i ⟨z,hz.1⟩,hw]
    · intro i j z hz
      have eq := he i j ⟨z,hz.1⟩ ⟨mem i _ hz.2.1,mem j _ hz.2.2⟩
      rw [h₁] at eq
      rw [val i ⟨z,hz.1⟩,val j ⟨z,hz.1⟩]
      exact eq
  choose d hq hl he using localFrame
  let ix := fun z => if h : z ∈ f1SkyConeSet then (hc z h).choose else o
  have hi z (hz : z ∈ f1SkyConeSet) : z ∈ U (ix z) := by
    simpa only [ix,dite_eq_left hz] using (hc _ hz).choose_spec
  let g := fun J K z => d J (ix z) z * d K (ix z) z
  have hv J K z (hz : z ∈ W J ∩ W K) i (h : z ∈ U i) :
      g J K z = d J i z * d K i z := by
    have hz' := hi z h.1
    rw [← he J _ _ _ ⟨hz.1,hz',h⟩,← he K _ _ _ ⟨hz.2,hz',h⟩,mul_mul_mul_comm,
      ← sq,(hh _ _).2.1 z ⟨hz',h⟩,mul_one]
  have hgs J K z (hz : z ∈ W J ∩ W K) : g J K z ^ 2 = 1 := by
    have h := hi z hz.1.1
    rw [hv J K z hz _ h,mul_pow,hq J _ z ⟨hz.1,h⟩,hq K _ z ⟨hz.2,h⟩,one_mul]
  have hg : f1IsConeLocalSystem g := by
    refine ⟨?_,fun J K z hz => sign_ne (hgs J K z hz),?_,?_⟩
    · intro J K z hz
      have h := hi z hz.1.1
      have hf : ∀ᶠ w in 𝓝[W J ∩ W K] z, g J K w = g J K z := by
        filter_upwards [self_mem_nhdsWithin,
          (hl J _ z ⟨hz.1,h⟩).filter_mono (nhdsWithin_mono z inter_subset_left),
          (hl K _ z ⟨hz.2,h⟩).filter_mono (nhdsWithin_mono z inter_subset_right),
          mem_nhdsWithin_of_mem_nhds ((ho _).1.mem_nhds h.2)] with w hw hj hk hw'
        rw [hv J K w hw (ix z) ⟨hw.1.1,hw'⟩,hj,hk]
      obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp hf
      exact ⟨r,hr,fun w hw hd => hr' ⟨hd,hw⟩⟩
    · intro J z hz
      exact (sq _).symm.trans (hq J (ix z) z ⟨hz,hi z hz.1⟩)
    · intro J K L z hz
      change (_ * d K (ix z) z) * (d K (ix z) z * _) = _
      rw [← mul_assoc,cancel_sign (hq K _ _ ⟨hz.1.2,hi z hz.1.1.1⟩)]
  let J₀ : F1ConeCoverIdx := ((false,false),false)
  let z₀ : F1QuadricPt := (Complex.I,Complex.I,Complex.I,Complex.I)
  have h₀ : z₀ ∈ f1SkyConeSet := ⟨fun e => Complex.I_ne_zero (congrArg Prod.fst e),rfl⟩
  have hz₀ : ∀ J, z₀ ∈ W J := by
    rintro ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;> simp [z₀,W,f1SkyConeSlitDom,h₀,f1SkyConeSlot,f1SlitPlane]
  obtain ⟨_,_,_,_,bridge,_⟩ := hB ℂ univ (fun _ => g) J₀ (fun _ => 1) (fun _ => 1)
    (fun _ _ => hg) (fun _ => analyticOnNhd_const) analyticOnNhd_const analyticOnNhd_const
    (fun _ _ => one_ne_zero) (fun _ _ => one_ne_zero)
  let a := fun J => (g J J₀ z₀)⁻¹
  have ha J : a J ^ 2 = 1 := by
    dsimp [a]; rw [inv_pow,hgs J J₀ _ ⟨hz₀ J,hz₀ J₀⟩,inv_one]
  let slit := fun z => if h : z ∈ f1SkyConeSet then
    (hF.2.2.2.2.2.2.2.1.1 z h).choose else J₀
  have hs z (hz : z ∈ f1SkyConeSet) : z ∈ W (slit z) := by
    simpa only [slit,dite_eq_left hz] using (hF.2.2.2.2.2.2.2.1.1 z hz).choose_spec
  let u := fun i z => a (slit z) * d (slit z) i z
  have hu i z (hz : z ∈ U i) J (h : z ∈ W J) : u i z = a J * d J i z := by
    have h' := hs z hz.1
    have hb : a J * g J (slit z) z = a (slit z) :=
      (bridge 0 trivial J _ z ⟨h,h'⟩).1
    rw [hv _ _ z ⟨h,h'⟩ i hz,← mul_assoc] at hb
    change a (slit z) * _ = _
    rw [← hb,cancel_sign (hq _ _ _ ⟨h',hz⟩)]
  have constant i (z w) (hz : z ∈ U i) (hw : w ∈ U i) : u i z = u i w := by
    apply (ho i).2.2.induction₂ (fun x y => u i x = u i y) _
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hz hw
    intro x hx
    have hx' := hs x hx.1
    have hm : W (slit x) ∈ 𝓝[U i] x :=
      (slitOpen _ _ hx').filter_mono (nhdsWithin_mono _ inter_subset_left)
    filter_upwards [self_mem_nhdsWithin,hm,(hl _ i x ⟨hx',hx⟩).filter_mono
      (nhdsWithin_le_of_mem hm)] with y hy hy' heq
    rw [hu _ y hy _ hy',heq]
  choose p hp using fun i => (ho i).2.1
  have hsq i : u i (p i) ^ 2 = 1 := by
    dsimp [u]
    rw [mul_pow,ha,hq _ i _ ⟨hs _ (hp i).1,hp i⟩,one_mul]
  refine ⟨fun i => u o (p o) * u i (p i), (sq _).symm.trans (hsq o), ?_, ?_⟩
  · intro i
    rw [mul_pow,hsq,hsq,one_mul]
  · intro i j z hz
    dsimp only
    rw [constant i _ z (hp i) hz.1,constant j _ z (hp j) hz.2,mul_assoc]
    dsimp [u]
    rw [mul_assoc (a (slit z)) _ (c i j z),he _ i j z ⟨hs _ hz.1.1,hz⟩]

/-- Compare at one parameter, then propagate equality of parameter
germs along the cone. Separate continuity on actual overlaps suffices. -/
theorem S_h_3_refined_root_descent_v5_v1
    (hF : T_f_3_fixed_quantization_and_sky_points_v1)
    (hB : T_h_4c2b_hom_bridge_family_v1) : T_h_3_refined_root_descent_v5 := by
  classical
  intro E α _ _ S Z o c U solves hs ho hc hh hcont
  have h s (hs' : s ∈ S) := fixedSigns hF hB Z (c s) o ho hc (hh s hs')
  let b := fun s => if h' : s ∈ S then (h s h').choose else fun _ => (1 : ℂ)
  have hb s (h' : s ∈ S) : b s o = 1 ∧ (∀ i, b s i ^ 2 = 1) ∧ solves s (b s) := by
    dsimp only [b]
    rw [dite_eq_left h']
    exact (h s h').choose_spec
  have hp := @propagate α E hF Z (fun i => (ho i).1) (fun i => (ho i).2.1) hc
  have localEq i s (hx : s ∈ S) : ∀ᶠ t in 𝓝 s, b t i = b s i := by
    let a := fun j t => b t j * b s j
    have he j k z (hz : z ∈ U j ∩ U k) : a j =ᶠ[𝓝 s] a k := by
      have hloc := locallySign (hcont j k z hz) (fun t ht => (hh t ht j k).2.1 _ hz) s hx
      rw [hs.nhdsWithin_eq hx] at hloc
      filter_upwards [hs.mem_nhds hx,hloc] with t ht ht'
      dsimp only [a]
      rw [← (hb t ht).2.2 j k z hz,← (hb s hx).2.2 j k z hz,ht',mul_mul_mul_comm,← sq,
        (hh s hx j k).2.1 _ hz,mul_one]
    filter_upwards [hp (𝓝 s) a he i o,hs.mem_nhds hx] with t ht ht'
    dsimp only [a] at ht
    rw [(hb s hx).1,(hb t ht').1,one_mul,← (hb s hx).2.1 i,sq] at ht
    exact mul_right_cancel₀ (sign_ne ((hb s hx).2.1 i)) ht
  refine ⟨b,fun i => ⟨fun s hx => (show AnalyticAt ℂ (fun _ : E => b s i) s from analyticAt_const).congr ((localEq i s hx).mono fun _ e => e.symm),localEq i⟩,?_⟩
  intro s hx
  obtain ⟨h1,hq,he⟩ := hb s hx
  refine ⟨h1,hq,he,?_⟩
  intro f hf
  let a := fun i (_ : E) => f i * b s i
  have eq i j z (hz : z ∈ U i ∩ U j) : a i =ᶠ[pure s] a j := by
    apply Eventually.of_forall
    intro t
    dsimp only [a]
    rw [← hf i j z hz,← he i j z hz,mul_mul_mul_comm,← sq,(hh s hx i j).2.1 _ hz,mul_one]
  have hu i : f i = f o * b s i := by
    have h' : f i * b s i = f o * b s o := show a i s = a o s from hp (pure s) a eq i o
    rw [h1,mul_one] at h'
    rw [← h',cancel_sign (hq i)]
  exact ⟨hu, fun h' => h' o, fun h' i => by rw [hu i,mul_pow,h',hq,one_mul]⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
