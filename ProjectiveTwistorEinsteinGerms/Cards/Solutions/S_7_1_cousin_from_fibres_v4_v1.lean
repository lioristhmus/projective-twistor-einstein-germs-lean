module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_cousin_from_fibres_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_two_chart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix


private abbrev J (k : ℕ) := (GenerationParam k × MPt) × ℂ

private def radial {k : ℕ} (D : Set (J k)) : Set (J k) :=
  {u | ∃ (V : Set (GenerationParam k)) (r : ℝ) (Z : Set ℂ),
     IsOpen V ∧ IsOpen Z ∧ u ∈ ((V ×ˢ ball (0 : MPt) r) ×ˢ Z) ∧
     ((V ×ˢ ball (0 : MPt) r) ×ˢ Z) ⊆ D}

private lemma rad_open {k : ℕ} (D : Set (J k)) : IsOpen (radial D) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨V,r,Z,hV,hZ,hU,h⟩
  exact Filter.mem_of_superset (((hV.prod isOpen_ball).prod hZ).mem_nhds hU)
    fun _ hu => ⟨V,r,Z,hV,hZ,hu,h⟩

private lemma rad_near {k : ℕ} {D : Set (J k)} {q : GenerationParam k} {z : ℂ}
    (hD : IsOpen D) (hd : ((q,0),z) ∈ D) : ((q,0),z) ∈ radial D := by
  obtain ⟨P,hP,Z,hZ,h⟩ := mem_nhds_prod_iff.mp (hD.mem_nhds hd)
  obtain ⟨V,hV,W,hW,h'⟩ := mem_nhds_prod_iff.mp hP
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hW
  exact ⟨interior V,r,interior Z,isOpen_interior,isOpen_interior,
    ⟨⟨mem_interior_iff_mem_nhds.mpr hV,mem_ball_self hr⟩,mem_interior_iff_mem_nhds.mpr hZ⟩,
    (Set.prod_mono ((Set.prod_mono interior_subset hb).trans h') interior_subset).trans h⟩

private lemma rad_ball {k : ℕ} {D : Set (J k)} {t : J k} (h : t ∈ radial D) :
    ∃ r : ℝ, ‖t.1.2‖ < r ∧ ∀ x ∈ ball (0 : MPt) r, ((t.1.1,x),t.2) ∈ D := by
  obtain ⟨V,r,Z,_,_,⟨⟨h1,h2⟩,h3⟩,h⟩ := h
  exact ⟨r,mem_ball_zero_iff.mp h2,fun x hx => h ⟨⟨h1,hx⟩,h3⟩⟩

private lemma radial_subset {k : ℕ} (D : Set (J k)) : radial D ⊆ D := by
  rintro _ ⟨_,_,_,_,_,hu,h⟩
  exact h hu

private def flipZ {k : ℕ} (t : J k) : J k := (t.1,t.2⁻¹)

private lemma inv_sm {z : ℂ} (hz : (1:ℝ)/2 < ‖z‖) : ‖z⁻¹‖ < 2 := by
  rw [norm_inv,inv_lt_comm₀ (by linarith) (by norm_num)]
  simpa only [one_div] using hz

private lemma inv_lg {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < 2) : (1:ℝ)/2 < ‖z⁻¹‖ := by
  rw [norm_inv,lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hn)]
  simpa using hz

private lemma fl_an {k : ℕ} {t : J k} (hz : t.2 ≠ 0) : AnalyticAt ℂ flipZ t :=
  analyticAt_fst.prod (analyticAt_snd.inv hz)

private lemma flfl {k : ℕ} (t : J k) : flipZ (flipZ t) = t := by simp [flipZ]

private lemma diag {k : ℕ} {q : GenerationParam k} {z : ℂ}
    (x : MPt) : AnalyticAt ℂ (fun x : MPt => ((q,x),z)) x :=
  (analyticAt_const.prod analyticAt_id).prod analyticAt_const

theorem S_7_1_cousin_from_fibres_v4_v1
    (splitC : T_cousin_p1_two_chart) :
    T_7_1_cousin_from_fibres_v4 := by
  intro k ι p D c hop hc han h
  obtain ⟨U,hu,ho,hp⟩ := _root_.mem_nhds_iff.mp h
  let V (s : Bool) (i : ι) := {t : J k | t.1.1 ∈ U ∧
    (‖t.2‖ ≤ 2 → t ∈ radial (D s i)) ∧
    (1/2 ≤ ‖t.2‖ → flipZ t ∈ radial (D (!s) i))}
  have hz (t : J k) (h : 1/2 ≤ ‖t.2‖) : t.2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have vo (s i) : IsOpen (V s i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hv : ∀ᶠ u in 𝓝 t, u.1.1 ∈ U :=
      ((continuous_fst.comp continuous_fst).continuousAt).eventually (ho.mem_nhds ht.1)
    have h1 : ∀ᶠ u in 𝓝 t, ‖u.2‖ ≤ 2 → u ∈ radial (D s i) := by
      by_cases hle : ‖t.2‖ ≤ 2
      · exact ((rad_open _).eventually_mem (ht.2.1 hle)).mono fun _ h _ => h
      exact (continuous_snd.norm.continuousAt.eventually (Ioi_mem_nhds (lt_of_not_ge hle))).mono
        fun _ e l => False.elim (not_le_of_gt e l)
    have h2 : ∀ᶠ u in 𝓝 t, 1/2 ≤ ‖u.2‖ → flipZ u ∈ radial (D (!s) i) := by
      by_cases hle : 1/2 ≤ ‖t.2‖
      · exact ((fl_an (hz t hle)).continuousAt.eventually
          ((rad_open _).eventually_mem (ht.2.2 hle))).mono fun _ h _ => h
      exact (continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds (lt_of_not_ge hle))).mono
        fun _ e l => False.elim (not_le_of_gt e l)
    exact hv.and (h1.and h2)
  have sym : ∀ s i (t : J k), t.2 ≠ 0 → t ∈ V s i → flipZ t ∈ V (!s) i := by
    intro s i t hn ht
    refine ⟨ht.1,fun hl => ht.2.2 ?_,fun hl => ?_⟩
    · by_contra! hh
      exact (not_lt_of_ge hl) (by
        change 2 < ‖t.2⁻¹‖
        rw [norm_inv,lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hn)]
        simpa [one_div] using hh)
    · rw [flfl,Bool.not_not]
      apply ht.2.1
      by_contra! hh
      exact (not_lt_of_ge hl) (by
        change ‖t.2⁻¹‖ < 1/2
        rw [norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hn) (by norm_num)]
        simpa using hh)
  have vs (i : ι) (x : GenerationParam k × MPt) (z : ℂ) (hn : z ≠ 0) :
      (x,z) ∈ V false i ↔ (x,z⁻¹) ∈ V true i := by
    refine ⟨sym false i (x,z) hn, fun ht => ?_⟩
    simpa [flipZ] using sym true i (x,z⁻¹) (inv_ne_zero hn) ht
  have vc (s : Bool) (z : ℂ) : ∃ i, ((p,0),z) ∈ V s i := by
    by_cases hl : ‖z‖ ≤ 2
    · obtain ⟨i,h1,h2⟩ := hc s z hl
      exact ⟨i,hp,fun _ => rad_near (hop _ _) h1,fun h => rad_near (hop _ _) (h2 h)⟩
    · obtain ⟨i,h1,_⟩ := hc (!s) z⁻¹ (inv_sm (by linarith : (1:ℝ)/2 < ‖z‖)).le
      exact ⟨i,hp,fun h => False.elim (hl h),fun _ => rad_near (hop _ _) h1⟩
  have sc (s i j l) (t : J k) (hi : t ∈ V s i) (hj : t ∈ V s j) (hl : t ∈ V s l)
      (ht : ‖t.2‖ ≤ 2) : c s i j t + c s j l t = c s i l t := by
    obtain ⟨a,ha,h1⟩ := rad_ball (hi.2.1 ht)
    obtain ⟨b,hb,h2⟩ := rad_ball (hj.2.1 ht)
    obtain ⟨d,hd,h3⟩ := rad_ball (hl.2.1 ht)
    let r := min a (min b d)
    have hh : ‖t.1.2‖ < r := lt_min ha (lt_min hb hd)
    have h0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hh
    let g (x : MPt) := ((t.1.1,x),t.2)
    have ge : ∀ x ∈ ball (0 : MPt) r, g x ∈ D s i ∩ D s j ∩ D s l := fun x hx =>
      ⟨⟨h1 x (ball_subset_ball (min_le_left _ _) hx),
         h2 x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)⟩,
         h3 x (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)⟩
    have an : AnalyticOnNhd ℂ (fun x => c s i j (g x) + c s j l (g x)) (ball 0 r) := by
      intro x hx
      obtain ⟨⟨a,b⟩,d⟩ := ge x hx
      have ag : AnalyticAt ℂ g x := diag x
      exact ((han s i j (g x) ⟨a,b⟩).comp (f := g) ag).add ((han s j l (g x) ⟨b,d⟩).comp (f := g) ag)
    have an' : AnalyticOnNhd ℂ (fun x => c s i l (g x)) (ball 0 r) := by
      intro x hx
      exact (han s i l (g x) ⟨(ge x hx).1.1,(ge x hx).2⟩).comp (f := g) (diag x)
    refine an.eqOn_of_preconnected_of_eventuallyEq an' (convex_ball _ _).isPreconnected
      (mem_ball_self h0) ?_ (mem_ball_zero_iff.mpr hh)
    filter_upwards [hu hi.1,ball_mem_nhds _ h0] with x hx hmem
    obtain ⟨⟨u,v⟩,w⟩ := ge x hmem
    exact hx.1 s i j l t.2 u v w
  have sw (s i j) (t : J k) (hi : t ∈ V s i) (hj : t ∈ V s j)
      (hs : 1/2 ≤ ‖t.2‖) (ht : ‖t.2‖ ≤ 2) :
      c s i j t = t.2 ^ (-6 : ℤ) * c (!s) i j (flipZ t) := by
    obtain ⟨a,ha,h1⟩ := rad_ball (hi.2.1 ht)
    obtain ⟨b,hb,h2⟩ := rad_ball (hj.2.1 ht)
    obtain ⟨d,hd,h3⟩ := rad_ball (hi.2.2 hs)
    obtain ⟨e,he,h4⟩ := rad_ball (hj.2.2 hs)
    let r := min (min a b) (min d e)
    have hh : ‖t.1.2‖ < r := lt_min (lt_min ha hb) (lt_min hd he)
    have h0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hh
    let g (x : MPt) := ((t.1.1,x),t.2)
    let f (x : MPt) := ((t.1.1,x),t.2⁻¹)
    have ge : ∀ x ∈ ball (0 : MPt) r, g x ∈ D s i ∩ D s j := fun x hx =>
      ⟨h1 x (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx),
       h2 x (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)⟩
    have fe : ∀ x ∈ ball (0 : MPt) r, f x ∈ D (!s) i ∩ D (!s) j := fun x hx =>
      ⟨h3 x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx),
       h4 x (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)⟩
    have an : AnalyticOnNhd ℂ (fun x => c s i j (g x)) (ball 0 r) :=
      fun x hx => (han s i j (g x) (ge x hx)).comp (f := g) (diag x)
    have an' : AnalyticOnNhd ℂ (fun x => t.2 ^ (-6 : ℤ) * c (!s) i j (f x)) (ball 0 r) :=
      fun x hx => analyticAt_const.mul ((han (!s) i j (f x) (fe x hx)).comp (f := f) (diag x))
    refine an.eqOn_of_preconnected_of_eventuallyEq an' (convex_ball _ _).isPreconnected
      (mem_ball_self h0) ?_ (mem_ball_zero_iff.mpr hh)
    filter_upwards [hu hi.1,ball_mem_nhds _ h0] with x hx hmem
    exact hx.2 s i j t.2 (hz t hs) (ge x hmem).1 (ge x hmem).2 (fe x hmem).1 (fe x hmem).2
  let e (s : Bool) (i j : ι) (t : J k) :=
    if ‖t.2‖ < 2 then c s i j t else t.2 ^ (-6 : ℤ) * c (!s) i j (flipZ t)
  have small (s i j) (t : J k) (h : ‖t.2‖ < 2) : e s i j t = c s i j t := by simp [e,h]
  have large (s i j) (t : J k) (hi : t ∈ V s i) (hj : t ∈ V s j) (h : 1/2 ≤ ‖t.2‖) :
      e s i j t = t.2 ^ (-6 : ℤ) * c (!s) i j (flipZ t) := by
    dsimp only [e]
    split
    · exact sw s i j t hi hj h (by linarith)
    · rfl
  have diff (s i j) : DifferentiableOn ℂ (e s i j) (V s i ∩ V s j) := by
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    by_cases h : ‖t.2‖ < 2
    · have hg := han s i j t ⟨radial_subset _ (ht.1.2.1 h.le),radial_subset _ (ht.2.2.1 h.le)⟩
      apply hg.differentiableAt.congr_of_eventuallyEq
      filter_upwards [continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds h)] with z hl
      exact small s i j z hl
    have hl : 1/2 < ‖t.2‖ := by linarith
    have hn := hz t hl.le
    have hg := han (!s) i j (flipZ t)
      ⟨radial_subset _ (ht.1.2.2 hl.le),radial_subset _ (ht.2.2.2 hl.le)⟩
    have dp : DifferentiableAt ℂ (fun u : J k => u.2 ^ (-6 : ℤ) * c (!s) i j (flipZ u)) t :=
      (differentiableAt_snd.zpow (Or.inl hn)).mul (hg.differentiableAt.comp t (fl_an hn).differentiableAt)
    apply dp.congr_of_eventuallyEq
    filter_upwards [continuous_snd.norm.continuousAt.eventually (Ioi_mem_nhds hl),
      ((vo s i).inter (vo s j)).mem_nhds ht] with z h' h''
    exact large s i j z h''.1 h''.2 h'.le
  have coc (s i j l) (t : J k) (h : t ∈ V s i ∩ V s j ∩ V s l) :
      e s i j t + e s j l t = e s i l t := by
    obtain ⟨⟨hi,hj⟩,hl⟩ := h
    by_cases hh : ‖t.2‖ < 2
    · rw [small _ _ _ _ hh,small _ _ _ _ hh,small _ _ _ _ hh]
      exact sc _ _ _ _ _ hi hj hl hh.le
    · have h1 : 1/2 < ‖t.2‖ := by linarith
      have hn := hz t h1.le
      rw [large _ _ _ _ hi hj h1.le,large _ _ _ _ hj hl h1.le,large _ _ _ _ hi hl h1.le,← mul_add]
      rw [sc _ _ _ _ _ (sym s i t hn hi) (sym s j t hn hj) (sym s l t hn hl) (inv_sm h1).le]
  have swap (i j : ι) (x : GenerationParam k × MPt) (z : ℂ) (hn : z ≠ 0)
      (hi : (x,z) ∈ V false i) (hj : (x,z) ∈ V false j) :
      e false i j (x,z) = z ^ (-6 : ℤ) * e true i j (x,z⁻¹) := by
    by_cases hh : ‖z‖ < 2
    · rw [small false i j (x,z) hh,
        large true i j _ ((vs i x z hn).mp hi) ((vs j x z hn).mp hj) (inv_lg hn hh).le]
      simp only [flipZ,inv_inv,Bool.not_true,← mul_assoc]
      rw [← mul_zpow, mul_inv_cancel₀ hn,one_zpow,one_mul]
    · have h1 : 1/2 < ‖z‖ := by linarith
      rw [large _ _ _ _ hi hj h1.le,small true i j (x,z⁻¹) (inv_sm h1)]
      rfl
  obtain ⟨r,F,b,hr,cover,hF,hb,he,hc'⟩ := splitC _ ι (-6) V e (p,0) vo vs vc diff coc swap
    (4/3) (by norm_num)
  let Y := ball (p,(0 : MPt)) r ×ˢ ball (0 : ℂ) (4/3)
  let W (s i) := V s i ∩ Y
  have lt (u : J k) (hu : u ∈ Y) : ‖u.2‖ < 2 :=
    (mem_ball_zero_iff.mp hu.2).trans (by norm_num)
  refine ⟨r,F,b,W,hr,?_,?_,hF,hb,?_,?_⟩
  · exact fun a i => ⟨(vo a i).inter (isOpen_ball.prod isOpen_ball),
      fun u hu => radial_subset _ (hu.1.2.1 (lt u hu.2).le)⟩
  · intro a t ht z hz'
    obtain ⟨i,hi⟩ := cover a t ht z hz'
    exact ⟨i,hi,ht,mem_ball_zero_iff.mpr hz'⟩
  · intro a i j u hu
    rw [← small a i j u (lt u hu.1.2)]
    exact he _ _ _ u ⟨⟨hu.1.1,hu.2.1⟩,hu.1.2⟩
  · intro i j t z ht hlo hhi hi hj
    rw [← small false i j (t,z) (lt _ hi.2)]
    exact hc' i j t z ht hlo hhi hi.1 hj.1

end ProjectiveTwistorEinsteinGerms.Cards
