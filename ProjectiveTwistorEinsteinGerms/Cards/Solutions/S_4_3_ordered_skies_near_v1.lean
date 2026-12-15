module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ordered_skies_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_polar_second_ruling
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_segre_ordered
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_projective_bijection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_chart_lines
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_factors_stay_distinct

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

theorem S_4_3_ordered_skies_near_v1 (hmark : T_4_3_marked_polar_second_ruling)
    (horder : T_4_3_projective_segre_ordered) (hbij : T_4_3_segre_projective_bijection)
    (hline : T_4_3_segre_chart_lines) (hstay : T_4_3_projective_factors_stay_distinct) :
    T_4_3_ordered_skies_near := by
  intro Λ ι U O φ α c Q G H I Y T hobj B i j d e u v R hi hj hu hv hpol hfull hpair
  obtain ⟨a,b,μ,ν,ha,hb,hp,hq⟩ := hpol
  have hs := hmark Λ ι U O φ α c Q G H I Y T hobj false false false 0 1 0 i j
    d e (u 0) (v 0) a b μ ν hi hj ha hb hp hq
  have hp0 := (hbij (B 0) hfull.self_of_nhds).2 (false,false) (0,0) d (u 0)
    (false,false) (1,0) e (v 0) hpair.self_of_nhds.1 hpair.self_of_nhds.2
  have hn : ¬ P1Same d.1 (u 0).1 e.1 (v 0).1 := by
    intro h
    have impossible := (hp0.2 ⟨h,hs⟩).1
    norm_num [P1Same] at impossible
  have near := hstay d.1 e.1 (fun x => (u x).1) (fun x => (v x).1)
    (continuous_fst.continuousAt.comp hu) (continuous_fst.continuousAt.comp hv) hn
  classical
  filter_upwards [near,hfull,hpair] with x hx hall hel
  let A := (Bool × ℂ) × (Bool × ℂ)
  let bi := fun p : A => (p.1.1,p.2.1)
  let co := fun p : A => (p.1.2,p.2.2)
  let p₀ : A := ((false,0),(false,0))
  let p₁ : A := ((false,1),(false,0))
  let q₀ : A := ((d.1,(u x).1),(d.2,(u x).2))
  let q₁ : A := ((e.1,(v x).1),(e.2,(v x).2))
  have hnot : p₁ ≠ p₀ := by
    intro h
    have eq := congrArg (fun p : A => p.1.2) h
    change (1 : ℂ) = 0 at eq
    exact one_ne_zero eq
  have rel (p : A) : ∃ q : A, R x (bi p) (co p) (bi q) (co q) := by
    obtain ⟨t,w,h⟩ := hall (bi p) (co p)
    exact ⟨((t.1,w.1),(t.2,w.2)),h⟩
  let f : A → A := fun p => if p = p₀ then q₀ else if p = p₁ then q₁ else Classical.choose (rel p)
  have f0 : f p₀ = q₀ := by simp [f]
  have f1 : f p₁ = q₁ := by simp [f,hnot]
  have relF (p : A) : R x (bi p) (co p) (bi (f p)) (co (f p)) := by
    by_cases h0 : p = p₀
    · subst p
      rw [f0]
      exact hel.1
    · by_cases h1 : p = p₁
      · subst p
        rw [f1]
        exact hel.2
      · simpa only [f,ite_eq_right h0,ite_eq_right h1] using Classical.choose_spec (rel p)
  have hsep : ¬ P1Same (f p₀).1.1 (f p₀).1.2 (f p₁).1.1 (f p₁).1.2 := by
    rw [f0,f1]
    exact hx
  obtain ⟨r₁,r₂,hr⟩ := horder (B x) f relF (false,0) (false,1) (false,0)
    (by norm_num [P1Same]) hsep
  have forward (a b : Bool) (z : ℂ × ℂ) :
      R x (a,b) z ((r₁ (a,z.1)).1,(r₂ (b,z.2)).1) ((r₁ (a,z.1)).2,(r₂ (b,z.2)).2) := by
    let p : A := ((a,z.1),(b,z.2))
    let q : A := (r₁ p.1,r₂ p.2)
    obtain ⟨s,hs,h⟩ := relF p
    obtain ⟨t,ht,h'⟩ := (hline.1 (bi (f p)) (bi q) (co (f p)) (co q)).mp (hr p.1 p.2)
    refine ⟨s*t,mul_ne_zero hs ht,?_⟩
    change B x (nullDir (bi p) (co p)) = (s*t) • nullDir (bi q) (co q)
    rw [h,h',smul_smul]
  refine ⟨fun a z => r₁ (a,z),fun b z => r₂ (b,z),forward,?_⟩
  intro t w
  obtain ⟨sur,uniq⟩ := hbij (B x) hall
  obtain ⟨s,z,hrx⟩ := sur t w
  have hm := forward s.1 s.2 z
  have same : P1P1Same s.1 s.2 z s.1 s.2 z :=
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨s.1,s.2,z,(uniq s z _ _ s z t w hm hrx).mp same⟩

end ProjectiveTwistorEinsteinGerms.Cards
