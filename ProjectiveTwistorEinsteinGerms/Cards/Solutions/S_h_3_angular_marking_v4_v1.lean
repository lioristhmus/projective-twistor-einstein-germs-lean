module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_angular_marking_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

set_option maxHeartbeats 1200000

private def h3m (a b : Bool) (z : ℂ) : ℂ := if a = b then 1 else -(z^2)⁻¹

private theorem h3D {a b : Bool} {z y : ℂ} (h : P1Same a z b y) :
    HasDerivAt (fun t : ℂ => if a = b then t else t⁻¹) (h3m a b z) z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,nz,rfl⟩
  · simpa only [h3m,ite_true] using (hasDerivAt_id' z)
  · simpa only [h3m,ite_eq_right ab] using (hasDerivAt_inv nz)

private theorem h3Jac {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') (v : ℂ × ℂ) :
    fderiv ℂ (skyAngularChange a b a' b') z v =
      (h3m a a' z.1 * v.1, h3m b b' z.2 * v.2) := by
  have p : HasFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_fst
  have q : HasFDerivAt (Prod.snd : ℂ × ℂ → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasFDerivAt_snd
  have H₁ := (h3D h.1).comp_hasFDerivAt (𝕜 := ℂ) z p
  have H₂ := (h3D h.2).comp_hasFDerivAt (𝕜 := ℂ) z q
  have eq := congrArg (fun D : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => D v) (H₁.prodMk H₂).fderiv
  exact eq

private theorem h3inversion {a b : Bool} {z y : ℂ} (h : P1Same a z b y)
    (F : Bool → ℂ → ℂ) (hf : ∀ t, t ≠ 0 → P1Same a z false t → F false t = -(t^2) * F true t⁻¹) :
    h3m a b z * F a z = F b y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,nz,rfl⟩
  · simp [h3m]
  · cases a <;> cases b
    · exact (ne rfl).elim
    · rw [hf z nz (Or.inl ⟨rfl,rfl⟩)]
      simp [h3m, ← mul_assoc, nz]
    · simpa [h3m] using (hf z⁻¹ (inv_ne_zero nz) (Or.inr ⟨ne,nz,rfl⟩)).symm
    · exact (ne rfl).elim


private def hmQuad (v : Fin 3 → ℂ) (a : Bool) (z : ℂ) : ℂ :=
  if a then
    -(v 0 * (1 + z) * (2*z-1) / 2 + v 1 * (1-z) * (1-2*z) / 6 + v 2 * (1-z) * (1+z) / 3)
  else
    v 0 * (z+1) * (2-z) / 2 + v 1 * (z-1) * (z-2) / 6 + v 2 * (z-1) * (z+1) / 3

private theorem hmGrid (v : Fin 3 → ℂ) (i : Fin 3) :
    hmQuad v false (![1,-1,2] i) = v i := by
  fin_cases i <;> simp [hmQuad] <;> ring

private theorem hmQuadratic (u : ℂ × ℂ → ℂ) (a b c : ℂ) (σ : ℂ × ℂ → ℂ)
    (hd : ∀ z, σ (z,z) = z)
    (h : ∀ p, u p = a + b * σ p + c * σ p ^ 2)
    (h1 : u (1,1) = 0) (h2 : u (-1,-1) = 0) (h3 : u (2,2) = 0) : ∀ z, u z = 0 := by
  intro z
  calc
    _ = u (1,1) * (σ z+1) * (2-σ z) / 2 + u (-1,-1) * (σ z-1) * (σ z-2) / 6 +
        u (2,2) * (σ z-1) * (σ z+1) / 3 := by simp only [h,hd];ring
    _ = 0 := by rw [h1,h2,h3];ring

private theorem hmChange (v : Fin 3 → ℂ) {a b : Bool} {z y : ℂ} (h : P1Same a z b y) :
    h3m a b z * hmQuad v a z = hmQuad v b y := by
  apply h3inversion h (hmQuad v)
  intro t hn _
  simp [hmQuad]
  field_simp
  ring

theorem S_h_3_angular_marking_v4_v1 (poly : T_p1p1_section_polynomial) :
    T_h_3_angular_marking_v4 := by
  let q : Fin 3 → ℂ := ![1,-1,2]
  constructor
  · intro v
    let f := hmQuad fun i => (v i).1
    let g := hmQuad fun i => (v i).2
    refine ⟨fun a b z => (f a z.1,g b z.2),⟨?_,?_⟩,?_⟩
    · intro a b
      cases a <;> cases b <;> simp [f,g,hmQuad,div_eq_mul_inv] <;> fun_prop
    · intro a b z a' b' z' same
      rw [h3Jac same]
      exact Prod.ext (hmChange (fun i => (v i).1) same.1) (hmChange (fun i => (v i).2) same.2)
    · intro i
      exact Prod.ext (hmGrid (fun j => (v j).1) i) (hmGrid (fun j => (v j).2) i)
  intro t ht hv
  let u := fun (a b : Bool) z => if a then -(t a b z).1 else (t a b z).1
  let v := fun (a b : Bool) z => if b then -(t a b z).2 else (t a b z).2
  have tr₁ b (p : ℂ × ℂ) (hn : p.1 ≠ 0) :
      t true b (p.1⁻¹,p.2) = (-(p.1^2)⁻¹ * (t false b p).1,(t false b p).2) := by
    have e : P1P1Same false b p true b (p.1⁻¹,p.2) := ⟨.inr ⟨by decide,hn,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    rw [← ht.2 _ _ _ _ _ _ e,h3Jac e]
    simp [h3m]
  have tr₂ a (p : ℂ × ℂ) (hn : p.2 ≠ 0) :
      t a true (p.1,p.2⁻¹) = ((t a false p).1,-(p.2^2)⁻¹ * (t a false p).2) := by
    have e : P1P1Same a false p a true (p.1,p.2⁻¹) := ⟨.inl ⟨rfl,rfl⟩,.inr ⟨by decide,hn,rfl⟩⟩
    rw [← ht.2 _ _ _ _ _ _ e,h3Jac e]
    simp [h3m]
  have hu := poly 2 0 u
    (fun a b => by cases a; exact (ht.1 _ _).fst; exact (ht.1 _ _).fst.neg)
    (fun b p hn => by simp [u,tr₁ b p hn,hn])
    (fun a p hn => by simp [u,tr₂ a p hn])
  have hw := poly 0 2 v
    (fun a b => by cases b; exact (ht.1 _ _).snd; exact (ht.1 _ _).snd.neg)
    (fun b p hn => by simp [v,tr₁ b p hn])
    (fun a p hn => by simp [v,tr₂ a p hn,hn])
  have uz (a b : Bool) (e : ∀ i : Fin 3, t a b (q i,q i) = 0) : ∀ z, t a b z = 0 := by
    obtain ⟨C,hC⟩ := hu a b
    obtain ⟨D,hD⟩ := hw a b
    have uc := hmQuadratic (u a b) (C 0 0) (C 1 0) (C 2 0) Prod.fst (fun _ => rfl)
      (fun p => by rw [hC];simp [Finset.sum_range_succ])
    have vc := hmQuadratic (v a b) (D 0 0) (D 0 1) (D 0 2) Prod.snd (fun _ => rfl)
      (fun p => by rw [hD];simp [Finset.sum_range_succ])
    have ez (i : Fin 3) : u a b (q i,q i) = 0 ∧ v a b (q i,q i) = 0 := by simp [u,v,e i]
    intro z
    apply Prod.ext
    · have g := uc (ez 0).1 (ez 1).1 (ez 2).1 z
      cases a <;> simpa [u] using g
    · have g := vc (ez 0).2 (ez 1).2 (ez 2).2 z
      cases b <;> simpa [v] using g
  have base := uz false false hv
  have rep (a : Bool) (z : ℂ) (hz : z ≠ 0) : ∃ y, P1Same false y a z := by
    cases a
    · exact ⟨z,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨z⁻¹,.inr ⟨by decide,inv_ne_zero hz,by simp⟩⟩
  funext a b z
  apply uz a b _ z
  intro i
  have hne : q i ≠ 0 := by fin_cases i <;> norm_num [q]
  obtain ⟨x,hx⟩ := rep a _ hne
  obtain ⟨y,hy⟩ := rep b _ hne
  rw [← ht.2 false false (x,y) a b (q i,q i) ⟨hx,hy⟩,base,map_zero]

end ProjectiveTwistorEinsteinGerms.Cards
end
