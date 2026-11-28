module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_contraction_hasDerivAt
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_geodesic_frame_identities

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-! ## Slot bookkeeping -/

/-- Weight `Π_i v(u_i)` of the derivative slots. -/
def S_4_1_ray_contraction_hasDerivAt_v1.Wt {k : ℕ} (v : Point)
    (u : CoordinateCovariantJets.Slots k → Index) : ℂ :=
  ∏ i : Fin k, v (u (Sum.inl i))

/-- Frame factor `Π_l F(u_l, e_l)` of the curvature slots. -/
def S_4_1_ray_contraction_hasDerivAt_v1.Fr {k : ℕ} (Fm : Matrix Index Index ℂ)
    (e : Fin 4 → Index) (u : CoordinateCovariantJets.Slots k → Index) : ℂ :=
  ∏ l : Fin 4, Fm (u (Sum.inr l)) (e l)

/-- The derivative weight without the slot `i`. -/
def S_4_1_ray_contraction_hasDerivAt_v1.WR {k : ℕ} (v : Point) (i : Fin k)
    (u : CoordinateCovariantJets.Slots k → Index) : ℂ :=
  ∏ i' ∈ Finset.univ.erase i, v (u (Sum.inl i'))

/-- The frame factor without the curvature slot `l`. -/
def S_4_1_ray_contraction_hasDerivAt_v1.FrE {k : ℕ} (Fm : Matrix Index Index ℂ)
    (e : Fin 4 → Index) (l : Fin 4) (u : CoordinateCovariantJets.Slots k → Index) : ℂ :=
  ∏ l' ∈ Finset.univ.erase l, Fm (u (Sum.inr l')) (e l')

/-- Prepend a new first derivative slot. -/
def S_4_1_ray_contraction_hasDerivAt_v1.join {k : ℕ} (j : Index)
    (u : CoordinateCovariantJets.Slots k → Index) : CoordinateCovariantJets.Slots (k + 1) → Index :=
  Sum.elim (Fin.cons j (fun i => u (Sum.inl i))) (fun l => u (Sum.inr l))

theorem S_4_1_ray_contraction_hasDerivAt_v1.tail_join {k : ℕ} (j : Index)
    (u : CoordinateCovariantJets.Slots k → Index) : CoordinateCovariantJets.tail (join j u) = u := by
  funext σ
  rcases σ with i | l <;> simp [CoordinateCovariantJets.tail, join]

/-- Slot vectors of order `k + 1` are pairs (new slot, slot vector of order `k`). -/
def S_4_1_ray_contraction_hasDerivAt_v1.joinEquiv (k : ℕ) :
    Index × (CoordinateCovariantJets.Slots k → Index) ≃
      (CoordinateCovariantJets.Slots (k + 1) → Index) where
  toFun p := join p.1 p.2
  invFun u' := (u' (Sum.inl 0), CoordinateCovariantJets.tail u')
  left_inv p := by
    rcases p with ⟨j, u⟩
    refine Prod.ext ?_ (tail_join j u)
    simp [join]
  right_inv u' := by
    funext σ
    rcases σ with i | l
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        simp [join, CoordinateCovariantJets.tail]
    · simp [join, CoordinateCovariantJets.tail]

theorem S_4_1_ray_contraction_hasDerivAt_v1.wt_join {k : ℕ} (v : Point) (j : Index)
    (u : CoordinateCovariantJets.Slots k → Index) : Wt v (join j u) = v j * Wt v u := by
  simp only [Wt, Fin.prod_univ_succ, join, Sum.elim_inl, Fin.cons_zero, Fin.cons_succ]

theorem S_4_1_ray_contraction_hasDerivAt_v1.fr_join {k : ℕ} (Fm : Matrix Index Index ℂ)
    (e : Fin 4 → Index) (j : Index) (u : CoordinateCovariantJets.Slots k → Index) :
    Fr Fm e (join j u) = Fr Fm e u := by
  simp only [Fr, join, Sum.elim_inr]

theorem S_4_1_ray_contraction_hasDerivAt_v1.wt_update {k : ℕ} (v : Point) (i : Fin k)
    (c : Index) (u : CoordinateCovariantJets.Slots k → Index) :
    Wt v (Function.update u (Sum.inl i) c) = v c * WR v i u := by
  unfold Wt WR
  calc ∏ i' : Fin k, v (Function.update u (Sum.inl i) c (Sum.inl i')) =
        ∏ i' : Fin k, Function.update (fun i' => v (u (Sum.inl i'))) i (v c) i' :=
        Finset.prod_congr rfl fun i' _ => by by_cases h : i' = i <;> simp [h]
    _ = v c * ∏ i' ∈ Finset.univ \ {i}, v (u (Sum.inl i')) :=
        Finset.prod_update_of_mem (Finset.mem_univ i) _ _
    _ = v c * ∏ i' ∈ Finset.univ.erase i, v (u (Sum.inl i')) := by
        rw [Finset.sdiff_singleton_eq_erase]

theorem S_4_1_ray_contraction_hasDerivAt_v1.wt_update_inr {k : ℕ} (v : Point) (l : Fin 4)
    (c : Index) (u : CoordinateCovariantJets.Slots k → Index) :
    Wt v (Function.update u (Sum.inr l) c) = Wt v u := by
  unfold Wt
  exact Finset.prod_congr rfl fun i _ => by simp

theorem S_4_1_ray_contraction_hasDerivAt_v1.fr_update_inl {k : ℕ} (Fm : Matrix Index Index ℂ)
    (e : Fin 4 → Index) (i : Fin k) (c : Index) (u : CoordinateCovariantJets.Slots k → Index) :
    Fr Fm e (Function.update u (Sum.inl i) c) = Fr Fm e u := by
  unfold Fr
  exact Finset.prod_congr rfl fun l _ => by simp

theorem S_4_1_ray_contraction_hasDerivAt_v1.fr_update {k : ℕ} (Fm : Matrix Index Index ℂ)
    (e : Fin 4 → Index) (l : Fin 4) (c : Index) (u : CoordinateCovariantJets.Slots k → Index) :
    Fr Fm e (Function.update u (Sum.inr l) c) = Fm c (e l) * FrE Fm e l u := by
  unfold Fr FrE
  calc ∏ l' : Fin 4, Fm (Function.update u (Sum.inr l) c (Sum.inr l')) (e l') =
        ∏ l' : Fin 4, Function.update (fun l' => Fm (u (Sum.inr l')) (e l')) l (Fm c (e l)) l' :=
        Finset.prod_congr rfl fun l' _ => by by_cases h : l' = l <;> simp [h]
    _ = Fm c (e l) * ∏ l' ∈ Finset.univ \ {l}, Fm (u (Sum.inr l')) (e l') :=
        Finset.prod_update_of_mem (Finset.mem_univ l) _ _
    _ = Fm c (e l) * ∏ l' ∈ Finset.univ.erase l, Fm (u (Sum.inr l')) (e l') := by
        rw [Finset.sdiff_singleton_eq_erase]

/-- Reindexing `(u, m) ↦ (update u σ m, u σ)` (an involution). -/
theorem S_4_1_ray_contraction_hasDerivAt_v1.swap_update {α : Type*} [DecidableEq α] [Fintype α]
    (σ : α) (f : (α → Index) → Index → ℂ) :
    ∑ u : α → Index, ∑ m : Index, f u m =
      ∑ u : α → Index, ∑ m : Index, f (Function.update u σ m) (u σ) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p => (Function.update p.1 σ p.2, p.1 σ)
      invFun := fun p => (Function.update p.1 σ p.2, p.1 σ)
      left_inv := fun p => by
        simp only [Function.update_idem, Function.update_eq_self, Function.update_self,
          Prod.mk.eta]
      right_inv := fun p => by
        simp only [Function.update_idem, Function.update_eq_self, Function.update_self,
          Prod.mk.eta] }
    _ _ (fun p => by
      simp only [Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self,
        Function.update_self])

theorem S_4_1_ray_contraction_hasDerivAt_v1.swap3 {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

theorem S_4_1_ray_contraction_hasDerivAt_v1.sum_cons {X : Type*} [Fintype X] {n : ℕ}
    (H : (Fin (n + 1) → X) → ℂ) :
    ∑ q : Fin (n + 1) → X, H q = ∑ x : X, ∑ q : Fin n → X, H (Matrix.vecCons x q) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => X) (fun p => H (Matrix.vecCons p.1 p.2)) H
    (fun _ => rfl)).symm

theorem S_4_1_ray_contraction_hasDerivAt_v1.sum_fin0 {X : Type*} [Fintype X]
    (H : (Fin 0 → X) → ℂ) : ∑ q : Fin 0 → X, H q = H ![] :=
  Fintype.sum_eq_single ![] fun _ hq => (hq (funext fun i => i.elim0)).elim

theorem S_4_1_ray_contraction_hasDerivAt_v1.sum4 {X : Type*} [Fintype X]
    (H : (Fin 4 → X) → ℂ) :
    ∑ q : Fin 4 → X, H q = ∑ a' : X, ∑ b' : X, ∑ c' : X, ∑ d' : X, H ![a', b', c', d'] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [sum_fin0]

/-! ## The finite algebra of one covariant derivative along the ray -/

theorem S_4_1_ray_contraction_hasDerivAt_v1.T_inl {k : ℕ} (v : Point) (e : Fin 4 → Index)
    (Fm : Matrix Index Index ℂ) (Γ : Index → Index → Index → ℂ)
    (Jk : (CoordinateCovariantJets.Slots k → Index) → ℂ)
    (hR1 : ∀ m, ∑ a : Index, ∑ b : Index, Γ a b m * v a * v b = 0) (i : Fin k) :
    ∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index, ∑ m : Index,
      v j * Wt v u * Fr Fm e u * (Γ j (u (Sum.inl i)) m * Jk (Function.update u (Sum.inl i) m)) =
      0 := by
  have h : ∀ j : Index, (∑ u : CoordinateCovariantJets.Slots k → Index, ∑ m : Index,
      v j * Wt v u * Fr Fm e u * (Γ j (u (Sum.inl i)) m * Jk (Function.update u (Sum.inl i) m))) =
      ∑ u : CoordinateCovariantJets.Slots k → Index, ∑ c : Index,
        v j * (v c * WR v i u) * Fr Fm e u * (Γ j c (u (Sum.inl i)) * Jk u) := by
    intro j
    refine (swap_update (Sum.inl i) _).trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self, wt_update,
      fr_update_inl]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  have e2 : ∑ j : Index, ∑ c : Index,
      v j * (v c * WR v i u) * Fr Fm e u * (Γ j c (u (Sum.inl i)) * Jk u) =
      (WR v i u * Fr Fm e u * Jk u) *
        ∑ j : Index, ∑ c : Index, Γ j c (u (Sum.inl i)) * v j * v c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e2, hR1, mul_zero]

theorem S_4_1_ray_contraction_hasDerivAt_v1.T_inr {k : ℕ} (v : Point) (e : Fin 4 → Index)
    (Fm : Matrix Index Index ℂ) (Γ : Index → Index → Index → ℂ)
    (Jk : (CoordinateCovariantJets.Slots k → Index) → ℂ) (dF : Index → Index → ℂ)
    (hR2 : ∀ m c, dF m c + ∑ a : Index, ∑ b : Index, Γ a b m * v a * Fm b c = 0) (l : Fin 4) :
    ∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index, ∑ m : Index,
      v j * Wt v u * Fr Fm e u * (Γ j (u (Sum.inr l)) m * Jk (Function.update u (Sum.inr l) m)) =
      ∑ u : CoordinateCovariantJets.Slots k → Index,
        Wt v u * Jk u * FrE Fm e l u * (-dF (u (Sum.inr l)) (e l)) := by
  have h : ∀ j : Index, (∑ u : CoordinateCovariantJets.Slots k → Index, ∑ m : Index,
      v j * Wt v u * Fr Fm e u * (Γ j (u (Sum.inr l)) m * Jk (Function.update u (Sum.inr l) m))) =
      ∑ u : CoordinateCovariantJets.Slots k → Index, ∑ c : Index,
        v j * Wt v u * (Fm c (e l) * FrE Fm e l u) * (Γ j c (u (Sum.inr l)) * Jk u) := by
    intro j
    refine (swap_update (Sum.inr l) _).trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self,
      wt_update_inr, fr_update]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hd : -dF (u (Sum.inr l)) (e l) =
      ∑ a : Index, ∑ b : Index, Γ a b (u (Sum.inr l)) * v a * Fm b (e l) := by
    linear_combination (-1 : ℂ) * hR2 (u (Sum.inr l)) (e l)
  rw [hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem S_4_1_ray_contraction_hasDerivAt_v1.alg {k : ℕ} (v : Point) (e : Fin 4 → Index)
    (Fm : Matrix Index Index ℂ) (Γ : Index → Index → Index → ℂ)
    (Jk : (CoordinateCovariantJets.Slots k → Index) → ℂ)
    (cp : Index → (CoordinateCovariantJets.Slots k → Index) → ℂ)
    (DJ : (CoordinateCovariantJets.Slots k → Index) → ℂ) (dF : Index → Index → ℂ)
    (hR1 : ∀ m, ∑ a : Index, ∑ b : Index, Γ a b m * v a * v b = 0)
    (hR2 : ∀ m c, dF m c + ∑ a : Index, ∑ b : Index, Γ a b m * v a * Fm b c = 0)
    (hDJ : ∀ u, ∑ j : Index, v j * cp j u = DJ u) :
    ∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index,
      v j * Wt v u * Fr Fm e u * (cp j u -
        ∑ σ : CoordinateCovariantJets.Slots k, ∑ m : Index,
          Γ j (u σ) m * Jk (Function.update u σ m)) =
      ∑ u : CoordinateCovariantJets.Slots k → Index,
        Wt v u * (DJ u * Fr Fm e u +
          Jk u * ∑ l : Fin 4, FrE Fm e l u * dF (u (Sum.inr l)) (e l)) := by
  have h1 : (∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index,
      v j * Wt v u * Fr Fm e u * (cp j u -
        ∑ σ : CoordinateCovariantJets.Slots k, ∑ m : Index,
          Γ j (u σ) m * Jk (Function.update u σ m))) =
      ∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index,
        v j * Wt v u * Fr Fm e u * cp j u -
      ∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index,
        ∑ σ : CoordinateCovariantJets.Slots k, ∑ m : Index,
          v j * Wt v u * Fr Fm e u * (Γ j (u σ) m * Jk (Function.update u σ m)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
  have hA : (∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index,
      v j * Wt v u * Fr Fm e u * cp j u) =
      ∑ u : CoordinateCovariantJets.Slots k → Index, Wt v u * Fr Fm e u * DJ u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← hDJ u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : (∑ u : CoordinateCovariantJets.Slots k → Index,
      Wt v u * (DJ u * Fr Fm e u +
        Jk u * ∑ l : Fin 4, FrE Fm e l u * dF (u (Sum.inr l)) (e l))) =
      ∑ u : CoordinateCovariantJets.Slots k → Index, Wt v u * Fr Fm e u * DJ u +
        ∑ l : Fin 4, ∑ u : CoordinateCovariantJets.Slots k → Index,
          Wt v u * Jk u * FrE Fm e l u * dF (u (Sum.inr l)) (e l) := by
    rw [← Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, swap3, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun i _ => T_inl v e Fm Γ Jk hR1 i, zero_add,
    Finset.sum_congr rfl fun l _ => T_inr v e Fm Γ Jk dF hR2 l, hA, h2]
  simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

/-! ## Analysis along the ray -/

theorem S_4_1_ray_contraction_hasDerivAt_v1.coordPartial_eq (f : Point → ℂ) (x : Point)
    (hf : DifferentiableAt ℂ f x) (i : Index) :
    coordPartial i f x = fderiv ℂ f x (Pi.single i (1 : ℂ)) := by
  have hs : HasDerivAt (shift x i) (Pi.single i (1 : ℂ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i (1 : ℂ))).const_add x
    convert h using 1
    · ext t j
      by_cases hji : j = i <;> simp [shift, hji]
    · simp
  have hx : x = shift x i 0 := by
    ext j
    simp [shift]
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs hx).deriv

theorem S_4_1_ray_contraction_hasDerivAt_v1.dir_sum (f : Point → ℂ) (x v : Point)
    (hf : DifferentiableAt ℂ f x) :
    ∑ j : Index, v j * coordPartial j f x = fderiv ℂ f x v := by
  have hv : v = ∑ j : Index, v j • (Pi.single j (1 : ℂ) : Point) := by
    ext i
    simp [Pi.single_apply]
  calc ∑ j : Index, v j * coordPartial j f x =
        ∑ j : Index, v j * fderiv ℂ f x (Pi.single j (1 : ℂ)) :=
        Finset.sum_congr rfl fun j _ => by rw [coordPartial_eq f x hf j]
    _ = fderiv ℂ f x (∑ j : Index, v j • (Pi.single j (1 : ℂ) : Point)) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = fderiv ℂ f x v := by rw [← hv]

theorem S_4_1_ray_contraction_hasDerivAt_v1.jet_join (g : MetricField) {k : ℕ} (x : Point)
    (j : Index) (u : CoordinateCovariantJets.Slots k → Index) :
    ActualFullRiemannJets.riemannJet g (k + 1) x (join j u) =
      coordPartial j (fun y => ActualFullRiemannJets.riemannJet g k y u) x -
        ∑ σ : CoordinateCovariantJets.Slots k, ∑ m : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x j (u σ) m *
            ActualFullRiemannJets.riemannJet g k x (Function.update u σ m) := by
  rw [ActualFullRiemannJets.riemannJet_succ]
  show coordPartial (join j u (Sum.inl 0))
      (fun y => ActualFullRiemannJets.riemannJet g k y (CoordinateCovariantJets.tail (join j u))) x -
    ∑ σ : CoordinateCovariantJets.Slots k, ∑ m : Index,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x
          (join j u (Sum.inl 0)) (CoordinateCovariantJets.tail (join j u) σ) m *
        ActualFullRiemannJets.riemannJet g k x
          (Function.update (CoordinateCovariantJets.tail (join j u)) σ m) = _
  rw [tail_join]
  rfl

theorem S_4_1_ray_contraction_hasDerivAt_v1.R_split (g : MetricField) {k : ℕ} (x v : Point)
    (Fm : Matrix Index Index ℂ) (e : Fin 4 → Index) :
    ∑ u' : CoordinateCovariantJets.Slots (k + 1) → Index,
      Wt v u' * ActualFullRiemannJets.riemannJet g (k + 1) x u' * Fr Fm e u' =
    ∑ j : Index, ∑ u : CoordinateCovariantJets.Slots k → Index,
      v j * Wt v u * Fr Fm e u *
        (coordPartial j (fun y => ActualFullRiemannJets.riemannJet g k y u) x -
          ∑ σ : CoordinateCovariantJets.Slots k, ∑ m : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x
                j (u σ) m *
              ActualFullRiemannJets.riemannJet g k x (Function.update u σ m)) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (joinEquiv k)
    (fun p : Index × (CoordinateCovariantJets.Slots k → Index) =>
      Wt v (join p.1 p.2) * ActualFullRiemannJets.riemannJet g (k + 1) x (join p.1 p.2) *
        Fr Fm e (join p.1 p.2))
    (fun u' => Wt v u' * ActualFullRiemannJets.riemannJet g (k + 1) x u' * Fr Fm e u')
    (fun _ => rfl)]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp only [wt_join, fr_join, jet_join]
  ring

theorem S_4_1_ray_contraction_hasDerivAt_v1.conv (g : MetricField) {k : ℕ} (x v : Point)
    (Fm : Matrix Index Index ℂ) (a b c d : Index) :
    ∑ w : Fin k → Index, (∏ i : Fin k, v (w i)) *
      ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        ActualFullRiemannJets.riemannJet g k x (Sum.elim w ![a', b', c', d']) *
          Fm a' a * Fm b' b * Fm c' c * Fm d' d =
    ∑ u : CoordinateCovariantJets.Slots k → Index,
      Wt v u * ActualFullRiemannJets.riemannJet g k x u * Fr Fm ![a, b, c, d] u := by
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin k) (Fin 4) Index).symm
    (fun p : (Fin k → Index) × (Fin 4 → Index) =>
      Wt v (Sum.elim p.1 p.2) * ActualFullRiemannJets.riemannJet g k x (Sum.elim p.1 p.2) *
        Fr Fm ![a, b, c, d] (Sum.elim p.1 p.2))
    (fun u => Wt v u * ActualFullRiemannJets.riemannJet g k x u * Fr Fm ![a, b, c, d] u)
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [sum4, Finset.mul_sum, Wt, Fr, Sum.elim_inl, Sum.elim_inr,
    Fin.prod_univ_four, Matrix.cons_val]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => ?_
  ring

theorem S_4_1_ray_contraction_hasDerivAt_v1.deriv_R (g : MetricField) {k : ℕ}
    (F : Point → Matrix Index Index ℂ) (v : Point) (e : Fin 4 → Index) (t : ℂ)
    (hga : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (t • v)) (hdet : (g (t • v)).det ≠ 0)
    (hFa : ∀ i j, AnalyticAt ℂ (fun y => F y i j) (t • v)) :
    HasDerivAt (fun s : ℂ => ∑ u : CoordinateCovariantJets.Slots k → Index,
        Wt v u * ActualFullRiemannJets.riemannJet g k (s • v) u * Fr (F (s • v)) e u)
      (∑ u : CoordinateCovariantJets.Slots k → Index,
        Wt v u * (fderiv ℂ (fun y => ActualFullRiemannJets.riemannJet g k y u) (t • v) v *
            Fr (F (t • v)) e u +
          ActualFullRiemannJets.riemannJet g k (t • v) u *
            ∑ l : Fin 4, FrE (F (t • v)) e l u *
              fderiv ℂ (fun y => F y (u (Sum.inr l)) (e l)) (t • v) v)) t := by
  have hs : HasDerivAt (fun s : ℂ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  apply HasDerivAt.fun_sum
  intro u _
  have hJ0 := ((ActualFullRiemannJets.analyticAt_riemannJet g (t • v) hga hdet k u
    ).differentiableAt.hasFDerivAt).comp_hasDerivAt t hs
  have hJ : HasDerivAt (fun s : ℂ => ActualFullRiemannJets.riemannJet g k (s • v) u)
      (fderiv ℂ (fun y => ActualFullRiemannJets.riemannJet g k y u) (t • v) v) t := hJ0
  have hEnt : ∀ l ∈ (Finset.univ : Finset (Fin 4)),
      HasDerivAt (fun s : ℂ => F (s • v) (u (Sum.inr l)) (e l))
        (fderiv ℂ (fun y => F y (u (Sum.inr l)) (e l)) (t • v) v) t :=
    fun l _ => by
      have h0 := ((hFa (u (Sum.inr l)) (e l)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hs
      exact h0
  have hP := (hJ.const_mul (Wt v u)).mul (HasDerivAt.fun_finsetProd hEnt)
  refine hP.congr_deriv ?_
  simp only [smul_eq_mul, Fr, FrE]
  ring

theorem S_4_1_ray_contraction_hasDerivAt_v1 (hRF : T_4_1_ray_geodesic_frame_identities) :
    T_4_1_ray_contraction_hasDerivAt := by
  unfold T_4_1_ray_contraction_hasDerivAt
  intro Λ g ρ F hg hF v k a b c d t ht
  obtain ⟨hR1, hR2⟩ := hRF Λ g ρ F hg hF v t ht
  have hx : t • v ∈ Metric.ball (0 : Point) ρ := mem_ball_zero_iff.2 ht
  obtain ⟨hga, hdet, -, -, -⟩ := hg.2.2 _ hx
  obtain ⟨hFa, -, -⟩ := hF.2 _ hx
  simp only [S_4_1_ray_contraction_hasDerivAt_v1.conv]
  rw [(S_4_1_ray_contraction_hasDerivAt_v1.R_split g (t • v) v (F (t • v)) ![a, b, c, d]).trans
    (S_4_1_ray_contraction_hasDerivAt_v1.alg v ![a, b, c, d] (F (t • v))
      (fun a b m =>
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (t • v) a b m)
      (fun u => ActualFullRiemannJets.riemannJet g k (t • v) u)
      (fun j u => coordPartial j (fun y => ActualFullRiemannJets.riemannJet g k y u) (t • v))
      (fun u => fderiv ℂ (fun y => ActualFullRiemannJets.riemannJet g k y u) (t • v) v)
      (fun m c => fderiv ℂ (fun y => F y m c) (t • v) v) hR1 hR2
      (fun u => S_4_1_ray_contraction_hasDerivAt_v1.dir_sum _ (t • v) v
        (ActualFullRiemannJets.analyticAt_riemannJet g (t • v) hga hdet k u).differentiableAt))]
  exact S_4_1_ray_contraction_hasDerivAt_v1.deriv_R g F v ![a, b, c, d] t hga hdet hFa

end ProjectiveTwistorEinsteinGerms.Cards
