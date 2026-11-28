module

public import ProjectiveTwistorEinsteinGerms.Curvature.NativeBianchi

/-!
# Whole-vector prefixed commutators and their explicit lower tensor

The derivative arguments are partitioned into ordered prefix, two adjacent
slots and ordered suffix. The lower tensor is the multilinear extension of
the constructed ordered polynomial derivative of the actual all-slot action.
No common lower tensor is supplied as a hypothesis.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent OrderZeroCurvature OrderedCurvature Spinor Equiv

abbrev CommutatorSlots (p s : ℕ) := (Fin p ⊕ (Fin 2 ⊕ Fin s)) ⊕ Fin 4
abbrev CommutatorForm (p s : ℕ) :=
  MultilinearMap ℂ (fun _ : CommutatorSlots p s => Vector) ℂ

def prefixIndices {p s : ℕ} (q : CommutatorSlots p s → Index) : Fin p → Index :=
  fun i => q (Sum.inl (Sum.inl i))

def middleIndices {p s : ℕ} (q : CommutatorSlots p s → Index) : Fin 2 → Index :=
  fun i => q (Sum.inl (Sum.inr (Sum.inl i)))

def suffixIndices {p s : ℕ} (q : CommutatorSlots p s → Index) : Fin s → Index :=
  fun i => q (Sum.inl (Sum.inr (Sum.inr i)))

def curvatureIndices {p s : ℕ} (q : CommutatorSlots p s → Index) : Fin 4 → Index :=
  fun i => q (Sum.inr i)

def blockTuple {p s : ℕ} (q : CommutatorSlots p s → Index) : Fin (p + (2 + s)) → Index :=
  Fin.append (prefixIndices q) (Fin.append (middleIndices q) (suffixIndices q))

def derivativeBlocksEquiv (p s : ℕ) : (Fin p ⊕ (Fin 2 ⊕ Fin s)) ≃ Fin (p + (2 + s)) :=
  (sumCongr (Equiv.refl (Fin p)) finSumFinEquiv).trans finSumFinEquiv

def blockNumbering (p s : ℕ) : CommutatorSlots p s ≃ Slots (p + (2 + s)) :=
  sumCongr (derivativeBlocksEquiv p s) (Equiv.refl (Fin 4))

def blockSwap (p s : ℕ) : Perm (CommutatorSlots p s) :=
  sumCongr (sumCongr (Equiv.refl (Fin p))
    (sumCongr (swap 0 1) (Equiv.refl (Fin s)))) (Equiv.refl (Fin 4))

def blockTensor (Φ : Family) (p s : ℕ) : CommutatorForm p s :=
  (Φ (p + (2 + s))).domDomCongr (blockNumbering p s).symm

private theorem blockTuple_eq {p s : ℕ} (q : CommutatorSlots p s → Index) :
    (fun i => q ((blockNumbering p s).symm (Sum.inl i))) = blockTuple q := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp [blockNumbering, derivativeBlocksEquiv, blockTuple, prefixIndices]
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) k
    · simp [blockNumbering, derivativeBlocksEquiv, blockTuple, middleIndices]
    · simp [blockNumbering, derivativeBlocksEquiv, blockTuple, suffixIndices]

theorem blockTensor_basis (Φ : Family) (p s : ℕ) (q : CommutatorSlots p s → Index) :
    blockTensor Φ p s (fun i => Pi.single (q i) 1) =
      rawOfFamily Φ (List.ofFn (prefixIndices q) ++
        (middleIndices q 0 :: middleIndices q 1 :: List.ofFn (suffixIndices q)))
        (curvatureIndices q 0) (curvatureIndices q 1)
        (curvatureIndices q 2) (curvatureIndices q 3) := by
  simp only [blockTensor, MultilinearMap.domDomCongr_apply]
  rw [basis_components, blockTuple_eq]
  change components (Φ (p + (2 + s))) (blockTuple q)
    (curvatureIndices q 0) (curvatureIndices q 1)
    (curvatureIndices q 2) (curvatureIndices q 3) = _
  rw [← rawOfFamily_ofFn Φ (blockTuple q)]
  simp [blockTuple, List.ofFn_fin_append, List.ofFn_succ]

def lowerCommutatorTensor (F : RawFamily) (p s : ℕ) : CommutatorForm p s :=
  coordinateForm ℂ (fun q => evaluate F (correction (List.ofFn (prefixIndices q))
    (List.ofFn (suffixIndices q)) (middleIndices q 0) (middleIndices q 1) (curvatureIndices q)))

theorem lowerCommutatorTensor_basis (F : RawFamily) (p s : ℕ)
    (q : CommutatorSlots p s → Index) :
    lowerCommutatorTensor F p s (fun i => Pi.single (q i) 1) =
      evaluate F (correction (List.ofFn (prefixIndices q)) (List.ofFn (suffixIndices q))
        (middleIndices q 0) (middleIndices q 1) (curvatureIndices q)) :=
  coordinateForm_basis ℂ _ q

theorem lowerCommutatorTensor_eq {p s : ℕ} {F G : RawFamily}
    (h : SameThrough (p + s) F G) : lowerCommutatorTensor F p s = lowerCommutatorTensor G p s := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, lowerCommutatorTensor_basis]
  apply evaluate_eq_of_bounded (correction_mem_bounded _ _ _ _ _)
  intro v hv
  exact h v (by simpa only [List.length_ofFn, Nat.add_comm] using hv)

def NativeCommutator (Φ : Family) (p s : ℕ) : Prop :=
  blockTensor Φ p s - (blockTensor Φ p s).domDomCongr (blockSwap p s) =
    lowerCommutatorTensor (rawOfFamily Φ) p s

private theorem prefixIndices_swap {p s : ℕ} (q : CommutatorSlots p s → Index) :
    prefixIndices (fun i => q (blockSwap p s i)) = prefixIndices q := by
  funext i
  simp [prefixIndices, blockSwap, swap_apply_def]

private theorem suffixIndices_swap {p s : ℕ} (q : CommutatorSlots p s → Index) :
    suffixIndices (fun i => q (blockSwap p s i)) = suffixIndices q := by
  funext i
  simp [suffixIndices, blockSwap, swap_apply_def]

private theorem curvatureIndices_swap {p s : ℕ} (q : CommutatorSlots p s → Index) :
    curvatureIndices (fun i => q (blockSwap p s i)) = curvatureIndices q := by
  funext i
  simp [curvatureIndices, blockSwap, swap_apply_def]

private theorem middleIndices_swap_zero {p s : ℕ} (q : CommutatorSlots p s → Index) :
    middleIndices (fun i => q (blockSwap p s i)) 0 = middleIndices q 1 := by
  simp [middleIndices, blockSwap]

private theorem middleIndices_swap_one {p s : ℕ} (q : CommutatorSlots p s → Index) :
    middleIndices (fun i => q (blockSwap p s i)) 1 = middleIndices q 0 := by
  simp [middleIndices, blockSwap]

theorem nativeCommutator_iff_basis (Φ : Family) (p s : ℕ) :
    NativeCommutator Φ p s ↔ ∀ q : CommutatorSlots p s → Index,
      rawOfFamily Φ (List.ofFn (prefixIndices q) ++
        (middleIndices q 0 :: middleIndices q 1 :: List.ofFn (suffixIndices q)))
        (curvatureIndices q 0) (curvatureIndices q 1) (curvatureIndices q 2) (curvatureIndices q 3) -
      rawOfFamily Φ (List.ofFn (prefixIndices q) ++
        (middleIndices q 1 :: middleIndices q 0 :: List.ofFn (suffixIndices q)))
        (curvatureIndices q 0) (curvatureIndices q 1) (curvatureIndices q 2) (curvatureIndices q 3) =
      evaluate (rawOfFamily Φ) (correction (List.ofFn (prefixIndices q))
        (List.ofFn (suffixIndices q)) (middleIndices q 0) (middleIndices q 1) (curvatureIndices q)) := by
  constructor
  · intro h q
    have he := congrArg (fun g : CommutatorForm p s => g (fun i => Pi.single (q i) 1)) h
    simp only [sub_apply, MultilinearMap.domDomCongr_apply,
      blockTensor_basis, lowerCommutatorTensor_basis] at he
    simpa only [prefixIndices_swap q, suffixIndices_swap q, curvatureIndices_swap q,
      middleIndices_swap_zero q, middleIndices_swap_one q] using he
  · intro h
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
    intro q
    simp only [Pi.basisFun_apply, sub_apply, MultilinearMap.domDomCongr_apply,
      blockTensor_basis, lowerCommutatorTensor_basis]
    simpa only [prefixIndices_swap q, suffixIndices_swap q, curvatureIndices_swap q,
      middleIndices_swap_zero q, middleIndices_swap_one q] using h q

theorem nativeCommutator_family_iff (F : RawFamily) (p s : ℕ) :
    NativeCommutator (familyOfRaw F) p s ↔
      ∀ (u : Fin p → Index) (v : Fin s → Index) (a b : Index) (q : Fin 4 → Index),
        F (List.ofFn u ++ (a :: b :: List.ofFn v)) (q 0) (q 1) (q 2) (q 3) -
        F (List.ofFn u ++ (b :: a :: List.ofFn v)) (q 0) (q 1) (q 2) (q 3) =
        evaluate F (correction (List.ofFn u) (List.ofFn v) a b q) := by
  rw [nativeCommutator_iff_basis, rawOfFamily_familyOfRaw]
  constructor
  · intro h u v a b q
    let z : CommutatorSlots p s → Index :=
      Sum.elim (Sum.elim u (Sum.elim ![a, b] v)) q
    have hp : prefixIndices z = u := rfl
    have hs : suffixIndices z = v := rfl
    have hc : curvatureIndices z = q := rfl
    have h0 : middleIndices z 0 = a := rfl
    have h1 : middleIndices z 1 = b := rfl
    simpa only [hp, hs, hc, h0, h1] using h z
  · intro h q
    exact h (prefixIndices q) (suffixIndices q) (middleIndices q 0)
      (middleIndices q 1) (curvatureIndices q)

def NativeCommutatorAt (r : ℕ) (Φ : Family) : Prop :=
  ∀ p s, p + s + 2 = r → NativeCommutator Φ p s

theorem familyCommutator_iff (F : RawFamily) (r : ℕ) :
    NativeCommutatorAt r (familyOfRaw F) ↔ CommutatorAt r F := by
  constructor
  · intro h pre suf a b q hr
    have he := (nativeCommutator_family_iff F pre.length suf.length).mp
      (h pre.length suf.length hr) pre.get suf.get a b q
    simpa only [List.ofFn_get] using he
  · intro h p s hr
    apply (nativeCommutator_family_iff F p s).mpr
    intro u v a b q
    exact h (List.ofFn u) (List.ofFn v) a b q (by simpa only [List.length_ofFn] using hr)

theorem lowerCommutatorTensor_zero_prefix_basis (F : RawFamily) (s : ℕ)
    (q : CommutatorSlots 0 s → Index) :
    lowerCommutatorTensor F 0 s (fun i => Pi.single (q i) 1) =
      covariantAction (curvatureOperator F (Pi.single (middleIndices q 0) 1)
        (Pi.single (middleIndices q 1) 1)) (familyTensor F s)
        (fun i => Pi.single (Sum.elim (suffixIndices q) (curvatureIndices q) i) 1) := by
  rw [lowerCommutatorTensor_basis]
  change evaluate F (slotAction (List.ofFn (suffixIndices q))
    (middleIndices q 0) (middleIndices q 1) (curvatureIndices q)) = _
  have he := evaluate_slotAction_covariant F (List.ofFn (suffixIndices q))
    (middleIndices q 0) (middleIndices q 1) (curvatureIndices q)
  let A : (Σ n, Fin n → Index) → ℂ := fun z =>
    covariantAction (curvatureOperator F (Pi.single (middleIndices q 0) 1)
      (Pi.single (middleIndices q 1) 1)) (familyTensor F z.1)
      (fun i => Pi.single (Sum.elim z.2 (curvatureIndices q) i) 1)
  have ha : A (List.equivSigmaTuple (List.ofFn (suffixIndices q))) =
      A ⟨s, suffixIndices q⟩ :=
    congrArg A (List.equivSigmaTuple.apply_symm_apply ⟨s, suffixIndices q⟩)
  exact he.trans ha

end ProjectiveTwistorEinsteinGerms.TensorCurvature
