import Mathlib

/-- Classical containment via increasing positions and the relative order of values. -/
def nortonA398542Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- The forbidden patterns with values shifted down by one. -/
noncomputable def nortonA398542Pattern132 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![0, 2, 1] i) (by decide)

noncomputable def nortonA398542Pattern213 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![1, 0, 2] i) (by decide)

noncomputable def nortonA398542Pattern1324 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun i : Fin 4 => ![0, 2, 1, 3] i) (by decide)

/-- Values below the cut, in position order. -/
noncomputable def nortonA398542LowerWord {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) : List ℕ :=
  (List.ofFn fun i => (w i).val).filter (· < m)

/-- Subtracting the cut identifies the upper values with Fin k. -/
noncomputable def nortonA398542UpperValues {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
    {i : Fin (m + k) // ¬(w i).val < m} ≃ Fin k where
  toFun i := ⟨(w i).val - m, by have := (w i).isLt; have := i.property; omega⟩
  invFun j := ⟨w.symm (j.natAdd m), by simp⟩
  left_inv i := by
    apply Subtype.ext
    have hi : m ≤ (w i).val := Nat.le_of_not_gt i.property
    change w.symm ⟨m + ((w i).val - m), _⟩ = i.val
    have hv : (⟨m + ((w i).val - m), by omega⟩ : Fin (m + k)) = w i := by
      apply Fin.ext; dsimp; omega
    rw [hv, w.symm_apply_apply]
  right_inv j := by apply Fin.ext; simp

/-- List the upper positions in increasing order. -/
noncomputable def nortonA398542UpperOrder {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
    Fin k ≃o {i : Fin (m + k) // ¬(w i).val < m} :=
  Fintype.orderIsoFinOfCardEq _
    ((Fintype.card_congr (nortonA398542UpperValues w)).trans (Fintype.card_fin k))

/-- Read and standardize the upper subsequence. -/
noncomputable def nortonA398542UpperPerm {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) : Equiv.Perm (Fin k) :=
  (nortonA398542UpperOrder w).toEquiv.trans (nortonA398542UpperValues w)

/-- Actual permutations with the prescribed lower subsequence and both avoidance conditions. -/
noncomputable def NortonA398542Completion {m : ℕ} (b : Equiv.Perm (Fin m)) (k : ℕ) :=
  {w : Equiv.Perm (Fin (m + k)) //
    nortonA398542LowerWord w = List.ofFn (fun i => (b i).val) ∧
    ¬nortonA398542Contains nortonA398542Pattern1324 w ∧ ¬nortonA398542Contains nortonA398542Pattern213 (nortonA398542UpperPerm w)}

/-- The cardinality of the completion type. -/
noncomputable def nortonA398542Count {m : ℕ} (b : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  Nat.card (NortonA398542Completion b k)

/-- OEIS A398542, fixed lower cell, with one pair of witnesses for every upper size. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ b : Equiv.Perm (Fin m),
    ¬nortonA398542Contains nortonA398542Pattern132 b →
      ∃ p q : Polynomial ℚ,
        p.natDegree ≤ m - 1 ∧ q.natDegree ≤ m - 2 ∧ (m = 1 → q = 0) ∧
        ∀ k : ℕ, (nortonA398542Count b k : ℚ) =
          p.eval (k : ℚ) * (Nat.centralBinom k : ℚ) + q.eval (k : ℚ) * (4 : ℚ) ^ k
