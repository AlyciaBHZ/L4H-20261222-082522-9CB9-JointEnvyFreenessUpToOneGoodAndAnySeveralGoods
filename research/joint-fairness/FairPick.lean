import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Preorder.Finite

/-- A choice of distinct goods that each agent weakly prefers to every leftover good. -/
theorem fairPick590 {ι α : Type} [Fintype ι] [DecidableEq α] (v : ι → α → ℝ)
    (S : Finset α) (h : Fintype.card ι ≤ S.card) :
    ∃ p : ι ↪ α, (∀ i, p i ∈ S) ∧
      ∀ i g, g ∈ S → (∀ j, p j ≠ g) → v i g ≤ v i (p i) := by
  classical
  have hcard : Fintype.card ι ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe]
    exact h
  obtain ⟨p₀⟩ := Function.Embedding.nonempty_of_card_le hcard
  let values (p : ι ↪ ↥S) : ι → ℝ := fun i => v i (p i).val
  obtain ⟨p, hp⟩ := Finset.exists_maximalFor values Finset.univ ⟨p₀, Finset.mem_univ _⟩
  let pick : ι ↪ α := ⟨fun i => (p i).val, fun _ _ e => p.injective (Subtype.ext e)⟩
  refine ⟨pick, fun i => (p i).property, ?_⟩
  intro i g hg unused
  by_contra! better
  let q (j : ι) : ↥S := if j = i then ⟨g, hg⟩ else p j
  have qi : q i = ⟨g, hg⟩ := by simp [q]
  have other (j : ι) (hj : j ≠ i) : q j = p j := by simp [q, hj]
  have hinj : Function.Injective q := by
    intro a b e
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · exact hb.symm
      rw [qi, other b hb] at e
      exact (unused b (congrArg Subtype.val e.symm)).elim
    by_cases hb : b = i
    · subst b
      rw [other a ha, qi] at e
      exact (unused a (congrArg Subtype.val e)).elim
    rw [other a ha, other b hb] at e
    exact p.injective e
  have gain : values p ≤ values ⟨q, hinj⟩ := by
    intro j
    change v j (p j).val ≤ v j (q j).val
    by_cases hj : j = i
    · subst j
      rw [qi]
      exact better.le
    rw [other j hj]
  have back := hp.2 (Finset.mem_univ _) gain i
  change v i (q i).val ≤ v i (p i).val at back
  rw [qi] at back
  exact (not_le_of_gt better) back

#print axioms fairPick590
