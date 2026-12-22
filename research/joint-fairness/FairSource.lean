import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

/-- A finite self-map agrees on some nonempty invariant set with a permutation
that fixes its complement. -/
private theorem fairCycle590 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ι) :
    ∃ (S : Finset ι) (e : Equiv.Perm ι), S.Nonempty ∧
      (∀ j ∈ S, e j = f j) ∧ (∀ j ∉ S, e j = j) := by
  classical
  let C := (univ : Finset ι).powerset.filter fun S => S.Nonempty ∧ S.image f ⊆ S
  have hc : C.Nonempty :=
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, univ_nonempty, subset_univ _⟩⟩
  obtain ⟨S, hs, hmin⟩ := C.exists_min_image Finset.card hc
  obtain ⟨hne, hsub⟩ := (mem_filter.mp hs).2
  have him : S.image f ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hne.image _, image_mono f hsub⟩
  have heq : S.image f = S := eq_of_subset_of_card_le hsub (hmin _ him)
  let g := fun j => if j ∈ S then f j else j
  have hsurj : Function.Surjective g := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j, hj, he⟩ := mem_image.mp (show i ∈ S.image f by rwa [heq])
      exact ⟨j, by simp [g, hj, he]⟩
    · exact ⟨i, by simp [g, hi]⟩
  exact ⟨S, Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hsurj),
    hne, fun j hj => ite_eq_left hj, fun j hj => ite_eq_right hj⟩

/-- There is a weakly improving permutation of the bundles with an unenvied bundle. -/
theorem fairSource590 {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → ι → ℝ) :
    ∃ σ : Equiv.Perm ι, (∀ i, u i i ≤ u i (σ i)) ∧ ∃ j, ∀ i, u i (σ j) ≤ u i (σ i) := by
  classical
  let C := (univ : Finset (Equiv.Perm ι)).filter fun σ => ∀ i, u i i ≤ u i (σ i)
  have hc : C.Nonempty :=
    ⟨Equiv.refl ι, mem_filter.mpr ⟨mem_univ _, fun _ => le_rfl⟩⟩
  let total := fun σ : Equiv.Perm ι => ∑ i, u i (σ i)
  obtain ⟨σ, hσ, hmax⟩ := C.exists_max_image total hc
  have hw : ∀ i, u i i ≤ u i (σ i) := (mem_filter.mp hσ).2
  refine ⟨σ, hw, ?_⟩
  by_contra h
  have he : ∀ j, ∃ i, u i (σ i) < u i (σ j) := by
    intro j
    by_contra hnone
    exact h ⟨j, fun i => le_of_not_gt (fun hi => hnone ⟨i, hi⟩)⟩
  let f := fun j => Classical.choose (he j)
  have hf (j : ι) : u (f j) (σ (f j)) < u (f j) (σ j) := Classical.choose_spec (he j)
  obtain ⟨S, e, ⟨j, hj⟩, hin, hout⟩ := fairCycle590 f
  let τ := e.symm.trans σ
  have heq (k : ι) : τ (e k) = σ k := by simp [τ]
  have improve (k : ι) (hk : k ∈ S) : u (e k) (σ (e k)) < u (e k) (τ (e k)) := by
    rw [heq, hin k hk]
    exact hf k
  have weak (i : ι) : u i (σ i) ≤ u i (τ i) := by
    obtain ⟨k, rfl⟩ := e.surjective i
    by_cases hk : k ∈ S
    · exact (improve k hk).le
    · rw [heq, hout k hk]
  have hτ : τ ∈ C := mem_filter.mpr ⟨mem_univ _, fun i => (hw i).trans (weak i)⟩
  have ht : total σ < total τ :=
    sum_lt_sum (fun i _ => weak i) ⟨e j, mem_univ _, improve j hj⟩
  exact (not_lt_of_ge (hmax τ hτ)) ht

#print axioms fairSource590
