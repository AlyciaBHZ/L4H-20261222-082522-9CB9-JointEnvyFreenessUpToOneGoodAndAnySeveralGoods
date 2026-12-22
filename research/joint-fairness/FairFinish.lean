import FairDraft
import FairPick
import FairSource

namespace Fair

variable {n m : ℕ} (v : Fin n → Fin m → ℝ)

theorem monotone (hn : ∀ i g, 0 ≤ v i g) (i : Fin n) {S T : Finset (Fin m)}
    (sub : S ⊆ T) : goodsValue v i S ≤ goodsValue v i T :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => hn i x)

theorem bounded (k : ℕ) (hk : 0 < k) (hn : 0 < n) (hm : m ≤ k*n+1)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin m → Fin n, IsEF1 v A ∧ IsEFkX k v A := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨R,B,⟨_,_,dis,cov,uniq⟩,r1,sz,one,pool⟩ :=
    draft v (fun S h => fairPick590 v S (by simpa using h)) hv k Finset.univ (by simpa using hm)
  obtain ⟨σ,improve,j,source⟩ := fairSource590 (fun i l => goodsValue v i (B l))
  change ∀ i, goodsValue v i (B i) ≤ goodsValue v i (B (σ i)) at improve
  change ∀ i, goodsValue v i (B (σ j)) ≤ goodsValue v i (B (σ i)) at source
  let C := fun l => B (σ l) ∪ if l = j then R else ∅
  have orig (l) : B (σ l) ⊆ C l := Finset.subset_union_left
  have same (l) (h : l ≠ j) : C l = B (σ l) := by simp [C,h]
  have big : C j = B (σ j) ∪ R := by simp [C]
  have caseC (l g) (h : g ∈ C l) : g ∈ B (σ l) ∨ l = j ∧ g ∈ R := by
    by_cases e : l = j
    · subst l
      rw [big,Finset.mem_union] at h
      exact h.imp_right (fun hr => ⟨rfl,hr⟩)
    · exact Or.inl (same l e ▸ h)
  have existsC (g : Fin m) : ∃ l, g ∈ C l := by
    rcases cov g (Finset.mem_univ g) with gr|⟨i,hi⟩
    · exact ⟨j,by rw [big]; exact Finset.mem_union_right _ gr⟩
    exact ⟨σ.symm i,orig _ (by simpa using hi)⟩
  choose A ha using existsC
  have alloc (i : Fin n) : allocBundle A i = C i := by
    ext g
    simp only [allocBundle,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro he
      rw [← he]
      exact ha g
    intro h
    rcases caseC _ _ (ha g) with h₁ | ⟨e₁,h₁⟩ <;>
      rcases caseC _ _ h with h₂ | ⟨e₂,h₂⟩
    · exact σ.injective (uniq _ _ _ h₁ h₂)
    · exact (Finset.disjoint_left.mp (dis _) h₁ h₂).elim
    · exact (Finset.disjoint_left.mp (dis _) h₂ h₁).elim
    · exact e₁.trans e₂.symm
  have weak (i) := (improve i).trans (monotone v hv i (orig i))
  have old (i) := (source i).trans (monotone v hv i (orig i))
  refine ⟨A,?_,?_⟩
  · intro i l
    rw [alloc,alloc]
    intro h
    by_cases h0 : C l = B (σ l)
    · rw [h0] at h ⊢
      obtain ⟨g,hg,hg'⟩ := one i (σ l) h
      exact ⟨g,hg,hg'.trans (weak i)⟩
    have e : l = j := Classical.byContradiction fun ne => h0 (same l ne)
    subst l
    have nr : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
      h0 (by rw [big,h,Finset.union_empty])
    obtain ⟨g,hg⟩ := nr
    refine ⟨g,by rw [big]; exact Finset.mem_union_right _ hg,?_⟩
    refine (monotone v hv i ?_).trans (old i)
    intro x hx
    obtain ⟨hmem,ne⟩ := Finset.mem_sdiff.mp hx
    rcases caseC _ _ hmem with ho|⟨_,hr⟩
    · exact ho
    exact (ne (Finset.mem_singleton.mpr (Finset.card_le_one.mp r1 _ hr _ hg))).elim
  · intro i l D
    rw [alloc,alloc]
    intro sub hD
    have cnt : (C l \ D).card = (C l).card - min k (C l).card := by
      rw [Finset.card_sdiff_of_subset sub,hD]
    by_cases e : l = j
    · subst l
      have cap : (C j).card ≤ k + 1 := by
        rw [big]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add (sz _) r1)
      have small : (C j \ D).card ≤ 1 := by omega
      rcases (C j \ D).eq_empty_or_nonempty with empty | ⟨g,hg⟩
      · rw [empty]
        simpa [goodsValue] using positive v hv i (C i)
      have singleton : C j \ D = {g} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hg)
          (by simpa using small)).symm
      rw [singleton]
      rcases caseC _ _ (Finset.mem_sdiff.mp hg).1 with ho|⟨_,hr⟩
      · exact (monotone v hv i (Finset.singleton_subset_iff.mpr ho)).trans (old i)
      simpa [goodsValue] using (pool hk i g hr).trans (weak i)
    · have cap : (C l).card ≤ k := (same l e).symm ▸ sz (σ l)
      have empty : C l \ D = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [empty]
      simpa [goodsValue] using positive v hv i (C i)

end Fair
#print axioms Fair.bounded
