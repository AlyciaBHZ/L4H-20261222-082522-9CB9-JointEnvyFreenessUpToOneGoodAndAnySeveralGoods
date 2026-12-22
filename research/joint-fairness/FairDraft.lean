import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-- The bundle of agent `i` under a complete allocation `A`, which gives every good to exactly
one agent. -/
def allocBundle {n m : ℕ} (A : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => A g = i)

/-- The additive value of a set `S` of goods for agent `i`. -/
def goodsValue {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, v i g

/-- Envy-freeness up to one good (Definition 2.1 with `ρ = 1`): for every pair of agents
`i, j` with a nonempty bundle for `j`, some good of `j` can be removed so that `i` no longer
envies the rest. -/
def IsEF1 {n m : ℕ} (v : Fin n → Fin m → ℝ) (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, (allocBundle A j).Nonempty →
    ∃ g ∈ allocBundle A j,
      goodsValue v i (allocBundle A j \ {g}) ≤ goodsValue v i (allocBundle A i)

/-- Envy-freeness up to any `k` goods (Definition 2.1 with `ρ = 1`): for every pair of agents
`i, j` and every set `D` of `min k |A_j|` goods of `j`, possibly of value zero to `i`, agent `i`
values her own bundle at least as much as the rest of the bundle of `j`. For `k = 1` this is
EFX. -/
def IsEFkX {n m : ℕ} (k : ℕ) (v : Fin n → Fin m → ℝ) (A : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, ∀ D ⊆ allocBundle A j, D.card = min k (allocBundle A j).card →
    goodsValue v i (allocBundle A j \ D) ≤ goodsValue v i (allocBundle A i)

/-- For every `k ≥ 2`, every instance with at least one agent and nonnegative additive
valuations has a complete allocation that is both EF1 and EFkX. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 0 < n → ∀ v : Fin n → Fin m → ℝ, (∀ i g, 0 ≤ v i g) →
    ∃ A : Fin m → Fin n, IsEF1 v A ∧ IsEFkX k v A

namespace Fair

variable {n m : ℕ} (v : Fin n → Fin m → ℝ)

def Packs (S R : Finset (Fin m)) (B : Fin n → Finset (Fin m)) : Prop :=
  R ⊆ S ∧ (∀ i, B i ⊆ S) ∧ (∀ i, Disjoint (B i) R) ∧
  (∀ g ∈ S, g ∈ R ∨ ∃ i, g ∈ B i) ∧
  (∀ i j g, g ∈ B i → g ∈ B j → i = j)

def One (B : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j, (B j).Nonempty → ∃ g ∈ B j,
    goodsValue v i (B j \ {g}) ≤ goodsValue v i (B i)

theorem positive (hn : ∀ i g, 0 ≤ v i g) (i : Fin n) (S : Finset (Fin m)) :
    0 ≤ goodsValue v i S := Finset.sum_nonneg (fun _ _ => hn _ _)

theorem add_one {g : Fin m} {S : Finset (Fin m)} (hg : g ∈ S) (i : Fin n) :
    goodsValue v i (S \ {g}) + v i g = goodsValue v i S := by
  rw [Finset.sdiff_singleton_eq_erase]
  exact Finset.sum_erase_add _ _ hg

theorem draft
    (pick : ∀ S : Finset (Fin m), n ≤ S.card →
      ∃ p : Fin n ↪ Fin m, (∀ i, p i ∈ S) ∧
        ∀ i g, g ∈ S → (∀ j, p j ≠ g) → v i g ≤ v i (p i))
    (hn : ∀ i g, 0 ≤ v i g) (k : ℕ) (S : Finset (Fin m)) (h : S.card ≤ k*n+1) :
    ∃ (R : Finset (Fin m)) (B : Fin n → Finset (Fin m)),
      Packs S R B ∧ R.card ≤ 1 ∧ (∀ i, (B i).card ≤ k) ∧ One v B ∧
      (0 < k → ∀ i g, g ∈ R → v i g ≤ goodsValue v i (B i)) := by
  classical
  induction k generalizing S with
  | zero =>
    rw [Nat.zero_mul] at h
    refine ⟨S,fun _ => ∅,?_,h,by simp,?_,by simp⟩
    · simp [Packs]
    · intro i j hj
      exact (Finset.not_nonempty_empty hj).elim
  | succ k ih =>
    by_cases few : S.card ≤ n
    · let p : S ↪ Fin n := Function.Embedding.nonempty_of_card_le
        (by simpa using few : Fintype.card S ≤ Fintype.card (Fin n)) |>.some
      let B := fun i => S.filter (fun g => ∃ hg : g ∈ S, p ⟨g,hg⟩ = i)
      have small (i) : (B i).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        obtain ⟨_,h₁,e₁⟩ := Finset.mem_filter.mp ha
        obtain ⟨_,h₂,e₂⟩ := Finset.mem_filter.mp hb
        exact congrArg Subtype.val (p.injective (e₁.trans e₂.symm))
      refine ⟨∅,B,⟨Finset.empty_subset _,fun _ => Finset.filter_subset _ _,
        fun _ => Finset.disjoint_empty_right _,?_,?_⟩,by simp,
        fun i => (small i).trans (Nat.succ_pos k),?_,by simp⟩
      · intro g hg
        exact Or.inr ⟨p ⟨g,hg⟩,Finset.mem_filter.mpr ⟨hg,hg,rfl⟩⟩
      · intro i j g hi hj
        obtain ⟨_,_,ei⟩ := Finset.mem_filter.mp hi
        obtain ⟨_,_,ej⟩ := Finset.mem_filter.mp hj
        exact ei.symm.trans ej
      · intro i j hj
        obtain ⟨g,hg⟩ := hj
        have eq : B j = {g} :=
          Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hg)
            (by simpa using small j) |>.symm
        refine ⟨g,hg,?_⟩
        simpa [eq,goodsValue] using positive v hn i (B i)
    obtain ⟨p,hp,top⟩ := pick S (by omega)
    let P := Finset.univ.image p
    have sub : P ⊆ S := Finset.image_subset_iff.mpr (fun i _ => hp i)
    have card : P.card = n := by
      rw [show P = Finset.univ.image p from rfl, Finset.card_image_of_injective _ p.injective]
      simp
    have cap : (S \ P).card ≤ k*n+1 := by
      rw [Finset.card_sdiff_of_subset sub,card]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨R,B,⟨rs,bs,dis,cov,uniq⟩,r1,sz,one,_⟩ := ih _ cap
    have fresh (i j) : p i ∉ B j := fun hmem =>
      (Finset.mem_sdiff.mp (bs j hmem)).2 (Finset.mem_image_of_mem p (Finset.mem_univ i))
    have val (i) : goodsValue v i (insert (p i) (B i)) = v i (p i) + goodsValue v i (B i) :=
      Finset.sum_insert (fresh i i)
    have best (i g) (hg : g ∈ S \ P) : v i g ≤ v i (p i) := by
      obtain ⟨gs,gp⟩ := Finset.mem_sdiff.mp hg
      exact top i g gs (fun j e => gp (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))
    refine ⟨R,fun i => insert (p i) (B i),⟨rs.trans Finset.sdiff_subset,
      fun i => Finset.insert_subset (hp i) ((bs i).trans Finset.sdiff_subset),?_,?_,?_⟩,r1,?_,?_,?_⟩
    · intro i
      apply Finset.disjoint_left.mpr
      intro g hg gr
      rcases Finset.mem_insert.mp hg with rfl|gb
      · exact (Finset.mem_sdiff.mp (rs gr)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.disjoint_left.mp (dis i) gb gr
    · intro g hg
      by_cases gp : g ∈ P
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp gp
        exact Or.inr ⟨i,Finset.mem_insert_self _ _⟩
      rcases cov g (Finset.mem_sdiff.mpr ⟨hg,gp⟩) with gr|⟨i,gi⟩
      · exact Or.inl gr
      exact Or.inr ⟨i,Finset.mem_insert_of_mem gi⟩
    · intro i j g gi gj
      rcases Finset.mem_insert.mp gi with rfl|hi
      · exact (Finset.mem_insert.mp gj).elim (fun e => p.injective e) (fun hj => (fresh i j hj).elim)
      rcases Finset.mem_insert.mp gj with rfl|hj
      · exact (fresh j i hi).elim
      exact uniq i j g hi hj
    · intro i
      rw [Finset.card_insert_of_notMem (fresh i i)]
      exact Nat.succ_le_succ (sz i)
    · intro i j _
      refine ⟨p j,Finset.mem_insert_self _ _,?_⟩
      rw [Finset.sdiff_singleton_eq_erase,Finset.erase_insert (fresh j j),val]
      by_cases nej : (B j).Nonempty
      · obtain ⟨g,hg,le⟩ := one i j nej
        linarith only [add_one v hg i,le,best i g (bs j hg)]
      rw [Finset.not_nonempty_iff_eq_empty.mp nej]
      simpa [goodsValue] using add_nonneg (hn i (p i)) (positive v hn i (B i))
    · intro _ i g hg
      rw [val]
      exact (best i g (rs hg)).trans (le_add_of_nonneg_right (positive v hn i _))

end Fair
