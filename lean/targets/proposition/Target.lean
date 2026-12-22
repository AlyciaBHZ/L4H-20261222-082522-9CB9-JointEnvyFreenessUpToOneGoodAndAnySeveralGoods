import Mathlib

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
