import Cat52.Deletion

/-!
# Minimal obstructions and finite lists

The argument uses genuine induced embeddings.  Neither containment as an arbitrary
subgraph nor the existence of some nonmember on each of a few orders is sufficient.
-/

open SimpleGraph

namespace Cat52

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An elementary consequence valid for every characterization by induced avoidance. -/
theorem Forbids.down {I : Type} {P : Property} {F : I → Graph} (hf : Forbids P F)
    [Finite V] [Finite W] (h : P W H) (f : G ↪g H) : P V G := by
  apply (hf V G).mpr
  rintro i ⟨e⟩
  exact (hf W H).mp h i ⟨f.comp e⟩

/-- Membership of each proper induced subgraph also controls embeddings with proper range. -/
theorem small_embedding {n : ℕ} (hn : 6 ≤ n) [Finite V]
    (f : G ↪g exampleGraph n) (hs : Nat.card V < n + 4) : Difference G := by
  have hr : Set.range f ≠ Set.univ := by
    intro he
    have h := Nat.card_le_card_of_surjective f (Set.range_eq_univ.mp he)
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at h
    omega
  exact hereditary ((example_minimal hn).2 (Set.range f) hr) f.isoInduceRange.toEmbedding

/-- The original quantifiers, with a fixed clique of order four. -/
theorem bounded_test (k : ℕ) :
    ∃ n : ℕ, 6 ≤ n ∧ k < n ∧ ¬ Difference (exampleGraph n) ∧
      ∀ (U : Type) [Finite U] (J : SimpleGraph U), Nat.card U ≤ k →
        (J ↪g exampleGraph n) → Difference J := by
  let n := max 6 (k + 1)
  have hn : 6 ≤ n := le_max_left _ _
  have hk : k < n := Nat.lt_of_succ_le (le_max_right 6 (k + 1))
  exact ⟨n, hn, hk, not_difference hn, fun _ _ _ h f ↦ small_embedding hn f (by omega)⟩

/-- The graph on exactly i+10 vertices. -/
def obstruction (i : ℕ) : Graph :=
  ⟨Fin 4 ⊕ Fin (i + 6), inferInstance, exampleGraph (i + 6)⟩

theorem obstruction_order (i : ℕ) : Nat.card (obstruction i).V = i + 10 := by
  change Nat.card (Fin 4 ⊕ Fin (i + 6)) = i + 10
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
  omega

/-- Different orders give nonisomorphic minimal obstructions. -/
theorem infinitely_many : InfinitelyMany (@Difference) := by
  refine ⟨obstruction, fun i ↦ example_minimal (n := i+6) (by omega), ?_⟩
  rintro i j ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [obstruction_order, obstruction_order] at h
  omega

/-- No finite list of forbidden induced graphs defines the labelling class. -/
theorem no_finite_basis : ¬ FiniteBasis (@Difference) := by
  rintro ⟨k, f, hf⟩
  let bound := Finset.univ.sup fun i ↦ Nat.card (f i).V
  obtain ⟨n, _, _, hno, hsmall⟩ := bounded_test bound
  apply hno
  apply (hf _ _).mpr
  rintro i ⟨e⟩
  have hi : Nat.card (f i).V ≤ bound := Finset.le_sup (f := fun i ↦ Nat.card (f i).V)
    (Finset.mem_univ i)
  have hgood := hsmall _ _ hi e
  exact (hf _ _).mp hgood i ⟨Embedding.refl⟩

end Cat52
