import Cat52.Controls

/-!
# Minimal forbidden induced subgraphs of graphs with an interval difference labelling

The complete answer is `Cat52.answer`. See `Cat52.example_minimal` for the explicit
family, `Cat52.literal_iff` for the exact exception, and `Cat52.literal_minimal_iff`
for the separate classification under the literal degree-one definition.
-/

open SimpleGraph
namespace Cat52

/-- The claims of the paper, with the vertex types, quantifiers and exceptions explicit. -/
def Statement : Prop :=
  (∀ (n a b : ℕ), 6 ≤ n → DiffAt (cycleGraph n) a b → 0 < a ∧ b < 3*a) ∧
  (∀ n : ℕ, 6 ≤ n → ¬ Difference (exampleGraph n) ∧
    ∀ S : Set (Fin 4 ⊕ Fin n), S ≠ Set.univ → Difference ((exampleGraph n).induce S)) ∧
  DiffAt (exampleGraph 5) 5 15 ∧
  (∀ k : ℕ, ∃ n : ℕ, 6 ≤ n ∧ k < n ∧ ¬ Difference (exampleGraph n) ∧
    ∀ (U : Type) [Finite U] (J : SimpleGraph U), Nat.card U ≤ k →
      (J ↪g exampleGraph n) → Difference J) ∧
  (∃ f : ℕ → Graph, (∀ i, MinForbidden (@Difference) (f i).graph) ∧
    ∀ i j, Nonempty ((f i).graph ≃g (f j).graph) → i = j) ∧
  (¬ ∃ (k : ℕ) (f : Fin k → Graph), Forbids (@Difference) f) ∧
  (∀ (e : Bool) (V : Type) [Finite V] (G : SimpleGraph V) (a b : ℕ),
    TreeAt e G (a+2) (b+2) ↔ Nat.card V ≠ 1 ∧ DiffAt G a b) ∧
  (∀ (e : Bool) (V : Type) [Finite V] (G : SimpleGraph V),
    Literal e G ↔ Nat.card V ≠ 1 ∧ Difference G) ∧
  (∀ (e : Bool) (V : Type) [Finite V] (G : SimpleGraph V),
    MinForbidden (@Literal e) G ↔ Nat.card V = 1) ∧
  (∀ e : Bool, ¬ InfinitelyMany (@Literal e)) ∧
  (∀ (e : Bool) (I : Type) (f : I → Graph), ¬ Forbids (@Literal e) f)

theorem verified : Statement :=
  ⟨fun _ _ _ hn ⟨_, hp⟩ ↦ cycle_bound hn hp,
   fun _ hn ↦ example_minimal hn, five_joint_positive, bounded_test,
   infinitely_many, no_finite_basis, fun e _ _ G ↦ shifted_iff e G,
   fun e _ _ G ↦ literal_iff e G, fun e _ _ G ↦ literal_minimal_iff e G,
   literal_not_infinite, fun e _ f ↦ literal_no_family e f⟩

end Cat52
