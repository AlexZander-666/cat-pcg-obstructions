import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Sum

/-!
# Cat-PCG and two readings of Problem 7

All graphs to which the problem is applied are finite. A representation has one interval
for all distinct pairs. The literal tree definition uses the actual graph metric, a bijection
with the degree-one vertices, and a path indexing of all remaining vertices.
-/

open SimpleGraph

namespace Cat52

/-- The absolute difference of two natural numbers, using truncated subtraction. -/
def gap (x y : ℕ) : ℕ := x - y + (y - x)

/-- Both endpoints count. -/
def Band (a b x y : ℕ) : Prop := a ≤ gap x y ∧ gap x y ≤ b

/-- Labels are positive and may coincide. The relation is checked only for distinct vertices. -/
def Labels {V : Type} (G : SimpleGraph V) (a b : ℕ) (p : V → ℕ) : Prop :=
  a ≤ b ∧ (∀ x, 0 < p x) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ Band a b (p x) (p y))

/-- The labelling reading of Cat-PCG at fixed endpoints (Definition 3). -/
def DiffAt {V : Type} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ p : V → ℕ, Labels G a b p

/-- The full hereditary class, including the empty graph and the singleton. -/
def Difference {V : Type} (G : SimpleGraph V) : Prop := ∃ a b, DiffAt G a b

/-- Leaf means exactly one neighbour. In particular an isolated vertex is not a leaf. -/
def Leaf {W : Type} (T : SimpleGraph W) (x : W) : Prop := ∃! y, T.Adj x y

/-- A labelled finite tree with all its leaves indexed by V and its entire spine indexed
by Fin k. The spine is the induced graph after one simultaneous deletion of the leaves. -/
structure Frame {V W : Type} {k : ℕ} (T : SimpleGraph W) (l : V → W) (s : Fin k → W) : Prop where
  tree : T.IsTree
  leaf_inj : Function.Injective l
  leaves : ∀ x, Leaf T x ↔ x ∈ Set.range l
  spine_inj : Function.Injective s
  spine : ∀ x, ¬ Leaf T x ↔ x ∈ Set.range s
  path : ∀ i j, T.Adj (s i) (s j) ↔ (pathGraph k).Adj i j

/-- Definitions 1–2 with unit edge lengths, before shifting the interval.
The flag allows (true) or excludes (false) a spine of order zero. -/
def TreeAt (allowEmpty : Bool) {V : Type} (G : SimpleGraph V) (A B : ℕ) : Prop :=
  A ≤ B ∧ ∃ (W : Type) (_ : Finite W) (T : SimpleGraph W) (k : ℕ) (l : V → W)
    (s : Fin k → W), (0 < k ∨ allowEmpty = true) ∧ Frame T l s ∧
      ∀ x y, x ≠ y → (G.Adj x y ↔ A ≤ T.dist (l x) (l y) ∧ T.dist (l x) (l y) ≤ B)

/-- The literal class of finite caterpillar witnesses with degree-one leaves. -/
def Literal (allowEmpty : Bool) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ A B, TreeAt allowEmpty G A B

/-- A property of simple graphs on arbitrary vertex types. -/
abbrev Property := (V : Type) → SimpleGraph V → Prop

/-- Minimal with respect to all proper induced subgraphs, including the empty subgraph. -/
def MinForbidden (P : Property) {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ P V G ∧ ∀ S : Set V, S ≠ Set.univ → P S (G.induce S)

/-- A finite graph, with no stipulated presentation of its vertex set. -/
structure Graph where
  V : Type
  finite : Finite V
  graph : SimpleGraph V

attribute [instance] Graph.finite

/-- Existence of infinitely many pairwise nonisomorphic minimal forbidden graphs. -/
def InfinitelyMany (P : Property) : Prop :=
  ∃ f : ℕ → Graph, (∀ i, MinForbidden P (f i).graph) ∧
    ∀ i j, Nonempty ((f i).graph ≃g (f j).graph) → i = j

/-- The given family characterizes the property by forbidden induced subgraphs.
A SimpleGraph.Embedding both preserves and reflects adjacency. -/
def Forbids {I : Type} (P : Property) (F : I → Graph) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), P V G ↔ ∀ i, ¬ Nonempty ((F i).graph ↪g G)

/-- Includes the possibility of an empty forbidden family. -/
def FiniteBasis (P : Property) : Prop := ∃ (k : ℕ) (f : Fin k → Graph), Forbids P f

/-- The graph K₄ disjoint union Cₙ with the library's ordinary cycle and disjoint sum. -/
def exampleGraph (n : ℕ) : SimpleGraph (Fin 4 ⊕ Fin n) :=
  (⊤ : SimpleGraph (Fin 4)) ⊕g cycleGraph n

/-- The two questions, posed separately on the two definitions. -/
def Problem52 : Prop :=
  (InfinitelyMany (@Difference) ∧ ¬ FiniteBasis (@Difference)) ∧
  ∀ e : Bool, ¬ InfinitelyMany (@Literal e) ∧ ¬ FiniteBasis (@Literal e)

end Cat52
