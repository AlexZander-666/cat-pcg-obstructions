import Cat52.Answer

/-!
# Fixed positive and negative controls for the definitions

The relevant cases are checked in the kernel. The C₅ example keeps the clique and
uses the same endpoints in both components. This prevents shortening the hypothesis n ≥ 6.
-/

open SimpleGraph

namespace Cat52

/-- The exact cyclic labels from the even case of the original Theorem 5. -/
def six : Fin 6 → ℕ
  | ⟨0,_⟩ => 1
  | ⟨1,_⟩ => 4
  | ⟨2,_⟩ => 8
  | ⟨3,_⟩ => 13
  | ⟨4,_⟩ => 10
  | ⟨5,_⟩ => 6

theorem six_positive : DiffAt (cycleGraph 6) 3 5 := by
  refine ⟨six, ?_⟩
  unfold Labels Band gap
  decide

theorem four_positive : DiffAt (⊤ : SimpleGraph (Fin 4)) 1 3 := by
  refine ⟨fun i ↦ i.val + 1,?_⟩
  unfold Labels Band gap
  decide

theorem four_negative : ¬ DiffAt (⊤ : SimpleGraph (Fin 4)) 1 2 := by
  rintro ⟨p,hp⟩
  have h (i j : Fin 4) (hne : i ≠ j) : Band 1 2 (p i) (p j) :=
    (hp.2.2 i j hne).mp (by simpa using hne)
  have := clique_bound (h 0 1 (by decide)) (h 0 2 (by decide)) (h 0 3 (by decide))
    (h 1 2 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide))
  omega

theorem six_joint_negative : ¬ Difference (exampleGraph 6) := not_difference le_rfl

/-- The two ends of the five-vertex path become adjacent on C₅. -/
def five : Fin 5 → ℕ
  | ⟨0,_⟩ => 1
  | ⟨1,_⟩ => 9
  | ⟨2,_⟩ => 17
  | ⟨3,_⟩ => 5
  | ⟨4,_⟩ => 13

theorem five_joint_positive : DiffAt (exampleGraph 5) 5 15 := by
  refine ⟨Sum.elim (fun i ↦ 33 + 5 * i.val) five, by decide, ?_, ?_⟩
  · rintro (i|i)
    · change 0 < 33 + 5 * i.val
      omega
    · exact (by decide : ∀ i, 0 < five i) i
  · rintro (i|i) (j|j)
    all_goals
      simp only [exampleGraph, sum_adj, Sum.elim_inl, Sum.elim_inr, Band, gap]
      revert i j
      decide

/-- At zero lower endpoint the clique may use a repeated label. -/
theorem zero_clique : DiffAt (⊤ : SimpleGraph (Fin 4)) 0 0 := by
  refine ⟨fun _ ↦ 1, ?_⟩
  unfold Labels Band gap
  decide

theorem six_zero_impossible (b : ℕ) : ¬ DiffAt (cycleGraph 6) 0 b := by
  rintro ⟨p,hp⟩
  exact (Nat.lt_irrefl 0) (cycle_bound le_rfl hp).1

/-- A difference certificate at every legal interval need not give a one-leaf tree. -/
theorem singleton_control (e : Bool) (a b : ℕ) (hab : a ≤ b) :
    DiffAt (⊥ : SimpleGraph Unit) a b ∧ ¬ Literal e (⊥ : SimpleGraph Unit) := by
  exact ⟨⟨fun _ ↦ 1,hab,fun _ ↦ Nat.one_pos,
    fun x y h ↦ False.elim (h (Subsingleton.elim x y))⟩,
    fun h ↦ h.not_singleton Nat.card_unique⟩

/-- An actual two-vertex tree has an empty spine and distance one between its leaves. -/
theorem one_edge_allowed : TreeAt true (⊤ : SimpleGraph (Fin 2)) 1 1 := by
  let T : SimpleGraph (Fin 2) := ⊤
  have ht : T.IsTree := ⟨connected_top, IsAcyclic.of_card_le_two (by simp)⟩
  have hl : ∀ x, Leaf T x := by
    intro x
    change ∃! y : Fin 2, x ≠ y
    refine ⟨⟨1-x.val,by omega⟩,?_,?_⟩
    · simp only [ne_eq, Fin.ext_iff]
      omega
    · intro y h
      exact Fin.ext (by simp only; omega)
  have hf : Frame T id (Fin.elim0 : Fin 0 → Fin 2) := by
    refine ⟨ht, Function.injective_id, fun x ↦ iff_of_true (hl x) ⟨x,rfl⟩,
      Function.injective_of_subsingleton _, ?_, fun i ↦ i.elim0⟩
    intro x
    exact iff_of_false (not_not.mpr (hl x)) (by rintro ⟨i,_⟩; exact i.elim0)
  refine ⟨le_rfl,Fin 2,inferInstance,T,0,id,Fin.elim0,Or.inr rfl,hf,?_⟩
  intro x y h
  rw [hf.empty_spine_dist h]
  exact iff_of_true h ⟨le_rfl,le_rfl⟩

/-- Requiring a nonempty spine precludes this particular *fixed* interval. -/
theorem one_edge_excluded : ¬ TreeAt false (⊤ : SimpleGraph (Fin 2)) 1 1 := by
  rintro ⟨_,W,_,T,k,l,s,hk,F,h⟩
  have pos : 0 < k := hk.resolve_right (by decide)
  obtain ⟨i,hi⟩ := F.attached pos 0
  obtain ⟨j,hj⟩ := F.attached pos 1
  have ne : (0 : Fin 2) ≠ 1 := by decide
  have upper := ((h 0 1 ne).mp ne).2
  rw [F.leaf_formula ne hi hj] at upper
  omega

/-- A star with a single hub and at least two leaves realizes an edgeless graph. -/
theorem edgeless_star {V : Type} [Finite V] [Nontrivial V] (e : Bool) :
    TreeAt e (⊥ : SimpleGraph V) 3 3 := by
  have h : DiffAt (⊥ : SimpleGraph V) 1 1 := by
    refine ⟨fun _ ↦ 1, le_rfl, fun _ ↦ Nat.one_pos, ?_⟩
    intro x y _
    simp [Band, gap]
  exact h.toTree e

end Cat52
