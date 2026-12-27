import Cat52.Construction

/-!
# Change of endpoints, empty spine, and the exceptional order

This module never assumes that a tree witness of a singleton exists. The cases
of a one-vertex tree and a tree consisting of one edge are handled separately.
-/

open SimpleGraph

namespace Cat52

variable {V W : Type} {G : SimpleGraph V} {T : SimpleGraph W} {e : Bool}
  {A B a b : ℕ} {l : V → W} {s : Fin 0 → W}

/-- An edgeless graph can use any interval by spacing labels beyond the upper endpoint. -/
theorem edgeless_at [Finite V] (h : ∀ x y, x ≠ y → ¬ G.Adj x y) (hab : a ≤ b) :
    DiffAt G a b := by
  let f := Finite.equivFin V
  let p := fun v ↦ (b + 1) * (f v).val + 1
  have aux (x y : V) (hlt : (f x).val < (f y).val) : p x + b < p y := by
    have hh := Nat.mul_le_mul_left (b+1) (show (f x).val + 1 ≤ (f y).val from hlt)
    rw [Nat.mul_add, Nat.mul_one] at hh
    dsimp [p]
    omega
  refine ⟨p,hab,fun _ ↦ Nat.succ_pos _,?_⟩
  intro x y hxy
  refine iff_of_false (h x y hxy) ?_
  have hne : (f x).val ≠ (f y).val := fun he ↦ hxy (f.injective (Fin.ext he))
  unfold Band gap
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := aux x y hl
    omega
  · have := aux y x hl
    omega

/-- Even when no vertex is present, or there is just one, no pair is required. -/
theorem difference_small (G : SimpleGraph V) [Subsingleton V] : Difference G :=
  ⟨0, 0, fun _ ↦ 1, le_rfl, fun _ ↦ Nat.one_pos, fun x y h ↦
    False.elim (h (Subsingleton.elim x y))⟩

/-- A single isolated tree vertex survives deletion and has no degree-one vertices. -/
theorem empty_tree (e : Bool) (G : SimpleGraph V) [IsEmpty V] (hab : A ≤ B) :
    TreeAt e G A B := by
  let l : V → Fin 1 := fun v ↦ isEmptyElim v
  let T := pathGraph 1
  have hn (i : Fin 1) : ¬ Leaf T i := by
    intro h
    obtain ⟨j,hj⟩ := h.exists
    exact hj.ne (Subsingleton.elim _ _)
  have hf : Frame T l id := by
    refine ⟨IsTree.of_subsingleton, Function.injective_of_subsingleton _, ?_,
      Function.injective_id, ?_, fun _ _ ↦ Iff.rfl⟩
    · intro i
      exact iff_of_false (hn i) (by rintro ⟨v,_⟩; exact isEmptyElim v)
    · intro i
      exact iff_of_true (hn i) ⟨i, rfl⟩
  exact ⟨hab,Fin 1,inferInstance,T,1,l,id,Or.inl Nat.one_pos,hf,fun x ↦ isEmptyElim x⟩

/-- A tree with no spine consists of a pair of adjacent leaves. In particular,
the metric value for its distinct leaves is one, not two. -/
theorem Frame.empty_spine_dist (F : Frame T l s) {x y : V} (h : x ≠ y) :
    T.dist (l x) (l y) = 1 := by
  have every (w : W) : Leaf T w := by
    by_contra hw
    obtain ⟨i,_⟩ := (F.spine w).mp hw
    exact Fin.elim0 i
  obtain ⟨w,hw⟩ := (every (l x)).exists
  rcases adjacent_leaves F.tree.connected (every _) (every _) hw (l y) with he | he
  · exact False.elim (h (F.leaf_inj he.symm))
  · exact dist_eq_one_iff_adj.mpr (he.symm ▸ hw)

/-- For B ≥ 2 the lower endpoint is truncated at zero after removing the leaf edges.
This also deals correctly with the exceptional one-edge tree. -/
theorem TreeAt.unshift [Finite V] (h : TreeAt e G A B) (hb : 2 ≤ B) :
    DiffAt G (A - 2) (B - 2) := by
  obtain ⟨hab,W,_,T,k,l,s,_,F,adj⟩ := h
  rcases k with _ | k
  · by_cases ha : A ≤ 1
    · refine ⟨fun _ ↦ 1,by omega,fun _ ↦ Nat.one_pos,?_⟩
      intro x y hxy
      rw [adj x y hxy,F.empty_spine_dist hxy]
      dsimp [Band, gap]
      omega
    · apply edgeless_at _ (by omega)
      intro x y hxy
      rw [adj x y hxy,F.empty_spine_dist hxy]
      omega
  · choose p hp using F.attached (Nat.succ_pos k)
    refine ⟨fun x ↦ (p x).val + 1,by omega,fun _ ↦ Nat.succ_pos _,?_⟩
    intro x y hxy
    rw [adj x y hxy,F.leaf_formula hxy (hp x) (hp y)]
    dsimp [Band, gap]
    omega

/-- At upper endpoints below two a nonempty spine gives an edgeless graph.
The empty-spine exception is checked using its actual distance. -/
theorem TreeAt.below_two [Finite V] (h : TreeAt e G A B) (hb : B < 2) :
    Difference G := by
  obtain ⟨_,W,_,T,k,l,s,_,F,adj⟩ := h
  rcases k with _ | k
  · by_cases ha : A ≤ 1 ∧ 1 ≤ B
    · refine ⟨0,0,fun _ ↦ 1,le_rfl,fun _ ↦ Nat.one_pos,?_⟩
      intro x y hxy
      rw [adj x y hxy,F.empty_spine_dist hxy]
      dsimp [Band, gap]
      omega
    · refine ⟨1,1,edgeless_at ?_ le_rfl⟩
      intro x y hxy
      rw [adj x y hxy,F.empty_spine_dist hxy]
      exact ha
  · choose p hp using F.attached (Nat.succ_pos k)
    refine ⟨1,1,edgeless_at ?_ le_rfl⟩
    intro x y hxy
    rw [adj x y hxy,F.leaf_formula hxy (hp x) (hp y)]
    omega

theorem Literal.toDifference [Finite V] (h : Literal e G) : Difference G := by
  obtain ⟨A,B,ht⟩ := h
  rcases le_or_gt 2 B with hb | hb
  · exact ⟨_,_,ht.unshift hb⟩
  · exact ht.below_two hb

/-- A finite tree cannot have just one degree-one vertex. -/
theorem TreeAt.not_singleton (h : TreeAt e G A B) : Nat.card V ≠ 1 := by
  classical
  intro h1
  obtain ⟨hsub,⟨x⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
  obtain ⟨_,W,hfin,T,k,l,s,_,F,_⟩ := h
  obtain ⟨w,hw⟩ := (F.isLeaf x).exists
  have : Nontrivial W := ⟨l x,w,hw.ne⟩
  let _ := Fintype.ofFinite W
  obtain ⟨u,v,huv,hu,hv⟩ := F.tree.exists_ne_and_degree_eq_one
  obtain ⟨i,hi⟩ := (F.leaves u).mp ((leaf_iff_degree_one u).mpr hu)
  obtain ⟨j,hj⟩ := (F.leaves v).mp ((leaf_iff_degree_one v).mpr hv)
  exact huv (hi.symm.trans ((congrArg l (hsub.elim i j)).trans hj))

theorem Literal.not_singleton (h : Literal e G) : Nat.card V ≠ 1 := by
  obtain ⟨_,_,h⟩ := h
  exact h.not_singleton

/-- Corrected fixed-interval version of the equivalence, including order zero. -/
theorem shifted_iff [Finite V] (e : Bool) (G : SimpleGraph V) (a b : ℕ) :
    TreeAt e G (a + 2) (b + 2) ↔ Nat.card V ≠ 1 ∧ DiffAt G a b := by
  constructor
  · intro h
    exact ⟨h.not_singleton, by simpa using h.unshift (by omega)⟩
  · rintro ⟨h1,h⟩
    rcases subsingleton_or_nontrivial V with hsub | hnon
    · rcases isEmpty_or_nonempty V with he | hne
      · obtain ⟨p,hp⟩ := h
        exact empty_tree e G (Nat.add_le_add_right hp.1 2)
      · exact False.elim (h1 (Nat.card_eq_one_iff_unique.mpr ⟨hsub,hne⟩))
    · exact h.toTree e

/-- The two definitions of the full class agree precisely away from order one. -/
theorem literal_iff [Finite V] (e : Bool) (G : SimpleGraph V) :
    Literal e G ↔ Nat.card V ≠ 1 ∧ Difference G := by
  constructor
  · intro h
    exact ⟨h.not_singleton,h.toDifference⟩
  · rintro ⟨h1,a,b,h⟩
    exact ⟨_,_,(shifted_iff e G a b).mpr ⟨h1,h⟩⟩

end Cat52
