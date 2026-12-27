import Cat52.Bound

/-!
# Distances in an actual unweighted caterpillar

The lower bound uses a projection of walks to the full spine. The argument allows
unoccupied interior positions and arbitrary multiplicities at a spine vertex.
-/

open SimpleGraph

namespace Cat52

variable {V W : Type} {T : SimpleGraph W} {k : ℕ} {l : V → W} {s : Fin k → W}

theorem leaf_iff_degree_one (x : W) [Fintype (T.neighborSet x)] :
    Leaf T x ↔ T.degree x = 1 := degree_eq_one_iff_existsUnique_adj.symm

theorem Leaf.agree {x y z : W} (h : Leaf T x) (hy : T.Adj x y) (hz : T.Adj x z) : y = z :=
  ExistsUnique.unique h hy hz

/-- If two leaves are adjacent, their edge is the whole connected graph. -/
theorem adjacent_leaves (hc : T.Connected) {x y : W} (hx : Leaf T x) (hy : Leaf T y)
    (hxy : T.Adj x y) (z : W) : z = x ∨ z = y := by
  have hz := (reachable_iff_reflTransGen x z).mp (hc x z)
  induction hz with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases ih with rfl | rfl
    · exact Or.inr (hx.agree h hxy)
    · exact Or.inl (hy.agree h hxy.symm)

/-- In the presence of a leaf the first step of every nonempty walk out of it is forced. -/
theorem leaf_distance (hc : T.Connected) {x y z : W} (hx : Leaf T x)
    (hxy : T.Adj x y) (hxz : x ≠ z) : T.dist x z = T.dist y z + 1 := by
  have lower (v : W) (p : T.Walk x v) (h : x ≠ v) : T.dist y v + 1 ≤ p.length := by
    cases p with
    | nil => exact False.elim (h rfl)
    | cons ha q =>
      rw [Walk.length_cons, hx.agree hxy ha]
      exact Nat.add_le_add_right (dist_le q) 1
  have upper := hc.dist_triangle (u := x) (v := y) (w := z)
  rw [dist_eq_one_iff_adj.mpr hxy] at upper
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x z
  have := lower z p hxz
  omega

/-- A potential increasing by at most one per edge bounds every graph distance from below. -/
theorem potential_distance (hc : T.Connected) (f : W → ℕ)
    (step : ∀ x y, T.Adj x y → f x ≤ f y + 1) (x y : W) : f x ≤ f y + T.dist x y := by
  have aux {u v : W} (p : T.Walk u v) : f u ≤ f v + p.length := by
    induction p with
    | nil => simp
    | cons h p ih =>
      have := step _ _ h
      rw [Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  rw [← hp]
  exact aux p

namespace Frame

theorem isLeaf (F : Frame T l s) (x : V) : Leaf T (l x) :=
  (F.leaves _).mpr ⟨x, rfl⟩

theorem notLeaf (F : Frame T l s) (i : Fin k) : ¬ Leaf T (s i) :=
  (F.spine _).mpr ⟨i, rfl⟩

theorem different (F : Frame T l s) (x : V) (i : Fin k) : l x ≠ s i := by
  intro he
  exact F.notLeaf i (he ▸ F.isLeaf x)

theorem attached (F : Frame T l s) (hk : 0 < k) (x : V) : ∃ i, T.Adj (l x) (s i) := by
  obtain ⟨w, hw⟩ := (F.isLeaf x).exists
  have hw' : ¬ Leaf T w := by
    intro h
    let i : Fin k := ⟨0,hk⟩
    rcases adjacent_leaves F.tree.connected (F.isLeaf x) h hw (s i) with h₁ | h₂
    · exact F.different x i h₁.symm
    · exact F.notLeaf i (h₂.symm ▸ h)
  obtain ⟨i, hi⟩ := (F.spine w).mp hw'
  exact ⟨i, hi.symm ▸ hw⟩

/-- Every leaf projects to its neighbour and every spine vertex projects to itself. -/
theorem projection (F : Frame T l s) (hk : 0 < k) :
    ∃ p : W → Fin k, (∀ i, p (s i) = i) ∧
      ∀ x y, T.Adj x y → (p x).val ≤ (p y).val + 1 := by
  have cover (x : W) : ∃ i, x = s i ∨ Leaf T x ∧ T.Adj x (s i) := by
    by_cases h : Leaf T x
    · obtain ⟨u, rfl⟩ := (F.leaves x).mp h
      obtain ⟨i, hi⟩ := F.attached hk u
      exact ⟨i, Or.inr ⟨h,hi⟩⟩
    · obtain ⟨i,hi⟩ := (F.spine x).mp h
      exact ⟨i, Or.inl hi.symm⟩
  choose p hp using cover
  have fix (i : Fin k) : p (s i) = i := by
    rcases hp (s i) with h | h
    · exact F.spine_inj h.symm
    · exact False.elim (F.notLeaf i h.1)
  refine ⟨p,fix,?_⟩
  intro x y ha
  rcases hp x with hx | hx
  · rcases hp y with hy | hy
    · have e : T.Adj (s (p x)) (s (p y)) := by
        exact (congrArg₂ T.Adj hx hy).mp ha
      rw [F.path, pathGraph_adj] at e
      omega
    · have e : x = s (p y) := hy.1.agree ha.symm hy.2
      rw [e, fix]
      omega
  · have e : y = s (p x) := hx.1.agree ha hx.2
    rw [e, fix]
    omega

theorem spine_upper (F : Frame T l s) (i j : Fin k) (hij : i.val ≤ j.val) :
    T.dist (s i) (s j) ≤ j.val - i.val := by
  generalize he : j.val - i.val = d
  induction d generalizing j with
  | zero =>
    have h : j = i := Fin.ext (by omega)
    simp [h]
  | succ d ih =>
    let t : Fin k := ⟨j.val - 1, by omega⟩
    have ht : t.val + 1 = j.val := by dsimp [t]; omega
    have hd := ih t (by omega) (by omega)
    have e : T.Adj (s t) (s j) := (F.path t j).mpr (pathGraph_adj.mpr (Or.inl ht))
    have upper := F.tree.connected.dist_triangle (u := s i) (v := s t) (w := s j)
    rw [dist_eq_one_iff_adj.mpr e] at upper
    omega

/-- Graph distance along the actual induced spine equals the difference of the indices. -/
theorem spine_distance (F : Frame T l s) (i j : Fin k) :
    T.dist (s i) (s j) = gap i.val j.val := by
  obtain ⟨p,fix,step⟩ := F.projection (Nat.zero_lt_of_lt i.isLt)
  have lb (u v : Fin k) : u.val ≤ v.val + T.dist (s u) (s v) := by
    simpa only [fix] using
      potential_distance F.tree.connected (fun x ↦ (p x).val) step (s u) (s v)
  unfold gap
  rcases le_total i.val j.val with h | h
  · have hu := F.spine_upper i j h
    have hl := lb j i
    rw [dist_comm] at hl
    omega
  · have hu := F.spine_upper j i h
    rw [dist_comm] at hu
    have hl := lb i j
    omega

/-- The +2 is derived in the graph metric, including when the attachment sites coincide. -/
theorem leaf_formula (F : Frame T l s) {x y : V} (h : x ≠ y) {i j : Fin k}
    (hx : T.Adj (l x) (s i)) (hy : T.Adj (l y) (s j)) :
    T.dist (l x) (l y) = gap i.val j.val + 2 := by
  rw [leaf_distance F.tree.connected (F.isLeaf x) hx (F.leaf_inj.ne h),
    dist_comm (u := s i) (v := l y),
    leaf_distance F.tree.connected (F.isLeaf y) hy (F.different y i),
    F.spine_distance, gap_comm j.val i.val]

end Frame

end Cat52
