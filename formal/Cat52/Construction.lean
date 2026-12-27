import Cat52.Distance

/-!
# From a finite label range to a caterpillar

The construction retains every internal hole of the label range. The extreme
attachments ensure that neither end of the spine creates an unwanted leaf.
-/

open SimpleGraph

namespace Cat52

variable {V : Type} {k : ℕ}

/-- A vertex of maximal rank on a cycle would have two distinct neighbours of no
larger rank. This proves acyclicity without an implicit assumption on the edge count. -/
theorem acyclic_of_rank {T : SimpleGraph V} (r : V → ℕ)
    (uniq : ∀ x y z, T.Adj x y → T.Adj x z → r y ≤ r x → r z ≤ r x → y = z) :
    T.IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  rintro n hn ⟨f⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ r (f j)) Finset.univ_nonempty
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨n-1, by omega⟩
  have hy : (cycleGraph n).Adj (i + 0) (i + y) :=
    (cycle_shift i 0 y).mpr ((cycle_edges (by omega) 0 y).mpr (Or.inl rfl))
  have hz : (cycleGraph n).Adj (i + 0) (i + z) := by
    rw [cycle_shift, cycle_edges (by omega)]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [z]; omega⟩))
  rw [add_zero] at hy hz
  have he := uniq _ _ _ (f.toHom.map_adj hy) (f.toHom.map_adj hz)
    (hi _ (Finset.mem_univ _)) (hi _ (Finset.mem_univ _))
  have he' : y = z := add_left_cancel (f.injective he)
  have : y.val = z.val := congrArg Fin.val he'
  dsimp [y,z] at this
  omega

/-- The left summand contains the designated leaves. The right summand is a path. -/
def comb (p : V → Fin k) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl _, .inl _ => False
    | .inl x, .inr i => p x = i
    | .inr i, .inl x => p x = i
    | .inr i, .inr j => (pathGraph k).Adj i j
  symm.symm
    | .inl _, .inl _ => id
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => (pathGraph k).adj_symm
  loopless.irrefl
    | .inl _ => id
    | .inr _ => (pathGraph k).loopless.irrefl _

theorem comb_leaf (p : V → Fin k) (x : V) : Leaf (comb p) (.inl x) := by
  refine ⟨.inr (p x), rfl, ?_⟩
  rintro (y|j) h
  · exact False.elim h
  · exact congrArg Sum.inr (show p x = j from h).symm

theorem comb_tree (p : V → Fin k) (hk : 0 < k) : (comb p).IsTree := by
  constructor
  · apply (connected_iff_exists_forall_reachable _).mpr
    let i : Fin k := ⟨0,hk⟩
    let f : pathGraph k →g comb p := ⟨Sum.inr, fun h ↦ h⟩
    have here (j : Fin k) : (comb p).Reachable (.inr i) (.inr j) :=
      ((pathGraph_preconnected k) i j).map f
    refine ⟨.inr i, ?_⟩
    rintro (x|j)
    · exact (here (p x)).trans (Adj.reachable (show (comb p).Adj (.inr (p x)) (.inl x) from rfl))
    · exact here j
  · apply acyclic_of_rank (Sum.elim (fun _ ↦ k) Fin.val)
    rintro (x|i) y z hy hz ry rz
    · exact (comb_leaf p x).agree hy hz
    · cases y with
      | inl _ => exact False.elim (not_le_of_gt i.isLt ry)
      | inr j =>
        cases z with
        | inl _ => exact False.elim (not_le_of_gt i.isLt rz)
        | inr t =>
          change j.val ≤ i.val at ry
          change t.val ≤ i.val at rz
          change (pathGraph k).Adj i j at hy
          change (pathGraph k).Adj i t at hz
          rw [pathGraph_adj] at hy hz
          exact congrArg Sum.inr (Fin.ext (by omega))

/-- Hitting both end positions is enough, even for a single-vertex spine if there
are two distinct designated leaves. -/
theorem comb_spine [Nontrivial V] {p : V → Fin k}
    (hl : ∃ x, (p x).val = 0) (hr : ∃ x, (p x).val + 1 = k) (i : Fin k) :
    ¬ Leaf (comb p) (.inr i) := by
  intro h
  by_cases hk : k = 1
  · obtain ⟨x,y,hxy⟩ := exists_pair_ne V
    have ha (v : V) : (comb p).Adj (.inr i) (.inl v) := show p v = i from Fin.ext (by omega)
    exact hxy (Sum.inl.inj (h.agree (ha x) (ha y)))
  have ha (j : Fin k) (hj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      (comb p).Adj (.inr i) (.inr j) := pathGraph_adj.mpr hj
  by_cases hi : i.val = 0
  · obtain ⟨x,hx⟩ := hl
    have hx' : (comb p).Adj (.inr i) (.inl x) := show p x = i from Fin.ext (by omega)
    have he := h.agree hx' (ha ⟨1,by omega⟩ (Or.inl (by simp [hi])))
    cases he
  by_cases ht : i.val + 1 = k
  · obtain ⟨x,hx⟩ := hr
    have hx' : (comb p).Adj (.inr i) (.inl x) := show p x = i from Fin.ext (by omega)
    have he := h.agree hx' (ha ⟨i.val-1,by omega⟩ (Or.inr (by simp; omega)))
    cases he
  let j : Fin k := ⟨i.val-1, by omega⟩
  let t : Fin k := ⟨i.val+1, by omega⟩
  have he := h.agree (ha j (Or.inr (by dsimp [j]; omega))) (ha t (Or.inl rfl))
  have : j.val = t.val := congrArg Fin.val (Sum.inr.inj he)
  dsimp [j,t] at this
  omega

theorem comb_frame [Nontrivial V] {p : V → Fin k}
    (hl : ∃ x, (p x).val = 0) (hr : ∃ x, (p x).val + 1 = k) :
    Frame (comb p) Sum.inl Sum.inr := by
  obtain ⟨v,hv⟩ := hl
  have hk : 0 < k := Nat.zero_lt_of_lt (p v).isLt
  refine ⟨comb_tree p hk, Sum.inl_injective, ?_, Sum.inr_injective, ?_, fun _ _ ↦ Iff.rfl⟩
  · rintro (x|i)
    · exact iff_of_true (comb_leaf p x) ⟨x,rfl⟩
    · exact iff_of_false (comb_spine ⟨v,hv⟩ hr i) (by rintro ⟨w,h⟩; cases h)
  · rintro (x|i)
    · exact iff_of_false (not_not.mpr (comb_leaf p x)) (by rintro ⟨w,h⟩; cases h)
    · exact iff_of_true (comb_spine ⟨v,hv⟩ hr i) ⟨i,rfl⟩

/-- Construct the shifted tree witness, on exactly the necessary domain for this construction. -/
theorem DiffAt.toTree [Finite V] [Nontrivial V] {G : SimpleGraph V} {a b : ℕ}
    (h : DiffAt G a b) (e : Bool) : TreeAt e G (a + 2) (b + 2) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨p,hab,_,hadj⟩ := h
  obtain ⟨lo,_,low⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  obtain ⟨hi,_,high⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hm (v : V) : p lo ≤ p v := low v (Finset.mem_univ _)
  have hM (v : V) : p v ≤ p hi := high v (Finset.mem_univ _)
  let k := p hi - p lo + 1
  let site : V → Fin k := fun x ↦ ⟨p x - p lo, by
    have := hM x
    dsimp [k]
    omega⟩
  have frame : Frame (comb site) Sum.inl Sum.inr :=
    comb_frame ⟨lo, Nat.sub_self _⟩ ⟨hi, rfl⟩
  refine ⟨by omega, V ⊕ Fin k, inferInstance, comb site, k, Sum.inl, Sum.inr,
    Or.inl (Nat.succ_pos _), frame, ?_⟩
  intro x y hxy
  have eq := frame.leaf_formula hxy (i := site x) (j := site y) rfl rfl
  rw [hadj x y hxy, eq]
  have := hm x
  have := hm y
  dsimp [site, Band, gap]
  omega

end Cat52
