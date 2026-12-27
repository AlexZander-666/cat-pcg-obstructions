import Cat52.Bound

/-!
# Two explicit deletion certificates

A missing cycle vertex cuts the cycle into one path. A missing clique vertex leaves
at most three clique vertices. Restrictions of the certificates cover all further deletions.
-/

open SimpleGraph

namespace Cat52

variable {n : ℕ}

/-- Position on the linear order starting after the omitted vertex. -/
def cutPos (c i : Fin n) : ℕ :=
  if c.val < i.val then i.val - c.val else n - c.val + i.val

theorem cutPos_pos (c i : Fin n) : 0 < cutPos c i := by
  unfold cutPos
  split <;> omega

theorem cut_edges (hn : 6 ≤ n) (c i j : Fin n) (hi : i ≠ c) (hj : j ≠ c) :
    (cycleGraph n).Adj i j ↔ Band 1 3 (5 + 3 * cutPos c i) (5 + 3 * cutPos c j) := by
  rw [cycle_edges (by omega)]
  unfold Band gap cutPos
  split_ifs <;> omega

/-- In order of increasing labels the gaps are 4, then 3's, then 4.
This formula gives the labels in the *cyclic* order of the standard cycle. -/
def cyclePos (i : Fin n) : ℕ :=
  if i.val = 0 then 1
  else if 2 * i.val < n then 6 * i.val - 1
  else if 2 * i.val ≤ n + 1 then 3 * n
  else 6 * (n - i.val) + 2

theorem cyclePos_pos (i : Fin n) : 0 < cyclePos i := by
  unfold cyclePos
  split_ifs <;> omega

/-- Both parities of n. The outermost pair of the cyclic indexing wraps around. -/
theorem cyclePos_edges (hn : 6 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ Band 4 8 (17 + cyclePos i) (17 + cyclePos j) := by
  rw [cycle_edges (by omega)]
  unfold Band gap cyclePos
  split_ifs <;> omega

/-- Compress the three retained clique positions into 1, 5, 9. -/
def afterCliqueCut (c i : Fin 4) : ℕ :=
  1 + 4 * (if i.val < c.val then i.val else i.val - 1)

theorem afterCliqueCut_bounds (c i : Fin 4) :
    1 ≤ afterCliqueCut c i ∧ afterCliqueCut c i ≤ 9 := by
  unfold afterCliqueCut
  split_ifs <;> omega

theorem afterCliqueCut_adj (c i j : Fin 4) (hi : i ≠ c) (hj : j ≠ c) (hne : i ≠ j) :
    Band 4 8 (afterCliqueCut c i) (afterCliqueCut c j) := by
  unfold afterCliqueCut Band gap
  split_ifs <;> omega

/-- A certificate away from one omitted vertex restricts to any set avoiding it. -/
theorem off_vertex {V : Type} {G : SimpleGraph V} {a b : ℕ} {S : Set V}
    {c : V} (h : c ∉ S) (p : V → ℕ) (hab : a ≤ b)
    (hpos : ∀ i, i ≠ c → 0 < p i)
    (hadj : ∀ i j, i ≠ c → j ≠ c → i ≠ j → (G.Adj i j ↔ Band a b (p i) (p j))) :
    DiffAt (G.induce S) a b := by
  have away (x : S) : x.val ≠ c := fun he ↦ h (he ▸ x.property)
  exact ⟨fun i ↦ p i.val, hab, fun i ↦ hpos i.val (away i),
    fun i j hij ↦ hadj i.val j.val (away i) (away j) (fun he ↦ hij (Subtype.ext he))⟩

/-- A single common interval for the retained clique and every path in the residual forest. -/
theorem missing_cycle (hn : 6 ≤ n) {S : Set (Fin 4 ⊕ Fin n)} (c : Fin n)
    (h : Sum.inr c ∉ S) : DiffAt ((exampleGraph n).induce S) 1 3 := by
  apply off_vertex h (Sum.elim (fun i ↦ i.val + 1) (fun i ↦ 5 + 3 * cutPos c i)) (by decide)
  · rintro (i|i) _ <;> simp [Sum.elim]
  · rintro (i|i) (j|j) hi hj hij
    · change i ≠ j ↔ Band 1 3 (i.val + 1) (j.val + 1)
      have hne : i ≠ j := fun he ↦ hij (congrArg Sum.inl he)
      unfold Band gap
      omega
    · simp only [exampleGraph, sum_adj, Sum.elim_inl, Sum.elim_inr, false_iff]
      have := cutPos_pos c j
      unfold Band gap
      omega
    · simp only [exampleGraph, sum_adj, Sum.elim_inl, Sum.elim_inr, false_iff]
      have := cutPos_pos c i
      unfold Band gap
      omega
    · exact cut_edges hn c i j (fun he ↦ hi (congrArg Sum.inr he))
        (fun he ↦ hj (congrArg Sum.inr he))

/-- A single common interval for at most three clique vertices and the intact cycle. -/
theorem missing_clique (hn : 6 ≤ n) {S : Set (Fin 4 ⊕ Fin n)} (c : Fin 4)
    (h : Sum.inl c ∉ S) : DiffAt ((exampleGraph n).induce S) 4 8 := by
  apply off_vertex h (Sum.elim (afterCliqueCut c) (fun i ↦ 17 + cyclePos i)) (by decide)
  · rintro (i|i) hi
    · exact (afterCliqueCut_bounds c i).1
    · change 0 < 17 + cyclePos i
      omega
  · rintro (i|i) (j|j) hi hj hij
    · change i ≠ j ↔ Band 4 8 (afterCliqueCut c i) (afterCliqueCut c j)
      have hne : i ≠ j := fun he ↦ hij (congrArg Sum.inl he)
      exact iff_of_true hne (afterCliqueCut_adj c i j (fun he ↦ hi (congrArg Sum.inl he))
        (fun he ↦ hj (congrArg Sum.inl he)) hne)
    · simp only [exampleGraph, sum_adj, Sum.elim_inl, Sum.elim_inr, false_iff]
      have := afterCliqueCut_bounds c i
      have := cyclePos_pos j
      unfold Band gap
      omega
    · simp only [exampleGraph, sum_adj, Sum.elim_inl, Sum.elim_inr, false_iff]
      have := afterCliqueCut_bounds c j
      have := cyclePos_pos i
      unfold Band gap
      omega
    · exact cyclePos_edges hn i j

/-- Each individual graph is minimal, without choosing a smaller unknown obstruction. -/
theorem example_minimal (hn : 6 ≤ n) : MinForbidden (@Difference) (exampleGraph n) := by
  refine ⟨not_difference hn, ?_⟩
  intro S hS
  obtain ⟨c,hc⟩ := not_forall.mp (mt Set.eq_univ_of_forall hS)
  cases c with
  | inl i => exact ⟨4,8,missing_clique hn i hc⟩
  | inr i => exact ⟨1,3,missing_cycle hn i hc⟩

end Cat52
