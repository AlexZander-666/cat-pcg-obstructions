import Cat52.Definitions

/-!
# A local obstruction in a common interval

No choice of a total order of the vertices is needed. We use only a five-vertex
induced path whose centre is assigned a minimum label.
-/

open SimpleGraph

namespace Cat52

variable {a b m y z u w : ℕ}

theorem gap_comm (x y : ℕ) : gap x y = gap y x := by unfold gap; omega

theorem band_comm (a b x y : ℕ) : Band a b x y ↔ Band a b y x := by
  unfold Band
  rw [gap_comm]

theorem band_ordered {x y : ℕ} (h : x ≤ y) :
    Band a b x y ↔ x + a ≤ y ∧ y ≤ x + b := by
  unfold Band gap
  omega

/-- The oriented form. The only ordering assumption beyond minimality is y ≤ z. -/
theorem path_bound_ordered (hmy : m ≤ y) (hyz : y ≤ z) (hmu : m ≤ u) (hmw : m ≤ w)
    (h₁ : Band a b m y) (h₂ : Band a b m z) (h₃ : Band a b y u) (h₄ : Band a b z w)
    (h₅ : ¬ Band a b y z) (h₆ : ¬ Band a b z u) (h₇ : ¬ Band a b y w)
    (h₈ : ¬ Band a b u w) : 0 < a ∧ b < 3 * a := by
  rw [band_ordered hmy] at h₁
  rw [band_ordered (hmy.trans hyz)] at h₂
  rw [band_ordered hyz] at h₅
  have hyz' : z < y + a := by omega
  have hyu : y < u := by
    by_contra! hu
    rw [band_comm, band_ordered hu] at h₃
    rw [band_comm, band_ordered (hu.trans hyz)] at h₆
    omega
  rw [band_ordered hyu.le] at h₃
  have hzu : z < u := by omega
  rw [band_ordered hzu.le] at h₆
  have hzu' : u < z + a := by omega
  rcases le_total w z with hw | hw
  · rw [band_comm, band_ordered hw] at h₄
    have hwy : w ≤ y := by omega
    rw [band_comm, band_ordered hwy] at h₇
    rw [band_comm, band_ordered (hwy.trans hyu.le)] at h₈
    omega
  · rw [band_ordered hw] at h₄
    have huw : u ≤ w := by omega
    rw [band_ordered (hyz.trans hw)] at h₇
    rw [band_ordered huw] at h₈
    omega

/-- The five vertices, in path order, are u,y,m,z,w. Only the needed nonedges are used. -/
theorem path_bound (hmy : m ≤ y) (hmz : m ≤ z) (hmu : m ≤ u) (hmw : m ≤ w)
    (h₁ : Band a b m y) (h₂ : Band a b m z) (h₃ : Band a b y u) (h₄ : Band a b z w)
    (h₅ : ¬ Band a b y z) (h₆ : ¬ Band a b z u) (h₇ : ¬ Band a b y w)
    (h₈ : ¬ Band a b u w) : 0 < a ∧ b < 3 * a := by
  rcases le_total y z with h | h
  · exact path_bound_ordered hmy h hmu hmw h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · rw [band_comm] at h₅ h₈
    exact path_bound_ordered hmz h hmw hmu h₂ h₁ h₄ h₃ h₅ h₇ h₆ h₈

/-- Four pairwise adjacent vertices require the opposite bound, regardless of order. -/
theorem clique_bound {x y z t : ℕ} (hxy : Band a b x y) (hxz : Band a b x z)
    (hxt : Band a b x t) (hyz : Band a b y z) (hyt : Band a b y t)
    (hzt : Band a b z t) : 3 * a ≤ b := by
  unfold Band gap at *
  omega

/-- Subtraction modulo n, written so that the wrap at zero is explicit. -/
theorem sub_one {n : ℕ} (i j : Fin n) :
    (i - j).val = 1 ↔ i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = n ∧ 1 < n) := by
  rcases le_or_gt j i with h | h
  · rw [Fin.sub_val_of_le h]
    omega
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The library cycle has exactly the ordinary consecutive and wraparound edges. -/
theorem cycle_edges {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  rw [cycleGraph_adj', sub_one, sub_one]
  omega

theorem cycle_shift {n : ℕ} [NeZero n] (c i j : Fin n) :
    (cycleGraph n).Adj (c + i) (c + j) ↔ (cycleGraph n).Adj i j := by
  simp only [cycleGraph_adj', add_sub_add_left_eq_sub]

/-- All n ≥ 6 have a minimum-centred induced five-vertex path. -/
theorem cycle_bound {n : ℕ} (hn : 6 ≤ n) {p : Fin n → ℕ}
    (hp : Labels (cycleGraph n) a b p) : 0 < a ∧ b < 3 * a := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  let q := fun i : Fin n ↦ p (c + i)
  have hq (i j : Fin n) (h : i ≠ j) :
      Band a b (q i) (q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) :=
    (hp.2.2 _ _ (show c + i ≠ c + j from fun he ↦ h (add_left_cancel he))).symm.trans
      ((cycle_shift c i j).trans (cycle_edges (by omega) i j))
  have hmin (i : Fin n) : q 0 ≤ q i := by simpa [q] using hc (c + i) (Finset.mem_univ _)
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  let u : Fin n := ⟨2, by omega⟩
  let w : Fin n := ⟨n - 2, by omega⟩
  apply path_bound (hmin y) (hmin z) (hmin u) (hmin w)
  all_goals
    rw [hq _ _ (by simp [Fin.ext_iff, y, z, u, w] <;> omega)]
    simp [y, z, u, w] <;> omega

/-- Pullback along an induced embedding keeps the endpoints unchanged. -/
theorem Labels.pull {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {p : W → ℕ}
    (hp : Labels H a b p) (f : G ↪g H) : Labels G a b (p ∘ f) :=
  ⟨hp.1, fun x ↦ hp.2.1 (f x), fun _ _ h ↦
    f.map_rel_iff.symm.trans (hp.2.2 _ _ (f.injective.ne h))⟩

theorem hereditary {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Difference H) (f : G ↪g H) : Difference G := by
  obtain ⟨a,b,p,hp⟩ := h
  exact ⟨a,b,_,hp.pull f⟩

/-- All the obstructions, including the original K₄ ⊔ C₆. -/
theorem not_difference {n : ℕ} (hn : 6 ≤ n) : ¬ Difference (exampleGraph n) := by
  rintro ⟨a,b,p,hp⟩
  change Labels ((⊤ : SimpleGraph (Fin 4)) ⊕g cycleGraph n) a b p at hp
  have hc := cycle_bound hn (hp.pull Embedding.sumInr)
  have hk := hp.pull Embedding.sumInl
  have e (x y : Fin 4) (h : x ≠ y) : Band a b (p (.inl x)) (p (.inl y)) :=
    (hk.2.2 x y h).mp (by simpa using h)
  exact hc.2.not_ge (clique_bound (e 0 1 (by decide)) (e 0 2 (by decide))
    (e 0 3 (by decide)) (e 1 2 (by decide)) (e 1 3 (by decide)) (e 2 3 (by decide)))

end Cat52
