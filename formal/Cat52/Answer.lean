import Cat52.Bridge
import Cat52.Obstructions

/-!
# Answers to the last two parts of Problem 7

For the literal tree class the failure of induced heredity rules out every forbidden
family. Its one minimal nonmember therefore cannot characterize the class.
-/

open SimpleGraph

namespace Cat52

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem singleton_type_iso (h : Nat.card V = 1) (h' : Nat.card W = 1)
    (G : SimpleGraph V) (H : SimpleGraph W) : Nonempty (G ≃g H) := by
  obtain ⟨hv,⟨v⟩⟩ := Nat.card_eq_one_iff_unique.mp h
  obtain ⟨hw,⟨w⟩⟩ := Nat.card_eq_one_iff_unique.mp h'
  let _ : Unique V := ⟨⟨v⟩, fun x ↦ hv.elim x v⟩
  let _ : Unique W := ⟨⟨w⟩, fun x ↦ hw.elim x w⟩
  refine ⟨⟨Equiv.ofUnique V W, ?_⟩⟩
  intro x y
  exact iff_of_false (fun he ↦ he.ne (hw.elim _ _)) (fun he ↦ he.ne (hv.elim x y))

/-- For the literal class, the empty graph belongs and every graph of order
at least two contains an inadmissible singleton as a proper induced subgraph. -/
theorem literal_minimal_iff (e : Bool) (G : SimpleGraph V) :
    MinForbidden (@Literal e) G ↔ Nat.card V = 1 := by
  constructor
  · rintro ⟨hno,hsub⟩
    rcases isEmpty_or_nonempty V with he | hv
    · exact False.elim (hno ⟨0,0,empty_tree e G le_rfl⟩)
    obtain ⟨x⟩ := hv
    have hu : ({x} : Set V) = Set.univ := by
      by_contra h
      exact (hsub _ h).not_singleton Nat.card_unique
    have allx (v : V) : v = x := by
      have : v ∈ ({x} : Set V) := hu.symm ▸ Set.mem_univ v
      exact this
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun u v ↦ (allx u).trans (allx v).symm⟩,⟨x⟩⟩
  · intro h
    refine ⟨fun hl ↦ hl.not_singleton h, ?_⟩
    intro S hS
    obtain ⟨ss,_⟩ := Nat.card_eq_one_iff_unique.mp h
    have : IsEmpty S := ⟨fun v ↦ hS (Set.eq_univ_of_forall fun u ↦
      (ss.elim v.val u) ▸ v.property)⟩
    exact ⟨0,0,empty_tree e _ le_rfl⟩

theorem literal_not_infinite (e : Bool) : ¬ InfinitelyMany (@Literal e) := by
  rintro ⟨f,hm,hpair⟩
  have h (i : ℕ) := (literal_minimal_iff e _).mp (hm i)
  exact Nat.zero_ne_one (hpair 0 1 (singleton_type_iso (h 0) (h 1) _ _))

/-- Two isolated vertices have an actual caterpillar witness. -/
theorem literal_two (e : Bool) : Literal e (⊥ : SimpleGraph (Fin 2)) := by
  have hd : DiffAt (⊥ : SimpleGraph (Fin 2)) 1 1 :=
    edgeless_at (fun _ _ _ ↦ id) le_rfl
  exact ⟨_,_,hd.toTree e⟩

/-- Even an infinite list cannot work under the literal meaning of leaf. -/
theorem literal_no_family (e : Bool) {I : Type} (f : I → Graph) :
    ¬ Forbids (@Literal e) f := by
  intro h
  have h1 : Literal e ((⊥ : SimpleGraph (Fin 2)).induce ({0} : Set (Fin 2))) :=
    h.down (literal_two e) (Embedding.induce _)
  exact h1.not_singleton Nat.card_unique

theorem literal_no_finite_basis (e : Bool) : ¬ FiniteBasis (@Literal e) := by
  rintro ⟨_,f,h⟩
  exact literal_no_family e f h

/-- Answer in both semantics, for both conventions on allowing an empty spine. -/
theorem answer : Problem52 :=
  ⟨⟨infinitely_many,no_finite_basis⟩,fun e ↦ ⟨literal_not_infinite e,literal_no_finite_basis e⟩⟩

end Cat52
