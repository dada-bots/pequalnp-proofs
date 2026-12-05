import PEqualNP.Defs

namespace PEqualNP.Outside

theorem L_lib_24628 :
    ∀ (n : ℕ) (P : (Fin n → Fin n → Bool) → Prop),
      (∀ adj : Fin n → Fin n → Bool, (∀ u v, adj u v = adj v u) →
        (∀ u, adj u u = false) →
        (∀ x y z, adj x y = false → adj y z = false → adj x z = false) → P adj) →
      (∀ (adj : Fin n → Fin n → Bool) (a b c : Fin n),
        (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
        adj a b = false → adj b c = false → adj a c = true →
        P (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) →
        P (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else adj u v) →
        P adj) →
      ∀ adj : Fin n → Fin n → Bool, (∀ u v, adj u v = adj v u) →
        (∀ u, adj u u = false) → P adj := by
  intro n P hbase hstep adj hsym hloop
  let nonedges (table : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => table p.1 p.2 = false
  induction hcount : (nonedges adj).card using Nat.strong_induction_on generalizing adj with
  | ind k ih =>
    by_cases htrans : ∀ x y z, adj x y = false → adj y z = false → adj x z = false
    · exact hbase adj hsym hloop htrans
    push Not at htrans
    obtain ⟨a, b, c, hab, hbc, hac⟩ := htrans
    have hacTrue : adj a c = true := by simpa using hac
    have habNe : a ≠ b := by
      intro h
      subst b
      simp [hbc] at hacTrue
    have hbcNe : b ≠ c := by
      intro h
      subst c
      simp [hab] at hacTrue
    let addEdge (x y u v : Fin n) : Bool :=
      if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then true else adj u v
    have hchild (x y : Fin n) (hne : x ≠ y) (hxy : adj x y = false) :
        P (addEdge x y) := by
      have hlt : (nonedges (addEdge x y)).card < k := by
        rw [← hcount]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · rintro ⟨u, v⟩ hv
          simp only [nonedges, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
          · simp only [addEdge, ite_eq_left h, Bool.true_eq_false] at hv
          · simpa only [addEdge, ite_eq_right h] using hv
        · intro h
          have hmem : (x, y) ∈ nonedges adj := by simp [nonedges, hxy]
          rw [← h] at hmem
          simp [nonedges, addEdge] at hmem
      have hsym' (u v : Fin n) : addEdge x y u v = addEdge x y v u := by
        have hflip : ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔
            ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by tauto
        simp only [addEdge, hflip, hsym u v]
      have hloop' (u : Fin n) : addEdge x y u u = false := by
        have h : ¬ ((u = x ∧ u = y) ∨ (u = y ∧ u = x)) := by
          rintro (⟨hx, hy⟩ | ⟨hy, hx⟩) <;> exact hne (hx.symm.trans hy)
        simp only [addEdge, ite_eq_right h, hloop u]
      exact ih _ hlt (addEdge x y) hsym' hloop' rfl
    exact hstep adj a b c hsym hloop hab hbc hacTrue (hchild a b habNe hab)
      (hchild b c hbcNe hbc)

end PEqualNP.Outside
