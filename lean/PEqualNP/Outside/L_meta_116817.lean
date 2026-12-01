import PEqualNP.Defs

namespace PEqualNP.Outside

open CircuitLowerBounds
open NotPremium (Basis2 MonoBasis2)

private abbrev bit (w : List Bool) (i : ℕ) : Bool := w.getD i false

private def gateValue (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map (bit w))

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [gateValue g w]

private lemma fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, step, Nat.add_right_comm, Nat.add_assoc]

private lemma bit_append_same (w : List Bool) (v : Bool) :
    bit (w ++ [v]) w.length = v := by
  unfold bit
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp

private lemma bit_append_other (w : List Bool) (v : Bool) {i : ℕ} (hi : i ≠ w.length) :
    bit (w ++ [v]) i = bit w i := by
  by_cases h : i < w.length
  · exact List.getD_append _ _ _ _ h
  · unfold bit
    rw [List.getD_eq_default (w ++ [v]) _ (by simp; omega), List.getD_eq_default w _ (by omega)]

private def below (s : Finset ℕ) (a b : List Bool) : Prop :=
  ∀ i ∈ s, bit a i ≤ bit b i

-- Pull the requested wires back through the gate that creates wire n.
private def before (n : ℕ) (g : Gate) (s : Finset ℕ) : Finset ℕ :=
  if n ∈ s then s.erase n ∪ g.inputs.toFinset.filter (· < n) else s

private def demand (n : ℕ) (gs : List Gate) (s : Finset ℕ) : Finset ℕ :=
  match gs with
  | [] => s
  | g :: rest => before n g (demand (n + 1) rest s)

private lemma before_card (n : ℕ) (g : Gate) (s : Finset ℕ) (h : g.inputs.length ≤ 2) :
    (before n g s).card ≤ s.card + 1 := by
  by_cases hn : n ∈ s
  · simp only [before, hn, ite_true]
    have hc := Finset.card_union_le (s.erase n) (g.inputs.toFinset.filter (· < n))
    have he := Finset.card_erase_add_one hn
    have hf := Finset.card_filter_le g.inputs.toFinset (· < n)
    have hi := List.toFinset_card_le (l := g.inputs)
    omega
  · simp [before, hn]

private lemma demand_card (n : ℕ) (gs : List Gate) (s : Finset ℕ) (h : MonoBasis2 gs) :
    (demand n gs s).card ≤ s.card + gs.length := by
  induction gs generalizing n with
  | nil => simp [demand]
  | cons g gs ih =>
    have ht := ih (n + 1) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hg := before_card n g (demand (n + 1) gs s) (h g (by simp)).2
    simp only [demand, List.length_cons]
    omega

private lemma gateValue_mono (g : Gate) (a b : List Bool)
    (hop : g.op = .and ∨ g.op = .or)
    (h : ∀ i ∈ g.inputs, bit a i ≤ bit b i) :
    gateValue g a ≤ gateValue g b := by
  apply Bool.le_iff_imp.mpr
  rcases hop with hop | hop
  · simp only [gateValue, hop, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    rintro ha _ ⟨i, hi, rfl⟩
    exact Bool.le_iff_imp.mp (h i hi) (ha _ ⟨i, hi, rfl⟩)
  · simp only [gateValue, hop, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
    exact ⟨_, ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp (h i hi) ha⟩

private lemma gateValue_not (g : Gate) (a b : List Bool)
    (hop : g.op = .not) (h : ∀ i, bit a i ≤ bit b i) :
    gateValue g b ≤ gateValue g a := by
  simp only [gateValue, hop, GateOp.eval]
  cases he : g.inputs with
  | nil => simp
  | cons i rest =>
    have hn : ∀ x y : Bool, x ≤ y → (!y) ≤ (!x) := by decide
    exact hn _ _ (h i)

private lemma below_step (g : Gate) (a b : List Bool) (s : Finset ℕ)
    (hlen : a.length = b.length) (hop : g.op = .and ∨ g.op = .or)
    (h : below (before a.length g s) a b) :
    below s (step a g) (step b g) := by
  intro i hi
  by_cases hn : i = a.length
  · subst i
    change bit (a ++ [gateValue g a]) a.length ≤ bit (b ++ [gateValue g b]) a.length
    rw [bit_append_same, hlen, bit_append_same]
    apply gateValue_mono g a b hop
    intro j hj
    by_cases hjn : j < a.length
    · apply h
      simp [before, hi, hj, hjn]
    · unfold bit
      rw [List.getD_eq_default a _ (by omega), List.getD_eq_default b _ (by omega)]
  · change bit (a ++ [gateValue g a]) i ≤ bit (b ++ [gateValue g b]) i
    rw [bit_append_other _ _ hn, bit_append_other _ _ (by omega)]
    apply h
    by_cases hm : a.length ∈ s <;> simp [before, hm, hn, hi]

private lemma below_fold (gs : List Gate) (s : Finset ℕ) (hm : MonoBasis2 gs)
    {a b : List Bool} (hlen : a.length = b.length) (h : below (demand a.length gs s) a b) :
    below s (gs.foldl step a) (gs.foldl step b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun q hq => hm q (List.mem_cons_of_mem _ hq))
    · simp [step, hlen]
    · simpa only [step, List.length_append, List.length_singleton] using
        below_step g a b (demand (a.length + 1) gs s) hlen (hm g (by simp)).1 h

private def edges : List ℕ :=
  [0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7]

private def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    bit (List.ofFn x) (edges.getD (2 * i) 0) = true ∧
    bit (List.ofFn x) (edges.getD (2 * i + 1) 0) = true)

private def witness : List Gate :=
  [⟨.or, [0, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 5]⟩,
   ⟨.or, [9, 3]⟩, ⟨.and, [11, 6]⟩,
   ⟨.or, [11, 4]⟩, ⟨.and, [13, 7]⟩,
   ⟨.or, [10, 12]⟩, ⟨.or, [15, 14]⟩]

private lemma witness_mono : MonoBasis2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 2000000 in
private lemma witness_eval : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨witness, 16⟩ (List.ofFn x) = target x := by
  decide +kernel

private def neighbor : Fin 8 → Fin 8 := ![5, 5, 5, 6, 7, 0, 0, 0]

private def low (i : Fin 8) (j : Fin 8) : Bool := decide (j = neighbor i)

private def high (i : Fin 8) (j : Fin 8) : Bool := decide (j = i ∨ j = neighbor i)

private lemma target_bump : ∀ i : Fin 8, target (low i) = false ∧ target (high i) = true := by
  decide +kernel

private lemma bit_ofFn (x : Fin 8 → Bool) (i : Fin 8) : bit (List.ofFn x) i = x i := by
  unfold bit
  rw [List.getD_eq_getElem (List.ofFn x) false (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

private lemma bit_ofFn_out (x : Fin 8 → Bool) {j : ℕ} (hj : 8 ≤ j) :
    bit (List.ofFn x) j = false :=
  List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using hj)

private lemma bump_le (i : Fin 8) (j : ℕ) :
    bit (List.ofFn (low i)) j ≤ bit (List.ofFn (high i)) j := by
  by_cases hj : j < 8
  · let k : Fin 8 := ⟨j, hj⟩
    change bit (List.ofFn (low i)) k ≤ bit (List.ofFn (high i)) k
    rw [bit_ofFn, bit_ofFn]
    exact Bool.le_iff_imp.mpr (fun h => decide_eq_true (Or.inr (of_decide_eq_true h)))
  · rw [bit_ofFn_out _ (Nat.le_of_not_lt hj), bit_ofFn_out _ (Nat.le_of_not_lt hj)]

private lemma bump_eq (i : Fin 8) (j : ℕ) (hne : j ≠ i.val) :
    bit (List.ofFn (low i)) j = bit (List.ofFn (high i)) j := by
  by_cases hj : j < 8
  · let k : Fin 8 := ⟨j, hj⟩
    have hki : k ≠ i := fun e => hne (congrArg Fin.val e)
    change bit (List.ofFn (low i)) k = bit (List.ofFn (high i)) k
    rw [bit_ofFn, bit_ofFn]
    simp [low, high, hki]
  · rw [bit_ofFn_out _ (Nat.le_of_not_lt hj), bit_ofFn_out _ (Nat.le_of_not_lt hj)]

private lemma split_mono {pre post : List Gate} {g : Gate}
    (basis : Basis2 (pre ++ g :: post))
    (unique : ∀ i j : Fin (pre ++ g :: post).length,
      ((pre ++ g :: post).get i).op = .not →
      ((pre ++ g :: post).get j).op = .not → i = j)
    (hnot : g.op = .not) : MonoBasis2 pre ∧ MonoBasis2 post := by
  let k : Fin (pre ++ g :: post).length := ⟨pre.length, by simp⟩
  have hk : ((pre ++ g :: post).get k).op = .not := by
    simpa [k, List.get_eq_getElem, List.getElem_append_right] using hnot
  have mono (j : Fin (pre ++ g :: post).length) (hne : j ≠ k) :
      (((pre ++ g :: post).get j).op = .and ∨ ((pre ++ g :: post).get j).op = .or) ∧
        ((pre ++ g :: post).get j).inputs.length ≤ 2 := by
    obtain ⟨hop, hlen⟩ := basis _ (List.get_mem _ _)
    refine ⟨?_, hlen⟩
    rcases hop with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hne (unique j k hn hk)).elim
  constructor
  · intro q hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
    let j' : Fin (pre ++ g :: post).length := ⟨j.val, by have := j.isLt; simp; omega⟩
    have hne : j' ≠ k := by
      intro h
      have := congrArg Fin.val h
      exact (Nat.ne_of_lt j.isLt) this
    simpa [j', List.get_eq_getElem, List.getElem_append_left, j.isLt] using mono j' hne
  · intro q hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
    let j' : Fin (pre ++ g :: post).length :=
      ⟨pre.length + 1 + j.val, by have := j.isLt; simp; omega⟩
    have hne : j' ≠ k := by
      intro h
      have he := congrArg Fin.val h
      change pre.length + 1 + j.val = pre.length at he
      omega
    have he : j'.val - pre.length = j.val + 1 := by dsimp [j']; omega
    simpa [List.get_eq_getElem, List.getElem_append_right
      (show pre.length ≤ j'.val by dsimp [j']; omega), he, Nat.add_comm] using mono j' hne

private lemma eval_split (pre post : List Gate) (g : Gate) (o : ℕ) (x : Fin 8 → Bool) :
    Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) =
      bit (post.foldl step (step (pre.foldl step (List.ofFn x)) g)) o := by
  simp only [Circuit.eval, Circuit.wires]
  change bit ((pre ++ g :: post).foldl step (List.ofFn x)) o = _
  rw [List.foldl_append, List.foldl_cons]

-- If the suffix reads the NOT wire, its other requested wires cannot jointly see all inputs.
private lemma small_not_unused {pre post : List Gate} {g : Gate} {o : ℕ}
    (hmPre : MonoBasis2 pre) (hmPost : MonoBasis2 post) (hnot : g.op = .not)
    (hsize : pre.length + post.length ≤ 7)
    (heval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = target x) :
    8 + pre.length ∉ demand (8 + pre.length + 1) post {o} := by
  let n := 8 + pre.length
  let s := demand (n + 1) post {o}
  intro hn
  change n ∈ s at hn
  let q := demand 8 pre (s.erase n)
  have hs : s.card ≤ 1 + post.length := by simpa [s] using demand_card (n + 1) post {o} hmPost
  have hq : q.card ≤ 7 := by
    have hc := demand_card 8 pre (s.erase n) hmPre
    have he := Finset.card_erase_add_one hn
    dsimp [q]
    omega
  have hsub : ¬ Finset.range 8 ⊆ q := by
    intro h
    have hc := Finset.card_le_card h
    simp only [Finset.card_range] at hc
    omega
  obtain ⟨j, hj, hjq⟩ := Finset.not_subset.mp hsub
  let i : Fin 8 := ⟨j, Finset.mem_range.mp hj⟩
  let a := pre.foldl step (List.ofFn (low i))
  let b := pre.foldl step (List.ofFn (high i))
  have ha : a.length = n := by simp [a, fold_length, n]
  have hb : b.length = n := by simp [b, fold_length, n]
  have hab : ∀ k, bit a k ≤ bit b k := by
    intro k
    have h := below_fold pre {k} hmPre (a := List.ofFn (low i)) (b := List.ofFn (high i))
      (by simp) (fun l _ => bump_le i l)
    exact h k (Finset.mem_singleton_self k)
  have hba : below (s.erase n) b a := by
    apply below_fold pre (s.erase n) hmPre (by simp)
    intro k hk
    rw [List.length_ofFn] at hk
    have hne : k ≠ i.val := by
      intro e
      have e' : k = j := e
      exact hjq (e' ▸ hk)
    rw [bump_eq i k hne]
  have hstep : below s (step b g) (step a g) := by
    intro k hk
    by_cases he : k = n
    · subst k
      change bit (b ++ [gateValue g b]) n ≤ bit (a ++ [gateValue g a]) n
      rw [← hb, bit_append_same, hb, ← ha, bit_append_same]
      exact gateValue_not g a b hnot hab
    · change bit (b ++ [gateValue g b]) k ≤ bit (a ++ [gateValue g a]) k
      rw [bit_append_other _ _ (by simpa [hb] using he),
        bit_append_other _ _ (by simpa [ha] using he)]
      exact hba k (Finset.mem_erase.mpr ⟨he, hk⟩)
  have hfinal := below_fold post {o} hmPost (a := step b g) (b := step a g)
    (by simp [step, ha, hb]) (by simpa only [step, List.length_append, List.length_singleton, hb] using hstep)
  have ho := hfinal o (Finset.mem_singleton_self o)
  change bit (post.foldl step (step (pre.foldl step (List.ofFn (high i))) g)) o ≤
    bit (post.foldl step (step (pre.foldl step (List.ofFn (low i))) g)) o at ho
  rw [← eval_split, ← eval_split, heval, heval, (target_bump i).2, (target_bump i).1] at ho
  exact (by decide : ¬ true ≤ false) ho

private lemma replace_unused {pre post : List Gate} {g : Gate} {o : ℕ}
    (hmPost : MonoBasis2 post) (hn : 8 + pre.length ∉ demand (8 + pre.length + 1) post {o})
    (x : Fin 8 → Bool) :
    Circuit.eval ⟨pre ++ (⟨.or, []⟩ : Gate) :: post, o⟩ (List.ofFn x) =
      Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) := by
  let w := pre.foldl step (List.ofFn x)
  let a := step w (⟨.or, []⟩ : Gate)
  let b := step w g
  have hw : w.length = 8 + pre.length := by simp [w, fold_length]
  have ha : a.length = w.length + 1 := by simp [a, step]
  have hb : b.length = w.length + 1 := by simp [b, step]
  have he : ∀ i ∈ demand (w.length + 1) post {o}, bit a i = bit b i := by
    intro i hi
    have hne : i ≠ w.length := by
      rintro rfl
      exact hn (by simpa [hw] using hi)
    exact (bit_append_other _ _ hne).trans (bit_append_other _ _ hne).symm
  have hab := below_fold post {o} hmPost (a := a) (b := b) (by rw [ha, hb])
    (fun i hi => (he i (ha ▸ hi)).le)
  have hba := below_fold post {o} hmPost (a := b) (b := a) (by rw [ha, hb])
    (fun i hi => (he i (hb ▸ hi)).ge)
  rw [eval_split, eval_split]
  exact le_antisymm (hab o (Finset.mem_singleton_self o)) (hba o (Finset.mem_singleton_self o))

theorem L_meta_116817 :
    ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ),
      (∀ g ∈ gates,
         (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
          g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
          g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j : Fin gates.length,
        (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not →
        (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) →
      (∀ x : Fin 8 → Bool,
        PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) =
          decide (∃ i < ([0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2,
            (List.ofFn x).getD
              (([0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧
            (List.ofFn x).getD
              (([0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) →
      ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ),
        (∀ g ∈ gates',
           (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
            g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 8 → Bool,
        PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) =
          decide (∃ i < ([0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2,
            (List.ofFn x).getD
              (([0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧
            (List.ofFn x).getD
              (([0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o hb hu he
  change ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = target x at he
  change ∃ (gates' : List Gate) (o' : ℕ), MonoBasis2 gates' ∧ gates'.length ≤ gates.length ∧
    ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = target x
  by_cases hsize : 9 ≤ gates.length
  · exact ⟨witness, 16, witness_mono, hsize, witness_eval⟩
  by_cases hnot : ∃ g ∈ gates, g.op = .not
  · obtain ⟨g, hg, hgn⟩ := hnot
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
    obtain ⟨hmPre, hmPost⟩ := split_mono hb hu hgn
    have hle : pre.length + post.length ≤ 7 := by
      simp only [List.length_append, List.length_cons] at hsize
      omega
    have hn := small_not_unused hmPre hmPost hgn hle he
    refine ⟨pre ++ (⟨.or, []⟩ : Gate) :: post, o, ?_, by simp, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hmPre q hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact hmPost q hq
    · intro x
      exact (replace_unused hmPost hn x).trans (he x)
  · refine ⟨gates, o, ?_, le_rfl, he⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hb g hg
    refine ⟨?_, hlen⟩
    rcases hop with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hnot ⟨g, hg, hn⟩).elim

end PEqualNP.Outside
