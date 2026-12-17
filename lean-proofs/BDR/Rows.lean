import BDR.Layout

/-!
# Forming rows of a monotone matching

The current interface consists of an initial segment of the remaining
contacts in X order, all of one family. In Y order take the prefix
ending at its last contact. The new contacts in this prefix cross that
last contact and therefore all belong to the other family.

We recurse on the remaining contacts with the roles of X and Y reversed.
If the prefix contains no new contacts, we restart with a single contact
on X. This skips one interface between pieces, using no empty rows.
-/

namespace BDR.Layout

variable {E : Type} {x y : E → ℕ} {tag : E → Bool} {r : E → ℕ}
  {s o : Finset E}

/-- The two orders play symmetric roles. -/
private theorem reverse_order (h : Ordered x y tag) : Ordered y x tag := by
  refine ⟨h.injY, h.injX, ?_⟩
  intro a b ht hy
  rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
  · exact hlt
  · exact (ne_of_lt hy (congrArg y (h.injX heq))).elim
  · exact (Nat.lt_asymm hy (h.mono b a ht.symm hgt)).elim

/-- The contacts of the first interface of the remaining set. -/
private structure Front (s o : Finset E) (x : E → ℕ) (tag : E → Bool) : Prop where
  sub : o ⊆ s
  nonempty : s.Nonempty → o.Nonempty
  first : ∀ a ∈ o, ∀ b ∈ s, b ∉ o → x a < x b
  same : ∀ a ∈ o, ∀ b ∈ o, tag a = tag b

private theorem start (s : Finset E) (h : Ordered x y tag) :
    ∃ o, Front s o x tag := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := s.exists_min_image x hs
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, fun _ => Finset.singleton_nonempty _, ?_, ?_⟩
    · intro i hi b hb hba
      obtain rfl := Finset.mem_singleton.mp hi
      exact lt_of_le_of_ne (hmin b hb)
        (fun heq => hba (Finset.mem_singleton.mpr (h.injX heq).symm))
    · simp
  · exact ⟨∅, Finset.empty_subset _, fun hne => (hs hne).elim, by simp, by simp⟩

/-- No two consecutive interfaces between occupied ones are empty. -/
private def DenseOn (s : Finset E) (r : E → ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, r a + 2 < r b → ∃ c ∈ s, r a < r c ∧ r c ≤ r a + 2

/-- Restrict the row conditions to the contacts still under consideration. -/
private structure RowsOn (s : Finset E) (x y : E → ℕ) (tag : E → Bool)
    (r : E → ℕ) : Prop where
  monoX : ∀ a ∈ s, ∀ b ∈ s, x a < x b → xr r a ≤ xr r b
  monoY : ∀ a ∈ s, ∀ b ∈ s, y a < y b → yr r a ≤ yr r b
  same : ∀ a ∈ s, ∀ b ∈ s, r a = r b → tag a = tag b
  alt : ∀ a ∈ s, ∀ b ∈ s, r a + 1 = r b → tag a ≠ tag b
  dense : DenseOn s r

/-- Moving the first interface forward one row interchanges X and Y. -/
private theorem RowsOn.shift (h : RowsOn s x y tag r) :
    RowsOn s y x tag (fun e => r e + 1) := by
  have hx (a : E) : xr (fun e => r e + 1) a = yr r a + 1 := by
    dsimp [xr, yr]
    split <;> split <;> omega
  have hy (a : E) : yr (fun e => r e + 1) a = xr r a + 1 := by
    dsimp [xr, yr]
    split <;> split <;> omega
  constructor
  · intro a ha b hb hab
    rw [hx, hx]
    exact Nat.add_le_add_right (h.monoY a ha b hb hab) _
  · intro a ha b hb hab
    rw [hy, hy]
    exact Nat.add_le_add_right (h.monoX a ha b hb hab) _
  · intro a ha b hb he
    exact h.same a ha b hb (Nat.add_right_cancel he)
  · intro a ha b hb he
    exact h.alt a ha b hb (Nat.add_right_cancel he)
  · intro a ha b hb hlt
    dsimp only at hlt ⊢
    obtain ⟨c, hc, h₁, h₂⟩ := h.dense a ha b hb (by omega)
    exact ⟨c, hc, by omega, by omega⟩

private theorem opposite {a b c : Bool} (ha : c ≠ a) (hb : c ≠ b) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

section
variable [DecidableEq E]

/-- Add the first interface. Any remaining contact earlier in Y order
than a contact of this interface must also use row 1 on Y. -/
private theorem prepend (head : Front s o x tag) (tail : RowsOn (s \ o) x y tag r)
    (later : ∀ b ∈ s \ o, 1 ≤ r b)
    (early : (s \ o).Nonempty → ∃ b ∈ s \ o, r b ≤ 2)
    (overlap : ∀ a ∈ o, ∀ b ∈ s \ o, y b < y a → r b = 1)
    (different : ∀ a ∈ o, ∀ b ∈ s \ o, r b = 1 → tag a ≠ tag b) :
    ∃ R, RowsOn s x y tag R ∧ ∀ a ∈ s, R a = 0 ↔ a ∈ o := by
  let R := fun e => if e ∈ o then 0 else r e
  have zero (a : E) (ha : a ∈ o) : R a = 0 := if_pos ha
  have rest (a : E) (ha : a ∈ s \ o) : R a = r a :=
    if_neg (Finset.mem_sdiff.mp ha).2
  have parts (a : E) (ha : a ∈ s) : a ∈ o ∨ a ∈ s \ o := by
    by_cases h : a ∈ o
    · exact .inl h
    · exact .inr (Finset.mem_sdiff.mpr ⟨ha, h⟩)
  refine ⟨R, ?_, ?_⟩
  · constructor
    · intro a ha b hb hlt
      rcases parts a ha with h | h
      · simp [xr, zero a h]
      rcases parts b hb with h' | h'
      · exact (Nat.lt_asymm hlt (head.first b h' a ha (Finset.mem_sdiff.mp h).2)).elim
      · simpa only [xr, rest a h, rest b h'] using tail.monoX a h b h' hlt
    · intro a ha b hb hlt
      rcases parts a ha with h | h
      · have : 1 ≤ yr R b := by unfold yr; split <;> omega
        simpa [yr, zero a h] using this
      rcases parts b hb with h' | h'
      · simp [yr, rest a h, overlap b h' a h hlt, zero b h']
      · simpa only [yr, rest a h, rest b h'] using tail.monoY a h b h' hlt
    · intro a ha b hb he
      rcases parts a ha with h | h <;> rcases parts b hb with h' | h'
      · exact head.same a h b h'
      · rw [zero a h, rest b h'] at he
        have := later b h'
        omega
      · rw [rest a h, zero b h'] at he
        have := later a h
        omega
      · rw [rest a h, rest b h'] at he
        exact tail.same a h b h' he
    · intro a ha b hb he
      rcases parts b hb with h' | h'
      · rw [zero b h'] at he
        omega
      rcases parts a ha with h | h
      · rw [zero a h, rest b h'] at he
        exact different a h b h' he.symm
      · rw [rest a h, rest b h'] at he
        exact tail.alt a h b h' he
    · intro a ha b hb he
      rcases parts b hb with h' | h'
      · rw [zero b h'] at he
        omega
      rcases parts a ha with h | h
      · obtain ⟨c, hc, hc'⟩ := early ⟨b, h'⟩
        refine ⟨c, (Finset.mem_sdiff.mp hc).1, ?_⟩
        rw [zero a h, rest c hc]
        exact ⟨later c hc, hc'⟩
      · rw [rest a h, rest b h'] at he
        obtain ⟨c, hc, hc'⟩ := tail.dense a h b h' he
        refine ⟨c, (Finset.mem_sdiff.mp hc).1, ?_⟩
        rwa [rest a h, rest c hc]
  · intro a ha
    rcases parts a ha with h | h
    · exact iff_of_true (zero a h) h
    · have := later a h
      rw [rest a h]
      exact iff_of_false (by omega) (Finset.mem_sdiff.mp h).2

end

/-- Construct a layout with a prescribed monochromatic first prefix.
After a step, strict decrease of the remaining set justifies recursion. -/
private theorem build_rows (s : Finset E) (tag : E → Bool) :
    ∀ (x y : E → ℕ) (o : Finset E), Ordered x y tag → Front s o x tag →
      ∃ r, RowsOn s x y tag r ∧ ∀ a ∈ s, r a = 0 ↔ a ∈ o := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x y o h head
    by_cases hs : s.Nonempty
    · have ho := head.nonempty hs
      have hlt : s \ o ⊂ s := Finset.sdiff_ssubset head.sub ho
      obtain ⟨m, hm, last⟩ := o.exists_max_image y ho
      -- These are exactly the new contacts met before the last one from o.
      let q := (s \ o).filter (fun b => y b < y m)
      have crosses (b : E) (hb : b ∈ q) : tag m ≠ tag b := by
        obtain ⟨hsb, hyb⟩ := Finset.mem_filter.mp hb
        obtain ⟨hbs, hbo⟩ := Finset.mem_sdiff.mp hsb
        intro he
        exact Nat.lt_asymm hyb (h.mono m b he (head.first m hm b hbs hbo))
      have earlier (a : E) (ha : a ∈ o) (b : E) (hb : b ∈ s \ o)
          (hba : y b < y a) : b ∈ q :=
        Finset.mem_filter.mpr ⟨hb, hba.trans_le (last a ha)⟩
      by_cases hq : q.Nonempty
      · -- Continue the piece on Y. All new contacts have the opposite tag.
        have next : Front (s \ o) q y tag := by
          refine ⟨Finset.filter_subset _ _, fun _ => hq, ?_, ?_⟩
          · intro a ha b hb hbn
            have hya := (Finset.mem_filter.mp ha).2
            have hyb : ¬y b < y m := fun hbm => hbn (Finset.mem_filter.mpr ⟨hb, hbm⟩)
            exact hya.trans_le (le_of_not_gt hyb)
          · intro a ha b hb
            exact opposite (crosses a ha) (crosses b hb)
        obtain ⟨t, ht, hzero⟩ := ih _ hlt y x q (reverse_order h) next
        apply prepend head ht.shift
        · exact fun b _ => Nat.succ_pos (t b)
        · intro _
          obtain ⟨b, hb⟩ := hq
          have hbt := next.sub hb
          exact ⟨b, hbt, by simp [(hzero b hbt).mpr hb]⟩
        · intro a ha b hb hy
          exact congrArg Nat.succ ((hzero b hb).mpr (earlier a ha b hb hy))
        · intro a ha b hb he
          have htb : t b = 0 := Nat.succ.inj he
          rw [head.same a ha m hm]
          exact crosses b ((hzero b hb).mp htb)
      · -- The two prefixes are matched. Skip one interface and restart on X.
        obtain ⟨p, hp⟩ := start (s \ o) h
        obtain ⟨t, ht, hzero⟩ := ih _ hlt x y p h hp
        apply prepend head ht.shift.shift
        · exact fun b _ => Nat.succ_pos (t b + 1)
        · intro hne
          obtain ⟨b, hb⟩ := hp.nonempty hne
          have hbt := hp.sub hb
          exact ⟨b, hbt, by simp [(hzero b hbt).mpr hb]⟩
        · intro a ha b hb hy
          exact (hq ⟨b, earlier a ha b hb hy⟩).elim
        · intro a ha b hb he
          omega
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      refine ⟨fun _ => 0, ?_, by simp⟩
      constructor <;> simp [DenseOn]

variable [Fintype E]

/-- Every contact uses its interface row or the row immediately following
it on a given side. A jump larger than four on that side would therefore
put another occupied row strictly between the two contacts. -/
private theorem gap_bound (dense : DenseOn Finset.univ r)
    (p : E → ℕ) (hp : ∀ i, r i ≤ p i ∧ p i ≤ r i + 1)
    (inj : Function.Injective x) (mono : ∀ a b, x a < x b → p a ≤ p b)
    (a b : E) (_hab : x a < x b)
    (consecutive : ∀ c, x a < x c → x c < x b → False) :
    p b ≤ p a + 4 := by
  have strict (u v : E) (h : p u < p v) : x u < x v := by
    rcases lt_trichotomy (x u) (x v) with hlt | heq | hgt
    · exact hlt
    · exact (ne_of_lt h (congrArg p (inj heq))).elim
    · exact (not_le_of_gt h (mono v u hgt)).elim
  by_contra hgap
  have ha := hp a
  have hb := hp b
  have next (u : E) (hu : p u ≤ p a) :
      ∃ c, r u < r c ∧ r c ≤ r u + 2 := by
    have huu := hp u
    obtain ⟨c, _, hc⟩ := dense u (Finset.mem_univ _) b (Finset.mem_univ _) (by omega)
    exact ⟨c, hc⟩
  obtain ⟨c, hc₁, hc₂⟩ := next a le_rfl
  have hc := hp c
  by_cases hac : p a < p c
  · exact consecutive c (strict _ _ hac) (strict _ _ (by omega))
  obtain ⟨d, hd₁, hd₂⟩ := next c (le_of_not_gt hac)
  have hd := hp d
  exact consecutive d (strict _ _ (by omega)) (strict _ _ (by omega))

/-- Monotone rows with alternating interfaces and bounded jumps along
both public paths, including at boundaries of different pieces. -/
theorem Ordered.rows_dense (h : Ordered x y tag) :
    ∃ r, Rows x y tag r ∧
      (∀ a b, x a < x b → (∀ c, x a < x c → x c < x b → False) →
        xr r b ≤ xr r a + 4) ∧
      (∀ a b, y a < y b → (∀ c, y a < y c → y c < y b → False) →
        yr r b ≤ yr r a + 4) := by
  obtain ⟨o, ho⟩ := start Finset.univ h
  obtain ⟨r, hr, _⟩ := build_rows Finset.univ tag x y o h ho
  have rows : Rows x y tag r :=
    ⟨fun a b => hr.monoX a (Finset.mem_univ a) b (Finset.mem_univ b),
     fun a b => hr.monoY a (Finset.mem_univ a) b (Finset.mem_univ b),
     fun a b => hr.same a (Finset.mem_univ a) b (Finset.mem_univ b),
     fun a b => hr.alt a (Finset.mem_univ a) b (Finset.mem_univ b)⟩
  refine ⟨r, rows, gap_bound hr.dense (xr r) ?_ h.injX rows.monoX,
    gap_bound hr.dense (yr r) ?_ h.injY rows.monoY⟩
  · intro i
    unfold xr
    split <;> omega
  · intro i
    unfold yr
    split <;> omega

/-- The greedy assignment gives both order conditions and both tag conditions. -/
theorem Ordered.rows (h : Ordered x y tag) : ∃ r, Rows x y tag r := by
  obtain ⟨r, hr, _⟩ := h.rows_dense
  exact ⟨r, hr⟩

end BDR.Layout
