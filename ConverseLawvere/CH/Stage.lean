module

public import ConverseLawvere.CH.Tools

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere.CH

/-- The function `u ↦ u i` on the Hilbert cube. -/
def coord (i : ℕ) : C(Cube, I) := ⟨fun u ↦ u i, continuous_apply i⟩

/-- Data `((j, N), η, γ, g)` for a block to realize: `η` along the first `j` labels, `γ` along the
new label, and `g` on the blocks before `N`. -/
abbrev Request := (ℕ × ℕ) × (ℕ → Val) × Val × (ℕ → C(Cube, Val))

theorem exists_requests : ∃ r : ℕ → Request, ∀ (j N : ℕ) (η : ℕ → Val) (γ : Val)
    (g : ℕ → C(Cube, Val)) (ε : ℝ), 0 < ε → ∃ᶠ k in atTop,
    (r k).1 = (j, N) ∧ (∀ i < j, dist ((r k).2.1 i) (η i) < ε) ∧ dist (r k).2.2.1 γ < ε ∧
      ∀ m < N, dist ((r k).2.2.2 m) (g m) < ε := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Request
  refine ⟨fun n ↦ u n.unpair.1, fun j N η γ g ε hε ↦ ?_⟩
  have hopen : IsOpen {q : Request | q.1 = (j, N) ∧ (∀ i ∈ Finset.range j, dist (q.2.1 i) (η i) < ε)
      ∧ dist q.2.2.1 γ < ε ∧ ∀ m ∈ Finset.range N, dist (q.2.2.2 m) (g m) < ε} := by
    change IsOpen ({q : Request | q.1 = (j, N)} ∩
      ({q | ∀ i ∈ Finset.range j, dist (q.2.1 i) (η i) < ε} ∩
        ({q | dist q.2.2.1 γ < ε} ∩ {q | ∀ m ∈ Finset.range N, dist (q.2.2.2 m) (g m) < ε})))
    refine ((isOpen_discrete {(j, N)}).preimage continuous_fst).inter (IsOpen.inter ?_
      (IsOpen.inter (isOpen_lt (f := fun q : Request ↦ dist q.2.2.1 γ) (by fun_prop)
        continuous_const) ?_))
    · simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun i _ ↦
        isOpen_lt (f := fun q : Request ↦ dist (q.2.1 i) (η i)) (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun m _ ↦
        isOpen_lt (f := fun q : Request ↦ dist (q.2.2.2 m) (g m)) (by fun_prop) continuous_const
  obtain ⟨k, hk⟩ := hu.exists_mem_open hopen ⟨((j, N), η, γ, g), by simp [hε]⟩
  refine frequently_atTop.2 fun M ↦ ⟨Nat.pair k M, Nat.right_le_pair k M, ?_⟩
  simpa using hk

/-- The result of stage `k`: a block `b` that realizes the request `r`, a later block `n`, and the
point `(n, x)`, the next term of the new label. The functions `Q'` prescribe its column. -/
structure Stage (G : ℕ → ℕ → C(Cube, Val)) (L : Set Label) (E : ℕ → Finset Label) (ι : Label → ℕ)
    (p : C(Blocks, I)) (l : Label → I) (r : Request) (k lim : ℕ) (T : Finset Blocks)
    (Q Q' : ℕ → C(Cube, C(Cube, I))) (b n : ℕ) (x : Cube) : Prop where
  lim_le : lim ≤ b
  k_le : k ≤ b
  b_lt : b < n
  Q_eq : ∀ m < lim, Q' m = Q m
  Q_b : ∀ y u, Q' b y u = r.2.2.1.1
  Q_n : ∀ y u, Q' n y u = p (n, x)
  Q_label : ∀ a ∈ E k, ∀ i, lim ≤ (a.s i).1 → (a.s i).1 ≤ n →
    Q' (a.s i).1 (a.s i).2 = coord (ι a + 1)
  req_init : ∀ m < r.1.2, dist (G b m) (r.2.2.2 m) < 1 / (k + 1)
  req_label : ∀ a ∈ E r.1.1, ∀ i, (a.s i).1 ≠ b ∧
    (r.1.2 ≤ (a.s i).1 → (a.s i).1 < b →
      dist (G b (a.s i).1 (a.s i).2) (r.2.1 (ι a)) < 1 / (k + 1)) ∧
    (b < (a.s i).1 → ∀ y, dist (G (a.s i).1 b y).1 (a.p (b, y)) < 1 / (k + 1) ∧
      dist ((G (a.s i).1 b y).2 (a.s i).2) (r.2.1 (ι a)).1 < 1 / (k + 1))
  req_new : ∀ t ∈ T, r.1.2 ≤ t.1 → dist (G b t.1 t.2) r.2.2.1 < 1 / (k + 1)
  init : ∀ m ≤ b, ∀ y, dist (G n m y).1 (p (m, y)) < 1 / (k + 1) ∧
    ∀ u, dist ((G n m y).2 u) (Q' m y u) < 1 / (k + 1)
  label : ∀ a ∈ E k, ∀ i, (a.s i).1 ≠ n ∧
    (b < (a.s i).1 → (a.s i).1 < n → dist (G n (a.s i).1 (a.s i).2).1 (l a) < 1 / (k + 1) ∧
      ∀ u, dist ((G n (a.s i).1 (a.s i).2).2 u) (u (ι a + 1)) < 1 / (k + 1)) ∧
    (n < (a.s i).1 → ∀ y, dist (G (a.s i).1 n y).1 (a.p (n, y)) < 1 / (k + 1) ∧
      dist ((G (a.s i).1 n y).2 (a.s i).2) (l a) < 1 / (k + 1))
  x_zero : x 0 = p (n, x)
  x_label : ∀ a ∈ E k, x (ι a + 1) = a.p (n, x)
  notMem : ∀ a ∈ L, ∀ i, a.s i ≠ (n, x)

theorem finite_terms (F : Finset Label) (m : ℕ) : {y | ∃ a ∈ F, ∃ i, a.s i = (m, y)}.Finite := by
  classical
  refine ((F.biUnion fun a ↦ (Finset.range (m + 1)).image a.s).image Prod.snd).finite_toSet.subset ?_
  rintro y ⟨a, ha, i, hi⟩
  have : i ≤ (a.s i).1 := a.mono.le_apply
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  exact ⟨a.s i, ⟨a, ha, i, by rw [hi] at this; exact Nat.lt_succ_of_le this, rfl⟩, by rw [hi]⟩

variable {G : ℕ → ℕ → C(Cube, Val)} {L : Set Label} {E : ℕ → Finset Label} {ι : Label → ℕ}

theorem exists_stage (hG : Good G L) (hL : L.Countable) (hE : ∀ k a, a ∈ E k ↔ a ∈ L ∧ ι a < k)
    (hι : Set.InjOn ι L) (p : C(Blocks, I)) (l : Label → I) (r : Request) (k lim : ℕ)
    (T : Finset Blocks) (hT : ∀ t ∈ T, t.1 < lim ∧ ∀ a ∈ L, ∀ i, a.s i ≠ t)
    (Q : ℕ → C(Cube, C(Cube, I))) :
    ∃ Q' b n x, Stage G L E ι p l r k lim T Q Q' b n x := by
  classical
  have hδ : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hEL : ∀ j, ↑(E j) ⊆ L := fun j a ha ↦ ((hE j a).1 ha).1
  have hEm : ∀ {i j}, i ≤ j → E i ⊆ E j := fun hij a ha ↦
    (hE _ a).2 ⟨((hE _ a).1 ha).1, ((hE _ a).1 ha).2.trans_le hij⟩
  -- a function of the labels, read off at their terms
  have hchoose : ∀ j (f : Label → Val) (d₀ : Val), ∃ v : Blocks → Val,
      (∀ a ∈ E j, ∀ i, v (a.s i) = f a) ∧ ∀ d, (∀ a ∈ L, ∀ i, a.s i ≠ d) → v d = d₀ := by
    intro j f d₀
    refine ⟨fun d ↦ if h : ∃ a ∈ E j, ∃ i, a.s i = d then f h.choose else d₀, ?_, ?_⟩
    · intro a ha i
      have h : ∃ a' ∈ E j, ∃ i', a'.s i' = a.s i := ⟨a, ha, i, rfl⟩
      obtain ⟨i', hi'⟩ := h.choose_spec.2
      simp only [h, dite_true]
      rw [hG.disjoint _ (hEL j h.choose_spec.1) a (hEL j ha) i' i hi']
    · intro d hd
      refine dite_eq_right ?_
      rintro ⟨a, ha, i, hi⟩
      exact hd a (hEL j ha) i hi
  -- reserve the block `b`
  set J := max k r.1.1
  obtain ⟨v₁, hv₁, hv₁'⟩ := hchoose J (fun a ↦ r.2.1 (ι a)) r.2.2.1
  obtain ⟨g₁, hg₁⟩ := exists_eq_on_blocks (P := {d | (∃ a ∈ E J, ∃ i, a.s i = d) ∨ d ∈ T})
    (fun m ↦ ((finite_terms (E J) m).union
      (Set.Finite.subset (t := {y | (m, y) ∈ T}) (T.finite_toSet.image Prod.snd)
        fun y hy ↦ ⟨(m, y), hy, rfl⟩))) v₁
  obtain ⟨b, hb, hbR⟩ := ((hG.realizes (E J) (hEL J) (fun a ↦ r.2.1 (ι a))
    (fun m ↦ if m < r.1.2 then r.2.2.2 m else g₁ m) (max r.1.2 (max lim k)) _ hδ).and_eventually
      (eventually_ge_atTop (max r.1.2 (max lim k)))).exists
  have hblim : lim ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hbR)
  have hbk : k ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hbR)
  have hearly : ∀ d : Blocks, ((∃ a ∈ E J, ∃ i, a.s i = d) ∨ d ∈ T) → r.1.2 ≤ d.1 →
      d.1 < max r.1.2 (max lim k) → dist (G b d.1 d.2) (v₁ d) < 1 / (k + 1) := by
    intro d hd h1 h2
    have := hb.1 d.1 h2
    beta_reduce at this
    rw [ite_eq_right h1.not_gt] at this
    rw [← hg₁ d hd]
    exact (ContinuousMap.dist_apply_le_dist d.2).trans_lt this
  -- prescribe columns
  obtain ⟨v₂, hv₂, -⟩ := hchoose k (fun a ↦ (0, coord (ι a + 1))) 0
  obtain ⟨g₂, hg₂⟩ := exists_eq_on_blocks (P := {d | ∃ a ∈ E k, ∃ i, a.s i = d})
    (finite_terms (E k)) v₂
  let Q₁ : ℕ → C(Cube, C(Cube, I)) := fun m ↦ if m < lim then Q m else
    if m = b then .const _ (.const _ r.2.2.1.1) else (ContinuousMap.snd).comp (g₂ m)
  -- choose the block `n`
  obtain ⟨n, hn, hnb⟩ := ((hG.realizes (E k) (hEL k) (fun a ↦ (l a, coord (ι a + 1)))
    (fun m ↦ (p.comp (.prodMk (.const _ m) (.id _))).prodMk (Q₁ m)) (b + 1) _ hδ).and_eventually
      (eventually_ge_atTop (b + 1))).exists
  -- choose the point `x`
  obtain ⟨c, hc⟩ := exists_notMem_of_countable
    (S := ⋃ a ∈ L, Set.range fun i ↦ (a.s i).2 (k + 1))
    (hL.biUnion fun a _ ↦ Set.countable_range _)
  obtain ⟨x, hx⟩ := exists_coord_eq (k + 2) fun i ↦
    if i = 0 then p.comp (.prodMk (.const _ n) (.id _)) else if i = k + 1 then .const _ c else
      if h : ∃ a ∈ E k, ι a + 1 = i then h.choose.p.comp (.prodMk (.const _ n) (.id _)) else 0
  have hQ₁ : ∀ m, m ≤ b → Function.update Q₁ n (.const _ (.const _ (p (n, x)))) m = Q₁ m :=
    fun m hm ↦ Function.update_of_ne (by omega) _ _
  refine ⟨Function.update Q₁ n (.const _ (.const _ (p (n, x)))), b, n, x, hblim, hbk, hnb,
    fun m hm ↦ ?_, fun y u ↦ ?_, fun y u ↦ ?_, fun a ha i h1 h2 ↦ ?_, fun m hm ↦ ?_,
    fun a ha i ↦ ⟨?_, fun h1 h2 ↦ ?_, fun h1 y ↦ ?_⟩, fun t ht h1 ↦ ?_, fun m hm y ↦ ?_,
    fun a ha i ↦ ⟨?_, fun h1 h2 ↦ ?_, fun h1 y ↦ ?_⟩, ?_, fun a ha ↦ ?_, fun a ha i hi ↦ ?_⟩
  · rw [hQ₁ m (by omega)]
    simp [Q₁, hm]
  · rw [hQ₁ b le_rfl]
    simp [Q₁, hblim.not_gt]
  · simp
  · have hne : (a.s i).1 ≠ n := (hn.2 a ha i).1
    have hne' : (a.s i).1 ≠ b := (hb.2 a (hEm (le_max_left _ _) ha) i).1
    rw [Function.update_of_ne hne]
    simp only [Q₁, h1.not_gt, hne', ite_false]
    have := hg₂ (a.s i) ⟨a, ha, i, rfl⟩
    rw [hv₂ a ha i] at this
    exact congrArg Prod.snd this
  · have := hb.1 m (hm.trans_le (le_max_left _ _))
    beta_reduce at this
    rwa [ite_eq_left hm] at this
  · exact (hb.2 a (hEm (le_max_right _ _) ha) i).1
  · have ha' := hEm (le_max_right k _) ha
    rcases lt_or_ge (a.s i).1 (max r.1.2 (max lim k)) with h | h
    · have := hearly (a.s i) (Or.inl ⟨a, ha', i, rfl⟩) h1 h
      rwa [hv₁ a ha' i] at this
    · exact (hb.2 a ha' i).2.1 h h2
  · exact (hb.2 a (hEm (le_max_right _ _) ha) i).2.2 h1 y
  · have h2 : t.1 < max r.1.2 (max lim k) :=
      (hT t ht).1.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    have := hearly t (Or.inr ht) h1 h2
    rwa [hv₁' t (hT t ht).2] at this
  · have h := (ContinuousMap.dist_apply_le_dist y).trans_lt (hn.1 m (by omega))
    rw [Prod.dist_eq, max_lt_iff] at h
    refine ⟨h.1, fun u ↦ ?_⟩
    rw [hQ₁ m hm]
    exact (ContinuousMap.dist_apply_le_dist u).trans_lt h.2
  · exact (hn.2 a ha i).1
  · have h := (hn.2 a ha i).2.1 h1 h2
    rw [Prod.dist_eq, max_lt_iff] at h
    exact ⟨h.1, fun u ↦ (ContinuousMap.dist_apply_le_dist u).trans_lt h.2⟩
  · exact (hn.2 a ha i).2.2 h1 y
  · simpa using hx 0 (by omega)
  · have h1 := ((hE k a).1 ha).2
    have h : ∃ a' ∈ E k, ι a' + 1 = ι a + 1 := ⟨a, ha, rfl⟩
    have h2 : h.choose = a := hι (hEL k h.choose_spec.1) (hEL k ha) (by simpa using h.choose_spec.2)
    have h3 := hx (ι a + 1) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left h, h2] at h3
    exact h3
  · have h1 := hx (k + 1) (by omega)
    rw [ite_eq_right (by omega), ite_eq_left rfl] at h1
    refine hc (Set.mem_biUnion ha ⟨i, ?_⟩)
    simp only [hi]
    exact h1

theorem exists_stages (hG : Good G L) (hL : L.Countable) (hE : ∀ k a, a ∈ E k ↔ a ∈ L ∧ ι a < k)
    (hι : Set.InjOn ι L) (p : C(Blocks, I)) (l : Label → I) (r : ℕ → Request) :
    ∃ (lim : ℕ → ℕ) (T : ℕ → Finset Blocks) (Q : ℕ → ℕ → C(Cube, C(Cube, I))) (b n : ℕ → ℕ)
      (x : ℕ → Cube), (∀ k, Stage G L E ι p l (r k) k (lim k) (T k) (Q k) (Q (k + 1)) (b k) (n k) (x k))
      ∧ (∀ k, lim (k + 1) = n k + 1) ∧ ∀ k, (n k, x k) ∈ T (k + 1) ∧ T k ⊆ T (k + 1) := by
  classical
  let State := {s : ℕ × Finset Blocks × (ℕ → C(Cube, C(Cube, I))) //
    ∀ t ∈ s.2.1, t.1 < s.1 ∧ ∀ a ∈ L, ∀ i, a.s i ≠ t}
  choose Q' b n x h using fun (k : ℕ) (s : State) ↦
    exists_stage hG hL hE hι p l (r k) k s.1.1 s.1.2.1 s.2 s.1.2.2
  let next : ℕ → State → State := fun k s ↦
    ⟨(n k s + 1, insert (n k s, x k s) s.1.2.1, Q' k s), by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨Nat.lt_succ_self _, (h k s).notMem⟩
      · have h1 := (h k s).lim_le
        have h2 := (h k s).b_lt
        exact ⟨((s.2 t ht).1).trans (by simp only; omega), (s.2 t ht).2⟩⟩
  let S : ℕ → State := fun k ↦ Nat.rec ⟨(0, ∅, fun _ ↦ 0), by simp⟩ next k
  exact ⟨fun k ↦ (S k).1.1, fun k ↦ (S k).1.2.1, fun k ↦ (S k).1.2.2, fun k ↦ b k (S k),
    fun k ↦ n k (S k), fun k ↦ x k (S k), fun k ↦ h k (S k), fun k ↦ rfl,
    fun k ↦ ⟨Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩⟩

end Lawvere.CH
