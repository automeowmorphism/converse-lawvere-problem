module

public import ConverseLawvere.CH.Stage

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere.CH

variable {G : ℕ → ℕ → C(Cube, Val)} {L : Set Label}

/-- A countable good set can be enlarged by a label for any function that converges along the
labels in it. -/
theorem Good.exists_insert (hG : Good G L) (hL : L.Countable) (p : C(Blocks, I))
    (hp : ∀ a ∈ L, ∃ c, Tendsto (fun i ↦ p (a.s i)) atTop (𝓝 c)) :
    ∃ B : Label, B.p = p ∧ Good G (insert B L) := by
  classical
  obtain ⟨ι, hι⟩ := Set.countable_iff_exists_injOn.1 hL
  choose! l hl using hp
  have hfin : ∀ k, {a | a ∈ L ∧ ι a < k}.Finite := fun k ↦
    Set.Finite.of_finite_image ((Set.finite_lt_nat k).subset (by rintro _ ⟨a, ha, rfl⟩; exact ha.2))
      (hι.mono fun a ha ↦ ha.1)
  let E : ℕ → Finset Label := fun k ↦ (hfin k).toFinset
  have hE : ∀ k a, a ∈ E k ↔ a ∈ L ∧ ι a < k := fun k a ↦ by simp [E]
  obtain ⟨r, hr⟩ := exists_requests
  obtain ⟨lim, T, Q, b, n, x, hS, hlim, hT⟩ := exists_stages hG hL hE hι p l r
  -- the order of the blocks
  have hnlim : ∀ k, n k < lim (k + 1) := fun k ↦ by rw [hlim]; omega
  have hlimm : Monotone lim := monotone_nat_of_le_succ fun k ↦
    (hS k).lim_le.trans ((hS k).b_lt.le.trans (hnlim k).le)
  have hnm : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
    (hnlim k).trans_le ((hS (k + 1)).lim_le.trans (hS (k + 1)).b_lt.le)
  have hnb : ∀ {k k'}, k < k' → n k < b k' := fun {k k'} h ↦
    (hnlim k).trans_le ((hlimm h).trans (hS k').lim_le)
  have hbn : ∀ {k k'}, k ≤ k' → b k < n k' := fun {k k'} h ↦
    (hS k).b_lt.trans_le (hnm.monotone h)
  have hbm : Monotone b := monotone_nat_of_le_succ fun k ↦ ((hS k).b_lt.trans (hnb k.lt_succ_self)).le
  have hblim : ∀ k, b k < lim (k + 1) := fun k ↦ (hS k).b_lt.trans (hnlim k)
  -- the prescribed columns do not change later
  have hQ : ∀ {k k'}, k ≤ k' → ∀ m < lim k, Q k' m = Q k m := by
    intro k k' h m hm
    induction k', h using Nat.le_induction with
    | base => rfl
    | succ k' h ih => rw [(hS k').Q_eq m (hm.trans_le (hlimm h)), ih]
  have hQb : ∀ {k k'}, k ≤ k' → ∀ y u, Q (k' + 1) (b k) y u = (r k).2.2.1.1 := fun {k k'} h y u ↦ by
    rw [hQ (Nat.succ_le_succ h) _ (hblim k), (hS k).Q_b]
  have hQn : ∀ {k k'}, k ≤ k' → ∀ y u, Q (k' + 1) (n k) y u = p (n k, x k) := fun {k k'} h y u ↦ by
    rw [hQ (Nat.succ_le_succ h) _ (hnlim k), (hS k).Q_n]
  have hQa : ∀ a ∈ L, ∀ i, lim (ι a + 1) ≤ (a.s i).1 → ∀ k, (a.s i).1 < lim k →
      Q k (a.s i).1 (a.s i).2 = coord (ι a + 1) := by
    intro a ha i h1 k h2
    induction k with
    | zero => exact absurd (h1.trans_lt h2) (hlimm (Nat.zero_le _)).not_gt
    | succ k ih =>
      rcases lt_or_ge (a.s i).1 (lim k) with h | h
      · rw [(hS k).Q_eq _ h, ih h]
      · have hk : ι a < k + 1 := by
          by_contra! hk
          exact absurd (h1.trans_lt h2) (hlimm (by omega)).not_gt
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · refine (hS k).Q_label a ((hE k a).2 ⟨ha, hk⟩) i h ?_
          rw [hlim] at h2
          omega
        · rw [hk] at h1
          exact absurd h1 h2.not_ge
  have hTm : ∀ {k k'}, k < k' → (n k, x k) ∈ T k' := by
    intro k k' h
    induction k', h using Nat.le_induction with
    | base => exact (hT k).1
    | succ k' _ ih => exact (hT k').2 ih
  have hδm : ∀ {k k' : ℕ}, k ≤ k' → (1 : ℝ) / (k' + 1) ≤ 1 / (k + 1) := fun h ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have hδ : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (1 : ℝ) / (k + 1) < ε := fun ε hε ↦
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  -- the new label
  obtain ⟨x', -, φ, hφ, hx⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ ↦ Set.mem_univ _
  let B : Label := ⟨fun j ↦ (n (φ j), x (φ j)), hnm.comp hφ, p⟩
  have hxi : ∀ i, Tendsto (fun j ↦ x (φ j) i) atTop (𝓝 (x' i)) := fun i ↦
    ((continuous_apply i).tendsto x').comp hx
  have hφt := hφ.tendsto_atTop
  have hBL : ∀ a ∈ L, ∀ i j, a.s i ≠ B.s j := fun a ha i j ↦ (hS (φ j)).notMem a ha i
  -- the pairs with an old label
  have hpair₁ : ∀ a ∈ L, ∀ k, ι a < k → ∀ i, lim (ι a + 1) ≤ (a.s i).1 →
      dist (pairing G (a.s i) (n k, x k)) (x k (ι a + 1)) < 1 / (k + 1) := by
    intro a ha k hk i hi
    have haE := (hE k a).2 ⟨ha, hk⟩
    obtain ⟨h1, h2, h3⟩ := (hS k).label a haE i
    rcases lt_or_gt_of_ne h1 with h | h
    · simp only [pairing, h1, h.not_gt, ite_false]
      rcases le_or_gt (a.s i).1 (b k) with h' | h'
      · have := ((hS k).init _ h' (a.s i).2).2 (x k)
        rwa [hQa a ha i hi (k + 1) (h'.trans_lt (hblim k))] at this
      · exact (h2 h' h).2 (x k)
    · simp only [pairing, h1, h, ite_false, ite_true]
      rw [(hS k).x_label a haE]
      exact (h3 h (x k)).1
  have hpair₂ : ∀ a ∈ L, ∀ k, ι a < k → ∀ i,
      dist (pairing G (n k, x k) (a.s i)) (l a) < 1 / (k + 1) ∨
        dist (pairing G (n k, x k) (a.s i)) (p (a.s i)) < 1 / (k + 1) := by
    intro a ha k hk i
    obtain ⟨h1, h2, h3⟩ := (hS k).label a ((hE k a).2 ⟨ha, hk⟩) i
    rcases lt_or_gt_of_ne h1 with h | h
    · simp only [pairing, h1.symm, h, ite_false, ite_true]
      rcases le_or_gt (a.s i).1 (b k) with h' | h'
      · exact Or.inr ((hS k).init _ h' (a.s i).2).1
      · exact Or.inl (h2 h' h).1
    · simp only [pairing, h1.symm, h.not_gt, ite_false]
      exact Or.inl (h3 h (x k)).2
  -- the new label with itself
  have hself : ∀ k k', dist (pairing G (n k, x k) (n k', x k')) (x (min k k') 0) ≤
      1 / ((max k k' : ℕ) + 1) := by
    intro k k'
    rcases lt_trichotomy k k' with h | rfl | h
    · have h1 := hnm h
      simp only [pairing, h1.ne, h1.not_gt, ite_false, min_eq_left h.le, max_eq_right h.le]
      have := ((hS k').init (n k) (hnb h).le (x k)).2 (x k')
      rw [hQn h.le, ← (hS k).x_zero] at this
      exact this.le
    · simp only [pairing, ite_true, min_self, dist_self]
      positivity
    · have h1 := hnm h
      simp only [pairing, h1.ne', h1, ite_false, ite_true, min_eq_right h.le, max_eq_left h.le]
      have := ((hS k).init (n k') (hnb h).le (x k')).1
      rw [← (hS k').x_zero] at this
      exact this.le
  refine ⟨B, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a (rfl | ha) a' (rfl | ha') i j h
    · rfl
    · exact absurd h.symm (hBL a' ha' j i)
    · exact absurd h (hBL a ha i j)
    · exact hG.disjoint a ha a' ha' i j h
  · intro F hF γ g N ε hε
    obtain ⟨J, hJ⟩ : ∃ J, ∀ a ∈ F, a ∈ L → a ∈ E J := by
      refine ⟨F.sup ι + 1, fun a ha haL ↦ (hE _ a).2 ⟨haL, ?_⟩⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := ι) ha)
    let η : ℕ → Val := fun i ↦ if h : ∃ a ∈ L, ι a = i then γ h.choose else 0
    have hη : ∀ a ∈ L, η (ι a) = γ a := by
      intro a ha
      have h : ∃ a' ∈ L, ι a' = ι a := ⟨a, ha, rfl⟩
      simp only [η, h, dite_true]
      rw [hι h.choose_spec.1 ha h.choose_spec.2]
    refine frequently_atTop.2 fun M ↦ ?_
    obtain ⟨k, ⟨hk1, hk2, hk3, hk4⟩, hkδ, hkM⟩ := ((hr J N η (γ B) g (ε / 2) (half_pos hε)).and_eventually
      ((hδ (ε / 2) (half_pos hε)).and (eventually_ge_atTop M))).exists
    have hkJ : (r k).1.1 = J := by rw [hk1]
    have hkN : (r k).1.2 = N := by rw [hk1]
    have tri : ∀ {X : Type} [PseudoMetricSpace X] (u v w : X), dist u v < 1 / ((k : ℝ) + 1) →
        dist v w < ε / 2 → dist u w < ε := fun u v w h1 h2 ↦
      (dist_triangle u v w).trans_lt (by linarith)
    refine ⟨b k, hkM.trans (hS k).k_le, fun m hm ↦ ?_, fun a ha i ↦ ?_⟩
    · exact tri _ _ _ ((hS k).req_init m (hkN ▸ hm)) (hk4 m hm)
    · rcases hF ha with rfl | haL
      · refine ⟨?_, fun h1 h2 ↦ ?_, fun h1 y ↦ ?_⟩
        · rcases lt_or_ge (φ i) k with h | h
          · exact (hnb h).ne
          · exact (hbn h).ne'
        · have h : φ i < k := by
            by_contra! h
            exact absurd h2 (hbn h).not_gt
          exact tri _ _ _ ((hS k).req_new _ (hTm h) (hkN ▸ h1)) hk3
        · have h : k ≤ φ i := by
            by_contra! h
            exact absurd h1 (hnb h).not_gt
          have h3 := (hS (φ i)).init (b k) (hbm h) y
          refine ⟨(h3.1.trans_le (hδm h)).trans (by linarith), ?_⟩
          have h4 := h3.2 (x (φ i))
          rw [hQb h] at h4
          exact tri _ _ _ (h4.trans_le (hδm h)) ((le_max_left _ _).trans_lt hk3)
      · have haE := hJ a ha haL
        obtain ⟨h1, h2, h3⟩ := (hS k).req_label a (hkJ ▸ haE) i
        have h4 := hk2 (ι a) ((hE J a).1 haE).2
        rw [hη a haL] at h4
        refine ⟨h1, fun h5 h6 ↦ tri _ _ _ (h2 (hkN ▸ h5) h6) h4, fun h5 y ↦ ?_⟩
        exact ⟨(h3 h5 y).1.trans (by linarith),
          tri _ _ _ (h3 h5 y).2 ((le_max_left _ _).trans_lt h4)⟩
  · rintro a (rfl | ha) m
    · refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
      filter_upwards [hφt.eventually (hδ ε hε), hφt.eventually_ge_atTop m] with j h1 h2 y
      rw [dist_comm]
      exact ((hS (φ j)).init m (h2.trans (hS (φ j)).k_le) y).1.trans h1
    · exact hG.row a ha m
  · rintro a (rfl | ha) m
    · have hm : m < lim (m + 1) := (hS m).k_le.trans_lt (hblim m)
      let R : C(Cube, C(Cube, I)) :=
        ((ContinuousMap.uncurry (Q (m + 1) m)).comp ContinuousMap.prodSwap).curry
      refine ⟨R x', Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_⟩
      have h0 := Metric.tendsto_nhds.1 ((R.continuous.tendsto x').comp hx) (ε / 2) (half_pos hε)
      filter_upwards [hφt.eventually (hδ (ε / 2) (half_pos hε)), hφt.eventually_ge_atTop m, h0]
        with j h1 h2 h3 y
      have h4 := ((hS (φ j)).init m (h2.trans (hS (φ j)).k_le) y).2 (x (φ j))
      rw [hQ (Nat.succ_le_succ h2) m hm] at h4
      have h5 : dist (R (x (φ j)) y) (R x' y) < ε / 2 :=
        (ContinuousMap.dist_apply_le_dist y).trans_lt h3
      rw [dist_comm]
      refine (dist_triangle _ (R (x (φ j)) y) _).trans_lt ?_
      have h6 : R (x (φ j)) y = Q (m + 1) m y (x (φ j)) := rfl
      rw [h6] at h5 ⊢
      change dist _ _ + _ < _
      linarith
    · exact hG.col a ha m
  · rintro a (rfl | ha) a' (rfl | ha')
    · refine ⟨x' 0, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
      have h1 := (hφt.eventually (hδ (ε / 2) (half_pos hε))).and
        (Metric.tendsto_nhds.1 (hxi 0) (ε / 2) (half_pos hε))
      filter_upwards [h1.prod_mk h1] with ⟨i, j⟩ ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
      refine (dist_triangle _ (x (min (φ i) (φ j)) 0) _).trans_lt ?_
      have h3 := hself (φ i) (φ j)
      have h4 := h3.trans (hδm (le_max_left _ _))
      have h5 : dist (x (min (φ i) (φ j)) 0) (x' 0) < ε / 2 := by
        rcases min_choice (φ i) (φ j) with h | h <;> rw [h] <;> assumption
      change dist (pairing G (n (φ i), x (φ i)) (n (φ j), x (φ j))) _ + _ < _
      linarith
    · refine ⟨l a', Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
      have h1 := (hφt.eventually (hδ (ε / 2) (half_pos hε))).and (hφt.eventually_gt_atTop (ι a'))
      have h2 := Metric.tendsto_nhds.1 (hl a' ha') (ε / 2) (half_pos hε)
      filter_upwards [h1.prod_mk h2] with ⟨i, j⟩ ⟨⟨hi1, hi2⟩, hj⟩
      change dist (pairing G (n (φ i), x (φ i)) (a'.s j)) _ < _
      rcases hpair₂ a' ha' (φ i) hi2 j with h | h
      · linarith
      · refine (dist_triangle _ (p (a'.s j)) _).trans_lt ?_
        have hj' : dist (p (a'.s j)) (l a') < ε / 2 := hj
        linarith
    · refine ⟨x' (ι a + 1), Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
      have h1 := ((hφt.eventually (hδ (ε / 2) (half_pos hε))).and
        (hφt.eventually_gt_atTop (ι a))).and
          (Metric.tendsto_nhds.1 (hxi (ι a + 1)) (ε / 2) (half_pos hε))
      have h2 : ∀ᶠ i in atTop, lim (ι a + 1) ≤ (a.s i).1 :=
        a.mono.tendsto_atTop.eventually_ge_atTop _
      filter_upwards [h2.prod_mk h1] with ⟨i, j⟩ ⟨hi, ⟨hj1, hj2⟩, hj3⟩
      change dist (pairing G (a.s i) (n (φ j), x (φ j))) _ < _
      refine (dist_triangle _ (x (φ j) (ι a + 1)) _).trans_lt ?_
      have h3 := hpair₁ a ha (φ j) hj2 i hi
      have hj3' : dist (x (φ j) (ι a + 1)) (x' (ι a + 1)) < ε / 2 := hj3
      linarith
    · exact hG.pair a ha a' ha'

end Lawvere.CH
