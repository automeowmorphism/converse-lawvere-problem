module

public import ConverseLawvere.CH.Defs

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere.CH

/-- The blocks, an isolated copy of every term of every label, and a limit point for every label. -/
inductive Pt (L : Set Label)
  | block (d : Blocks)
  | term (a : L) (i : ℕ)
  | lim (a : L)

namespace Pt

variable {L : Set Label}

/-- The copies of the terms at `d` lie in every neighbourhood of `d`, and the copies of the terms
of a label converge to its limit point. -/
instance : TopologicalSpace (Pt L) where
  IsOpen U := IsOpen (block ⁻¹' U) ∧ (∀ (a : L) (i : ℕ), block (a.1.s i) ∈ U → term a i ∈ U) ∧
    ∀ a : L, lim a ∈ U → ∀ᶠ i in atTop, term a i ∈ U
  isOpen_univ := by simp
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun a i h ↦ ⟨hU.2.1 _ _ h.1, hV.2.1 _ _ h.2⟩,
    fun a h ↦ (hU.2.2 a h.1).and (hV.2.2 a h.2)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · rintro a i ⟨U, hU, h⟩
      exact ⟨U, hU, (hS U hU).2.1 a i h⟩
    · rintro a ⟨U, hU, h⟩
      exact ((hS U hU).2.2 a h).mono fun i hi ↦ ⟨U, hU, hi⟩

theorem continuous_block : Continuous (block : Blocks → Pt L) := ⟨fun _ hU ↦ hU.1⟩

theorem tendsto_term (a : L) : Tendsto (term a) atTop (𝓝 (lim a)) := by
  refine tendsto_nhds.2 fun U hU h ↦ ?_
  exact hU.2.2 a h

theorem term_specializes (a : L) (i : ℕ) : term a i ⤳ block (a.1.s i) :=
  specializes_iff_forall_open.2 fun _ hU h ↦ hU.2.1 a i h

/-- Near a point of the space, the blocks are seen through this filter. -/
def trace : Pt L → Filter Blocks
  | block d => 𝓝 d
  | term a i => pure (a.1.s i)
  | lim a => map a.1.s atTop

instance (x : Pt L) : (trace x).NeBot := by
  cases x <;> simp only [trace] <;> infer_instance

theorem mem_nhds_block {d : Blocks} {V : Set Blocks} (hV : V ∈ 𝓝 d) :
    block '' V ∪ {y | ∃ (a : L) (i : ℕ), y = term a i ∧ a.1.s i ∈ V} ∈ 𝓝 (block d : Pt L) := by
  obtain ⟨V', hVV, hV', hd⟩ := mem_nhds_iff.1 hV
  refine mem_nhds_iff.2 ⟨block '' V' ∪ {y | ∃ (a : L) (i : ℕ), y = term a i ∧ a.1.s i ∈ V'},
    ?_, ⟨?_, ?_, ?_⟩, Or.inl ⟨d, hd, rfl⟩⟩
  · rintro _ (⟨e, he, rfl⟩ | ⟨a, i, rfl, h⟩)
    · exact Or.inl ⟨e, hVV he, rfl⟩
    · exact Or.inr ⟨a, i, rfl, hVV h⟩
  · convert hV'
    ext e
    simp
  · intro a i h
    exact Or.inr ⟨a, i, rfl, by simpa using h⟩
  · intro a h
    simp at h

theorem isOpen_term (a : L) (i : ℕ) : IsOpen ({term a i} : Set (Pt L)) := by
  refine ⟨?_, by simp, by simp⟩
  convert isOpen_empty
  ext e
  simp

theorem eventually_mem_trace (x : Pt L) {A : Set Blocks} (hA : A ∈ trace x) :
    ∀ᶠ y in 𝓝 x, A ∈ trace y := by
  cases x with
  | block d =>
    filter_upwards [mem_nhds_block (interior_mem_nhds.2 hA)] with y hy
    rcases hy with ⟨e, he, rfl⟩ | ⟨a, i, rfl, h⟩
    · exact mem_interior_iff_mem_nhds.1 he
    · exact mem_pure.2 (interior_subset h)
  | term a i =>
    filter_upwards [(isOpen_term a i).mem_nhds rfl] with y hy
    rwa [Set.mem_singleton_iff.1 hy]
  | lim a =>
    refine mem_nhds_iff.2 ⟨{lim a} ∪ {y | ∃ i, y = term a i ∧ a.1.s i ∈ A}, ?_, ?_, Or.inl rfl⟩
    · rintro _ (rfl | ⟨i, rfl, h⟩)
      · exact hA
      · exact h
    · refine ⟨?_, ?_, ?_⟩
      · convert isOpen_empty
        ext e
        simp
      · simp
      · intro b h
        obtain rfl : b = a := by simpa using h
        filter_upwards [hA] with i hi
        exact Or.inr ⟨i, rfl, hi⟩

theorem isCompact_of_dense_core {X : Type*} [TopologicalSpace X] {K s : Set X} (hK : IsCompact K)
    (hKs : K ⊆ s) (h : ∀ U, IsOpen U → K ⊆ U → s ⊆ U) : IsCompact s := by
  refine isCompact_of_finite_subcover fun U hU hs ↦ ?_
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU (hKs.trans hs)
  exact ⟨t, h _ (isOpen_biUnion fun i _ ↦ hU i) ht⟩

instance : LocallyCompactSpace (Pt L) := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨U, hUn, hU, hx⟩ := mem_nhds_iff.1 hn
  cases x with
  | block d =>
    obtain ⟨V, hV, hVU, hVc⟩ := LocallyCompactSpace.local_compact_nhds d _ (hU.1.mem_nhds hx)
    refine ⟨_, mem_nhds_block hV, ?_, ?_⟩
    · rintro _ (⟨e, he, rfl⟩ | ⟨a, i, rfl, h⟩)
      · exact hUn (hVU he)
      · exact hUn (hU.2.1 a i (hVU h))
    · refine isCompact_of_dense_core (hVc.image continuous_block) Set.subset_union_left ?_
      rintro W hW hK _ (h | ⟨a, i, rfl, h⟩)
      · exact hK h
      · exact hW.2.1 a i (hK ⟨_, h, rfl⟩)
  | term a i =>
    exact ⟨{term a i}, (isOpen_term a i).mem_nhds rfl, by simpa using hUn hx, isCompact_singleton⟩
  | lim a =>
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hU.2.2 a hx)
    refine ⟨insert (lim a) (Set.range fun i ↦ term a (i + N)), ?_, ?_,
      ((tendsto_term a).comp (tendsto_add_atTop_nat N)).isCompact_insert_range⟩
    · refine IsOpen.mem_nhds ⟨?_, by simp, fun b hb ↦ ?_⟩ (Set.mem_insert _ _)
      · convert isOpen_empty
        ext e
        simp
      · obtain rfl : b = a := by simpa using hb
        filter_upwards [eventually_ge_atTop N] with i hi
        exact Or.inr ⟨i - N, by simp [Nat.sub_add_cancel hi]⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact hUn hx
      · exact hUn (hN _ (by omega))

/-- A continuous function is determined by its values on the blocks. -/
theorem ext_of_block {f g : C(Pt L, I)} (h : ∀ d, f (block d) = g (block d)) : f = g := by
  have hterm : ∀ (f : C(Pt L, I)) a i, f (term a i) = f (block (a.1.s i)) := fun f a i ↦
    ((term_specializes a i).map f.continuous).eq
  ext1 x
  cases x with
  | block d => exact h d
  | term a i => rw [hterm, hterm, h]
  | lim a =>
    refine tendsto_nhds_unique ((f.continuous.tendsto _).comp (tendsto_term a)) ?_
    refine ((g.continuous.tendsto _).comp (tendsto_term a)).congr fun i ↦ ?_
    simp [hterm, h]

end Pt

theorem continuous_pairing (G : ℕ → ℕ → C(Cube, Val)) :
    Continuous fun q : Blocks × Blocks ↦ pairing G q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨⟨n, x⟩, ⟨m, y⟩⟩ ↦ ?_
  have hn : ∀ᶠ q : Blocks × Blocks in 𝓝 ((n, x), (m, y)), q.1.1 = n ∧ q.2.1 = m := by
    refine (IsOpen.mem_nhds (s := {q : Blocks × Blocks | q.1.1 = n ∧ q.2.1 = m}) ?_ ⟨rfl, rfl⟩)
    exact ((isOpen_discrete {n}).preimage (by fun_prop)).inter
      ((isOpen_discrete {m}).preimage (by fun_prop))
  rcases lt_trichotomy n m with h | h | h
  · refine ContinuousAt.congr (f := fun q : Blocks × Blocks ↦ (G m n q.1.2).2 q.2.2) ?_ ?_
    · fun_prop
    · filter_upwards [hn] with q hq
      simp [pairing, hq.1, hq.2, h.ne, h.not_gt]
  · refine ContinuousAt.congr (f := fun q : Blocks × Blocks ↦ q.1.2 0) (by fun_prop) ?_
    filter_upwards [hn] with q hq
    simp [pairing, hq.1, hq.2, h]
  · refine ContinuousAt.congr (f := fun q : Blocks × Blocks ↦ (G n m q.2.2).1) (by fun_prop) ?_
    filter_upwards [hn] with q hq
    simp [pairing, hq.1, hq.2, h.ne', h]

section

variable {G : ℕ → ℕ → C(Cube, Val)} {L : Set Label} (hL : Good G L)
include hL

omit hL in
theorem tendsto_of_uniform {F : ℕ → Cube → I} {f : Cube → I} (hf : Continuous f)
    (h : TendstoUniformly F f atTop) (y : Cube) :
    Tendsto (fun q : ℕ × Cube ↦ F q.1 q.2) (atTop ×ˢ 𝓝 y) (𝓝 (f y)) :=
  tendsto_comp_of_locally_uniform_limit (F := fun q : ℕ × Cube ↦ F q.1) hf.continuousAt
    tendsto_snd fun u hu ↦ ⟨Set.univ, univ_mem,
      (tendsto_fst.eventually (h u hu)).mono fun _ hq z _ ↦ hq z⟩

theorem Good.tendsto_lim_block (a : L) (e : Blocks) :
    Tendsto (fun q : Blocks × Blocks ↦ pairing G q.1 q.2) (map a.1.s atTop ×ˢ 𝓝 e)
      (𝓝 (a.1.p e)) := by
  obtain ⟨m, y⟩ := e
  have h1 := tendsto_of_uniform (by fun_prop) (hL.row a a.2 m) y
  rw [← map_id (f := 𝓝 (m, y)), prod_map_map_eq, tendsto_map'_iff, nhds_prod_eq,
    nhds_discrete ℕ]
  have h2 : Tendsto (fun q : ℕ × ℕ × Cube ↦ (q.1, q.2.2)) (atTop ×ˢ (pure m ×ˢ 𝓝 y))
      (atTop ×ˢ 𝓝 y) := tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
  refine (h1.comp h2).congr' ?_
  have h3 : ∀ᶠ i in atTop, m < (a.1.s i).1 := a.1.mono.tendsto_atTop.eventually_gt_atTop m
  have h4 : ∀ᶠ z : ℕ × Cube in pure m ×ˢ 𝓝 y, z.1 = m :=
    tendsto_fst.eventually (p := (· = m)) (by simp)
  filter_upwards [h3.prod_mk h4] with q hq
  simp [pairing, hq.2, hq.1.ne', hq.1]

theorem Good.exists_tendsto_block_lim (a : L) (e : Blocks) :
    ∃ c, Tendsto (fun q : Blocks × Blocks ↦ pairing G q.1 q.2) (𝓝 e ×ˢ map a.1.s atTop)
      (𝓝 c) := by
  obtain ⟨m, y⟩ := e
  obtain ⟨p, hp⟩ := hL.col a a.2 m
  refine ⟨p y, ?_⟩
  have h1 := tendsto_of_uniform p.continuous hp y
  rw [← map_id (f := 𝓝 (m, y)), prod_map_map_eq, tendsto_map'_iff, nhds_prod_eq,
    nhds_discrete ℕ]
  have h2 : Tendsto (fun q : (ℕ × Cube) × ℕ ↦ (q.2, q.1.2)) ((pure m ×ˢ 𝓝 y) ×ˢ atTop)
      (atTop ×ˢ 𝓝 y) := tendsto_snd.prodMk (tendsto_snd.comp tendsto_fst)
  refine (h1.comp h2).congr' ?_
  have h3 : ∀ᶠ i in atTop, m < (a.1.s i).1 := a.1.mono.tendsto_atTop.eventually_gt_atTop m
  have h4 : ∀ᶠ z : ℕ × Cube in pure m ×ˢ 𝓝 y, z.1 = m :=
    tendsto_fst.eventually (p := (· = m)) (by simp)
  filter_upwards [h4.prod_mk h3] with q hq
  simp [pairing, hq.1, hq.2.ne, hq.2.not_gt]

theorem Good.exists_tendsto_trace (x y : Pt L) :
    ∃ c, Tendsto (fun q : Blocks × Blocks ↦ pairing G q.1 q.2) (x.trace ×ˢ y.trace) (𝓝 c) := by
  have hx : (∃ d, x.trace ≤ 𝓝 d) ∨ ∃ a : L, x.trace = map a.1.s atTop := by
    cases x with
    | block d => exact Or.inl ⟨d, le_rfl⟩
    | term a i => exact Or.inl ⟨a.1.s i, pure_le_nhds _⟩
    | lim a => exact Or.inr ⟨a, rfl⟩
  have hy : (∃ d, y.trace ≤ 𝓝 d) ∨ ∃ a : L, y.trace = map a.1.s atTop := by
    cases y with
    | block d => exact Or.inl ⟨d, le_rfl⟩
    | term a i => exact Or.inl ⟨a.1.s i, pure_le_nhds _⟩
    | lim a => exact Or.inr ⟨a, rfl⟩
  rcases hx with ⟨d, hd⟩ | ⟨a, ha⟩ <;> rcases hy with ⟨e, he⟩ | ⟨b, hb⟩
  · refine ⟨pairing G d e, Tendsto.mono_left ?_ (prod_mono hd he)⟩
    rw [← nhds_prod_eq]
    exact (continuous_pairing G).tendsto (d, e)
  · obtain ⟨c, hc⟩ := hL.exists_tendsto_block_lim b d
    exact ⟨c, hb ▸ hc.mono_left (prod_mono_left _ hd)⟩
  · exact ⟨_, ha ▸ (hL.tendsto_lim_block a e).mono_left (prod_mono_right _ he)⟩
  · obtain ⟨c, hc⟩ := hL.pair a a.2 b b.2
    refine ⟨c, ?_⟩
    rw [ha, hb, prod_map_map_eq, tendsto_map'_iff]
    exact hc

theorem Good.exists_space (hc : ∀ p : C(Blocks, I),
      (∀ a ∈ L, ∃ c, Tendsto (fun i ↦ p (a.s i)) atTop (𝓝 c)) → ∃ a ∈ L, a.p = p) :
    ∃ h : C(Pt L × Pt L, I), Function.Surjective h.curry := by
  choose h hh using hL.exists_tendsto_trace
  have hcont : Continuous fun q : Pt L × Pt L ↦ h q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨x, y⟩ ↦ ?_
    refine (closed_nhds_basis (h x y)).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ ↦ ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hh x y hV)
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (Pt.eventually_mem_trace x hA) (Pt.eventually_mem_trace y hB)]
      with q hq
    exact hVc.mem_of_tendsto (hh q.1 q.2) (mem_of_superset (prod_mem_prod hq.1 hq.2) hAB)
  refine ⟨⟨_, hcont⟩, fun f ↦ ?_⟩
  obtain ⟨a, ha, hap⟩ := hc (f.comp ⟨_, Pt.continuous_block⟩) fun a ha ↦ ⟨f (.lim ⟨a, ha⟩), by
    refine ((f.continuous.tendsto _).comp (Pt.tendsto_term ⟨a, ha⟩)).congr fun i ↦ ?_
    exact ((Pt.term_specializes ⟨a, ha⟩ i).map f.continuous).eq⟩
  refine ⟨.lim ⟨a, ha⟩, Pt.ext_of_block fun d ↦ ?_⟩
  have : h (.lim ⟨a, ha⟩) (.block d) = a.p d :=
    tendsto_nhds_unique (hh (.lim ⟨a, ha⟩) (.block d)) (hL.tendsto_lim_block ⟨a, ha⟩ d)
  simpa [hap] using this

end

end Lawvere.CH
