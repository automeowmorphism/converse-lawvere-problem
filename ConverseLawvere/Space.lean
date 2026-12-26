module

public import ConverseLawvere.Limits
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere

/-- The blocks together with a limit point for each of the filters `Φ a`. -/
inductive Pt {ι : Type} (Φ : ι → Filter Blocks)
  | block (d : Blocks)
  | lim (a : ι)

namespace Pt

variable {ι : Type} {Φ : ι → Filter Blocks}

instance : TopologicalSpace (Pt Φ) where
  IsOpen U := IsOpen (block ⁻¹' U) ∧ ∀ a, lim a ∈ U → block ⁻¹' U ∈ Φ a
  isOpen_univ := by simp
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun a h ↦ inter_mem (hU.2 a h.1) (hV.2 a h.2)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · rintro a ⟨U, hU, h⟩
      exact mem_of_superset ((hS U hU).2 a h) (Set.preimage_mono (Set.subset_sUnion_of_mem hU))

theorem continuous_block : Continuous (block : Blocks → Pt Φ) := ⟨fun _ hU ↦ hU.1⟩

theorem tendsto_block (a : ι) : Tendsto (block : Blocks → Pt Φ) (Φ a) (𝓝 (lim a)) :=
  tendsto_nhds.2 fun _ hU h ↦ hU.2 a h

theorem continuous_of_tendsto {f : Pt Φ → I} (h1 : Continuous fun d ↦ f (block d))
    (h2 : ∀ a, Tendsto (fun d ↦ f (block d)) (Φ a) (𝓝 (f (lim a)))) : Continuous f :=
  ⟨fun _ hU ↦ ⟨hU.preimage h1, fun a ha ↦ h2 a (hU.mem_nhds ha)⟩⟩

/-- Near a point of the space, the blocks are seen through this filter. -/
def trace : Pt Φ → Filter Blocks
  | block d => 𝓝 d
  | lim a => Φ a

theorem tendsto_trace (x : Pt Φ) : Tendsto block (trace x) (𝓝 x) := by
  cases x with
  | block d => exact continuous_block.tendsto d
  | lim a => exact tendsto_block a

theorem eventually_mem_trace (hΦ : ∀ a, ∀ s ∈ Φ a, interior s ∈ Φ a) (x : Pt Φ) {s : Set Blocks}
    (hs : s ∈ trace x) : ∀ᶠ y in 𝓝 x, s ∈ trace y := by
  have h : block ⁻¹' {y : Pt Φ | s ∈ trace y} = interior s := by
    ext d
    exact mem_interior_iff_mem_nhds.symm
  refine IsOpen.mem_nhds ⟨h ▸ isOpen_interior, fun a ha ↦ ?_⟩ hs
  rw [h]
  exact hΦ a s ha

/-- A function on pairs of blocks extends to the space if it has limits along the filters. -/
theorem exists_extension (hΦ : ∀ a, ∀ s ∈ Φ a, interior s ∈ Φ a) (hne : ∀ a, (Φ a).NeBot)
    {M : Blocks × Blocks → I}
    (hM : ∀ x y : Pt Φ, ∃ c, Tendsto M (trace x ×ˢ trace y) (𝓝 c)) :
    ∃ h : C(Pt Φ × Pt Φ, I), ∀ x y, Tendsto M (trace x ×ˢ trace y) (𝓝 (h (x, y))) := by
  choose h hh using hM
  have hne' : ∀ x : Pt Φ, (trace x).NeBot := by
    rintro (d | a)
    · exact nhds_neBot
    · exact hne a
  refine ⟨⟨fun q ↦ h q.1 q.2, continuous_iff_continuousAt.2 fun ⟨x, y⟩ ↦ ?_⟩, hh⟩
  refine (closed_nhds_basis (h x y)).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ ↦ ?_
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (hh x y hV)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (eventually_mem_trace hΦ x hs) (eventually_mem_trace hΦ y ht)]
    with q hq
  exact hVc.mem_of_tendsto (hh q.1 q.2) (mem_of_superset (prod_mem_prod hq.1 hq.2) hst)

end Pt

/-- The level and the name of the block that contains `d`. -/
def address (d : Blocks) : Σ n, Name n := ⟨d.1, d.2.1⟩

theorem continuous_address : Continuous address :=
  continuous_sigma fun _ ↦ continuous_sigmaMk.comp continuous_fst

theorem isClopen_address (s : Set (Σ n, Name n)) : IsClopen (address ⁻¹' s) :=
  (isClopen_discrete s).preimage continuous_address

theorem continuous_val (s : Set Ground) : Continuous fun d ↦ val d s :=
  continuous_sigma fun n ↦ (continuous_apply (cut n s)).comp continuous_snd

/-- The later block decides. A block at level `n` stands for the function `g` on the lower levels,
and `t` is the label whose coordinates it reads. -/
def pairing (g : ∀ n, Name n → C(Blocks, I)) (t : ∀ n, Name n → Set Ground) (q : Blocks × Blocks) :
    I :=
  if q.2.1 < q.1.1 then g q.1.1 q.1.2.1 q.2
  else if q.1.1 < q.2.1 then (val q.1 (t q.2.1 q.2.2.1)).2
  else (val q.2 (t q.1.1 q.1.2.1)).1

theorem continuous_pairing (g : ∀ n, Name n → C(Blocks, I)) (t : ∀ n, Name n → Set Ground) :
    Continuous (pairing g t) := by
  refine continuous_iff_continuousAt.2 fun ⟨d, e⟩ ↦ ?_
  have h : ∀ᶠ q : Blocks × Blocks in 𝓝 (d, e), address q.1 = address d ∧ address q.2 = address e :=
    IsOpen.mem_nhds (((isClopen_address {address d}).isOpen.preimage continuous_fst).inter
      ((isClopen_address {address e}).isOpen.preimage continuous_snd)) ⟨rfl, rfl⟩
  have h1 : Continuous fun q : Blocks × Blocks ↦ if e.1 < d.1 then g d.1 d.2.1 q.2
      else if d.1 < e.1 then (val q.1 (t e.1 e.2.1)).2 else (val q.2 (t d.1 d.2.1)).1 := by
    have h2 := continuous_val (t e.1 e.2.1)
    have h3 := continuous_val (t d.1 d.2.1)
    split_ifs <;> fun_prop
  refine h1.continuousAt.congr (h.mono fun q ⟨hd, he⟩ ↦ ?_)
  have h4 : q.1.1 = d.1 := congrArg (fun r : Σ n, Name n ↦ r.1) hd
  have h5 : q.2.1 = e.1 := congrArg (fun r : Σ n, Name n ↦ r.1) he
  have h6 : g q.1.1 q.1.2.1 = g d.1 d.2.1 := congrArg (fun r : Σ n, Name n ↦ g r.1 r.2) hd
  have h7 : t q.1.1 q.1.2.1 = t d.1 d.2.1 := congrArg (fun r : Σ n, Name n ↦ t r.1 r.2) hd
  have h8 : t q.2.1 q.2.2.1 = t e.1 e.2.1 := congrArg (fun r : Σ n, Name n ↦ t r.1 r.2) he
  simp only [pairing, h6, h7, h8, h4, h5]

variable {κ : Type} [LinearOrder κ] {p : κ → C(Blocks, I)} {τ : κ → Set Ground}
  {N : κ → ∀ n, Name n} {A : Set κ} {L : κ → κ → I}

theorem eventually_approach (a : κ) (k : ℕ) :
    ∀ᶠ d in approach p τ N A L a, k ≤ d.1 ∧ d.2.1 = N a d.1 :=
  mem_approach.2 ⟨k, ∅, fun _ hd ↦ ⟨hd.1, hd.2.1⟩⟩

theorem isOpen_near (a : κ) (k : ℕ) (F : Finset κ) : IsOpen (near p τ N A L a k F) := by
  have h : near p τ N A L a k F = address ⁻¹' {r | k ≤ r.1 ∧ r.2 = N a r.1} ∩ ⋂ b ∈ F, {d | b ∈ A →
      dist (val d (τ b)) (L b a, L a b) < 1 / (k + 1) ∧
        (b ≤ a → dist (p b d) (L b a) < 1 / (k + 1))} := by
    ext d
    simp [near, address, and_assoc]
  rw [h]
  refine (isClopen_address _).isOpen.inter (isOpen_biInter_finset fun b _ ↦ ?_)
  have h1 := continuous_val (τ b)
  have h2 : IsOpen {d | dist (val d (τ b)) (L b a, L a b) < 1 / (k + 1)} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {d | dist (p b d) (L b a) < 1 / (k + 1)} :=
    isOpen_lt (by fun_prop) continuous_const
  by_cases hb : b ∈ A <;> by_cases hba : b ≤ a <;> simp only [hb, hba, true_implies, false_implies,
    and_true, Set.ofPred_true, isOpen_univ]
  · exact h2.inter h3
  · exact h2

theorem interior_mem_approach (a : κ) (s : Set Blocks) (hs : s ∈ approach p τ N A L a) :
    interior s ∈ approach p τ N A L a := by
  obtain ⟨k, F, h⟩ := mem_approach.1 hs
  exact mem_approach.2 ⟨k, F, interior_maximal h (isOpen_near a k F)⟩

/-- The space for the selected set `A`. -/
abbrev Space (p : κ → C(Blocks, I)) (τ : κ → Set Ground) (N : κ → ∀ n, Name n) (A : Set κ)
    (L : κ → κ → I) := Pt fun a : A ↦ approach p τ N A L a

theorem exists_universal_of_selection {g : ∀ n, Name n → C(Blocks, I)}
    {t : ∀ n, Name n → Set Ground} (hg : ∀ a n d, d.1 < n → g n (N a n) d = p a d)
    (ht : ∀ a n, cut n (t n (N a n)) = cut n (τ a)) (hp : Function.Surjective p)
    (hA : ∀ a ∈ A, (approach p τ N A L a).NeBot ∧
      ∀ b ∈ A, Tendsto (p b) (approach p τ N A L a) (𝓝 (L b a)))
    (hA' : ∀ b, (∀ a ∈ A, ∃ c, Tendsto (p b) (approach p τ N A L a) (𝓝 c)) → b ∈ A) :
    ∃ h : C(Space p τ N A L × Space p τ N A L, I), Function.Surjective h.curry := by
  have hne : ∀ a : A, (approach p τ N A L a).NeBot := fun a ↦ (hA a a.2).1
  have hlevel : ∀ e : Blocks, ∀ᶠ e' in 𝓝 e, e'.1 = e.1 := fun e ↦
    (isClopen_address {r | r.1 = e.1}).isOpen.mem_nhds rfl
  have hval : ∀ {n m : ℕ} (d : Blocks) (b : κ), d.1 = n → n ≤ m →
      val d (t m (N b m)) = val d (τ b) := by
    rintro _ m d b rfl h
    exact congrArg d.2.2 (cut_eq_of_le h (ht b m))
  have hlim : ∀ (a : A) (e : Blocks), Tendsto (pairing g t) (approach p τ N A L a ×ˢ 𝓝 e)
      (𝓝 (p a e)) := by
    intro a e
    refine (((p a).continuous.tendsto e).comp tendsto_snd).congr' ?_
    filter_upwards [(eventually_approach a.1 (e.1 + 1)).prod_mk (hlevel e)]
      with ⟨⟨n, m, x⟩, e'⟩ ⟨⟨h1, h2⟩, h3⟩
    change m = N a n at h2
    subst h2
    have h4 : e'.1 < n := h3 ▸ h1
    simp [pairing, h4, hg a n e' h4]
  obtain ⟨h, hh⟩ := Pt.exists_extension (M := pairing g t)
    (fun a : A ↦ interior_mem_approach (p := p) (τ := τ) (N := N) (A := A) (L := L) a.1) hne (by
      rintro (d | a) (e | b)
      · refine ⟨pairing g t (d, e), ?_⟩
        simpa only [Pt.trace, ← nhds_prod_eq] using (continuous_pairing g t).tendsto (d, e)
      · refine ⟨(val d (τ b)).2, ?_⟩
        refine (((continuous_snd.comp (continuous_val (τ b))).tendsto d).comp tendsto_fst).congr' ?_
        filter_upwards [(hlevel d).prod_mk (eventually_approach b.1 (d.1 + 1))]
          with ⟨d', ⟨n, m, x⟩⟩ ⟨h3, ⟨h1, h2⟩⟩
        change m = N b n at h2
        subst h2
        have h4 : d'.1 < n := h3 ▸ h1
        simp [pairing, h4, h4.not_gt, hval d' b.1 rfl h4.le]
      · exact ⟨_, hlim a e⟩
      · refine ⟨L a b, ?_⟩
        have h1 : Tendsto (fun q : Blocks × Blocks ↦ p a q.2)
            (approach p τ N A L a ×ˢ approach p τ N A L b) (𝓝 (L a b)) :=
          ((hA b b.2).2 a a.2).comp tendsto_snd
        have h2 : Tendsto (fun q : Blocks × Blocks ↦ (val q.1 (τ b)).2)
            (approach p τ N A L a ×ˢ approach p τ N A L b) (𝓝 (L a b)) :=
          ((continuous_snd.tendsto _).comp (tendsto_val b.2)).comp tendsto_fst
        have h3 : Tendsto (fun q : Blocks × Blocks ↦ (val q.2 (τ a)).1)
            (approach p τ N A L a ×ˢ approach p τ N A L b) (𝓝 (L a b)) :=
          ((continuous_fst.tendsto _).comp (tendsto_val a.2)).comp tendsto_snd
        refine (h1.if' (p := fun q ↦ q.2.1 < q.1.1)
          (h2.if' (p := fun q ↦ q.1.1 < q.2.1) h3)).congr' ?_
        filter_upwards [(eventually_approach a.1 0).prod_mk (eventually_approach b.1 0)]
          with ⟨⟨n, m, x⟩, ⟨n', m', x'⟩⟩ ⟨⟨_, h4⟩, ⟨_, h5⟩⟩
        change m = N a n at h4
        change m' = N b n' at h5
        subst h4 h5
        rcases lt_trichotomy n n' with h | h | h
        · simp [pairing, h, h.not_gt, hval ⟨n, N a n, x⟩ b.1 rfl h.le]
        · simp [pairing, h, hval ⟨n', N b n', x'⟩ a.1 rfl h.ge]
        · simp [pairing, h, hg a n ⟨n', N b n', x'⟩ h])
  refine ⟨h, fun f ↦ ?_⟩
  obtain ⟨b, hb⟩ := hp (f.comp ⟨_, Pt.continuous_block⟩)
  have hbf : ∀ d, p b d = f (.block d) := fun d ↦ DFunLike.congr_fun hb d
  have hbA : b ∈ A := hA' b fun a ha ↦ ⟨f (.lim ⟨a, ha⟩),
    ((f.continuous.tendsto _).comp
      (Pt.tendsto_block (Φ := fun a : A ↦ approach p τ N A L a) ⟨a, ha⟩)).congr
        fun d ↦ (hbf d).symm⟩
  let z : Space p τ N A L := .lim ⟨b, hbA⟩
  have h1 : ∀ d, h (z, .block d) = f (.block d) := by
    intro d
    have := (hA b hbA).1
    exact (tendsto_nhds_unique (l := approach p τ N A L b ×ˢ 𝓝 d) (hh z (.block d))
      (hlim ⟨b, hbA⟩ d)).trans (hbf d)
  refine ⟨z, ContinuousMap.ext fun x ↦ ?_⟩
  cases x with
  | block d => exact h1 d
  | lim a =>
    have h2 := (((h.curry z).continuous.tendsto _).comp (Pt.tendsto_block a))
    exact tendsto_nhds_unique h2
      (((f.continuous.tendsto _).comp (Pt.tendsto_block a)).congr fun d ↦ (h1 d).symm)

theorem isCompact_block (d : Blocks) : IsCompact (address ⁻¹' {address d}) := by
  have h : address ⁻¹' {address d} = Set.range fun x : Block d.1 ↦ (⟨d.1, d.2.1, x⟩ : Blocks) := by
    ext ⟨n, m, x⟩
    simp only [address, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · intro h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := eq_of_heq h2
      exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hy
      obtain rfl : d.2.1 = m := congrArg Prod.fst (eq_of_heq h2)
      rfl
  rw [h]
  exact isCompact_range (continuous_sigmaMk.comp (by fun_prop))

instance : WeaklyLocallyCompactSpace Blocks :=
  ⟨fun d ↦ ⟨_, isCompact_block d, (isClopen_address _).isOpen.mem_nhds rfl⟩⟩

theorem t35Space (hN : ∀ a b, a ≠ b → ∀ᶠ n in atTop, N a n ≠ N b n)
    (hA : ∀ a ∈ A, ∀ b ∈ A, Tendsto (p b) (approach p τ N A L a) (𝓝 (L b a))) :
    T35Space (Space p τ N A L) := by
  classical
  have hlate : ∀ (a : κ) (d : Blocks), ∀ᶠ e in approach p τ N A L a, e.1 ≠ d.1 := fun a d ↦
    (eventually_approach a (d.1 + 1)).mono fun e he ↦ by omega
  have h1 : T1Space (Space p τ N A L) := by
    refine ⟨?_⟩
    rintro (d | a)
    · refine isOpen_compl_iff.1 ⟨?_, fun a _ ↦ (hlate a d).mono ?_⟩
      · convert (isClosed_singleton (x := d)).isOpen_compl
        ext e
        simp
      · rintro e he h
        obtain rfl : e = d := by simpa using h
        exact he rfl
    · refine isOpen_compl_iff.1 ⟨?_, fun b _ ↦ univ_mem' ?_⟩
      · convert isOpen_univ
        ext e
        simp
      · simp
  refine { toT0Space := inferInstance, completely_regular := ?_ }
  rintro (d | a) K hK hdK
  · have h2 : IsClosed (Pt.block ⁻¹' K ∪ (address ⁻¹' {address d})ᶜ) :=
      (hK.preimage Pt.continuous_block).union (isClopen_address _).compl.isClosed
    obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isCompact
      (isCompact_singleton (x := d)) h2 (Set.disjoint_singleton_left.2 (by simpa using hdK))
    let F : Space p τ N A L → I := fun x ↦ match x with
      | .block e => ⟨f e, hf e⟩
      | .lim _ => 1
    refine ⟨F, Pt.continuous_of_tendsto (f.continuous.subtype_mk _) fun a ↦ ?_,
      Subtype.ext (hf0 rfl), ?_⟩
    · refine tendsto_const_nhds.congr' ((hlate a d).mono fun e he ↦ (Subtype.ext ?_).symm)
      exact hf1 (Or.inr fun h ↦ he (congrArg (fun r : Σ n, Name n ↦ r.1) h))
    · rintro (e | a) he
      · exact Subtype.ext (hf1 (Or.inl he))
      · rfl
  · obtain ⟨k, F, hF⟩ := mem_approach.1 (hK.isOpen_compl.2 a hdK)
    let T : Set Blocks := address ⁻¹' {r | k ≤ r.1 ∧ r.2 = N a r.1}
    let u : Blocks → ℝ := fun d ↦ (k + 1) * ∑ b ∈ F with b ∈ A,
      (dist (val d (τ b)) (L b a, L a b) + if b ≤ a then dist (p b d) (L b a) else 0)
    have hu0 : ∀ d, ∀ b ∈ F.filter (· ∈ A), 0 ≤ dist (val d (τ b)) (L b a, L a b) +
        if b ≤ a.1 then dist (p b d) (L b a) else 0 := fun d b _ ↦
      add_nonneg dist_nonneg (by split_ifs <;> simp)
    have hu : Continuous u := by
      refine continuous_const.mul (continuous_finsetSum _ fun b _ ↦ ?_)
      have := continuous_val (τ b)
      split_ifs <;> fun_prop
    have hulim : Tendsto u (approach p τ N A L a) (𝓝 0) := by
      have h : Tendsto u (approach p τ N A L a) (𝓝 ((k + 1) * ∑ b ∈ F with b ∈ A, (0 : ℝ))) := by
        refine (tendsto_finsetSum _ fun b hb ↦ ?_).const_mul _
        have hbA := (Finset.mem_filter.1 hb).2
        have h3 := tendsto_iff_dist_tendsto_zero.1 (tendsto_val (p := p) (τ := τ) (N := N) (L := L)
          (a := a.1) hbA)
        have h4 := tendsto_iff_dist_tendsto_zero.1 ((hA a a.2) b hbA)
        split_ifs
        · simpa using h3.add h4
        · simpa using h3
      simpa using h
    have hufar : ∀ d ∈ T, d ∉ near p τ N A L a k F → 1 ≤ u d := by
      intro d hd h
      by_contra! hud
      refine h ⟨hd.1, hd.2, fun b hb hbA ↦ ?_⟩
      have h3 := Finset.single_le_sum (hu0 d) (Finset.mem_filter.2 ⟨hb, hbA⟩)
      have h4 : ∑ b ∈ F with b ∈ A, (dist (val d (τ b)) (L b a, L a b) +
          if b ≤ a.1 then dist (p b d) (L b a) else 0) < 1 / (k + 1) := by
        rw [lt_div_iff₀ (by positivity), mul_comm]
        exact hud
      have h5 := h3.trans_lt h4
      refine ⟨(le_add_of_nonneg_right (by split_ifs <;> simp)).trans_lt h5, fun hba ↦ ?_⟩
      simp only [hba, ite_true] at h5
      exact (le_add_of_nonneg_left dist_nonneg).trans_lt h5
    let v : Blocks → I := fun d ↦ if d ∈ T then Set.projIcc 0 1 zero_le_one (u d) else 1
    have hv : Continuous v := by
      refine Continuous.if (fun d hd ↦ ?_) (continuous_projIcc.comp hu) continuous_const
      rw [show {d | d ∈ T} = T from rfl, (isClopen_address _).frontier_eq] at hd
      exact hd.elim
    let f : Space p τ N A L → I := fun x ↦ match x with
      | .block d => v d
      | .lim b => if b = a then 0 else 1
    refine ⟨f, Pt.continuous_of_tendsto hv fun b ↦ ?_, by simp [f], ?_⟩
    · by_cases hba : b = a
      · subst hba
        have h3 := ((continuous_projIcc (h := zero_le_one (α := ℝ))).tendsto 0).comp hulim
        rw [Set.projIcc_left] at h3
        have h4 : f (.lim b) = 0 := by simp [f]
        rw [h4]
        refine h3.congr' ((eventually_approach b.1 k).mono fun d hd ↦ ?_)
        have h5 : d ∈ T := hd
        simp [f, v, h5]
      · have h4 : f (.lim b) = 1 := by simp [f, hba]
        rw [h4]
        obtain ⟨n, hn⟩ := eventually_atTop.1 (hN b a fun h ↦ hba (Subtype.ext h))
        refine tendsto_const_nhds.congr' ((eventually_approach b.1 n).mono fun d hd ↦ ?_)
        have h5 : d ∉ T := fun h ↦ hn d.1 hd.1 (hd.2.symm.trans h.2)
        simp [f, v, h5]
    · rintro (d | b) hb
      · by_cases hd : d ∈ T
        · have h3 : d ∉ near p τ N A L a k F := fun h ↦ hF h hb
          simp only [f, v, hd, ite_true]
          exact Set.projIcc_of_right_le _ (hufar d hd h3)
        · simp [f, v, hd]
      · have h3 : b ≠ a := by
          rintro rfl
          exact hdK hb
        simp [f, h3]

end Lawvere
