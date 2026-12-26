module

public import ConverseLawvere.Labels
public import TauCeti.Analysis.Convex.SchauderFixedPoint

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere

/-- The two coordinates of the point `d` that belong to the label `s`. -/
def val (d : Blocks) (s : Set Ground) : I × I := d.2.2 (cut d.1 s)

variable {κ : Type} [LinearOrder κ] (p : κ → C(Blocks, I)) (τ : κ → Set Ground)
  (N : κ → ∀ n, Name n)

/-- Points in late blocks of the label `a` where the coordinates of the labels in `F` that belong
to `A`, and the values of their functions up to `p a`, are close to the numbers in `L`. -/
def near (A : Set κ) (L : κ → κ → I) (a : κ) (k : ℕ) (F : Finset κ) : Set Blocks :=
  {d | k ≤ d.1 ∧ d.2.1 = N a d.1 ∧ ∀ b ∈ F, b ∈ A →
    dist (val d (τ b)) (L b a, L a b) < 1 / (k + 1) ∧
      (b ≤ a → dist (p b d) (L b a) < 1 / (k + 1))}

/-- The filter with the basis `near A L a k F`. -/
def approach (A : Set κ) (L : κ → κ → I) (a : κ) : Filter Blocks :=
  ⨅ i : ℕ × Finset κ, 𝓟 (near p τ N A L a i.1 i.2)

/-- The decision about `p b`: it is in `A` if it converges along the filters of all earlier members
of `A`, and then `L` contains its limits and a consistent choice of new numbers. -/
structure Stage (b : κ) (A : Set κ) (L : κ → κ → I) : Prop where
  row : b ∈ A → ∀ a ∈ A, a < b → Tendsto (p b) (approach p τ N (A ∩ Set.Iio b) L a) (𝓝 (L b a))
  col : b ∈ A → ∀ k F, (near p τ N (A ∩ Set.Iic b) L b k F).Nonempty
  reject : b ∉ A → ∃ a ∈ A, a < b ∧
    ∀ c, ¬ Tendsto (p b) (approach p τ N (A ∩ Set.Iio b) L a) (𝓝 c)

variable {p τ N}

theorem near_subset {A A' : Set κ} {L : κ → κ → I} {a : κ} {k k' : ℕ} {F F' : Finset κ}
    (hA : A ⊆ A') (hk : k ≤ k') (hF : F ⊆ F') :
    near p τ N A' L a k' F' ⊆ near p τ N A L a k F := by
  have h : (1 : ℝ) / (k' + 1) ≤ 1 / (k + 1) := Nat.one_div_le_one_div hk
  rintro d ⟨h1, h2, h3⟩
  refine ⟨hk.trans h1, h2, fun b hb hbA ↦ ?_⟩
  have := h3 b (hF hb) (hA hbA)
  exact ⟨this.1.trans_le h, fun hba ↦ (this.2 hba).trans_le h⟩

theorem mem_approach {A : Set κ} {L : κ → κ → I} {a : κ} {s : Set Blocks} :
    s ∈ approach p τ N A L a ↔ ∃ k F, near p τ N A L a k F ⊆ s := by
  classical
  have h : Directed (· ≥ ·) fun i : ℕ × Finset κ ↦ near p τ N A L a i.1 i.2 := fun i j ↦
    ⟨(max i.1 j.1, i.2 ∪ j.2),
      near_subset subset_rfl (le_max_left _ _) Finset.subset_union_left,
      near_subset subset_rfl (le_max_right _ _) Finset.subset_union_right⟩
  rw [approach, (hasBasis_iInf_principal h).mem_iff]
  simp

theorem near_congr {A A' : Set κ} {L L' : κ → κ → I} {a : κ} (hA : A = A')
    (hL : ∀ b ∈ A, L b a = L' b a ∧ L a b = L' a b) (k : ℕ) (F : Finset κ) :
    near p τ N A L a k F = near p τ N A' L' a k F := by
  subst hA
  ext d
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun b _ hb ↦ ?_
  rw [(hL b hb).1, (hL b hb).2]

theorem Stage.congr {b : κ} {A A' : Set κ} {L L' : κ → κ → I} (h : Stage p τ N b A L)
    (hA : ∀ a ≤ b, a ∈ A ↔ a ∈ A') (hL : ∀ a ≤ b, ∀ c ≤ b, L a c = L' a c) :
    Stage p τ N b A' L' := by
  have h1 : ∀ a < b, approach p τ N (A ∩ Set.Iio b) L a = approach p τ N (A' ∩ Set.Iio b) L' a := by
    intro a ha
    refine iInf_congr fun i ↦ congrArg 𝓟 (near_congr ?_ (fun c hc ↦ ?_) _ _)
    · ext c
      exact and_congr_left fun hc ↦ hA c (le_of_lt hc)
    · have hcb : c < b := hc.2
      exact ⟨hL c hcb.le a ha.le, hL a ha.le c hcb.le⟩
  refine ⟨fun hb a ha hab ↦ ?_, fun hb k F ↦ ?_, fun hb ↦ ?_⟩
  · rw [← h1 a hab, ← hL b le_rfl a hab.le]
    exact h.row ((hA b le_rfl).2 hb) a ((hA a hab.le).2 ha) hab
  · rw [← near_congr (A := A ∩ Set.Iic b) (L := L) ?_ fun c hc ↦
      ⟨hL c hc.2 b le_rfl, hL b le_rfl c hc.2⟩]
    · exact h.col ((hA b le_rfl).2 hb) k F
    · ext c
      exact and_congr_left fun hc ↦ hA c hc
  · obtain ⟨a, ha, hab, h2⟩ := h.reject fun h' ↦ hb ((hA b le_rfl).1 h')
    exact ⟨a, (hA a hab.le).1 ha, hab, h1 a hab ▸ h2⟩

/-- Brouwer's theorem for finite cubes. -/
theorem exists_eq_apply {ι Z : Type*} [Finite ι] [TopologicalSpace Z] (e : C(ι → I, Z))
    (f : ι → C(Z, I)) : ∃ u, ∀ i, u i = f i (e u) := by
  cases nonempty_fintype ι
  let C : Set (ι → ℝ) := Set.Icc 0 1
  let r : C(C, ι → I) := ⟨fun z i ↦ ⟨z.1 i, z.2.1 i, z.2.2 i⟩,
    continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _⟩
  let φ : C(C, C) := ⟨fun z ↦ ⟨fun i ↦ f i (e (r z)), fun i ↦ (f i (e (r z))).2.1,
    fun i ↦ (f i (e (r z))).2.2⟩, by fun_prop⟩
  obtain ⟨z, hz⟩ := TauCeti.schauderFixedPoint_compactConvex (C := C) isCompact_Icc
    (convex_Icc 0 1) ⟨0, by simp [C]⟩ φ
  exact ⟨r z, fun i ↦ Subtype.ext (congrFun (congrArg Subtype.val hz) i).symm⟩

section

variable (hτ : ∀ a b, a ≠ b → ∀ᶠ n in atTop, cut n (τ a) ≠ cut n (τ b))
include hτ

theorem exists_solution (b : κ) (l : κ → I) (k : ℕ) (F : Finset κ) (hb : b ∈ F) :
    ∃ d : Blocks, k ≤ d.1 ∧ d.2.1 = N b d.1 ∧
      ∀ a ∈ F, val d (τ a) = (p a d, if a = b then p b d else l a) := by
  classical
  obtain ⟨n, hn, hkn⟩ : ∃ n, (∀ a ∈ F, ∀ c ∈ F, a ≠ c → cut n (τ a) ≠ cut n (τ c)) ∧ k ≤ n := by
    refine Eventually.exists (f := atTop) (.and ?_ (eventually_ge_atTop k))
    refine (Finset.eventually_all F).2 fun a _ ↦ (Finset.eventually_all F).2 fun c _ ↦ ?_
    by_cases hac : a = c
    · simp [hac]
    · simpa [hac] using hτ a c hac
  let x : (F → I) → Block n := fun u j ↦ if h : ∃ a : F, cut n (τ a) = j then
    (u h.choose, if h.choose = ⟨b, hb⟩ then u ⟨b, hb⟩ else l h.choose) else 0
  have hx (u : F → I) (a : F) :
      x u (cut n (τ a)) = (u a, if a = ⟨b, hb⟩ then u ⟨b, hb⟩ else l a) := by
    have h : ∃ c : F, cut n (τ c) = cut n (τ a) := ⟨a, rfl⟩
    have h1 : h.choose = a := by
      by_contra h2
      exact hn _ h.choose.2 a a.2 (fun h3 ↦ h2 (Subtype.ext h3)) h.choose_spec
    simp only [x, h, dite_true, h1]
  have hxc : Continuous x := by
    refine continuous_pi fun j ↦ ?_
    by_cases h : ∃ a : F, cut n (τ a) = j
    · simp only [x, h, dite_true]
      split_ifs <;> fun_prop
    · simp only [x, h, dite_false]
      fun_prop
  obtain ⟨u, hu⟩ := exists_eq_apply (Z := Blocks)
    ⟨fun u ↦ ⟨n, N b n, x u⟩, continuous_sigmaMk.comp (by fun_prop)⟩ fun a : F ↦ p a
  refine ⟨⟨n, N b n, x u⟩, hkn, rfl, fun a ha ↦ (hx u ⟨a, ha⟩).trans (Prod.ext (hu ⟨a, ha⟩) ?_)⟩
  by_cases hab : a = b
  · subst hab
    simpa using hu ⟨a, ha⟩
  · simp [hab]

theorem exists_col (b : κ) (l : κ → I) : ∃ u : κ → I, ∀ (k : ℕ) (F : Finset κ), ∃ d : Blocks,
    k ≤ d.1 ∧ d.2.1 = N b d.1 ∧ ∀ a ∈ F,
      dist (val d (τ a)) (u a, if a = b then u b else l a) < 1 / (k + 1) ∧
        dist (p a d) (u a) < 1 / (k + 1) := by
  classical
  let E : ℕ × Finset κ → Set Blocks := fun i ↦ {d | i.1 ≤ d.1 ∧ d.2.1 = N b d.1 ∧
    ∀ a ∈ insert b i.2, val d (τ a) = (p a d, if a = b then p b d else l a)}
  let φ : Blocks → κ → I := fun d a ↦ p a d
  have hE : ∀ i j, i.1 ≤ j.1 → i.2 ⊆ j.2 → E j ⊆ E i := fun i j h1 h2 d hd ↦
    ⟨h1.trans hd.1, hd.2.1, fun a ha ↦ hd.2.2 a (Finset.insert_subset_insert b h2 ha)⟩
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i ↦ closure (φ '' E i))
    (fun i j ↦ ⟨(max i.1 j.1, i.2 ∪ j.2),
      closure_mono (Set.image_mono (hE _ _ (le_max_left _ _) Finset.subset_union_left)),
      closure_mono (Set.image_mono (hE _ _ (le_max_right _ _) Finset.subset_union_right))⟩)
    (fun i ↦ by
      obtain ⟨d, hd⟩ := exists_solution (p := p) (N := N) hτ b l i.1 (insert b i.2)
        (Finset.mem_insert_self _ _)
      exact ⟨φ d, subset_closure ⟨d, hd, rfl⟩⟩)
    (fun i ↦ isClosed_closure.isCompact) fun i ↦ isClosed_closure
  refine ⟨u, fun k F ↦ ?_⟩
  have hopen : IsOpen {v : κ → I | ∀ a ∈ insert b F, dist (v a) (u a) < 1 / (k + 1)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun a _ ↦ isOpen_lt (by fun_prop) continuous_const
  obtain ⟨_, hv, d, hd, rfl⟩ := mem_closure_iff.1 (Set.mem_iInter.1 hu (k, F)) _ hopen
    fun a _ ↦ by rw [dist_self]; positivity
  refine ⟨d, hd.1, hd.2.1, fun a ha ↦ ⟨?_, hv a (Finset.mem_insert_of_mem ha)⟩⟩
  rw [hd.2.2 a (Finset.mem_insert_of_mem ha), Prod.dist_eq]
  refine max_lt (hv a (Finset.mem_insert_of_mem ha)) ?_
  by_cases hab : a = b
  · simpa [hab] using hv b (Finset.mem_insert_self _ _)
  · simp only [hab, ite_false, dist_self]
    positivity

theorem exists_stage (b : κ) (A : Set κ) (L : κ → κ → I) :
    ∃ A' L', (∀ a < b, a ∈ A ↔ a ∈ A') ∧ (∀ a < b, ∀ c < b, L a c = L' a c) ∧
      Stage p τ N b A' L' := by
  classical
  by_cases H : ∃ a ∈ A, a < b ∧ ∀ c, ¬ Tendsto (p b) (approach p τ N (A ∩ Set.Iio b) L a) (𝓝 c)
  · refine ⟨A \ {b}, L, fun a ha ↦ by simp [ha.ne], fun _ _ _ _ ↦ rfl, by simp, by simp, fun _ ↦ ?_⟩
    obtain ⟨a, ha, hab, h⟩ := H
    have h1 : (A \ {b}) ∩ Set.Iio b = A ∩ Set.Iio b := by
      ext c
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Iio]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
    exact ⟨a, ⟨ha, hab.ne⟩, hab, h1 ▸ h⟩
  · push Not at H
    choose! l hl using H
    obtain ⟨u, hu⟩ := exists_col (p := p) (N := N) hτ b l
    let L' : κ → κ → I := fun a c ↦ if c = b then u a else if a = b then l c else L a c
    have hL : ∀ a < b, ∀ c < b, L a c = L' a c := fun a ha c hc ↦ by simp [L', ha.ne, hc.ne]
    have hA : ∀ a < b, a ∈ A ↔ a ∈ insert b A := fun a ha ↦ by simp [ha.ne]
    refine ⟨insert b A, L', hA, hL, fun _ a ha hab ↦ ?_, fun _ k F ↦ ?_, by simp⟩
    · have h1 : approach p τ N (insert b A ∩ Set.Iio b) L' a =
          approach p τ N (A ∩ Set.Iio b) L a := by
        refine iInf_congr fun i ↦ congrArg 𝓟 (near_congr ?_ (fun c hc ↦ ?_) _ _)
        · ext c
          exact and_congr_left fun hc ↦ (hA c hc).symm
        · exact ⟨(hL c hc.2 a hab).symm, (hL a hab c hc.2).symm⟩
      rw [h1]
      simpa [L', hab.ne] using hl a ((hA a hab).2 ha) hab
    · obtain ⟨d, h1, h2, h3⟩ := hu k F
      refine ⟨d, h1, h2, fun a ha _ ↦ ?_⟩
      have h4 : L' b a = if a = b then u b else l a := by simp [L']
      have h5 : L' a b = u a := by simp [L']
      rw [h4, h5]
      exact ⟨(h3 a ha).1, fun _ ↦ (h3 a ha).2⟩

theorem exists_stages [WellFoundedLT κ] :
    ∃ (A : Set κ) (L : κ → κ → I), ∀ b, Stage p τ N b A L := by
  classical
  let acc (f : κ → Prop × (κ → I) × (κ → I)) : Set κ := {b | (f b).1}
  let num (f : κ → Prop × (κ → I) × (κ → I)) (a c : κ) : I :=
    if c < a then (f a).2.1 c else (f c).2.2 a
  obtain ⟨f, hf⟩ := exists_forall_of_step (fun b f ↦ Stage p τ N b (acc f) (num f))
    (fun b f g hfg h ↦ h.congr (fun a ha ↦ by simp [acc, hfg a ha])
      fun a ha c hc ↦ by simp [num, hfg a ha, hfg c hc])
    (fun b f ↦ by
      obtain ⟨A, L, hA, hL, h⟩ := exists_stage (p := p) (N := N) hτ b (acc f) (num f)
      refine ⟨(b ∈ A, L b, fun a ↦ L a b), h.congr (fun a ha ↦ ?_) fun a ha c hc ↦ ?_⟩
      · rcases ha.eq_or_lt with rfl | ha
        · simp [acc]
        · rw [← hA a ha]
          simp [acc, ha.ne]
      · rcases ha.eq_or_lt with rfl | ha <;> rcases hc.eq_or_lt with rfl | hc
        · simp [num]
        · simp [num, hc]
        · simp [num, ha.not_gt]
        · rw [← hL a ha c hc]
          simp [num, ha.ne, hc.ne])
  exact ⟨acc f, num f, hf⟩

end

end Lawvere
