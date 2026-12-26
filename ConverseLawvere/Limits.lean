module

public import ConverseLawvere.Selection

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere

variable {κ : Type} [LinearOrder κ] {p : κ → C(Blocks, I)} {τ : κ → Set Ground}
  {N : κ → ∀ n, Name n} {S : κ → κ → ∀ n, Set (Set {y : Ground // y.1 < n + 1})}
  {A : Set κ} {L : κ → κ → I}

/-- Later labels impose new conditions near an earlier label `a`. A point can be changed to satisfy
them without changing the value of an earlier function `p c`. -/
theorem exists_near_of_near
    (hτ : ∀ a b, a ≠ b → ∀ᶠ n in atTop, cut n (τ a) ≠ cut n (τ b))
    (hS : ∀ c a n x y, (∀ j ∈ S c a n, x j = y j) → p c ⟨n, N a n, x⟩ = p c ⟨n, N a n, y⟩)
    (hSτ : ∀ b, ∀ a < b, ∀ c < b, ∀ᶠ n in atTop, cut n (τ b) ∉ S c a n)
    {T : Set κ} (hT : IsLowerSet T) {a c : κ} (ha : a ∈ T) (hc : c ∈ T) (k : ℕ) (F : Finset κ) :
    ∃ k', ∀ d ∈ near p τ N (A ∩ T) L a k' F, ∃ d' ∈ near p τ N A L a k F, p c d' = p c d := by
  classical
  have hlt : ∀ b ∉ T, ∀ e ∈ T, e < b := fun b hb e he ↦ not_le.1 fun h ↦ hb (hT h he)
  have h1 : ∀ᶠ n in atTop, ∀ b ∈ F, ∀ e ∈ F, (b ≠ e → cut n (τ b) ≠ cut n (τ e)) ∧
      (b ∉ T → cut n (τ b) ∉ S c a n ∧ (e ∈ T → cut n (τ b) ∉ S e a n)) := by
    refine (Finset.eventually_all F).2 fun b _ ↦ (Finset.eventually_all F).2 fun e _ ↦ ?_
    refine (eventually_imp_distrib_left.2 (hτ b e)).and (eventually_imp_distrib_left.2 fun hb ↦ ?_)
    refine (hSτ b a (hlt b hb a ha) c (hlt b hb c hc)).and
      (eventually_imp_distrib_left.2 fun he ↦ ?_)
    exact hSτ b a (hlt b hb a ha) e (hlt b hb e he)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h1
  refine ⟨max k k₀, ?_⟩
  rintro ⟨n, m, x⟩ ⟨hn, hm, hd⟩
  change m = N a n at hm
  subst hm
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  replace h1 := hk₀ n ((le_max_right _ _).trans hn)
  have hle : (1 : ℝ) / ((max k k₀ : ℕ) + 1) ≤ 1 / (k + 1) :=
    Nat.one_div_le_one_div (le_max_left _ _)
  let x' : Block n := fun j ↦ if h : ∃ b ∈ F, b ∉ T ∧ cut n (τ b) = j then
    (L h.choose a, L a h.choose) else x j
  have hx' : ∀ j, (∀ b ∈ F, b ∉ T → cut n (τ b) ≠ j) → x' j = x j := by
    intro j hj
    have h : ¬ ∃ b ∈ F, b ∉ T ∧ cut n (τ b) = j := by
      rintro ⟨b, hb, hbT, h⟩
      exact hj b hb hbT h
    simp [x', h]
  refine ⟨⟨n, N a n, x'⟩, ⟨hkn, rfl, fun b hb hbA ↦ ?_⟩, hS c a n _ _ fun j hj ↦ hx' j ?_⟩
  · by_cases hbT : b ∈ T
    · obtain ⟨h2, h3⟩ := hd b hb ⟨hbA, hbT⟩
      have h4 : val ⟨n, N a n, x'⟩ (τ b) = val ⟨n, N a n, x⟩ (τ b) := by
        refine hx' _ fun e he heT ↦ (h1 e he b hb).1 ?_
        rintro rfl
        exact heT hbT
      have h5 : p b ⟨n, N a n, x'⟩ = p b ⟨n, N a n, x⟩ := by
        refine hS b a n _ _ fun j hj ↦ hx' j fun e he heT h ↦ ?_
        exact ((h1 e he b hb).2 heT).2 hbT (h ▸ hj)
      rw [h4, h5]
      exact ⟨h2.trans_le hle, fun h ↦ (h3 h).trans_le hle⟩
    · have h : ∃ e ∈ F, e ∉ T ∧ cut n (τ e) = cut n (τ b) := ⟨b, hb, hbT, rfl⟩
      have h2 : h.choose = b := by
        by_contra h3
        exact (h1 _ h.choose_spec.1 b hb).1 h3 h.choose_spec.2.2
      have h4 : val ⟨n, N a n, x'⟩ (τ b) = (L b a, L a b) := by
        change x' _ = _
        simp only [x', h, dite_true, h2]
      refine ⟨?_, fun h5 ↦ absurd (hT h5 ha) hbT⟩
      rw [h4, dist_self]
      positivity
  · rintro b hb hbT rfl
    exact ((h1 b hb b hb).2 hbT).1 hj

theorem tendsto_approach {f : Blocks → I} {a : κ} {c : I} :
    Tendsto f (approach p τ N A L a) (𝓝 c) ↔
      ∀ ε > 0, ∃ k F, ∀ d ∈ near p τ N A L a k F, dist (f d) c < ε := by
  simp only [Metric.tendsto_nhds, Filter.Eventually, mem_approach]
  rfl

theorem tendsto_val {a b : κ} (hb : b ∈ A) :
    Tendsto (fun d ↦ val d (τ b)) (approach p τ N A L a) (𝓝 (L b a, L a b)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ mem_approach.2 ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact ⟨k, {b}, fun d hd ↦ ((hd.2.2 b (Finset.mem_singleton_self b) hb).1).trans hk⟩

/-- The selected functions and the limits of all functions along the filters of their labels. -/
theorem exists_selection [WellFoundedLT κ]
    (hS : ∀ c a n x y, (∀ j ∈ S c a n, x j = y j) → p c ⟨n, N a n, x⟩ = p c ⟨n, N a n, y⟩)
    (hS' : ∀ c a n, cut n (τ a) ∈ S c a n)
    (hSτ : ∀ b, ∀ a < b, ∀ c < b, ∀ᶠ n in atTop, cut n (τ b) ∉ S c a n) :
    ∃ (A : Set κ) (L : κ → κ → I), (∀ a ∈ A, (approach p τ N A L a).NeBot ∧
      ∀ b ∈ A, Tendsto (p b) (approach p τ N A L a) (𝓝 (L b a))) ∧
      ∀ b, (∀ a ∈ A, ∃ c, Tendsto (p b) (approach p τ N A L a) (𝓝 c)) → b ∈ A := by
  have hlt : ∀ a b, a < b → ∀ᶠ n in atTop, cut n (τ b) ≠ cut n (τ a) := fun a b hab ↦
    (hSτ b a hab a hab).mono fun n hn h ↦ hn (h ▸ hS' a a n)
  have hτ : ∀ a b, a ≠ b → ∀ᶠ n in atTop, cut n (τ a) ≠ cut n (τ b) := by
    intro a b hab
    rcases hab.lt_or_gt with h | h
    · exact (hlt a b h).mono fun _ ↦ Ne.symm
    · exact hlt b a h
  obtain ⟨A, L, hAL⟩ := exists_stages (p := p) (N := N) hτ
  refine ⟨A, L, fun a ha ↦ ⟨⟨fun h ↦ ?_⟩, fun b hb ↦ ?_⟩, fun b hb ↦ ?_⟩
  · obtain ⟨k, F, hkF⟩ := mem_approach.1 (empty_mem_iff_bot.2 h)
    obtain ⟨k', hk'⟩ := exists_near_of_near (A := A) (L := L) hτ hS hSτ (IsLowerSet.Iic a)
      (Set.mem_Iic.2 le_rfl) (Set.mem_Iic.2 le_rfl) k F
    obtain ⟨d, hd⟩ := (hAL a).col ha k' F
    obtain ⟨d', hd', -⟩ := hk' d hd
    exact hkF hd'
  · rcases le_or_gt b a with hba | hab
    · refine tendsto_approach.2 fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      exact ⟨k, {b}, fun d hd ↦ ((hd.2.2 b (Finset.mem_singleton_self b) hb).2 hba).trans hk⟩
    · exact ((hAL b).row hb a ha hab).mono_left
        (iInf_mono fun i ↦ principal_mono.2 (near_subset Set.inter_subset_left le_rfl subset_rfl))
  · by_contra hbA
    obtain ⟨a, ha, hab, h⟩ := (hAL b).reject hbA
    obtain ⟨c, hc⟩ := hb a ha
    refine h c (tendsto_approach.2 fun ε hε ↦ ?_)
    obtain ⟨k, F, hkF⟩ := tendsto_approach.1 hc ε hε
    obtain ⟨k', hk'⟩ := exists_near_of_near (A := A) (L := L) hτ hS hSτ (IsLowerSet.Iic b)
      (Set.mem_Iic.2 hab.le) (Set.mem_Iic.2 le_rfl) k F
    refine ⟨k', F, fun d hd ↦ ?_⟩
    have hA : A ∩ Set.Iio b = A ∩ Set.Iic b := by
      ext e
      refine and_congr_right fun he ↦ ⟨fun h ↦ le_of_lt h, fun h ↦ lt_of_le_of_ne h ?_⟩
      rintro rfl
      exact hbA he
    obtain ⟨d', hd', h1⟩ := hk' d (hA ▸ hd)
    rw [← h1]
    exact hkF d' hd'

end Lawvere
