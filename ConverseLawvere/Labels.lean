module

public import ConverseLawvere.Levels
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.Pi

@[expose] public section

open Filter Topology unitInterval Cardinal Uniformity

namespace Lawvere

/-- Choices along a well-order: each choice only has to fit the earlier ones. -/
theorem exists_forall_of_step {κ Q : Type*} [LinearOrder κ] [WellFoundedLT κ] [Nonempty Q]
    (C : κ → (κ → Q) → Prop) (hC : ∀ b f g, (∀ a ≤ b, f a = g a) → C b f → C b g)
    (h : ∀ b f, ∃ q, C b (Function.update f b q)) : ∃ f, ∀ b, C b f := by
  classical
  choose step hstep using h
  let ext (b : κ) (ih : ∀ a, a < b → Q) : κ → Q :=
    fun a ↦ if h : a < b then ih a h else Classical.arbitrary Q
  let f : κ → Q := wellFounded_lt.fix fun b ih ↦ step b (ext b ih)
  have hf (b) : f b = step b (ext b fun a _ ↦ f a) := wellFounded_lt.fix_eq _ b
  refine ⟨f, fun b ↦ hC b _ _ (fun a ha ↦ ?_) (hstep b (ext b fun a _ ↦ f a))⟩
  rcases ha.eq_or_lt with rfl | ha
  · rw [Function.update_self, ← hf]
  · rw [Function.update_of_ne ha.ne]
    simp [ext, ha]

/-- A continuous function on a cube depends on countably many coordinates. -/
theorem exists_countable_support {J : Type*} (u : C(J → I × I, I)) :
    ∃ P : Set J, P.Countable ∧ ∀ x y, (∀ j ∈ P, x j = y j) → u x = u y := by
  have h : ∀ k : ℕ, ∃ P : Set J, P.Finite ∧ ∀ x y, (∀ j ∈ P, x j = y j) →
      dist (u x) (u y) < 1 / (k + 1) := by
    intro k
    have h1 := CompactSpace.uniformContinuous_of_continuous u.continuous
      (Metric.dist_mem_uniformity (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))
    rw [mem_map, Pi.uniformity, mem_iInf] at h1
    obtain ⟨P, hP, V, hV, hPV⟩ := h1
    refine ⟨P, hP, fun x y hxy ↦ ?_⟩
    have h2 : (x, y) ∈ ⋂ i, V i := by
      refine Set.mem_iInter.2 fun i ↦ ?_
      obtain ⟨W, hW, hWV⟩ := mem_comap.1 (hV i)
      refine hWV ?_
      simp only [Set.mem_preimage, hxy i i.2]
      exact refl_mem_uniformity hW
    rw [← hPV] at h2
    exact h2
  choose P hP hu using h
  refine ⟨⋃ k, P k, Set.countable_iUnion fun k ↦ (hP k).countable, fun x y hxy ↦ ?_⟩
  refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rw [zero_add]
  exact (hu k x y fun j hj ↦ hxy j (Set.mem_iUnion.2 ⟨k, hj⟩)).trans hk

/-- Labels `τ b` for the functions `p b`, such that `τ b` eventually avoids the coordinates that
matter to earlier functions on the blocks of earlier labels. -/
theorem exists_labels {κ : Type} [LinearOrder κ] [WellFoundedLT κ]
    (hκ : ∀ b : κ, #(Set.Iio b) < #(Set Ground)) (p : κ → C(Blocks, I))
    (w : C(Blocks, I) → Set Ground → ∀ n, Name n) :
    ∃ (τ : κ → Set Ground) (S : κ → κ → ∀ n, Set (Set {y : Ground // y.1 < n + 1})),
      (∀ c a n x y, (∀ j ∈ S c a n, x j = y j) →
        p c ⟨n, w (p a) (τ a) n, x⟩ = p c ⟨n, w (p a) (τ a) n, y⟩) ∧
      (∀ c a n, cut n (τ a) ∈ S c a n) ∧
      ∀ b, ∀ a < b, ∀ c < b, ∀ᶠ n in atTop, cut n (τ b) ∉ S c a n := by
  choose P hP hPu using fun (c a : κ) (s : Set Ground) (n : ℕ) ↦ exists_countable_support
    (⟨fun x ↦ p c ⟨n, w (p a) s n, x⟩,
      (p c).continuous.comp (continuous_sigmaMk.comp (by fun_prop))⟩ : C(Block n, I))
  obtain ⟨τ, hτ⟩ := exists_forall_of_step (κ := κ) (Q := Set Ground)
    (fun b τ ↦ ∀ a < b, ∀ c < b, ∀ᶠ n in atTop,
      cut n (τ b) ∉ insert (cut n (τ a)) (P c a (τ a) n))
    (fun b f g hfg h a ha c hc ↦ by
      rw [← hfg a ha.le, ← hfg b le_rfl]
      exact h a ha c hc)
    (fun b f ↦ by
      by_contra! H
      have hsub : (Set.univ : Set (Set Ground)) ⊆ ⋃ q : Set.Iio b × Set.Iio b,
          {s | ∃ᶠ n in atTop, cut n s ∈ insert (cut n (f q.1)) (P q.2 q.1 (f q.1) n)} := by
        intro s _
        obtain ⟨a, ha, c, hc, h⟩ := H s
        rw [Function.update_self, Function.update_of_ne ha.ne] at h
        exact Set.mem_iUnion.2 ⟨(⟨a, ha⟩, ⟨c, hc⟩), h⟩
      have h1 : #(Set Ground) ≤ #(Set.Iio b) * #(Set.Iio b) * 𝔠 := by
        rw [← mk_univ]
        refine (mk_le_mk_of_subset hsub).trans (mk_iUnion_le_sum_mk.trans ?_)
        refine (sum_le_sum _ (fun _ ↦ 𝔠) fun q ↦ mk_frequently_le _ fun n ↦
          (hP _ _ _ n).insert _).trans ?_
        simp
      have h2 : ℵ₀ ≤ #(Set Ground) := aleph0_le_continuum.trans continuum_lt.le
      exact h1.not_gt (mul_lt_of_lt h2 (mul_lt_of_lt h2 (hκ b) (hκ b)) continuum_lt))
  exact ⟨τ, fun c a n ↦ insert (cut n (τ a)) (P c a (τ a) n),
    fun c a n x y h ↦ hPu c a (τ a) n x y fun j hj ↦ h j (Set.mem_insert_of_mem _ hj),
    fun c a n ↦ Set.mem_insert _ _, hτ⟩

end Lawvere
