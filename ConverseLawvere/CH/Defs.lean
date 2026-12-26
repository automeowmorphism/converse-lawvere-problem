module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere.CH

/-- The Hilbert cube. -/
abbrev Cube := ℕ → I

/-- A value for a row together with a value for a column that may still depend on the point. -/
abbrev Val := I × C(Cube, I)

/-- Countably many blocks, each a copy of the Hilbert cube. -/
abbrev Blocks := ℕ × Cube

/-- The function on `Blocks × Blocks` coded by `G`: the later of the two blocks decides. -/
def pairing (G : ℕ → ℕ → C(Cube, Val)) (s t : Blocks) : I :=
  if s.1 = t.1 then s.2 0
  else if t.1 < s.1 then (G s.1 t.1 t.2).1
  else (G t.1 s.1 s.2).2 t.2

/-- A sequence of points in later and later blocks, with the function that it represents. -/
structure Label where
  s : ℕ → Blocks
  mono : StrictMono fun i ↦ (s i).1
  p : C(Blocks, I)

variable (G : ℕ → ℕ → C(Cube, Val))

/-- Block `n` realizes the targets `g` on the blocks before `N` and `γ` along the labels in `F`,
up to `ε`. -/
def Realizes (F : Finset Label) (γ : Label → Val) (g : ℕ → C(Cube, Val)) (N : ℕ) (ε : ℝ)
    (n : ℕ) : Prop :=
  (∀ m < N, dist (G n m) (g m) < ε) ∧ ∀ a ∈ F, ∀ i, (a.s i).1 ≠ n ∧
    (N ≤ (a.s i).1 → (a.s i).1 < n → dist (G n (a.s i).1 (a.s i).2) (γ a) < ε) ∧
    (n < (a.s i).1 → ∀ y, dist (G (a.s i).1 n y).1 (a.p (n, y)) < ε ∧
      dist ((G (a.s i).1 n y).2 (a.s i).2) (γ a).1 < ε)

/-- The conditions on a set of labels that are kept during the recursion. -/
structure Good (L : Set Label) : Prop where
  disjoint : ∀ a ∈ L, ∀ b ∈ L, ∀ i j, a.s i = b.s j → a = b
  realizes : ∀ F : Finset Label, ↑F ⊆ L → ∀ γ g N ε, 0 < ε → ∃ᶠ n in atTop, Realizes G F γ g N ε n
  row : ∀ a ∈ L, ∀ m, TendstoUniformly (fun i y ↦ (G (a.s i).1 m y).1) (fun y ↦ a.p (m, y)) atTop
  col : ∀ a ∈ L, ∀ m, ∃ q : C(Cube, I),
    TendstoUniformly (fun i y ↦ (G (a.s i).1 m y).2 (a.s i).2) q atTop
  pair : ∀ a ∈ L, ∀ b ∈ L, ∃ c, Tendsto (fun ij : ℕ × ℕ ↦ pairing G (a.s ij.1) (b.s ij.2))
    (atTop ×ˢ atTop) (𝓝 c)

variable {G}

theorem Good.of_finset {L : Set Label}
    (h : ∀ F : Finset Label, ↑F ⊆ L → ∃ L', ↑F ⊆ L' ∧ Good G L') : Good G L := by
  classical
  have h2 : ∀ a ∈ L, ∀ b ∈ L, ∃ L', a ∈ L' ∧ b ∈ L' ∧ Good G L' := by
    intro a ha b hb
    obtain ⟨L', hL', hg⟩ := h {a, b} (by simp [Set.insert_subset_iff, ha, hb])
    exact ⟨L', hL' (by simp), hL' (by simp), hg⟩
  refine ⟨fun a ha b hb ↦ ?_, fun F hF ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha b hb ↦ ?_⟩
  · obtain ⟨L', ha', hb', hg⟩ := h2 a ha b hb
    exact hg.disjoint a ha' b hb'
  · obtain ⟨L', hF', hg⟩ := h F hF
    exact hg.realizes F hF'
  · obtain ⟨L', ha', -, hg⟩ := h2 a ha a ha
    exact hg.row a ha'
  · obtain ⟨L', ha', -, hg⟩ := h2 a ha a ha
    exact hg.col a ha'
  · obtain ⟨L', ha', hb', hg⟩ := h2 a ha b hb
    exact hg.pair a ha' b hb'

theorem exists_good_empty : ∃ G : ℕ → ℕ → C(Cube, Val), Good G ∅ := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (ℕ → C(Cube, Val))
  refine ⟨fun n ↦ u n.unpair.1, by simp, fun F hF γ g N ε hε ↦ ?_, by simp, by simp, by simp⟩
  have hopen : IsOpen {f : ℕ → C(Cube, Val) | ∀ m < N, dist (f m) (g m) < ε} := by
    have : {f : ℕ → C(Cube, Val) | ∀ m < N, dist (f m) (g m) < ε} =
        ⋂ m ∈ Finset.range N, {f | dist (f m) (g m) < ε} := by ext; simp
    rw [this]
    exact isOpen_biInter_finset fun m _ ↦ isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨k, hk⟩ := hu.exists_mem_open hopen ⟨g, fun m _ ↦ by simpa using hε⟩
  refine frequently_atTop.2 fun M ↦ ⟨Nat.pair k M, Nat.right_le_pair k M, ?_, fun a ha ↦ ?_⟩
  · simpa using hk
  · exact absurd (hF ha) (by simp)

end Lawvere.CH
