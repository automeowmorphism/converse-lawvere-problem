module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.UnitInterval

@[expose] public section

open unitInterval

namespace Lawvere

variable {X : Type*} [TopologicalSpace X]

/-- The diagonal argument: `f` separates the zeros of the diagonal of `h` from the points whose
section is `1` at all these zeros, so it is not a section of `h`. -/
theorem not_mem_range_of_separates (h : C(X × X, I)) (f : C(X, I))
    (h1 : ∀ x, h (x, x) = 0 → f x = 1) (h0 : ∀ x, (∀ a, h (a, a) = 0 → h (x, a) = 1) → f x = 0) :
    f ∉ Set.range h.curry := by
  rintro ⟨z, hz⟩
  have hz' : ∀ y, h (z, y) = f y := fun y ↦ DFunLike.congr_fun hz y
  have h2 : f z = 0 := h0 z fun a ha ↦ (hz' a).trans (h1 a ha)
  exact zero_ne_one (h2.symm.trans (h1 z ((hz' z).trans h2)))

/-- On a normal space `X`, Hausdorff or not, no jointly continuous `h : X × X → [0,1]` has every
continuous `f : X → [0,1]` as a section `h (x, ·)`. -/
theorem not_exists_universal_of_normal [NormalSpace X] :
    ¬ ∃ h : C(X × X, I), Function.Surjective h.curry := by
  rintro ⟨h, hh⟩
  obtain ⟨f, hf0, hf1, hfI⟩ := exists_continuous_zero_one_of_isClosed
    (s := {x | ∀ a, h (a, a) = 0 → h (x, a) = 1}) (t := {x | h (x, x) = 0})
    (by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
        isClosed_eq (by fun_prop) continuous_const)
    (isClosed_eq (by fun_prop) continuous_const)
    (Set.disjoint_left.2 fun x hx hx' ↦ zero_ne_one (hx'.symm.trans (hx x hx')))
  exact not_mem_range_of_separates h ⟨fun x ↦ ⟨f x, hfI x⟩, by fun_prop⟩
    (fun x hx ↦ Subtype.ext (hf1 hx)) (fun x hx ↦ Subtype.ext (hf0 hx)) (hh _)

/-- On a Lindelöf space `X`, Hausdorff or not, no jointly continuous `h : X × X → [0,1]` has every
continuous `f : X → [0,1]` as a section `h (x, ·)`. -/
theorem not_exists_universal_of_lindelof [LindelofSpace X] :
    ¬ ∃ h : C(X × X, I), Function.Surjective h.curry := by
  rintro ⟨h, hh⟩
  obtain ⟨z, hz⟩ := hh (.const X 0)
  have hA : IsClosed {x | h (x, x) = 0} := isClosed_eq (by fun_prop) continuous_const
  obtain ⟨t, ht, htA, hcov⟩ := hA.isLindelof.elim_nhds_subcover (fun a ↦ {x | h (x, a) < 1})
    fun a (ha : h (a, a) = 0) ↦ (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show h (a, a) < 1 from ha ▸ zero_lt_one)
  have hne : t.Nonempty := by
    obtain ⟨a, ha, -⟩ := Set.mem_iUnion₂.1 (hcov (DFunLike.congr_fun hz z : h (z, z) = 0))
    exact ⟨a, ha⟩
  obtain ⟨a, rfl⟩ := ht.exists_eq_range hne
  let u (x : X) : ℝ := ∑' n, (1 / 2 : ℝ) ^ n * (1 - h (x, a n))
  have hnn (n x) : 0 ≤ (1 / 2 : ℝ) ^ n * (1 - h (x, a n)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (h (x, a n)).2.2)
  have hle (n x) : (1 / 2 : ℝ) ^ n * (1 - h (x, a n)) ≤ (1 / 2) ^ n :=
    mul_le_of_le_one_right (by positivity) (by linarith [(h (x, a n)).2.1])
  have hu : Continuous u := continuous_tsum (fun n ↦ by fun_prop) summable_geometric_two
    fun n x ↦ by rw [Real.norm_of_nonneg (hnn n x)]; exact hle n x
  have hu0 (x) : 0 ≤ u x := tsum_nonneg fun n ↦ hnn n x
  have hupos (x) (hx : h (x, x) = 0) : 0 < u x := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.mem_iUnion₂.1 (hcov hx)
    have hn' : (h (x, a n) : ℝ) < 1 := hn
    exact (Summable.of_nonneg_of_le (hnn · x) (hle · x) summable_geometric_two).tsum_pos
      (hnn · x) n (mul_pos (by positivity) (sub_pos.2 hn'))
  have hd (x) : 0 ≤ (h (x, x) : ℝ) := (h (x, x)).2.1
  have hpos (x) : 0 < u x + h (x, x) := by
    rcases (hd x).eq_or_lt with hx | hx
    · linarith [hupos x (Subtype.ext hx.symm)]
    · linarith [hu0 x]
  refine not_mem_range_of_separates h
    ⟨fun x ↦ ⟨u x / (u x + h (x, x)), div_nonneg (hu0 x) (hpos x).le,
      div_le_one_of_le₀ (by linarith [hd x]) (hpos x).le⟩,
      (hu.div (by fun_prop) fun x ↦ (hpos x).ne').subtype_mk _⟩
    (fun x hx ↦ Subtype.ext ?_) (fun x hx ↦ Subtype.ext ?_) (hh _)
  · simp [hx, (hupos x hx).ne']
  · have : u x = 0 := by simp [u, fun n ↦ hx (a n) (htA _ ⟨n, rfl⟩)]
    simp [this]

end Lawvere
