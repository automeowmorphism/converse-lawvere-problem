module

public import ConverseLawvere.Space

@[expose] public section

open Filter Topology unitInterval Cardinal

namespace Lawvere

/-- Some completely regular Hausdorff space `X` has a jointly continuous `h : X × X → [0,1]` with
every continuous `f : X → [0,1]` as a section `h (x, ·)`. So `h.curry` is a continuous surjection
from `X` onto `C(X, [0,1])`. -/
theorem exists_universal : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
    ∃ h : C(X × X, I), Function.Surjective h.curry := by
  obtain ⟨g, t, w, hg, ht⟩ := exists_reading
  let κ := (#C(Blocks, I)).ord.ToType
  obtain ⟨e⟩ : Nonempty (κ ≃ C(Blocks, I)) := Cardinal.eq.1 (by simp [κ])
  have hκ : ∀ b : κ, #(Set.Iio b) < #(Set Ground) := fun b ↦
    ((mk_Iio_lt b (by simp [κ])).trans_eq (by simp [κ])).trans_le mk_continuousMap_le
  obtain ⟨τ, S, hS, hS', hSτ⟩ := exists_labels hκ e w
  obtain ⟨A, L, hA, hA'⟩ := exists_selection (N := fun a ↦ w (e a) (τ a)) hS hS' hSτ
  have hlt : ∀ a b, a < b → ∀ᶠ n in atTop, w (e b) (τ b) n ≠ w (e a) (τ a) n := fun a b hab ↦
    (hSτ b a hab a hab).mono fun n hn h ↦ hn (by
      rw [← ht (e b), h, ht]
      exact hS' a a n)
  refine ⟨_, _, t35Space (fun a b hab ↦ ?_) fun a ha ↦ (hA a ha).2,
    exists_universal_of_selection (fun a n ↦ hg (e a) (τ a) n) (fun a n ↦ ht (e a) (τ a) n)
      e.surjective hA hA'⟩
  rcases hab.lt_or_gt with h | h
  · exact (hlt a b h).mono fun _ ↦ Ne.symm
  · exact hlt b a h

end Lawvere
