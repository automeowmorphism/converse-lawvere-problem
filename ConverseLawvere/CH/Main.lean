module

public import ConverseLawvere.CH.Recursion
public import ConverseLawvere.CH.Space
public import ConverseLawvere.CH.Step

@[expose] public section

open Cardinal Filter

namespace Lawvere.CH

/-- Under the continuum hypothesis, some locally compact space `X` that is not Hausdorff has a
jointly continuous `h : X × X → [0,1]` with every continuous `f : X → [0,1]` as a section
`h (x, ·)`. So `h.curry` is a continuous surjection from `X` onto `C(X, [0,1])`. -/
theorem exists_universal_of_continuum_eq_aleph_one (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (X : Type) (_ : TopologicalSpace X), LocallyCompactSpace X ∧ ¬ T2Space X ∧
      ∃ h : C(X × X, unitInterval), Function.Surjective h.curry := by
  obtain ⟨G, h0⟩ := exists_good_empty
  obtain ⟨L, hL, hc⟩ := exists_good_complete CH h0 fun L hLc hL p hp ↦ hL.exists_insert hLc p hp
  refine ⟨Pt L, inferInstance, inferInstance, fun hT ↦ ?_, hL.exists_space hc⟩
  obtain ⟨a, ha, -⟩ := hc (.const _ 0) fun a _ ↦ ⟨0, tendsto_const_nhds⟩
  simpa using (Pt.term_specializes ⟨a, ha⟩ 0).eq

end Lawvere.CH
