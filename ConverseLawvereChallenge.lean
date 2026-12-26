module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

open Cardinal

namespace Lawvere

variable {X : Type*} [TopologicalSpace X]

/-- On a normal space `X`, Hausdorff or not, no jointly continuous `h : X × X → [0,1]` has every
continuous `f : X → [0,1]` as a section `h (x, ·)`. -/
theorem not_exists_universal_of_normal [NormalSpace X] :
    ¬ ∃ h : C(X × X, unitInterval), Function.Surjective h.curry := by
  sorry

/-- On a Lindelöf space `X`, Hausdorff or not, no jointly continuous `h : X × X → [0,1]` has every
continuous `f : X → [0,1]` as a section `h (x, ·)`. -/
theorem not_exists_universal_of_lindelof [LindelofSpace X] :
    ¬ ∃ h : C(X × X, unitInterval), Function.Surjective h.curry := by
  sorry

/-- Some completely regular Hausdorff space `X` has a jointly continuous `h : X × X → [0,1]` with
every continuous `f : X → [0,1]` as a section `h (x, ·)`. So `h.curry` is a continuous surjection
from `X` onto `C(X, [0,1])`. -/
theorem exists_universal : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
    ∃ h : C(X × X, unitInterval), Function.Surjective h.curry := by
  sorry

/-- Under the continuum hypothesis, some locally compact space `X` that is not Hausdorff has a
jointly continuous `h : X × X → [0,1]` with every continuous `f : X → [0,1]` as a section
`h (x, ·)`. So `h.curry` is a continuous surjection from `X` onto `C(X, [0,1])`. -/
theorem CH.exists_universal_of_continuum_eq_aleph_one (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (X : Type) (_ : TopologicalSpace X), LocallyCompactSpace X ∧ ¬ T2Space X ∧
      ∃ h : C(X × X, unitInterval), Function.Surjective h.curry := by
  sorry

end Lawvere
