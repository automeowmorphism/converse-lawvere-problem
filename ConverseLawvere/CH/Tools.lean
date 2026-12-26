module

public import ConverseLawvere.CH.Defs
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Real.Cardinality
public import TauCeti.Analysis.Convex.SchauderFixedPoint

@[expose] public section

open Filter Topology unitInterval

namespace Lawvere.CH

instance : TietzeExtension I :=
  .of_retract ⟨Subtype.val, continuous_subtypeVal⟩ ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
    (by ext x; simp)

theorem exists_eq_on_finite {S : Set Cube} (hS : S.Finite) (w : Cube → Val) :
    ∃ g : C(Cube, Val), ∀ x ∈ S, g x = w x := by
  have : Finite S := hS
  obtain ⟨g₁, h₁⟩ := ContinuousMap.exists_restrict_eq (Y := I) hS.isClosed
    ⟨fun x : S ↦ (w x).1, continuous_of_discreteTopology⟩
  have hc : Continuous fun z : ↥(S ×ˢ (Set.univ : Set Cube)) ↦ (w z.1.1).2 z.1.2 := by
    have h : Continuous fun z : S × Cube ↦ (w z.1).2 z.2 := by
      have h' : Continuous fun x : S ↦ (w x).2 := continuous_of_discreteTopology
      exact (h'.comp continuous_fst).eval continuous_snd
    exact h.comp (f := fun z : ↥(S ×ˢ (Set.univ : Set Cube)) ↦ ((⟨z.1.1, z.2.1⟩ : S), z.1.2))
      (by fun_prop)
  obtain ⟨g₂, h₂⟩ := ContinuousMap.exists_restrict_eq (Y := I) (hS.isClosed.prod isClosed_univ)
    ⟨_, hc⟩
  refine ⟨g₁.prodMk g₂.curry, fun x hx ↦ Prod.ext ?_ ?_⟩
  · exact DFunLike.congr_fun h₁ ⟨x, hx⟩
  · ext1 u
    exact DFunLike.congr_fun h₂ ⟨(x, u), hx, trivial⟩

/-- Values can be prescribed at finitely many points of every block. -/
theorem exists_eq_on_blocks {P : Set Blocks} (hP : ∀ m, {y | (m, y) ∈ P}.Finite)
    (v : Blocks → Val) : ∃ g : ℕ → C(Cube, Val), ∀ d ∈ P, g d.1 d.2 = v d := by
  choose g hg using fun m ↦ exists_eq_on_finite (hP m) fun y ↦ v (m, y)
  exact ⟨g, fun d hd ↦ hg d.1 d.2 hd⟩

/-- Brouwer's theorem for the first `K` coordinates of the Hilbert cube. -/
theorem exists_coord_eq (K : ℕ) (f : ℕ → C(Cube, I)) : ∃ x : Cube, ∀ i < K, x i = f i x := by
  let C : Set (Fin K → ℝ) := Set.Icc 0 1
  let e : C → Cube := fun z i ↦ if h : i < K then ⟨z.1 ⟨i, h⟩, z.2.1 _, z.2.2 _⟩ else 0
  have he : Continuous e := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : i < K
    · simp only [e, h, dite_true]
      exact Continuous.subtype_mk ((continuous_apply _).comp continuous_subtypeVal) _
    · simp only [e, h, dite_false]
      fun_prop
  let φ : C(C, C) := ⟨fun z ↦ ⟨fun i ↦ f i (e z), fun i ↦ (f i (e z)).2.1, fun i ↦ (f i (e z)).2.2⟩,
    by fun_prop⟩
  obtain ⟨z, hz⟩ := TauCeti.schauderFixedPoint_compactConvex (C := C) isCompact_Icc
    (convex_Icc 0 1) ⟨0, by simp [C]⟩ φ
  refine ⟨e z, fun i hi ↦ Subtype.ext ?_⟩
  have := congrFun (congrArg Subtype.val hz) ⟨i, hi⟩
  simp only [e, hi, dite_true]
  exact this.symm

theorem exists_notMem_of_countable {S : Set I} (hS : S.Countable) : ∃ c, c ∉ S := by
  by_contra! h
  have : (Set.univ : Set I).Countable := hS.mono fun c _ ↦ h c
  have h1 := this.image Subtype.val
  rw [Set.image_univ, Subtype.range_coe, Cardinal.Real.Icc_countable_iff] at h1
  norm_num at h1

end Lawvere.CH
