module

public import ConverseLawvere.CH.Defs
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section

open Filter Topology unitInterval Cardinal

namespace Lawvere.CH

variable {G : ℕ → ℕ → C(Cube, Val)}

theorem mk_continuousMap_blocks_le : #C(Blocks, I) ≤ 𝔠 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Blocks
  have hinj : Function.Injective fun (f : C(Blocks, I)) (n : ℕ) ↦ (f (u n) : ℝ) := by
    intro f g hfg
    refine DFunLike.coe_injective (hu.equalizer f.continuous g.continuous ?_)
    funext n
    exact Subtype.ext (congrFun hfg n)
  calc #C(Blocks, I) ≤ #(ℕ → ℝ) := mk_le_of_injective hinj
    _ = 𝔠 := by simp [Cardinal.mk_real]

/-- Under the continuum hypothesis the step can be repeated through all continuous functions. -/
theorem exists_good_complete (CH : (𝔠 : Cardinal.{0}) = ℵ₁) (h0 : Good G ∅)
    (step : ∀ L : Set Label, L.Countable → Good G L → ∀ p : C(Blocks, I),
      (∀ a ∈ L, ∃ c, Tendsto (fun i ↦ p (a.s i)) atTop (𝓝 c)) →
      ∃ b : Label, b.p = p ∧ Good G (insert b L)) :
    ∃ L : Set Label, Good G L ∧ ∀ p : C(Blocks, I),
      (∀ a ∈ L, ∃ c, Tendsto (fun i ↦ p (a.s i)) atTop (𝓝 c)) → ∃ a ∈ L, a.p = p := by
  classical
  let T := (Cardinal.ord 𝔠).ToType
  obtain ⟨φ, hφ⟩ : ∃ φ : T → C(Blocks, I), Function.Surjective φ := by
    obtain ⟨e⟩ : #C(Blocks, I) ≤ #T := by simpa [T] using mk_continuousMap_blocks_le
    exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩
  have hseg : ∀ t : T, (Set.Iio t).Countable := by
    intro t
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0, ← CH]
    exact (Cardinal.mk_Iio_lt t (by simp [T])).trans_eq (by simp [T])
  -- the new label, if there is one, given the set `L` of earlier labels
  let new : C(Blocks, I) → Set Label → Set Label := fun p L ↦
    if h : ∃ b : Label, b.p = p ∧ Good G (insert b L) then {h.choose} else ∅
  let lab : T → Set Label :=
    wellFounded_lt.fix fun p ih ↦ new (φ p) (⋃ q, ⋃ h : q < p, ih q h)
  let below : T → Set Label := fun p ↦ ⋃ q ∈ Set.Iio p, lab q
  have hlab : ∀ p, lab p = new (φ p) (below p) := fun p ↦ wellFounded_lt.fix_eq _ p
  have hsub : ∀ p L, (new p L).Subsingleton := by
    intro p L
    by_cases h : ∃ b : Label, b.p = p ∧ Good G (insert b L)
    · simp [new, h]
    · simp [new, h]
  have hcount : ∀ p, (below p).Countable := fun p ↦
    (hseg p).biUnion fun q _ ↦ by rw [hlab]; exact (hsub _ _).countable
  have hnew : ∀ p L, Good G L → Good G (new p L ∪ L) := by
    intro p L hL
    by_cases h : ∃ b : Label, b.p = p ∧ Good G (insert b L)
    · have := h.choose_spec.2
      simpa [new, h] using this
    · simpa [new, h] using hL
  have hdir : ∀ S : Set T, (∀ q ∈ S, Good G (lab q ∪ below q)) →
      Good G (⋃ q ∈ S, lab q) := by
    intro S hS
    refine Good.of_finset fun F hF ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, h0⟩
    have hF' : ∀ a ∈ F, ∃ q ∈ S, a ∈ lab q := fun a ha ↦ by simpa using hF ha
    have : Nonempty T := let ⟨a, ha⟩ := hne; let ⟨q, _⟩ := hF' a ha; ⟨q⟩
    choose! f hfS hf using hF'
    obtain ⟨a, ha, hmax⟩ := F.exists_max_image f hne
    refine ⟨lab (f a) ∪ below (f a), fun b hb ↦ ?_, hS _ (hfS a ha)⟩
    rcases (hmax b hb).eq_or_lt with h | h
    · exact Or.inl (h ▸ hf b hb)
    · exact Or.inr (Set.mem_biUnion h (hf b hb))
  have hbelow : ∀ p, Good G (lab p ∪ below p) := by
    intro p
    induction p using WellFoundedLT.induction with
    | _ p ih =>
      have := hdir (Set.Iio p) fun q hq ↦ ih q hq
      rw [hlab]
      exact hnew _ _ this
  refine ⟨⋃ q ∈ Set.univ, lab q, hdir _ fun q _ ↦ hbelow q, fun p' hp ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hφ p'
  have hbp : Good G (below p) := hdir (Set.Iio p) fun q _ ↦ hbelow q
  have hex : ∃ b : Label, b.p = φ p ∧ Good G (insert b (below p)) := by
    refine step _ (hcount p) hbp (φ p) fun a ha ↦ hp a ?_
    simp only [below, Set.mem_iUnion] at ha
    obtain ⟨q, -, hq⟩ := ha
    exact Set.mem_biUnion (Set.mem_univ q) hq
  refine ⟨hex.choose, Set.mem_biUnion (Set.mem_univ p) ?_, hex.choose_spec.1⟩
  rw [hlab]
  simp [new, hex]

end Lawvere.CH
