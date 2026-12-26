module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section

open Filter Topology unitInterval Cardinal

namespace Lawvere

/-- Sets of rapidly growing size: `ℕ`, its power set, and so on. -/
def Big : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (Big n)

theorem mk_big_succ (n : ℕ) : #(Big (n + 1)) = 2 ^ #(Big n) := mk_set

theorem mk_big_mono : Monotone fun n ↦ #(Big n) :=
  monotone_nat_of_le_succ fun n ↦ by rw [mk_big_succ]; exact (cantor _).le

theorem aleph0_le_big (n : ℕ) : ℵ₀ ≤ #(Big n) := by
  simpa [Big] using mk_big_mono (Nat.zero_le n)

theorem continuum_le_big (n : ℕ) : 𝔠 ≤ #(Big (n + 1)) := by
  rw [mk_big_succ, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero (aleph0_le_big n)

theorem continuum_power_big (n : ℕ) : 𝔠 ^ #(Big n) = #(Big (n + 1)) := by
  rw [← two_power_aleph0, ← power_mul, aleph0_mul_eq (aleph0_le_big n), mk_big_succ]

theorem mk_level_le {Z : Type} (r : Z → ℕ) (n : ℕ) {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (h : ∀ i < n, #{z | r z = i} ≤ κ) : #{z | r z < n} ≤ κ := by
  have h1 : {z | r z < n} = ⋃ i : Fin n, {z | r z = i} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hz ↦ ⟨⟨_, hz⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [h1]
  refine mk_iUnion_le_sum_mk.trans
    ((sum_le_sum (ι := Fin n) _ (fun _ ↦ κ) fun i ↦ h i i.2).trans ?_)
  rw [sum_const']
  exact (mul_le_mul_left ((mk_le_aleph0).trans hκ) κ).trans_eq (mul_eq_self hκ)

/-- A label is a subset of `Ground`. -/
abbrev Ground := Σ n, Big n

/-- The part of a label that is visible at level `n`. -/
def cut (n : ℕ) (s : Set Ground) : Set {y : Ground // y.1 < n + 1} := Subtype.val ⁻¹' s

theorem cut_eq_of_le {m n : ℕ} (h : m ≤ n) {s t : Set Ground} (hst : cut n s = cut n t) :
    cut m s = cut m t := by
  ext ⟨y, hy⟩
  exact Set.ext_iff.1 hst ⟨y, hy.trans_le (by omega)⟩

theorem mk_cut_le (n : ℕ) : #(Set {y : Ground // y.1 < n + 1}) ≤ #(Big (n + 1)) := by
  rw [mk_set, mk_big_succ]
  refine power_le_power_left two_ne_zero (mk_level_le Sigma.fst _ (aleph0_le_big n) fun i hi ↦ ?_)
  refine le_trans ?_ (mk_big_mono (Nat.lt_succ_iff.1 hi))
  refine mk_le_of_surjective (f := fun b : Big i ↦ (⟨⟨i, b⟩, rfl⟩ : {z : Ground | z.1 = i})) ?_
  rintro ⟨⟨_, b⟩, rfl⟩
  exact ⟨b, rfl⟩

/-- Only few labels meet given countable sets at infinitely many levels. -/
theorem mk_frequently_le (P : ∀ n, Set (Set {y : Ground // y.1 < n + 1}))
    (hP : ∀ n, (P n).Countable) : #{s | ∃ᶠ n in atTop, cut n s ∈ P n} ≤ 𝔠 := by
  have hc : Countable (Σ n, P n) := by
    have := fun n ↦ (hP n).to_subtype
    infer_instance
  have hinj : Function.Injective fun (s : {s | ∃ᶠ n in atTop, cut n s ∈ P n}) ↦
      {q : Σ n, P n | q.2.1 = cut q.1 s.1} := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    refine Subtype.ext (Set.ext fun y ↦ ?_)
    obtain ⟨n, hn, hsn⟩ := frequently_atTop.1 hs y.1
    have h1 : cut n s = cut n t := (Set.ext_iff.1 hst ⟨n, _, hsn⟩).1 rfl
    exact Set.ext_iff.1 h1 ⟨y, Nat.lt_succ_of_le hn⟩
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

/-- The names of the blocks at level `n`. -/
def Name (n : ℕ) : Type := Big (n + 2)

instance (n : ℕ) : TopologicalSpace (Name n) := ⊥

instance (n : ℕ) : DiscreteTopology (Name n) := ⟨rfl⟩

/-- A block at level `n`: a cube with two coordinates for every label cut at level `n`. -/
abbrev Block (n : ℕ) := Set {y : Ground // y.1 < n + 1} → I × I

/-- All blocks. -/
abbrev Blocks := Σ n, Name n × Block n

theorem mk_block_level_le (i : ℕ) : #{d : Blocks | d.1 = i} ≤ #(Big (i + 2)) := by
  have h : #(Name i × Block i) ≤ #(Big (i + 2)) := by
    rw [mk_prod, lift_id, lift_id]
    refine (mul_le_mul' le_rfl ?_).trans_eq (mul_eq_self (aleph0_le_big _))
    rw [← power_def, mk_prod, lift_id, mk_unitInterval, continuum_mul_self]
    exact (power_le_power_left continuum_ne_zero (mk_cut_le i)).trans_eq
      (continuum_power_big (i + 1))
  refine le_trans (mk_le_of_surjective (f := fun b : Name i × Block i ↦
    (⟨⟨i, b⟩, rfl⟩ : {z : Blocks | z.1 = i})) ?_) h
  rintro ⟨⟨_, b⟩, rfl⟩
  exact ⟨b, rfl⟩

theorem mk_continuousMap_le : #C(Blocks, I) ≤ #(Set Ground) := by
  have h1 : #Blocks ≤ #Ground := by
    rw [mk_sigma]
    refine (sum_le_sum _ (fun n ↦ #(Big (n + 2))) fun n ↦ ?_).trans ?_
    · refine le_trans (mk_le_of_injective (f := fun b : Name n × Block n ↦
        (⟨⟨n, b⟩, rfl⟩ : {z : Blocks | z.1 = n})) ?_) (mk_block_level_le n)
      intro b c h
      simpa using h
    · rw [← mk_sigma]
      refine mk_le_of_injective (f := fun q : Σ n, Big (n + 2) ↦ (⟨q.1 + 2, q.2⟩ : Ground)) ?_
      rintro ⟨n, b⟩ ⟨m, c⟩ h
      simp only [Sigma.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl : n = m := by omega
      simpa using h2
  have h2 : ℵ₀ ≤ #Ground := (aleph0_le_big 0).trans
    (mk_le_of_injective (f := fun b ↦ (⟨0, b⟩ : Ground)) fun b c h ↦ by simpa using h)
  calc #C(Blocks, I) ≤ #(Blocks → I) := mk_le_of_injective DFunLike.coe_injective
    _ = 𝔠 ^ #Blocks := by rw [← power_def, mk_unitInterval]
    _ ≤ 𝔠 ^ #Ground := power_le_power_left continuum_ne_zero h1
    _ = #(Set Ground) := by rw [← two_power_aleph0, ← power_mul, aleph0_mul_eq h2, mk_set]

theorem continuum_lt : 𝔠 < #(Set Ground) := by
  rw [mk_set]
  refine lt_of_le_of_lt ((continuum_le_big 0).trans ?_) (cantor _)
  exact mk_le_of_injective (f := fun b ↦ (⟨1, b⟩ : Ground)) fun b c h ↦ by simpa using h

/-- A name stands for a continuous function and a label. Every continuous function on the lower
levels occurs together with every label cut at level `n`. -/
theorem exists_reading : ∃ (g : ∀ n, Name n → C(Blocks, I)) (t : ∀ n, Name n → Set Ground)
    (w : C(Blocks, I) → Set Ground → ∀ n, Name n), (∀ p s n d, d.1 < n → g n (w p s n) d = p d) ∧
      ∀ p s n, cut n (t n (w p s n)) = cut n s := by
  have key : ∀ n, ∃ R : Name n → C(Blocks, I) × Set Ground, ∀ (p : C(Blocks, I)) (s : Set Ground),
      ∃ w, (∀ d, d.1 < n → (R w).1 d = p d) ∧ cut n (R w).2 = cut n s := by
    intro n
    let D := {d : Blocks | d.1 < n} → I
    let J := Set {y : Ground // y.1 < n + 1}
    have h1 : #D ≤ #(Name n) := by
      rw [← power_def, mk_unitInterval]
      refine le_trans (power_le_power_left continuum_ne_zero ?_) (continuum_power_big (n + 1)).le
      refine mk_level_le Sigma.fst n (aleph0_le_big _) fun i hi ↦ ?_
      exact (mk_block_level_le i).trans (mk_big_mono (by omega))
    have h2 : #(D × J) ≤ #(Name n) := by
      rw [mk_prod, lift_id, lift_id]
      refine (mul_le_mul' h1 ((mk_cut_le n).trans (mk_big_mono (by omega)))).trans_eq
        (mul_eq_self (aleph0_le_big _))
    let F : C(Blocks, I) × Set Ground → D × J := fun q ↦ (fun d ↦ q.1 d, cut n q.2)
    obtain ⟨e⟩ : #(Set.range F) ≤ #(Name n) := (mk_set_le _).trans h2
    have : Nonempty (Set.range F) := ⟨⟨F (.const _ 0, ∅), _, rfl⟩⟩
    choose g hg using fun y : Set.range F ↦ y.2
    refine ⟨fun w ↦ g (Function.invFun e w), fun p s ↦ ⟨e ⟨F (p, s), _, rfl⟩, ?_⟩⟩
    have h3 := hg ⟨F (p, s), _, rfl⟩
    beta_reduce
    rw [Function.leftInverse_invFun e.injective]
    exact ⟨fun d hd ↦ congrFun (congrArg Prod.fst h3) ⟨d, hd⟩, congrArg Prod.snd h3⟩
  choose R w hw using key
  exact ⟨fun n v ↦ (R n v).1, fun n v ↦ (R n v).2, fun p s n ↦ w n p s,
    fun p s n ↦ (hw n p s).1, fun p s n ↦ (hw n p s).2⟩

end Lawvere
