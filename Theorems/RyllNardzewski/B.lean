import Mathlib

/-!
# Ryll-Nardzewski fixed-point theorem: statement B (Gauss)

Source (Wikipedia, "Ryll-Nardzewski fixed-point theorem"; Ryll-Nardzewski 1967):
> if E is a normed vector space and K is a nonempty convex subset of E that is compact under the
> weak topology, then every group (or equivalently: every semigroup) of affine isometries of K has
> at least one fixed point. (Here, a fixed point of a set of maps is a point that is fixed by each
> map in the set.)

Mapping, one line per part of the quote:
* "E is a normed vector space": `E : Type u` with `[NormedAddCommGroup E] [NormedSpace ℝ E]`
  (real scalars; no completeness).
* "K is a nonempty ... subset of E": `K : Set E` and `K.Nonempty`.
* "convex": spelled out by hand: `t • x + (1 - t) • y ∈ K` for `x y ∈ K`, `t ∈ [0, 1]`.
* "compact under the weak topology": `K` is compact for the topology on `E` induced by
  `x ↦ (f ↦ f x) : E → ((E →L[ℝ] ℝ) → ℝ)` with the product topology, i.e. the coarsest
  topology making every continuous linear functional continuous (σ(E, E*)).
* "affine isometries of K": each `T ∈ S` is a function `E → E` of which only its values on `K`
  matter; it maps `K` into `K`, preserves convex combinations of points of `K`, and preserves
  distances between points of `K`.
* "semigroup": `S` is closed under composition on `K`: for `T₁ T₂ ∈ S` some `T₃ ∈ S` agrees
  with `T₁ ∘ T₂` on `K`. (A group is in particular a semigroup, so this covers the group case.)
* "has at least one fixed point ... fixed by each map in the set": `∃ x ∈ K, ∀ T ∈ S, T x = x`.
-/

namespace TuriMath.RyllNardzewski.B

universe u

/-- The weak topology σ(E, E*) on `E`, written out as an induced topology:
`x ↦ (f ↦ f x)` into the product `(E →L[ℝ] ℝ) → ℝ`. -/
abbrev weakTop (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : TopologicalSpace E :=
  TopologicalSpace.induced (fun x (f : E →L[ℝ] ℝ) => f x) Pi.topologicalSpace

/-- `T` is an affine isometry of `K` (only the values of `T` on `K` matter). -/
def IsAffineIsometryOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (T : E → E) : Prop :=
  (∀ x ∈ K, T x ∈ K) ∧
  (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      T (t • x + (1 - t) • y) = t • T x + (1 - t) • T y) ∧
  (∀ x ∈ K, ∀ y ∈ K, ‖T x - T y‖ = ‖x - y‖)

def Statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E),
    K.Nonempty →
    (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x + (1 - t) • y ∈ K) →
    @IsCompact E (weakTop E) K →
    ∀ S : Set (E → E),
      (∀ T ∈ S, IsAffineIsometryOn K T) →
      (∀ T₁ ∈ S, ∀ T₂ ∈ S, ∃ T₃ ∈ S, ∀ x ∈ K, T₃ x = T₁ (T₂ x)) →
      ∃ x ∈ K, ∀ T ∈ S, T x = x

/-! ## Sanity section -/

/-- The weak topology is coarser than the norm topology, so norm-compact sets are weakly
compact. This lets the sanity checks produce weakly compact sets. -/
theorem isCompact_weakTop_of_isCompact {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) : @IsCompact E (weakTop E) K := by
  have hc : @Continuous E E _ (weakTop E) id := by
    rw [continuous_iff_le_induced]
    exact (continuous_induced_rng.2 (continuous_pi fun f => f.continuous)).le_induced
  have := @IsCompact.image E E _ (weakTop E) K id hK hc
  rwa [Set.image_id] at this

/-- All hypotheses hold at once: `E = ℝ`, `K = [0, 1]`, `S = {id, x ↦ 1 - x}`. -/
example :
    let K : Set ℝ := Set.Icc 0 1
    let S : Set (ℝ → ℝ) := {id, fun x => 1 - x}
    K.Nonempty ∧
    (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x + (1 - t) • y ∈ K) ∧
    @IsCompact ℝ (weakTop ℝ) K ∧
    (∀ T ∈ S, IsAffineIsometryOn K T) ∧
    (∀ T₁ ∈ S, ∀ T₂ ∈ S, ∃ T₃ ∈ S, ∀ x ∈ K, T₃ x = T₁ (T₂ x)) := by
  intro K S
  refine ⟨⟨0, by simp [K]⟩, ?_, isCompact_weakTop_of_isCompact isCompact_Icc, ?_, ?_⟩
  · intro x hx y hy t ht0 ht1
    simp only [K, Set.mem_Icc, smul_eq_mul] at *
    constructor <;> nlinarith
  · intro T hT
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · refine ⟨fun x hx => hx, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [K, Set.mem_Icc] at *
        constructor <;> linarith
      · intro x _ y _ t _ _
        simp only [smul_eq_mul]; ring
      · intro x _ y _
        simp only [Real.norm_eq_abs]
        rw [show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]
  · intro T₁ h₁ T₂ h₂
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact ⟨id, by simp [S], fun _ _ => rfl⟩
    · exact ⟨fun x => 1 - x, by simp [S], fun _ _ => rfl⟩
    · exact ⟨fun x => 1 - x, by simp [S], fun _ _ => rfl⟩
    · exact ⟨id, by simp [S], fun x _ => by simp⟩

/-- Concrete check of the conclusion in that example: `x = 1/2` lies in `[0, 1]` and is fixed by
both `id` and `x ↦ 1 - x` (indeed `1 - 1/2 = 1/2`). -/
example : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ T ∈ ({id, fun x => 1 - x} : Set (ℝ → ℝ)), T x = x := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro T hT
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl <;> norm_num

/-- A second concrete case: a singleton `K = {v}` in any normed space, with `S` the set of all
maps fixing `v`, satisfies every hypothesis, and `v` is the common fixed point. -/
example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ({v} : Set E).Nonempty ∧
    (∀ x ∈ ({v} : Set E), ∀ y ∈ ({v} : Set E), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t • x + (1 - t) • y ∈ ({v} : Set E)) ∧
    @IsCompact E (weakTop E) {v} ∧
    (∀ T ∈ {T : E → E | T v = v}, IsAffineIsometryOn {v} T) ∧
    (∃ x ∈ ({v} : Set E), ∀ T ∈ {T : E → E | T v = v}, T x = x) := by
  refine ⟨Set.singleton_nonempty v, ?_, @isCompact_singleton E (weakTop E) v, ?_, ⟨v, rfl, fun T hT => hT⟩⟩
  · rintro x rfl y rfl t - -
    simp [← add_smul]
  · intro T hT
    simp only [Set.mem_ofPred_eq] at hT
    refine ⟨?_, ?_, ?_⟩
    · rintro x rfl; simp [hT]
    · rintro x rfl y rfl t - -
      simp [← add_smul, hT]
    · rintro x rfl y rfl; simp

end TuriMath.RyllNardzewski.B
