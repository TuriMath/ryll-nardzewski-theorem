import Mathlib

/-!
# Ryll-Nardzewski fixed-point theorem: statement A (Noether)

Source (Wikipedia, "Ryll-Nardzewski fixed-point theorem"; Ryll-Nardzewski 1967):
> if E is a normed vector space and K is a nonempty convex subset of E that is compact under the
> weak topology, then every group (or equivalently: every semigroup) of affine isometries of K has
> at least one fixed point. (Here, a fixed point of a set of maps is a point that is fixed by each
> map in the set.)
-/

namespace TuriMath.RyllNardzewski.A

/-- `f : K → K` is affine on `K`: whenever `z ∈ K` equals the convex combination
`t • x + (1 - t) • y` of `x y ∈ K` with `t ∈ [0, 1]`, then `f z = t • f x + (1 - t) • f y`.
(Stated with an explicit `z` so no membership proof appears inside the condition; since `K` is
convex such a `z` always exists.) -/
def AffineOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (f : K → K) : Prop :=
  ∀ (x y z : K) (t : ℝ), 0 ≤ t → t ≤ 1 → (z : E) = t • (x : E) + (1 - t) • (y : E) →
    (f z : E) = t • (f x : E) + (1 - t) • (f y : E)

/-- Ryll-Nardzewski fixed-point theorem (semigroup form).

* "E is a normed vector space": `E : Type` with `NormedAddCommGroup E`, `NormedSpace ℝ E`.
  Real scalars (a complex normed space is a real one by restricting scalars). No completeness.
* "K is a nonempty ... subset of E": `K : Set E`, `K.Nonempty`.
* "convex": `Convex ℝ K`.
* "compact under the weak topology": `IsCompact (toWeakSpace ℝ E '' K)`, i.e. `K` is compact in
  `WeakSpace ℝ E`, the topology σ(E, E*) from continuous linear functionals.
* "affine isometries of K": maps `f : K → K` (defined on `K` only) with `AffineOn f` and
  `Isometry f`; the metric on the subtype `K` is the norm distance `‖x - y‖` of `E`.
* "every semigroup (equivalently group)": any set `S` of such maps closed under composition.
  The semigroup form is taken: it is the stated equivalent and the group form is a special case.
  An empty `S` is allowed; then the conclusion only asks `K` to be nonempty, which is assumed.
* "has at least one fixed point ... fixed by each map in the set": `∃ x : K, ∀ f ∈ S, f x = x`.
-/
def Statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E),
    K.Nonempty → Convex ℝ K → IsCompact (toWeakSpace ℝ E '' K) →
    ∀ S : Set (K → K),
      (∀ f ∈ S, AffineOn f ∧ Isometry f) →
      (∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S) →
      ∃ x : K, ∀ f ∈ S, f x = x

/-! ## Sanity section

All hypotheses hold at once: `E = ℝ`, `K = {0}`, `S = {id}`. -/

example : ∃ K : Set ℝ, K.Nonempty ∧ Convex ℝ K ∧ IsCompact (toWeakSpace ℝ ℝ '' K) ∧
    ∃ S : Set (K → K), S.Nonempty ∧ (∀ f ∈ S, AffineOn f ∧ Isometry f) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S) := by
  refine ⟨{0}, Set.singleton_nonempty 0, convex_singleton 0, ?_, {id}, Set.singleton_nonempty _,
    ?_, ?_⟩
  · rw [Set.image_singleton]
    exact isCompact_singleton
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    refine ⟨?_, isometry_id⟩
    intro x y z t _ _ hz
    simpa using hz
  · intro f hf g hg
    rw [Set.mem_singleton_iff] at hf hg ⊢
    subst hf hg
    rfl

end TuriMath.RyllNardzewski.A
