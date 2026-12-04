import Theorems.RyllNardzewski.A
import Theorems.RyllNardzewski.B

namespace TuriMath.RyllNardzewski

open scoped Topology

/-- The weak topology of B coincides with the one on Mathlib's `WeakSpace`, so weak compactness
agrees. -/
theorem weak_compact_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    IsCompact (toWeakSpace ℝ E '' K) ↔ @IsCompact E (B.weakTop E) K := by
  have h : @Topology.IsInducing E (WeakSpace ℝ E) (B.weakTop E) _ (toWeakSpace ℝ E) :=
    @Topology.IsInducing.mk E (WeakSpace ℝ E) (B.weakTop E) _ _
      (induced_compose (f := toWeakSpace ℝ E)
        (g := fun (x : WeakSpace ℝ E) (f : E →L[ℝ] ℝ) => f x)
        (tγ := Pi.topologicalSpace)).symm
  exact (@Topology.IsInducing.isCompact_iff E (WeakSpace ℝ E) (B.weakTop E) _ K _ h).symm

theorem equiv : A.Statement ↔ B.Statement.{0} := by
  constructor
  · intro hA E _ _ K hne hconv hcomp S hS hcl
    classical
    have hK : Convex ℝ K := by
      intro x hx y hy a b ha hb hab
      have := hconv x hx y hy a ha (by linarith)
      rwa [show b = 1 - a by linarith]
    let S' : Set (K → K) := {f | ∃ T ∈ S, ∀ x : K, (f x : E) = T x}
    have hS1 : ∀ f ∈ S', A.AffineOn f ∧ Isometry f := by
      rintro f ⟨T, hT, hf⟩
      obtain ⟨_, h2, h3⟩ := hS T hT
      refine ⟨?_, ?_⟩
      · intro x y z t ht0 ht1 hz
        rw [hf, hf, hf, hz]
        exact h2 x x.2 y y.2 t ht0 ht1
      · apply Isometry.of_dist_eq
        intro x y
        simp only [dist_eq_norm, Subtype.dist_eq, hf]
        exact h3 x x.2 y y.2
    have hS2 : ∀ f ∈ S', ∀ g ∈ S', f ∘ g ∈ S' := by
      rintro f ⟨T₁, h₁, hf⟩ g ⟨T₂, h₂, hg⟩
      obtain ⟨T₃, h₃, hT₃⟩ := hcl T₁ h₁ T₂ h₂
      exact ⟨T₃, h₃, fun x => by simp only [Function.comp, hT₃ x x.2, hf, hg]⟩
    obtain ⟨x, hx⟩ := hA E K hne hK ((weak_compact_iff K).2 hcomp) S' hS1 hS2
    refine ⟨x, x.2, fun T hT => ?_⟩
    have := hx (fun y => ⟨T y, (hS T hT).1 y y.2⟩) ⟨T, hT, fun _ => rfl⟩
    exact congrArg Subtype.val this
  · intro hB E _ _ K hne hK hcomp S hS hcl
    classical
    let ext : (K → K) → E → E := fun f e => if h : e ∈ K then (f ⟨e, h⟩ : E) else e
    have hext : ∀ f (x : K), ext f x = f x := fun f x => by simp [ext, x.2]
    have h1 : ∀ T ∈ ext '' S, B.IsAffineIsometryOn K T := by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨h2, h3⟩ := hS f hf
      refine ⟨fun x hx => by simpa [hext f ⟨x, hx⟩] using (f ⟨x, hx⟩).2, ?_, ?_⟩
      · intro x hx y hy t ht0 ht1
        have hm : t • x + (1 - t) • y ∈ K := hK hx hy ht0 (by linarith) (by ring)
        have := h2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hm⟩ t ht0 ht1 rfl
        have e1 := hext f ⟨_, hm⟩
        have e2 := hext f ⟨x, hx⟩
        have e3 := hext f ⟨y, hy⟩
        simp only at e1 e2 e3
        rw [e1, e2, e3]
        exact this
      · intro x hx y hy
        rw [show x = ((⟨x, hx⟩ : K) : E) from rfl, show y = ((⟨y, hy⟩ : K) : E) from rfl,
          hext, hext]
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact h3.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
    have h2 : ∀ T₁ ∈ ext '' S, ∀ T₂ ∈ ext '' S, ∃ T₃ ∈ ext '' S, ∀ x ∈ K, T₃ x = T₁ (T₂ x) := by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
      refine ⟨ext (f ∘ g), ⟨_, hcl f hf g hg, rfl⟩, fun x hx => ?_⟩
      rw [show x = ((⟨x, hx⟩ : K) : E) from rfl, hext, hext]
      simp only [Function.comp]
      rw [hext]
    obtain ⟨x, hxK, hx⟩ := hB E K hne
      (fun x hx y hy t ht0 ht1 => hK hx hy ht0 (by linarith) (by ring))
      ((weak_compact_iff K).1 hcomp) (ext '' S) h1 h2
    refine ⟨⟨x, hxK⟩, fun f hf => ?_⟩
    have := hx (ext f) ⟨f, hf, rfl⟩
    rw [show x = ((⟨x, hxK⟩ : K) : E) from rfl, hext] at this
    exact Subtype.ext this

end TuriMath.RyllNardzewski
