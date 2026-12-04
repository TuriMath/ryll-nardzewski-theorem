import Theorems.RyllNardzewski.A

/-!
# Ryll-Nardzewski fixed-point theorem: proof

Proof of `TuriMath.RyllNardzewski.main : A.Statement`, following Namioka–Asplund
(Bull. AMS 73 (1967)), with their dentability lemma proved via Zorn + Baire instead of
Krein–Milman:

1. `exists_bound`: weakly compact sets are norm bounded (Banach–Steinhaus).
2. `isClosed_weak` (Mazur, from Mathlib's `Convex.toWeakSpace_closure`) and
   `isClosed_sublevel`: continuous affine functions on `K` are weakly continuous.
3. `exists_fixed`: one continuous affine self-map of `K` has a fixed point (Cesàro means).
4. `small_slice`: for countable `A ⊆ K` and `ε > 0`, some open half-space meets `A` in a
   nonempty set of diameter `≤ ε`. (Zorn gives a minimal weakly closed set `D0` on which every
   functional attains its max over `closure (conv A)`; Baire on `D0` gives a relatively open
   piece inside an `ε/4`-ball; Hahn–Banach and a convex-join estimate finish.)
5. `fixed_of_avg`: a fixed point of the average of finitely many affine isometries is fixed by
   each of them (orbit under words, `small_slice`, isometry).
6. `main`: fixed-point sets are weakly closed; finite intersection property in `K`.
-/

namespace TuriMath.RyllNardzewski

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cont_dual (f : E →L[ℝ] ℝ) :
    Continuous fun w : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm w) :=
  WeakBilin.eval_continuous _ f

lemma cont_toWeak : Continuous (toWeakSpace ℝ E) := (toWeakSpaceCLM ℝ E).continuous

/-- Mazur: a norm-closed convex set is weakly closed. -/
lemma isClosed_weak {s : Set E} (hs : Convex ℝ s) (hc : IsClosed s) :
    IsClosed (toWeakSpace ℝ E '' s) := by
  have := hs.toWeakSpace_closure ℝ
  rw [hc.closure_eq] at this
  rw [this]; exact isClosed_closure

lemma isClosed_of_weak {s : Set E} (h : IsClosed (toWeakSpace ℝ E '' s)) : IsClosed s := by
  have := h.preimage cont_toWeak
  rwa [(toWeakSpace ℝ E).injective.preimage_image] at this

/-- Weakly compact sets are norm bounded (Banach–Steinhaus on the dual). -/
lemma exists_bound {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    ∃ R, ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun x : K => NormedSpace.inclusionInDoubleDual ℝ E x) (fun f => by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (cont_dual f).continuousOn
      refine ⟨B, fun x => ?_⟩
      have := hB _ ⟨x, x.2, rfl⟩
      simpa using this)
  refine ⟨C, fun x hx => ?_⟩
  have := hC ⟨x, hx⟩
  have h2 := (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map x
  exact h2 ▸ this


/-- A real function on `K` that is affine along segments. -/
def AffR {K : Set E} (φ : K → ℝ) : Prop :=
  ∀ (x y z : K) (t : ℝ), 0 ≤ t → t ≤ 1 → (z : E) = t • (x : E) + (1 - t) • (y : E) →
    φ z = t * φ x + (1 - t) * φ y

lemma AffR.neg {K : Set E} {φ : K → ℝ} (h : AffR φ) : AffR (fun x => -φ x) := by
  intro x y z t h0 h1 hz
  show -φ z = t * -φ x + (1 - t) * -φ y
  rw [h x y z t h0 h1 hz]; ring

/-- Sublevel sets of a continuous affine function on a closed convex set are weakly closed. -/
lemma isClosed_sublevel {K : Set E} (hK : Convex ℝ K) (hKc : IsClosed K) {φ : K → ℝ}
    (hφ : AffR φ) (hc : Continuous φ) (c : ℝ) :
    IsClosed (toWeakSpace ℝ E '' (Subtype.val '' {x : K | φ x ≤ c})) := by
  apply isClosed_weak
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨⟨_, hK a.2 b.2 hs ht hst⟩, ?_, rfl⟩
    simp only [mem_ofPred_eq] at ha hb ⊢
    have := hφ a b ⟨_, hK a.2 b.2 hs ht hst⟩ s hs (by linarith)
      (by simp only; rw [show t = 1 - s by linarith])
    rw [this]
    nlinarith
  · exact hKc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_le hc continuous_const)

/-- If `φ (x N) → 0` and `x` clusters weakly at `p`, then `φ p = 0`. -/
lemma eq_zero_of_clusterPt {K : Set E} (hK : Convex ℝ K) (hKc : IsClosed K) {φ : K → ℝ}
    (hφ : AffR φ) (hc : Continuous φ) (x : ℕ → K) (hx : Tendsto (fun N => φ (x N)) atTop (𝓝 0))
    (p : K) (hp : ClusterPt (toWeakSpace ℝ E p) (map (fun N => toWeakSpace ℝ E (x N)) atTop)) :
    φ p = 0 := by
  have key : ∀ ψ : K → ℝ, AffR ψ → Continuous ψ →
      Tendsto (fun N => ψ (x N)) atTop (𝓝 0) → ¬ 0 < ψ p := by
    intro ψ hψ hψc hψx hpos
    set Z := toWeakSpace ℝ E '' (Subtype.val '' {x : K | ψ x ≤ ψ p / 2})
    have hZ : IsClosed Z := isClosed_sublevel hK hKc hψ hψc _
    have hpZ : toWeakSpace ℝ E p ∉ Z := by
      rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
      have : (q : E) = p := (toWeakSpace ℝ E).injective he
      have hqp : q = p := Subtype.ext this
      simp only [mem_ofPred_eq] at hq
      rw [hqp] at hq; linarith
    have h1 := hp.frequently (hZ.isOpen_compl.mem_nhds hpZ)
    rw [frequently_map] at h1
    have h2 : ∀ᶠ N in atTop, ψ (x N) < ψ p / 2 := hψx (Iio_mem_nhds (half_pos hpos))
    obtain ⟨N, hN1, hN2⟩ := (h1.and_eventually h2).exists
    exact hN1 ⟨_, ⟨x N, hN2.le, rfl⟩, rfl⟩
  rcases lt_trichotomy (φ p) 0 with h | h | h
  · exact absurd (by linarith : 0 < -φ p) (key _ hφ.neg hc.neg (by simpa using hx.neg))
  · exact h
  · exact absurd h (key φ hφ hc hx)


/-- Cesàro averages of the orbit of `z` under `T`. -/
noncomputable def ces {K : Set E} (hK : Convex ℝ K) (T : K → K) (z : K) : ℕ → K
  | 0 => z
  | N + 1 => ⟨(((N : ℝ) + 1) * ((N : ℝ) + 2)⁻¹) • (ces hK T z N : E) +
      ((N : ℝ) + 2)⁻¹ • ((T^[N + 1] z : K) : E),
      hK (ces hK T z N).2 (T^[N + 1] z).2 (by positivity) (by positivity)
        (by field_simp; ring)⟩

lemma ces_succ {K : Set E} (hK : Convex ℝ K) (T : K → K) (z : K) (N : ℕ) :
    (ces hK T z (N + 1) : E) = (((N : ℝ) + 1) * ((N : ℝ) + 2)⁻¹) • (ces hK T z N : E) +
      ((N : ℝ) + 2)⁻¹ • ((T^[N + 1] z : K) : E) := rfl

lemma ces_diff {K : Set E} (hK : Convex ℝ K) (T : K → K) (hT : A.AffineOn T) (z : K) (N : ℕ) :
    (T (ces hK T z N) : E) - ces hK T z N = ((N : ℝ) + 1)⁻¹ • ((T^[N + 1] z : E) - z) := by
  induction N with
  | zero => simp [ces]
  | succ N ih =>
    have hT' := hT (ces hK T z N) (T^[N + 1] z) (ces hK T z (N + 1))
      (((N : ℝ) + 1) * ((N : ℝ) + 2)⁻¹) (by positivity)
      (by rw [mul_inv_le_iff₀ (by positivity)]; linarith)
      (by rw [ces_succ]; congr 2; field_simp; ring)
    have h1 : (1 : ℝ) - ((N : ℝ) + 1) * ((N : ℝ) + 2)⁻¹ = ((N : ℝ) + 2)⁻¹ := by
      field_simp; ring
    rw [h1] at hT'
    rw [hT', ces_succ, Function.iterate_succ_apply' T (N + 1)]
    rw [sub_eq_iff_eq_add] at ih
    rw [ih]
    push_cast
    have hk : ((N : ℝ) + 1) * ((N : ℝ) + 2)⁻¹ * ((N : ℝ) + 1)⁻¹ = ((N : ℝ) + 2)⁻¹ := by
      field_simp
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    rw [smul_add, smul_smul, hk]
    module

/-- One continuous affine self-map of a weakly compact convex set has a fixed point. -/
lemma exists_fixed {K : Set E} (hK : Convex ℝ K) (hKw : IsCompact (toWeakSpace ℝ E '' K))
    (z : K) (T : K → K) (hT : A.AffineOn T) (hTc : Continuous T) : ∃ p, T p = p := by
  have hKc : IsClosed K := isClosed_of_weak hKw.isClosed
  obtain ⟨R, hR⟩ := exists_bound hKw
  set c := ces hK T z
  have hle : map (fun N => toWeakSpace ℝ E (c N)) atTop ≤ 𝓟 (toWeakSpace ℝ E '' K) := by
    rw [le_principal_iff, mem_map]
    exact univ_mem' fun N => ⟨_, (c N).2, rfl⟩
  obtain ⟨w, ⟨p, hp, rfl⟩, hcl⟩ := hKw hle
  refine ⟨⟨p, hp⟩, ?_⟩
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro f
  set φ : K → ℝ := fun x => f (T x) - f x
  have hφ : AffR φ := by
    intro x y w t h0 h1 hw
    simp only [φ, hT x y w t h0 h1 hw, hw, map_add, map_smul, smul_eq_mul]; ring
  have hφc : Continuous φ := by
    apply Continuous.sub
    · exact f.continuous.comp (continuous_subtype_val.comp hTc)
    · exact f.continuous.comp continuous_subtype_val
  have hlim : Tendsto (fun N => φ (c N)) atTop (𝓝 0) := by
    have hb : Tendsto (fun N : ℕ => (2 * ‖f‖ * R) * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖f‖ * R)
    apply squeeze_zero_norm _ hb
    intro N
    have e : φ (c N) = ((N : ℝ) + 1)⁻¹ * (f (T^[N + 1] z) - f z) := by
      simp only [φ, c, ← map_sub, ces_diff hK T hT z N, map_smul, smul_eq_mul]
    rw [e, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have h1 := f.le_opNorm (T^[N + 1] z : E)
    have h2 := f.le_opNorm (z : E)
    have h3 := hR _ (T^[N + 1] z).2
    have h4 := hR _ z.2
    have : |f (T^[N + 1] z) - f z| ≤ 2 * ‖f‖ * R := by
      calc |f (T^[N + 1] z) - f z| ≤ |f (T^[N + 1] z)| + |f z| := abs_sub _ _
        _ ≤ ‖f‖ * R + ‖f‖ * R := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
          gcongr
          · exact h1.trans (by gcongr)
          · exact h2.trans (by gcongr)
        _ = 2 * ‖f‖ * R := by ring
    rw [one_div, mul_comm]
    gcongr
  have := eq_zero_of_clusterPt hK hKc hφ hφc c hlim ⟨p, hp⟩ hcl
  simpa [φ, sub_eq_zero] using this


/-- If a closed (weakly) set `D` "supports" every functional on `K1`, then `K1` lies in any
norm-closed convex set containing `D`. (Hahn–Banach.) -/
lemma subset_of_good {K1 J : Set E} {D : Set (WeakSpace ℝ E)}
    (hD : ∀ f : E →L[ℝ] ℝ, ∀ x ∈ K1, ∃ d ∈ D, f x ≤ f ((toWeakSpace ℝ E).symm d))
    (hJ : Convex ℝ J) (hJc : IsClosed J) (hDJ : ∀ d ∈ D, (toWeakSpace ℝ E).symm d ∈ J) :
    K1 ⊆ J := by
  intro x hx
  by_contra hxJ
  obtain ⟨f, u, hfJ, hfx⟩ := geometric_hahn_banach_closed_point hJ hJc hxJ
  obtain ⟨d, hd, hle⟩ := hD f x hx
  linarith [hfJ _ (hDJ d hd)]

lemma isClosed_ball_weak (p : E) (r : ℝ) :
    IsClosed ((toWeakSpace ℝ E).symm ⁻¹' Metric.closedBall p r) := by
  rw [← LinearEquiv.image_eq_preimage_symm]
  exact isClosed_weak (convex_closedBall p r) Metric.isClosed_closedBall

/-- The core "small slice" lemma (Namioka–Asplund): for a countable subset `A` of a weakly
compact convex set, some open half-space meets `A` in a set of diameter at most `ε`. -/
lemma small_slice {K : Set E} (hK : Convex ℝ K) (hKw : IsCompact (toWeakSpace ℝ E '' K))
    {A : Set E} (hAK : A ⊆ K) (hA : A.Countable) (hAne : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E →L[ℝ] ℝ) (γ : ℝ), (∃ a ∈ A, γ < g a) ∧
      ∀ y ∈ A, ∀ z ∈ A, γ < g y → γ < g z → ‖y - z‖ ≤ ε := by
  classical
  have hKc : IsClosed K := isClosed_of_weak hKw.isClosed
  obtain ⟨R, hR⟩ := exists_bound hKw
  set K1 := closure (convexHull ℝ A) with hK1
  have hK1K : K1 ⊆ K := closure_minimal (convexHull_min hAK hK) hKc
  have hK1conv : Convex ℝ K1 := (convex_convexHull ℝ A).closure
  have hK1c : IsClosed (toWeakSpace ℝ E '' K1) := isClosed_weak hK1conv isClosed_closure
  have hK1w : IsCompact (toWeakSpace ℝ E '' K1) :=
    hKw.of_isClosed_subset hK1c (image_mono hK1K)
  have hAK1 : A ⊆ K1 := (subset_convexHull ℝ A).trans subset_closure
  have hK1ne : K1.Nonempty := hAne.mono hAK1
  -- separability
  obtain ⟨P, hPc, hP⟩ : ∃ P : Set E, P.Countable ∧ K1 ⊆ closure P := by
    obtain ⟨P, hPc, hP⟩ := hA.isSeparable.span (R := ℝ)
    refine ⟨P, hPc, ?_⟩
    have : convexHull ℝ A ⊆ (Submodule.span ℝ A : Set E) :=
      convexHull_min Submodule.subset_span (Submodule.span ℝ A).convex
    exact (closure_mono (this.trans hP)).trans (closure_closure).subset
  -- Zorn: a minimal weakly closed set supporting every functional on K1
  let Good : Set (Set (WeakSpace ℝ E)) := {D | D ⊆ toWeakSpace ℝ E '' K1 ∧ IsClosed D ∧
      ∀ f : E →L[ℝ] ℝ, ∀ x ∈ K1, ∃ d ∈ D, f x ≤ f ((toWeakSpace ℝ E).symm d)}
  have hGoodK1 : toWeakSpace ℝ E '' K1 ∈ Good :=
    ⟨subset_rfl, hK1c, fun f x hx => ⟨_, ⟨x, hx, rfl⟩, by simp⟩⟩
  obtain ⟨D0, -, hD0min⟩ := zorn_superset_nonempty Good (fun c hcG hch hcne => by
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · obtain ⟨D, hD⟩ := hcne
      exact (sInter_subset_of_mem hD).trans (hcG hD).1
    · exact isClosed_sInter fun D hD => (hcG hD).2.1
    · intro f x hx
      have : Nonempty c := hcne.to_subtype
      have := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun D : c => (D : Set (WeakSpace ℝ E)) ∩
          {d | f x ≤ f ((toWeakSpace ℝ E).symm d)}) ?_ ?_ ?_ ?_
      · obtain ⟨d, hd⟩ := this
        simp only [mem_iInter] at hd
        exact ⟨d, fun D hD => (hd ⟨D, hD⟩).1, (hd ⟨_, hcne.some_mem⟩).2⟩
      · intro a b
        rcases hch.total a.2 b.2 with h | h
        · exact ⟨a, subset_rfl, inter_subset_inter_left _ h⟩
        · exact ⟨b, inter_subset_inter_left _ h, subset_rfl⟩
      · intro D
        obtain ⟨d, hd, hle⟩ := (hcG D.2).2.2 f x hx
        exact ⟨d, hd, hle⟩
      · intro D
        exact hK1w.of_isClosed_subset ((hcG D.2).2.1.inter
          (isClosed_le continuous_const (cont_dual f)))
          (inter_subset_left.trans (hcG D.2).1)
      · intro D
        exact (hcG D.2).2.1.inter (isClosed_le continuous_const (cont_dual f))) _ hGoodK1
  obtain ⟨⟨hD0K1, hD0c, hD0good⟩, hD0min⟩ := hD0min
  have hD0w : IsCompact D0 := hK1w.of_isClosed_subset hD0c hD0K1
  have hD0ne : D0.Nonempty := by
    obtain ⟨x, hx⟩ := hK1ne
    obtain ⟨d, hd, -⟩ := hD0good 0 x hx
    exact ⟨d, hd⟩
  have : CompactSpace D0 := isCompact_iff_compactSpace.mp hD0w
  have : Nonempty D0 := hD0ne.to_subtype
  have hP' : ∀ d ∈ D0, ∃ p ∈ P, ‖(toWeakSpace ℝ E).symm d - p‖ ≤ ε / 4 := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := hD0K1 hd
    obtain ⟨p, hp, hxp⟩ := Metric.mem_closure_iff.mp (hP hx) (ε / 4) (by positivity)
    exact ⟨p, hp, by simpa [dist_eq_norm] using hxp.le⟩
  have : Countable P := hPc.to_subtype
  -- Baire
  obtain ⟨p, hU⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun p : P => (Subtype.val ⁻¹' ((toWeakSpace ℝ E).symm ⁻¹'
      Metric.closedBall (p : E) (ε / 4)) : Set D0))
    (fun p => (isClosed_ball_weak _ _).preimage continuous_subtype_val)
    (by
      apply eq_univ_of_forall
      intro d
      obtain ⟨p, hp, hdp⟩ := hP' d d.2
      exact mem_iUnion.2 ⟨⟨p, hp⟩, by simpa [dist_eq_norm] using hdp⟩)
  set U := interior (Subtype.val ⁻¹' ((toWeakSpace ℝ E).symm ⁻¹'
      Metric.closedBall (p : E) (ε / 4)) : Set D0) with hUdef
  set F1 : Set (WeakSpace ℝ E) := Subtype.val '' Uᶜ with hF1def
  have hF1c : IsClosed F1 :=
    hD0c.isClosedEmbedding_subtypeVal.isClosedMap _ isOpen_interior.isClosed_compl
  have hF1D0 : F1 ⊆ D0 := by rintro _ ⟨d, -, rfl⟩; exact d.2
  have hball : ∀ d ∈ D0, d ∉ F1 → ‖(toWeakSpace ℝ E).symm d - p‖ ≤ ε / 4 := by
    intro d hd hdF
    have h1 : (⟨d, hd⟩ : D0) ∈ U := by
      by_contra h; exact hdF ⟨⟨d, hd⟩, h, rfl⟩
    have h2 := interior_subset h1
    simpa [dist_eq_norm] using h2
  obtain ⟨u0, hu0⟩ := hU
  have hu0F : (u0 : WeakSpace ℝ E) ∉ F1 := by
    rintro ⟨d, hd, hdu⟩
    exact hd (by rw [Subtype.ext hdu]; exact hu0)
  have hF1bad : ∃ g : E →L[ℝ] ℝ, ∃ x1 ∈ K1, ∀ d ∈ F1, g ((toWeakSpace ℝ E).symm d) < g x1 := by
    by_contra h
    push Not at h
    have hG : F1 ∈ Good := ⟨hF1D0.trans hD0K1, hF1c, h⟩
    exact hu0F (hD0min hG hF1D0 u0.2)
  obtain ⟨g, x1, hx1, hg⟩ := hF1bad
  obtain ⟨ws, hws, hmax⟩ := hK1w.exists_isMaxOn (hK1ne.image _) (cont_dual g).continuousOn
  obtain ⟨xs, hxs, rfl⟩ := hws
  have hM : ∀ x ∈ K1, g x ≤ g xs := fun x hx => by
    have := hmax (mem_image_of_mem _ hx)
    simpa using this
  have hdist : ∀ y z : E, ‖y - p‖ ≤ ε / 2 → ‖z - p‖ ≤ ε / 2 → ‖y - z‖ ≤ ε := by
    intro y z hy hz
    calc ‖y - z‖ = ‖(y - p) - (z - p)‖ := by congr 1; abel
      _ ≤ ‖y - p‖ + ‖z - p‖ := norm_sub_le _ _
      _ ≤ ε := by linarith
  have hL2conv : Convex ℝ (K1 ∩ Metric.closedBall (p : E) (ε / 4)) :=
    hK1conv.inter (convex_closedBall _ _)
  have hL2c : IsClosed (K1 ∩ Metric.closedBall (p : E) (ε / 4)) :=
    isClosed_closure.inter Metric.isClosed_closedBall
  have hD0L2 : ∀ d ∈ D0, d ∉ F1 →
      (toWeakSpace ℝ E).symm d ∈ K1 ∩ Metric.closedBall (p : E) (ε / 4) := by
    intro d hd hdF
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hD0K1 hd; simpa using hx
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hball d hd hdF
  by_cases hF1ne : F1.Nonempty
  swap
  · -- all of `K1` lies in one small ball
    have hsub := subset_of_good hD0good hL2conv hL2c
      (fun d hd => hD0L2 d hd (fun h => hF1ne ⟨d, h⟩))
    refine ⟨0, -1, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hAne; exact ⟨a, ha, by simp⟩
    · intro y hy z hz _ _
      have h1 := (hsub (hAK1 hy)).2
      have h2 := (hsub (hAK1 hz)).2
      rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
      exact hdist y z (by linarith) (by linarith)
  obtain ⟨d1, hd1, hd1max⟩ :=
    (hD0w.of_isClosed_subset hF1c hF1D0).exists_isMaxOn hF1ne (cont_dual g).continuousOn
  set β := g ((toWeakSpace ℝ E).symm d1) with hβdef
  have hβ : ∀ d ∈ F1, g ((toWeakSpace ℝ E).symm d) ≤ β := fun d hd => hd1max hd
  have hβM : β < g xs := (hg d1 hd1).trans_le (hM x1 hx1)
  set L1 := K1 ∩ {x | g x ≤ β} with hL1def
  set L2 := K1 ∩ Metric.closedBall (p : E) (ε / 4) with hL2def
  have hL1conv : Convex ℝ L1 :=
    hK1conv.inter (convex_halfSpace_le g.toLinearMap.isLinear β)
  have hL1c : IsClosed L1 := isClosed_closure.inter (isClosed_le g.continuous continuous_const)
  have hL1w : IsCompact (toWeakSpace ℝ E '' L1) :=
    hK1w.of_isClosed_subset (isClosed_weak hL1conv hL1c) (image_mono inter_subset_left)
  have hL2w : IsCompact (toWeakSpace ℝ E '' L2) :=
    hK1w.of_isClosed_subset (isClosed_weak hL2conv hL2c) (image_mono inter_subset_left)
  have hJw : IsCompact (toWeakSpace ℝ E '' convexJoin ℝ L1 L2) := by
    have : toWeakSpace ℝ E '' convexJoin ℝ L1 L2 =
        (fun q : WeakSpace ℝ E × WeakSpace ℝ E × ℝ => (1 - q.2.2) • q.1 + q.2.2 • q.2.1) ''
          ((toWeakSpace ℝ E '' L1) ×ˢ (toWeakSpace ℝ E '' L2) ×ˢ Icc (0 : ℝ) 1) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a, ha, b, hb, hxab⟩ := mem_convexJoin.1 hx
        rw [segment_eq_image] at hxab
        obtain ⟨θ, hθ, rfl⟩ := hxab
        exact ⟨(toWeakSpace ℝ E a, toWeakSpace ℝ E b, θ),
          ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hθ⟩, by simp⟩
      · rintro ⟨⟨_, _, θ⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hθ⟩, rfl⟩
        refine ⟨(1 - θ) • a + θ • b, mem_convexJoin.2 ⟨a, ha, b, hb, ?_⟩, by simp⟩
        rw [segment_eq_image]
        exact ⟨θ, hθ, rfl⟩
    rw [this]
    exact (hL1w.prod (hL2w.prod isCompact_Icc)).image (by fun_prop)
  have hd1L1 : (toWeakSpace ℝ E).symm d1 ∈ L1 := by
    refine ⟨?_, show g ((toWeakSpace ℝ E).symm d1) ≤ β from le_rfl⟩
    obtain ⟨x, hx, rfl⟩ := hD0K1 (hF1D0 hd1); simpa using hx
  have hJ : K1 ⊆ convexJoin ℝ L1 L2 := by
    refine subset_of_good hD0good (hL1conv.convexJoin hL2conv)
      (isClosed_of_weak hJw.isClosed) (fun d hd => ?_)
    by_cases hdF : d ∈ F1
    · have hx : (toWeakSpace ℝ E).symm d ∈ L1 := by
        refine ⟨?_, hβ d hdF⟩
        obtain ⟨x, hx, rfl⟩ := hD0K1 hd; simpa using hx
      exact mem_convexJoin.2 ⟨_, hx, _, hD0L2 u0 u0.2 hu0F, left_mem_segment ℝ _ _⟩
    · exact mem_convexJoin.2 ⟨_, hd1L1, _, hD0L2 d hd hdF, right_mem_segment ℝ _ _⟩
  set R' := max R 0 + 1 with hR'def
  have hR' : 0 < R' := by positivity
  set η := ε / (8 * R') with hηdef
  have hη : 0 < η := by positivity
  set γ := g xs - η * (g xs - β) with hγdef
  have hγ : γ < g xs := by
    have : 0 < η * (g xs - β) := mul_pos hη (by linarith)
    linarith
  refine ⟨g, γ, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hsub : K1 ⊆ {x | g x ≤ γ} :=
      closure_minimal (convexHull_min h (convex_halfSpace_le g.toLinearMap.isLinear γ))
        (isClosed_le g.continuous continuous_const)
    have := hsub hxs
    simp only [mem_ofPred_eq] at this
    linarith
  · have key : ∀ y ∈ A, γ < g y → ‖y - p‖ ≤ ε / 2 := by
      intro y hy hgy
      obtain ⟨a, ⟨haK, hag⟩, b, ⟨hbK, hbp⟩, hyab⟩ := mem_convexJoin.1 (hJ (hAK1 hy))
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hyab
      simp only [mem_ofPred_eq] at hag
      have hgb := hM b hbK
      have hgy' : g (s • a + t • b) = s * g a + t * g b := by simp
      have hsη : s < η := by
        by_contra hc
        push Not at hc
        have h1 := mul_le_mul_of_nonneg_left hag hs
        have h2 := mul_le_mul_of_nonneg_left hgb ht
        have h3 := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ g xs - β)
        have : g (s • a + t • b) ≤ γ := by
          rw [hgy', hγdef]
          have ht' : t = 1 - s := by linarith
          have e1 : t * g xs = g xs - s * g xs := by rw [ht']; ring
          have e2 : s * (g xs - β) = s * g xs - s * β := by ring
          linarith
        linarith
      have hna := hR a (hK1K haK)
      have hnb := hR b (hK1K hbK)
      rw [Metric.mem_closedBall, dist_eq_norm] at hbp
      have hab : ‖a - b‖ ≤ 2 * R' := by
        have : R ≤ max R 0 := le_max_left _ _
        linarith [norm_sub_le a b]
      have hηR : η * (2 * R') = ε / 4 := by
        rw [hηdef]; field_simp; ring
      calc ‖s • a + t • b - p‖ = ‖s • (a - b) + (b - p)‖ := by
            congr 1; rw [show t = 1 - s by linarith]; module
        _ ≤ s * ‖a - b‖ + ‖b - p‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg hs]
        _ ≤ η * (2 * R') + ε / 4 := by
            gcongr
        _ = ε / 2 := by rw [hηR]; ring
    intro y hy z hz hgy hgz
    exact hdist y z (key y hy hgy) (key z hz hgz)


/-- An affine self-map of `K` preserves finite convex combinations. -/
lemma affine_sum {K : Set E} (hK : Convex ℝ K) {R : K → K} (hR : A.AffineOn R)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∀ (w : ι → ℝ) (y : ι → K) (z : K), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      (z : E) = ∑ i ∈ s, w i • (y i : E) → (R z : E) = ∑ i ∈ s, w i • (R (y i) : E) := by
  induction s using Finset.induction_on with
  | empty => intro w y z _ h; simp at h
  | insert j s hj ih =>
    intro w y z hw hs hz
    rw [Finset.sum_insert hj] at hs hz ⊢
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws
    by_cases hwj : w j = 1
    · have h0 : ∑ i ∈ s, w i = 0 := by linarith
      have hzero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws).1 h0
      have e1 : ∑ i ∈ s, w i • (y i : E) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have e2 : ∑ i ∈ s, w i • (R (y i) : E) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      rw [e1, hwj, one_smul, add_zero] at hz
      rw [e2, hwj, one_smul, add_zero, show z = y j from Subtype.ext hz]
    · have hσ : 0 < 1 - w j := by
        have : w j ≤ 1 := by linarith
        exact sub_pos.2 (lt_of_le_of_ne this hwj)
      set w' : ι → ℝ := fun i => w i / (1 - w j)
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi => div_nonneg (hws i hi) hσ.le
      have hs' : ∑ i ∈ s, w' i = 1 := by
        rw [← Finset.sum_div]; field_simp; linarith
      have hmem : ∑ i ∈ s, w' i • (y i : E) ∈ K :=
        hK.sum_mem hw' hs' fun i _ => (y i).2
      set z' : K := ⟨_, hmem⟩
      have ihz := ih w' y z' hw' hs' rfl
      have hscale : ∀ v : ι → E, (1 - w j) • ∑ i ∈ s, w' i • v i = ∑ i ∈ s, w i • v i := by
        intro v
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        congr 1
        simp only [w']; field_simp
      have hzz : (z : E) = w j • (y j : E) + (1 - w j) • (z' : E) := by
        rw [hz]; simp only [z']; rw [hscale]
      have := hR (y j) z' z (w j) (hw j (Finset.mem_insert_self j s)) (by linarith) hzz
      rw [this, ihz, hscale]

/-- Evaluation of a word in the maps. -/
def wv {K : Set E} (l : List (K → K)) (y : K) : K := l.foldr (fun T y => T y) y

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma wv_append {K : Set E} (l : List (K → K)) (T : K → K) (y : K) :
    wv (l ++ [T]) y = wv l (T y) := by
  simp [wv, List.foldr_append]

lemma wv_affine {K : Set E} (l : List (K → K)) (hl : ∀ T ∈ l, A.AffineOn T) :
    A.AffineOn (wv l) := by
  induction l with
  | nil => intro x y z t _ _ hz; simpa [wv] using hz
  | cons T l ih =>
    intro x y z t h0 h1 hz
    have h := ih (fun S hS => hl S (List.mem_cons_of_mem _ hS)) x y z t h0 h1 hz
    exact hl T List.mem_cons_self _ _ _ t h0 h1 h

omit [NormedSpace ℝ E] in
lemma wv_isometry {K : Set E} (l : List (K → K)) (hl : ∀ T ∈ l, Isometry T) :
    Isometry (wv l) := by
  induction l with
  | nil => exact isometry_id
  | cons T l ih =>
    exact (hl T List.mem_cons_self).comp (ih fun S hS => hl S (List.mem_cons_of_mem _ hS))


/-- Namioka–Asplund step: a point fixed by the average of finitely many affine isometries is
fixed by each of them. -/
lemma fixed_of_avg {K : Set E} (hK : Convex ℝ K) (hKw : IsCompact (toWeakSpace ℝ E '' K))
    (u : Finset (K → K)) (hu : ∀ T ∈ u, A.AffineOn T ∧ Isometry T) (x0 : K)
    (hx0 : (x0 : E) = ∑ T ∈ u, ((u.card : ℝ)⁻¹) • (T x0 : E)) : ∀ T ∈ u, T x0 = x0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨T1, hT1u, hT1⟩ := h
  set J := u.filter (fun T => T x0 ≠ x0) with hJdef
  have hJ : J.Nonempty := ⟨T1, Finset.mem_filter.2 ⟨hT1u, hT1⟩⟩
  set δ := J.inf' hJ (fun T => ‖(T x0 : E) - x0‖) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef, Finset.lt_inf'_iff]
    intro T hT
    have hne := (Finset.mem_filter.1 hT).2
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h => hne (Subtype.ext h)
  set Aset : Set E := range (fun l : List u => (wv (l.map Subtype.val) x0 : E)) with hAdef
  have hAK : Aset ⊆ K := by rintro _ ⟨l, rfl⟩; exact (wv _ x0).2
  obtain ⟨g, γ, ⟨_, ⟨l, rfl⟩, hga⟩, hsmall⟩ :=
    small_slice hK hKw hAK (countable_range _) (range_nonempty _) (half_pos hδ)
  set L := l.map Subtype.val with hLdef
  have hLu : ∀ T ∈ L, T ∈ u := by
    intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact x.2
  have hRaff := wv_affine L fun T hT => (hu T (hLu T hT)).1
  have hRiso := wv_isometry L fun T hT => (hu T (hLu T hT)).2
  have hmemA : ∀ T ∈ u, (wv L (T x0) : E) ∈ Aset := by
    intro T hT
    refine ⟨l ++ [⟨T, hT⟩], ?_⟩
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [wv_append]
  have hcard : (0 : ℝ) < u.card := by exact_mod_cast Finset.card_pos.2 ⟨T1, hT1u⟩
  obtain ⟨T, hTu, hTx, hgT⟩ : ∃ T ∈ u, T x0 ≠ x0 ∧ γ < g (wv L (T x0)) := by
    by_contra hc
    push Not at hc
    have hsum := affine_sum hK hRaff u (fun _ => ((u.card : ℝ)⁻¹)) (fun T => T x0) x0
      (fun _ _ => (inv_pos.2 hcard).le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']) hx0
    have hg := congrArg g hsum
    simp only [map_sum, map_smul, smul_eq_mul] at hg
    have hlt : ∑ T ∈ u, (u.card : ℝ)⁻¹ * g (wv L (T x0)) <
        ∑ T ∈ u, (u.card : ℝ)⁻¹ * g (wv L x0) := by
      apply Finset.sum_lt_sum
      · intro T hT
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hcard).le
        by_cases hTx : T x0 = x0
        · rw [hTx]
        · exact (hc T hT hTx).trans hga.le
      · exact ⟨T1, hT1u, mul_lt_mul_of_pos_left ((hc T1 hT1u hT1).trans_lt hga)
          (inv_pos.2 hcard)⟩
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul,
      ← hg] at hlt
    exact lt_irrefl _ hlt
  have h1 := hsmall _ (hmemA T hTu) _ ⟨l, rfl⟩ hgT hga
  have h2 : ‖(wv L (T x0) : E) - wv L x0‖ = ‖(T x0 : E) - x0‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← Subtype.dist_eq, ← Subtype.dist_eq, hRiso.dist_eq]
  have h3 : δ ≤ ‖(T x0 : E) - x0‖ :=
    Finset.inf'_le _ (Finset.mem_filter.2 ⟨hTu, hTx⟩)
  linarith

theorem main : A.Statement := by
  intro E _ _ K hne hconv hKw S hS _
  classical
  have hKc : IsClosed K := isClosed_of_weak hKw.isClosed
  let t : S → Set (WeakSpace ℝ E) := fun T =>
    toWeakSpace ℝ E '' (Subtype.val '' {x : K | (T : K → K) x = x})
  have htc : ∀ T, IsClosed (t T) := by
    intro T
    obtain ⟨hTa, hTi⟩ := hS T T.2
    apply isClosed_weak
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s r hs hr hsr
      refine ⟨⟨_, hconv a.2 b.2 hs hr hsr⟩, ?_, rfl⟩
      simp only [mem_ofPred_eq] at ha hb ⊢
      apply Subtype.ext
      have := hTa a b ⟨_, hconv a.2 b.2 hs hr hsr⟩ s hs (by linarith)
        (by simp only; rw [show r = 1 - s by linarith])
      rw [this, ha, hb]
      simp only
      rw [show r = 1 - s by linarith]
    · exact hKc.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_eq hTi.continuous continuous_id)
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, ⟨x, hxK, rfl⟩, hw⟩ := hKw.inter_iInter_nonempty t htc (fun u => by
    set v : Finset (K → K) := u.image Subtype.val with hvdef
    have hv : ∀ T ∈ v, A.AffineOn T ∧ Isometry T := by
      intro T hT
      obtain ⟨T', -, rfl⟩ := Finset.mem_image.1 hT
      exact hS _ T'.2
    obtain ⟨p, hp⟩ : ∃ p : K, ∀ T ∈ v, T p = p := by
      by_cases hvne : v.Nonempty
      · have hcard : (0 : ℝ) < v.card := by exact_mod_cast Finset.card_pos.2 hvne
        let T0 : K → K := fun x => ⟨∑ T ∈ v, ((v.card : ℝ)⁻¹) • (T x : E),
          hconv.sum_mem (fun _ _ => by positivity)
            (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun T _ => (T x).2)⟩
        have hT0a : A.AffineOn T0 := by
          intro a b c r h0 h1 hc
          simp only [T0]
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [(hv T hT).1 a b c r h0 h1 hc]
          module
        have hT0c : Continuous T0 :=
          Continuous.subtype_mk (continuous_finsetSum _ fun T hT =>
            continuous_const.smul (continuous_subtype_val.comp (hv T hT).2.continuous)) _
        obtain ⟨p, hp⟩ := exists_fixed hconv hKw ⟨z, hz⟩ T0 hT0a hT0c
        refine ⟨p, fixed_of_avg hconv hKw v hv p ?_⟩
        exact (congrArg Subtype.val hp).symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hvne
        exact ⟨⟨z, hz⟩, by simp [hvne]⟩
    refine ⟨toWeakSpace ℝ E p, ⟨p, p.2, rfl⟩, ?_⟩
    simp only [mem_iInter]
    intro T hT
    exact ⟨p, ⟨p, hp T (Finset.mem_image_of_mem _ hT), rfl⟩, rfl⟩)
  refine ⟨⟨x, hxK⟩, fun T hT => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := mem_iInter.1 hw ⟨T, hT⟩
  have hyx' : (y : E) = x := (toWeakSpace ℝ E).injective hyx
  have : y = ⟨x, hxK⟩ := Subtype.ext hyx'
  rw [← this]
  exact hy

end TuriMath.RyllNardzewski
