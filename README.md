# Ryll-Nardzewski fixed-point theorem

Let `E` be a real normed space (completeness is not assumed) and `K ⊆ E` a nonempty convex set that is compact in the weak topology `σ(E, E*)`. Let `S` be a set of maps `K → K`, each affine on `K` and an isometry for the norm distance, and closed under composition (the semigroup form; the group form is a special case). Then there is a point `x ∈ K` fixed by every map in `S`.

**Source:** Wikipedia, "Ryll-Nardzewski fixed-point theorem"; C. Ryll-Nardzewski, *Proc. Fifth Berkeley Sympos. Math. Statist. Probab.* II, Part 1 (1967) 55–61; proof after I. Namioka and E. Asplund, *Bull. AMS* 73 (1967) 443–445.
**Status:** verified, Tier 3.

## What is checked

`Theorems/RyllNardzewski/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The route avoids Krein–Milman and Namioka's joint-continuity theorem. The Namioka–Asplund dentability lemma (`small_slice`) is proved by Zorn's lemma (a minimal weakly closed set on which every functional attains its supremum over the closed convex hull), Baire category on that compact set, Hahn–Banach and a convex-join estimate. Affine isometries are shown to be weakly continuous via Mazur's theorem on sublevel sets. For finitely many maps, a fixed point comes from a Cesàro-mean argument for the average map; the general case follows from the finite intersection property. The closure of `S` under composition is not needed: the proof works with words in the maps.

Main Mathlib lemmas: `Convex.toWeakSpace_closure`, `banach_steinhaus`, `NormedSpace.inclusionInDoubleDualLi`, `geometric_hahn_banach_closed_point`, `zorn_superset_nonempty`, `nonempty_interior_of_iUnion_of_closed`, `IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`, `mem_convexJoin`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
