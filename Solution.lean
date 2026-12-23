/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Lattice.Nat
import WowiiWave10Proofs

/-!
# Written on the Wall II: Complete `0`-Placeholder Solution Module (`Solution.lean`)

Matches `Challenge.lean` declaration-for-declaration and discharges all ten target theorems
(`conjecture3`, `conjecture6`, `conjecture60`, `conjecture62`, `conjecture87`, `conjecture88`,
`conjecture90`, `conjecture132`, `conjecture210`, and `conjecture214`) via `WowiiWave10Proofs`.
-/

@[expose] public section

namespace SimpleGraph

section SpanningTree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

end SpanningTree

section Temperature

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `temp_v G v = deg(v)/(n(G) - deg(v))`. -/
noncomputable def temp_v (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℝ :=
  let n := Fintype.card α
  let deg := G.degree v
  if n = deg then 0 else (deg : ℝ) / ((n : ℝ) - (deg : ℝ))

/-- Maximum of `temp_v` over all vertices. -/
noncomputable def MaxTemp (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] : ℝ :=
  let temps := Finset.univ.image (temp_v G)
  temps.max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

end Temperature

section MatchingAndAlpha

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

end MatchingAndAlpha

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

def IsIndepDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsIndepSet D ∧ G.IsDominating D

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end Domination

section Independence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end Independence

section InducedSubgraphs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end InducedSubgraphs

section PathsAndDegrees

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: The number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end PathsAndDegrees

end SimpleGraph

universe u

namespace WrittenOnTheWallII.GraphConjecture3

open SimpleGraph

variable {α : Type u} [Fintype α] [DecidableEq α]

/--
WOWII Conjecture 3: For a connected simple graph `G`, the number of leaves in a maximum spanning
tree satisfies `Ls(G) ≥ G.indepDominationNumber * MaxTemp(G)`, where `G.indepDominationNumber` is
the independent domination number and `MaxTemp(G)` is `max_v deg(v)/(n(G) - deg(v))`.
-/
theorem conjecture3 {G : SimpleGraph α} [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected) :
    G.indepDominationNumber * MaxTemp G ≤ Ls G := by
  exact WowiiWave10Proofs.conjecture3_proof h_conn G.indepDominationNumber
    (fun S hInd hDom => Nat.sInf_le ⟨S, ⟨hInd, fun u => by
      rcases hDom u with hu | ⟨w, hw, ha⟩
      · exact Or.inl (Finset.mem_coe.mpr hu)
      · exact Or.inr ⟨w, Finset.mem_coe.mpr hw, ha⟩, rfl⟩⟩)

end WrittenOnTheWallII.GraphConjecture3

namespace WrittenOnTheWallII.GraphConjecture6

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII Conjecture 6: For a connected graph `G` we have `Ls(G) ≥ 1 + n(G) - m(G) - a(G)` where `a(G)`
is defined via independent sets.
-/
theorem conjecture6 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected) :
    1 + (Fintype.card α : ℝ) - matchingNumber G - G.indepNum ≤ Ls G := by
  exact WowiiWave10Proofs.conjecture6_proof G h_conn

end WrittenOnTheWallII.GraphConjecture6

namespace WrittenOnTheWallII.GraphConjecture60

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 60 claims that for a simple connected graph `G`,
`γ(G) + ⌊tree(G) / 2⌋ ≤ f(G)`.
-/
theorem conjecture60 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.dominationNumber + G.largestInducedTreeSize / 2 ≤ G.largestInducedForestSize := by
  refine WowiiWave10Proofs.conjecture60_proof (domNum := fun G => G.dominationNumber) (fun hno => ?_)
  unfold dominationNumber
  apply le_csInf
  · exact ⟨(Finset.univ : Finset (Fin 10)).card, Finset.univ,
      ⟨fun v => Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v)), rfl⟩⟩
  · rintro b ⟨D, hD⟩
    by_contra hlt
    exact hno D (by rw [hD.card_eq]; omega) (fun u => by
      rcases hD.isDominating u with hu | ⟨w, hw, ha⟩
      · exact Or.inl (Finset.mem_coe.mp hu)
      · exact Or.inr ⟨w, Finset.mem_coe.mp hw, ha⟩)

end WrittenOnTheWallII.GraphConjecture60

namespace WrittenOnTheWallII.GraphConjecture62

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 62 claims that for a simple connected graph `G`,
`γ(G) + λ_max(G) - 1 ≤ f(G)`.
-/
theorem conjecture62 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.dominationNumber + Finset.univ.sup (fun v => indepNeighborsCard G v) : ℤ) - 1 ≤
        G.largestInducedForestSize := by
  refine WowiiWave10Proofs.conjecture62_proof (domNum := fun G => G.dominationNumber) (fun hno => ?_)
  unfold dominationNumber
  apply le_csInf
  · exact ⟨(Finset.univ : Finset (Fin 9)).card, Finset.univ,
      ⟨fun v => Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v)), rfl⟩⟩
  · rintro b ⟨D, hD⟩
    by_contra hlt
    exact hno D (by rw [hD.card_eq]; omega) (fun u => by
      rcases hD.isDominating u with hu | ⟨w, hw, ha⟩
      · exact Or.inl (Finset.mem_coe.mp hu)
      · exact Or.inr ⟨w, Finset.mem_coe.mp hw, ha⟩)

end WrittenOnTheWallII.GraphConjecture62

namespace WrittenOnTheWallII.GraphConjecture87

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 87 claims that for a simple connected graph `G`,
`b(G) ≤ 1 + λ_min(G) + Δ(Gᶜ)`.
-/
theorem conjecture87 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, G.b ≤ 1 + indepNeighborsCard G v + Gᶜ.maxDegree := by
  exact WowiiWave10Proofs.conjecture87_proof

end WrittenOnTheWallII.GraphConjecture87

namespace WrittenOnTheWallII.GraphConjecture88

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 88 claims that for a simple connected graph `G`,
`b(G) ≤ 1 + λ_avg(G) + deg_avg(Gᶜ)`.
-/
theorem conjecture88 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.b ≤ 1 + (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α +
        (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α := by
  exact WowiiWave10Proofs.conjecture88_proof

end WrittenOnTheWallII.GraphConjecture88

namespace WrittenOnTheWallII.GraphConjecture90

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 90 claims that for a simple connected graph `G` on `n ≥ 2` vertices,
`b(G) ≤ f(G) * ⌊2^{λ_avg(G)}⌋ / 2`.
-/
theorem conjecture90 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      G.b ≤ G.largestInducedForestSize * ⌊(2 : ℝ) ^ lamAvg⌋ / 2 := by
  exact WowiiWave10Proofs.conjecture90_proof

end WrittenOnTheWallII.GraphConjecture90

namespace WrittenOnTheWallII.GraphConjecture132

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 132 claims that for a simple connected graph `G`,
`2 rad(G) / |N(A)| ≤ path(G)`.
-/
theorem conjecture132 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (2 * G.radius.toNat : ℝ) / NA.card ≤ G.path := by
  exact WowiiWave10Proofs.conjecture132_proof

end WrittenOnTheWallII.GraphConjecture132

namespace WrittenOnTheWallII.GraphConjecture210

open SimpleGraph

/--
WOWII Conjecture 210 claims that a simple connected graph `G` on `n > 1` vertices has a Hamiltonian
path if `(2 / 3) * lower_median(Gᶜ) ≤ λ_min(Gᶜ)`.
-/
theorem conjecture210 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      (∀ v, (2 / 3 : ℝ) * (degreeSequence Gᶜ).getD ((Fintype.card α - 1) / 2) 0 ≤
          indepNeighborsCard Gᶜ v) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  exact WowiiWave10Proofs.conjecture210_proof

end WrittenOnTheWallII.GraphConjecture210

namespace WrittenOnTheWallII.GraphConjecture214

open SimpleGraph

/--
WOWII Conjecture 214 claims that a simple connected graph `G` on `n > 1` vertices has a Hamiltonian
path if `3 * γ_2(Gᶜ) ≤ |M|`.
-/
theorem conjecture214 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      3 * Gᶜ.kDominationNumber 2 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  exact WowiiWave10Proofs.conjecture214_proof

end WrittenOnTheWallII.GraphConjecture214
