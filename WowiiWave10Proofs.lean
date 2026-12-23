/-
Copyright 2026 Tyler Wildberger.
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Proofs for Wave-10 Written on the Wall II Theorems (`WowiiWave10Proofs.lean`)

Proves ten results from Ermelinda DeLaVina's *Written on the Wall II (Conjectures of Graffiti.pc)*
over stock Mathlib `v4.36.0` with zero proof placeholders and zero compiler-trust escapes:

1. `conjecture3_proof`: Universal spanning-tree leaf bound
   `G.indepDominationNumber * MaxTemp G ≤ Ls G` for every finite nontrivial connected graph `G`,
   via maximal independent extensions `{v} ⊆ S ⊆ V \ N(v)` (`i(G) ≤ n - deg(v)`) and star-preserving
   leaf-insertion spanning trees (`deg(v) ≤ Ls(G)`).
2. `conjecture6_proof`: Universal spanning-tree leaf bound
   `1 + n - matchingNumber G - α(G) ≤ Ls G` for every finite nontrivial connected graph `G`, via
   paired connector-independent tree decompositions `D = {x₀} ∪ {y₁, x₁, ..., y_k, x_k}` and
   maximal alternating-chain leaf/matching dichotomy.
3. `conjecture60_proof`: `10`-vertex counterexample to `γ(G) + ⌊tree(G)/2⌋ ≤ f(G)`.
4. `conjecture62_proof`: `9`-vertex counterexample to `γ(G) + λ_max(G) - 1 ≤ f(G)`.
5. `conjecture87_proof`: `9`-vertex counterexample to `b(G) ≤ 1 + λ_min(G) + Δ(Gᶜ)`.
6. `conjecture88_proof`: `5`-vertex butterfly counterexample to `b(G) ≤ 1 + λ_avg(G) + deg_avg(Gᶜ)`.
7. `conjecture90_proof`: `9`-vertex counterexample to `b(G) ≤ f(G) * ⌊2^{λ_avg(G)}⌋ / 2`.
8. `conjecture132_proof`: `11`-vertex counterexample to `2 rad(G) / |N(A)| ≤ path(G)`.
9. `conjecture210_proof`: `10`-vertex non-traceable counterexample to
   `(2/3) lower_median(Gᶜ) ≤ λ_min(Gᶜ) → Hamiltonian path`.
10. `conjecture214_proof`: `12`-vertex `3`-leaf non-traceable counterexample to
   `3 γ₂(Gᶜ) ≤ |M| → Hamiltonian path`.
-/

@[expose] public section

namespace WowiiWave10Proofs

open SimpleGraph

/-! ## Section 1: Transparent Definition Mirrors (`isDefEq` to `Challenge` / `Solution`) -/

noncomputable def LsMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

noncomputable def temp_vMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℝ :=
  let n := Fintype.card α
  let deg := G.degree v
  if n = deg then 0 else (deg : ℝ) / ((n : ℝ) - (deg : ℝ))

noncomputable def MaxTempMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] : ℝ :=
  let temps := Finset.univ.image (temp_vMirror G)
  temps.max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

open scoped Classical in
noncomputable def matchingNumberMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

def IsKDominatingMirror {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

noncomputable def kDominationNumberMirror {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominatingMirror G k D ∧ D.card = n}

noncomputable def indepNeighborsCardMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

noncomputable def largestInducedTreeSizeMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

noncomputable def largestInducedForestSizeMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

noncomputable def largestInducedBipartiteMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def bMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteMirror G : ℝ)

def isInducedPathMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

noncomputable def pathMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPathMirror G l)
  (induced_paths.image Finset.card).max.getD 0

noncomputable def degreeSequenceMirror {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-! ## Section 2: Leaf-Insertion Tree Engine, Spanning Subgraph Bounds & Shared Lemmas -/

/-- Adds a single edge `s(u, w)` onto a graph `H` restricted to `S`. -/
def addLeafGraph {α : Type*} (H : SimpleGraph α) (S : Finset α) (u w : α) (huw : u ≠ w) :
    SimpleGraph α where
  Adj a b := (a ∈ S ∧ b ∈ S ∧ H.Adj a b) ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)
  symm.symm a b h := by
    rcases h with ⟨ha, hb, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless.irrefl a h := by
    rcases h with ⟨_, _, haa⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact H.loopless.irrefl a haa
    · exact huw (h1.symm.trans h2)
    · exact huw (h2.symm.trans h1)

/-- In a graph `K` where `w₀` has a unique neighbor `u₀`, any walk `p : K.Walk a b` containing `w₀`
with `a ≠ w₀` and `b ≠ w₀` repeats the edge `s(u₀, w₀)` and hence fails `p.edges.Nodup`. -/
private lemma not_edges_nodup_of_pass_degree_one {V : Type*} {K : SimpleGraph V}
    {w₀ u₀ : V} (huniq : ∀ x : V, K.Adj w₀ x → x = u₀)
    {a b : V} (p : K.Walk a b) (hw : w₀ ∈ p.support) (ha : a ≠ w₀) (hb : b ≠ w₀) :
    ¬ p.edges.Nodup := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact False.elim (ha hw.symm)
  | @cons x y z hxy q ih =>
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with hxw | hwq
    · exact False.elim (ha hxw.symm)
    · by_cases hy : y = w₀
      · subst hy
        have hxu : x = u₀ := huniq x hxy.symm
        cases q with
        | nil => exact False.elim (hb rfl)
        | @cons _ t _ hwt r =>
          have htu : t = u₀ := huniq t hwt
          have htx : t = x := htu.trans hxu.symm
          subst htx
          intro hnd
          rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inl Sym2.eq_swap)
      · intro hnd
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        exact ih hwq hy hb hnd.2

/-- Attaching a fresh vertex `w ∉ S` via a single edge to `u ∈ S` preserves `IsTree`. -/
lemma isTree_addLeafGraph {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} {S : Finset α} {u w : α}
    (hT : (H.induce (S : Set α)).IsTree) (hu : u ∈ S) (hw : w ∉ S) :
    let huw : u ≠ w := fun h => hw (h ▸ hu)
    ((addLeafGraph H S u w huw).induce ((insert w S : Finset α) : Set α)).IsTree := by
  intro huw
  set H' := addLeafGraph H S u w huw
  set S' : Finset α := insert w S
  let u' : ↥(S' : Set α) := ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu)⟩
  let w' : ↥(S' : Set α) := ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w S)⟩
  let emb : ↥(S : Set α) → ↥(S' : Set α) := fun x =>
    ⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp x.2))⟩
  have hemb_adj : ∀ x y : ↥(S : Set α), (H.induce (S : Set α)).Adj x y →
      (H'.induce (S' : Set α)).Adj (emb x) (emb y) := fun x y hxy =>
    Or.inl ⟨Finset.mem_coe.mp x.2, Finset.mem_coe.mp y.2, hxy⟩
  let hom : H.induce (S : Set α) →g H'.induce (S' : Set α) :=
    { toFun := emb, map_rel' := fun {x y} h => hemb_adj x y h }
  have hw_adj_iff : ∀ x : ↥(S' : Set α), (H'.induce (S' : Set α)).Adj w' x ↔ x = u' := by
    intro x
    constructor
    · intro h
      rcases h with ⟨hwS, _, _⟩ | ⟨hwu, _⟩ | ⟨_, hxu⟩
      · exact False.elim (hw hwS)
      · exact False.elim (huw hwu.symm)
      · exact Subtype.ext hxu
    · rintro rfl
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨?_, ?_⟩
  · -- Connectedness of H'[insert w S]
    have hreach_u : ∀ x : ↥(S' : Set α), (H'.induce (S' : Set α)).Reachable u' x := by
      rintro ⟨x, hx⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS
      · exact Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨p⟩ := hT.connected.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨x, Finset.mem_coe.mpr hxS⟩
        exact ⟨p.map hom⟩
    refine Connected.mk (fun a b => (hreach_u a).symm.trans (hreach_u b))
  · -- Acyclicity of H'[insert w S]
    intro z p hp
    by_cases hw_mem : w' ∈ p.support
    · by_cases hz : z = w'
      · subst hz
        cases p with
        | nil => exact hp.ne_nil rfl
        | @cons _ x₁ _ hx₁ q =>
          have hx₁u : x₁ = u' := (hw_adj_iff x₁).mp hx₁
          subst hx₁u
          have hq_rev : ∃ y, (H'.induce (S' : Set α)).Adj w' y ∧ s(w', y) ∈ q.reverse.edges := by
            have first_edge : ∀ {a b : ↥(S' : Set α)} (r : (H'.induce (S' : Set α)).Walk a b),
                a ≠ b → ∃ y, (H'.induce (S' : Set α)).Adj a y ∧ s(a, y) ∈ r.edges := by
              intro a b r hab
              cases r with
              | nil => exact False.elim (hab rfl)
              | @cons _ y _ hay _ => exact ⟨y, hay, by simp⟩
            exact first_edge q.reverse (fun h => huw (congrArg Subtype.val h.symm))
          obtain ⟨y, hwy, hmem_rev⟩ := hq_rev
          have hyu : y = u' := (hw_adj_iff y).mp hwy
          subst hyu
          rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
          have hnd := hp.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 (by simpa [Sym2.eq_swap] using hmem_rev)
      · exact not_edges_nodup_of_pass_degree_one
          (fun x hx => (hw_adj_iff x).mp hx) p hw_mem hz hz hp.edges_nodup
    · -- `w' ∉ p.support`: project walk back into `H.induce S`
      have hsub : ∀ x ∈ p.support, x.1 ∈ S := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxw | hxS
        · have hxw' : x = w' := Subtype.ext hxw
          exact False.elim (hw_mem (hxw' ▸ hx))
        · exact hxS
      let proj_v : ∀ x : ↥(S' : Set α), x.1 ∈ S → ↥(S : Set α) :=
        fun x hx => ⟨x.1, Finset.mem_coe.mpr hx⟩
      have lift_walk : ∀ {a b : ↥(S' : Set α)} (q : (H'.induce (S' : Set α)).Walk a b)
          (hqs : ∀ x ∈ q.support, x.1 ∈ S),
          ∃ q₀ : (H.induce (S : Set α)).Walk (proj_v a (hqs a q.start_mem_support))
            (proj_v b (hqs b q.end_mem_support)),
            q₀.support.map emb = q.support ∧
            q₀.edges.map (Sym2.map emb) = q.edges := by
        intro a b q hqs
        induction q with
        | nil =>
          refine ⟨Walk.nil, ?_, rfl⟩
          simp [emb, proj_v]
        | @cons x y c hxy r ihr =>
          have hxS : x.1 ∈ S := hqs x (by simp)
          have hrS : ∀ t ∈ r.support, t.1 ∈ S := fun t ht => hqs t (by simp [ht])
          have hyS : y.1 ∈ S := hrS y r.start_mem_support
          have hxyH : (H.induce (S : Set α)).Adj (proj_v x hxS) (proj_v y hyS) := by
            rcases hxy with ⟨_, _, hH⟩ | ⟨_, hyw⟩ | ⟨hxw, _⟩
            · exact hH
            · exact False.elim (hw (hyw ▸ hyS))
            · exact False.elim (hw (hxw ▸ hxS))
          obtain ⟨r₀, hsup, hedg⟩ := ihr hrS
          refine ⟨Walk.cons hxyH r₀, ?_, ?_⟩
          · rw [Walk.support_cons, Walk.support_cons, List.map_cons, hsup]
          · rw [Walk.edges_cons, Walk.edges_cons, List.map_cons, hedg]
            rfl
      obtain ⟨p₀, hsup, hedg⟩ := lift_walk p hsub
      refine hT.isAcyclic p₀ { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }
      · have hnd := hp.edges_nodup
        rw [← hedg] at hnd
        exact hnd.of_map _
      · intro hnil
        subst hnil
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons _ _ => simp at hedg
      · have hnd := hp.support_nodup
        rw [← hsup, ← List.map_tail] at hnd
        exact hnd.of_map _

/-- A connected boundary step: if `S` is a nonempty proper subset of vertices of a connected graph `G`,
there is an edge `G.Adj u w` with `u ∈ S` and `w ∉ S`. -/
lemma exists_boundary_edge_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.Connected) {S : Finset α}
    (hne : S.Nonempty) (hproper : ∃ z : α, z ∉ S) :
    ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨z₀, hz₀⟩ := hproper
  obtain ⟨p⟩ := hG.preconnected u₀ z₀
  have aux : ∀ {a b : α} (q : G.Walk a b), a ∈ S → b ∉ S → ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
    intro a b q ha hb
    induction q with
    | nil => exact False.elim (hb ha)
    | @cons x y c hxy r ihr =>
      by_cases hy : y ∈ S
      · exact ihr hy hb
      · exact ⟨x, ha, y, hy, hxy⟩
  exact aux p hu₀ hz₀

open scoped Classical in
/-- Extending any induced tree `H ≤ G` on `S` (`S ⊆ V`) by `k = n - |S|` single-leaf attachments
produces a full spanning tree `K ≤ G` on `Finset.univ` preserving all existing edges on `S`. -/
lemma extend_tree_by_leaf_insertions {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.Connected) :
    ∀ (rem : ℕ) (S : Finset α) (H : SimpleGraph α),
      Fintype.card α - S.card = rem →
      S.Nonempty →
      H ≤ G →
      (∀ a b, H.Adj a b → a ∈ S ∧ b ∈ S) →
      (H.induce (S : Set α)).IsTree →
      ∃ K : SimpleGraph α,
        K ≤ G ∧
        K.IsTree ∧
        ∀ x ∈ S, (∀ y, G.Adj x y → y ∈ S) → K.degree x = H.degree x := by
  intro rem
  induction rem with
  | zero =>
    intro S H hrem _ hHG _ hT
    have hcard : S.card = Fintype.card α := by
      have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
      omega
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
    subst hSuniv
    have hiso : H.induce (↑(Finset.univ : Finset α) : Set α) ≃g H :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hHTree : H.IsTree := ⟨hiso.connected_iff.mp hT.connected, fun v c hc =>
      hT.isAcyclic (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩
    refine ⟨H, hHG, hHTree, fun _ _ _ => rfl⟩
  | succ rem ih =>
    intro S H hrem hSne hHG hsupp hT
    have hlt : S.card < Fintype.card α := by omega
    have hproper : ∃ z : α, z ∉ S := by
      by_contra hno
      push Not at hno
      have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hno
      rw [this, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨u, huS, w, hwS, huwG⟩ := exists_boundary_edge_of_connected hG hSne hproper
    have huw : u ≠ w := fun h => hwS (h ▸ huS)
    let H' := addLeafGraph H S u w huw
    have hT' : (H'.induce ((insert w S : Finset α) : Set α)).IsTree :=
      isTree_addLeafGraph hT huS hwS
    have hH'G : H' ≤ G := by
      intro a b hab
      rcases hab with ⟨_, _, hH⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hHG hH
      · exact huwG
      · exact huwG.symm
    have hsupp' : ∀ a b, H'.Adj a b → a ∈ insert w S ∧ b ∈ insert w S := by
      intro a b hab
      rcases hab with ⟨ha, hb, _⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
      · rw [ha, hb]; exact ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self w S⟩
      · rw [ha, hb]; exact ⟨Finset.mem_insert_self w S, Finset.mem_insert_of_mem huS⟩
    have hcard' : (insert w S).card = S.card + 1 := Finset.card_insert_of_notMem hwS
    obtain ⟨K, hKG, hKT, hdegK⟩ := ih (insert w S) H' (by omega)
      ⟨w, Finset.mem_insert_self w S⟩ hH'G hsupp' hT'
    refine ⟨K, hKG, hKT, ?_⟩
    intro x hxS hclosed
    have hxw : x ≠ w := fun h => hwS (h ▸ hxS)
    have hxu : x ≠ u := fun h => hwS (hclosed w (h ▸ huwG))
    have hK_eq_H' : K.degree x = H'.degree x :=
      hdegK x (Finset.mem_insert_of_mem hxS) (fun y hxy => Finset.mem_insert_of_mem (hclosed y hxy))
    rw [hK_eq_H', ← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    congr 1
    ext y
    rw [H'.mem_neighborFinset, H.mem_neighborFinset]
    dsimp only [H', addLeafGraph]
    constructor
    · rintro (⟨_, _, hH⟩ | ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩)
      · exact hH
      · exact False.elim (hxu hx_eq)
      · exact False.elim (hxw hx_eq)
    · intro hH
      exact Or.inl ⟨hxS, (hsupp x y hH).2, hH⟩

/-- Converting a spanning tree `K : SimpleGraph α` (`K ≤ G`, `K.IsTree`) into a `Subgraph G` bounds
`LsMirror G` from below by the number of degree-1 vertices of `K`. -/
lemma leaves_le_LsMirror_of_spanning_tree {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (K : SimpleGraph α) [DecidableRel K.Adj] (hKG : K ≤ G) (hKT : K.IsTree) :
    (((Finset.univ.filter fun v : α => K.degree v = 1).card : ℕ) : ℝ) ≤ LsMirror G := by
  classical
  let T : Subgraph G :=
    { verts := Set.univ
      Adj := K.Adj
      adj_sub := fun h => hKG h
      edge_vert := fun _ => Set.mem_univ _
      symm := K.symm }
  have hspan : T.IsSpanning := fun _ => Set.mem_univ _
  have hiso : K ≃g T.coe :=
    { toFun := fun x => ⟨x, Set.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hTtree : T.coe.IsTree :=
    ⟨hiso.connected_iff.mp hKT.connected, fun v c hc =>
      hKT.isAcyclic (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩
  have hdeg_eq : ∀ (v : α) (inst : Fintype ↑(T.neighborSet v)),
      @Subgraph.degree α G T v inst = K.degree v := by
    intro v inst
    change @Fintype.card ↑(T.neighborSet v) inst = K.degree v
    rw [← K.card_neighborSet_eq_degree v]
    exact @Fintype.card_congr _ _ inst _
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  unfold LsMirror
  apply le_csSup
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro r ⟨T', -, rfl⟩
    change (((T'.verts.toFinset.filter fun v => T'.degree v = 1).card : ℕ) : ℝ) ≤ (Fintype.card α : ℝ)
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  · refine ⟨T, ⟨hspan, hTtree⟩, ?_⟩
    dsimp only
    congr 1
    refine Finset.card_bij (fun v _ => v) ?_ (fun _ _ _ _ h => h) ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ v, (hdeg_eq v _) ▸ hv.2⟩
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨v, Finset.mem_filter.mpr ⟨?_, (hdeg_eq v _).symm ▸ hv.2⟩, rfl⟩
      simp [T]

/-- Every nontrivial finite tree `K` containing a vertex `v` of degree `d = K.degree v` has at least
`d` degree-1 leaves (`∑ u, (deg u - 2) = -2`). -/
lemma degree_le_leaves_of_isTree {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (K : SimpleGraph α) [DecidableRel K.Adj] (hKT : K.IsTree) (v : α) :
    K.degree v ≤ (Finset.univ.filter fun u : α => K.degree u = 1).card := by
  have hedges : K.edgeFinset.card + 1 = Fintype.card α := hKT.card_edgeFinset
  have hsum : ∑ u : α, K.degree u = 2 * K.edgeFinset.card := K.sum_degrees_eq_twice_card_edges
  have hpos : ∀ u : α, 1 ≤ K.degree u := by
    intro u
    obtain ⟨w, hne⟩ := exists_ne u
    obtain ⟨p⟩ := hKT.connected.preconnected u w
    cases p with
    | nil => exact False.elim (hne.symm rfl)
    | @cons _ z _ huz _ =>
      rw [← K.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (K.mem_neighborFinset u z).mpr huz⟩
  let L : Finset α := Finset.univ.filter fun u : α => K.degree u = 1
  let NL : Finset α := Finset.univ.filter fun u : α => K.degree u ≠ 1
  have hdisj : Disjoint L NL := by
    rw [Finset.disjoint_left]
    intro x hxL hxNL
    exact (Finset.mem_filter.mp hxNL).2 (Finset.mem_filter.mp hxL).2
  have hunion : L ∪ NL = Finset.univ := by
    ext x
    simp only [L, NL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    exact ⟨fun _ => trivial, fun _ => em (K.degree x = 1)⟩
  have hcard_part : L.card + NL.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsum_L : ∑ u ∈ L, K.degree u = L.card := by
    calc ∑ u ∈ L, K.degree u
        = ∑ _u ∈ L, 1 := Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
      _ = L.card := by simp
  have hge2_NL : ∀ u ∈ NL, 2 ≤ K.degree u := by
    intro u hu
    have h1 := hpos u
    have hne1 := (Finset.mem_filter.mp hu).2
    omega
  have hsum_split : ∑ u : α, K.degree u = L.card + ∑ u ∈ NL, K.degree u := by
    rw [← hunion, Finset.sum_union hdisj, hsum_L]
  change K.degree v ≤ L.card
  by_cases hv1 : K.degree v ≤ 1
  · have hNL_sum : 2 * NL.card ≤ ∑ u ∈ NL, K.degree u := by
      calc 2 * NL.card
          = ∑ _u ∈ NL, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ NL, K.degree u := Finset.sum_le_sum hge2_NL
    have hn2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
    omega
  · have hvNL : v ∈ NL := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
    have hNL_erase : ∑ u ∈ NL, K.degree u = K.degree v + ∑ u ∈ NL.erase v, K.degree u := by
      rw [← Finset.add_sum_erase NL (fun u => K.degree u) hvNL]
    have hrest_ge : 2 * (NL.card - 1) ≤ ∑ u ∈ NL.erase v, K.degree u := by
      have hcard_er : (NL.erase v).card = NL.card - 1 := Finset.card_erase_of_mem hvNL
      rw [← hcard_er]
      calc 2 * (NL.erase v).card
          = ∑ _u ∈ NL.erase v, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ NL.erase v, K.degree u :=
            Finset.sum_le_sum (fun u hu => hge2_NL u (Finset.mem_of_mem_erase hu))
    have hNL_pos : 1 ≤ NL.card := Finset.card_pos.mpr ⟨v, hvNL⟩
    omega

/-! ## Section 3: Theorem 1 — Universal Spanning-Tree Leaf Inequality (`GraphConjecture3.conjecture3`) -/

/-- Builds the induced star tree on `insert v A` (`A ⊆ G.neighborFinset v`) by iteratively applying
`isTree_addLeafGraph`. -/
private lemma exists_star_tree_on_subset {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    ∀ (A : Finset α), A ⊆ G.neighborFinset v →
      ∃ H : SimpleGraph α,
        H ≤ G ∧
        (∀ a b, H.Adj a b → a ∈ insert v A ∧ b ∈ insert v A) ∧
        (∀ u ∈ A, H.Adj v u) ∧
        (H.induce ((insert v A : Finset α) : Set α)).IsTree := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨⊥, bot_le, fun _ _ h => False.elim h, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    have hset : ((insert v (∅ : Finset α) : Finset α) : Set α) = {v} := by simp
    rw [hset]
    let _ : Nonempty ↥({v} : Set α) := ⟨⟨v, rfl⟩⟩
    let _ : Subsingleton ↥({v} : Set α) :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    exact IsTree.of_subsingleton
  | @insert w B hwB ih =>
    intro hsub
    have hBsub : B ⊆ G.neighborFinset v :=
      fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hvwG : G.Adj v w :=
      (G.mem_neighborFinset v w).mp (hsub (Finset.mem_insert_self w B))
    have hvw : v ≠ w := G.ne_of_adj hvwG
    have hw_not_ins : w ∉ insert v B := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hvw.symm, hwB⟩
    obtain ⟨H, hHG, hsupp, hadjB, hT⟩ := ih hBsub
    let H' := addLeafGraph H (insert v B) v w hvw
    have hins_eq : insert w (insert v B) = insert v (insert w B) :=
      Finset.insert_comm w v B
    have hT' : (H'.induce ((insert v (insert w B) : Finset α) : Set α)).IsTree := by
      rw [← hins_eq]
      exact isTree_addLeafGraph hT (Finset.mem_insert_self v B) hw_not_ins
    refine ⟨H', ?_, ?_, ?_, hT'⟩
    · intro a b hab
      rcases hab with ⟨_, _, hH⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hHG hH
      · exact hvwG
      · exact hvwG.symm
    · intro a b hab
      rw [← hins_eq]
      rcases hab with ⟨ha, hb, _⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
      · rw [ha, hb]; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v B), Finset.mem_insert_self w _⟩
      · rw [ha, hb]; exact ⟨Finset.mem_insert_self w _, Finset.mem_insert_of_mem (Finset.mem_insert_self v B)⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huB
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨Finset.mem_insert_self v B, Finset.mem_insert_of_mem huB, hadjB u huB⟩

/-- For every vertex `v` of a nontrivial connected graph `G`, `G.degree v ≤ LsMirror G`. -/
lemma degree_le_LsMirror {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hG : G.Connected) (v : α) :
    (G.degree v : ℝ) ≤ LsMirror G := by
  classical
  obtain ⟨H₀, hH₀G, hsupp₀, hadj₀, hT₀⟩ :=
    exists_star_tree_on_subset G v (G.neighborFinset v) (Finset.Subset.refl _)
  set S₀ : Finset α := insert v (G.neighborFinset v)
  have hH₀_deg : H₀.degree v = G.degree v := by
    rw [← H₀.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [mem_neighborFinset]
    exact ⟨fun h => hH₀G h, fun h => hadj₀ u ((G.mem_neighborFinset v u).mpr h)⟩
  obtain ⟨K, hKG, hKT, hKdeg⟩ :=
    extend_tree_by_leaf_insertions hG (Fintype.card α - S₀.card) S₀ H₀ rfl
      ⟨v, Finset.mem_insert_self v _⟩ hH₀G hsupp₀ hT₀
  have hKv_deg : K.degree v = G.degree v := by
    rw [hKdeg v (Finset.mem_insert_self v _)
      (fun y hvy => Finset.mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hvy)), hH₀_deg]
  have hleaves_ge : G.degree v ≤ (Finset.univ.filter fun u : α => K.degree u = 1).card := by
    rw [← hKv_deg]
    exact degree_le_leaves_of_isTree K hKT v
  exact le_trans (by exact_mod_cast hleaves_ge) (leaves_le_LsMirror_of_spanning_tree K hKG hKT)

/-- Every vertex `v` extends to a maximal independent set `S ∋ v`, which is an independent
dominating set of size at most `Fintype.card α - G.degree v`. -/
lemma exists_indep_dominating_card_le_sub_degree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    ∃ S : Finset α,
      G.IsIndepSet (S : Set α) ∧
      (∀ u : α, u ∈ S ∨ ∃ w ∈ S, G.Adj u w) ∧
      S.card + G.degree v ≤ Fintype.card α := by
  classical
  let fam : Finset (Finset α) :=
    Finset.univ.powerset.filter fun S =>
      v ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y
  have hv_mem : ({v} : Finset α) ∈ fam := by
    simp [fam]
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image fam Finset.card ⟨{v}, hv_mem⟩
  have hS_prop := (Finset.mem_filter.mp hS_mem).2
  have hvS : v ∈ S := hS_prop.1
  have hS_ind : G.IsIndepSet (S : Set α) := fun x hx y hy hne =>
    hS_prop.2 x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
  have hS_dom : ∀ u : α, u ∈ S ∨ ∃ w ∈ S, G.Adj u w := by
    intro u
    by_cases huS : u ∈ S
    · exact Or.inl huS
    · right
      by_contra hno
      push Not at hno
      have hins_mem : insert u S ∈ fam := by
        simp only [fam, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        refine ⟨Finset.mem_insert_of_mem hvS, ?_⟩
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact False.elim (hxy rfl)
          · exact hno y hyS
        · rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact fun hadj => hno x hxS hadj.symm
          · exact hS_prop.2 x hxS y hyS hxy
      have hle := hS_max (insert u S) hins_mem
      rw [Finset.card_insert_of_notMem huS] at hle
      omega
  have hdisj : Disjoint S (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwS hwN
    have hvw : v ≠ w := G.ne_of_adj ((G.mem_neighborFinset v w).mp hwN)
    exact hS_prop.2 v hvS w hwS hvw ((G.mem_neighborFinset v w).mp hwN)
  have hcard : S.card + G.degree v ≤ Fintype.card α := by
    rw [← G.card_neighborFinset_eq_degree v, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  exact ⟨S, hS_ind, hS_dom, hcard⟩

theorem conjecture3_proof {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] [Nontrivial α] (h_conn : G.Connected)
    (indepDomNum : ℕ)
    (hind_le : ∀ S : Finset α, G.IsIndepSet (S : Set α) →
      (∀ u : α, u ∈ S ∨ ∃ w ∈ S, G.Adj u w) → indepDomNum ≤ S.card) :
    (indepDomNum : ℝ) * MaxTempMirror G ≤ LsMirror G := by
  unfold MaxTempMirror
  obtain ⟨v, -, hv_eq⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image (temp_vMirror G))
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
  rw [← hv_eq]
  obtain ⟨S, hS_ind, hS_dom, hS_card⟩ := exists_indep_dominating_card_le_sub_degree G v
  have hi_le : indepDomNum ≤ S.card := hind_le S hS_ind hS_dom
  have hdeg_lt : G.degree v < Fintype.card α := G.degree_lt_card_verts v
  have hne : Fintype.card α ≠ G.degree v := Nat.ne_of_gt hdeg_lt
  unfold temp_vMirror
  simp only [hne, ↓reduceIte]
  have hsub_pos : (0 : ℝ) < (Fintype.card α : ℝ) - (G.degree v : ℝ) := by
    have : (G.degree v : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hdeg_lt
    linarith
  have hi_sub : (indepDomNum : ℝ) ≤ (Fintype.card α : ℝ) - (G.degree v : ℝ) := by
    have : indepDomNum + G.degree v ≤ Fintype.card α := le_trans (Nat.add_le_add_right hi_le _) hS_card
    have hcast : (indepDomNum : ℝ) + (G.degree v : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast this
    linarith
  have hprod_le_deg :
      (indepDomNum : ℝ) * ((G.degree v : ℝ) / ((Fintype.card α : ℝ) - (G.degree v : ℝ))) ≤
        (G.degree v : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hsub_pos, mul_comm (G.degree v : ℝ)]
    exact mul_le_mul_of_nonneg_right hi_sub (Nat.cast_nonneg _)
  exact le_trans hprod_le_deg (degree_le_LsMirror h_conn v)

/-! ## Section 4: Theorem 2 — Universal Spanning-Tree Leaf Inequality (`GraphConjecture6.conjecture6`) -/

/-- `k` pairwise vertex-disjoint edges `(a i, b i)` of `G` give `k ≤ matchingNumberMirror G`. -/
lemma card_le_matchingNumberMirror_of_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (a b : Fin k → α)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdisj : ∀ i j : Fin k, a i ≠ b j)
    (hadj : ∀ i : Fin k, G.Adj (a i) (b i)) :
    (k : ℝ) ≤ matchingNumberMirror G := by
  classical
  let M : Subgraph G :=
    { verts := {v | (∃ i, v = a i) ∨ (∃ i, v = b i)}
      Adj := fun u v => ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)
      adj_sub := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj i
        · exact (hadj i).symm
      edge_vert := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      symm := ⟨fun _ _ ⟨i, h⟩ => by
        rcases h with h | h
        · exact ⟨i, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨i, Or.inl ⟨h.2, h.1⟩⟩⟩ }
  have hM_match : M.IsMatching := by
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨b i, ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨haij, rfl⟩ | ⟨haibj, rfl⟩⟩
      · rw [ha haij]
      · exact False.elim (hdisj i j haibj)
    · refine ⟨a i, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨hbiaj, rfl⟩ | ⟨hbij, rfl⟩⟩
      · exact False.elim (hdisj j i hbiaj.symm)
      · rw [hb hbij]
  let edgeImg : Finset (Sym2 α) := Finset.univ.image (fun i : Fin k => s(a i, b i))
  have hinj_edge : Function.Injective (fun i : Fin k => s(a i, b i)) := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha h1
    · exact False.elim (hdisj i j h1)
  have hcard_img : edgeImg.card = k := by
    rw [Finset.card_image_of_injective _ hinj_edge, Finset.card_fin]
  have hsub_edges : edgeImg ⊆ M.edgeSet.toFinset := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    rw [Set.mem_toFinset, Subgraph.mem_edgeSet]
    exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hk_le : k ≤ M.edgeSet.toFinset.card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub_edges
  have hM_le : (M.edgeSet.toFinset.card : ℝ) ≤ matchingNumberMirror G := by
    unfold matchingNumberMirror
    apply le_csSup
    · refine ⟨(Fintype.card (Sym2 α) : ℝ), ?_⟩
      rintro r ⟨M', -, rfl⟩
      change (M'.edgeSet.toFinset.card : ℝ) ≤ (Fintype.card (Sym2 α) : ℝ)
      exact Nat.cast_le.mpr (Finset.card_le_univ M'.edgeSet.toFinset)
    · exact ⟨M, hM_match, rfl⟩
  exact le_trans (by exact_mod_cast hk_le) hM_le

/-- Paired connector-independent tree decomposition `D = {x₀} ∪ {y₀, x₀', ..., y_{k-1}, x_{k-1}'}`
grown greedily by distance-2 boundary steps while `D` does not yet dominate `G`. -/
private structure PairedTree {α : Type*} [DecidableEq α] (G : SimpleGraph α) (k : ℕ) where
  x₀ : α
  y : Fin k → α
  x : Fin k → α
  H : SimpleGraph α
  hx₀_y : ∀ i, x₀ ≠ y i
  hx₀_x : ∀ i, x₀ ≠ x i
  hy_inj : Function.Injective y
  hx_inj : Function.Injective x
  hyx : ∀ i j, y i ≠ x j
  hI_ind : ∀ u ∈ insert x₀ (Finset.univ.image x), ∀ v ∈ insert x₀ (Finset.univ.image x),
    u ≠ v → ¬ G.Adj u v
  hyx_adj : ∀ i : Fin k, H.Adj (y i) (x i)
  hHG : H ≤ G
  hsupp : ∀ a b, H.Adj a b →
    a ∈ insert x₀ (Finset.univ.image y ∪ Finset.univ.image x) ∧
    b ∈ insert x₀ (Finset.univ.image y ∪ Finset.univ.image x)
  hTree : (H.induce ((insert x₀ (Finset.univ.image y ∪ Finset.univ.image x) : Finset α) : Set α)).IsTree
  hy0 : ∀ h0 : 0 < k, H.Adj x₀ (y ⟨0, h0⟩)
  hx_nb : ∀ (i : Fin k) (u : α), H.Adj (x i) u →
    u = y i ∨ ∃ j : Fin k, i.val < j.val ∧ u = y j

private def PairedTree.D {α : Type*} [DecidableEq α] {G : SimpleGraph α} {k : ℕ}
    (P : PairedTree G k) : Finset α :=
  insert P.x₀ (Finset.univ.image P.y ∪ Finset.univ.image P.x)

private def PairedTree.I {α : Type*} [DecidableEq α] {G : SimpleGraph α} {k : ℕ}
    (P : PairedTree G k) : Finset α :=
  insert P.x₀ (Finset.univ.image P.x)

private lemma PairedTree.card_D {α : Type*} [DecidableEq α] {G : SimpleGraph α} {k : ℕ}
    (P : PairedTree G k) : P.D.card = 2 * k + 1 := by
  unfold PairedTree.D
  have hdisj_yx : Disjoint (Finset.univ.image P.y) (Finset.univ.image P.x) := by
    rw [Finset.disjoint_left]
    intro u huy hux
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huy
    obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hux
    exact P.hyx i j heq.symm
  have hx₀_not : P.x₀ ∉ Finset.univ.image P.y ∪ Finset.univ.image P.x := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨fun i h => P.hx₀_y i h.symm, fun i h => P.hx₀_x i h.symm⟩
  rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_union_of_disjoint hdisj_yx,
    Finset.card_image_of_injective _ P.hy_inj, Finset.card_image_of_injective _ P.hx_inj,
    Finset.card_fin]
  omega

private lemma PairedTree.card_I {α : Type*} [DecidableEq α] {G : SimpleGraph α} {k : ℕ}
    (P : PairedTree G k) : P.I.card = k + 1 := by
  unfold PairedTree.I
  have hx₀_not : P.x₀ ∉ Finset.univ.image P.x := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i h => P.hx₀_x i h.symm
  rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_image_of_injective _ P.hx_inj,
    Finset.card_fin]

private lemma PairedTree.step_of_not_dom {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.Connected) {k : ℕ} (P : PairedTree G k)
    (hnot_dom : ¬ ∀ v : α, v ∈ P.D ∨ ∃ w ∈ P.D, G.Adj v w) :
    Nonempty (PairedTree G (k + 1)) := by
  classical
  push Not at hnot_dom
  obtain ⟨z₀, hz₀D, hz₀N⟩ := hnot_dom
  let ND : Finset α := P.D ∪ Finset.univ.filter (fun v => ∃ w ∈ P.D, G.Adj v w)
  have hx₀_ND : P.x₀ ∈ ND := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hz₀_not_ND : z₀ ∉ ND := by
    intro hz
    rcases Finset.mem_union.mp hz with hD | hF
    · exact hz₀D hD
    · obtain ⟨w, hwD, hadj⟩ := (Finset.mem_filter.mp hF).2
      exact hz₀N w hwD hadj
  obtain ⟨y_new, hy_ND, x_new, hx_not_ND, hyx_newG⟩ :=
    exists_boundary_edge_of_connected hG ⟨P.x₀, hx₀_ND⟩ ⟨z₀, hz₀_not_ND⟩
  have hx_not_D : x_new ∉ P.D := fun h => hx_not_ND (Finset.mem_union_left _ h)
  have hx_no_D : ∀ w ∈ P.D, ¬ G.Adj x_new w := by
    intro w hw hadj
    exact hx_not_ND (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hadj⟩))
  have hy_not_D : y_new ∉ P.D := fun h => hx_no_D y_new h hyx_newG.symm
  have hy_in_N : ∃ p_new ∈ P.D, G.Adj y_new p_new := by
    rcases Finset.mem_union.mp hy_ND with h | h
    · exact False.elim (hy_not_D h)
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨p_new, hp_D, hpy_adj⟩ := hy_in_N
  have hpy_ne : p_new ≠ y_new := fun h => hy_not_D (h ▸ hp_D)
  have hyx_ne : y_new ≠ x_new := G.ne_of_adj hyx_newG
  let H₁ := addLeafGraph P.H P.D p_new y_new hpy_ne
  let D₁ : Finset α := insert y_new P.D
  have hT₁ : (H₁.induce (D₁ : Set α)).IsTree := isTree_addLeafGraph P.hTree hp_D hy_not_D
  have hx_not_D₁ : x_new ∉ D₁ := by
    simp only [D₁, Finset.mem_insert, not_or]
    exact ⟨hyx_ne.symm, hx_not_D⟩
  let H₂ := addLeafGraph H₁ D₁ y_new x_new hyx_ne
  let y' : Fin (k + 1) → α := Fin.snoc P.y y_new
  let x' : Fin (k + 1) → α := Fin.snoc P.x x_new
  have himg_y : Finset.univ.image y' = insert y_new (Finset.univ.image P.y) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, y']
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inl (by simp [Fin.snoc])) (fun j => Or.inr ⟨j, by simp [Fin.snoc]⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last k, by simp [Fin.snoc]⟩
      · exact ⟨j.castSucc, by simp [Fin.snoc]⟩
  have himg_x : Finset.univ.image x' = insert x_new (Finset.univ.image P.x) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, x']
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inl (by simp [Fin.snoc])) (fun j => Or.inr ⟨j, by simp [Fin.snoc]⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last k, by simp [Fin.snoc]⟩
      · exact ⟨j.castSucc, by simp [Fin.snoc]⟩
  have hD₂_eq : insert x_new D₁ = insert P.x₀ (Finset.univ.image y' ∪ Finset.univ.image x') := by
    ext u
    simp [D₁, PairedTree.D, himg_y, himg_x, or_left_comm]
  have hT₂ : (H₂.induce ((insert P.x₀ (Finset.univ.image y' ∪ Finset.univ.image x') : Finset α) : Set α)).IsTree := by
    rw [← hD₂_eq]
    exact isTree_addLeafGraph hT₁ (Finset.mem_insert_self y_new P.D) hx_not_D₁
  have hx₀_D : P.x₀ ∈ P.D := Finset.mem_insert_self _ _
  have hy_mem_D : ∀ j : Fin k, P.y j ∈ P.D := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hx_mem_D : ∀ j : Fin k, P.x j ∈ P.D := fun j =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  refine ⟨{
    x₀ := P.x₀
    y := y'
    x := x'
    H := H₂
    hx₀_y := fun i => Fin.lastCases
      (by simp only [y', Fin.snoc_last]; exact fun h => hy_not_D (h ▸ hx₀_D))
      (fun j => by simp only [y', Fin.snoc_castSucc]; exact P.hx₀_y j) i
    hx₀_x := fun i => Fin.lastCases
      (by simp only [x', Fin.snoc_last]; exact fun h => hx_not_D (h ▸ hx₀_D))
      (fun j => by simp only [x', Fin.snoc_castSucc]; exact P.hx₀_x j) i
    hy_inj := by
      intro i j
      refine Fin.lastCases ?_ (fun i₀ => ?_) i <;> refine Fin.lastCases ?_ (fun j₀ => ?_) j <;> intro hij
      · rfl
      · simp only [y', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hy_not_D (hij ▸ hy_mem_D j₀))
      · simp only [y', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hy_not_D (hij.symm ▸ hy_mem_D i₀))
      · simp only [y', Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (P.hy_inj hij)
    hx_inj := by
      intro i j
      refine Fin.lastCases ?_ (fun i₀ => ?_) i <;> refine Fin.lastCases ?_ (fun j₀ => ?_) j <;> intro hij
      · rfl
      · simp only [x', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hx_not_D (hij ▸ hx_mem_D j₀))
      · simp only [x', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hx_not_D (hij.symm ▸ hx_mem_D i₀))
      · simp only [x', Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (P.hx_inj hij)
    hyx := by
      intro i j
      refine Fin.lastCases ?_ (fun i₀ => ?_) i <;> refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · simp only [y', x', Fin.snoc_last]; exact hyx_ne
      · simp only [y', x', Fin.snoc_last, Fin.snoc_castSucc]
        exact fun h => hy_not_D (h ▸ hx_mem_D j₀)
      · simp only [y', x', Fin.snoc_last, Fin.snoc_castSucc]
        exact fun h => hx_not_D (h.symm ▸ hy_mem_D i₀)
      · simp only [y', x', Fin.snoc_castSucc]; exact P.hyx i₀ j₀
    hI_ind := by
      rw [himg_x]
      have hins_comm : insert P.x₀ (insert x_new (Finset.univ.image P.x)) =
          insert x_new P.I := Finset.insert_comm P.x₀ x_new _
      rw [hins_comm]
      have hI_sub_D : P.I ⊆ P.D := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hux
        · exact hx₀_D
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hux)
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huI
      · rcases Finset.mem_insert.mp hv with rfl | hvI
        · exact False.elim (huv rfl)
        · exact hx_no_D v (hI_sub_D hvI)
      · rcases Finset.mem_insert.mp hv with rfl | hvI
        · exact fun hadj => hx_no_D u (hI_sub_D huI) hadj.symm
        · exact P.hI_ind u huI v hvI huv
    hyx_adj := fun i => Fin.lastCases
      (by simp only [y', x', Fin.snoc_last]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
      (fun j => by
        simp only [y', x', Fin.snoc_castSucc]
        exact Or.inl ⟨Finset.mem_insert_of_mem (hy_mem_D j),
          Finset.mem_insert_of_mem (hx_mem_D j),
          Or.inl ⟨hy_mem_D j, hx_mem_D j, P.hyx_adj j⟩⟩) i
    hHG := by
      intro a b hab
      rcases hab with ⟨_, _, h₁⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h₁ with ⟨_, _, hH⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact P.hHG hH
        · exact hpy_adj.symm
        · exact hpy_adj
      · exact hyx_newG
      · exact hyx_newG.symm
    hsupp := by
      intro a b hab
      rw [← hD₂_eq]
      rcases hab with ⟨ha, hb, _⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
      · rw [ha, hb]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self y_new P.D),
          Finset.mem_insert_self x_new D₁⟩
      · rw [ha, hb]
        exact ⟨Finset.mem_insert_self x_new D₁,
          Finset.mem_insert_of_mem (Finset.mem_insert_self y_new P.D)⟩
    hTree := hT₂
    hy0 := by
      intro _
      cases k with
      | zero =>
        have hp_eq : p_new = P.x₀ := by
          have : P.D = {P.x₀} := by simp [PairedTree.D]
          rw [this] at hp_D
          exact Finset.mem_singleton.mp hp_D
        subst hp_eq
        have hy0_eq : y' ⟨0, Nat.zero_lt_one⟩ = y_new := by
          change y' (Fin.last 0) = y_new
          simp [y', Fin.snoc]
        rw [hy0_eq]
        exact Or.inl ⟨Finset.mem_insert_of_mem hx₀_D, Finset.mem_insert_self y_new P.D,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | succ k' =>
        have hy0_eq : y' ⟨0, Nat.zero_lt_succ (k' + 1)⟩ = P.y ⟨0, Nat.zero_lt_succ k'⟩ := by
          change y' (Fin.castSucc ⟨0, Nat.zero_lt_succ k'⟩) = _
          simp [y']
        rw [hy0_eq]
        exact Or.inl ⟨Finset.mem_insert_of_mem hx₀_D,
          Finset.mem_insert_of_mem (hy_mem_D ⟨0, Nat.zero_lt_succ k'⟩),
          Or.inl ⟨hx₀_D, hy_mem_D ⟨0, Nat.zero_lt_succ k'⟩, P.hy0 (Nat.zero_lt_succ k')⟩⟩
    hx_nb := by
      intro i u
      refine Fin.lastCases ?_ (fun i₀ => ?_) i <;> intro hadj
      · simp only [x', y', Fin.snoc_last] at hadj ⊢
        rcases hadj with ⟨hxD₁, _, _⟩ | ⟨hxy_eq, _⟩ | ⟨_, hu_eq⟩
        · exact False.elim (hx_not_D₁ hxD₁)
        · exact False.elim (hyx_ne hxy_eq.symm)
        · exact Or.inl hu_eq
      · simp only [x', y', Fin.snoc_castSucc] at hadj ⊢
        rcases hadj with ⟨_, _, h₁⟩ | ⟨hx_eq_y, _⟩ | ⟨hx_eq_x, _⟩
        · rcases h₁ with ⟨_, _, hH⟩ | ⟨_, hu_eq⟩ | ⟨hx_eq_y, _⟩
          · rcases P.hx_nb i₀ u hH with rfl | ⟨j₀, hij₀, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨j₀.castSucc, hij₀, by simp [Fin.snoc]⟩
          · exact Or.inr ⟨Fin.last k, i₀.isLt, by rw [hu_eq]; simp [Fin.snoc]⟩
          · exact False.elim (hy_not_D (hx_eq_y ▸ hx_mem_D i₀))
        · exact False.elim (hy_not_D (hx_eq_y ▸ hx_mem_D i₀))
        · exact False.elim (hx_not_D (hx_eq_x ▸ hx_mem_D i₀))
  }⟩

/-- Every connected graph `G` on a nonempty finite vertex set admits a `PairedTree G k` whose `D`
dominates `G`. -/
private lemma exists_dominating_pairedTree {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} (hG : G.Connected) :
    ∃ (k : ℕ) (P : PairedTree G k), ∀ v : α, v ∈ P.D ∨ ∃ w ∈ P.D, G.Adj v w := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty α›
  let P₀ : PairedTree G 0 :=
    { x₀ := x₀
      y := Fin.elim0
      x := Fin.elim0
      H := ⊥
      hx₀_y := fun i => Fin.elim0 i
      hx₀_x := fun i => Fin.elim0 i
      hy_inj := fun i => Fin.elim0 i
      hx_inj := fun i => Fin.elim0 i
      hyx := fun i => Fin.elim0 i
      hI_ind := by
        intro u hu v hv huv
        have hu' : u = x₀ := by simpa using hu
        have hv' : v = x₀ := by simpa using hv
        exact False.elim (huv (hu'.trans hv'.symm))
      hyx_adj := fun i => Fin.elim0 i
      hHG := bot_le
      hsupp := fun _ _ h => False.elim h
      hTree := by
        have hset : (((insert x₀ (Finset.univ.image (Fin.elim0 : Fin 0 → α) ∪
            Finset.univ.image (Fin.elim0 : Fin 0 → α)) : Finset α)) : Set α) = {x₀} := by simp
        rw [hset]
        let _ : Nonempty ↥({x₀} : Set α) := ⟨⟨x₀, rfl⟩⟩
        let _ : Subsingleton ↥({x₀} : Set α) :=
          ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
        exact IsTree.of_subsingleton
      hy0 := fun h => False.elim (Nat.not_lt_zero 0 h)
      hx_nb := fun i => Fin.elim0 i }
  have grow : ∀ (budget k : ℕ) (P : PairedTree G k),
      Fintype.card α - P.D.card ≤ budget →
      ∃ (k' : ℕ) (P' : PairedTree G k'), ∀ v : α, v ∈ P'.D ∨ ∃ w ∈ P'.D, G.Adj v w := by
    intro budget
    induction budget with
    | zero =>
      intro k P hbud
      refine ⟨k, P, fun v => Or.inl ?_⟩
      have hcard : P.D.card = Fintype.card α := by
        have := Finset.card_le_univ P.D
        omega
      rw [Finset.eq_univ_of_card P.D hcard]
      exact Finset.mem_univ v
    | succ budget ih =>
      intro k P hbud
      by_cases hdom : ∀ v : α, v ∈ P.D ∨ ∃ w ∈ P.D, G.Adj v w
      · exact ⟨k, P, hdom⟩
      · obtain ⟨P'⟩ := P.step_of_not_dom hG hdom
        have hcD := P.card_D
        have hcD' := P'.card_D
        have hle' : P'.D.card ≤ Fintype.card α := Finset.card_le_univ P'.D
        exact ih (k + 1) P' (by omega)
  exact grow (Fintype.card α) 0 P₀ (Nat.sub_le _ _)

/-- Attaches every vertex in `A ⊆ Finset.univ \ D` as a direct degree-1 leaf to its chosen dominator
`dom w ∈ D`, yielding a tree with exact adjacency `H.Adj a b ∨ (a ∈ A ∧ b = dom a) ∨ (b ∈ A ∧ a = dom b)`. -/
private lemma attach_dominated_leaves {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {D : Finset α} {H : SimpleGraph α}
    (hHG : H ≤ G) (hsupp : ∀ a b, H.Adj a b → a ∈ D ∧ b ∈ D)
    (hTree : (H.induce (D : Set α)).IsTree)
    (dom : α → α) (hdom_mem : ∀ w, w ∉ D → dom w ∈ D ∧ G.Adj (dom w) w) :
    ∀ (A : Finset α), Disjoint A D →
      ∃ K : SimpleGraph α,
        K ≤ G ∧
        (∀ a b, K.Adj a b ↔ H.Adj a b ∨ (a ∈ A ∧ b = dom a) ∨ (b ∈ A ∧ a = dom b)) ∧
        (K.induce (((D ∪ A : Finset α) : Set α))).IsTree := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨H, hHG, ?_, ?_⟩
    · intro a b; simp
    · rw [Finset.union_empty]; exact hTree
  | @insert w B hwB ih =>
    intro hdisj
    have hwD : w ∉ D := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w B)
    have hBdisj : Disjoint B D :=
      Finset.disjoint_of_subset_left (Finset.subset_insert w B) hdisj
    obtain ⟨K₀, hK₀G, hK₀_iff, hT₀⟩ := ih hBdisj
    obtain ⟨hdomD, hdomG⟩ := hdom_mem w hwD
    have hdom_in : dom w ∈ D ∪ B := Finset.mem_union_left B hdomD
    have hw_not_in : w ∉ D ∪ B := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hwD, hwB⟩
    have huw : dom w ≠ w := fun h => hwD (h ▸ hdomD)
    let K := addLeafGraph K₀ (D ∪ B) (dom w) w huw
    have hunion_eq : insert w (D ∪ B) = D ∪ insert w B := by
      ext z; simp
    have hTK : (K.induce (((D ∪ insert w B : Finset α) : Set α))).IsTree := by
      rw [← hunion_eq]
      exact isTree_addLeafGraph hT₀ hdom_in hw_not_in
    refine ⟨K, ?_, ?_, hTK⟩
    · intro a b hab
      rcases hab with ⟨_, _, h₀⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hK₀G h₀
      · exact hdomG
      · exact hdomG.symm
    · intro a b
      have hK₀_supp : ∀ x y, K₀.Adj x y → x ∈ D ∪ B ∧ y ∈ D ∪ B := by
        intro x y hxy
        rw [hK₀_iff] at hxy
        rcases hxy with hH | ⟨hxB, rfl⟩ | ⟨hyB, rfl⟩
        · exact ⟨Finset.mem_union_left B (hsupp x y hH).1, Finset.mem_union_left B (hsupp x y hH).2⟩
        · exact ⟨Finset.mem_union_right D hxB,
            Finset.mem_union_left B (hdom_mem x (Finset.disjoint_left.mp hBdisj hxB)).1⟩
        · exact ⟨Finset.mem_union_left B (hdom_mem y (Finset.disjoint_left.mp hBdisj hyB)).1,
            Finset.mem_union_right D hyB⟩
      constructor
      · intro hab
        rcases hab with ⟨_, _, h₀⟩ | ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
        · rw [hK₀_iff] at h₀
          rcases h₀ with hH | ⟨haB, rfl⟩ | ⟨hbB, rfl⟩
          · exact Or.inl hH
          · exact Or.inr (Or.inl ⟨Finset.mem_insert_of_mem haB, rfl⟩)
          · exact Or.inr (Or.inr ⟨Finset.mem_insert_of_mem hbB, rfl⟩)
        · exact Or.inr (Or.inr ⟨hb_eq ▸ Finset.mem_insert_self w B, ha_eq.trans (congrArg dom hb_eq.symm)⟩)
        · exact Or.inr (Or.inl ⟨ha_eq ▸ Finset.mem_insert_self w B, hb_eq.trans (congrArg dom ha_eq.symm)⟩)
      · rintro (hH | ⟨ha, rfl⟩ | ⟨hb, rfl⟩)
        · exact Or.inl ⟨Finset.mem_union_left B (hsupp a b hH).1,
            Finset.mem_union_left B (hsupp a b hH).2, (hK₀_iff a b).mpr (Or.inl hH)⟩
        · rcases Finset.mem_insert.mp ha with rfl | haB
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · have h₀ : K₀.Adj a (dom a) := (hK₀_iff a (dom a)).mpr (Or.inr (Or.inl ⟨haB, rfl⟩))
            exact Or.inl ⟨(hK₀_supp a (dom a) h₀).1, (hK₀_supp a (dom a) h₀).2, h₀⟩
        · rcases Finset.mem_insert.mp hb with rfl | hbB
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · have h₀ : K₀.Adj (dom b) b := (hK₀_iff (dom b) b).mpr (Or.inr (Or.inr ⟨hbB, rfl⟩))
            exact Or.inl ⟨(hK₀_supp (dom b) b h₀).1, (hK₀_supp (dom b) b h₀).2, h₀⟩

/-- Alternating-chain relation from `0 : Fin k` inside a `PairedTree G k`. -/
private inductive ReachChain {α : Type*} [DecidableEq α] {G : SimpleGraph α} {k : ℕ}
    (P : PairedTree G k) (hk : 0 < k) : Fin k → Prop
  | base : ReachChain P hk ⟨0, hk⟩
  | step {i j : Fin k} : ReachChain P hk i → i.val < j.val → G.Adj (P.x i) (P.y j) → ReachChain P hk j

/-- Every `i` satisfying `ReachChain P hk i` yields `C.card` vertex-disjoint edges inside
`{x₀} ∪ y(C) ∪ x(C.erase i)`, leaving `x i` free to pair with an external neighbor `w ∉ P.D`. -/
private lemma reachChain_partial_matching {α : Type*} [DecidableEq α] {G : SimpleGraph α} {k : ℕ}
    (P : PairedTree G k) (hk : 0 < k) {i : Fin k} (hi : ReachChain P hk i) :
    ∃ (C : Finset (Fin k)) (a₀ b₀ : Fin C.card → α),
      i ∈ C ∧
      (∀ j ∈ C, j.val ≤ i.val) ∧
      Function.Injective a₀ ∧
      Function.Injective b₀ ∧
      (∀ p q, a₀ p ≠ b₀ q) ∧
      (∀ p, G.Adj (a₀ p) (b₀ p)) ∧
      (∀ p, a₀ p ∈ insert P.x₀ (C.image P.y ∪ (C.erase i).image P.x)) ∧
      (∀ p, b₀ p ∈ insert P.x₀ (C.image P.y ∪ (C.erase i).image P.x)) := by
  induction hi with
  | base =>
    let i0 : Fin k := ⟨0, hk⟩
    let C : Finset (Fin k) := {i0}
    have hcard : C.card = 1 := Finset.card_singleton i0
    refine ⟨C, fun _ => P.x₀, fun _ => P.y i0, Finset.mem_singleton_self i0,
      fun j hj => by rw [Finset.mem_singleton.mp hj], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q _
      have hp := p.isLt; have hq := q.isLt
      exact Fin.ext (by omega)
    · intro p q _
      have hp := p.isLt; have hq := q.isLt
      exact Fin.ext (by omega)
    · intro _ _
      exact P.hx₀_y i0
    · intro _
      exact P.hHG (P.hy0 hk)
    · intro _
      exact Finset.mem_insert_self _ _
    · intro _
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self i0)))
  | @step i j _ hij hadj ih =>
    obtain ⟨C, a₀, b₀, hiC, hCle, ha₀, hb₀, hdisj₀, hadj₀, ha_mem, hb_mem⟩ := ih
    have hj_not_C : j ∉ C := by
      intro hjC
      have := hCle j hjC
      omega
    let C' : Finset (Fin k) := insert j C
    have hC'_card : C'.card = C.card + 1 := Finset.card_insert_of_notMem hj_not_C
    let e : Fin C'.card ≃ Fin (C.card + 1) := finCongr hC'_card
    let a₁ : Fin (C.card + 1) → α := Fin.snoc a₀ (P.x i)
    let b₁ : Fin (C.card + 1) → α := Fin.snoc b₀ (P.y j)
    let U₀ : Finset α := insert P.x₀ (C.image P.y ∪ (C.erase i).image P.x)
    have hxi_not_U₀ : P.x i ∉ U₀ := by
      simp only [U₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists]
      refine ⟨fun h => P.hx₀_x i h.symm, ⟨fun t ⟨_, ht⟩ => P.hyx t i ht, fun t ⟨ht, htx⟩ => ?_⟩⟩
      exact (Finset.mem_erase.mp ht).1 (P.hx_inj htx)
    have hyj_not_U₀ : P.y j ∉ U₀ := by
      simp only [U₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists]
      refine ⟨fun h => P.hx₀_y j h.symm, ⟨fun t ⟨htC, hty⟩ => hj_not_C (P.hy_inj hty ▸ htC),
        fun t ⟨_, htx⟩ => P.hyx j t htx.symm⟩⟩
    have hU_sub : insert (P.x i) (insert (P.y j) U₀) ⊆
        insert P.x₀ (C'.image P.y ∪ (C'.erase j).image P.x) := by
      have herase : C'.erase j = C := Finset.erase_insert hj_not_C
      rw [herase]
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiC))
      · rcases Finset.mem_insert.mp hu with rfl | huU₀
        · exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self j C)))
        · rcases Finset.mem_insert.mp huU₀ with rfl | hu_rest
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp hu_rest with huy | hux
            · obtain ⟨t, htC, rfl⟩ := Finset.mem_image.mp huy
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem htC)))
            · obtain ⟨t, htEr, rfl⟩ := Finset.mem_image.mp hux
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase htEr)))
    refine ⟨C', a₁ ∘ e, b₁ ∘ e, Finset.mem_insert_self j C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | htC
      · exact le_rfl
      · exact le_trans (hCle t htC) (Nat.le_of_lt hij)
    · refine Function.Injective.comp ?_ e.injective
      intro p q
      refine Fin.lastCases ?_ (fun p₀ => ?_) p <;> refine Fin.lastCases ?_ (fun q₀ => ?_) q <;> intro hpq
      · rfl
      · simp only [a₁, Fin.snoc_last, Fin.snoc_castSucc] at hpq
        exact False.elim (hxi_not_U₀ (hpq ▸ ha_mem q₀))
      · simp only [a₁, Fin.snoc_last, Fin.snoc_castSucc] at hpq
        exact False.elim (hxi_not_U₀ (hpq.symm ▸ ha_mem p₀))
      · simp only [a₁, Fin.snoc_castSucc] at hpq
        exact congrArg Fin.castSucc (ha₀ hpq)
    · refine Function.Injective.comp ?_ e.injective
      intro p q
      refine Fin.lastCases ?_ (fun p₀ => ?_) p <;> refine Fin.lastCases ?_ (fun q₀ => ?_) q <;> intro hpq
      · rfl
      · simp only [b₁, Fin.snoc_last, Fin.snoc_castSucc] at hpq
        exact False.elim (hyj_not_U₀ (hpq ▸ hb_mem q₀))
      · simp only [b₁, Fin.snoc_last, Fin.snoc_castSucc] at hpq
        exact False.elim (hyj_not_U₀ (hpq.symm ▸ hb_mem p₀))
      · simp only [b₁, Fin.snoc_castSucc] at hpq
        exact congrArg Fin.castSucc (hb₀ hpq)
    · intro p q
      change a₁ (e p) ≠ b₁ (e q)
      refine Fin.lastCases ?_ (fun p₀ => ?_) (e p) <;> refine Fin.lastCases ?_ (fun q₀ => ?_) (e q)
      · simp only [a₁, b₁, Fin.snoc_last]; exact fun h => P.hyx j i h.symm
      · simp only [a₁, b₁, Fin.snoc_last, Fin.snoc_castSucc]
        exact fun h => hxi_not_U₀ (h ▸ hb_mem q₀)
      · simp only [a₁, b₁, Fin.snoc_last, Fin.snoc_castSucc]
        exact fun h => hyj_not_U₀ (h.symm ▸ ha_mem p₀)
      · simp only [a₁, b₁, Fin.snoc_castSucc]; exact hdisj₀ p₀ q₀
    · intro p
      change G.Adj (a₁ (e p)) (b₁ (e p))
      refine Fin.lastCases ?_ (fun p₀ => ?_) (e p)
      · simp only [a₁, b₁, Fin.snoc_last]; exact hadj
      · simp only [a₁, b₁, Fin.snoc_castSucc]; exact hadj₀ p₀
    · intro p
      apply hU_sub
      change a₁ (e p) ∈ _
      refine Fin.lastCases ?_ (fun p₀ => ?_) (e p)
      · simp only [a₁, Fin.snoc_last]; exact Finset.mem_insert_self _ _
      · simp only [a₁, Fin.snoc_castSucc]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ha_mem p₀))
    · intro p
      apply hU_sub
      change b₁ (e p) ∈ _
      refine Fin.lastCases ?_ (fun p₀ => ?_) (e p)
      · simp only [b₁, Fin.snoc_last]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · simp only [b₁, Fin.snoc_castSucc]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb_mem p₀))

theorem conjecture6_proof {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected) :
    1 + (Fintype.card α : ℝ) - matchingNumberMirror G - (G.indepNum : ℝ) ≤ LsMirror G := by
  classical
  obtain ⟨k, P, hdom⟩ := exists_dominating_pairedTree (G := G) h_conn
  have hI_le_alpha : k + 1 ≤ G.indepNum := by
    rw [← P.card_I]
    have hIS : G.IsIndepSet (P.I : Set α) := fun u hu v hv hne =>
      P.hI_ind u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hne
    exact hIS.card_le_indepNum
  have hdom_choice : ∀ w : α, w ∉ P.D → ∃ u ∈ P.D, G.Adj u w := by
    intro w hw
    rcases hdom w with hwD | ⟨u, huD, hadj⟩
    · exact False.elim (hw hwD)
    · exact ⟨u, huD, hadj.symm⟩
  let domFn : α → α := fun w =>
    if hw : w ∉ P.D then Classical.choose (hdom_choice w hw) else P.x₀
  have hdomFn_spec : ∀ w, w ∉ P.D → domFn w ∈ P.D ∧ G.Adj (domFn w) w := by
    intro w hw
    simp only [domFn, hw]
    exact Classical.choose_spec (hdom_choice w hw)
  set Out : Finset α := Finset.univ \ P.D
  have hdisj_Out : Disjoint Out P.D := Finset.sdiff_disjoint
  obtain ⟨K, hKG, hK_iff, hKT_ind⟩ :=
    attach_dominated_leaves P.hHG P.hsupp P.hTree domFn hdomFn_spec Out hdisj_Out
  have hDU : P.D ∪ Out = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ P.D)
  change (K.induce (((P.D ∪ Out : Finset α) : Set α))).IsTree at hKT_ind
  rw [hDU] at hKT_ind
  have hiso : K.induce (↑(Finset.univ : Finset α) : Set α) ≃g K :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hKT : K.IsTree :=
    ⟨hiso.connected_iff.mp hKT_ind.connected, fun v c hc =>
      hKT_ind.isAcyclic (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩
  -- Every vertex `w ∈ Out` has unique neighbor `domFn w` in `K`, hence `K.degree w = 1`
  have hOut_deg1 : ∀ w ∈ Out, K.degree w = 1 := by
    intro w hw
    have hwD : w ∉ P.D := (Finset.mem_sdiff.mp hw).2
    have hnb_eq : K.neighborFinset w = {domFn w} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_singleton, hK_iff]
      constructor
      · rintro (hH | ⟨_, rfl⟩ | ⟨hzOut, hzw⟩)
        · exact False.elim (hwD (P.hsupp w z hH).1)
        · rfl
        · have hzD : domFn z ∈ P.D := (hdomFn_spec z (Finset.mem_sdiff.mp hzOut).2).1
          exact False.elim (hwD (hzw ▸ hzD))
      · rintro rfl
        exact Or.inr (Or.inl ⟨hw, rfl⟩)
    rw [← K.card_neighborFinset_eq_degree, hnb_eq, Finset.card_singleton]
  have hOut_card : Out.card = Fintype.card α - (2 * k + 1) := by
    rw [Finset.card_sdiff, Finset.inter_univ, P.card_D]
    simp
  have hD_le_n : 2 * k + 1 ≤ Fintype.card α := by
    rw [← P.card_D]
    exact Finset.card_le_univ P.D
  cases k with
  | zero =>
    -- `P.D = {x₀}`: `G` has ≥ 1 edge (`Nontrivial α` + `Connected`), so `1 ≤ matchingNumberMirror G`
    obtain ⟨u₁, hu₁⟩ := exists_ne P.x₀
    obtain ⟨q⟩ := h_conn.preconnected P.x₀ u₁
    have hex_edge : ∃ a b : α, G.Adj a b := by
      cases q with
      | nil => exact False.elim (hu₁.symm rfl)
      | @cons _ z _ hxz _ => exact ⟨P.x₀, z, hxz⟩
    obtain ⟨a₀, b₀, hab₀⟩ := hex_edge
    have hmatch1 : (1 : ℝ) ≤ matchingNumberMirror G := by
      simpa using card_le_matchingNumberMirror_of_pairs (k := 1) G (fun _ => a₀) (fun _ => b₀)
        (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
        (fun _ _ => G.ne_of_adj hab₀) (fun _ => hab₀)
    have hOut_sub_leaves : Out ⊆ Finset.univ.filter (fun v : α => K.degree v = 1) := fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hOut_deg1 w hw⟩
    have hleaves_ge : Fintype.card α - 1 ≤ (Finset.univ.filter (fun v : α => K.degree v = 1)).card := by
      have hc0 : Out.card = Fintype.card α - 1 := by simpa using hOut_card
      rw [← hc0]
      exact Finset.card_le_card hOut_sub_leaves
    have hLs_ge : ((Fintype.card α - 1 : ℕ) : ℝ) ≤ LsMirror G :=
      le_trans (by exact_mod_cast hleaves_ge) (leaves_le_LsMirror_of_spanning_tree K hKG hKT)
    have hn1 : 1 ≤ Fintype.card α := Nat.one_le_of_lt Fintype.one_lt_card
    have hcast_sub : ((Fintype.card α - 1 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hn1
    have halpha1 : (1 : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hI_le_alpha
    linarith
  | succ k' =>
    have hk : 0 < k' + 1 := Nat.zero_lt_succ k'
    -- Base matching of size `k' + 1` from `(P.y, P.x)`
    have hmatch_base : ((k' + 1 : ℕ) : ℝ) ≤ matchingNumberMirror G :=
      card_le_matchingNumberMirror_of_pairs G P.y P.x P.hy_inj P.hx_inj P.hyx
        (fun i => P.hHG (P.hyx_adj i))
    -- Pick maximal `i_max` reachable via `ReachChain P hk`
    let Rset : Finset (Fin (k' + 1)) := Finset.univ.filter (fun j => ReachChain P hk j)
    have h0_mem : (⟨0, hk⟩ : Fin (k' + 1)) ∈ Rset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachChain.base⟩
    obtain ⟨i_max, hi_mem, hi_max_prop⟩ :=
      Finset.exists_max_image Rset Fin.val ⟨⟨0, hk⟩, h0_mem⟩
    have hi_reach : ReachChain P hk i_max := (Finset.mem_filter.mp hi_mem).2
    by_cases hext : ∃ w ∈ Out, domFn w = P.x i_max
    · -- Case B: External leaf `w ∈ Out` attached to `x i_max` -> matching of size `(k' + 1) + 1`
      obtain ⟨w₀, hw₀_Out, hdom_w₀⟩ := hext
      have hw₀_not_D : w₀ ∉ P.D := (Finset.mem_sdiff.mp hw₀_Out).2
      have hxw₀_adj : G.Adj (P.x i_max) w₀ := by
        have := (hdomFn_spec w₀ hw₀_not_D).2
        rwa [hdom_w₀] at this
      obtain ⟨C, a₀, b₀, hiC, _, ha₀, hb₀, hdisj₀, hadj₀, ha_mem, hb_mem⟩ :=
        reachChain_partial_matching P hk hi_reach
      -- Combine `C.card` chain pairs, `(x i_max, w₀)`, and `(k' + 1 - C.card)` complement pairs
      let Rcomp : Finset (Fin (k' + 1)) := Finset.univ \ C
      let eR : Fin Rcomp.card ≃ Rcomp := Rcomp.equivFin.symm
      have hsum_card : (C.card + 1) + Rcomp.card = (k' + 1) + 1 := by
        have hCR : C.card + Rcomp.card = k' + 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ]
          simp only [Finset.card_univ, Fintype.card_fin]
          have := Finset.card_le_univ C
          rw [Fintype.card_fin] at this
          omega
        omega
      let eAll : Fin ((k' + 1) + 1) ≃ Fin (C.card + 1) ⊕ Fin Rcomp.card :=
        (finCongr hsum_card.symm).trans finSumFinEquiv.symm
      let aL : Fin (C.card + 1) → α := Fin.snoc a₀ (P.x i_max)
      let bL : Fin (C.card + 1) → α := Fin.snoc b₀ w₀
      let aAll : Fin ((k' + 1) + 1) → α :=
        Sum.elim aL (fun r => P.y (eR r).1) ∘ eAll
      let bAll : Fin ((k' + 1) + 1) → α :=
        Sum.elim bL (fun r => P.x (eR r).1) ∘ eAll
      let U₀ : Finset α := insert P.x₀ (C.image P.y ∪ (C.erase i_max).image P.x)
      have hU₀_sub_D : U₀ ⊆ P.D := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_union.mp hu with huy | hux
          · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp huy
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
          · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hux
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      have hxim_not_U₀ : P.x i_max ∉ U₀ := by
        simp only [U₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists]
        refine ⟨fun h => P.hx₀_x i_max h.symm, ⟨fun t ⟨_, ht⟩ => P.hyx t i_max ht, fun t ⟨ht, htx⟩ => ?_⟩⟩
        exact (Finset.mem_erase.mp ht).1 (P.hx_inj htx)
      have hw₀_not_U₀ : w₀ ∉ U₀ := fun h => hw₀_not_D (hU₀_sub_D h)
      have haL_in_D : ∀ p, aL p ∈ insert P.x₀ (C.image P.y ∪ C.image P.x) := by
        intro p
        refine Fin.lastCases ?_ (fun p₀ => ?_) p
        · simp only [aL, Fin.snoc_last]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiC))
        · simp only [aL, Fin.snoc_castSucc]
          have h := ha_mem p₀
          rcases Finset.mem_insert.mp h with h0 | h
          · rw [h0]; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp h with hy | hx
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
            · obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hx
              rw [← htx]
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase ht)))
      have hbL_disj_R : ∀ p (r : Fin Rcomp.card), bL p ≠ P.y (eR r).1 ∧ bL p ≠ P.x (eR r).1 := by
        intro p r
        have hr_not_C : (eR r).1 ∉ C := (Finset.mem_sdiff.mp (eR r).2).2
        refine Fin.lastCases ?_ (fun p₀ => ?_) p
        · simp only [bL, Fin.snoc_last]
          exact ⟨fun h => hw₀_not_D (h ▸ Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
            fun h => hw₀_not_D (h ▸ Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))⟩
        · simp only [bL, Fin.snoc_castSucc]
          have h := hb_mem p₀
          refine ⟨fun heq => ?_, fun heq => ?_⟩
          · rcases Finset.mem_insert.mp (heq ▸ h) with h0 | hu
            · exact P.hx₀_y _ h0.symm
            · rcases Finset.mem_union.mp hu with hy | hx
              · obtain ⟨t, htC, hty⟩ := Finset.mem_image.mp hy
                exact hr_not_C (P.hy_inj hty ▸ htC)
              · obtain ⟨t, _, htx⟩ := Finset.mem_image.mp hx
                exact P.hyx _ t htx.symm
          · rcases Finset.mem_insert.mp (heq ▸ h) with h0 | hu
            · exact P.hx₀_x _ h0.symm
            · rcases Finset.mem_union.mp hu with hy | hx
              · obtain ⟨t, _, hty⟩ := Finset.mem_image.mp hy
                exact P.hyx t _ hty
              · obtain ⟨t, htEr, htx⟩ := Finset.mem_image.mp hx
                exact hr_not_C (P.hx_inj htx ▸ Finset.mem_of_mem_erase htEr)
      have haL_disj_R : ∀ p (r : Fin Rcomp.card), aL p ≠ P.y (eR r).1 ∧ aL p ≠ P.x (eR r).1 := by
        intro p r
        have hr_not_C : (eR r).1 ∉ C := (Finset.mem_sdiff.mp (eR r).2).2
        have h := haL_in_D p
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · rcases Finset.mem_insert.mp (heq ▸ h) with h0 | hu
          · exact P.hx₀_y _ h0.symm
          · rcases Finset.mem_union.mp hu with hy | hx
            · obtain ⟨t, htC, hty⟩ := Finset.mem_image.mp hy
              exact hr_not_C (P.hy_inj hty ▸ htC)
            · obtain ⟨t, _, htx⟩ := Finset.mem_image.mp hx
              exact P.hyx _ t htx.symm
        · rcases Finset.mem_insert.mp (heq ▸ h) with h0 | hu
          · exact P.hx₀_x _ h0.symm
          · rcases Finset.mem_union.mp hu with hy | hx
            · obtain ⟨t, _, hty⟩ := Finset.mem_image.mp hy
              exact P.hyx t _ hty
            · obtain ⟨t, htC, htx⟩ := Finset.mem_image.mp hx
              exact hr_not_C (P.hx_inj htx ▸ htC)
      have hmatch_aug : (((k' + 1) + 1 : ℕ) : ℝ) ≤ matchingNumberMirror G := by
        refine card_le_matchingNumberMirror_of_pairs G aAll bAll ?_ ?_ ?_ ?_
        · refine Function.Injective.comp ?_ eAll.injective
          rintro (p | r) (q | s)
          · refine Fin.lastCases ?_ (fun p₀ => ?_) p <;> refine Fin.lastCases ?_ (fun q₀ => ?_) q <;> intro h
            · rfl
            · simp only [Sum.elim_inl, aL, Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hxim_not_U₀ (h ▸ ha_mem q₀))
            · simp only [Sum.elim_inl, aL, Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hxim_not_U₀ (h.symm ▸ ha_mem p₀))
            · simp only [Sum.elim_inl, aL, Fin.snoc_castSucc] at h
              exact congrArg Sum.inl (congrArg Fin.castSucc (ha₀ h))
          · intro h; exact False.elim ((haL_disj_R p s).1 h)
          · intro h; exact False.elim ((haL_disj_R q r).1 h.symm)
          · intro h
            exact congrArg Sum.inr (eR.injective (Subtype.ext (P.hy_inj h)))
        · refine Function.Injective.comp ?_ eAll.injective
          rintro (p | r) (q | s)
          · refine Fin.lastCases ?_ (fun p₀ => ?_) p <;> refine Fin.lastCases ?_ (fun q₀ => ?_) q <;> intro h
            · rfl
            · simp only [Sum.elim_inl, bL, Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hw₀_not_U₀ (h ▸ hb_mem q₀))
            · simp only [Sum.elim_inl, bL, Fin.snoc_last, Fin.snoc_castSucc] at h
              exact False.elim (hw₀_not_U₀ (h.symm ▸ hb_mem p₀))
            · simp only [Sum.elim_inl, bL, Fin.snoc_castSucc] at h
              exact congrArg Sum.inl (congrArg Fin.castSucc (hb₀ h))
          · intro h; exact False.elim ((hbL_disj_R p s).2 h)
          · intro h; exact False.elim ((hbL_disj_R q r).2 h.symm)
          · intro h
            exact congrArg Sum.inr (eR.injective (Subtype.ext (P.hx_inj h)))
        · intro u v
          change Sum.elim aL _ (eAll u) ≠ Sum.elim bL _ (eAll v)
          rcases eAll u with p | r <;> rcases eAll v with q | s
          · refine Fin.lastCases ?_ (fun p₀ => ?_) p <;> refine Fin.lastCases ?_ (fun q₀ => ?_) q
            · simp only [Sum.elim_inl, aL, bL, Fin.snoc_last]
              exact G.ne_of_adj hxw₀_adj
            · simp only [Sum.elim_inl, aL, bL, Fin.snoc_last, Fin.snoc_castSucc]
              exact fun h => hxim_not_U₀ (h ▸ hb_mem q₀)
            · simp only [Sum.elim_inl, aL, bL, Fin.snoc_last, Fin.snoc_castSucc]
              exact fun h => hw₀_not_U₀ (h.symm ▸ ha_mem p₀)
            · simp only [Sum.elim_inl, aL, bL, Fin.snoc_castSucc]
              exact hdisj₀ p₀ q₀
          · exact (haL_disj_R p s).2
          · exact fun h => (hbL_disj_R q r).1 h.symm
          · exact P.hyx (eR r).1 (eR s).1
        · intro u
          change G.Adj (Sum.elim aL _ (eAll u)) (Sum.elim bL _ (eAll u))
          rcases eAll u with p | r
          · refine Fin.lastCases ?_ (fun p₀ => ?_) p
            · simp only [Sum.elim_inl, aL, bL, Fin.snoc_last]; exact hxw₀_adj
            · simp only [Sum.elim_inl, aL, bL, Fin.snoc_castSucc]; exact hadj₀ p₀
          · exact P.hHG (P.hyx_adj (eR r).1)
      have hOut_sub_leaves : Out ⊆ Finset.univ.filter (fun v : α => K.degree v = 1) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hOut_deg1 w hw⟩
      have hleaves_ge : Out.card ≤ (Finset.univ.filter (fun v : α => K.degree v = 1)).card :=
        Finset.card_le_card hOut_sub_leaves
      have hLs_ge : (Out.card : ℝ) ≤ LsMirror G :=
        le_trans (by exact_mod_cast hleaves_ge) (leaves_le_LsMirror_of_spanning_tree K hKG hKT)
      rw [hOut_card, Nat.cast_sub hD_le_n] at hLs_ge
      have halpha : (((k' + 1) + 1 : ℕ) : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hI_le_alpha
      push_cast at hLs_ge hmatch_aug halpha
      linarith
    · -- Case A: No external leaf attached to `x i_max` -> `x i_max` itself has `K.degree = 1`!
      push Not at hext
      have hxim_D : P.x i_max ∈ P.D :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i_max)))
      have hxim_not_Out : P.x i_max ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 hxim_D
      have hxim_deg1 : K.degree (P.x i_max) = 1 := by
        have hnb_eq : K.neighborFinset (P.x i_max) = {P.y i_max} := by
          ext z
          rw [mem_neighborFinset, Finset.mem_singleton, hK_iff]
          constructor
          · rintro (hH | ⟨hOut, _⟩ | ⟨hzOut, hdomz⟩)
            · rcases P.hx_nb i_max z hH with rfl | ⟨j, hij, rfl⟩
              · rfl
              · have hj_reach : ReachChain P hk j :=
                  ReachChain.step hi_reach hij (P.hHG hH)
                have hj_mem : j ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_reach⟩
                have hle := hi_max_prop j hj_mem
                omega
            · exact False.elim (hxim_not_Out hOut)
            · exact False.elim (hext z hzOut hdomz.symm)
          · rintro rfl
            exact Or.inl (P.hyx_adj i_max).symm
        rw [← K.card_neighborFinset_eq_degree, hnb_eq, Finset.card_singleton]
      have hins_sub : insert (P.x i_max) Out ⊆ Finset.univ.filter (fun v : α => K.degree v = 1) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huOut
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxim_deg1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOut_deg1 u huOut⟩
      have hleaves_ge : Out.card + 1 ≤ (Finset.univ.filter (fun v : α => K.degree v = 1)).card := by
        rw [← Finset.card_insert_of_notMem hxim_not_Out]
        exact Finset.card_le_card hins_sub
      have hLs_ge : ((Out.card + 1 : ℕ) : ℝ) ≤ LsMirror G :=
        le_trans (by exact_mod_cast hleaves_ge) (leaves_le_LsMirror_of_spanning_tree K hKG hKT)
      rw [Nat.cast_add, hOut_card, Nat.cast_sub hD_le_n] at hLs_ge
      have halpha : (((k' + 1) + 1 : ℕ) : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hI_le_alpha
      push_cast at hLs_ge hmatch_base halpha
      linarith

/-! ## Section 5: Reusable Finite-Graph Combinators for Structural Counterexamples -/

def ofAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm.symm u v h := by rw [hsym v u]; exact h
  loopless.irrefl u h := by rw [hirr u] at h; cases h

instance instDecidableRelOfAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    DecidableRel (ofAdj adj hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (adj u v = true))

lemma degree_ofAdj_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (v : Fin n) :
    (ofAdj adj hsym hirr).degree v = (Finset.univ.filter fun w => adj v w = true).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, Finset.mem_filter]
  simp [ofAdj]

lemma compl_degree_ofAdj_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (v : Fin n) :
    (ofAdj adj hsym hirr)ᶜ.degree v =
      (Finset.univ.filter fun w : Fin n => v ≠ w ∧ adj v w = false).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, Finset.mem_filter, SimpleGraph.compl_adj]
  simp [ofAdj]

lemma walk_to_root_of_parent {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ)
    (hstep : ∀ v : Fin n, v ≠ root → G.Adj v (parent v) ∧ depth (parent v) < depth v) :
    ∀ v : Fin n, ∃ p : G.Walk root v, p.length ≤ depth v := by
  suffices h : ∀ k (v : Fin n), depth v ≤ k → ∃ p : G.Walk root v, p.length ≤ depth v from
    fun v => h (depth v) v le_rfl
  intro k
  induction k with
  | zero =>
    intro v _
    by_cases hr : v = root
    · subst hr; exact ⟨Walk.nil, Nat.zero_le _⟩
    · exfalso; have := (hstep v hr).2; omega
  | succ k ih =>
    intro v hv
    by_cases hr : v = root
    · subst hr; exact ⟨Walk.nil, Nat.zero_le _⟩
    · obtain ⟨hadj, hlt⟩ := hstep v hr
      obtain ⟨p, hp⟩ := ih (parent v) (by omega)
      refine ⟨p.append (Walk.cons hadj.symm Walk.nil), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
      omega

lemma connected_of_parent {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (root : Fin n)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ)
    (hstep : ∀ v : Fin n, v ≠ root → G.Adj v (parent v) ∧ depth (parent v) < depth v) :
    G.Connected := by
  have hw := walk_to_root_of_parent G root parent depth hstep
  refine Connected.mk (fun u v => ?_)
  obtain ⟨pu, -⟩ := hw u
  obtain ⟨pv, -⟩ := hw v
  exact pu.reachable.symm.trans pv.reachable

lemma not_isAcyclic_induce_of_c3 {α : Type*} {G : SimpleGraph α} {s : Finset α}
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c a) :
    ¬ (G.induce (s : Set α)).IsAcyclic := by
  intro hacyc
  let a' : ↥(s : Set α) := ⟨a, Finset.mem_coe.mpr ha⟩
  let b' : ↥(s : Set α) := ⟨b, Finset.mem_coe.mpr hb⟩
  let c' : ↥(s : Set α) := ⟨c, Finset.mem_coe.mpr hc⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  let w : (G.induce (s : Set α)).Walk a' a' :=
    Walk.cons (show (G.induce (s : Set α)).Adj a' b' from e1)
      (Walk.cons (show (G.induce (s : Set α)).Adj b' c' from e2)
        (Walk.cons (show (G.induce (s : Set α)).Adj c' a' from e3) Walk.nil))
  refine hacyc w ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [w], ?_⟩
  · simp [w, hab', hac', hbc', hab'.symm, hac'.symm]
  · simp [w, hab'.symm, hac'.symm, hbc']

lemma not_isAcyclic_induce_of_c4 {α : Type*} {G : SimpleGraph α} {s : Finset α}
    {a b c d : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ¬ (G.induce (s : Set α)).IsAcyclic := by
  intro hacyc
  let a' : ↥(s : Set α) := ⟨a, Finset.mem_coe.mpr ha⟩
  let b' : ↥(s : Set α) := ⟨b, Finset.mem_coe.mpr hb⟩
  let c' : ↥(s : Set α) := ⟨c, Finset.mem_coe.mpr hc⟩
  let d' : ↥(s : Set α) := ⟨d, Finset.mem_coe.mpr hd⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
  have had' : a' ≠ d' := fun h => had (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  have hbd' : b' ≠ d' := fun h => hbd (congrArg Subtype.val h)
  have hcd' : c' ≠ d' := fun h => hcd (congrArg Subtype.val h)
  let w : (G.induce (s : Set α)).Walk a' a' :=
    Walk.cons (show (G.induce (s : Set α)).Adj a' b' from e1)
      (Walk.cons (show (G.induce (s : Set α)).Adj b' c' from e2)
        (Walk.cons (show (G.induce (s : Set α)).Adj c' d' from e3)
          (Walk.cons (show (G.induce (s : Set α)).Adj d' a' from e4) Walk.nil)))
  refine hacyc w ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [w], ?_⟩
  · simp [w, hab', hac', had', hbc', hbd', hcd', hab'.symm, hac'.symm, had'.symm]
  · simp [w, hab'.symm, hac'.symm, had'.symm, hbc', hbd', hcd']

lemma not_isAcyclic_induce_of_c5 {α : Type*} {G : SimpleGraph α} {s : Finset α}
    {a b c d e : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (he : e ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a) :
    ¬ (G.induce (s : Set α)).IsAcyclic := by
  intro hacyc
  let a' : ↥(s : Set α) := ⟨a, Finset.mem_coe.mpr ha⟩
  let b' : ↥(s : Set α) := ⟨b, Finset.mem_coe.mpr hb⟩
  let c' : ↥(s : Set α) := ⟨c, Finset.mem_coe.mpr hc⟩
  let d' : ↥(s : Set α) := ⟨d, Finset.mem_coe.mpr hd⟩
  let e' : ↥(s : Set α) := ⟨e, Finset.mem_coe.mpr he⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
  have had' : a' ≠ d' := fun h => had (congrArg Subtype.val h)
  have hae' : a' ≠ e' := fun h => hae (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  have hbd' : b' ≠ d' := fun h => hbd (congrArg Subtype.val h)
  have hbe' : b' ≠ e' := fun h => hbe (congrArg Subtype.val h)
  have hcd' : c' ≠ d' := fun h => hcd (congrArg Subtype.val h)
  have hce' : c' ≠ e' := fun h => hce (congrArg Subtype.val h)
  have hde' : d' ≠ e' := fun h => hde (congrArg Subtype.val h)
  let w : (G.induce (s : Set α)).Walk a' a' :=
    Walk.cons (show (G.induce (s : Set α)).Adj a' b' from e1)
      (Walk.cons (show (G.induce (s : Set α)).Adj b' c' from e2)
        (Walk.cons (show (G.induce (s : Set α)).Adj c' d' from e3)
          (Walk.cons (show (G.induce (s : Set α)).Adj d' e' from e4)
            (Walk.cons (show (G.induce (s : Set α)).Adj e' a' from e5) Walk.nil))))
  refine hacyc w ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  have := hab'.symm; have := hac'.symm; have := had'.symm; have := hae'.symm
  have := hbc'.symm; have := hbd'.symm; have := hbe'.symm; have := hcd'.symm
  have := hce'.symm; have := hde'.symm
  refine ⟨by simp_all [w], by simp [w], by simp_all [w]⟩

/-- Adding an induced leaf `w ∉ S` whose unique neighbor in `S` is `u ∈ S` preserves `IsTree` on
`G.induce`. -/
lemma isTree_induce_insert_leaf {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {S : Finset α} (u : α) {w : α}
    (hT : (G.induce (S : Set α)).IsTree) (hu : u ∈ S) (hw : w ∉ S)
    (hadj : G.Adj u w) (huniq : ∀ x ∈ S, G.Adj x w → x = u) :
    (G.induce ((insert w S : Finset α) : Set α)).IsTree := by
  have huw : u ≠ w := fun h => hw (h ▸ hu)
  have hEq : G.induce ((insert w S : Finset α) : Set α) =
      (addLeafGraph G S u w huw).induce ((insert w S : Finset α) : Set α) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    change G.Adj a b ↔ (addLeafGraph G S u w huw).Adj a b
    dsimp only [addLeafGraph]
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haS <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbS
    · constructor
      · intro h; exact False.elim (G.loopless.irrefl _ h)
      · rintro (⟨hS, _, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact False.elim (hw hS)
        · exact False.elim (huw h1.symm)
        · exact False.elim (huw h2.symm)
    · constructor
      · intro h; exact Or.inr (Or.inr ⟨rfl, huniq b hbS h.symm⟩)
      · rintro (⟨hS, _, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact False.elim (hw hS)
        · exact False.elim (huw h1.symm)
        · exact hadj.symm
    · constructor
      · intro h; exact Or.inr (Or.inl ⟨huniq a haS h, rfl⟩)
      · rintro (⟨_, hS, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩)
        · exact False.elim (hw hS)
        · exact hadj
        · exact False.elim (huw h2.symm)
    · constructor
      · intro h; exact Or.inl ⟨haS, hbS, h⟩
      · rintro (⟨_, _, h⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h
        · exact False.elim (hw (h2 ▸ hbS))
        · exact False.elim (hw (h1 ▸ haS))
  rw [hEq]
  exact isTree_addLeafGraph hT hu hw

lemma isTree_induce_singleton {α : Type*} [DecidableEq α] (G : SimpleGraph α) (v : α) :
    (G.induce ((({v} : Finset α) : Set α))).IsTree := by
  have hset : ((({v} : Finset α) : Set α)) = {v} := by simp
  rw [hset]
  let _ : Nonempty ↥({v} : Set α) := ⟨⟨v, rfl⟩⟩
  let _ : Subsingleton ↥({v} : Set α) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact IsTree.of_subsingleton

lemma card_le_bipartite_of_coloring {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (s : Finset α) (col : α → Fin 2)
    (hcol : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → col u ≠ col v) :
    s.card ≤ largestInducedBipartiteMirror G := by
  unfold largestInducedBipartiteMirror
  apply le_csSup
  · exact ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · refine ⟨s, ⟨Coloring.mk (fun u => col u.1) (fun {u v} huv =>
      hcol u.1 (Finset.mem_coe.mp u.2) v.1 (Finset.mem_coe.mp v.2) huv)⟩, rfl⟩

lemma card_filter_clique_le_one {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (A C : Finset α)
    (hind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y)
    (hclq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    (A.filter (· ∈ C)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  exact hind x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
    (hclq x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 hne)

lemma indepNeighborsCard_le_one_of_clique {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (C₁ : Finset α)
    (hcov : ∀ w, G.Adj v w → w ∈ C₁)
    (hclq : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → G.Adj x y) :
    indepNeighborsCardMirror G v ≤ 1 := by
  classical
  unfold indepNeighborsCardMirror SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    let A : Finset α := s.image Subtype.val
    have hA_card : A.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y := by
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact hs.isIndepSet (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
        (fun h => hne (congrArg Subtype.val h))
    have hA_sub : A ⊆ A.filter (· ∈ C₁) := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨hx, hcov x'.1 x'.2⟩
    calc s.card = A.card := hA_card.symm
      _ ≤ (A.filter (· ∈ C₁)).card := Finset.card_le_card hA_sub
      _ ≤ 1 := card_filter_clique_le_one A C₁ hA_ind hclq

lemma indepNeighborsCard_le_two_of_two_cliques {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (C₁ C₂ : Finset α)
    (hcov : ∀ w, G.Adj v w → w ∈ C₁ ∨ w ∈ C₂)
    (hclq1 : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → G.Adj x y)
    (hclq2 : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≠ y → G.Adj x y) :
    indepNeighborsCardMirror G v ≤ 2 := by
  classical
  unfold indepNeighborsCardMirror SimpleGraph.indepNum
  apply csSup_le
  · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    let A : Finset α := s.image Subtype.val
    have hA_card : A.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj x y := by
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact hs.isIndepSet (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
        (fun h => hne (congrArg Subtype.val h))
    have hA_sub : A ⊆ A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂) := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      rcases hcov x'.1 x'.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩)
    calc s.card = A.card := hA_card.symm
      _ ≤ (A.filter (· ∈ C₁) ∪ A.filter (· ∈ C₂)).card := Finset.card_le_card hA_sub
      _ ≤ (A.filter (· ∈ C₁)).card + (A.filter (· ∈ C₂)).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add
          (card_filter_clique_le_one A C₁ hA_ind hclq1)
          (card_filter_clique_le_one A C₂ hA_ind hclq2)

lemma indepNeighborsCard_le_degree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    indepNeighborsCardMirror G v ≤ G.degree v := by
  classical
  unfold indepNeighborsCardMirror SimpleGraph.indepNum
  have hle : sSup {n | ∃ s : Finset ↥(G.neighborSet v), (G.induce (G.neighborSet v)).IsNIndepSet n s} ≤
      Fintype.card ↥(G.neighborSet v) := by
    apply csSup_le
    · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
    · rintro n ⟨s, hs⟩
      rw [← hs.card_eq]
      exact s.card_le_univ
  exact hle.trans (G.card_neighborSet_eq_degree v).le

lemma card_le_indepNeighborsCard_of_finset {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) (S : Finset α)
    (hnb : ∀ x ∈ S, G.Adj v x)
    (hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y) :
    S.card ≤ indepNeighborsCardMirror G v := by
  classical
  unfold indepNeighborsCardMirror
  let S' : Finset ↥(G.neighborSet v) := Finset.univ.filter (fun u => u.1 ∈ S)
  have hS'_card : S'.card = S.card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro x hx
      exact ⟨⟨x, hnb x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hIS : (G.induce (G.neighborSet v)).IsIndepSet (S' : Set ↥(G.neighborSet v)) := by
    intro x hx y hy hne
    have hxS : x.1 ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyS : y.1 ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact hind x.1 hxS y.1 hyS (fun h => hne (Subtype.ext h))
  rw [← hS'_card]
  exact hIS.card_le_indepNum

/-- Every internal vertex of a duplicate-free walk `p : G.Walk a b` (`v ≠ a`, `v ≠ b`) has degree
at least `2` in `G`. -/
lemma two_le_degree_of_mem_support_nodup {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {a b : α} (p : G.Walk a b)
    (hnd : p.support.Nodup) {v : α} (hv : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
    2 ≤ G.degree v := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact False.elim (hva hv)
  | @cons x c _ hxc q ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvq
    · exact False.elim (hva rfl)
    · by_cases hvc : v = c
      · subst hvc
        cases q with
        | nil => exact False.elim (hvb rfl)
        | @cons _ d _ hvd r =>
          have hd_mem : d ∈ (Walk.cons hvd r).support := by simp
          have hxd : x ≠ d := fun h => hnd.1 (h ▸ hd_mem)
          have hsub : ({x, d} : Finset α) ⊆ G.neighborFinset v := by
            intro u hu
            rcases Finset.mem_insert.mp hu with hux | hud
            · rw [hux]; exact (G.mem_neighborFinset v x).mpr hxc.symm
            · rw [Finset.mem_singleton.mp hud]
              exact (G.mem_neighborFinset v d).mpr hvd
          rw [← G.card_neighborFinset_eq_degree v]
          calc 2 = ({x, d} : Finset α).card := by
                rw [Finset.card_insert_of_notMem (by simp [hxd]), Finset.card_singleton]
            _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      · exact ih hnd.2 hvq hvc hvb

/-! ## Section 6: Theorem 3 — Conjecture 60 (`10`-Vertex Forest vs Domination/Tree Counterexample) -/

def edges60 : List (Fin 10 × Fin 10) :=
  [(0,4),(0,7),(0,8),(0,9),(1,5),(1,6),(1,9),(2,5),(2,6),(2,9),(3,7),(3,8),(4,7),(4,8),(5,9)]

def adj60 (u v : Fin 10) : Bool :=
  edges60.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G60 : SimpleGraph (Fin 10) := ofAdj adj60 (by decide) (by decide)

def parent60 : Fin 10 → Fin 10
  | 0 => 0 | 1 => 9 | 2 => 9 | 3 => 7 | 4 => 0
  | 5 => 9 | 6 => 1 | 7 => 0 | 8 => 0 | _ => 0

def depth60 : Fin 10 → ℕ
  | 0 => 0
  | 4 => 1 | 7 => 1 | 8 => 1 | 9 => 1
  | 1 => 2 | 2 => 2 | 3 => 2 | 5 => 2
  | _ => 3

lemma G60_connected : G60.Connected :=
  connected_of_parent G60 0 parent60 depth60 (by decide)

lemma G60_no_three_dom :
    ∀ a b c : Fin 10, ∃ v : Fin 10,
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ ¬ G60.Adj v a ∧ ¬ G60.Adj v b ∧ ¬ G60.Adj v c := by
  decide

lemma G60_not_dom_of_card_le_three (D : Finset (Fin 10)) (hcard : D.card ≤ 3) :
    ¬ ∀ v : Fin 10, v ∈ D ∨ ∃ w ∈ D, G60.Adj v w := by
  have hex3 : ∃ a b c : Fin 10, D ⊆ {a, b, c} := by
    have hlen : D.toList.length ≤ 3 := by simpa only [Finset.length_toList] using hcard
    have hmem : ∀ u : Fin 10, u ∈ D ↔ u ∈ D.toList := fun u => Finset.mem_toList.symm
    rcases hl : D.toList with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, rest⟩⟩⟩⟩
    · exact ⟨0, 0, 0, fun u hu => False.elim (by simpa [hl] using (hmem u).mp hu)⟩
    · exact ⟨x, x, x, fun u hu => by have := (hmem u).mp hu; simp [hl] at this ⊢; exact this⟩
    · exact ⟨x, y, y, fun u hu => by have := (hmem u).mp hu; simp [hl] at this ⊢; exact this⟩
    · exact ⟨x, y, z, fun u hu => by have := (hmem u).mp hu; simp [hl] at this ⊢; exact this⟩
    · rw [hl] at hlen; simp only [List.length_cons] at hlen; omega
  obtain ⟨a, b, c, hsub⟩ := hex3
  obtain ⟨v, hva, hvb, hvc, hna, hnb, hnc⟩ := G60_no_three_dom a b c
  intro hdom
  rcases hdom v with hvD | ⟨w, hwD, hvw⟩
  · have hv3 := hsub hvD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
    rcases hv3 with rfl | rfl | rfl
    · exact hva rfl
    · exact hvb rfl
    · exact hvc rfl
  · have hw3 := hsub hwD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
    rcases hw3 with rfl | rfl | rfl
    · exact hna hvw
    · exact hnb hvw
    · exact hnc hvw

lemma G60_tree_ge : 6 ≤ largestInducedTreeSizeMirror G60 := by
  have h1 : (G60.induce ((({3} : Finset (Fin 10)) : Set (Fin 10)))).IsTree :=
    isTree_induce_singleton G60 3
  have h2 : (G60.induce (((insert 7 ({3} : Finset (Fin 10)) : Finset (Fin 10)) : Set (Fin 10)))).IsTree :=
    isTree_induce_insert_leaf 3 h1 (by decide) (by decide) (by decide) (by decide)
  have h3 : (G60.induce (((insert 0 ({7, 3} : Finset (Fin 10)) : Finset (Fin 10)) : Set (Fin 10)))).IsTree :=
    isTree_induce_insert_leaf 7 h2 (by decide) (by decide) (by decide) (by decide)
  have h4 : (G60.induce (((insert 9 ({0, 7, 3} : Finset (Fin 10)) : Finset (Fin 10)) : Set (Fin 10)))).IsTree :=
    isTree_induce_insert_leaf 0 h3 (by decide) (by decide) (by decide) (by decide)
  have h5 : (G60.induce (((insert 1 ({9, 0, 7, 3} : Finset (Fin 10)) : Finset (Fin 10)) : Set (Fin 10)))).IsTree :=
    isTree_induce_insert_leaf 9 h4 (by decide) (by decide) (by decide) (by decide)
  have h6 : (G60.induce (((insert 6 ({1, 9, 0, 7, 3} : Finset (Fin 10)) : Finset (Fin 10)) : Set (Fin 10)))).IsTree :=
    isTree_induce_insert_leaf 1 h5 (by decide) (by decide) (by decide) (by decide)
  unfold largestInducedTreeSizeMirror
  apply le_csSup
  · exact ⟨Fintype.card (Fin 10), fun _ ⟨t, ht, _⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨{6, 1, 9, 0, 7, 3}, by decide, h6⟩

lemma G60_forest_le : largestInducedForestSizeMirror G60 ≤ 6 := by
  unfold largestInducedForestSizeMirror
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v _ _
    exact False.elim (Finset.notMem_empty v.1 (Finset.mem_coe.mp v.2))
  · rintro n ⟨s, hacyc, rfl⟩
    let L : Finset (Fin 10) := {0, 3, 4, 7, 8}
    let R : Finset (Fin 10) := {1, 2, 5, 6, 9}
    have hL_le : (s ∩ L).card ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ (s ∩ L).card := by omega
      have hsubL : s ∩ L ⊆ L := Finset.inter_subset_right
      have hL_card : L.card = 5 := by decide
      -- At most 1 vertex of `L = {0, 3, 4, 7, 8}` is missing from `s`
      have not_two_miss : ∀ {x y : Fin 10}, x ≠ y → x ∈ L → y ∈ L → x ∉ s → y ∉ s → False := by
        intro x y hxy hxL hyL hxs hys
        have hsub' : s ∩ L ⊆ (L.erase x).erase y := by
          intro z hz
          have hzS := (Finset.mem_inter.mp hz).1
          have hzL := (Finset.mem_inter.mp hz).2
          exact Finset.mem_erase.mpr ⟨fun h => hys (h ▸ hzS),
            Finset.mem_erase.mpr ⟨fun h => hxs (h ▸ hzS), hzL⟩⟩
        have hc : ((L.erase x).erase y).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyL⟩),
            Finset.card_erase_of_mem hxL, hL_card]
        have := Finset.card_le_card hsub'
        omega
      by_cases h7 : (7 : Fin 10) ∈ s
      · by_cases h8 : (8 : Fin 10) ∈ s
        · -- Both 7 and 8 in s; at least two of {0, 3, 4} in s -> C4!
          by_cases h0 : (0 : Fin 10) ∈ s
          · by_cases h3 : (3 : Fin 10) ∈ s
            · exact not_isAcyclic_induce_of_c4 h0 h7 h3 h8
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hacyc
            · have h4 : (4 : Fin 10) ∈ s := by
                by_contra h4; exact not_two_miss (by decide) (by decide) (by decide) h3 h4
              exact not_isAcyclic_induce_of_c4 h0 h7 h4 h8
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hacyc
          · have h3 : (3 : Fin 10) ∈ s := by
              by_contra h3; exact not_two_miss (by decide) (by decide) (by decide) h0 h3
            have h4 : (4 : Fin 10) ∈ s := by
              by_contra h4; exact not_two_miss (by decide) (by decide) (by decide) h0 h4
            exact not_isAcyclic_induce_of_c4 h3 h7 h4 h8
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) hacyc
        · -- 8 ∉ s -> 0, 4, 7 ∈ s -> triangle 0-4-7!
          have h0 : (0 : Fin 10) ∈ s := by
            by_contra h0; exact not_two_miss (by decide) (by decide) (by decide) h8 h0
          have h4 : (4 : Fin 10) ∈ s := by
            by_contra h4; exact not_two_miss (by decide) (by decide) (by decide) h8 h4
          exact not_isAcyclic_induce_of_c3 h0 h4 h7
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
      · -- 7 ∉ s -> 0, 4, 8 ∈ s -> triangle 0-4-8!
        have h0 : (0 : Fin 10) ∈ s := by
          by_contra h0; exact not_two_miss (by decide) (by decide) (by decide) h7 h0
        have h4 : (4 : Fin 10) ∈ s := by
          by_contra h4; exact not_two_miss (by decide) (by decide) (by decide) h7 h4
        have h8 : (8 : Fin 10) ∈ s := by
          by_contra h8; exact not_two_miss (by decide) (by decide) (by decide) h7 h8
        exact not_isAcyclic_induce_of_c3 h0 h4 h8
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
    have hR_le : (s ∩ R).card ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ (s ∩ R).card := by omega
      have hR_card : R.card = 5 := by decide
      have not_two_miss : ∀ {x y : Fin 10}, x ≠ y → x ∈ R → y ∈ R → x ∉ s → y ∉ s → False := by
        intro x y hxy hxR hyR hxs hys
        have hsub' : s ∩ R ⊆ (R.erase x).erase y := by
          intro z hz
          have hzS := (Finset.mem_inter.mp hz).1
          have hzR := (Finset.mem_inter.mp hz).2
          exact Finset.mem_erase.mpr ⟨fun h => hys (h ▸ hzS),
            Finset.mem_erase.mpr ⟨fun h => hxs (h ▸ hzS), hzR⟩⟩
        have hc : ((R.erase x).erase y).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyR⟩),
            Finset.card_erase_of_mem hxR, hR_card]
        have := Finset.card_le_card hsub'
        omega
      by_cases h1 : (1 : Fin 10) ∈ s
      · by_cases h2 : (2 : Fin 10) ∈ s
        · by_cases h5 : (5 : Fin 10) ∈ s
          · by_cases h6 : (6 : Fin 10) ∈ s
            · exact not_isAcyclic_induce_of_c4 h1 h5 h2 h6
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hacyc
            · have h9 : (9 : Fin 10) ∈ s := by
                by_contra h9; exact not_two_miss (by decide) (by decide) (by decide) h6 h9
              exact not_isAcyclic_induce_of_c4 h1 h5 h2 h9
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hacyc
          · have h6 : (6 : Fin 10) ∈ s := by
              by_contra h6; exact not_two_miss (by decide) (by decide) (by decide) h5 h6
            have h9 : (9 : Fin 10) ∈ s := by
              by_contra h9; exact not_two_miss (by decide) (by decide) (by decide) h5 h9
            exact not_isAcyclic_induce_of_c4 h1 h6 h2 h9
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) hacyc
        · -- 2 ∉ s -> 1, 5, 9 ∈ s -> triangle 1-5-9!
          have h5 : (5 : Fin 10) ∈ s := by
            by_contra h5; exact not_two_miss (by decide) (by decide) (by decide) h2 h5
          have h9 : (9 : Fin 10) ∈ s := by
            by_contra h9; exact not_two_miss (by decide) (by decide) (by decide) h2 h9
          exact not_isAcyclic_induce_of_c3 h1 h5 h9
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
      · -- 1 ∉ s -> 2, 5, 9 ∈ s -> triangle 2-5-9!
        have h2 : (2 : Fin 10) ∈ s := by
          by_contra h2; exact not_two_miss (by decide) (by decide) (by decide) h1 h2
        have h5 : (5 : Fin 10) ∈ s := by
          by_contra h5; exact not_two_miss (by decide) (by decide) (by decide) h1 h5
        have h9 : (9 : Fin 10) ∈ s := by
          by_contra h9; exact not_two_miss (by decide) (by decide) (by decide) h1 h9
        exact not_isAcyclic_induce_of_c3 h2 h5 h9
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
    have hcov : s ⊆ (s ∩ L) ∪ (s ∩ R) := by
      intro v hv
      have hLR : v ∈ L ∪ R := by
        have : L ∪ R = Finset.univ := by decide
        rw [this]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp hLR with hvL | hvR
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvR⟩)
    calc s.card
        ≤ ((s ∩ L) ∪ (s ∩ R)).card := Finset.card_le_card hcov
      _ ≤ (s ∩ L).card + (s ∩ R).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 := Nat.add_le_add hL_le hR_le

open scoped Classical in
theorem conjecture60_proof
    {domNum : ∀ {α : Type} [Fintype α] [DecidableEq α], SimpleGraph α → ℕ}
    (hdom_lb : (∀ D : Finset (Fin 10), D.card ≤ 3 → ¬ ∀ v, v ∈ D ∨ ∃ w ∈ D, G60.Adj v w) →
      4 ≤ domNum G60) :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      domNum G + largestInducedTreeSizeMirror G / 2 ≤ largestInducedForestSizeMirror G := by
  intro hAll
  have h10 := hAll (Fin 10) G60 G60_connected
  have hdom4 : 4 ≤ domNum G60 := hdom_lb G60_not_dom_of_card_le_three
  have htree6 : 6 ≤ largestInducedTreeSizeMirror G60 := G60_tree_ge
  have hf6 : largestInducedForestSizeMirror G60 ≤ 6 := G60_forest_le
  omega

/-! ## Section 7: Theorem 4 — Conjecture 62 (`9`-Vertex Forest vs Domination/Local-Indep Counterexample) -/

def edges62 : List (Fin 9 × Fin 9) :=
  [(0,3),(0,4),(0,6),(0,7),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),
   (3,4),(3,6),(3,8),(4,7),(4,8)]

def adj62 (u v : Fin 9) : Bool :=
  edges62.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G62 : SimpleGraph (Fin 9) := ofAdj adj62 (by decide) (by decide)

def parent62 : Fin 9 → Fin 9
  | 0 => 0 | 1 => 6 | 2 => 6 | 3 => 0 | 4 => 0
  | 5 => 1 | 6 => 0 | 7 => 0 | _ => 3

def depth62 : Fin 9 → ℕ
  | 0 => 0
  | 3 => 1 | 4 => 1 | 6 => 1 | 7 => 1
  | 1 => 2 | 2 => 2 | 8 => 2
  | _ => 3

lemma G62_connected : G62.Connected :=
  connected_of_parent G62 0 parent62 depth62 (by decide)

lemma G62_no_two_dom :
    ∀ a b : Fin 9, ∃ v : Fin 9, v ≠ a ∧ v ≠ b ∧ ¬ G62.Adj v a ∧ ¬ G62.Adj v b := by
  decide

lemma G62_not_dom_of_card_le_two (D : Finset (Fin 9)) (hcard : D.card ≤ 2) :
    ¬ ∀ v : Fin 9, v ∈ D ∨ ∃ w ∈ D, G62.Adj v w := by
  have hex2 : ∃ a b : Fin 9, D ⊆ {a, b} := by
    have hlen : D.toList.length ≤ 2 := by simpa only [Finset.length_toList] using hcard
    have hmem : ∀ u : Fin 9, u ∈ D ↔ u ∈ D.toList := fun u => Finset.mem_toList.symm
    rcases hl : D.toList with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · exact ⟨0, 0, fun u hu => False.elim (by simpa [hl] using (hmem u).mp hu)⟩
    · exact ⟨x, x, fun u hu => by have := (hmem u).mp hu; simp [hl] at this ⊢; exact this⟩
    · exact ⟨x, y, fun u hu => by have := (hmem u).mp hu; simp [hl] at this ⊢; exact this⟩
    · rw [hl] at hlen; simp only [List.length_cons] at hlen; omega
  obtain ⟨a, b, hsub⟩ := hex2
  obtain ⟨v, hva, hvb, hna, hnb⟩ := G62_no_two_dom a b
  intro hdom
  rcases hdom v with hvD | ⟨w, hwD, hvw⟩
  · have hv2 := hsub hvD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
    rcases hv2 with rfl | rfl
    · exact hva rfl
    · exact hvb rfl
  · have hw2 := hsub hwD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw2 with rfl | rfl
    · exact hna hvw
    · exact hnb hvw

lemma G62_sup_indepNeighbors_ge :
    4 ≤ Finset.univ.sup (fun v : Fin 9 => indepNeighborsCardMirror G62 v) := by
  have h1 : 4 ≤ indepNeighborsCardMirror G62 1 := by
    have := card_le_indepNeighborsCard_of_finset G62 1 ({5, 6, 7, 8} : Finset (Fin 9))
      (by decide) (by decide)
    simpa [show ({5, 6, 7, 8} : Finset (Fin 9)).card = 4 by decide] using this
  exact le_trans h1 (Finset.le_sup (f := fun v : Fin 9 => indepNeighborsCardMirror G62 v)
    (Finset.mem_univ 1))

private lemma no_four_missing_fin9 {s : Finset (Fin 9)} (hs : 6 ≤ s.card)
    {a b c d : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) (hd : d ∉ s) : False := by
  have hdisj : Disjoint s ({a, b, c, d} : Finset (Fin 9)) := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have h4 : ({a, b, c, d} : Finset (Fin 9)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hunion : (s ∪ {a, b, c, d}).card ≤ Fintype.card (Fin 9) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, h4, Fintype.card_fin] at hunion
  omega

lemma G62_forest_le : largestInducedForestSizeMirror G62 ≤ 5 := by
  unfold largestInducedForestSizeMirror
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v _ _
    exact False.elim (Finset.notMem_empty v.1 (Finset.mem_coe.mp v.2))
  · rintro n ⟨s, hacyc, rfl⟩
    by_contra hgt
    have hs : 6 ≤ s.card := by omega
    have mem_of_three_miss : ∀ {a b c w : Fin 9},
        a ≠ b → a ≠ c → a ≠ w → b ≠ c → b ≠ w → c ≠ w →
        a ∉ s → b ∉ s → c ∉ s → w ∈ s := by
      intro a b c w hab hac haw hbc hbw hcw ha hb hc
      by_contra hw
      exact no_four_missing_fin9 hs hab hac haw hbc hbw hcw ha hb hc hw
    -- Helper when `h ∈ {1, 2}` is in `s` and `m ∈ {1, 2}` (`h ≠ m`) is NOT in `s`
    have one_hub_case : ∀ (h m : Fin 9), h ∈ s → m ∉ s →
        (h = 1 ∧ m = 2 ∨ h = 2 ∧ m = 1) → False := by
      intro h m hhs hms hhm
      have hh6 : G62.Adj h 6 := by rcases hhm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hh7 : G62.Adj h 7 := by rcases hhm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hh8 : G62.Adj h 8 := by rcases hhm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hm_ne : ∀ v : Fin 9, v ≠ 1 → v ≠ 2 → m ≠ v := by
        intro v hv1 hv2; rcases hhm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hv2.symm; exact hv1.symm]
      have hh_ne : ∀ v : Fin 9, v ≠ 1 → v ≠ 2 → h ≠ v := by
        intro v hv1 hv2; rcases hhm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hv1.symm; exact hv2.symm]
      by_cases h0 : (0 : Fin 9) ∈ s
      · by_cases h3 : (3 : Fin 9) ∈ s
        · by_cases h4 : (4 : Fin 9) ∈ s
          · exact not_isAcyclic_induce_of_c3 h0 h3 h4
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
          · by_cases h6 : (6 : Fin 9) ∈ s
            · exact not_isAcyclic_induce_of_c3 h0 h3 h6
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
            · have h7 : (7 : Fin 9) ∈ s := mem_of_three_miss
                (hm_ne 4 (by decide) (by decide)) (hm_ne 6 (by decide) (by decide))
                (hm_ne 7 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h4 h6
              have h8 : (8 : Fin 9) ∈ s := mem_of_three_miss
                (hm_ne 4 (by decide) (by decide)) (hm_ne 6 (by decide) (by decide))
                (hm_ne 8 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h4 h6
              exact not_isAcyclic_induce_of_c5 h0 h3 h8 hhs h7
                (by decide) (by decide) (hh_ne 0 (by decide) (by decide)).symm (by decide)
                (by decide) (hh_ne 3 (by decide) (by decide)).symm (by decide)
                (hh_ne 8 (by decide) (by decide)).symm (by decide)
                (hh_ne 7 (by decide) (by decide))
                (by decide) (by decide) hh8.symm hh7 (by decide) hacyc
        · -- 0 ∈ s, 3 ∉ s
          by_cases h4 : (4 : Fin 9) ∈ s
          · by_cases h7 : (7 : Fin 9) ∈ s
            · exact not_isAcyclic_induce_of_c3 h0 h4 h7
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
            · have h6 : (6 : Fin 9) ∈ s := mem_of_three_miss
                (hm_ne 3 (by decide) (by decide)) (hm_ne 7 (by decide) (by decide))
                (hm_ne 6 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h3 h7
              have h8 : (8 : Fin 9) ∈ s := mem_of_three_miss
                (hm_ne 3 (by decide) (by decide)) (hm_ne 7 (by decide) (by decide))
                (hm_ne 8 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h3 h7
              exact not_isAcyclic_induce_of_c5 h0 h4 h8 hhs h6
                (by decide) (by decide) (hh_ne 0 (by decide) (by decide)).symm (by decide)
                (by decide) (hh_ne 4 (by decide) (by decide)).symm (by decide)
                (hh_ne 8 (by decide) (by decide)).symm (by decide)
                (hh_ne 6 (by decide) (by decide))
                (by decide) (by decide) hh8.symm hh6 (by decide) hacyc
          · -- 0 ∈ s, 3 ∉ s, 4 ∉ s -> 6, 7 ∈ s -> C4 0-6-h-7!
            have h6 : (6 : Fin 9) ∈ s := mem_of_three_miss
              (hm_ne 3 (by decide) (by decide)) (hm_ne 4 (by decide) (by decide))
              (hm_ne 6 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h3 h4
            have h7 : (7 : Fin 9) ∈ s := mem_of_three_miss
              (hm_ne 3 (by decide) (by decide)) (hm_ne 4 (by decide) (by decide))
              (hm_ne 7 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h3 h4
            exact not_isAcyclic_induce_of_c4 h0 h6 hhs h7
              (by decide) (hh_ne 0 (by decide) (by decide)).symm (by decide)
              (hh_ne 6 (by decide) (by decide)).symm (by decide) (hh_ne 7 (by decide) (by decide))
              (by decide) hh6.symm hh7 (by decide) hacyc
      · -- 0 ∉ s
        by_cases h3 : (3 : Fin 9) ∈ s
        · by_cases h4 : (4 : Fin 9) ∈ s
          · by_cases h8 : (8 : Fin 9) ∈ s
            · exact not_isAcyclic_induce_of_c3 h3 h4 h8
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
            · have h6 : (6 : Fin 9) ∈ s := mem_of_three_miss
                (hm_ne 0 (by decide) (by decide)) (hm_ne 8 (by decide) (by decide))
                (hm_ne 6 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h0 h8
              have h7 : (7 : Fin 9) ∈ s := mem_of_three_miss
                (hm_ne 0 (by decide) (by decide)) (hm_ne 8 (by decide) (by decide))
                (hm_ne 7 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h0 h8
              exact not_isAcyclic_induce_of_c5 hhs h6 h3 h4 h7
                (hh_ne 6 (by decide) (by decide)) (hh_ne 3 (by decide) (by decide))
                (hh_ne 4 (by decide) (by decide)) (hh_ne 7 (by decide) (by decide))
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                hh6 (by decide) (by decide) (by decide) hh7.symm hacyc
          · -- 0 ∉ s, 3 ∈ s, 4 ∉ s -> 6, 8 ∈ s -> C4 h-6-3-8!
            have h6 : (6 : Fin 9) ∈ s := mem_of_three_miss
              (hm_ne 0 (by decide) (by decide)) (hm_ne 4 (by decide) (by decide))
              (hm_ne 6 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h0 h4
            have h8 : (8 : Fin 9) ∈ s := mem_of_three_miss
              (hm_ne 0 (by decide) (by decide)) (hm_ne 4 (by decide) (by decide))
              (hm_ne 8 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h0 h4
            exact not_isAcyclic_induce_of_c4 hhs h6 h3 h8
              (hh_ne 6 (by decide) (by decide)) (hh_ne 3 (by decide) (by decide))
              (hh_ne 8 (by decide) (by decide)) (by decide) (by decide) (by decide)
              hh6 (by decide) (by decide) hh8.symm hacyc
        · -- 0 ∉ s, 3 ∉ s -> 4, 7, 8 ∈ s -> C4 h-7-4-8!
          have h4 : (4 : Fin 9) ∈ s := mem_of_three_miss
            (hm_ne 0 (by decide) (by decide)) (hm_ne 3 (by decide) (by decide))
            (hm_ne 4 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h0 h3
          have h7 : (7 : Fin 9) ∈ s := mem_of_three_miss
            (hm_ne 0 (by decide) (by decide)) (hm_ne 3 (by decide) (by decide))
            (hm_ne 7 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h0 h3
          have h8 : (8 : Fin 9) ∈ s := mem_of_three_miss
            (hm_ne 0 (by decide) (by decide)) (hm_ne 3 (by decide) (by decide))
            (hm_ne 8 (by decide) (by decide)) (by decide) (by decide) (by decide) hms h0 h3
          exact not_isAcyclic_induce_of_c4 hhs h7 h4 h8
            (hh_ne 7 (by decide) (by decide)) (hh_ne 4 (by decide) (by decide))
            (hh_ne 8 (by decide) (by decide)) (by decide) (by decide) (by decide)
            hh7 (by decide) (by decide) hh8.symm hacyc
    by_cases h1 : (1 : Fin 9) ∈ s <;> by_cases h2 : (2 : Fin 9) ∈ s
    · -- Both 1 ∈ s and 2 ∈ s
      by_cases h5 : (5 : Fin 9) ∈ s
      · by_cases h6 : (6 : Fin 9) ∈ s
        · exact not_isAcyclic_induce_of_c4 h1 h5 h2 h6
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) hacyc
        · by_cases h7 : (7 : Fin 9) ∈ s
          · exact not_isAcyclic_induce_of_c4 h1 h5 h2 h7
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) hacyc
          · by_cases h8 : (8 : Fin 9) ∈ s
            · exact not_isAcyclic_induce_of_c4 h1 h5 h2 h8
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hacyc
            · -- 6, 7, 8 ∉ s -> 0, 3, 4 ∈ s -> C3 0-3-4!
              have h0 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h7 h8 (w := 0)
              have h3 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h7 h8 (w := 3)
              have h4 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 h7 h8 (w := 4)
              exact not_isAcyclic_induce_of_c3 h0 h3 h4
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
      · by_cases h6 : (6 : Fin 9) ∈ s
        · by_cases h7 : (7 : Fin 9) ∈ s
          · exact not_isAcyclic_induce_of_c4 h1 h6 h2 h7
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) hacyc
          · by_cases h8 : (8 : Fin 9) ∈ s
            · exact not_isAcyclic_induce_of_c4 h1 h6 h2 h8
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hacyc
            · have h0 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h7 h8 (w := 0)
              have h3 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h7 h8 (w := 3)
              have h4 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h7 h8 (w := 4)
              exact not_isAcyclic_induce_of_c3 h0 h3 h4
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
        · by_cases h7 : (7 : Fin 9) ∈ s
          · by_cases h8 : (8 : Fin 9) ∈ s
            · exact not_isAcyclic_induce_of_c4 h1 h7 h2 h8
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hacyc
            · have h0 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h6 h8 (w := 0)
              have h3 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h6 h8 (w := 3)
              have h4 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h6 h8 (w := 4)
              exact not_isAcyclic_induce_of_c3 h0 h3 h4
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
          · have h0 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h6 h7 (w := 0)
            have h3 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h6 h7 (w := 3)
            have h4 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 h6 h7 (w := 4)
            exact not_isAcyclic_induce_of_c3 h0 h3 h4
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
    · exact one_hub_case 1 2 h1 h2 (Or.inl ⟨rfl, rfl⟩)
    · exact one_hub_case 2 1 h2 h1 (Or.inr ⟨rfl, rfl⟩)
    · -- Neither 1 nor 2 is in s: at most 1 of {0, 3, 4, 6, 7, 8} is missing
      by_cases h0 : (0 : Fin 9) ∈ s
      · by_cases h3 : (3 : Fin 9) ∈ s
        · by_cases h4 : (4 : Fin 9) ∈ s
          · exact not_isAcyclic_induce_of_c3 h0 h3 h4
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
          · have h6 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h4 (w := 6)
            exact not_isAcyclic_induce_of_c3 h0 h3 h6
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
        · have h4 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3 (w := 4)
          have h7 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h3 (w := 7)
          exact not_isAcyclic_induce_of_c3 h0 h4 h7
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
      · have h3 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h0 (w := 3)
        have h4 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h0 (w := 4)
        have h8 := mem_of_three_miss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h0 (w := 8)
        exact not_isAcyclic_induce_of_c3 h3 h4 h8
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc

open scoped Classical in
theorem conjecture62_proof
    {domNum : ∀ {α : Type} [Fintype α] [DecidableEq α], SimpleGraph α → ℕ}
    (hdom_lb : (∀ D : Finset (Fin 9), D.card ≤ 2 → ¬ ∀ v, v ∈ D ∨ ∃ w ∈ D, G62.Adj v w) →
      3 ≤ domNum G62) :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (domNum G + Finset.univ.sup (fun v => indepNeighborsCardMirror G v) : ℤ) - 1 ≤
        largestInducedForestSizeMirror G := by
  intro hAll
  have h9 := hAll (Fin 9) G62 G62_connected
  have hdom3 : 3 ≤ domNum G62 := hdom_lb G62_not_dom_of_card_le_two
  have hsup4 : 4 ≤ Finset.univ.sup (fun v : Fin 9 => indepNeighborsCardMirror G62 v) :=
    G62_sup_indepNeighbors_ge
  have hf5 : largestInducedForestSizeMirror G62 ≤ 5 := G62_forest_le
  omega

/-! ## Section 8: Theorem 5 — Conjecture 87 (`9`-Vertex Bipartite vs Min-Local-Indep Counterexample) -/

def edges87 : List (Fin 9 × Fin 9) :=
  [(0,4),(0,5),(0,6),(0,7),(0,8),(1,4),(1,5),(1,6),(1,8),(2,5),(2,6),(2,7),(2,8),
   (3,5),(3,6),(3,7),(3,8),(4,7),(4,8)]

def adj87 (u v : Fin 9) : Bool :=
  edges87.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G87 : SimpleGraph (Fin 9) := ofAdj adj87 (by decide) (by decide)

def parent87 : Fin 9 → Fin 9
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 5
  | _ => 0

def depth87 : Fin 9 → ℕ
  | 0 => 0
  | 1 => 2 | 2 => 2 | 3 => 2
  | _ => 1

lemma G87_connected : G87.Connected :=
  connected_of_parent G87 0 parent87 depth87 (by decide)

def col87 (v : Fin 9) : Fin 2 := if v.val < 4 then 0 else 1

lemma G87_b_ge : 8 ≤ largestInducedBipartiteMirror G87 := by
  have h := card_le_bipartite_of_coloring G87 ({0, 1, 2, 3, 5, 6, 7, 8} : Finset (Fin 9))
    col87 (by decide)
  simpa [show ({0, 1, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)).card = 8 by decide] using h

lemma G87_indepNeighbors_four_le : indepNeighborsCardMirror G87 4 ≤ 2 :=
  indepNeighborsCard_le_two_of_two_cliques G87 4 {0, 7} {1, 8} (by decide) (by decide) (by decide)

lemma G87_compl_maxDegree_le : G87ᶜ.maxDegree ≤ 4 := by
  have hdeg : ∀ v : Fin 9, G87ᶜ.degree v ≤ 4 := by
    intro v
    rw [compl_degree_ofAdj_eq]
    revert v
    decide
  obtain ⟨v₀, hv₀⟩ := G87ᶜ.exists_maximal_degree_vertex
  rw [hv₀]
  exact hdeg v₀

open scoped Classical in
theorem conjecture87_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, bMirror G ≤ 1 + indepNeighborsCardMirror G v + Gᶜ.maxDegree := by
  intro hAll
  have h9 := hAll (Fin 9) G87 G87_connected 4
  have hb : (8 : ℝ) ≤ bMirror G87 := by
    unfold bMirror
    exact_mod_cast G87_b_ge
  have hlam : (indepNeighborsCardMirror G87 4 : ℝ) ≤ 2 := by
    exact_mod_cast G87_indepNeighbors_four_le
  have hmax : (G87ᶜ.maxDegree : ℝ) ≤ 4 := by
    exact_mod_cast G87_compl_maxDegree_le
  linarith

/-! ## Section 9: Theorem 6 — Conjecture 88 (`5`-Vertex Butterfly Counterexample) -/

def edges88 : List (Fin 5 × Fin 5) :=
  [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)]

def adj88 (u v : Fin 5) : Bool :=
  edges88.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G88 : SimpleGraph (Fin 5) := ofAdj adj88 (by decide) (by decide)

def parent88 : Fin 5 → Fin 5 := fun _ => 0

def depth88 : Fin 5 → ℕ
  | 0 => 0
  | _ => 1

lemma G88_connected : G88.Connected :=
  connected_of_parent G88 0 parent88 depth88 (by decide)

def col88 : Fin 5 → Fin 2
  | 1 => 0 | 3 => 0
  | _ => 1

lemma G88_b_ge : 4 ≤ largestInducedBipartiteMirror G88 := by
  have h := card_le_bipartite_of_coloring G88 ({1, 2, 3, 4} : Finset (Fin 5)) col88 (by decide)
  simpa [show ({1, 2, 3, 4} : Finset (Fin 5)).card = 4 by decide] using h

lemma G88_sum_indepNeighbors_le :
    (∑ v : Fin 5, indepNeighborsCardMirror G88 v) ≤ 6 := by
  have h0 : indepNeighborsCardMirror G88 0 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G88 0 {1, 2} {3, 4} (by decide) (by decide) (by decide)
  have h1 : indepNeighborsCardMirror G88 1 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G88 1 {0, 2} (by decide) (by decide)
  have h2 : indepNeighborsCardMirror G88 2 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G88 2 {0, 1} (by decide) (by decide)
  have h3 : indepNeighborsCardMirror G88 3 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G88 3 {0, 4} (by decide) (by decide)
  have h4 : indepNeighborsCardMirror G88 4 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G88 4 {0, 3} (by decide) (by decide)
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.sum_singleton]
  omega

def complDeg88 : Fin 5 → ℕ
  | 0 => 0
  | _ => 2

lemma G88_compl_degree_eq (v : Fin 5) : G88ᶜ.degree v = complDeg88 v := by
  rw [compl_degree_ofAdj_eq]
  revert v
  decide

open scoped Classical in
theorem conjecture88_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      bMirror G ≤ 1 + (∑ v, (indepNeighborsCardMirror G v : ℝ)) / Fintype.card α +
        (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α := by
  intro hAll
  have h5 := hAll (Fin 5) G88 G88_connected
  rw [Fintype.card_fin] at h5
  have hb : (4 : ℝ) ≤ bMirror G88 := by
    unfold bMirror
    exact_mod_cast G88_b_ge
  have hlam : (∑ v : Fin 5, (indepNeighborsCardMirror G88 v : ℝ)) ≤ 6 := by
    exact_mod_cast G88_sum_indepNeighbors_le
  have hdeg_sum : (∑ v : Fin 5, (G88ᶜ.degree v : ℝ)) = 8 := by
    have hnat : (∑ v : Fin 5, G88ᶜ.degree v) = 8 := by
      have : (∑ v : Fin 5, G88ᶜ.degree v) = (∑ v : Fin 5, complDeg88 v) :=
        Finset.sum_congr rfl (fun v _ => G88_compl_degree_eq v)
      rw [this]
      decide
    exact_mod_cast hnat
  rw [hdeg_sum] at h5
  push_cast at h5
  linarith

/-! ## Section 10: Theorem 7 — Conjecture 90 (`9`-Vertex Bipartite vs Forest * `⌊2^{λ_avg}⌋` Counterexample) -/

def edges90 : List (Fin 9 × Fin 9) :=
  [(0,3),(0,4),(0,7),(0,8),(1,5),(1,6),(1,8),(2,5),(2,6),(3,4),(3,7),(3,8),(4,7),(4,8),(5,8),(7,8)]

def adj90 (u v : Fin 9) : Bool :=
  edges90.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G90 : SimpleGraph (Fin 9) := ofAdj adj90 (by decide) (by decide)

def parent90 : Fin 9 → Fin 9
  | 0 => 0 | 1 => 8 | 2 => 5 | 3 => 0 | 4 => 0
  | 5 => 8 | 6 => 1 | 7 => 0 | _ => 0

def depth90 : Fin 9 → ℕ
  | 0 => 0
  | 3 => 1 | 4 => 1 | 7 => 1 | 8 => 1
  | 1 => 2 | 5 => 2
  | _ => 3

lemma G90_connected : G90.Connected :=
  connected_of_parent G90 0 parent90 depth90 (by decide)

def col90 : Fin 9 → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 0
  | _ => 1

lemma G90_b_ge : 6 ≤ largestInducedBipartiteMirror G90 := by
  have h := card_le_bipartite_of_coloring G90 ({0, 1, 2, 3, 5, 6} : Finset (Fin 9)) col90 (by decide)
  simpa [show ({0, 1, 2, 3, 5, 6} : Finset (Fin 9)).card = 6 by decide] using h

lemma G90_forest_le : largestInducedForestSizeMirror G90 ≤ 5 := by
  unfold largestInducedForestSizeMirror
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v _ _
    exact False.elim (Finset.notMem_empty v.1 (Finset.mem_coe.mp v.2))
  · rintro n ⟨s, hacyc, rfl⟩
    let K : Finset (Fin 9) := {0, 3, 4, 7, 8}
    let Q : Finset (Fin 9) := {1, 2, 5, 6}
    -- `K` is a 5-clique, so `s ∩ K` has cardinality ≤ 2
    have hK_le : (s ∩ K).card ≤ 2 := by
      by_contra hgt
      have h2 : 2 < (s ∩ K).card := by omega
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2
      have hxS := (Finset.mem_inter.mp hx).1; have hxK := (Finset.mem_inter.mp hx).2
      have hyS := (Finset.mem_inter.mp hy).1; have hyK := (Finset.mem_inter.mp hy).2
      have hzS := (Finset.mem_inter.mp hz).1; have hzK := (Finset.mem_inter.mp hz).2
      have hK_clq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G90.Adj u v := by decide
      exact not_isAcyclic_induce_of_c3 hxS hyS hzS hxy hxz hyz
        (hK_clq x hxK y hyK hxy) (hK_clq y hyK z hzK hyz) (hK_clq z hzK x hxK hxz.symm) hacyc
    -- `Q = {1, 2, 5, 6}` induces a 4-cycle `1-5-2-6-1`, so `s ∩ Q` has cardinality ≤ 3
    have hQ_le : (s ∩ Q).card ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ (s ∩ Q).card := by omega
      have hQ_card : Q.card = 4 := by decide
      have hEq : s ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hmemQ : ∀ u ∈ Q, u ∈ s := fun u hu => (Finset.mem_inter.mp (hEq.symm ▸ hu)).1
      exact not_isAcyclic_induce_of_c4
        (hmemQ 1 (by decide)) (hmemQ 5 (by decide)) (hmemQ 2 (by decide)) (hmemQ 6 (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hacyc
    have hcov : s ⊆ (s ∩ K) ∪ (s ∩ Q) := by
      intro v hv
      have hKQ : v ∈ K ∪ Q := by
        have : K ∪ Q = Finset.univ := by decide
        rw [this]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp hKQ with hvK | hvQ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvK⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvQ⟩)
    calc s.card
        ≤ ((s ∩ K) ∪ (s ∩ Q)).card := Finset.card_le_card hcov
      _ ≤ (s ∩ K).card + (s ∩ Q).card := Finset.card_union_le _ _
      _ ≤ 2 + 3 := Nat.add_le_add hK_le hQ_le

lemma G90_sum_indepNeighbors_le :
    (∑ v : Fin 9, indepNeighborsCardMirror G90 v) ≤ 14 := by
  have h0 : indepNeighborsCardMirror G90 0 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G90 0 {3, 4, 7, 8} (by decide) (by decide)
  have h1 : indepNeighborsCardMirror G90 1 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G90 1 {6} {5, 8} (by decide) (by decide) (by decide)
  have h2 : indepNeighborsCardMirror G90 2 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G90 2 {5} {6} (by decide) (by decide) (by decide)
  have h3 : indepNeighborsCardMirror G90 3 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G90 3 {0, 4, 7, 8} (by decide) (by decide)
  have h4 : indepNeighborsCardMirror G90 4 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G90 4 {0, 3, 7, 8} (by decide) (by decide)
  have h5 : indepNeighborsCardMirror G90 5 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G90 5 {2} {1, 8} (by decide) (by decide) (by decide)
  have h6 : indepNeighborsCardMirror G90 6 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G90 6 {1} {2} (by decide) (by decide) (by decide)
  have h7 : indepNeighborsCardMirror G90 7 ≤ 1 :=
    indepNeighborsCard_le_one_of_clique G90 7 {0, 3, 4, 8} (by decide) (by decide)
  have h8 : indepNeighborsCardMirror G90 8 ≤ 2 :=
    indepNeighborsCard_le_two_of_two_cliques G90 8 {1, 5} {0, 3, 4, 7} (by decide) (by decide) (by decide)
  have huniv : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : Fin 9) ∉ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (1 : Fin 9) ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (2 : Fin 9) ∉ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (3 : Fin 9) ∉ ({4, 5, 6, 7, 8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (4 : Fin 9) ∉ ({5, 6, 7, 8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (5 : Fin 9) ∉ ({6, 7, 8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (6 : Fin 9) ∉ ({7, 8} : Finset (Fin 9))),
    Finset.sum_insert (by decide : (7 : Fin 9) ∉ ({8} : Finset (Fin 9))),
    Finset.sum_singleton]
  omega

open scoped Classical in
theorem conjecture90_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCardMirror G v : ℝ)) / Fintype.card α
      bMirror G ≤ largestInducedForestSizeMirror G * ⌊(2 : ℝ) ^ lamAvg⌋ / 2 := by
  intro hAll
  have h9 := hAll (Fin 9) G90 G90_connected
  dsimp only at h9
  rw [Fintype.card_fin] at h9
  set lamAvg : ℝ := (∑ v : Fin 9, (indepNeighborsCardMirror G90 v : ℝ)) / ((9 : ℕ) : ℝ)
  have hsum : (∑ v : Fin 9, (indepNeighborsCardMirror G90 v : ℝ)) ≤ 14 := by
    exact_mod_cast G90_sum_indepNeighbors_le
  have hlam_le : lamAvg ≤ 14 / 9 := by
    unfold lamAvg
    push_cast
    linarith
  have hrpow_le : (2 : ℝ) ^ lamAvg ≤ (2 : ℝ) ^ (14 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam_le
  have hrpow_lt3 : (2 : ℝ) ^ (14 / 9 : ℝ) < 3 := by
    by_contra hge
    push Not at hge
    have hpow9 : (3 : ℝ) ^ (9 : ℕ) ≤ ((2 : ℝ) ^ (14 / 9 : ℝ)) ^ (9 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 9
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (14 / 9 : ℝ)) 9,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow9
    have hmul : (14 / 9 : ℝ) * ((9 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) := by norm_num
    rw [hmul, Real.rpow_natCast] at hpow9
    norm_num at hpow9
  have hfloor_le : ⌊(2 : ℝ) ^ lamAvg⌋ ≤ 2 := by
    have hlt3 : (2 : ℝ) ^ lamAvg < ((2 : ℤ) + 1 : ℝ) := by
      push_cast; linarith
    exact (Int.floor_le_iff.mpr hlt3)
  have hfloor_cast : (⌊(2 : ℝ) ^ lamAvg⌋ : ℝ) ≤ 2 := by exact_mod_cast hfloor_le
  have hf_le : (largestInducedForestSizeMirror G90 : ℝ) ≤ 5 := by exact_mod_cast G90_forest_le
  have hf_nonneg : (0 : ℝ) ≤ (largestInducedForestSizeMirror G90 : ℝ) := Nat.cast_nonneg _
  have hb_ge : (6 : ℝ) ≤ bMirror G90 := by
    unfold bMirror
    exact_mod_cast G90_b_ge
  nlinarith

/-! ## Section 11: Theorem 8 — Conjecture 132 (`11`-Vertex Induced-Path vs Radius Counterexample) -/

def edges132 : List (Fin 11 × Fin 11) :=
  [(0,1),(0,2),(1,2),(2,3),(2,4),(2,5),(2,6),(3,7),(3,8),(4,7),(4,8),(5,7),(5,9),(6,7),(6,9),(7,10)]

def adj132 (u v : Fin 11) : Bool :=
  edges132.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G132 : SimpleGraph (Fin 11) := ofAdj adj132 (by decide) (by decide)

def parent132 : Fin 11 → Fin 11
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 2
  | 7 => 3 | 8 => 3 | 9 => 5 | _ => 7

def depth132 : Fin 11 → ℕ
  | 0 => 0
  | 1 => 1 | 2 => 1
  | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 2
  | 7 => 3 | 8 => 3 | 9 => 3
  | _ => 4

lemma G132_connected : G132.Connected :=
  connected_of_parent G132 0 parent132 depth132 (by decide)

def deg132 : Fin 11 → ℕ
  | 0 => 2 | 1 => 2 | 2 => 6
  | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3
  | 7 => 5 | 8 => 2 | 9 => 2 | _ => 1

lemma G132_degree_eq (v : Fin 11) : G132.degree v = deg132 v := by
  rw [degree_ofAdj_eq]
  revert v
  decide

lemma G132_NA_card :
    (Finset.univ.filter fun v : Fin 11 =>
      ∃ u ∈ (Finset.univ.filter fun v : Fin 11 => G132.degree v = G132.minDegree), G132.Adj u v).card = 1 := by
  have hmin : G132.minDegree = 1 := by
    apply le_antisymm
    · calc G132.minDegree ≤ G132.degree 10 := G132.minDegree_le_degree 10
        _ = 1 := G132_degree_eq 10
    · obtain ⟨v₀, hv₀⟩ := G132.exists_minimal_degree_vertex
      rw [hv₀, G132_degree_eq v₀]
      revert v₀
      decide
  have hA : (Finset.univ.filter fun v : Fin 11 => G132.degree v = G132.minDegree) = {10} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton, hmin, G132_degree_eq v]
    revert v
    decide
  rw [hA]
  have hNA : (Finset.univ.filter fun v : Fin 11 => ∃ u ∈ ({10} : Finset (Fin 11)), G132.Adj u v) = {7} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]
    revert v
    decide
  rw [hNA, Finset.card_singleton]

def far132 : Fin 11 → Fin 11
  | 0 => 7 | 1 => 7 | 2 => 10
  | 3 => 9 | 4 => 9 | 5 => 8 | 6 => 8
  | _ => 0

lemma G132_far_no_le_two :
    ∀ u : Fin 11, u ≠ far132 u ∧ ¬ G132.Adj u (far132 u) ∧
      ∀ w : Fin 11, ¬ (G132.Adj u w ∧ G132.Adj w (far132 u)) := by
  decide

lemma G132_radius_ge_three : 3 ≤ G132.radius.toNat := by
  have hrad_le4 : G132.radius ≤ (4 : ℕ∞) := by
    have hdepth_le : ∀ v : Fin 11, depth132 v ≤ 4 := by decide
    have hw := walk_to_root_of_parent G132 0 parent132 depth132 (by decide)
    have hecc0 : G132.eccent 0 ≤ 4 := by
      rw [eccent_le_iff]
      intro v
      obtain ⟨p, hp⟩ := hw v
      exact le_trans (edist_le p) (by exact_mod_cast le_trans hp (hdepth_le v))
    exact le_trans radius_le_eccent hecc0
  have hge3 : (3 : ℕ∞) ≤ G132.radius := by
    rw [radius, le_iInf_iff]
    intro u
    have hfar := G132_far_no_le_two u
    have hedist : (3 : ℕ∞) ≤ G132.edist u (far132 u) := by
      unfold SimpleGraph.edist
      rw [le_iInf_iff]
      generalize hfu : far132 u = v
      intro p
      cases p with
      | nil => exact False.elim (hfar.1 hfu.symm)
      | @cons _ w _ huw q =>
        cases q with
        | nil => subst hfu; exact False.elim (hfar.2.1 huw)
        | @cons _ z _ hwz r =>
          cases r with
          | nil => subst hfu; exact False.elim (hfar.2.2 w ⟨huw, hwz⟩)
          | cons _ s =>
            simp only [Walk.length_cons]
            exact_mod_cast (show 3 ≤ s.length + 1 + 1 + 1 by omega)
    exact le_trans hedist edist_le_eccent
  cases hr : G132.radius with
  | top => rw [hr] at hrad_le4; simp at hrad_le4
  | coe r =>
    rw [hr] at hge3
    simpa using (Nat.cast_le.mp hge3)

def hasInducedPath6_132 : Bool :=
  (List.finRange 11).any fun a =>
  (List.finRange 11).any fun b => adj132 a b &&
  (List.finRange 11).any fun c => (c != a) && !adj132 a c && adj132 b c &&
  (List.finRange 11).any fun d => (d != a) && (d != b) && !adj132 a d && !adj132 b d && adj132 c d &&
  (List.finRange 11).any fun e => (e != a) && (e != b) && (e != c) &&
    !adj132 a e && !adj132 b e && !adj132 c e && adj132 d e &&
  (List.finRange 11).any fun f => (f != a) && (f != b) && (f != c) && (f != d) &&
    !adj132 a f && !adj132 b f && !adj132 c f && !adj132 d f && adj132 e f

lemma G132_no_inducedPath6 : hasInducedPath6_132 = false := by decide

lemma G132_path_le : pathMirror G132 ≤ 5 := by
  classical
  unfold pathMirror
  let inducedPaths := Finset.univ.filter (fun s : Finset (Fin 11) =>
    ∃ l : List (Fin 11), l.toFinset = s ∧ isInducedPathMirror G132 l)
  change (inducedPaths.image Finset.card).max.getD 0 ≤ 5
  have hlen_le : ∀ l : List (Fin 11), isInducedPathMirror G132 l → l.length ≤ 5 := by
    intro l ⟨hnd, hadj_iff⟩
    by_contra hgt
    have h6 : 6 ≤ l.length := by omega
    let i0 : Fin l.length := ⟨0, by omega⟩
    let i1 : Fin l.length := ⟨1, by omega⟩
    let i2 : Fin l.length := ⟨2, by omega⟩
    let i3 : Fin l.length := ⟨3, by omega⟩
    let i4 : Fin l.length := ⟨4, by omega⟩
    let i5 : Fin l.length := ⟨5, by omega⟩
    have hinj : ∀ p q : Fin l.length, p.val ≠ q.val → l.get p ≠ l.get q := fun p q hpq h =>
      hpq (congrArg Fin.val (hnd.injective_get h))
    have hadj_t : ∀ p q : Fin l.length, p.val + 1 = q.val → adj132 (l.get p) (l.get q) = true :=
      fun p q hpq => (hadj_iff p q).mpr (Or.inl hpq)
    have hnadj_f : ∀ p q : Fin l.length, p.val + 2 ≤ q.val → adj132 (l.get p) (l.get q) = false := by
      intro p q hpq
      by_contra hne
      have ht : adj132 (l.get p) (l.get q) = true := Bool.eq_true_of_not_eq_false hne
      have := (hadj_iff p q).mp ht
      omega
    have htrue : hasInducedPath6_132 = true := by
      unfold hasInducedPath6_132
      rw [List.any_eq_true]
      refine ⟨l.get i0, List.mem_finRange _, ?_⟩
      rw [List.any_eq_true]
      refine ⟨l.get i1, List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨hadj_t i0 i1 rfl, ?_⟩
      rw [List.any_eq_true]
      refine ⟨l.get i2, List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      refine ⟨⟨⟨hinj i2 i0 (by dsimp [i2, i0]; omega), hnadj_f i0 i2 (by dsimp [i0, i2]; omega)⟩, hadj_t i1 i2 rfl⟩, ?_⟩
      rw [List.any_eq_true]
      refine ⟨l.get i3, List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      refine ⟨⟨⟨⟨⟨hinj i3 i0 (by dsimp [i3, i0]; omega), hinj i3 i1 (by dsimp [i3, i1]; omega)⟩,
        hnadj_f i0 i3 (by dsimp [i0, i3]; omega)⟩, hnadj_f i1 i3 (by dsimp [i1, i3]; omega)⟩, hadj_t i2 i3 rfl⟩, ?_⟩
      rw [List.any_eq_true]
      refine ⟨l.get i4, List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      refine ⟨⟨⟨⟨⟨⟨⟨hinj i4 i0 (by dsimp [i4, i0]; omega), hinj i4 i1 (by dsimp [i4, i1]; omega)⟩, hinj i4 i2 (by dsimp [i4, i2]; omega)⟩,
        hnadj_f i0 i4 (by dsimp [i0, i4]; omega)⟩, hnadj_f i1 i4 (by dsimp [i1, i4]; omega)⟩, hnadj_f i2 i4 (by dsimp [i2, i4]; omega)⟩,
        hadj_t i3 i4 rfl⟩, ?_⟩
      rw [List.any_eq_true]
      refine ⟨l.get i5, List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hinj i5 i0 (by dsimp [i5, i0]; omega), hinj i5 i1 (by dsimp [i5, i1]; omega)⟩, hinj i5 i2 (by dsimp [i5, i2]; omega)⟩,
        hinj i5 i3 (by dsimp [i5, i3]; omega)⟩, hnadj_f i0 i5 (by dsimp [i0, i5]; omega)⟩, hnadj_f i1 i5 (by dsimp [i1, i5]; omega)⟩,
        hnadj_f i2 i5 (by dsimp [i2, i5]; omega)⟩, hnadj_f i3 i5 (by dsimp [i3, i5]; omega)⟩, hadj_t i4 i5 rfl⟩
    rw [G132_no_inducedPath6] at htrue
    cases htrue
  have hmax : (inducedPaths.image Finset.card).max ≤ (5 : WithBot ℕ) := by
    apply Finset.max_le
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, l, rfl, hl⟩ := Finset.mem_filter.mp hs
    rw [List.toFinset_card_of_nodup hl.1]
    exact WithBot.coe_le_coe.mpr (hlen_le l hl)
  cases h : (inducedPaths.image Finset.card).max with
  | bot => exact Nat.zero_le 5
  | coe m =>
    rw [h] at hmax
    simpa [Option.getD] using (WithBot.coe_le_coe.mp hmax)

open scoped Classical in
theorem conjecture132_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (2 * G.radius.toNat : ℝ) / NA.card ≤ pathMirror G := by
  intro hAll
  have h11 := hAll (Fin 11) G132 G132_connected
  dsimp only at h11
  have hNA_eq : (@Finset.filter (Fin 11) (fun v =>
      ∃ u ∈ (Finset.univ.filter fun v : Fin 11 => G132.degree v = G132.minDegree), G132.Adj u v)
      _ Finset.univ).card = 1 := by
    rw [Finset.filter_congr_decidable]
    exact G132_NA_card
  rw [Finset.filter_congr_decidable, G132_NA_card] at h11
  have hrad : (3 : ℝ) ≤ (G132.radius.toNat : ℝ) := by exact_mod_cast G132_radius_ge_three
  have hpath : (pathMirror G132 : ℝ) ≤ 5 := by exact_mod_cast G132_path_le
  push_cast at h11
  linarith

/-! ## Section 12: Theorem 9 — Conjecture 210 (`10`-Vertex Cut-Vertex Non-Traceable Counterexample) -/

def edges210 : List (Fin 10 × Fin 10) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),
   (3,4),(3,5),(4,5),(6,0),(6,1),(6,2),(6,3),(6,7),(6,8),(8,9)]

def adj210 (u v : Fin 10) : Bool :=
  edges210.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G210 : SimpleGraph (Fin 10) := ofAdj adj210 (by decide) (by decide)

def parent210 : Fin 10 → Fin 10
  | 7 => 6 | 8 => 6 | 9 => 8
  | _ => 0

def depth210 : Fin 10 → ℕ
  | 0 => 0
  | 7 => 2 | 8 => 2
  | 9 => 3
  | _ => 1

lemma G210_connected : G210.Connected :=
  connected_of_parent G210 0 parent210 depth210 (by decide)

def complDeg210 : Fin 10 → ℕ
  | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3
  | 4 => 4 | 5 => 4 | 6 => 3 | 7 => 8
  | 8 => 7 | _ => 8

lemma G210_compl_degree_eq (v : Fin 10) : G210ᶜ.degree v = complDeg210 v := by
  rw [compl_degree_ofAdj_eq]
  revert v
  decide

lemma multiset_sort_le_eq_of_perm {m : Multiset ℕ} {l : List ℕ}
    (hsort : l.Pairwise (· ≤ ·)) (hcoe : (↑l : Multiset ℕ) = m) :
    m.sort (· ≤ ·) = l := by
  have hperm : (m.sort (· ≤ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hcoe]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (Multiset.pairwise_sort m (· ≤ ·)) hsort

lemma G210_compl_degreeSequence :
    degreeSequenceMirror G210ᶜ = [3, 3, 3, 3, 3, 4, 4, 7, 8, 8] := by
  unfold degreeSequenceMirror
  have hmap : (Finset.univ.val.map fun v : Fin 10 => G210ᶜ.degree v) =
      (Finset.univ.val.map complDeg210) := by
    congr 1; funext v; exact G210_compl_degree_eq v
  rw [hmap]
  apply multiset_sort_le_eq_of_perm (by decide)
  have huniv : (Finset.univ : Finset (Fin 10)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) := by
    have hfin : (Finset.univ : Finset (Fin 10)) =
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)).toFinset := by decide
    rw [hfin, List.toFinset_val, List.dedup_eq_self.mpr (by decide)]
  rw [huniv, Multiset.map_coe]
  exact Multiset.coe_eq_coe.mpr (by decide)

def pair210 : Fin 10 → Finset (Fin 10)
  | 0 => {8, 9} | 1 => {8, 9} | 2 => {8, 9} | 3 => {8, 9} | 4 => {8, 9} | 5 => {8, 9}
  | 6 => {4, 5}
  | _ => {0, 1}

lemma G210_compl_indepNeighbors_ge_two (v : Fin 10) :
    2 ≤ indepNeighborsCardMirror G210ᶜ v := by
  have hcard : (pair210 v).card = 2 := by revert v; decide
  have hnb : ∀ x ∈ pair210 v, G210ᶜ.Adj v x := by
    simp only [SimpleGraph.compl_adj, ofAdj]
    revert v; decide
  have hind : ∀ x ∈ pair210 v, ∀ y ∈ pair210 v, x ≠ y → ¬ G210ᶜ.Adj x y := by
    simp only [SimpleGraph.compl_adj, ofAdj]
    revert v; decide
  rw [← hcard]
  exact card_le_indepNeighborsCard_of_finset G210ᶜ v (pair210 v) hnb hind

/-- Any walk in `G210` ending at `9` that avoids vertex `6` stays entirely inside `{8, 9}`. -/
private lemma G210_walk_to_nine_avoiding_six {u v : Fin 10} (r : G210.Walk u v) (hv9 : v = 9)
    (hno6 : (6 : Fin 10) ∉ r.support) : ∀ z ∈ r.support, z = 8 ∨ z = 9 := by
  induction r with
  | nil =>
    subst hv9
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact Or.inr hz
  | @cons x y _ hxy q ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hno6
    have hy89 : y = 8 ∨ y = 9 := ih hv9 hno6.2 y q.start_mem_support
    have hx89 : x = 8 ∨ x = 9 := by
      have hclose : ∀ a b : Fin 10, a ≠ 6 → (b = 8 ∨ b = 9) → G210.Adj a b → (a = 8 ∨ a = 9) := by
        decide
      exact hclose x y (ne_comm.mp hno6.1) hy89 hxy
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact hx89
    · exact ih hv9 hno6.2 z hzq

lemma G210_not_hamiltonian_path :
    ¬ ∃ a b : Fin 10, ∃ p : G210.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hnd : p.support.Nodup := hp.isPath.support_nodup
  have hdeg7 : G210.degree 7 = 1 := by rw [degree_ofAdj_eq]; decide
  have hdeg9 : G210.degree 9 = 1 := by rw [degree_ofAdj_eq]; decide
  have h7_end : (7 : Fin 10) = a ∨ (7 : Fin 10) = b := by
    by_contra hnot
    push Not at hnot
    have := two_le_degree_of_mem_support_nodup p hnd (hp.mem_support 7) hnot.1 hnot.2
    omega
  have h9_end : (9 : Fin 10) = a ∨ (9 : Fin 10) = b := by
    by_contra hnot
    push Not at hnot
    have := two_le_degree_of_mem_support_nodup p hnd (hp.mem_support 9) hnot.1 hnot.2
    omega
  -- Produce a walk `w : G210.Walk 7 9` with `w.support.Nodup` and `0 ∈ w.support`
  have hex79 : ∃ w : G210.Walk 7 9, w.support.Nodup ∧ (0 : Fin 10) ∈ w.support := by
    rcases h7_end with h7a | h7b <;> rcases h9_end with h9a | h9b
    · exfalso; exact (by decide : (7 : Fin 10) ≠ 9) (h7a.trans h9a.symm)
    · subst h7a; subst h9b
      exact ⟨p, hnd, hp.mem_support 0⟩
    · subst h7b; subst h9a
      refine ⟨p.reverse, ?_, ?_⟩
      · rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnd
      · rw [Walk.support_reverse, List.mem_reverse]; exact hp.mem_support 0
    · exfalso; exact (by decide : (7 : Fin 10) ≠ 9) (h7b.trans h9b.symm)
  obtain ⟨w, hwnd, hw0⟩ := hex79
  cases w with
  | @cons _ c _ h7c q =>
    have hc6 : c = 6 := by
      have : ∀ c : Fin 10, G210.Adj 7 c → c = 6 := by decide
      exact this c h7c
    subst hc6
    rw [Walk.support_cons, List.nodup_cons] at hwnd
    rw [Walk.support_cons, List.mem_cons] at hw0
    have h0_q : (0 : Fin 10) ∈ q.support := hw0.resolve_left (by decide)
    cases q with
    | @cons _ d _ h6d r =>
      have hnd_q := hwnd.2
      rw [Walk.support_cons, List.nodup_cons] at hnd_q
      rw [Walk.support_cons, List.mem_cons] at h0_q
      have h0_r : (0 : Fin 10) ∈ r.support := h0_q.resolve_left (by decide)
      rcases G210_walk_to_nine_avoiding_six r rfl hnd_q.1 0 h0_r with h08 | h09
      · exact (by decide : (0 : Fin 10) ≠ 8) h08
      · exact (by decide : (0 : Fin 10) ≠ 9) h09

theorem conjecture210_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      (∀ v, (2 / 3 : ℝ) * (degreeSequenceMirror Gᶜ).getD ((Fintype.card α - 1) / 2) 0 ≤
          indepNeighborsCardMirror Gᶜ v) →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hAll
  refine G210_not_hamiltonian_path (hAll (Fin 10) G210 G210_connected (by decide) ?_)
  intro v
  rw [G210_compl_degreeSequence, Fintype.card_fin]
  have hget : ([3, 3, 3, 3, 3, 4, 4, 7, 8, 8] : List ℕ).getD ((10 - 1) / 2) 0 = 3 := rfl
  rw [hget]
  have hlam : (2 : ℝ) ≤ (indepNeighborsCardMirror G210ᶜ v : ℝ) := by
    exact_mod_cast G210_compl_indepNeighbors_ge_two v
  push_cast
  linarith

/-! ## Section 13: Theorem 10 — Conjecture 214 (`12`-Vertex `3`-Leaf Non-Traceable Counterexample) -/

def edges214 : List (Fin 12 × Fin 12) :=
  [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(1,6),(6,7),(7,8),(2,9),(9,10),(10,11)]

def adj214 (u v : Fin 12) : Bool :=
  edges214.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

abbrev G214 : SimpleGraph (Fin 12) := ofAdj adj214 (by decide) (by decide)

def parent214 : Fin 12 → Fin 12
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 0 | 4 => 3 | 5 => 4
  | 6 => 1 | 7 => 6 | 8 => 7
  | 9 => 2 | 10 => 9 | _ => 10

def depth214 : Fin 12 → ℕ
  | 0 => 0
  | 1 => 1 | 2 => 1 | 3 => 1
  | 4 => 2 | 6 => 2 | 9 => 2
  | 5 => 3 | 7 => 3 | 10 => 3
  | _ => 4

lemma G214_connected : G214.Connected :=
  connected_of_parent G214 0 parent214 depth214 (by decide)

lemma G214_compl_kDom2_le : kDominationNumberMirror G214ᶜ 2 ≤ 3 := by
  have hkdom : IsKDominatingMirror G214ᶜ 2 ({0, 1, 2} : Finset (Fin 12)) := by
    unfold IsKDominatingMirror
    simp only [SimpleGraph.compl_adj, ofAdj]
    decide
  unfold kDominationNumberMirror
  exact le_trans (Nat.sInf_le ⟨{0, 1, 2}, hkdom, rfl⟩) (by decide)

lemma G214_indepNeighbors_le_two (w : Fin 12) : indepNeighborsCardMirror G214 w ≤ 2 := by
  by_cases hw0 : w = 0
  · subst hw0
    exact indepNeighborsCard_le_two_of_two_cliques G214 0 {1, 2} {3} (by decide) (by decide) (by decide)
  · by_cases hw1 : w = 1
    · subst hw1
      exact indepNeighborsCard_le_two_of_two_cliques G214 1 {0, 2} {6} (by decide) (by decide) (by decide)
    · by_cases hw2 : w = 2
      · subst hw2
        exact indepNeighborsCard_le_two_of_two_cliques G214 2 {0, 1} {9} (by decide) (by decide) (by decide)
      · have hdeg : G214.degree w ≤ 2 := by
          rw [degree_ofAdj_eq]
          revert hw0 hw1 hw2 w
          decide
        exact le_trans (indepNeighborsCard_le_degree G214 w) hdeg

def pair214 : Fin 12 → Finset (Fin 12)
  | 0 => {1, 3} | 1 => {0, 6} | 2 => {0, 9}
  | 3 => {0, 4} | 4 => {3, 5}
  | 6 => {1, 7} | 7 => {6, 8}
  | 9 => {2, 10} | 10 => {9, 11}
  | _ => ∅

def nineSet214 : Finset (Fin 12) := {0, 1, 2, 3, 4, 6, 7, 9, 10}

lemma G214_indepNeighbors_ge_two_on_nine {v : Fin 12} (hv : v ∈ nineSet214) :
    2 ≤ indepNeighborsCardMirror G214 v := by
  have hcard : (pair214 v).card = 2 := by revert hv v; decide
  have hnb : ∀ x ∈ pair214 v, G214.Adj v x := by revert hv v; decide
  have hind : ∀ x ∈ pair214 v, ∀ y ∈ pair214 v, x ≠ y → ¬ G214.Adj x y := by revert hv v; decide
  rw [← hcard]
  exact card_le_indepNeighborsCard_of_finset G214 v (pair214 v) hnb hind

lemma G214_M_card_ge
    (inst : DecidablePred fun v : Fin 12 =>
      ∀ w : Fin 12, indepNeighborsCardMirror G214 w ≤ indepNeighborsCardMirror G214 v) :
    9 ≤ (@Finset.filter (Fin 12) (fun v : Fin 12 =>
      ∀ w : Fin 12, indepNeighborsCardMirror G214 w ≤ indepNeighborsCardMirror G214 v)
      inst Finset.univ).card := by
  have hsub : nineSet214 ⊆ @Finset.filter (Fin 12) (fun v : Fin 12 =>
      ∀ w : Fin 12, indepNeighborsCardMirror G214 w ≤ indepNeighborsCardMirror G214 v)
      inst Finset.univ := by
    intro v hv
    rw [@Finset.mem_filter (Fin 12) _ inst]
    exact ⟨Finset.mem_univ v, fun w => le_trans (G214_indepNeighbors_le_two w)
      (G214_indepNeighbors_ge_two_on_nine hv)⟩
  calc 9 = nineSet214.card := by decide
    _ ≤ _ := Finset.card_le_card hsub

/-- Three distinct degree-1 leaves `{5, 8, 11}` forbid any Hamiltonian walk (`≤ 2` endpoints). -/
lemma G214_not_hamiltonian_path :
    ¬ ∃ a b : Fin 12, ∃ p : G214.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hnd : p.support.Nodup := hp.isPath.support_nodup
  have hdeg5 : G214.degree 5 = 1 := by rw [degree_ofAdj_eq]; decide
  have hdeg8 : G214.degree 8 = 1 := by rw [degree_ofAdj_eq]; decide
  have hdeg11 : G214.degree 11 = 1 := by rw [degree_ofAdj_eq]; decide
  have h5 : (5 : Fin 12) = a ∨ (5 : Fin 12) = b := by
    by_contra h; push Not at h
    have := two_le_degree_of_mem_support_nodup p hnd (hp.mem_support 5) h.1 h.2; omega
  have h8 : (8 : Fin 12) = a ∨ (8 : Fin 12) = b := by
    by_contra h; push Not at h
    have := two_le_degree_of_mem_support_nodup p hnd (hp.mem_support 8) h.1 h.2; omega
  have h11 : (11 : Fin 12) = a ∨ (11 : Fin 12) = b := by
    by_contra h; push Not at h
    have := two_le_degree_of_mem_support_nodup p hnd (hp.mem_support 11) h.1 h.2; omega
  rcases h5 with h5a | h5b <;> rcases h8 with h8a | h8b <;> rcases h11 with h11a | h11b
  · exact (by decide : (5 : Fin 12) ≠ 8) (h5a.trans h8a.symm)
  · exact (by decide : (5 : Fin 12) ≠ 8) (h5a.trans h8a.symm)
  · exact (by decide : (5 : Fin 12) ≠ 11) (h5a.trans h11a.symm)
  · exact (by decide : (8 : Fin 12) ≠ 11) (h8b.trans h11b.symm)
  · exact (by decide : (8 : Fin 12) ≠ 11) (h8a.trans h11a.symm)
  · exact (by decide : (5 : Fin 12) ≠ 11) (h5b.trans h11b.symm)
  · exact (by decide : (5 : Fin 12) ≠ 8) (h5b.trans h8b.symm)
  · exact (by decide : (5 : Fin 12) ≠ 8) (h5b.trans h8b.symm)

theorem conjecture214_proof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCardMirror G w ≤ indepNeighborsCardMirror G v
      3 * kDominationNumberMirror Gᶜ 2 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hAll
  refine G214_not_hamiltonian_path (hAll (Fin 12) G214 G214_connected (by decide) ?_)
  exact le_trans (Nat.mul_le_mul_left 3 G214_compl_kDom2_le) (G214_M_card_ge _)

end WowiiWave10Proofs


