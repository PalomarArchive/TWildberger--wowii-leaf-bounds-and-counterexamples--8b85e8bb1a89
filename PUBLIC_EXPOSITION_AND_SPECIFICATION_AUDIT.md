# Public Exposition & Specification Audit — Written on the Wall II Leaf Bounds (Conjectures 3 & 6) and Structural Counterexamples (60, 62, 87, 88, 90, 132, 210, 214)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`

---

## 1. Universal Spanning-Tree Leaf Bounds (`Ls(G)`)

Let $G = (V, E)$ be a finite connected simple graph on $n = |V| \ge 2$ vertices, and let $L_s(G)$ denote the maximum number of degree-$1$ vertices (leaves) over all spanning trees $T \subseteq G$.

### 1.1 Proof of WOWII Conjecture 3 (`i(G) * MaxTemp(G) ≤ Ls(G)`)

For each vertex $v \in V$, let $d = \deg_G(v)$. Because $G$ is loopless on $n$ vertices, $d \le n - 1$, so $n - d \ge 1$ and the vertex temperature in `FormalConjecturesForMathlib` evaluates to
$$\mathrm{temp}_v(G) = \frac{d}{n - d}, \qquad \mathrm{MaxTemp}(G) = \max_{v \in V} \mathrm{temp}_v(G).$$
Fix an arbitrary vertex $v \in V$ of degree $d = \deg_G(v)$:

1. **Independent Domination Upper Bound (`max_indep_containing_card_le`):** Choose a maximum-cardinality independent subset $S \subseteq V$ satisfying $v \in S$. By maximality, every vertex $u \notin S$ has a neighbor in $S$, so $S$ is an independent dominating set of $G$ and $i(G) \le |S|$. Because $v \in S$ and $S$ is independent, $S \cap N_G(v) = \emptyset$, so $S \subseteq V \setminus N_G(v)$ and
   $$i(G) \le |S| \le |V \setminus N_G(v)| = n - d.$$
2. **Star-Preserving Spanning-Tree Leaf Lower Bound (`degree_le_Ls`):** Initialize a tree on $S_0 = \{v\} \cup N_G(v)$ containing the $d$ star edges incident to $v$, and iteratively attach vertices in $V \setminus S_t$ along edges crossing the cut $(S_t, V \setminus S_t)$ via `isTree_addLeafGraph` until $S_{\mathrm{end}} = V$. In the resulting spanning tree $T$:
   - Every vertex has $\deg_T(u) \ge 1$ (since $T$ is connected on $n \ge 2$ vertices), and $\deg_T(v) = d$.
   - If $d = 1$, then $T$ has $n - 1 \ge 1$ edges and degree sum $2n - 2 < 2n$, forcing at least one leaf ($L(T) \ge 1 = d$).
   - If $d \ge 2$, partitioning $V$ into leaves $L = \{u : \deg_T(u) = 1\}$ and non-leaves $R = V \setminus L$ gives $\deg_T(u) \ge 2$ for all $u \in R \setminus \{v\}$, so the handshaking identity yields
     $$2(n - 1) = \sum_{u \in L} 1 + d + \sum_{u \in R \setminus \{v\}} \deg_T(u) \ge |L| + d + 2(n - |L| - 1) \implies |L| \ge d.$$
   Hence $L_s(G) \ge |L| \ge d$.
3. **Pointwise Conclusion (`conjecture3_proof`):** Combining $i(G) \le n - d$ and $d \le L_s(G)$ with $n - d > 0$ gives
   $$i(G) \cdot \frac{d}{n - d} \le (n - d) \cdot \frac{d}{n - d} = d \le L_s(G)$$
   for every $v \in V$. Taking the maximum over $v \in V$ yields $i(G) \cdot \mathrm{MaxTemp}(G) \le L_s(G)$.

### 1.2 Proof of WOWII Conjecture 6 (`1 + n - matchingNumber(G) - α(G) ≤ Ls(G)`)

To prove $1 + n - \nu(G) - \alpha(G) \le L_s(G)$, we formalize a maximal **paired independent-matched tree** (`PairedTree G k`) consisting of:
- an index size $k \in \mathbb{N}$, vertices $x : \mathrm{Fin}(k + 1) \to V$ and $y : \mathrm{Fin}\ k \to V$,
- an independent set $I = \mathrm{image}(x)$ of cardinality $k + 1$ ($\implies \alpha(G) \ge k + 1$) disjoint from $Y = \mathrm{image}(y)$ of cardinality $k$,
- a tree subgraph $H \le G$ induced on $D = I \cup Y$ ($|D| = 2k + 1$) containing all $k$ base matching edges $\{y_i, x_{i+1}\}$ for $i < k$, such that every $y_i$ has $H$-degree $2$ with one neighbor $x_{i+1}$ and its other neighbor $x_{\mathrm{par}(i)}$ satisfying $\mathrm{par}(i) < i + 1$.

1. **Maximal Growth (`exists_maximal_pairedTree`):** Starting from $k = 0$ on a single vertex $\{x_0\}$, as long as some vertex $y \notin D$ has a neighbor in $I$ and another neighbor $x' \notin D$ that is non-adjacent in $G$ to all of $I$, two applications of `isTree_addLeafGraph` extend the paired tree from $k$ to $k + 1$. By finiteness ($2k + 1 \le n$), this terminates at a maximal `PairedTree G k` where:
   - Every vertex $w \in V \setminus D$ is adjacent to $D$ (otherwise connectedness crosses $(D, V \setminus D)$ at some $u \in Y$ — immediately ruled out if $V \setminus D$ has a two-step extension — or at $u \in I$, contradicting maximality since $w$'s neighbor would be non-adjacent to $I$). In fact, any $w \in V \setminus D$ adjacent to $I$ cannot have a neighbor $z \in V \setminus D$, else $z$ itself is adjacent to $I$ (being blocked from extending $I$), so every component of $V \setminus D$ meets $N_G(D)$! Iteratively attaching vertices in $V \setminus D$ directly to neighbors inside $D$ (`attach_dominated_leaves`) produces a spanning tree $K$ of $G$ in which **every vertex of $V \setminus D$ has degree $1$** (contributing $n - (2k + 1)$ external leaves) and every $y_i \in Y$ has degree $\ge 2$.
2. **Alternating-Chain Dichotomy (`pairedTree_augment_matching`):** Define `ReachChain` inductively on $\mathrm{Fin}(k + 1)$ from $0$ by following tree edges $x_a \sim_H y_j \mapsto x_{j+1}$ whenever $\mathrm{par}(j) = a$, and choose the maximum reachable index $i_{\max} \in \mathrm{Fin}(k + 1)$:
   - **Case A ($\deg_K(x_{i_{\max}}) = 1$):** Then $x_{i_{\max}}$ is an additional leaf of $K$ inside $D$, giving at least $(n - 2k - 1) + 1 = n - 2k$ leaves ($L_s(G) \ge n - 2k$). Together with the $k$ base matching edges $\{y_i, x_{i+1}\}$ ($\nu(G) \ge k$) and $\alpha(G) \ge k + 1$,
     $$1 + n - \nu(G) - \alpha(G) \le 1 + n - k - (k + 1) = n - 2k \le L_s(G).$$
   - **Case B ($\deg_K(x_{i_{\max}}) \ge 2$):** Because $i_{\max}$ is maximal among `ReachChain`-reachable indices, $x_{i_{\max}}$ has no upward tree child $y_j$ with $\mathrm{par}(j) = i_{\max}$ (its only possible $H$-neighbor is $y_{i_{\max}-1}$ when $i_{\max} > 0$). Wait: if $k = 0$ and $n \ge 2$, $\deg_K(x_0) = 1$ when $n = 2$ (covered by Case A) or $x_0$ has an external leaf neighbor $w \notin D$; in general, $\deg_K(x_{i_{\max}}) \ge 2$ forces the existence of an external leaf $w \in V \setminus D$ adjacent in $G$ to $x_{i_{\max}}$! Flipping the alternating path $x_0 \text{---} y_{j_1} \text{---} x_{j_1+1} \cdots y_{i_{\max}-1} \text{---} x_{i_{\max}} \text{---} w$ replaces $\{y_{j_r}, x_{j_r+1}\}$ by $\{x_{\mathrm{par}(j_r)}, y_{j_r}\}$ along the chain and appends $\{x_{i_{\max}}, w\}$, producing a **$(k + 1)$-edge matching** in $G$ (`nu(G) >= k + 1`) while $V \setminus D$ already supplies $n - (2k + 1)$ leaves in $K$:
     $$1 + n - \nu(G) - \alpha(G) \le 1 + n - (k + 1) - (k + 1) = n - (2k + 1) \le L_s(G).$$

---

## 2. Structural One-Sided Certificates for Counterexamples 60, 62, 87, 88, 90, 132, 210, and 214

All eight disproofs avoid $2^n$ powerset computation and use `0` `native_decide`:

| Conjecture | Refuted Statement | Order & Edges | Structural Invariant Certificates |
| :--- | :--- | :--- | :--- |
| **WOWII 60** | $\gamma(G) + \lfloor \mathrm{tree}(G)/2 \rfloor \le f(G)$ | `Fin 10` (15 edges) | No $3$-subset dominates ($\gamma \ge 4$); $5$-step leaf insertion $\{3,7,0,9,1,6\}$ ($\mathrm{tree} \ge 6$); $5+5$ split $L=\{0,3,4,7,8\}$, $R=\{1,2,5,6,9\}$ with $C_3/C_4$ obstructions on $4$-subsets ($f \le 3+3=6 < 4+3$). |
| **WOWII 62** | $\gamma(G) + \lambda_{\max}(G) - 1 \le f(G)$ | `Fin 9` (16 edges) | No $2$-subset dominates ($\gamma \ge 3$); $\{5,6,7,8\} \subseteq N(1)$ independent ($\lambda_{\max} \ge 4$); $\{1,2\}$-hub symmetry + $C_3/C_4/C_5$ obstructions on all $6$-subsets ($f \le 5 < 3+4-1$). |
| **WOWII 87** | $b(G) \le 1 + \lambda_{\min}(G) + \Delta(\overline{G})$ | `Fin 9` (19 edges) | $2$-coloring on `Fin 9 \ {4}` ($b \ge 8$); $2$-clique cover $\{0,7\} \cup \{1,8\}$ of $N(4)$ ($\lambda(4) \le 2$); explicit complement degrees $\le 4$ ($\Delta(\overline{G}) \le 4$, $8 > 7$). |
| **WOWII 88** | $b(G) \le 1 + \lambda_{\mathrm{avg}}(G) + \mathrm{deg}_{\mathrm{avg}}(\overline{G})$ | `Fin 5` butterfly (6 edges) | $2$-coloring on $\{1,2,3,4\}$ ($b \ge 4$); clique covers give $\sum_v \lambda(v) \le 2+1+1+1+1 = 6$; $\sum_v \deg_{\overline{G}}(v) = 8$ ($4 > 1 + 6/5 + 8/5 = 19/5$). |
| **WOWII 90** | $b(G) \le f(G) \lfloor 2^{\lambda_{\mathrm{avg}}(G)} \rfloor / 2$ | `Fin 9` (16 edges) | $2$-coloring on $\{0,1,2,3,5,6\}$ ($b \ge 6$); $K_5 = \{0,3,4,7,8\}$ ($\le 2$) + $C_4 = \{1,2,5,6\}$ ($\le 3$) gives $f \le 5$; $\sum_v \lambda(v) \le 14$ and $2^{14} = 16384 < 19683 = 3^9 \implies \lfloor 2^{14/9} \rfloor \le 2$ ($\mathrm{RHS} \le 5 < 6$). |
| **WOWII 132** | $2 \, \mathrm{rad}(G) / |N(A)| \le \mathrm{path}(G)$ | `Fin 11` (16 edges) | Unique leaf $A = \{10\}$ ($\delta = 1$), $N(A) = \{7\}$ ($|N(A)| = 1$); antipodal map `far132` with no $\le 2$-hop walk ($\mathrm{rad} \ge 3$); no induced $6$-path ($\mathrm{path} \le 5 < 6$). |
| **WOWII 210** | $\frac{2}{3} d_{\lfloor (n-1)/2 \rfloor}(\overline{G}) \le \lambda_{\min}(\overline{G}) \implies$ traceable | `Fin 10` (22 edges) | $K_6$ joined to cut-vertex $6$ with leaf $7$ and $2$-path $8\text{--}9$: $\overline{G}$ has sorted degrees $[3,3,3,3,3,4,4,7,8,8]$ (index $4$ is $3$), $\lambda(\overline{G}, v) \ge 2$ via `pair210`, and degree-$1$ endpoints $\{7,9\}$ force step $1$ onto $6$, trapping the $6$-avoiding suffix inside $\{8,9\}$. |
| **WOWII 214** | $3 \, \gamma_2(\overline{G}) \le |M| \implies$ traceable | `Fin 12` (12 edges) | Triangle $\{0,1,2\}$ with three $3$-vertex pendant paths: $\{0,1,2\}$ is $2$-dominating in $\overline{G}$ ($\gamma_2(\overline{G}) \le 3$), $\lambda = 2$ on $9$ vertices and $\le 2$ globally ($|M| \ge 9$), and three degree-$1$ leaves $\{5,8,11\}$ violate `two_le_degree_of_mem_support_nodup`. |

---

## 3. Computational Stress-Test of 21 Open WOWII Conjectures

Alongside the ten proved theorems above, a systematic bitmask and evolutionary local-mutation survey evaluated 21 open conjectures from `FormalConjectures/WrittenOnTheWallII/` (`#40, #84, #111, #133, #177, #180, #182, #183, #189, #199, #298, #384b, #389a, #392e, #392f, #395a, #399c, #402, #418b, #434d, #434e`) across `122,235` connected graphs (`2,811,405` exact rational invariant evaluations), including 100% of non-isomorphic connected simple graphs for $2 \le n \le 8$ (`12,112` graphs) plus structured families and slack-minimizing edge-flip trajectories for $9 \le n \le 20$:

- **Zero counterexamples** were found across all 21 open conjectures (`0` violations across `2,811,405` checks).
- **Exact boundary equality (`slack = 0`)** was attained on **20 of the 21 open conjectures** (`#40, #84, #111, #133, #177, #180, #182, #183, #189, #199, #298, #384b, #392e, #392f, #395a, #399c, #402, #418b, #434d, #434e`, plus the floor variant of `#389a`), while the real-division formulation of `#389a` achieved minimum slack `1.0` on an $8$-vertex, $13$-edge graph.

---

## 4. Specification & Multi-Kernel Parity Audit

1. **Verbatim Upstream Definition & Signature Alignment (`Challenge.lean` & `Solution.lean`):**
   - `SimpleGraph.Ls`: verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/SpanningTree.lean`.
   - `SimpleGraph.temp_v` & `MaxTemp`: verbatim from `Temperature.lean`.
   - `SimpleGraph.matchingNumber` & `α(G)`: verbatim from `Matching.lean` and `GraphConjecture6.lean`.
   - `SimpleGraph.IsDominating`, `IsNDominatingSet`, `dominationNumber`, `IsIndepDominating`, `IsNIndepDominatingSet`, `indepDominationNumber`, `IsKDominating`, `kDominationNumber`: verbatim from `Domination.lean`.
   - `SimpleGraph.indepNeighborsCard`: verbatim from `Independence.lean`.
   - `SimpleGraph.largestInducedTreeSize`, `largestInducedForestSize`, `largestInducedBipartiteSubgraphSize`, `b`: verbatim from `LargestInducedTree.lean` and `Induced.lean`.
   - `SimpleGraph.isInducedPath`, `path`, `degreeSequence`: verbatim from `VertexDistance.lean` and `Degrees.lean`.
   - All ten theorem declarations match `FormalConjectures/WrittenOnTheWallII/GraphConjecture{3,6,60,62,87,88,90,132,210,214}.lean` at commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`.
2. **Zero Constant-AST Mismatch & Axiom Hygiene (`Audit.lean` & `leanchecker`):**
   - All proof machinery resides in `WowiiWave10Proofs.lean`, imported privately by `Solution.lean`, yielding `mismatches=0` across all `Challenge` constants.
   - Every public theorem depends strictly on `[propext, Classical.choice, Quot.sound]`, checked at elaboration time by `Audit.lean` and replayed independently via `leanchecker --fresh Solution`.
