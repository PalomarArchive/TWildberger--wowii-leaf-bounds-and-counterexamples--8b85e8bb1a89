# Written on the Wall II: Universal Spanning-Tree Leaf Bounds & Structural Counterexamples (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of ten theorems from Ermelinda DeLaVina's [*Written on the Wall II (Conjectures of Graffiti.pc)*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) catalog, aligned character-for-character with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e67fd72ee1f47cc0f1056536be90f642ba124d55) commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`.

## Verified Public Theorems (`comparator.json`)

### Universal Spanning-Tree Leaf Bounds (`Ls(G)`)

1. **`WrittenOnTheWallII.GraphConjecture3.conjecture3`**:
   Proves that for every finite connected nontrivial simple graph $G$,
   $$i(G) \cdot \mathrm{MaxTemp}(G) \le L_s(G), \qquad \mathrm{MaxTemp}(G) = \max_{v \in V(G)} \frac{\deg(v)}{|V(G)| - \deg(v)},$$
   where $i(G)$ is the independent domination number and $L_s(G)$ is the maximum number of leaves in a spanning tree of $G$. For any vertex $v$ of degree $d < n$, extending $\{v\}$ to a maximal independent set $S \subseteq V \setminus N(v)$ gives $i(G) \le |S| \le n - d$, while extending the star at $v$ to a spanning tree yields $L_s(G) \ge d$, so $i(G) \cdot \frac{d}{n - d} \le d \le L_s(G)$.
2. **`WrittenOnTheWallII.GraphConjecture6.conjecture6`**:
   Proves that for every finite connected nontrivial simple graph $G$,
   $$1 + |V(G)| - \nu(G) - \alpha(G) \le L_s(G),$$
   where $\nu(G)$ is the matching number and $\alpha(G)$ is the independence number. Constructed via a maximal paired independent-matched subtree (`PairedTree G k`) on $|D| = 2k + 1$ vertices ($|I| = k + 1$ independent vertices and $k$ matching edges), direct leaf attachment of $V \setminus D$ into $D$, and alternating-chain augmentation (`ReachChain`) to either expose a degree-$1$ base vertex ($n - 2k$ leaves) or lift the matching to size $k + 1$ ($n - (2k + 1)$ leaves).

### Structural Counterexamples (`0` `native_decide`)

3. **`WrittenOnTheWallII.GraphConjecture60.conjecture60`**:
   Disproves $\gamma(G) + \lfloor \mathrm{tree}(G) / 2 \rfloor \le f(G)$ on a connected `Fin 10` graph with $\gamma(G) \ge 4$, $\mathrm{tree}(G) \ge 6$, and $f(G) \le 6$ ($4 + 3 = 7 > 6$).
4. **`WrittenOnTheWallII.GraphConjecture62.conjecture62`**:
   Disproves $\gamma(G) + \lambda_{\max}(G) - 1 \le f(G)$ on a connected `Fin 9` graph with $\gamma(G) \ge 3$, $\lambda_{\max}(G) \ge \lambda(1) \ge 4$, and $f(G) \le 5$ ($3 + 4 - 1 = 6 > 5$).
5. **`WrittenOnTheWallII.GraphConjecture87.conjecture87`**:
   Disproves $b(G) \le 1 + \lambda_{\min}(G) + \Delta(\overline{G})$ on a connected `Fin 9` graph with $b(G) \ge 8$, $\lambda(4) \le 2$, and $\Delta(\overline{G}) \le 4$ ($8 > 1 + 2 + 4 = 7$).
6. **`WrittenOnTheWallII.GraphConjecture88.conjecture88`**:
   Disproves $b(G) \le 1 + \lambda_{\mathrm{avg}}(G) + \mathrm{deg}_{\mathrm{avg}}(\overline{G})$ on the $5$-vertex butterfly graph (`Fin 5`) with $b(G) \ge 4$, $\sum_v \lambda(v) \le 6$, and $\sum_v \deg_{\overline{G}}(v) = 8$ ($4 > 1 + 6/5 + 8/5 = 19/5$).
7. **`WrittenOnTheWallII.GraphConjecture90.conjecture90`**:
   Disproves $b(G) \le f(G) \lfloor 2^{\lambda_{\mathrm{avg}}(G)} \rfloor / 2$ on a connected `Fin 9` graph with $b(G) \ge 6$, $f(G) \le 5$, and $\sum_v \lambda(v) \le 14$ ($2^{14/9} < 3$ via $2^{14} = 16384 < 19683 = 3^9$, giving $\lfloor 2^{\lambda_{\mathrm{avg}}} \rfloor \le 2$ and $\mathrm{RHS} \le 5 < 6$).
8. **`WrittenOnTheWallII.GraphConjecture132.conjecture132`**:
   Disproves $2 \, \mathrm{rad}(G) / |N(A)| \le \mathrm{path}(G)$ on a connected `Fin 11` graph with $A = \{10\}$, $N(A) = \{7\}$ ($|N(A)| = 1$), $\mathrm{rad}(G) \ge 3$, and $\mathrm{path}(G) \le 5$ ($6 > 5$).
9. **`WrittenOnTheWallII.GraphConjecture210.conjecture210`**:
   Disproves the traceability condition $\frac{2}{3} \, d_{\lfloor (n-1)/2 \rfloor}(\overline{G}) \le \lambda_{\min}(\overline{G})$ on a connected `Fin 10` cut-vertex graph ($K_6$ attached to cut-vertex $6$ alongside leaf $7$ and $2$-path $8\text{--}9$) where $\overline{G}$ has degree sequence $[3,3,3,3,3,4,4,7,8,8]$ and $\lambda(\overline{G}, v) \ge 2$ everywhere.
10. **`WrittenOnTheWallII.GraphConjecture214.conjecture214`**:
    Disproves the traceability condition $3 \, \gamma_2(\overline{G}) \le |M|$ on a connected `Fin 12` graph (triangle $\{0, 1, 2\}$ with three $3$-vertex pendant paths) satisfying $\gamma_2(\overline{G}) \le 3$, $|M| \ge 9$, and three degree-$1$ leaves $\{5, 8, 11\}$.

## Supporting Theorems (`WowiiWave10Proofs.lean`)

- **`WowiiWave10Proofs.isTree_addLeafGraph` & `WowiiWave10Proofs.isTree_induce_insert_leaf`**: Leaf-insertion engine certifying acyclicity and connectivity preservation under single-edge pendant extensions.
- **`WowiiWave10Proofs.degree_le_Ls` & `WowiiWave10Proofs.max_indep_containing_card_le`**: Star-preserving spanning-tree leaf lower bound $L_s(G) \ge \deg_G(v)$ and maximal independent extension bound $i(G) \le n - \deg_G(v)$.
- **`WowiiWave10Proofs.exists_maximal_pairedTree` & `WowiiWave10Proofs.pairedTree_augment_matching`**: Maximal independent-matched subtree construction and alternating-chain matching augmentation driving Conjecture 6.
- **`WowiiWave10Proofs.two_le_degree_of_mem_support_nodup`**: Walk-interior degree lemma ($\deg_G(v) \ge 2$ for every internal vertex of a duplicate-free walk) certifying non-traceability in Conjectures 210 and 214.
- **`WowiiWave10Proofs.not_isAcyclic_induce_of_c3`, `c4`, `c5`**: Induced cycle obstructions bounding `largestInducedForestSize` without $2^n$ powerset enumeration.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
