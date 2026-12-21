# A bipartite common graph that fails Sidorenko’s inequality

This note explains the argument in [BipartiteCommon.lean](BipartiteCommon.lean). The question is posed in the introduction to [On tripartite common graphs](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/on-tripartite-common-graphs/1B3EF2A2954FEAF3EED8F9209D5A6D86). The construction uses the [Li–Xu theorem](https://hexagonmath.org/pdf/2612.01621v1#page=3) and its [Lean formalization](https://github.com/Yazum/knrs-counterexamples/blob/8040d1b0888d44f3245d10b0447358fd2f624605/Projects/HG/KNRS/TheoremB.lean).

**Theorem.** There exists a finite simple bipartite graph that is common in two colors and fails Sidorenko’s inequality.

## Definitions and strategy

A graphon is a symmetric measurable function $W\colon[0,1]^2\to[0,1]$. For a finite simple graph $F$ with $m$ edges, write

$$
t(F,W)=\mathbb E\left[\prod_{uv\in E(F)}W(X_u,X_v)\right],
\qquad p(W)=\mathbb E[W(X,Y)],
$$

where the variables are independent and uniform on the unit interval. The same notation applies to a bounded symmetric kernel on a finite probability space, using independent samples from its given law.

* $F$ is **common** if $t(F,W)+t(F,1-W)\ge 2^{1-m}$ for every graphon $W$.
* $F$ satisfies **Sidorenko’s inequality** if $t(F,W)\ge p(W)^m$ for every graphon $W$.

The second property implies the first by convexity. We disprove the converse for bipartite graphs.

For disjoint graphs $F_1,F_2$, independence gives $t(F_1\sqcup F_2,W)=t(F_1,W)t(F_2,W)$. The strategy is to multiply a known counterexample by enough cycle factors to enforce commonness while preserving a strict Sidorenko deficit. The key is that the cycle is itself a proper subgraph of the counterexample.

## Construction and deficit

Subdivide the three pairs of opposite edges of $K_4$ into paths of lengths $3,4,5$ to obtain $H$. Take a face $C$ of this subdivision. Put

$$
 D=2^{85},\qquad N=(D+1)2^{194},\qquad G=H\sqcup N C_{12}.
$$

![The subdivision H and a separate copy of its outer 12-cycle.](docs/construction.svg)

Label the corners $0,1,2,3$. Use lengths $3,4,5$ on the pairs $(01,23),(02,13),(03,12)$ respectively. Give $0,2$ one color and $1,3$ the other. Alternating along each path is consistent because exactly the length-four paths have endpoints of the same color. Each face has length $3+4+5=12$. Thus $G$ is bipartite with $m=24+12N$ edges. The proof keeps isolated vertices on the face when comparing with $H$ and drops them before adjoining copies. This leaves the density unchanged.

[Deficit.lean](BipartiteCommon/Deficit.lean) uses the density limits in Li–Xu Theorem B for this layout. On a sequence of finite normalized Gram kernels, the density of $H$ tends to $1-\eta$ for some $\eta\in(0,1)$, and that of every proper spanning edge subgraph tends to one. The face is proper. After fixing $N$, the density of $G$ therefore tends to $1-\eta$. A single late term yields a strict Gram witness. The imported transfer theorem gives a graphon with the strict deficit as well as failure of the finite simple host formulation of Sidorenko’s inequality.

To see the graphon rescaling explicitly, let $P$ be a finite nonnegative mean-one kernel at such a late term, and take $L>\max(1,\max P)$. Represent $U=P/L$ by a step graphon with interval lengths equal to the probability weights. Then $p(U)=1/L$ and

$$
t(G,U)=L^{-m}t(G,P)<L^{-m}=p(U)^m.
$$

This step requires no uniform upper bound on the sequence. The bound by four below applies only in the proof of commonness.

## The central estimate

The rest of the proof establishes commonness. It suffices to prove the Sidorenko bound for colors of density at least $1/4$ on finite probability spaces. Dividing such a color by its mean gives a symmetric kernel $0\le T\le4$ of mean one. We first prove

$$
1-t(H,T)\le D\Delta,\qquad \Delta=t(C_{12},T)-1.
$$

The linear dependence on $\Delta$ matters. For fixed $N$, the factor $(1+\Delta)^N$ gains only order $\Delta$ as $\Delta$ tends to zero.

### Notation

Use the operator $Tf(x)=\mathbb E_Y[T(x,Y)f(Y)]$ and weighted kernel multiplication $(ST)(x,y)=\mathbb E_Z[S(x,Z)T(Z,y)]$. Then $P_k=T^k$ integrates a path of $k$ edges with endpoints fixed. Let $J$ be the constant-one kernel, which projects onto the constant functions. Put $A_k=P_k-J$, $r_k=A_k\mathbf1$ and $B_k=P_k(I-J)$. Thus $B_k(x,y)=A_k(x,y)-r_k(x)$. Write

$$
 v=\|r_1\|_2^2,\quad
 b_k=\|B_k\|_{\rm HS}^2,\quad q_k=\|A_k\|_{\rm HS}^2.
$$

Here $\|S\|_{\rm HS}^2=\mathbb E[S(X,Y)^2]$ and $\|f\|_2^2=\mathbb E[f(X)^2]$. In the Lean path definitions a path of length $k$ has index $k-1$, its number of internal vertices.

### Six-step control

[Walk.lean](BipartiteCommon/Walk.lean) and [Face.lean](BipartiteCommon/Face.lean) identify the face integral with $\|P_6\|_{\rm HS}^2$ by integrating opposite paths. Put $d=T\mathbf1$, $e=Td$, $h=Te$. Self-adjointness gives the exact identity

$$
 \|h\|^2-1-3v=\|h-d\|^2+2\|e-\mathbf1\|^2\ge0.
$$

To verify the identity, expand the squares and use $\langle h,d\rangle=\|e\|^2$, $\langle e,\mathbf1\rangle=\|d\|^2$ and $\|d\|^2=1+v$. Also $\langle P_6,J\rangle_{\rm HS}=\langle T^6\mathbf1,\mathbf1\rangle=\|h\|^2$. Consequently $q_6=\Delta+2-2\|h\|^2\le\Delta-6v$. This supplies both $6v\le\Delta$ and $q_6\le\Delta$.

### Pairwise control

The row decomposition gives $q_k=b_k+\|r_k\|^2$. The recurrence $B_{k+1}=TB_k$ lets us move a power of $T$ from one side of an inner product to the other. Cauchy–Schwarz therefore gives

$$
 b_2^2\le b_1 b_3,\quad b_3^2\le b_1 b_5,\quad
 b_4^2\le b_2 b_6,\quad b_5^2\le b_4 b_6.
$$

Let $M=\max(b_2 b_5,b_3 b_4)$. Multiplying the first and fourth inequalities, and then the second and third, gives $M^2\le b_1b_6 M$, hence $b_3b_4\le b_1b_6$. This step also covers $M=0$.

For $k\le5$, the elementary bounds $|A_k|\le2^{11}$ and $q_k\le2^{22}$ suffice. Averaging squares gives $b_{k+1}\le16 b_k$. The recurrence $r_{k+1}=T r_k+r_1$ implies $\|r_{k+1}\|^2\le32\|r_k\|^2+2v$, so $\|r_k\|^2\le2^{24}v$ for $k\le5$. The mean of $r_1$ is zero and the mean increment of $r_{k+1}$ over $r_k$ is $\langle r_k,r_1\rangle$. Thus $\int r_k\le2^{28}\Delta$ for $k\le5$.

These bounds yield, for $3\le i<j\le5$,

$$
 b_i b_j\le2^{30}\Delta,\qquad
 q_i q_j=b_i b_j+\|r_i\|^2q_j+b_i\|r_j\|^2\le2^{48}\Delta.
$$

See [Interpolation.lean](BipartiteCommon/Interpolation.lean) and [Bounds.lean](BipartiteCommon/Bounds.lean). Controlling a *pair* is what lets us remove several factors at once without losing linear dependence on $\Delta$.

For clarity, $b_1\le 2^{22}$ and $b_6\le\Delta$ give $b_3b_4\le 2^{22}\Delta$. Replacing $b_4$ by $b_5$ costs at most a factor of $16$, and replacing $b_3$ by $b_4$ costs at most another $16$. For the row contributions, each of the two remaining summands in the expression for $q_iq_j$ is at most $2^{46}v$. This proves the displayed bounds even when $\Delta=0$.

### Six factors and four intact faces

[Contract.lean](BipartiteCommon/Contract.lean) integrates the 18 internal vertices of $H$. There are six factors on four independent corners. Each opposite pair has the same kernel $P_i$. Expand each as $1+A_i$, but subtract the four **uncentered** triangular products first. Every adjacent pair belongs to exactly one triangle. Its coefficient becomes zero. Each single edge belongs to two triangles and gets coefficient $-1$. The constant has coefficient $-3$. Each triangle has integral $1+\Delta$.

This leaves the following terms. Indices in this list refer to lengths. The exact identity and all case assignments are checked in [Six.lean](BipartiteCommon/Six.lean).

| Terms | Bound used |
|---|---|
| 6 negative single factors | Use $\int r_i\le2^{28}\Delta$. |
| 3 opposite pairs | The expectation is the square of a mean. |
| 16 three-edge trees | Integrate two leaves, then apply Cauchy–Schwarz to the two row errors. |
| 12 triangles with a pendant edge | Integrate the pendant edge. Its row error is independent of the opposite edge of the same length. Apply Cauchy–Schwarz against one other edge and bound the last factor uniformly. |
| 3 groups containing two full opposite pairs | Group the three four-cycles, six five-edge sets and one six-edge set without duplication. Cauchy–Schwarz separates the two matchings. Independence within each matching gives $q_i q_j$. |

For example, a triangle with a tail reduces to $r_i(a)A_i(b,c)A_j(a,b)A_k(a,c)$. The first two factors have joint second moment $\|r_i\|^2 q_i$ by independence. The third has second moment $q_j$. This costs at most $2^{11}\sqrt{\|r_i\|^2 q_i q_j}$. In the last row the leftover factor is either a product of two path kernels or $1+A_k+A'_k$, uniformly bounded by $2^{22}$. The code in [Terms.lean](BipartiteCommon/Terms.lean) uses the same loose lower bound $-2^{71}\Delta$ for each potentially negative term or group. The four face contributions and the constant sum to $1+4\Delta$. The total loss fits inside $2^{85}\Delta$.

Here is an explicit way to count the last row without overlap. Let $X_i,Y_i$ be the two opposite centered factors of length $i$, and put $Z_i=X_iY_i$. The ten monomials containing two complete matchings sum to

$$
Z_3Z_4(1+X_5)(1+Y_5)
+Z_3Z_5(1+X_4+Y_4)
+Z_4Z_5(1+X_3+Y_3).
$$

Only the first group contains the six-edge term. Since $\mathbb E Z_i^2=q_i^2$, the absolute expectation of each group is at most $2^{22}q_iq_j\le 2^{70}\Delta$. For the trees, two leaf integrations give a bound of $2^{11}\cdot 2^{24}v$, also valid when both leaves have the same neighbor. Thus at most $6+16+12+3=37$ terms or groups can cost $2^{71}\Delta$ each. Since $37\cdot 2^{71}<2^{85}$, the central estimate follows.

## From the estimate to commonness

### A uniform lower bound

Write $a=t(H,T)$. Let the two vertex classes of $H$ have sizes $s,t$. As $s+t=22$, the complete bipartite graph on these classes has $st\le 121$ edges. For independent $X_1,\dots,X_s,Y$, let $R=\mathbb E_Y\prod_{i=1}^s T(X_i,Y)$. Jensen’s inequality twice gives

$$
t(K_{s,t},T)=\mathbb E[R^t]\ge (\mathbb E R)^t
=\left(\mathbb E_Y[(\mathbb E_X T(X,Y))^s]\right)^t
\ge (\mathbb E T)^{st}=1.
$$

Each additional edge contributes a factor at most four to a nonnegative product. Hence $1\le 4^{st-24}a\le 2^{194}a$.

### Choosing the number of cycles

The lower bound on $a$ ensures $Na\ge D+1$ even when $\Delta$ is large. Since $\Delta\ge0$, Bernoulli’s inequality and the central estimate give

$$
 t(G,T)=a(1+\Delta)^N\ge a+Na\Delta
 \ge (a+D\Delta)+\Delta\ge 1+\Delta.
$$

### The two colors

For a color $W$ of density $p\ge1/4$ on a finite space, take $T=W/p$. The preceding bound gives $t(G,W)=p^m t(G,T)\ge p^m$. When both colors qualify, convexity gives $p^m+(1-p)^m\ge 2^{1-m}$. Otherwise the larger color alone contributes at least $(3/4)^m\ge 2^{1-m}$, since $(3/2)^m\ge 2$ for $m\ge 2$.

### Passing to graphons

Let $W$ be a graphon, choosing values in $[0,1]$ everywhere by clipping on a null set if needed. Draw independent uniform points $X_1,\dots,X_n$. Apply finite commonness to the matrix $W(X_i,X_j)$ with uniform weights and its complement.

Put $v_G=|V(G)|$ and take $n\ge v_G$. A uniformly random map from $V(G)$ into the sample indices is injective with probability $\alpha_n=\prod_{j=0}^{v_G-1}(1-j/n)$. For each injection, the chosen points have the required independent product law. For every other map each color product is at most one. Keeping only the injective terms and allowing the worst possible contribution from all collisions gives

$$
2^{1-m}\le \alpha_n\bigl(t(G,W)+t(G,1-W)\bigr)+2(1-\alpha_n).
$$

The graph is fixed, so $\alpha_n\to 1$. This proves commonness for every graphon and completes the proof. See [Sampling.lean](BipartiteCommon/Sampling.lean) and [Graphons.lean](BipartiteCommon/Graphons.lean) for the formal argument.

The proof concerns the disjoint two-color construction. It makes no claim about the stronger connected or multicolor variants, the smallest possible example, or publication priority.
