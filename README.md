# A bipartite common graph that fails Sidorenko’s inequality

**Does every bipartite common graph satisfy Sidorenko’s inequality?** No. The counterexample below answers the [question of Grzesik, Lee, Lidický and Volec](https://doi.org/10.1017/S0963548322000074) for ordinary two-color commonness.

The distinction is that commonness bounds the **sum** of the red and blue densities. Sidorenko’s inequality bounds the density in **each** color separately. The graph constructed here can fall below the individual bound in a sparse color while the other color supplies enough monochromatic copies for the sum.

[Read the proof](PROOF.md) · [Inspect the Lean theorem](BipartiteCommon.lean) · [Reproduce the verification](VERIFICATION.md)

## The counterexample

Replace each edge of $K_4$ by a path. Give opposite edges equal lengths, using $3$ for $01,23$, $4$ for $02,13$ and $5$ for $03,12$. Call the resulting graph $H$. Every face is now a 12-cycle. Adjoin $N$ separate copies of one such cycle.

$$
G=H\sqcup N C_{12},\qquad N=(2^{85}+1)2^{194}.
$$

![The 22 vertices of H with its four corners numbered, beside a separate cycle with 12 vertices. The outer boundary of H follows paths of lengths 3, 5 and 4.](docs/construction.svg)

The path colors indicate lengths. Trace the outer face $0\to1\to2\to0$ to see where the cycle comes from. The graph $G$ has $22+12N$ vertices and $m=24+12N$ edges. Its density factors as $t(H,W)t(C_{12},W)^N$, so the proof never needs to enumerate all its vertices.

## Theorem

Write $t(F,W)$ for the homomorphism density of $F$ in a graphon $W$, and $p(W)=\int_{[0,1]^2}W$. The same graph $G$ satisfies both statements.

1. For **every** graphon $W$, $t(G,W)+t(G,1-W)\ge 2^{1-m}$.
2. For **some** graphon $U$, $t(G,U)<p(U)^m$.

The construction is disconnected, as allowed by the question. The copy count is a sufficient bound, with no claim of minimality.

## Why adding cycles works

The two parts use different properties of the same 12-cycle.

* **Commonness.** For a symmetric mean-one kernel $0\le T\le4$, set $\Delta=t(C_{12},T)-1$. The key estimate is $1-t(H,T)\le 2^{85}\Delta$. Each extra cycle multiplies the density by $1+\Delta$. Enough copies compensate for the entire possible deficit of $H$ in this range. Normalizing colors of density at least $1/4$ then proves commonness.
* **Failure of Sidorenko’s inequality.** [Li and Xu’s Theorem B](https://hexagonmath.org/pdf/2612.01621v1#page=3) supplies mean-one kernels on which the density of $H$ approaches $1-\eta$ for some $\eta>0$, while its face density approaches one. Since $N$ is fixed before taking the limit, the extra cycles preserve the strict limiting deficit. Rescaling gives a graphon witness.

## Check the proof

With Git and [elan](https://lean-lang.org/install/) installed, run these commands from the project root. The project pins Lean 4.30.0 and the dependency revisions.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

Compare the final two axiom reports with the [expected audit](verification/expected-audit.txt). The [verification guide](VERIFICATION.md) also gives an automated PowerShell check and an offline source comparison.

## Reading the formal proof

| Question | Source |
| --- | --- |
| What does Lean assert about graphons? | [BipartiteCommon.counterexample](BipartiteCommon.lean) |
| How are the graph and the proper face chosen? | [Core](BipartiteCommon/Core.lean) and [Face](BipartiteCommon/Face.lean) |
| How does the deficit survive the disjoint union? | [Products](BipartiteCommon/Products.lean) and [Deficit](BipartiteCommon/Deficit.lean) |
| Where is the central estimate proved? | [Contract](BipartiteCommon/Contract.lean), [Six](BipartiteCommon/Six.lean) and [Terms](BipartiteCommon/Terms.lean) |
| How are the copy count and the two colors handled? | [Completion](BipartiteCommon/Completion.lean) and [Colors](BipartiteCommon/Colors.lean) |
| How does finite commonness extend to graphons? | [Sampling](BipartiteCommon/Sampling.lean) and [Graphons](BipartiteCommon/Graphons.lean) |

## References

1. Andrzej Grzesik, Joonkyung Lee, Bernard Lidický and Jan Volec. [*On tripartite common graphs*](https://doi.org/10.1017/S0963548322000074). *Combinatorics, Probability and Computing* **31** (2022), 907–923. The introduction poses the question.
2. Ruonan Li and Chuandong Xu. [*Counterexamples to the KNRS Conjecture from Subdivisions of K₄*](https://hexagonmath.org/pdf/2612.01621v1#page=3). Preprint, 2026. The proof uses Theorem B and its [Lean formalization](https://github.com/Yazum/knrs-counterexamples/tree/8040d1b0888d44f3245d10b0447358fd2f624605).
