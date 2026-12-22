# Joint envy-freeness up to one good and up to any several goods for additive valuations

## Original statement

For every integer $k\ge 2$, every instance with a nonempty finite set $N$ of agents, a finite set $M$ of indivisible goods and nonnegative additive valuations $v_i$, $i\in N$, admits a complete allocation $X=(X_i)_{i\in N}$ that is simultaneously EF1 and EF$k$X.

## Source or original work

Georgios Amanatidis, Anna Korfiati, Spyridon Matiatos and Alexandros A. Voudouris, arXiv 2612.02868 version 1, Section 6, Conclusion, third paragraph, page 24.

## Definitions and assumptions

Each $v_i$ is additive, $v_i(T)=\sum_{g\in T}v_i(g)$ with real $v_i(g)\ge 0$. A complete allocation partitions $M$ into pairwise disjoint bundles $X_i$, some possibly empty. $X$ is EF1 if for all $i,j\in N$ with $X_j\ne\emptyset$ there is $g\in X_j$ with $v_i(X_i)\ge v_i(X_j\setminus\{g\})$. $X$ is EF$k$X if for all $i,j\in N$ and every $D\subseteq X_j$ with $|D|=\min\{k,|X_j|\}$ we have $v_i(X_i)\ge v_i(X_j\setminus D)$; as in Definition 2.1, goods of value zero to agent $i$ may belong to $D$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 6, Conclusion, third paragraph

https://arxiv.org/pdf/2612.02868v1

Paper 6b2a254fc055d8e48efa9a53 / 3 / s6p3

SHA-256: 6e138cba9e3a9656870e4155ba87fe85ae40e856b172c07a79f16401132e11b5

Page 24, Section 6, Conclusion, third paragraph, first sentence, open question on combining envy-freeness up to one good with envy-freeness up to any number of goods from two on

More generally, it remains open whether EF1 and EFkX can always be satisfied simultaneously for k ≥ 2.
