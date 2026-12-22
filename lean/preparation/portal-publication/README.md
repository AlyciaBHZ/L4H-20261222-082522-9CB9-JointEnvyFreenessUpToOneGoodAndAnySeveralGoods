# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Joint envy-freeness up to one good and up to any several goods for additive valuations

## Original statement

    For every integer $k\ge 2$, every instance with a nonempty finite set $N$ of agents, a finite set $M$ of indivisible goods and nonnegative additive valuations $v_i$, $i\in N$, admits a complete allocation $X=(X_i)_{i\in N}$ that is simultaneously EF1 and EF$k$X.

## Source or original work

    Georgios Amanatidis, Anna Korfiati, Spyridon Matiatos and Alexandros A. Voudouris, arXiv 2612.02868 version 1, Section 6, Conclusion, third paragraph, page 24.

## Definitions and assumptions

    Each $v_i$ is additive, $v_i(T)=\sum_{g\in T}v_i(g)$ with real $v_i(g)\ge 0$. A complete allocation partitions $M$ into pairwise disjoint bundles $X_i$, some possibly empty. $X$ is EF1 if for all $i,j\in N$ with $X_j\ne\emptyset$ there is $g\in X_j$ with $v_i(X_i)\ge v_i(X_j\setminus\{g\})$. $X$ is EF$k$X if for all $i,j\in N$ and every $D\subseteq X_j$ with $|D|=\min\{k,|X_j|\}$ we have $v_i(X_i)\ge v_i(X_j\setminus D)$; as in Definition 2.1, goods of value zero to agent $i$ may belong to $D$.
