# Prior bounds and what changes

This comparison concerns the universal Euclidean Borsuk number. A bound on a special class of sets, a different metric, a graph coloring count without a uniform diameter gap, or an estimate for illumination alone does not give the comparisons below.

The literature check on 13 December 2026 covered the papers and repositories linked below, arXiv, Zenodo records, GitHub, Hexagon and the Palomar record. These are the smallest general bounds we located for the four dimensions. A literature search can miss simultaneous work. The Lean proof is independent of this bibliography.

## Dimension 5 · 12 to 11

[Alexander Tolmachev, Theorem 1 and Section 4](https://arxiv.org/pdf/2611.16775) obtains twelve using three contact points of a minimum enclosing ball. A four-parameter family of enclosing bodies is subdivided using power diagrams with rigorous error checks. The [accompanying repository](https://github.com/Alexandr-Tolmachev/borsuk-bounds) contains the computer-assisted certificates.

Here two contacts leave three orthogonal coordinates. Each of their eight closed orthants has nonnegative inner products. Three caps give $8+3=11$.

## Dimension 6 · 28 to 19

[Tolmachev, Theorem 2](https://arxiv.org/pdf/2611.16775#page=19) gives $1+30=31$. [Aditya Reddy Pullagurla, version 2, 6 December 2026](https://doi.org/10.5281/zenodo.24877819) gives $1+27=28$. The latter uses 27 integer sites to certify $K(5,1569/20000)\le27$ and invokes Tolmachev's Proposition 3.3. Here $K(m,\mu)$ allows inner products as low as $-\mu$ within each cell of the unit sphere in $\mathbb R^m$. [Version 1](https://doi.org/10.5281/zenodo.24734223) is the record cited by Tanaka.

Our horizontal space has dimension four, so $16+3=19$. The comparison uses the preprint's stated universal bound. Its external verification code is not an input to our proof.

## Dimension 7 · 45 to 35

[Tolmachev, Proposition 5.2, (5.3) and Section 5.3](https://arxiv.org/pdf/2611.16775#page=17) uses the normal regions of 12 weighted signed axes and 32 even sign words in six dimensions. The weight $7/3$ gives $K(6,1/19)\le44$, leading to $1+44=45$.

We work in five horizontal dimensions and obtain $32+3=35$. The 44-cell construction below is needed only for our dimension-eight result.

## Dimension 8 · 86 to 47

[Tolmachev, Section 5.3](https://arxiv.org/pdf/2611.16775#page=19) gives $1+2\cdot44=89$. [Toru Tanaka](https://hexagonmath.org/2612.00805v1) improves this to 86 by splitting a lens with one prescribed contact. The lower layer uses 78 cells and the upper layer uses eight simplex regions. The [Lean 4 formalization](https://github.com/truth-mines/borsuk-eight-dimensional-cover-lean) has a [Palomar verification record](https://delphi.science/r/palomar/PALOMAR-2026-12-10-000012). Tanaka gives an explicit squared diameter factor of $599677/600000$. Our result reduces the number of parts, with a positive existential gap. A matching numerical factor for 47 parts is not established here.

We use Tolmachev's set of labels with different cells. For $X_i=|x_i|$, put $B_i=\sum_{j\ne i}X_j$ and $a=\min_i X_i$. With even parity of the input signs, an axis qualifies when $X_i\ge B_i$. With odd parity the threshold changes to $B_i-3a$. If the reverse weak inequalities all hold, use the input word for even parity or flip any minimum position for odd parity. Both signs at zero are allowed. The geometry gives $K(6,0)\le44$ for this closed cover, which suffices for the two-contact argument. A negative lower bound would leave a gap in the equality case.

For a short contact pair we pay for three caps. For a diametral contact pair we use two. The unconditional count is $44+3=47$. The exceptional projection at zero has a separate treatment in Section 4 of the [paper](two-contacts.pdf).

## Scope

- For $d=4$ this construction gives seven unconditionally and six under an additional hypothesis. [Chalmers](https://arxiv.org/abs/2611.17375) and [Tolmachev](https://arxiv.org/abs/2611.16775) give six unconditionally.
- For $d=9$ the estimate $3s^2-1-2\alpha$ reaches zero at $a=1/9$ and $\alpha=1/3$. This explains the cutoff in this proof. It is not an impossibility result about other reductions.
- A regular $d$-simplex requires $d+1$ parts. None of the four improved upper bounds equals that lower bound.
- External papers are cited for context. No external code, manuscript or unpublished archive is needed to check the four Lean statements.
