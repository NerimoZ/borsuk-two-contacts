# Two contacts and Borsuk upper bounds in dimensions 5–8

[Read the paper (PDF)](two-contacts.pdf) · [Lean proof](Borsuk47.lean) · [Statements to check](Audit.lean) · [Referee guide](REVIEW.md) · [Verification log](verification.txt)

For every bounded set of positive diameter in real Euclidean space, we prove the following upper bounds on the number of parts of strictly smaller diameter.

| Dimension | Earlier upper bound | This work | Fewer parts | Construction |
|---:|---:|---:|---:|---|
| 5 | [12 — Tolmachev](https://arxiv.org/abs/2611.16775) | **11** | 1 | 3 caps + 8 orthants |
| 6 | [28 — Pullagurla](https://doi.org/10.5281/zenodo.24877819) | **19** | 9 | 3 caps + 16 orthants |
| 7 | [45 — Tolmachev](https://arxiv.org/pdf/2611.16775#page=19) | **35** | 10 | 3 caps + 32 orthants |
| 8 | [86 — Tanaka](https://hexagonmath.org/2612.00805v1) | **47** | 39 | 3 caps + 44 parity cells |

**Research preprint, 13 December 2026.** The [literature comparison](PRIOR-BOUNDS.md) identifies the earlier constructions and their precise scope. The table compares upper bounds. It does not determine the optimal values, establish publication priority or resolve Borsuk's conjecture in these dimensions. Independent mathematical and formal review is invited.

## The statement

The Borsuk number $b(d)$ is the least integer $n$ such that every bounded set of positive diameter in $\mathbb R^d$ can be partitioned into at most $n$ sets of strictly smaller diameter.

For each row of the table, let $n$ be the bound in **This work**. For every bounded set $S\subseteq\mathbb R^d$ of positive diameter $D$, there is a coloring of $\mathbb R^d$ with colors $0,\ldots,n-1$ such that **each color class restricted to $S$ has diameter strictly less than $D$**.

Discard empty color classes to obtain a partition. Diameter is a supremum. The set can be infinite, nonclosed and nonspherical. For each row there is also a single $\eta\in(0,1)$, independent of $S$, for which every class can have diameter strictly below $(1-\eta)D$. The proof gives no numerical value for $\eta$.

The four numerical conclusions are checked together in [Audit.lean](Audit.lean).

~~~lean
theorem Borsuk47.four_bounds :
    Borsuk47.b 5 ≤ 11 ∧ Borsuk47.b 6 ≤ 19 ∧ Borsuk47.b 7 ≤ 35 ∧ Borsuk47.b 8 ≤ 47 :=
  ⟨Borsuk47.b5_le_11, Borsuk47.b6_le_19, Borsuk47.b7_le_35, Borsuk47.b8_le_47⟩
~~~

## Why two contacts help

1. **Choose a plane.** Pass to the compact closure and scale its minimum enclosing ball to the unit ball. Contact points have a convex combination at the center. Two can be chosen with inner product at most $-1/d$. Apart from an antipodal case, they span a plane. Write $x=(z,t,X)$ with $X\in\mathbb R^{d-2}$.
2. **Separate the caps.** For a contact pair shorter than the diameter, three cuts make the scalar part of the squared-distance gap strictly positive on the core. The calculation keeps the slack of every interior point. Any horizontal label with nonnegative pairwise inner products now works.
3. **Remove equality.** When the contacts realize the diameter, two tilted caps suffice. A single rotation rules out the remaining orthogonal pairs with nonzero horizontal projections. A separate argument covers the exceptional zero projection. Closed classes give strict diameter bounds by compactness before any ties are broken.
4. **Cover the remaining directions.** Dimensions 5–7 use the orthants of the horizontal space. In dimension 8 the six remaining coordinates need only 44 labels. The 12 signed axes and 32 even sign words also occur in Tolmachev's construction. Our parity-dependent rule ensures nonnegative inner products even on ties. The example on page 6 of the paper shows why zero inner products matter.

For $N_m$ the minimum number of closed nonobtuse cells covering the unit sphere in $\mathbb R^m$, the general result is

$$
b(d)\le N_{d-2}+3\qquad (4\le d\le8).
$$

If the closure contains two points at distance $D$ on its minimum enclosing sphere, $N_{d-2}+2$ parts suffice for that input for every $d\ge4$. In dimensions 5–8 this gives **10, 18, 34, 46** under the additional hypothesis. The general bound in dimension 4 from this method is seven. Six is already known.

## Reproduce the verification

Use Git, [elan](https://github.com/leanprover/elan), Python 3.10 or later and a connection for the initial dependency download. The [toolchain](lean-toolchain) pins Lean 4.19.0 and the [manifest](lake-manifest.json) pins Mathlib and its dependencies. From a clean checkout run

~~~sh
git clone https://github.com/NerimoZ/borsuk-two-contacts.git
cd borsuk-two-contacts
lake exe cache get
lake env python -I -B verify.py
~~~

Substitute `python3` if needed. The last command uses only the Python standard library. It compiles the proof from source with `-t0`, warnings as errors and implicit parameter creation disabled. It replays the fresh module, verifies the interfaces, then runs two separate arithmetic checks. The expected final line starts with `PASS.`

For a Lean-only check after fetching the dependencies, run

~~~sh
lake build Borsuk47
lake env lean -t0 -DwarningAsError=true -DautoImplicit=false Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean .lake/build/lib/lean/Borsuk47.olean
~~~

## What is checked

- [Borsuk47.lean](Borsuk47.lean) contains the full Euclidean proof over Mathlib. It imports no project code or computed certificate. The separate statement file checks the quantifiers, the ambient metric, the fibers and attainment of the two minima.
- [Replay.lean](Replay.lean) replays 655 declarations, including 450 theorem declarations, relative to the imports. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The replay uses Lean's own kernel. It also follows five dependency paths, including both proofs of the dimension-eight bound.
- [verify_contacts.py](verify_contacts.py) and [verify_audit47.py](verify_audit47.py) cross-check scalar inequalities and the parity cover. There are 91,980 ordered generator comparisons, of which 13,560 have zero inner product. Lean proves the real-vector statement directly. The arithmetic scripts are supplementary.
- [Verification log](verification.txt) records a Windows run with local copies of the pinned dependencies and cached Mathlib modules. A fresh download of all dependencies is outside that run. The scripts trust the local Lean executable and imported libraries.
- [SHA256SUMS](SHA256SUMS) records the distributed files. On a system with GNU coreutils, run `sha256sum -c SHA256SUMS`. Hashes identify bytes and do not authenticate authorship.

The [paper source](two_contacts.tex) builds with `tectonic --untrusted two_contacts.tex`. This produces `two_contacts.pdf`, distributed here as `two-contacts.pdf`. [PROOF.md](PROOF.md) is a shorter account of dimension eight with its own section numbering.

**Disclosure.** The project used substantial AI assistance, including OpenAI Codex, for the mathematics, writing and Lean formalization. Please report issues with a page or declaration name and the commit under review.

## Licenses

The article (PDF and LaTeX) and the original Markdown documentation are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Credit nayun (nerimoz), link to the license and indicate any changes.

The original Lean and Python code is licensed under the [MIT License](LICENSE-MIT.txt). Retain the copyright and permission notices when redistributing the code or substantial portions of it.
