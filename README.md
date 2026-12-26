# Prescribed Tate–Shafarevich summands on Jacobians with full adelic image

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Research preprint, 24 pages](paper/jacobians-with-large-sha.pdf) · [LaTeX](paper/jacobians-with-large-sha.tex) · [Lean declarations](LargeSha.lean) · [Verification report](verification/lean.txt)

## Main results

For every finite abelian group $A$, the paper gives a construction of infinitely many pairwise geometrically nonisomorphic Jacobians $J/\mathbb Q$ of curves with a rational point such that

* the joint Galois image on all Tate modules is $\operatorname{GSp}_{2g}(\widehat{\mathbb Z})$,
* the Tate–Shafarevich group of $J$ contains $A\oplus A$ as a direct summand on which the Cassels–Tate pairing is perfect,
* one abelian extension of exponent $\exp(A)$ kills the summand.

See **Theorem 19 and Corollary 20 on page 18**. The dimension may grow. There is no assumption of finiteness of the ambient Tate–Shafarevich group. Its full isomorphism type is left unspecified.

For $A=(\mathbb Z/d\mathbb Z)^r$ with $d\ge 3$, Theorem 1 gives genus $(2r+6)(d-1)$, rational rank at least $2r+8$ and rank gain at least $(2r+2)(d-1)$ over one totally real cyclic field of degree $d$ ramified at just two primes. This single field kills the full displayed summand. Its degree is minimal for each generator by corestriction. For $d=2$, the construction in section 14 also works with projection degree four.

For example, take $A=\mathbb Z/4\mathbb Z\oplus\mathbb Z/8\mathbb Z$. Theorem 19(a) has $N=8$, $M=13$, $D=8$, genus $84$ and rational rank at least $18$. The two blocks of the paired summand are killed over a cyclic quartic field and a disjoint cyclic octic field. A subgroup of a free module of exponent eight need not split off. Here we prove that the two blocks do split off together.

## Relation to the motivating question

[Flynn and Shnidman, after Theorem 1.5, p. 483](https://people.maths.ox.ac.uk/flynn/arts/art42.pdf#page=3) asked for a prime-order class with full Mumford–Tate group and irreducible action on the corresponding torsion. Full adelic image yields these conditions at every prime. The [companion preprint](https://github.com/IulianRobert94/generic-jacobians/tree/c09e12344fdd3a78274404f7c9bfad1147a7ff1f) uses a separate plane-curve construction. Here we use differences of marked fibers and make several orders coexist.

## Verification boundary

The research claims are proved in the manuscript and await independent review. The Lean project checks the following algebraic statements with their hypotheses explicit.

| Module | Checked statement |
|---|---|
| [Cyclic](LargeSha/Cyclic.lean) | Norm, carry, cyclic cocycle and annihilation identities. |
| [Primitive](LargeSha/Primitive.lean) and [MixedPrimitive](LargeSha/MixedPrimitive.lean) | Integral cochain identities for one cyclic field and for two distinct fields. |
| [Coordinates](LargeSha/Coordinates.lean) and [Summand](LargeSha/Summand.lean) | Coordinates for characters into the torsion of $\mathbb Q/\mathbb Z$ and splitting from diagonal mixed entries. |
| [Triangular](LargeSha/Triangular.lean) | Explicit retraction when the mixed entries above the diagonal are unknown. |
| [Prescribed](LargeSha/Prescribed.lean) | Direct summands for a collection of distinct prime powers given the pairings within each block. Orthogonal splitting with given component retractions. |

The construction of the curves, duality and the actual local pairing evaluations, the sieve, monodromy and specialization are arguments on paper. Lean checks the algebra assuming the relevant geometric data. All 28 recorded axiom reports use only standard Lean axioms.

With Lean 4.36.0 and the pinned Mathlib revision, run

```sh
lake exe cache get
lake --wfail build
lake env lean LargeSha.lean
```

[GitHub Actions](https://github.com/IulianRobert94/jacobians-with-large-sha/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/jacobians-with-large-sha) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
