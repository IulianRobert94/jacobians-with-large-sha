# Scope and priority

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

The [preprint](paper/jacobians-with-large-sha.pdf) is dated 26 December 2026. This is a targeted literature comparison. We have no independent certification of priority.

## Claim kept under review

For each $d\ge3,r\ge1$ a fixed cyclic extension $E/\mathbf Q$ of degree $d$ ramified at two primes works for infinitely many geometrically nonisomorphic Jacobians with full adelic image. A perfectly paired direct summand $(\mathbf Z/d)^{2r}$ in the ground-field Tate–Shafarevich group maps to zero on restriction to $E$. There is a simultaneous lower bound for Mordell–Weil rank gain throughout the lattice of intermediate fields. Degree two follows through a sextic field. The dimension varies with the two parameters.

Section 14 treats several orders at once. For arbitrary finite abelian $A$ the summand $A\oplus A$ has a perfect restricted pairing. The stronger formulation that $A$ splits as an abstract summand matters for unequal powers of a given prime. In the case $A=(\mathbb Z/2\mathbb Z)^r$ this argument permits degree four for the projection and degree two for the splitting field.

## Closest antecedents found

* [Shnidman–Weiss, Theorems 1 and 2, pp. 1–2](https://arxiv.org/pdf/2106.14096#page=1) obtain elements of each prime order on geometrically simple abelian varieties over $\mathbf Q$ via optimal quotients, isogenies and twists. [Flynn–Shnidman, Theorem 1.5 and the following paragraph, p. 483](https://doi.org/10.1017/S1474748024000392) obtain unbounded prime rank with simplicity and ask explicitly for genericity. The manuscript answers their two stated genericity conditions with a stronger joint Galois-image conclusion, subject to independent review.
* [Fisher, appendix to Flynn–Shnidman, Proposition A, pp. 16–17 of the preprint](https://arxiv.org/pdf/2209.08088#page=17) pairs Kummer classes on one side with differences of cyclotomic characters on the dual side. An individual difference gives a nonzero class annihilated in a cyclic extension of degree $p$, ramified exactly at those two primes. This is already a source of examples with a common splitting field on unrestricted products of abelian varieties by repeating a factor. Distinct unordered pairs of primes give distinct character fields, and the result does not assert a common field for the whole family of independent classes. It does not rule out other common trivializations either.
* [Kim–Yu, Proposition 3.5, p. 15](https://arxiv.org/pdf/2612.30264#page=15) implies a genuine simultaneous example in degree two on Jacobians over $\mathbf Q$ with rational two-torsion. Start with a split hyperelliptic curve of genus $h$, apply a preliminary quadratic twist ramifying at an odd good prime, then choose $\tau$ in inertia there acting by $-1$ on four-torsion. By Proposition 3.5(ii),(iv) with $\omega=1$, the old Kummer classes of the rational two-torsion inject into the two-Selmer group of the second twist and acquire the perfect Weil pairing. All restrict to Kummer classes of rational points over the quadratic field of the second twist. Hence $(\mathbf Z/2)^{2h}$ splits off with perfect pairing and is killed simultaneously. Compare also their [Proposition 6.7, p. 27](https://arxiv.org/pdf/2612.30264#page=27). The simultaneous deduction is ours from their proposition. Their general unboundedness theorems include fixed dimensions. In the deduction here the mod-two image is trivial.
* [Vavasour–Wuthrich, pp. 20–21 and Example C on p. 26](https://arxiv.org/pdf/2306.13365#page=26) treat capitulation kernels on elliptic curves and exhibit a one-dimensional subspace for the elliptic curve 681b3 in the cubic extension of conductor 19. Their paper distinguishes deductions based on descent from predicted group orders under BSD.
* [Shiga, pp. 1–2](https://arxiv.org/pdf/2411.12316#page=1), [Graham, version 2](https://hexagonmath.org/2612.00109v2) and [Xu](https://arxiv.org/abs/2612.32072) address several aspects of groups over extensions or their invariant parts. The kernel of restriction from the base field is a different invariant. [Creutz](https://arxiv.org/abs/1010.3349) also studies classes which may enter the locally trivial group only after extension.
* [Biswas–Creutz, Theorem 1.1 and discussion, pp. 1–2](https://arxiv.org/pdf/2612.19829#page=1) treat prescribed finite subgroups over global function fields. The base-field and monodromy conditions here are separate.
* [Matsuno, Theorem A](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2009/0016/0003/MRL-2009-0016-0003-a006.pdf#page=2) gives an unbounded prime rank result over a fixed cyclic number field of that prime degree. [Marked cubic twists](https://hexagonmath.org/2612.00633v2) addresses full three-primary groups in a specific elliptic family.
* The author's [companion preprint](https://github.com/IulianRobert94/generic-jacobians/commit/c09e12344fdd3a78274404f7c9bfad1147a7ff1f) has a distinct proof for two paired classes via curves without rational points. It was publicly archived [earlier on 26 December 2026](https://archive.softwareheritage.org/swh:1:snp:39a69e687662862b7e4bf01178918121e621e244/).

Searches in public mathematical preprints, web results, the arXiv literature and indexed GitHub pages included *prescribed finite abelian groups*, *direct summand*, *full adelic image*, *generic Mumford–Tate*, *arbitrary finite subgroups*, *Cassels–Tate pairings* and author names. I found no prior proof of the simultaneous full-image, prescribed-summand conclusions in the sources checked. This cannot exclude other terminology, very recent preprints or unpublished work.

These checks include searches under *capitulation*, *kernel of restriction*, *simultaneous splitting*, *potential Sha*, *generic Jacobians*, *GSp*, *quadratic twists* and *cyclic extensions*, with both spellings of Tate–Shafarevich.

## Consistency checks

Let $G=\operatorname{Gal}(E/\mathbf Q)$. Inflation–restriction embeds the capitulation kernel into $H^1(G,J(E))$. With full adelic image $J(E)$ is torsion-free, as the closed commutator subgroup contains every symplectic factor, and $E$ is abelian. For $d=p$ prime this puts a quantitative constraint on the rank gain. The subgroup $M=\ker(\operatorname{N}:J(E)\to J(E))$ has rational dimension $a(p-1)$ and the characteristic polynomial of a generator on it is $\Phi_p^a$. Hence $|M/(\sigma-1)M|=p^a$, and $H^1(G,J(E))$ is a quotient. Rank gain at least $2r(p-1)$ is necessary. The pencil gives at least $(2r+2)(p-1)$ from the marked sections alone.

Functoriality of Cassels–Tate gives $\langle\mathrm{res}\ x,\mathrm{res}\ y\rangle=d\langle x,y\rangle$, which imposes no extra vanishing on a $d$-torsion summand. In particular a blanket isotropy assertion for restriction kernels would conflict with the quadratic example above. Each displayed generator has exact order $d$. Corestriction therefore makes the degree of any finite splitting field a multiple of $d$, so the common degree in the manuscript is minimal even separately.

For two different cyclic factors the mixed cochain has integral exponent when the product of their degrees divides the projection degree. For distinct prime-power orders we instead use triangularity on torsion. This avoids inferring any orthogonality that was not computed.

The manuscript uses [Cohen–Serre in Zywina's Theorem 1.2, p. 2](https://pi.math.cornell.edu/~zywina/papers/Quantitative-HIT.pdf#page=2) over $\mathbf Q$ after restriction of scalars. Applying the same estimate over $E$ directly would give an inadequate bound for rational integral parameters.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/jacobians-with-large-sha/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/jacobians-with-large-sha/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
