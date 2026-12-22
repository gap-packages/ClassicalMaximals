This file describes changes in the ClassicalMaximals package.

## 1.4 (2026-12-24)

  - Remove C9 subgroups that are not maximal: 3.A6.2_3 of SL(9, p)
    and SU(9, p), e.g. in SL(9, 7) and SU(9, 17); 6.A7 of SU(12, 5);
    and L2(11) of Omega-(10, 7) (#224, #229)
  - Add missing C9 subgroups: Sp(4, q) of Sp(12, q) for q = 5^e,
    e > 1, e.g. in Sp(12, 25); L3(3).2 of Omega+(12, p) for some p,
    e.g. p = 107; and three of the six classes 2.L2(13).2 of
    Sp(12, p^3) if p^3 = 1 or 27 mod 28, e.g. in Sp(12, 27) (#222,
    #223, #225)
  - Fix the C2 subgroups of SU(n, 2) for even n >= 8: the non-maximal
    GU(2, 2) wr S(n/2) was listed in place of GU(n/2, 2) wr S(2), e.g.
    a subgroup of order 839808 instead of 4031078400 in SU(8, 2)
    (#214)
  - With `all := false`, no longer return the non-maximal C2 subgroup
    of type O(1, q) wr S(8) of Omega+(8, q) for primes q = 3 or 5
    mod 8; with `all := true` it was already omitted (#236)
  - Fix the stored orders of three C9 subgroups: (3.)L3(q^2).2 in
    SU(9, q) was too small by a factor 3 if q = 8 mod 9, e.g. in
    SU(9, 8); 2.M22 in SU(10, q) by a factor 5 if 5 divides q + 1,
    e.g. in SU(10, 19); and 2.L2(13) in Sp(12, p^3) was too large by
    a factor 2 unless p^3 = 1 or 27 mod 28, e.g. in Sp(12, 125)
    (#214, #225)
  - The options `novelties`, `special`, `general` and `normaliser`
    are implemented only for class C9; using them with other classes
    is now an error, instead of returning the ordinary maximal
    subgroups (#215)
  - Fix the option `novelties` for class C9: L2(11) of Omega-(10, 2)
    is not a novelty, nor is L3(3) of Omega+(12, p) if L3(3).2 is
    maximal; and for Sp(6, 9), one class of 2.L2(7) was listed twice
    and the other not at all (#223, #226, #231)
  - Fix the option `normaliser` for class C9: for SL(n, q), the stored
    orders were those of the subgroups of SL(n, q), e.g. 168 instead
    of 1680 for L2(7) in SL(3, 11); 2.A7 in Sp(6, 9) lacked the
    scalars; and L2(q^3).3 in Sp(8, q) did not preserve the standard
    form up to scalars, e.g. for q = 5 (#226, #227)
  - The manual lists an erratum for Proposition 4.9.37 and Table 8.81
    of [BHR13] (#228)

## 1.3 (2026-12-10)

  - Require GAP 4.16, as `recog` does (#209)
  - The constructions of orthogonal subgroups no longer assume a
    particular invariant form of `Omega(e, n, q)` and work with
    whichever form GAP stores in it (#208)

## 1.2 (2026-11-27)

  - Classes C1-C8 now work in all dimensions, following the tables
    in [KL90]; previously, some cases were only handled up to
    dimension 12 (#176)
  - Fix missing and duplicate classes of Omega+(n, q) and
    Omega-(n, q): for even i < n/2, Omega-(n, q) lacked the C1
    stabilisers of nondegenerate i-spaces of minus type, e.g. the
    class of order 120960 in Omega-(8, 2); and where a type splits
    into several Omega-classes, some were listed twice and others
    not at all, e.g. for Omega+(6, 3) and for the C7 subgroups
    O-(4, q) wr S(2) of Omega+(16, q), q odd (#181, #187, #197)
  - Drop the non-maximal C9 subgroups L2(11) of Sp(12, 4) and L2(13)
    of Sp(12, 8), which lie in O-(12, q):
    `ClassicalMaximalsGeneric("S", 12, 4)` returned 19 classes
    instead of 17 (#180)
  - Some maximal subgroups of SU(n, q) had generators outside
    SU(n, q): the C1 stabilisers of totally isotropic subspaces for
    odd n and some even q (order 258048 instead of 32256 in
    SU(3, 8)), and the C5 subgroups of type GU(n, q0), which were
    SL(n, q0), e.g. in SU(3, 8) (#182, #183)
  - Some maximal subgroups of Omega+(n, q) and Omega-(n, q) had
    generators outside GAP's standard group: the C5 subgroups of
    type O-(n, q0), e.g. in Omega+(8, 9), and some C9 subgroups of
    Omega-(n, q), e.g. in Omega-(6, 11) (#184, #189)
  - Fix two subgroups of SU(n, q) whose generators and stored order
    disagreed: the C5 subgroups of type Sp(n, q) generated a
    subgroup of index 2 for some n and q = 3 mod 4, e.g. in
    SU(8, 3); and the stored order of the C9 subgroup SU(5, q) of
    SU(10, q) was 5 times too large if 5 divides q + 1, e.g. in
    SU(10, 4) (#198, #199)
  - Some results stored no invariant form: on GAP 4.15, classes
    obtained by conjugating another class, e.g. some C9 subgroups of
    Sp(4, 11); on GAP 4.16, the C5 subgroups of SU(n, q) of
    orthogonal and symplectic type (#201)
  - Fix errors in `ClassicalMaximalsGeneric` for some (type, n, q):
    `ClassicalMaximalsGeneric("L", 11, 169)` stopped with "Conway
    Polynomial ... will need to be computed and might be slow", and
    `ClassicalMaximalsGeneric("U", 4, 128)` with "List Element:
    <list>[1] must have an assigned value" (#179, #186)
  - The manual lists the misprints in [HR05] and [HR10] that the
    constructions work around (#200)
  - The tests now need the `ctbllib` package (#195)

## 1.1 (2026-05-26)

  - Add `recog` as a dependency
  - Avoid some accidental "hidden" dependencies on other packages
  - change `TestFile` in `PackageInfo.g` to use "quick" tests so
    we don't hit time limits in the package

## 1.0 (2026-05-17)

  - initial release
