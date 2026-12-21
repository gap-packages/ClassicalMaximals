gap> START_TEST("C9MaximalSubgroups.tst");
gap> oldOrbInfoLevel:=InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0); # silence `Giving up, Schreier tree is not shallow.` warnings

#
gap> TestC9SubgroupsSpecialLinearGroupGeneric := function(n, q, opts...)
>     local general, result, G;
>     if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
>     general := IsBound(opts.general) and opts.general;  # default to false
>     result := C9SubgroupsSpecialLinearGroupGeneric(n, q, opts);
>     for G in result do
>         CheckIsSubsetSL(n, q, G);
>         if not general then
>             CheckSize(G);
>         fi;
>     od;
> end;;
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric := function(n, q, opts...)
>     local general, normaliser, result, G;
>     if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
>     general := IsBound(opts.general) and opts.general;  # default to false
>     normaliser := IsBound(opts.normaliser) and opts.normaliser;  # default to false
>     result := C9SubgroupsSpecialUnitaryGroupGeneric(n, q, opts);
>     for G in result do
>         if not normaliser then
>             CheckIsSubsetSU(n, q, G);
>         else
>             CheckIsSubsetSL(n, q, G);
>         fi;
>         if not general and not normaliser then
>             CheckSize(G);
>         fi;
>     od;
> end;;
gap> TestC9SubgroupsSymplecticGroupGeneric := function(n, q, opts...)
>     local normaliser, result, G;
>     if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
>     normaliser := IsBound(opts.normaliser) and opts.normaliser;  # default to false
>     result := C9SubgroupsSymplecticGroupGeneric(n, q, opts);
>     for G in result do
>         if not normaliser then
>             CheckIsSubsetSp(n, q, G);
>         else
>             CheckIsSubsetSL(n, q, G);
>         fi;
>         if not normaliser then
>             CheckSize(G);
>         fi;
>     od;
> end;;
gap> TestC9SubgroupsOrthogonalGroupGeneric := function(epsilon, n, q, opts...)
>     local special, general, normaliser, result, G;
>     if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
>     special := IsBound(opts.special) and opts.special;  # default to false
>     general := IsBound(opts.general) and opts.general;  # default to false
>     normaliser := IsBound(opts.normaliser) and opts.normaliser;  # default to false
>     result := C9SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts);
>     for G in result do
>         if not normaliser then
>             CheckIsSubsetOmega(epsilon, n, q, G);
>         else
>             CheckIsSubsetSL(n, q ,G);
>         fi;
>         if not special and not general and not normaliser then
>             CheckSize(G);
>         fi;
>     od;
> end;;
gap> TestC9SubgroupsSpecialLinearGroupGeneric(2,4, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(2,11, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(2,7^2, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(2,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(3,11, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(3,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(3,19, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(3,7^2, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(4,11, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(4,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(4,7, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(4,7, rec(novelties:=true));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(4,7, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(4,13, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(4,2, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(5,3, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(5,5, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(5,31, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(5,7, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(5,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(5,3, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,13, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,13^2, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,5, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,3, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,7, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,19, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(6,13^2, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(7,5, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(7,5, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(7,29, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(8,29, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(8,3^2, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(8,17^2, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(8,41, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(8,241, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(8,5, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(9,5, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(9,5, rec(all:=false));
gap> List(C9SubgroupsSpecialLinearGroupGeneric(9,7, rec(all:=false)), Size);
[ 10260, 7560, 199312841548800 ]
gap> TestC9SubgroupsSpecialLinearGroupGeneric(10,2, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(10,23, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(10,9, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(10,53, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(10,5, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(10,3, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(11,2, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(11,7, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(11,13, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(11,2, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(12,31, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(12,13^2, rec(novelties:=true));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(12,13^2, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(12,13, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(12,31, rec(all:=false));
gap> TestC9SubgroupsSpecialLinearGroupGeneric(12,49, rec(all:=false));

# for type L, normaliser means general: the normaliser in GL
gap> List(C9SubgroupsSpecialLinearGroupGeneric(3, 11, rec(normaliser := true)), Size);
[ 1680 ]
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(3,5, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(3,13, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(3,29, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(3,5, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(4,13, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(4,13, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(4,11, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(4,3, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(4,3^2, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(5,5, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(5,7, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(5,19, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(5,29, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(6,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(6,17, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(6,23, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(6,7, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(6,17, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(6,2, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(6,23, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(7,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(7,7, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(7,83, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(8,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(8,11, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(8,19, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(8,59, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(8,71, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(8,31, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(8,79, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(9,2, rec(novelties:=true, all:=false));
#@if IsBound(CLASSICAL_MAXIMALS_RUN_BROKEN_TESTS)
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(9,107, rec(all:=false));  # Error, Orbit too long, increase opt.OrbitLengthLimit
#@fi
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(9,2, rec(all:=false));
gap> List(C9SubgroupsSpecialUnitaryGroupGeneric(9,17, rec(all:=false)), Size);
[ 291963643424759255040 ]
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(10,19, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(10,4, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(9,8, rec(all:=false));

# 2.M22.2 in SU(10, 19) contains the scalars of order 10
gap> L := Filtered(C9SubgroupsSpecialUnitaryGroupGeneric(10, 19, rec(all := false)),
>                  G -> Size(G) mod 443520 = 0 and Size(G) < 10 ^ 8);;
gap> List(L, Size);
[ 8870400, 8870400 ]
gap> for G in L do CheckSize(G); od;
#@if IsBound(CLASSICAL_MAXIMALS_RUN_BROKEN_TESTS)
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(10,31, rec(all:=false));  # Error, Orbit too long, increase opt.OrbitLengthLimit
#@fi
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(11,5, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(11,43, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(12,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(12,11, rec(all:=false));
gap> TestC9SubgroupsSpecialUnitaryGroupGeneric(12,5, rec(all:=false));
gap> List(C9SubgroupsSpecialUnitaryGroupGeneric(12,5, rec(all:=false)), Size);
[ 36432, 2690072985600 ]
gap> TestC9SubgroupsSymplecticGroupGeneric(4,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(4,7, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(4,11, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(4,2^3, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,9, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,19, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,7, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,17, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,5^2, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,11, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,3^2, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(6,2^2, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(8,5, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(8,5, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(8,11, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(8,2, rec(all:=false));

# with normaliser: L2(q^3).3 < Sp(8, q) preserves the symplectic form up to
# scalars
gap> oldRecogInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> G := Last(C9SubgroupsSymplecticGroupGeneric(8, 5, rec(normaliser := true)));;
gap> M := StandardForm("S", 8, 5);;
gap> ForAll(GeneratorsOfGroup(G), g -> g * M * TransposedMat(g) in List(GF(5), x -> x * M));
true
gap> Size(RecogniseGroup(G)) = SizeSL(2, 5 ^ 3) * 3 * 4;
true
gap> SetInfoLevel(InfoRecog, oldRecogInfoLevel);
gap> TestC9SubgroupsSymplecticGroupGeneric(10,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(10,7, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(10,5^2, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(10,23, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(12,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(12,3^3, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(12,7, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(12,3, rec(all:=false));
gap> TestC9SubgroupsSymplecticGroupGeneric(12,2, rec(all:=false));

# For q = p ^ 3, 2.L2(13) < Sp(12, q) extends to 2.L2(13).2 if and only if
# q mod 28 in [1, 27]; then CSp(12, q) fuses two classes, as its normaliser
# there is the product with the scalars. For q = 5 ^ 3, the last group is
# 2.S4(q), which recog fails to recognise.
gap> L := C9SubgroupsSymplecticGroupGeneric(12, 5^3);;
gap> List(L, Size) = [2184, 2184, 2184, SizeSp(4, 5^3)];
true
gap> for G in L{[1 .. 3]} do
>      CheckIsSubsetSp(12, 5^3, G);
>      CheckSize(G);
>    od;
gap> List(C9SubgroupsSymplecticGroupGeneric(12, 3^3), Size);
[ 4368, 4368, 4368, 4368, 4368, 4368 ]
gap> oldRecogInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> G := C9SubgroupsSymplecticGroupGeneric(12, 3^3, rec(normaliser := true))[1];;
gap> Size(RecogniseGroup(G)) = 4368 * 26 / 2;
true
gap> SetInfoLevel(InfoRecog, oldRecogInfoLevel);

# In characteristic 2, L2(11) and L2(13) fix a quadratic form, so they lie
# in O-(12, q) and are not maximal in Sp(12, q).
gap> List(C9SubgroupsSymplecticGroupGeneric(12, 2^2), Size);
[ 4680000 ]
gap> C9SubgroupsSymplecticGroupGeneric(12, 2^3);
[  ]

# 2.S4(q) < Sp(12, q) for p = 5, cf. Table 8.81 in [BHR13]
gap> List(C9SubgroupsSymplecticGroupGeneric(12, 5^2), Size);
[ 95214600000000 ]
gap> TestC9SubgroupsSymplecticGroupGeneric(12, 5^2);
gap> G := C9SubgroupsSymplecticGroupGeneric(12, 5^2, rec(normaliser := true))[1];;
gap> oldRecogInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> Size(RecogniseGroup(G)) = SizeSp(4, 5^2) * 24;
true
gap> SetInfoLevel(InfoRecog, oldRecogInfoLevel);

# with normaliser: 2.A7 < Sp(6, 9) together with the scalars; CSp(6, 9)
# fuses two classes, so the order is 5040 * 8 / 2
gap> oldRecogInfoLevel := InfoLevel(InfoRecog);;
gap> SetInfoLevel(InfoRecog, 0);
gap> G := Last(C9SubgroupsSymplecticGroupGeneric(6, 9, rec(normaliser := true)));;
gap> Size(RecogniseGroup(G)) = 5040 * 8 / 2;
true
gap> SetInfoLevel(InfoRecog, oldRecogInfoLevel);

# Two classes of the novelty 2.L2(7) < Sp(6, 9), each stabilised by delta
# (Table 8.29 of [BHR13]), so their modules are not isomorphic
gap> TestC9SubgroupsSymplecticGroupGeneric(6,9, rec(novelties:=true));
gap> L := C9SubgroupsSymplecticGroupGeneric(6, 9, rec(novelties := true));;
gap> MTX.IsomorphismModules(GModuleByMats([L[1].1, L[1].2], GF(9)),
>                           GModuleByMats([L[2].1, L[2].2], GF(9)));
fail
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,3,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,3,11, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,3,7^2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,4,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,4,7, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,5,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,5,11, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,5,7, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,6,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,13, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,31, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,6,11, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,6,29, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,6,7, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,6,13, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,13, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,19, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,11, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,17, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,29, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,3, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,11);
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,6,29);
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,7,3, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,7,3, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,8,5, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,8,5, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,8,2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,8,3, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,8,2^2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,8,13, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,8,11);
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,9,13, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,9,13, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,9,3^2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,9,11, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,10,13, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,10,31, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,10,29, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,10,37, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,10,31, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,10,37, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,10,3, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,11, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,19, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,2, rec(novelties:=true, all:=false));

# L2(11).2 < M12.2 < SO-(10, 2)
gap> List(C9SubgroupsOrthogonalGroupGeneric(-1,10,2, rec(novelties:=true, all:=false)), Size);
[ 95040 ]
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,13, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,19, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,10,7, rec(all:=false));

# L2(11) < 2.M22 < Omega-(10, 7)
gap> List(C9SubgroupsOrthogonalGroupGeneric(-1, 10, 7, rec(all := false)), Size);
[ 39916800, 887040, 276595200 ]
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,11,5, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,11,7, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(0,11,13, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,12,17, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,12,23, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,12,13, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,12,19, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(1,12,29, rec(all:=false));

# L3(3).2 < Omega+(12, p) if p = 1, 11 mod 12 and x^4 - 10x^2 + 13 splits
# mod p, e.g. p = 107; otherwise L3(3) gives a novelty
gap> List(C9SubgroupsOrthogonalGroupGeneric(1, 12, 107, rec(all := false)), Size);
[ 22464, 6227020800 ]
gap> List(C9SubgroupsOrthogonalGroupGeneric(1, 12, 107, rec(novelties := true, all := false)), Size);
[ 190080 ]
gap> TestC9SubgroupsOrthogonalGroupGeneric(1, 12, 107, rec(all := false));
gap> Collected(List(C9SubgroupsOrthogonalGroupGeneric(1, 12, 107), Size));
[ [ 22464, 8 ], [ 6227020800, 4 ] ]
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,7, rec(novelties:=true, all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,41, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,3^2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,2^2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,11^3, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,11, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,2, rec(all:=false));
gap> TestC9SubgroupsOrthogonalGroupGeneric(-1,12,7, rec(all:=false));

#
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> STOP_TEST("C9MaximalSubgroups.tst", 0);
