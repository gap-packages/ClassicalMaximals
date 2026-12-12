gap> START_TEST("ClassicalNormalizerMatrixGroups.tst");
gap> oldOrbInfoLevel:=InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0); # silence `Giving up, Schreier tree is not shallow.` warnings

#
gap> TestSymplecticNormalizerInSL := function(n, q)
>   local G;
>   G := SymplecticNormalizerInSL(n, q);
>   CheckIsSubsetSL(n, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("L", n, q, "general", G,
>                              SymplecticNormalizerInSL(n, q, "general"));
> end;;
gap> TestSymplecticNormalizerInSL(4, 3);
gap> TestSymplecticNormalizerInSL(4, 5);
gap> TestSymplecticNormalizerInSL(6, 4);

#
gap> TestUnitaryNormalizerInSL := function(n, q)
>   local G;
>   G := UnitaryNormalizerInSL(n, q);
>   CheckIsSubsetSL(n, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("L", n, q, "general", G,
>                              UnitaryNormalizerInSL(n, q, "general"));
> end;;
gap> TestUnitaryNormalizerInSL(4, 9);
gap> TestUnitaryNormalizerInSL(3, 9);
gap> TestUnitaryNormalizerInSL(4, 4);

#
gap> TestOrthogonalNormalizerInSL := function(epsilon, n, q)
>   local G;
>   G := OrthogonalNormalizerInSL(epsilon, n, q);
>   CheckIsSubsetSL(n, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("L", n, q, "general", G,
>                              OrthogonalNormalizerInSL(epsilon, n, q, "general"));
> end;;
gap> TestOrthogonalNormalizerInSL(0, 3, 5);
gap> TestOrthogonalNormalizerInSL(-1, 6, 5);
gap> TestOrthogonalNormalizerInSL(1, 6, 5);
gap> TestOrthogonalNormalizerInSL(-1, 4, 3);
gap> TestOrthogonalNormalizerInSL(1, 4, 3);
gap> TestOrthogonalNormalizerInSL(-1, 4, 5);
gap> TestOrthogonalNormalizerInSL(1, 4, 5);
gap> TestOrthogonalNormalizerInSL(-1, 6, 3);

#
gap> TestOrthogonalInSp := function(epsilon, n, q)
>   local G;
>   G := OrthogonalInSp(epsilon, n, q);
>   CheckIsSubsetSp(n, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("S", n, q, "normaliser", G,
>                              OrthogonalInSp(epsilon, n, q, "normaliser"));
> end;;
gap> TestOrthogonalInSp(1, 4, 8);
gap> TestOrthogonalInSp(-1, 6, 2);
gap> TestOrthogonalInSp(-1, 4, 4);
gap> TestOrthogonalInSp(1, 6, 2);

#
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> STOP_TEST("ClassicalNormalizerMatrixGroups.tst", 0);
