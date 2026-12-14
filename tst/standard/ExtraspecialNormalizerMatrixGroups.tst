gap> START_TEST("ExtraspecialNormalizerMatrixGroups.tst");
gap> oldOrbInfoLevel:=InfoLevel(InfoOrb);;
gap> SetInfoLevel(InfoOrb, 0); # silence `Giving up, Schreier tree is not shallow.` warnings

#
gap> TestExtraspecialNormalizerInSL := function(r, m, q)
>   local G;
>   G := ExtraspecialNormalizerInSL(r, m, q);
>   CheckIsSubsetSL(r ^ m, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("L", r ^ m, q, "general", G,
>                              ExtraspecialNormalizerInSL(r, m, q, "general"));
> end;;
gap> TestExtraspecialNormalizerInSL(5, 1, 11);
gap> TestExtraspecialNormalizerInSL(3, 1, 7);
gap> TestExtraspecialNormalizerInSL(3, 2, 13);
gap> TestExtraspecialNormalizerInSL(2, 3, 5);
gap> TestExtraspecialNormalizerInSL(2, 2, 5);
gap> TestExtraspecialNormalizerInSL(2, 2, 9);
gap> TestExtraspecialNormalizerInSL(2, 1, 9);
gap> TestExtraspecialNormalizerInSL(2, 1, 5);
gap> TestExtraspecialNormalizerInSL(2, 1, 7);

#
gap> TestExtraspecialNormalizerInSU := function(r, m, q)
>   local G;
>   G := ExtraspecialNormalizerInSU(r, m, q);
>   CheckIsSubsetSU(r ^ m, q, G);
>   CheckSize(G);
> end;;
gap> TestExtraspecialNormalizerInSU(5, 1, 4);
gap> TestExtraspecialNormalizerInSU(2, 3, 3);
gap> TestExtraspecialNormalizerInSU(2, 3, 7);
gap> TestExtraspecialNormalizerInSU(2, 2, 3);
gap> TestExtraspecialNormalizerInSU(2, 2, 7);
gap> TestExtraspecialNormalizerInSU(3, 2, 5);
gap> TestExtraspecialNormalizerInSU(3, 1, 8);
gap> TestExtraspecialNormalizerInSU(3, 1, 5);
gap> TestExtraspecialNormalizerInSU(13, 1, 25);

#
gap> TestExtraspecialNormalizerInSp := function(m, q)
>   local G;
>   G := ExtraspecialNormalizerInSp(m, q);
>   CheckIsSubsetSp(2 ^ m, q, G);
>   CheckSize(G);
> end;;
gap> TestExtraspecialNormalizerInSp(2, 3);
gap> TestExtraspecialNormalizerInSp(2, 5);
gap> TestExtraspecialNormalizerInSp(2, 7);
gap> TestExtraspecialNormalizerInSp(3, 3);
gap> TestExtraspecialNormalizerInSp(3, 5);
gap> TestExtraspecialNormalizerInSp(3, 7);

#
gap> TestOddExtraspecialGroup := function(r, m, q)
>   local gens, G;
>   gens := OddExtraspecialGroup(r, m, q);
>   G := Group(Concatenation(gens.listOfXi, gens.listOfYi));
>   RECOG.TestGroup(G, false, r ^ (2 * m + 1));
> end;;
gap> TestOddExtraspecialGroup(5, 1, 11);
gap> TestOddExtraspecialGroup(3, 1, 7);
gap> TestOddExtraspecialGroup(3, 2, 13);

#
gap> TestOddExtraspecialNormalizerInGL := function(r, m, q)
>   local gensNormalizer, gensExtraspecial, extraspecialGroup, normalizer;
>   gensNormalizer := OddExtraspecialNormalizerInGL(r, m, q);
>   gensExtraspecial := OddExtraspecialGroup(r, m, q);
>   extraspecialGroup := Group(Concatenation(gensExtraspecial.listOfXi,
>                                            gensExtraspecial.listOfYi));
>   normalizer := Group(Concatenation(gensNormalizer.listOfXi,
>                                     gensNormalizer.listOfYi,
>                                     gensNormalizer.listOfUi,
>                                     gensNormalizer.listOfVi,
>                                     gensNormalizer.listOfWi,
>                                     [gensNormalizer.generatingScalar]));
>   Assert(0, ForAll(GeneratorsOfGroup(normalizer), g -> extraspecialGroup ^ g = extraspecialGroup));
> end;;
gap> TestOddExtraspecialNormalizerInGL(5, 1, 11);
gap> TestOddExtraspecialNormalizerInGL(3, 1, 7);
gap> TestOddExtraspecialNormalizerInGL(3, 2, 13);

#
gap> TestSymplecticTypeNormalizerInGL := function(m, q)
>   local r, gensNormalizer, gensExtraspecial, extraspecialGroup,
>   normalizer, zeta, F;
>   r := 2;
>   F := GF(q);
>   zeta := PrimitiveRoot(F);
>   gensNormalizer := SymplecticTypeNormalizerInGL(m, q);
>   gensExtraspecial := OddExtraspecialGroup(r, m, q);
>   extraspecialGroup := Group(Concatenation(gensExtraspecial.listOfXi,
>                                            gensExtraspecial.listOfYi,
>                                            [zeta ^ ((q - 1) / 4) * IdentityMat(r ^ m, F)]));
>   normalizer := Group(Concatenation(gensNormalizer.listOfXi,
>                                     gensNormalizer.listOfYi,
>                                     gensNormalizer.listOfUi,
>                                     gensNormalizer.listOfVi,
>                                     gensNormalizer.listOfWi,
>                                     [gensNormalizer.generatingScalar]));
>   Assert(0, ForAll(GeneratorsOfGroup(normalizer), g -> extraspecialGroup ^ g = extraspecialGroup));
> end;;
gap> TestSymplecticTypeNormalizerInGL(3, 5);
gap> TestSymplecticTypeNormalizerInGL(2, 5);
gap> TestSymplecticTypeNormalizerInGL(2, 9);

#
gap> TestExtraspecial2MinusTypeNormalizerInGL := function(m, q)
>   local r, gensNormalizer, extraspecialGroup, normalizer, zeta, F;
>   r := 2;
>   F := GF(q);
>   zeta := PrimitiveRoot(F);
>   gensNormalizer := Extraspecial2MinusTypeNormalizerInGL(m, q);
>   extraspecialGroup := Group(Concatenation(gensNormalizer.listOfXi,
>                                            gensNormalizer.listOfYi));
>   normalizer := Group(Concatenation(gensNormalizer.listOfXi,
>                                     gensNormalizer.listOfYi,
>                                     gensNormalizer.listOfUi,
>                                     gensNormalizer.listOfVi,
>                                     gensNormalizer.listOfWi,
>                                     [gensNormalizer.generatingScalar]));
>   Assert(0, ForAll(GeneratorsOfGroup(normalizer), g -> extraspecialGroup ^ g = extraspecialGroup));
> end;;
gap> TestExtraspecial2MinusTypeNormalizerInGL(1, 9);
gap> TestExtraspecial2MinusTypeNormalizerInGL(1, 5);
gap> TestExtraspecial2MinusTypeNormalizerInGL(1, 7);
gap> TestExtraspecial2MinusTypeNormalizerInGL(2, 5);

#
gap> TestExtraspecialNormalizerInOmega := function(m, q)
>   local G;
>   G := ExtraspecialNormalizerInOmega(m, q);
>   CheckIsSubsetOmega(1, 2 ^ m, q, G);
>   CheckSize(G);
> end;;
gap> TestExtraspecialNormalizerInOmega(3, 3);
gap> TestExtraspecialNormalizerInOmega(3, 5);
gap> TestExtraspecialNormalizerInOmega(3, 7);
gap> TestExtraspecialNormalizerInOmega(4, 3);
gap> TestExtraspecialNormalizerInOmega(4, 5);

# Test error handling
gap> ExtraspecialNormalizerInOmega(2, 5);
Error, 2 ^ <m> must be at least 8 in the orthogonal case
gap> ExtraspecialNormalizerInOmega(3, 4);
Error, <r> must be prime and a divisor of <q> - 1
gap> ExtraspecialNormalizerInSU(2, 1, 3);
Error, <r> ^ <m> must be at least 3 in the unitary case
gap> ExtraspecialNormalizerInSU(3, 1, 3);
Error, <q> + 1 must be divisible by <r> (or 4 if <r> = 2) in the unitary case

# Overgroup options of the orthogonal constructions, on small cases, since
# CheckNormalises tests membership
gap> CheckOmegaOvergroups := function(type, n, q, construction, arguments)
>   local G, option;
>   G := CallFuncList(construction, arguments);
>   for option in CM_OvergroupOptions do
>     CheckOvergroupConstruction(type, n, q, option, G,
>                                CallFuncList(construction, Concatenation(arguments, [option])));
>   od;
> end;;
gap> CheckOmegaOvergroups("O+", 8, 3, ExtraspecialNormalizerInOmega, [3, 3]);
gap> CheckOmegaOvergroups("O+", 8, 7, ExtraspecialNormalizerInOmega, [3, 7]);

#
gap> SetInfoLevel(InfoOrb, oldOrbInfoLevel);
gap> STOP_TEST("ExtraspecialNormalizerMatrixGroups.tst", 0);
