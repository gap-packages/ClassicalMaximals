gap> START_TEST("SemilinearMatrixGroups.tst");

#
gap> TestGammaLMeetSL := function(n, q, s)
>   local G;
>   G := GammaLMeetSL(n, q, s);
>   CheckIsSubsetSL(n, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("L", n, q, "general", G,
>                              GammaLMeetSL(n, q, s, "general"));
> end;;
gap> TestGammaLMeetSL(4, 3, 2);
gap> TestGammaLMeetSL(2, 2, 2);
gap> TestGammaLMeetSL(6, 5, 3);
gap> TestGammaLMeetSL(3, 4, 3);

#
gap> TestGammaLMeetSU := function(n, q, s)
>   local G;
>   G := GammaLMeetSU(n, q, s);
>   CheckIsSubsetSU(n, q, G);
>   CheckSize(G);
> end;;
gap> TestGammaLMeetSU(3, 5, 3);
gap> TestGammaLMeetSU(6, 3, 3);
gap> TestGammaLMeetSU(3, 7, 3);

# Without a cheap Conway polynomial for GF(q ^ s), recog cannot find the
# order either; these groups are cyclic extended by a Frobenius of order s.
gap> G := GammaLMeetSL(11, 169, 11);;
gap> CheckIsSubsetSL(11, 169, G);
gap> Size(G) = 11 * Maximum(List(GeneratorsOfGroup(G), Order));
true
gap> G := GammaLMeetSU(7, 121, 7);;
gap> CheckIsSubsetSU(7, 121, G);
gap> Size(G) = 7 * Maximum(List(GeneratorsOfGroup(G), Order));
true

#
gap> TestSymplecticSemilinearSp := function(n, q, s)
>   local G;
>   G := SymplecticSemilinearSp(n, q, s);
>   CheckIsSubsetSp(n, q, G);
>   CheckSize(G);
> end;;
gap> TestSymplecticSemilinearSp(4, 7, 2);
gap> TestSymplecticSemilinearSp(6, 5, 3);
gap> TestSymplecticSemilinearSp(8, 4, 2);

#
gap> TestUnitarySemilinearSp := function(n, q)
>   local G;
>   G := UnitarySemilinearSp(n, q);
>   CheckIsSubsetSp(n, q, G);
>   CheckSize(G);
> end;;
gap> TestUnitarySemilinearSp(4, 7);
gap> TestUnitarySemilinearSp(8, 5);
gap> TestUnitarySemilinearSp(6, 5);

#
gap> TestMatricesInducingGaloisGroupOfGFQToSOverGFQ := function(q, s)
>   local gens;
>   gens := MatricesInducingGaloisGroupOfGFQToSOverGFQ(s, q);
>   Assert(0, Order(gens.A) = (q ^ s - 1));
>   Assert(0, Order(gens.B) = s);
> end;;
gap> TestMatricesInducingGaloisGroupOfGFQToSOverGFQ(3, 2);
gap> TestMatricesInducingGaloisGroupOfGFQToSOverGFQ(2, 2);
gap> TestMatricesInducingGaloisGroupOfGFQToSOverGFQ(5, 3);
gap> TestMatricesInducingGaloisGroupOfGFQToSOverGFQ(4, 3);
gap> TestMatricesInducingGaloisGroupOfGFQToSOverGFQ(169, 11);

#
gap> TestGammaLMeetOmega := function(epsilon, d, q, s)
>   local G;
>   G := GammaLMeetOmega(epsilon, d, q, s);
>   CheckIsSubsetOmega(epsilon, d, q, G);
>   CheckSize(G);
> end;;
gap> TestGammaLMeetOmega(0, 9, 7, 3);
gap> TestGammaLMeetOmega(0, 15, 3, 3);
gap> TestGammaLMeetOmega(0, 15, 3, 5);
gap> TestGammaLMeetOmega(1, 12, 3, 3);
gap> TestGammaLMeetOmega(1, 12, 5, 3);
gap> TestGammaLMeetOmega(1, 20, 3, 5);
gap> TestGammaLMeetOmega(-1, 12, 3, 3);
gap> TestGammaLMeetOmega(-1, 12, 5, 3);

#
gap> TestUnitarySemilinearOmega := function(d, q)
>   local G;
>   G := UnitarySemilinearOmega(d, q);
>   CheckIsSubsetOmega((-1) ^ (d / 2), d, q, G);
>   CheckSize(G);
> end;;
gap> TestUnitarySemilinearOmega(4, 5);
gap> TestUnitarySemilinearOmega(4, 4);
gap> TestUnitarySemilinearOmega(4, 7);
gap> TestUnitarySemilinearOmega(6, 3);
gap> TestUnitarySemilinearOmega(6, 4);
gap> TestUnitarySemilinearOmega(6, 5);
gap> TestUnitarySemilinearOmega(6, 8);

#
gap> TestOrthogonalSemilinearOmega := function(epsilon, epsilon1, d, q)
>   local G;
>   G := OrthogonalSemilinearOmega(epsilon, epsilon1, d, q);
>   CheckIsSubsetOmega(epsilon, d, q, G);
>   CheckSize(G);
> end;;
gap> TestOrthogonalSemilinearOmega(1, 0, 6, 3);
gap> TestOrthogonalSemilinearOmega(-1, 0, 6, 3);
gap> TestOrthogonalSemilinearOmega(1, 0, 6, 5);
gap> TestOrthogonalSemilinearOmega(-1, 0, 6, 5);
gap> TestOrthogonalSemilinearOmega(1, 1, 8, 7);
gap> TestOrthogonalSemilinearOmega(-1, -1, 8, 7);
gap> TestOrthogonalSemilinearOmega(1, 1, 8, 5);
gap> TestOrthogonalSemilinearOmega(-1, -1, 8, 5);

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
gap> CheckOmegaOvergroups("O+", 12, 3, GammaLMeetOmega, [1, 12, 3, 3]);
gap> CheckOmegaOvergroups("O-", 12, 2, GammaLMeetOmega, [-1, 12, 2, 3]);
gap> CheckOmegaOvergroups("O+", 8, 3, UnitarySemilinearOmega, [8, 3]);
gap> CheckOmegaOvergroups("O-", 6, 5, UnitarySemilinearOmega, [6, 5]);
gap> CheckOmegaOvergroups("O-", 6, 4, UnitarySemilinearOmega, [6, 4]);
gap> CheckOmegaOvergroups("O+", 8, 3, OrthogonalSemilinearOmega, [1, 1, 8, 3]);
gap> CheckOmegaOvergroups("O-", 8, 3, OrthogonalSemilinearOmega, [-1, -1, 8, 3]);
gap> CheckOmegaOvergroups("O-", 4, 5, OrthogonalSemilinearOmega, [-1, -1, 4, 5]);
gap> CheckOmegaOvergroups("O-", 8, 2, OrthogonalSemilinearOmega, [-1, -1, 8, 2]);
gap> CheckOmegaOvergroups("O+", 6, 5, OrthogonalSemilinearOmega, [1, 0, 6, 5]);
gap> CheckOmegaOvergroups("O-", 6, 3, OrthogonalSemilinearOmega, [-1, 0, 6, 3]);

# Novelties of Omega+(8, q) under triality
gap> TestOmegaPlus8Novelty := function(construction, q)
>   local G;
>   G := construction(q);
>   CheckIsSubsetOmega(1, 8, q, G);
>   CheckSize(G);
>   CheckOmegaOvergroups("O+", 8, q, construction, [q]);
> end;;
gap> TestOmegaPlus8Novelty(OmegaPlus8StabilizerOfMinusLineAndGU3, 2);
gap> TestOmegaPlus8Novelty(OmegaPlus8StabilizerOfMinusLineAndGU3, 3);
gap> TestOmegaPlus8Novelty(OmegaPlus8ImprimitiveSemilinear, 2);
gap> TestOmegaPlus8Novelty(OmegaPlus8ImprimitiveSemilinear, 3);

#
gap> STOP_TEST("SemilinearMatrixGroups.tst", 0);
