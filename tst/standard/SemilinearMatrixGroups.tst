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
>   CheckOvergroupConstruction("S", n, q, "normaliser", G,
>                              SymplecticSemilinearSp(n, q, s, "normaliser"));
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
>   CheckOvergroupConstruction("S", n, q, "normaliser", G,
>                              UnitarySemilinearSp(n, q, "normaliser"));
> end;;
gap> TestUnitarySemilinearSp(4, 7);
gap> TestUnitarySemilinearSp(8, 5);
gap> TestUnitarySemilinearSp(6, 5);

# a novelty under the graph automorphism of Sp(4, 2 ^ e)
gap> TestGammaL1MeetSp4 := function(q)
>   local G;
>   G := GammaL1MeetSp4(q);
>   CheckIsSubsetSp(4, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("S", 4, q, "normaliser", G, GammaL1MeetSp4(q, "normaliser"));
> end;;
gap> TestGammaL1MeetSp4(4);
gap> TestGammaL1MeetSp4(8);
gap> GammaL1MeetSp4(3);
Error, <q> must be even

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

#
gap> STOP_TEST("SemilinearMatrixGroups.tst", 0);
