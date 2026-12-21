gap> START_TEST("TensorInducedMatrixGroups.tst");

#
gap> TestTensorInducedDecompositionStabilizerInSL := function(m, t, q)
>   local G;
>   G := TensorInducedDecompositionStabilizerInSL(m, t, q);
>   CheckIsSubsetSL(m ^ t, q, G);
>   CheckSize(G);
>   CheckOvergroupConstruction("L", m ^ t, q, "general", G,
>                              TensorInducedDecompositionStabilizerInSL(m, t, q, "general"));
> end;;
gap> TestTensorInducedDecompositionStabilizerInSL(3, 2, 5);
gap> TestTensorInducedDecompositionStabilizerInSL(2, 2, 7);
gap> TestTensorInducedDecompositionStabilizerInSL(2, 2, 5);
gap> TestTensorInducedDecompositionStabilizerInSL(3, 3, 3);

#
gap> TestTensorInducedDecompositionStabilizerInSU := function(m, t, q)
>   local G;
>   G := TensorInducedDecompositionStabilizerInSU(m, t, q);
>   CheckIsSubsetSU(m ^ t, q, G);
>   CheckSize(G);
> end;;
gap> TestTensorInducedDecompositionStabilizerInSU(2, 2, 7);
gap> TestTensorInducedDecompositionStabilizerInSU(2, 2, 5);
gap> TestTensorInducedDecompositionStabilizerInSU(3, 2, 3);
gap> TestTensorInducedDecompositionStabilizerInSU(3, 3, 3);
gap> TestTensorInducedDecompositionStabilizerInSU(3, 2, 5);

#
gap> TestTensorInducedDecompositionStabilizerInSp := function(m, t, q)
>   local G;
>   G := TensorInducedDecompositionStabilizerInSp(m, t, q);
>   CheckIsSubsetSp(m ^ t, q, G);
>   CheckSize(G);
> end;;
gap> TestTensorInducedDecompositionStabilizerInSp(2, 3, 7);
gap> TestTensorInducedDecompositionStabilizerInSp(4, 3, 3);
gap> TestTensorInducedDecompositionStabilizerInSp(2, 5, 3);

# Test error handling
gap> TensorInducedDecompositionStabilizerInSp(3, 3, 3);
Error, <m> must be even
gap> TensorInducedDecompositionStabilizerInSp(2, 2, 5);
Error, <t> must be odd
gap> TensorInducedDecompositionStabilizerInSp(2, 3, 4);
Error, <q> must be odd

#
gap> TestSymplecticTensorInducedDecompositionStabilizerInOmega := function(m, t, q)
>   local G;
>   G := SymplecticTensorInducedDecompositionStabilizerInOmega(m, t, q);
>   CheckIsSubsetOmega(1, m ^ t, q, G);
>   CheckSize(G);
> end;;
gap> TestSymplecticTensorInducedDecompositionStabilizerInOmega(2, 2, 5);
gap> TestSymplecticTensorInducedDecompositionStabilizerInOmega(2, 3, 8);
gap> TestSymplecticTensorInducedDecompositionStabilizerInOmega(2, 4, 5);
gap> TestSymplecticTensorInducedDecompositionStabilizerInOmega(4, 2, 3);
gap> TestSymplecticTensorInducedDecompositionStabilizerInOmega(4, 3, 2);
gap> TestSymplecticTensorInducedDecompositionStabilizerInOmega(6, 2, 5);

# Test error handling
gap> SymplecticTensorInducedDecompositionStabilizerInOmega(3, 2, 3);
Error, <m> must be even
gap> SymplecticTensorInducedDecompositionStabilizerInOmega(4, 3, 3);
Error, <q> * <t> must be even
gap> SymplecticTensorInducedDecompositionStabilizerInOmega(4, 1, 2);
Error, <t> must be at least 2
gap> SymplecticTensorInducedDecompositionStabilizerInOmega(2, 2, 2);
Error, (<m>, <q>) = (2, 2) and (<m>, <q>) = (2, 3) are disallowed

#
gap> TestOrthogonalOddTensorInducedDecompositionStabilizerInOmega := function(m, t, q)
>   local G;
>   G := OrthogonalOddTensorInducedDecompositionStabilizerInOmega(m, t, q);
>   CheckIsSubsetOmega(0, m ^ t, q, G);
>   CheckSize(G);
> end;;
gap> TestOrthogonalOddTensorInducedDecompositionStabilizerInOmega(3, 2, 7);
gap> TestOrthogonalOddTensorInducedDecompositionStabilizerInOmega(3, 3, 5);
gap> TestOrthogonalOddTensorInducedDecompositionStabilizerInOmega(3, 4, 5);
gap> TestOrthogonalOddTensorInducedDecompositionStabilizerInOmega(5, 2, 5);
gap> TestOrthogonalOddTensorInducedDecompositionStabilizerInOmega(5, 3, 3);

# Test error handling
gap> OrthogonalOddTensorInducedDecompositionStabilizerInOmega(4, 2, 3);
Error, <m> must be odd
gap> OrthogonalOddTensorInducedDecompositionStabilizerInOmega(3, 2, 2);
Error, <q> must be odd
gap> OrthogonalOddTensorInducedDecompositionStabilizerInOmega(1, 2, 3);
Error, <m> must be at least 3
gap> OrthogonalOddTensorInducedDecompositionStabilizerInOmega(3, 1, 5);
Error, <t> must be at least 2
gap> OrthogonalOddTensorInducedDecompositionStabilizerInOmega(3, 2, 3);
Error, the case (<m>, <q>) = (3, 3) is disallowed

#
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega := function(epsilon, m, t, q)
>   local G;
>   G := OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(epsilon, m, t, q);
>   CheckIsSubsetOmega(1, m ^ t, q, G);
>   CheckSize(G);
> end;;
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, 4, 2, 3);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, 4, 2, 5);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, 4, 3, 3);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, 4, 2, 5);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, 6, 2, 3);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, 6, 2, 5);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, 6, 2, 3);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, 6, 2, 5);
gap> TestOrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, 8, 2, 3);

# Test error handling
gap> OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, 5, 2, 3);
Error, <m> must be even
gap> OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, 6, 2, 2);
Error, <q> must be odd
gap> OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, 4, 2, 3);
Error, <m> must be at least 5 + <epsilon>
gap> OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, 6, 1, 3);
Error, <t> must be at least 2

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
gap> CheckOmegaOvergroups("O+", 16, 3, SymplecticTensorInducedDecompositionStabilizerInOmega, [4, 2, 3]);
gap> CheckOmegaOvergroups("O+", 8, 4, SymplecticTensorInducedDecompositionStabilizerInOmega, [2, 3, 4]);
gap> CheckOmegaOvergroups("O", 9, 5, OrthogonalOddTensorInducedDecompositionStabilizerInOmega, [3, 2, 5]);
gap> CheckOmegaOvergroups("O+", 16, 3, OrthogonalEvenTensorInducedDecompositionStabilizerInOmega, [-1, 4, 2, 3]);

# t = 2 and m mod 4 = 2, where the transposition lies outside SO; the last
# case is too large for CheckNormalises
gap> CheckOmegaOvergroups("O+", 4, 5, SymplecticTensorInducedDecompositionStabilizerInOmega, [2, 2, 5]);
gap> CheckOmegaOvergroups("O+", 4, 4, SymplecticTensorInducedDecompositionStabilizerInOmega, [2, 2, 4]);
gap> G := OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, 6, 2, 3, "special");;
gap> CheckIsSubsetOvergroup("O+", 36, 3, "special", G);
gap> CheckSize(G);

#
gap> STOP_TEST("TensorInducedMatrixGroups.tst", 0);
