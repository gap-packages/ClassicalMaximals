gap> START_TEST("ClassicalMaximals.tst");

# Test error handling
gap> ClassicalMaximalsGeneric("L", 2, 4, [1], rec( classes := [1] ));
Error, only one optional argument allowed: must be a list or record
gap> ClassicalMaximalsGeneric("L", 2, 4, [0]);
Error, <classes> must be a subset of [1..9]
gap> ClassicalMaximalsGeneric("", 2, 4);
Error, Type must be in ['L', 'U', 'S', 'O-', 'O', 'O+']
gap> MaximalSubgroupClassRepsSpecialLinearGroup(2, 4, [1], rec( classes := [1] ));
Error, only one optional argument allowed: must be a list or record
gap> MaximalSubgroupClassRepsSpecialLinearGroup(2, 4, [0]);
Error, <classes> must be a subset of [1..9]
gap> MaximalSubgroupClassRepsSpecialLinearGroup(2, 2);
Error, SL(2, 2) and SL(2, 3) are soluble
gap> MaximalSubgroupClassRepsSpecialUnitaryGroup(3, 4, [1], rec( classes := [1] ));
Error, only one optional argument allowed: must be a list or record
gap> MaximalSubgroupClassRepsSpecialUnitaryGroup(3, 4, [0]);
Error, <classes> must be a subset of [1..9]
gap> MaximalSubgroupClassRepsSpecialUnitaryGroup(2, 3);
Error, <n> must be at least 3 in case 'U' since SU(2, q) and SL(2, q) are isom\
orphic
gap> MaximalSubgroupClassRepsSpecialUnitaryGroup(3, 2);
Error, PSU(3, 2) is soluble
gap> MaximalSubgroupClassRepsSymplecticGroup(4, 4, [1], rec( classes := [1] ));
Error, only one optional argument allowed: must be a list or record
gap> MaximalSubgroupClassRepsSymplecticGroup(4, 4, [0]);
Error, <classes> must be a subset of [1..9]
gap> MaximalSubgroupClassRepsSymplecticGroup(2, 3);
Error, <n> must be at least 4 in case 'S' since Sp(2, q) and SL(2, q) are isom\
orphic
gap> MaximalSubgroupClassRepsSymplecticGroup(4, 2);
Error, Sp(4, 2) is not quasisimple
gap> MaximalSubgroupClassRepsOrthogonalGroup(0, 3, 5, [1], rec( classes := [1] ));
Error, only one optional argument allowed: must be a list or record
gap> MaximalSubgroupClassRepsOrthogonalGroup(0, 3, 5, [0]);
Error, <classes> must be a subset of [1..9]
gap> MaximalSubgroupClassRepsOrthogonalGroup(1, 2, 3);
Error, <n> must be at least 3 in cases 'O', 'O+' or 'O-'
gap> MaximalSubgroupClassRepsOrthogonalGroup(0, 4, 3);
Error, Degree must be odd for type 'O'
gap> MaximalSubgroupClassRepsOrthogonalGroup(1, 3, 5);
Error, Degree must be even for types 'O+' or 'O-'
gap> MaximalSubgroupClassRepsOrthogonalGroup(0, 3, 2);
Error, O(3,2) and O(3,3) are soluble
gap> MaximalSubgroupClassRepsOrthogonalGroup(1, 4, 3);
Error, O^+(4,q) is not quasisimple

# Options implemented only for some classes
gap> implemented := rec(novelties := [9], special := [1..9], general := [9],
>                       normaliser := [9]);;
gap> CM_CheckImplementedOptions(rec(classes := [1..9], novelties := true), implemented);
Error, option <novelties> is implemented only for classes [ 9 ]
gap> CM_CheckImplementedOptions(rec(classes := [1, 9], general := true), implemented);
Error, option <general> is implemented only for classes [ 9 ]
gap> CM_CheckImplementedOptions(rec(classes := [1, 9], special := true), implemented);
gap> CM_CheckImplementedOptions(rec(classes := [9], normaliser := true), implemented);
gap> List(ClassicalMaximalsGeneric("L", 4, 11, rec(classes := [9], novelties := true)), Size);
[ 336, 336 ]
gap> List(ClassicalMaximalsGeneric("L", 4, 7, rec(novelties := true)), Size);  # as Magma
[ 203297472, 33784128 ]
gap> List(ClassicalMaximalsGeneric("L", 4, 3, rec(novelties := true)), Size);  # as Magma
[ 23328, 11232, 2304 ]
gap> List(ClassicalMaximalsGeneric("L", 4, 5, rec(novelties := true)), Size);  # as Magma
[ 6000000, 1488000, 1536 ]
gap> List(ClassicalMaximalsGeneric("L", 2, 11, rec(novelties := true)), Size);  # as Magma
[ 20, 24 ]
gap> NrCheckedOvergroupMaximals("L", 4, 3, rec(novelties := true, general := true), true);
3
gap> NrCheckedOvergroupMaximals("L", 4, 5, rec(novelties := true, general := true), true);
3
gap> NrCheckedOvergroupMaximals("L", 2, 11, rec(novelties := true, general := true), true);
2
gap> List(ClassicalMaximalsGeneric("L", 2, 7, rec(novelties := true)), Size);  # D12, D16 < PGL(2, 7)
[ 12, 16 ]
gap> List(ClassicalMaximalsGeneric("L", 3, 4, rec(novelties := true)), Size);
[ 576, 180, 63 ]
gap> Length(ClassicalMaximalsGeneric("L", 3, 4, rec(novelties := false)));
9
gap> List(ClassicalMaximalsGeneric("S", 4, 5, rec(general := true)), Size)
>    = List(ClassicalMaximalsGeneric("S", 4, 5), Size);  # no effect for Sp
true

#
gap> NrCheckedMaximals("L", 2, 4);
3
gap> NrCheckedMaximals("L", 2, 5);
3
gap> NrCheckedMaximals("L", 2, 7);
3
gap> NrCheckedMaximals("L", 2, 8);
3
gap> NrCheckedMaximals("L", 2, 9);
5
gap> NrCheckedMaximals("L", 2, 11);
4
gap> NrCheckedMaximals("L", 2, 13);
4
gap> NrCheckedMaximals("L", 2, 16);
4
gap> NrCheckedMaximals("L", 2, 17);
5
gap> NrCheckedMaximals("L", 2, 19);
5
gap> NrCheckedMaximals("L", 3, 2);
3
gap> NrCheckedMaximals("L", 3, 3);
4
gap> NrCheckedMaximals("L", 3, 4);
9
gap> NrCheckedMaximals("L", 3, 5);
5
gap> NrCheckedMaximals("L", 3, 7);
8
gap> NrCheckedMaximals("L", 3, 8);
5
gap> NrCheckedMaximals("L", 3, 9);
7
gap> NrCheckedMaximals("L", 3, 11);
6
gap> NrCheckedMaximals("L", 3, 13);
8
gap> NrCheckedMaximals("L", 3, 16);
8
gap> NrCheckedMaximals("L", 3, 17);
5
gap> NrCheckedMaximals("L", 3, 19);
13
gap> NrCheckedMaximals("L", 4, 2);
6
gap> NrCheckedMaximals("L", 4, 3);
8
gap> NrCheckedMaximals("L", 4, 4);
8
gap> NrCheckedMaximals("L", 4, 5);
13
gap> NrCheckedMaximals("L", 4, 7);
12
gap> NrCheckedMaximals("L", 4, 8);
8
gap> NrCheckedMaximals("L", 4, 9);
18
gap> NrCheckedMaximals("L", 4, 11);
12
gap> NrCheckedMaximals("L", 4, 13);
18
gap> NrCheckedMaximals("L", 4, 16);
9
gap> NrCheckedMaximals("L", 4, 17);
16
gap> NrCheckedMaximals("L", 4, 19);
12
gap> NrCheckedMaximals("L", 5, 2);
5
gap> NrCheckedMaximals("L", 5, 3);
8
gap> NrCheckedMaximals("L", 5, 4);
7
gap> NrCheckedMaximals("L", 5, 5);
8
gap> NrCheckedMaximals("L", 5, 7);
8
gap> NrCheckedMaximals("L", 5, 8);
7
gap> NrCheckedMaximals("L", 5, 9);
9
gap> NrCheckedMaximals("L", 5, 11);
16
gap> NrCheckedMaximals("L", 5, 13);
8
gap> NrCheckedMaximals("L", 5, 16);
12
gap> NrCheckedMaximals("L", 5, 17);
7
gap> NrCheckedMaximals("L", 5, 19);
8
gap> NrCheckedMaximals("L", 6, 2);
9
gap> NrCheckedMaximals("L", 6, 3);
17
gap> NrCheckedMaximals("L", 6, 4);
17
gap> NrCheckedMaximals("L", 6, 5);
18
gap> NrCheckedMaximals("L", 6, 7);
37
gap> NrCheckedMaximals("L", 6, 8);
13
gap> NrCheckedMaximals("L", 6, 9);
20
gap> NrCheckedMaximals("L", 6, 11);
16
gap> NrCheckedMaximals("L", 6, 13);
28
gap> NrCheckedMaximals("L", 6, 16);
18
gap> NrCheckedMaximals("L", 6, 17);
16
gap> NrCheckedMaximals("L", 6, 19);
31
gap> NrCheckedMaximals("L", 7, 2);
7
gap> NrCheckedMaximals("L", 7, 3);
8
gap> NrCheckedMaximals("L", 7, 4);
9
gap> NrCheckedMaximals("L", 7, 5);
10
gap> NrCheckedMaximals("L", 7, 7);
9
gap> NrCheckedMaximals("L", 7, 8);
22
gap> NrCheckedMaximals("L", 7, 9);
11
gap> NrCheckedMaximals("L", 7, 11);
9
gap> NrCheckedMaximals("L", 7, 13);
10
gap> NrCheckedMaximals("L", 7, 16);
10
gap> NrCheckedMaximals("L", 7, 17);
10
gap> NrCheckedMaximals("L", 7, 19);
9
gap> NrCheckedMaximals("L", 8, 2);
10
gap> NrCheckedMaximals("L", 8, 3);
16
gap> NrCheckedMaximals("L", 8, 4);
14
gap> NrCheckedMaximals("L", 8, 5);
27
gap> NrCheckedMaximals("L", 8, 7);
17
gap> NrCheckedMaximals("L", 8, 8);
14
gap> NrCheckedMaximals("L", 8, 9);
39
gap> NrCheckedMaximals("L", 8, 11);
17
gap> NrCheckedMaximals("L", 8, 13);
25
gap> NrCheckedMaximals("L", 8, 16);
15
gap> NrCheckedMaximals("L", 8, 17);
33
gap> NrCheckedMaximals("L", 8, 19);
17
gap> NrCheckedMaximals("L", 9, 2);
12
gap> NrCheckedMaximals("L", 9, 3);
13
gap> NrCheckedMaximals("L", 9, 4);
20
gap> NrCheckedMaximals("L", 9, 5);
15
gap> NrCheckedMaximals("L", 9, 7);
32
gap> NrCheckedMaximals("L", 9, 8);
14
gap> NrCheckedMaximals("L", 9, 9);
16
gap> NrCheckedMaximals("L", 9, 11);
15
gap> NrCheckedMaximals("L", 9, 13);
26
gap> NrCheckedMaximals("L", 9, 16);
21
gap> NrCheckedMaximals("L", 9, 17);
15
gap> NrCheckedMaximals("L", 9, 19);
35
gap> NrCheckedMaximals("L", 10, 2);
16
gap> NrCheckedMaximals("L", 10, 3);
22
gap> NrCheckedMaximals("L", 10, 4);
18
gap> NrCheckedMaximals("L", 10, 5);
25
gap> NrCheckedMaximals("L", 10, 7);
25
gap> NrCheckedMaximals("L", 10, 8);
18
gap> NrCheckedMaximals("L", 10, 9);
25
gap> NrCheckedMaximals("L", 10, 11);
77
gap> NrCheckedMaximals("L", 10, 13);
23
gap> NrCheckedMaximals("L", 10, 16);
27
gap> NrCheckedMaximals("L", 10, 17);
29
gap> NrCheckedMaximals("L", 10, 19);
25
gap> NrCheckedMaximals("L", 11, 2);
13
gap> NrCheckedMaximals("L", 11, 3);
13
gap> NrCheckedMaximals("L", 11, 4);
13
gap> NrCheckedMaximals("L", 11, 5);
13
gap> NrCheckedMaximals("L", 11, 7);
14
gap> NrCheckedMaximals("L", 11, 8);
13
gap> NrCheckedMaximals("L", 11, 9);
15
gap> NrCheckedMaximals("L", 11, 11);
13
gap> NrCheckedMaximals("L", 11, 13);
15
gap> NrCheckedMaximals("L", 11, 16);
14
gap> NrCheckedMaximals("L", 11, 17);
13
gap> NrCheckedMaximals("L", 11, 19);
14
gap> NrCheckedMaximals("L", 12, 2);
18
gap> NrCheckedMaximals("L", 12, 3);
26
gap> NrCheckedMaximals("L", 12, 4);
26
gap> NrCheckedMaximals("L", 12, 5);
27
gap> NrCheckedMaximals("L", 12, 7);
39
gap> NrCheckedMaximals("L", 12, 8);
22
gap> NrCheckedMaximals("L", 12, 9);
33
gap> NrCheckedMaximals("L", 12, 11);
25
gap> NrCheckedMaximals("L", 12, 13);
63
gap> NrCheckedMaximals("L", 12, 16);
27
gap> NrCheckedMaximals("L", 12, 17);
27
gap> NrCheckedMaximals("L", 12, 19);
39

#
# Conjugates keep the invariant forms
gap> ForAll(ClassicalMaximalsGeneric("U", 3, 7), HasInvariantSesquilinearForm);
true
gap> ForAll(ClassicalMaximalsGeneric("S", 4, 7), HasInvariantBilinearForm);
true
gap> ForAll(ClassicalMaximalsGeneric("S", 4, 11, [9]), HasInvariantBilinearForm);
true

#
gap> NrCheckedMaximals("U", 3, 3);
4
gap> NrCheckedMaximals("U", 3, 4);
4
gap> NrCheckedMaximals("U", 3, 5);
8
gap> NrCheckedMaximals("U", 3, 7);
5
gap> NrCheckedMaximals("U", 3, 8);
7
gap> NrCheckedMaximals("U", 3, 9);
5
gap> NrCheckedMaximals("U", 3, 11);
11
gap> NrCheckedMaximals("U", 3, 13);
6
gap> NrCheckedMaximals("U", 3, 16);
4
gap> NrCheckedMaximals("U", 3, 17);
13
gap> NrCheckedMaximals("U", 3, 19);
6
gap> NrCheckedMaximals("U", 4, 2);
5
gap> NrCheckedMaximals("U", 4, 3);
16
gap> NrCheckedMaximals("U", 4, 4);
7
gap> NrCheckedMaximals("U", 4, 5);
14
gap> NrCheckedMaximals("U", 4, 7);
16
gap> NrCheckedMaximals("U", 4, 8);
8
gap> NrCheckedMaximals("U", 4, 9);
10
gap> NrCheckedMaximals("U", 4, 11);
18
gap> NrCheckedMaximals("U", 4, 13);
12
gap> NrCheckedMaximals("U", 4, 16);
7
gap> NrCheckedMaximals("U", 4, 17);
14
gap> NrCheckedMaximals("U", 4, 19);
18
gap> NrCheckedMaximals("U", 5, 2);
6
gap> NrCheckedMaximals("U", 5, 3);
7
gap> NrCheckedMaximals("U", 5, 4);
11
gap> NrCheckedMaximals("U", 5, 5);
8
gap> NrCheckedMaximals("U", 5, 7);
8
gap> NrCheckedMaximals("U", 5, 8);
7
gap> NrCheckedMaximals("U", 5, 9);
16
gap> NrCheckedMaximals("U", 5, 11);
8
gap> NrCheckedMaximals("U", 5, 13);
8
gap> NrCheckedMaximals("U", 5, 16);
6
gap> NrCheckedMaximals("U", 5, 17);
9
gap> NrCheckedMaximals("U", 5, 19);
21
gap> NrCheckedMaximals("U", 6, 2);
16
gap> NrCheckedMaximals("U", 6, 3);
16
gap> NrCheckedMaximals("U", 6, 4);
12
gap> NrCheckedMaximals("U", 6, 5);
31
gap> NrCheckedMaximals("U", 6, 7);
18
gap> NrCheckedMaximals("U", 6, 8);
17
gap> NrCheckedMaximals("U", 6, 9);
16
gap> NrCheckedMaximals("U", 6, 11);
28
gap> NrCheckedMaximals("U", 6, 13);
18
gap> NrCheckedMaximals("U", 6, 16);
12
gap> NrCheckedMaximals("U", 6, 17);
43
gap> NrCheckedMaximals("U", 6, 19);
18
gap> NrCheckedMaximals("U", 7, 2);
8
gap> NrCheckedMaximals("U", 7, 3);
9
gap> NrCheckedMaximals("U", 7, 4);
8
gap> NrCheckedMaximals("U", 7, 5);
9
gap> NrCheckedMaximals("U", 7, 7);
10
gap> NrCheckedMaximals("U", 7, 8);
9
gap> NrCheckedMaximals("U", 7, 9);
9
gap> NrCheckedMaximals("U", 7, 11);
10
gap> NrCheckedMaximals("U", 7, 13);
22
gap> NrCheckedMaximals("U", 7, 16);
8
gap> NrCheckedMaximals("U", 7, 17);
9
gap> NrCheckedMaximals("U", 7, 19);
10
gap> NrCheckedMaximals("U", 8, 2);
11
gap> NrCheckedMaximals("U", 8, 3);
25
gap> NrCheckedMaximals("U", 8, 4);
13
gap> NrCheckedMaximals("U", 8, 5);
17
gap> NrCheckedMaximals("U", 8, 7);
33
gap> NrCheckedMaximals("U", 8, 8);
14
gap> NrCheckedMaximals("U", 8, 9);
17
gap> NrCheckedMaximals("U", 8, 11);
29
gap> NrCheckedMaximals("U", 8, 13);
17
gap> NrCheckedMaximals("U", 8, 16);
13
gap> NrCheckedMaximals("U", 8, 17);
17
gap> NrCheckedMaximals("U", 8, 19);
29
gap> NrCheckedMaximals("U", 9, 2);
20
gap> NrCheckedMaximals("U", 9, 3);
15
gap> NrCheckedMaximals("U", 9, 4);
13
gap> NrCheckedMaximals("U", 9, 5);
23
gap> NrCheckedMaximals("U", 9, 7);
14
gap> NrCheckedMaximals("U", 9, 8);
20
gap> NrCheckedMaximals("U", 9, 9);
14
gap> NrCheckedMaximals("U", 9, 11);
23
gap> NrCheckedMaximals("U", 9, 13);
15
gap> NrCheckedMaximals("U", 9, 16);
13
gap> NrCheckedMaximals("U", 9, 17);
44
gap> NrCheckedMaximals("U", 9, 19);
14
gap> NrCheckedMaximals("U", 10, 2);
15
gap> NrCheckedMaximals("U", 10, 3);
27
gap> NrCheckedMaximals("U", 10, 4);
21
gap> NrCheckedMaximals("U", 10, 5);
27
gap> NrCheckedMaximals("U", 10, 7);
27
gap> NrCheckedMaximals("U", 10, 8);
18
gap> NrCheckedMaximals("U", 10, 9);
37
gap> NrCheckedMaximals("U", 10, 11);
23
gap> NrCheckedMaximals("U", 10, 13);
29
gap> NrCheckedMaximals("U", 10, 16);
17
gap> NrCheckedMaximals("U", 10, 17);
25
gap> NrCheckedMaximals("U", 10, 19);
67
gap> NrCheckedMaximals("U", 11, 2);
12
gap> NrCheckedMaximals("U", 11, 3);
13
gap> NrCheckedMaximals("U", 11, 4);
12
gap> NrCheckedMaximals("U", 11, 5);
15
gap> NrCheckedMaximals("U", 11, 7);
14
gap> NrCheckedMaximals("U", 11, 8);
13
gap> NrCheckedMaximals("U", 11, 9);
13
gap> NrCheckedMaximals("U", 11, 11);
15
gap> NrCheckedMaximals("U", 11, 16);
12
gap> NrCheckedMaximals("U", 12, 2);
24
gap> NrCheckedMaximals("U", 12, 3);
27
gap> NrCheckedMaximals("U", 12, 4);
21
gap> NrCheckedMaximals("U", 12, 5);
51
gap> NrCheckedMaximals("U", 12, 7);
31
gap> NrCheckedMaximals("U", 12, 8);
26
gap> NrCheckedMaximals("U", 12, 9);
25
gap> NrCheckedMaximals("U", 12, 11);
63
gap> NrCheckedMaximals("U", 12, 13);
25
gap> NrCheckedMaximals("U", 12, 16);
21
gap> NrCheckedMaximals("U", 12, 17);
45
gap> NrCheckedMaximals("U", 12, 19);
31

#
# C5 subgroups of SU(n, q) of type GU(n, q0)
gap> L := ClassicalMaximalsGeneric("U", 3, 8, [5]);;
gap> List(L, Size);
[ 648, 648, 648 ]
gap> ForAll(L, G -> Size(Group(GeneratorsOfGroup(G))) = Size(G));
true
gap> NrCheckedMaximals("U", 4, 27, [5]);
7

#
# C2 subgroups of SU(n, 2): GU(2, 2) = GU(1, 2) wr S(2), so GU(2, 2) wr S(n/2)
# lies in GU(1, 2) wr S(n), while GU(n/2, 2) wr S(2) is maximal
gap> SortedList(List(ClassicalMaximalsGeneric("U", 8, 2, [2]), Size));
[ 88179840, 1974067200, 4031078400 ]
gap> SortedList(List(ClassicalMaximalsGeneric("U", 10, 2, [2]), Size));
[ 71425670400, 516984510873600, 1123800160665600 ]

#
gap> NrCheckedMaximals("S", 4, 3);
5
gap> NrCheckedMaximals("S", 4, 4);
7
gap> NrCheckedMaximals("S", 4, 5);
8
gap> NrCheckedMaximals("S", 4, 7);
9
gap> NrCheckedMaximals("S", 4, 8);
8
gap> NrCheckedMaximals("S", 4, 9);
8
gap> NrCheckedMaximals("S", 4, 11);
10
gap> NrCheckedMaximals("S", 4, 13);
10
gap> NrCheckedMaximals("S", 4, 16);
7
gap> NrCheckedMaximals("S", 4, 17);
10
gap> NrCheckedMaximals("S", 4, 19);
9
gap> NrCheckedMaximals("S", 6, 2);
8
gap> NrCheckedMaximals("S", 6, 3);
11
gap> NrCheckedMaximals("S", 6, 4);
10
gap> NrCheckedMaximals("S", 6, 5);
10
gap> NrCheckedMaximals("S", 6, 7);
13
gap> NrCheckedMaximals("S", 6, 8);
10
gap> NrCheckedMaximals("S", 6, 9);
15
gap> NrCheckedMaximals("S", 6, 11);
14
gap> NrCheckedMaximals("S", 6, 13);
13
gap> NrCheckedMaximals("S", 6, 16);
10
gap> NrCheckedMaximals("S", 6, 17);
19
gap> NrCheckedMaximals("S", 6, 19);
12
gap> NrCheckedMaximals("S", 8, 2);
11
gap> NrCheckedMaximals("S", 8, 3);
13
gap> NrCheckedMaximals("S", 8, 4);
11
gap> NrCheckedMaximals("S", 8, 5);
15
gap> NrCheckedMaximals("S", 8, 7);
15
gap> NrCheckedMaximals("S", 8, 8);
11
gap> NrCheckedMaximals("S", 8, 9);
17
gap> NrCheckedMaximals("S", 8, 11);
18
gap> NrCheckedMaximals("S", 8, 13);
19
gap> NrCheckedMaximals("S", 8, 16);
11
gap> NrCheckedMaximals("S", 8, 17);
17
gap> NrCheckedMaximals("S", 8, 19);
20
gap> NrCheckedMaximals("S", 10, 2);
10
gap> NrCheckedMaximals("S", 10, 3);
14
gap> NrCheckedMaximals("S", 10, 4);
12
gap> NrCheckedMaximals("S", 10, 5);
14
gap> NrCheckedMaximals("S", 10, 7);
17
gap> NrCheckedMaximals("S", 10, 8);
12
gap> NrCheckedMaximals("S", 10, 9);
14
gap> NrCheckedMaximals("S", 10, 11);
14
gap> NrCheckedMaximals("S", 10, 13);
17
gap> NrCheckedMaximals("S", 10, 16);
12
gap> NrCheckedMaximals("S", 10, 17);
19
gap> NrCheckedMaximals("S", 10, 19);
15
gap> NrCheckedMaximals("S", 12, 2);
16
gap> NrCheckedMaximals("S", 12, 3);
18
gap> NrCheckedMaximals("S", 12, 4);
17
gap> NrCheckedMaximals("S", 12, 5);
20
gap> NrCheckedMaximals("S", 12, 7);
21
gap> NrCheckedMaximals("S", 12, 8);
16
gap> NrCheckedMaximals("S", 12, 9);
24
gap> NrCheckedMaximals("S", 12, 11);
21
gap> NrCheckedMaximals("S", 12, 13);
21
gap> NrCheckedMaximals("S", 12, 16);
16
gap> NrCheckedMaximals("S", 12, 17);
22
gap> NrCheckedMaximals("S", 12, 19);
26

#
gap> NrCheckedMaximals("O", 3, 5);
3
gap> NrCheckedMaximals("O", 3, 7);
3
gap> NrCheckedMaximals("O", 3, 9);
5
gap> NrCheckedMaximals("O", 3, 11);
4
gap> NrCheckedMaximals("O", 3, 13);
4
gap> NrCheckedMaximals("O", 3, 17);
5
gap> NrCheckedMaximals("O", 3, 19);
5
gap> NrCheckedMaximals("O-", 4, 2);
3
gap> NrCheckedMaximals("O-", 4, 3);
5
gap> NrCheckedMaximals("O-", 4, 4);
4
gap> NrCheckedMaximals("O-", 4, 5);
5
gap> NrCheckedMaximals("O-", 4, 7);
7
gap> NrCheckedMaximals("O-", 4, 8);
5
gap> NrCheckedMaximals("O-", 4, 9);
5
gap> NrCheckedMaximals("O-", 4, 11);
5
gap> NrCheckedMaximals("O-", 4, 13);
7
gap> NrCheckedMaximals("O-", 4, 16);
4
gap> NrCheckedMaximals("O-", 4, 17);
7
gap> NrCheckedMaximals("O-", 4, 19);
5
gap> NrCheckedMaximals("O", 5, 3);
5
gap> NrCheckedMaximals("O", 5, 5);
8
gap> NrCheckedMaximals("O", 5, 7);
9
gap> NrCheckedMaximals("O", 5, 9);
8
gap> NrCheckedMaximals("O", 5, 11);
10
gap> NrCheckedMaximals("O", 5, 13);
10
gap> NrCheckedMaximals("O", 5, 17);
10
gap> NrCheckedMaximals("O", 5, 19);
9
gap> NrCheckedMaximals("O+", 6, 2);
6
gap> NrCheckedMaximals("O+", 6, 3);
8
gap> NrCheckedMaximals("O+", 6, 4);
8
gap> NrCheckedMaximals("O+", 6, 5);
13
gap> NrCheckedMaximals("O+", 6, 7);
12
gap> NrCheckedMaximals("O+", 6, 8);
8
gap> NrCheckedMaximals("O+", 6, 9);
18
gap> NrCheckedMaximals("O+", 6, 11);
12
gap> NrCheckedMaximals("O+", 6, 13);
18
gap> NrCheckedMaximals("O+", 6, 16);
9
gap> NrCheckedMaximals("O+", 6, 17);
16
gap> NrCheckedMaximals("O+", 6, 19);
12
gap> NrCheckedMaximals("O+", 6, 25);
18
gap> NrCheckedMaximals("O-", 6, 2);
5
gap> NrCheckedMaximals("O-", 6, 3);
16
gap> NrCheckedMaximals("O-", 6, 4);
7
gap> NrCheckedMaximals("O-", 6, 5);
14
gap> NrCheckedMaximals("O-", 6, 7);
16
gap> NrCheckedMaximals("O-", 6, 8);
8
gap> NrCheckedMaximals("O-", 6, 9);
10
gap> NrCheckedMaximals("O-", 6, 11);
18
gap> NrCheckedMaximals("O-", 6, 13);
12
gap> NrCheckedMaximals("O-", 6, 16);
7
gap> NrCheckedMaximals("O-", 6, 17);
14
gap> NrCheckedMaximals("O-", 6, 19);
18
gap> NrCheckedMaximals("O", 7, 3);
15
gap> NrCheckedMaximals("O", 7, 5);
14
gap> NrCheckedMaximals("O", 7, 7);
15
gap> NrCheckedMaximals("O", 7, 9);
13
gap> NrCheckedMaximals("O", 7, 11);
14
gap> NrCheckedMaximals("O", 7, 13);
14
gap> NrCheckedMaximals("O", 7, 17);
15
gap> NrCheckedMaximals("O", 7, 19);
14
gap> NrCheckedMaximals("O+", 8, 2);
17
gap> NrCheckedMaximals("O+", 8, 3);
27
gap> NrCheckedMaximals("O+", 8, 4);
23
gap> NrCheckedMaximals("O+", 8, 5);
55
gap> NrCheckedMaximals("O+", 8, 7);
48
gap> NrCheckedMaximals("O+", 8, 8);
23
gap> NrCheckedMaximals("O+", 8, 9);
38
gap> NrCheckedMaximals("O+", 8, 11);
36
gap> NrCheckedMaximals("O+", 8, 13);
36
gap> NrCheckedMaximals("O+", 8, 16);
24
gap> NrCheckedMaximals("O+", 8, 17);
48
gap> NrCheckedMaximals("O+", 8, 19);
36
gap> NrCheckedMaximals("O-", 8, 2);
8
gap> NrCheckedMaximals("O-", 8, 3);
10
gap> NrCheckedMaximals("O-", 8, 4);
9
gap> NrCheckedMaximals("O-", 8, 5);
13
gap> NrCheckedMaximals("O-", 8, 7);
13
gap> NrCheckedMaximals("O-", 8, 8);
10
gap> NrCheckedMaximals("O-", 8, 9);
11
gap> NrCheckedMaximals("O-", 8, 11);
13
gap> NrCheckedMaximals("O-", 8, 13);
13
gap> NrCheckedMaximals("O-", 8, 16);
9
gap> NrCheckedMaximals("O-", 8, 17);
13
gap> NrCheckedMaximals("O-", 8, 19);
13
gap> NrCheckedMaximals("O", 9, 3);
14
gap> NrCheckedMaximals("O", 9, 5);
17
gap> NrCheckedMaximals("O", 9, 7);
19
gap> NrCheckedMaximals("O", 9, 9);
20
gap> NrCheckedMaximals("O", 9, 11);
21
gap> NrCheckedMaximals("O", 9, 13);
24
gap> NrCheckedMaximals("O", 9, 17);
21
gap> NrCheckedMaximals("O", 9, 19);
23
gap> NrCheckedMaximals("O+", 10, 2);
9
gap> NrCheckedMaximals("O+", 10, 3);
16
gap> NrCheckedMaximals("O+", 10, 4);
12
gap> NrCheckedMaximals("O+", 10, 5);
31
gap> NrCheckedMaximals("O+", 10, 7);
16
gap> NrCheckedMaximals("O+", 10, 8);
12
gap> NrCheckedMaximals("O+", 10, 9);
28
gap> NrCheckedMaximals("O+", 10, 11);
16
gap> NrCheckedMaximals("O+", 10, 13);
24
gap> NrCheckedMaximals("O+", 10, 16);
13
gap> NrCheckedMaximals("O+", 10, 17);
26
gap> NrCheckedMaximals("O+", 10, 19);
16
gap> NrCheckedMaximals("O-", 10, 2);
11
gap> NrCheckedMaximals("O-", 10, 3);
22
gap> NrCheckedMaximals("O-", 10, 4);
11
gap> NrCheckedMaximals("O-", 10, 5);
16
gap> NrCheckedMaximals("O-", 10, 7);
38
gap> NrCheckedMaximals("O-", 10, 8);
12
gap> NrCheckedMaximals("O-", 10, 9);
16
gap> NrCheckedMaximals("O-", 10, 11);
24
gap> NrCheckedMaximals("O-", 10, 13);
20
gap> NrCheckedMaximals("O-", 10, 16);
11
gap> NrCheckedMaximals("O-", 10, 17);
20
gap> NrCheckedMaximals("O-", 10, 19);
32
gap> NrCheckedMaximals("O", 11, 3);
15
gap> NrCheckedMaximals("O", 11, 5);
18
gap> NrCheckedMaximals("O", 11, 7);
18
gap> NrCheckedMaximals("O", 11, 9);
17
gap> NrCheckedMaximals("O", 11, 11);
17
gap> NrCheckedMaximals("O", 11, 13);
20
gap> NrCheckedMaximals("O", 11, 17);
19
gap> NrCheckedMaximals("O", 11, 19);
19
gap> NrCheckedMaximals("O+", 12, 2);
20
gap> NrCheckedMaximals("O+", 12, 3);
33
gap> NrCheckedMaximals("O+", 12, 4);
26
gap> NrCheckedMaximals("O+", 12, 5);
33
gap> NrCheckedMaximals("O+", 12, 7);
36
gap> NrCheckedMaximals("O+", 12, 8);
26
gap> NrCheckedMaximals("O+", 12, 9);
38
gap> NrCheckedMaximals("O+", 12, 11);
34
gap> NrCheckedMaximals("O+", 12, 13);
34
gap> NrCheckedMaximals("O+", 12, 16);
27
gap> NrCheckedMaximals("O+", 12, 17);
40
gap> NrCheckedMaximals("O+", 12, 19);
42
gap> NrCheckedMaximals("O-", 12, 2);
16
gap> NrCheckedMaximals("O-", 12, 3);
18
gap> NrCheckedMaximals("O-", 12, 4);
16
gap> NrCheckedMaximals("O-", 12, 5);
22
gap> NrCheckedMaximals("O-", 12, 7);
22
gap> NrCheckedMaximals("O-", 12, 8);
18
gap> NrCheckedMaximals("O-", 12, 9);
24
gap> NrCheckedMaximals("O-", 12, 11);
26
gap> NrCheckedMaximals("O-", 12, 13);
20
gap> NrCheckedMaximals("O-", 12, 16);
14
gap> NrCheckedMaximals("O-", 12, 17);
20
gap> NrCheckedMaximals("O-", 12, 19);
22

# Test selected higher-dimensional cases
gap> NrCheckedMaximals("L", 36, 3, [1..8]);
53
gap> NrCheckedMaximals("U", 36, 5, [1..8]);
66
gap> NrCheckedMaximals("O", 15, 5, [1..8]);
27
gap> NrCheckedMaximals("O-", 20, 3, [1..8]);
31
gap> NrCheckedMaximals("O+", 48, 3, [4]);
30
gap> NrCheckedMaximals("O+", 64, 3, [7]);  # Magma also returns O^+(4,q) wr S_t for n = 4^t, t > 2, contrary to [KL90] Table 3.5.E
14
gap> NrCheckedMaximals("O+", 80, 3, [4]);
31

# C6 is maximal for n >= 16 also when q = +-3 mod 8, cf. [KL90] Tables 3.5.E, 3.5.H, 3.5.I
gap> NrCheckedMaximals("O+", 16, 3, [6]);
4
gap> NrCheckedMaximals("O+", 16, 7, [6]);
8

# Test all option
gap> NrCheckedMaximals("L", 2, 11, rec( all := false ));
3
gap> NrCheckedMaximals("L", 3, 9, rec( all := false ));
6
gap> NrCheckedMaximals("L", 3, 11, rec( all := false ));
5
gap> NrCheckedMaximals("L", 3, 19, rec( all := false ));
6
gap> NrCheckedMaximals("L", 4, 7, rec( all := false ));
9
gap> NrCheckedMaximals("L", 4, 11, rec( all := false ));
9
gap> NrCheckedMaximals("L", 5, 3, rec( all := false ));
5
gap> NrCheckedMaximals("L", 6, 5, rec( all := false ));
14
gap> NrCheckedMaximals("L", 6, 7, rec( all := false ));
16
gap> NrCheckedMaximals("L", 6, 19, rec( all := false ));
15
gap> NrCheckedMaximals("L", 7, 5, rec( all := false ));
7
gap> NrCheckedMaximals("L", 8, 5, rec( all := false ));
14
gap> NrCheckedMaximals("L", 9, 5, rec( all := false ));
11
gap> NrCheckedMaximals("L", 9, 7, rec( all := false ));
14
gap> NrCheckedMaximals("L", 10, 11, rec( all := false ));
22
gap> NrCheckedMaximals("L", 11, 7, rec( all := false ));
9
gap> NrCheckedMaximals("L", 11, 13, rec( all := false ));
10
gap> NrCheckedMaximals("L", 12, 13, rec( all := false ));
20

# Overgroup options for type L, classes C1-C8
gap> NrCheckedOvergroupMaximals("L", 2, 19, rec(classes := [1..8], general := true), true);
3
gap> NrCheckedOvergroupMaximals("L", 3, 4, rec(classes := [1..8], general := true), true);
6
gap> NrCheckedOvergroupMaximals("L", 3, 7, rec(classes := [1..8], general := true), true);
8
gap> NrCheckedOvergroupMaximals("L", 4, 5, rec(classes := [1..8], normaliser := true), true);
13
gap> NrCheckedOvergroupMaximals("L", 4, 9, rec(classes := [1..8], general := true, all := false), true);
10

#
gap> NrCheckedMaximals("U", 3, 5, rec( all := false ));
4
gap> NrCheckedMaximals("U", 4, 11, rec( all := false ));
11
gap> NrCheckedMaximals("U", 4, 13, rec( all := false ));
10
gap> NrCheckedMaximals("U", 4, 3, rec( all := false ));
9
gap> NrCheckedMaximals("U", 5, 19, rec( all := false ));
9
gap> NrCheckedMaximals("U", 6, 2, rec( all := false ));
10
gap> NrCheckedMaximals("U", 6, 8, rec( all := false ));
13
gap> NrCheckedMaximals("U", 6, 17, rec( all := false ));
19
gap> NrCheckedMaximals("U", 7, 7, rec( all := false ));
10
gap> NrCheckedMaximals("U", 8, 11, rec( all := false ));
18
gap> NrCheckedMaximals("U", 9, 2, rec( all := false ));
14
gap> NrCheckedMaximals("U", 9, 3, rec( all := false ));
15
gap> NrCheckedMaximals("U", 10, 3, rec( all := false ));
23
gap> NrCheckedMaximals("U", 11, 5, rec( all := false ));
15
gap> NrCheckedMaximals("U", 12, 5, rec( all := false ));
26
gap> NrCheckedMaximals("U", 12, 11, rec( all := false ));
25

#
gap> NrCheckedMaximals("S", 4, 4, rec( all := false ));
4
gap> NrCheckedMaximals("S", 4, 11, rec( all := false ));
9
gap> NrCheckedMaximals("S", 6, 7, rec( all := false ));
12
gap> NrCheckedMaximals("S", 6, 9, rec( all := false ));  # error in magma
12
gap> NrCheckedMaximals("S", 6, 11, rec( all := false ));
12
gap> NrCheckedMaximals("S", 6, 17, rec( all := false ));
15
gap> NrCheckedMaximals("S", 8, 11, rec( all := false ));
17
gap> NrCheckedMaximals("S", 8, 19, rec( all := false ));
18
gap> NrCheckedMaximals("S", 10, 7, rec( all := false ));
15
gap> NrCheckedMaximals("S", 12, 11, rec( all := false ));
20

#
gap> NrCheckedMaximals("O", 3, 11, rec( all := false ));
3
gap> NrCheckedMaximals("O-", 4, 7, rec( all := false ));
5
gap> NrCheckedMaximals("O", 5, 11, rec( all := false ));
9
gap> NrCheckedMaximals("O-", 6, 3, rec( all := false ));
9
gap> NrCheckedMaximals("O-", 6, 11, rec( all := false ));
11
gap> NrCheckedMaximals("O+", 6, 13, rec( all := false ));
10
gap> NrCheckedMaximals("O-", 6, 19, rec( all := false ));
11
gap> NrCheckedMaximals("O", 7, 3, rec( all := false ));
12
gap> NrCheckedMaximals("O+", 8, 2, rec( all := false ));
9
gap> NrCheckedMaximals("O+", 8, 5, rec( all := false ));
17
gap> NrCheckedMaximals("O+", 8, 8, rec( all := false ));
14
gap> NrCheckedMaximals("O", 9, 9, rec( all := false ));
18
gap> NrCheckedMaximals("O", 9, 11, rec( all := false ));
19
gap> NrCheckedMaximals("O", 9, 13, rec( all := false ));
21
gap> NrCheckedMaximals("O+", 10, 3, rec( all := false ));
12
gap> NrCheckedMaximals("O-", 10, 7, rec( all := false ));
19
gap> NrCheckedMaximals("O-", 10, 13, rec( all := false ));
16
gap> NrCheckedMaximals("O", 11, 5, rec( all := false ));
17
gap> NrCheckedMaximals("O", 11, 13, rec( all := false ));
19
gap> NrCheckedMaximals("O-", 12, 7, rec( all := false ));
18
gap> NrCheckedMaximals("O-", 12, 11, rec( all := false ));
19
gap> NrCheckedMaximals("O+", 12, 19, rec( all := false ));
26
gap> NrCheckedMaximals("O+", 16, 3, rec( all := false ));
28
gap> NrCheckedMaximals("O+", 48, 3, rec( classes := [4], all := false ));
10
gap> NrCheckedMaximals("O+", 80, 3, rec( classes := [4], all := false));
11

# Overgroup options for types O, O+ and O-, classes C1-C8
gap> NrCheckedOvergroupMaximals("O", 3, 7, rec(classes := [1..8], general := true), true);
3
gap> NrCheckedOvergroupMaximals("O", 5, 5, rec(classes := [1..8], normaliser := true), true);
7
gap> NrCheckedOvergroupMaximals("O", 7, 3, rec(classes := [1..8], special := true), true);
9
gap> NrCheckedOvergroupMaximals("O+", 6, 3, rec(classes := [1..8], normaliser := true), true);
8
gap> NrCheckedOvergroupMaximals("O-", 6, 3, rec(classes := [1..8], special := true), true);
10
gap> NrCheckedOvergroupMaximals("O+", 8, 2, rec(classes := [1..8], general := true), true);
12
gap> NrCheckedOvergroupMaximals("O-", 6, 4, rec(classes := [1..8], normaliser := true), true);
7
gap> NrCheckedOvergroupMaximals("O+", 6, 5, rec(classes := [1..8], general := true, all := false), true);
8
gap> NrCheckedOvergroupMaximals("O-", 8, 3, rec(classes := [1..8], normaliser := true), true);
10

# error in magma: with general for q even, where GO = SO, it returns the
# stabilizer Sp(2, 4) of a nonsingular vector in Omega, of order 60, in place
# of that in GO, of order 120, since NSPointStabOmega has no option general
gap> List(ClassicalMaximalsGeneric("O-", 4, 4, rec(classes := [1], general := true)), Size);
[ 480, 60, 120 ]

# Novelties of types O, O+ and O-, classes C1-C8
gap> List(ClassicalMaximalsGeneric("O", 3, 11, rec(classes := [1..8], novelties := true)), Size);  # D_10; A_4 < S_4 < PGL(2, 11)
[ 10, 12 ]
gap> List(ClassicalMaximalsGeneric("O", 3, 7, rec(classes := [1..8], novelties := true)), Size);  # D_6, D_8
[ 6, 8 ]
gap> List(ClassicalMaximalsGeneric("O", 5, 7, rec(classes := [9], novelties := true)), Size);  # L_2(7)
[ 168 ]

# error in magma, which returns S_4 < PGL(2, 11) < Omega(3, 121); it is no
# novelty, Table 8.7 of [BHR13] requires q = p
gap> ClassicalMaximalsGeneric("O", 3, 121, rec(classes := [1..8], novelties := true));
[  ]
gap> List(ClassicalMaximalsGeneric("O-", 4, 3, rec(classes := [1..8], novelties := true)), Size);
[ 8, 10 ]
gap> List(ClassicalMaximalsGeneric("O+", 6, 3, rec(classes := [1..8], novelties := true)), Size);
[ 11664, 1152, 5616 ]
gap> List(ClassicalMaximalsGeneric("O+", 6, 5, rec(classes := [1..8], novelties := true)), Size);
[ 3000000, 768, 744000 ]
gap> List(ClassicalMaximalsGeneric("O+", 10, 3, rec(classes := [1..8], novelties := true)), Size);
[ 116040184865280, 39617438515200, 237783237120 ]
gap> Length(ClassicalMaximalsGeneric("O+", 16, 3, rec(classes := [1..8], novelties := true)));  # Table 3.5.H of [KL90]
5

# O+(4, q) x O(n / 4, q), Table 3.5.H of [KL90]; Magma agrees for O+(12, 5)
gap> List(ClassicalMaximalsGeneric("O+", 12, 5, rec(classes := [4], novelties := true)), Size);
[ 864000 ]
gap> L := ClassicalMaximalsGeneric("O+", 24, 3, rec(classes := [4], novelties := true, all := false));;
gap> List(L, Size);
[ 13974405120 ]
gap> CheckIsSubsetOmega(1, 24, 3, L[1]);
gap> CheckSize(L[1]);

# Omega+(8, q), Table 8.50 of [BHR13]; error in magma, which also returns
# (Omega+(2, 2) x GL(3, 2)).2 of order 336, a novelty only for q >= 3
gap> SortedList(List(ClassicalMaximalsGeneric("O+", 8, 2, rec(classes := [1..8], novelties := true)), Size));
[ 400, 3888, 12096, 12288, 86016, 86016, 86016 ]
gap> Length(ClassicalMaximalsGeneric("O+", 8, 3, rec(classes := [1..8], novelties := true)));
25
gap> Length(ClassicalMaximalsGeneric("O+", 8, 3, rec(classes := [1..8], novelties := true, all := false)));
13
gap> NrCheckedOvergroupMaximals("O+", 8, 2, rec(classes := [1..8], novelties := true, normaliser := true), true);
7
gap> NrCheckedOvergroupMaximals("O+", 8, 3, rec(classes := [1..8], novelties := true, general := true), true);
25

#
# Classes of maximal subgroups of Omega(n, q) are pairwise non-conjugate, and
# their generators generate groups of the stored orders
gap> TestOmegaClasses := function(type, n, q)
>   local L;
>   L := ClassicalMaximalsGeneric(type, n, q);
>   CheckPairwiseNonConjugateOmega(type, n, q, L);
>   Assert(0, ForAll(L, G -> Size(Group(GeneratorsOfGroup(G))) = Size(G)));
> end;;
gap> TestOmegaClasses("O+", 6, 3);
gap> TestOmegaClasses("O+", 6, 5);
gap> TestOmegaClasses("O-", 6, 3);
gap> TestOmegaClasses("O-", 6, 5);
gap> TestOmegaClasses("O-", 8, 2);
gap> TestOmegaClasses("O+", 6, 2);
gap> TestOmegaClasses("O+", 8, 2);
gap> TestOmegaClasses("O", 5, 3);
gap> TestOmegaClasses("O", 7, 3);
gap> TestOmegaClasses("O-", 6, 4);
gap> TestOmegaClasses("O-", 8, 4);
gap> TestOmegaClasses("O-", 10, 2);

#
# Orders of the maximal subgroups, for the groups whose maximal subgroups the
# character table library stores; except L7(2), where it lists one of each
# pair of parabolics swapped by the graph automorphism
gap> LoadPackage("ctbllib", false);
true
gap> for q in [4, 5, 7, 8, 9, 11, 13, 17, 19, 23, 25, 27, 29, 31] do
>   CheckMaximalOrders("L", 2, q);
> od;
gap> for q in [2, 3, 4, 5, 7, 8, 9, 11] do CheckMaximalOrders("L", 3, q); od;
gap> for q in [3, 4, 5, 7, 8, 9, 11] do CheckMaximalOrders("U", 3, q); od;
gap> for c in [["L", 4, 2], ["L", 4, 3], ["L", 5, 2], ["L", 6, 2],
>              ["U", 4, 2], ["U", 4, 3], ["U", 5, 2], ["U", 6, 2],
>              ["S", 4, 3], ["S", 4, 4], ["S", 4, 5], ["S", 6, 2], ["S", 6, 3],
>              ["S", 8, 2], ["O", 5, 3, "U4(2)"], ["O", 5, 5], ["O", 7, 3],
>              ["O+", 6, 2, "L4(2)"], ["O+", 6, 3], ["O+", 8, 2], ["O+", 8, 3],
>              ["O-", 6, 2, "U4(2)"], ["O-", 6, 3, "U4(3)"], ["O-", 8, 2]] do
>   CallFuncList(CheckMaximalOrders, c);
> od;

# More types with several Omega-classes, too slow for the quick tests
#@if not IsBound(QUICK_CLASSICAL_MAXIMALS_TESTS)
gap> CheckPairwiseNonConjugateOmega("O-", 6, 7, ClassicalMaximalsGeneric("O-", 6, 7, [2]));
gap> CheckPairwiseNonConjugateOmega("O+", 8, 3, ClassicalMaximalsGeneric("O+", 8, 3, [3]));
gap> L := ClassicalMaximalsGeneric("O+", 12, 3, [4]);;
gap> List(L, Size);
[ 110048440320, 110048440320 ]
gap> PfaffianCounts(L[1]) <> PfaffianCounts(L[2]);
true

# the other pairs of the first four groups take a minute each
gap> L := ClassicalMaximalsGeneric("O+", 6, 9, [5]);;
gap> List(L, Size);
[ 24261120, 24261120, 24261120, 24261120, 13063680, 13063680 ]
gap> for pair in [[1, 2], [1, 3], [1, 4], [5, 6]] do
>   CheckPairwiseNonConjugateOmega("O+", 6, 9, L{pair});
> od;
#@fi

# The two classes of O-(4, 3) wr S(2) in Omega+(16, 3) are swapped by a
# reflection
gap> L := ClassicalMaximalsGeneric("O+", 16, 3, [7]){[1, 2]};;
gap> List(L, Size);
[ 2073600, 2073600 ]
gap> PfaffianCounts(L[1]) <> PfaffianCounts(L[2]);
true

#
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(2,7^2));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(2,11, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(3,11, rec(general:=true)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(3,11, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(3,19, rec(general:=true)));
3
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(3,7^2));
3
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(4,11, rec(novelties:=true)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(4,7, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(5,3, rec(novelties:=true)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(5,31));
10
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(5,31, rec(all:=false)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(5,7, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,13, rec(novelties:=true)));
6
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,7, rec(novelties:=true)));
12
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,7, rec(novelties:=true, all:=false)));
3
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,13^2, rec(novelties:=true)));
6
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,19, rec(novelties:=true)));
6
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,19, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,5, rec(general:=true)));
4
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(6,13^2));
14
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(7,5, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(7,29));
7
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(7,29, rec(all:=false)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(8,29));
4
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(8,17^2));
16
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(8,17^2, rec(all:=false)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(8,41));
8
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(8,41, rec(all:=false)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(8,241));
16
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(9,5, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(9,5, rec(general:=true)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(9,37));
12
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(9,37, rec(all:=false)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,2, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,23, rec(novelties:=true)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,23, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,9, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,53, rec(novelties:=true)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,5, rec(general:=true)));
7
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,37));
9
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(10,37, rec(all:=false)));
5
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(11, 2, rec(novelties:=true)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,31, rec(novelties:=true)));
6
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,31, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,13^2, rec(novelties:=true)));
12
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,13^2, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,31));
12
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,31, rec(all:=false)));
2
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,49));
12
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,49, rec(all:=false)));
1
gap> Length(C9SubgroupsSpecialLinearGroupGeneric(12,49, rec(general:=true)));
12

#
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(3,5, rec(novelties:=true)));
3
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(3,5, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(3,29));
3
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(3,29, rec(all:=false)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(4,13, rec(novelties:=true)));
2
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(4,13, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(5,5, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(5,29));
10
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(5,29, rec(all:=false)));
2
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,11, rec(novelties:=true)));
6
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,11, rec(novelties:=true, all:=false)));
2
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,17, rec(novelties:=true)));
12
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,17, rec(novelties:=true, all:=false)));
3
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,23, rec(novelties:=true)));
12
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,23, rec(novelties:=true, all:=false)));
2
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,7, rec(general:=true)));
4
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,7, rec(normaliser:=true)));
4
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,23));
26
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(6,23, rec(all:=false)));
5
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(7,7, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(7,83));
7
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(7,83, rec(all:=false)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(8,11, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(8,59));
4
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(8,71));
8
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(8,31));  # error in magma
16
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(8,79));  # error in magma
16
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(9,2, rec(novelties:=true)));
3
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(9,2, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(9,107));
21
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(9,107, rec(all:=false)));
3
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(9,2, rec(normaliser:=true)));
6
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(9,2, rec(normaliser:=true, all:=false)));
2
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(9,2, rec(general:=true)));
6
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(10,13, rec(novelties:=true)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(10,19, rec(novelties:=true)));
10
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(10,19, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(10,31));
15
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(10,31, rec(all:=false)));
8
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(10,5, rec(general:=true)));
9
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(10,5, rec(normaliser:=true)));
9
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(11,43));
11
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(11,43, rec(all:=false)));
1
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(12,11, rec(novelties:=true)));
12
gap> Length(C9SubgroupsSpecialUnitaryGroupGeneric(12,11, rec(novelties:=true, all:=false)));
1

#
gap> Length(C9SubgroupsSymplecticGroupGeneric(4,7, rec(novelties:=true)));
1
gap> Length(C9SubgroupsSymplecticGroupGeneric(4,7, rec(novelties:=true, normaliser:=true)));
1
gap> Length(C9SubgroupsSymplecticGroupGeneric(4,2^3, rec(normaliser:=true)));
1
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,11, rec(novelties:=true)));
1
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,9, rec(novelties:=true)));
2
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,9, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,19, rec(novelties:=true)));
2
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,5^2));
4
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,5^2, rec(all:=false)));
3
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,2, rec(normaliser:=true)));
1
gap> Length(C9SubgroupsSymplecticGroupGeneric(6,2^2, rec(normaliser:=true)));
1
gap> Length(C9SubgroupsSymplecticGroupGeneric(8,5, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSymplecticGroupGeneric(8,5, rec(normaliser:=true)));
2
gap> Length(C9SubgroupsSymplecticGroupGeneric(8,7^2));
4
gap> Length(C9SubgroupsSymplecticGroupGeneric(8,7^2, rec(all:=false)));
3
gap> Length(C9SubgroupsSymplecticGroupGeneric(10,7, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSymplecticGroupGeneric(10,5^2));
5
gap> Length(C9SubgroupsSymplecticGroupGeneric(10,23));
10
gap> Length(C9SubgroupsSymplecticGroupGeneric(10,23, rec(all:=false)));
6
gap> Length(C9SubgroupsSymplecticGroupGeneric(12,11, rec(novelties:=true)));
0
gap> Length(C9SubgroupsSymplecticGroupGeneric(12,7^2));
4
gap> Length(C9SubgroupsSymplecticGroupGeneric(12,7^2, rec(all:=false)));
3
gap> Length(C9SubgroupsSymplecticGroupGeneric(12,41));
12
gap> Length(C9SubgroupsSymplecticGroupGeneric(12,41, rec(all:=false)));
8
gap> Length(C9SubgroupsSymplecticGroupGeneric(12,3^3));
6
gap> Length(C9SubgroupsSymplecticGroupGeneric(12,29));
12

#
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,3,11, rec(novelties:=true)));
0
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,3,7^2));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,4,7, rec(novelties:=true)));
0
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,5,7, rec(novelties:=true)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,5,7, rec(novelties:=true, normaliser:=true)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,5,7, rec(novelties:=true, general:=true)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,6,11, rec(novelties:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,6,13, rec(novelties:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,6,31, rec(novelties:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,6,31, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,6,29, rec(novelties:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,6,29));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,6,29, rec(all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,6,29));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,7,3, rec(novelties:=true)));
0
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,7,5, rec(normaliser:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,7,5, rec(general:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,7,31));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,5, rec(novelties:=true)));
0
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,5, rec(normaliser:=true)));
32
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,5, rec(general:=true)));
32
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,7, rec(normaliser:=true)));
12
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,7, rec(general:=true)));
12
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,2^3, rec(general:=true)));
5
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,5^3));
16
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,5^3, rec(all:=false)));
3
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,5^2));
12
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,5^2, rec(all:=false)));
3
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,3, rec(normaliser:=true)));
8
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,3, rec(normaliser:=true, all:=false)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,4, rec(normaliser:=true)));
5
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,3^2, rec(normaliser:=true)));
8
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,8,3^2, rec(normaliser:=true, all:=false)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,8,13, rec(novelties:=true)));
0
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,8,5, rec(normaliser:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,8,5, rec(general:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,8,7, rec(normaliser:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,8,7, rec(general:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,8,2, rec(general:=true)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,9,13, rec(novelties:=true)));
0
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,9,3^3));
3
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,9,5, rec(general:=true)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,9,5, rec(normaliser:=true)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,9,7, rec(general:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(0,9,7, rec(normaliser:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,13, rec(novelties:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,13, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,31, rec(novelties:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,31, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,29, rec(novelties:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,37, rec(novelties:=true)));
8
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,37, rec(novelties:=true, all:=false)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,31));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,31, rec(all:=false)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,37));
12
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,10,37, rec(all:=false)));
3
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,7, rec(novelties:=true)));
8
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,7, rec(novelties:=true, all:=false)));
3
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,11, rec(novelties:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,11, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,13, rec(novelties:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,19, rec(novelties:=true)));
6
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,2, rec(novelties:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,7, rec(special:=true, all:=false)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,7, rec(general:=true, all:=false)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,10,7, rec(normaliser:=true, all:=false)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,17, rec(novelties:=true)));
8
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,17, rec(novelties:=true, all:=false)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,23, rec(novelties:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,23, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,13, rec(novelties:=true)));
4
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,13, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,29));
24
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,29, rec(all:=false)));
6
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,23));
12
gap> Length(C9SubgroupsOrthogonalGroupGeneric(1,12,23, rec(all:=false)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,12,7, rec(novelties:=true)));
2
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,12,7, rec(novelties:=true, all:=false)));
1
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,12,41));
12
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,12,41, rec(all:=false)));
6
gap> Length(C9SubgroupsOrthogonalGroupGeneric(-1,12,11^3));  # slow due to the use of MTX.OrthogonalSign in CM_ClassicalForms
6

#
# Conjugates by NormGOMinusGO lie in GAP's standard groups
gap> NrCheckedMaximals("O-", 8, 25);
13

#
# SOMinusOmega and GOMinusSO are isometries of the form of GAP's Omega
gap> TestIsometriesOutsideOmega := function(epsilon, n, q)
>   local field, O, Q, F, S, G;
>   field := GF(q);
>   O := Omega(epsilon, n, q);
>   Q := InvariantQuadraticForm(O).matrix;
>   F := InvariantBilinearForm(O).matrix;
>   S := SOMinusOmega(epsilon, n, q);
>   Assert(0, RespectsQuadraticForm(Q, S));
>   Assert(0, IsOne(DeterminantMat(S)));
>   Assert(0, FancySpinorNorm(F, field, S) = -1);
>   if IsEvenInt(q) then
>     return;
>   fi;
>   G := GOMinusSO(epsilon, n, q);
>   Assert(0, RespectsQuadraticForm(Q, G));
>   Assert(0, IsOne(-DeterminantMat(G)));
> end;;
gap> for q in [2, 3, 4, 5, 9] do
>   for n in [4, 6, 8] do
>     TestIsometriesOutsideOmega(1, n, q);
>     TestIsometriesOutsideOmega(-1, n, q);
>   od;
>   if IsOddInt(q) then
>     TestIsometriesOutsideOmega(0, 5, q);
>     TestIsometriesOutsideOmega(0, 7, q);
>   fi;
> od;

#
# CM_OvergroupIndex agrees with the overgroups generated by the elements above
gap> OvergroupGenerators := function(type, n, q, option)
>   local gens, epsilon;
>   gens := ShallowCopy(GeneratorsOfGroup(StandardClassicalGroup(type, n, q)));
>   if type = "L" then
>     if option <> "special" then Add(gens, GLMinusSL(n, q)); fi;
>   elif type = "U" then
>     if option <> "special" then Add(gens, GUMinusSU(n, q)); fi;
>     if option = "normaliser" then Add(gens, Z(q ^ 2) * One(gens[1])); fi;
>   elif type = "S" then
>     if option = "normaliser" then Add(gens, NormSpMinusSp(n, q)); fi;
>   else
>     epsilon := Position(["O-", "O", "O+"], type) - 2;
>     Add(gens, SOMinusOmega(epsilon, n, q));
>     if option <> "special" and IsOddInt(q) then
>       Add(gens, GOMinusSO(epsilon, n, q));
>     fi;
>     if option = "normaliser" then
>       Add(gens, Z(q) * One(gens[1]));
>       if IsEvenInt(n) and IsOddInt(q) then
>         Add(gens, NormGOMinusGO(epsilon, n, q));
>       fi;
>     fi;
>   fi;
>   return gens;
> end;;
gap> cases := Cartesian([["L", 3, 4], ["U", 3, 3], ["S", 4, 3], ["O", 5, 3],
>                        ["O+", 6, 3], ["O-", 6, 3], ["O-", 4, 4], ["O+", 6, 4]],
>                       CM_OvergroupOptions);;
gap> Filtered(cases, c -> Size(Group(CallFuncList(OvergroupGenerators, Concatenation(c[1], [c[2]]))))
>   <> CallFuncList(CM_OvergroupIndex, Concatenation(c[1], [c[2]]))
>      * Size(CallFuncList(StandardClassicalGroup, c[1])));
[  ]

#
gap> STOP_TEST("ClassicalMaximals.tst", 0);
