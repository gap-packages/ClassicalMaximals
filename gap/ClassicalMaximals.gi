#
# ClassicalMaximals: Maximal subgroups of classical groups
#
# Code along the lines of [BHR13], [KL90], [HR05] and [HR10].
#
# Implementations
#

BindGlobal("CM_c9lib",
DirectoriesPackageLibrary("ClassicalMaximals", "data/c9lattices"));

# Return whether the generators of G preserve the form given by the record
# formRec, a value of the attribute form: InvariantBilinearForm,
# InvariantQuadraticForm or InvariantSesquilinearForm. A Hermitian form given
# without its field cannot be checked and counts as preserved.
BindGlobal("CM_GeneratorsPreserveForm",
function(G, form, formRec)
    local gens, F, q;

    gens := GeneratorsOfGroup(G);
    F := formRec.matrix;
    if form = InvariantBilinearForm then
        return ForAll(gens, g -> g * F * TransposedMat(g) = F);
    elif form = InvariantQuadraticForm then
        return ForAll(gens, g -> RespectsQuadraticForm(F, g));
    elif not IsBound(formRec.baseDomain) then
        return true;
    fi;

    q := RootInt(Size(formRec.baseDomain), 2);
    return ForAll(gens, g -> g * F * HermitianConjugate(g, q) = F);
end);

# Return S ^ x with the invariant forms of S that S ^ x lacks; x must be an
# isometry or a similarity of them, so S ^ x preserves them too. S ^ x carries
# the forms over only from GAP 4.16 on, and a sesquilinear form only if x is
# defined over the field of S.
BindGlobal("CM_ConjugateWithForms",
function(S, x)
    local H, form;

    H := S ^ x;
    for form in [InvariantBilinearForm, InvariantQuadraticForm,
                 InvariantSesquilinearForm] do
        if not Tester(form)(S) then
            continue;
        fi;

        # checked whether or not S ^ x carried the form over
        Assert(1, CM_GeneratorsPreserveForm(H, form, form(S)));
        if not Tester(form)(H) then
            Setter(form)(H, form(S));
        fi;
    od;

    return H;
end);

# For most classes of subgroups, we have to conjugate the subgroups we
# determined by an element C from the general group, which is not in the
# special (or quasisimple) group, in order to get representatives for all
# conjugacy classes in the special (or quasisimple) group, not only for the
# conjugacy classes in the general group (which are generally larger).
#
# C is an isometry or a similarity of the forms of S.
BindGlobal("ConjugatesInGeneralGroup",
function(S, C, r)
    return Concatenation([S], List([1..r - 1], i -> CM_ConjugateWithForms(S, C ^ i)));
end);

# Options that not every class implements; a class without them would
# silently return its ordinary maximal subgroups instead.
BindGlobal("CM_ClassRestrictedOptions", ["novelties", "special", "general", "normaliser"]);

# <implemented> maps each of CM_ClassRestrictedOptions to the classes
# implementing it for one type.
BindGlobal("CM_CheckImplementedOptions",
function(opts, implemented)
    local name;

    for name in CM_ClassRestrictedOptions do
        if not IsBound(opts.(name)) or not opts.(name) then
            continue;
        fi;
        if not IsSubset(implemented.(name), opts.classes) then
            ErrorNoReturn("option <", name, "> is implemented only for classes ",
                          implemented.(name));
        fi;
    od;
end);

BindGlobal("CM_OvergroupOptions", ["special", "general", "normaliser"]);

# Return |X : G| for the quasisimple group G of <type> (as for
# ClassicalMaximalsGeneric) and the group X of the option <option>: SO for
# "special", GL, GU or GO for "general", the conformal group for
# "normaliser". As in Magma, each option implies the ones before it, so an
# option without effect for <type> gives the X of the one before it.
#
# The normaliser in X of a subgroup H of G with N_G(H) = H then has order
# |H| * |X : G| / c, where c is the number of G-classes that X fuses with
# the class of H.
BindGlobal("CM_OvergroupIndex",
function(type, n, q, option)
    local indices;

    if type = "L" then
        indices := [1, q - 1, q - 1];
    elif type = "U" then
        indices := [1, q + 1, q ^ 2 - 1];
    elif type = "S" then
        indices := [1, 1, q - 1];
    elif IsOddInt(n) then
        # GO = SO x <-I>; a scalar a has multiplier a ^ 2
        indices := [2, 4, 2 * (q - 1)];
    elif IsOddInt(q) then
        indices := [2, 4, 4 * (q - 1)];
    else
        # SO = GO in characteristic 2
        indices := [2, 2, 2 * (q - 1)];
    fi;
    return indices[Position(CM_OvergroupOptions, option)];
end);

# Return the strongest of the options in CM_OvergroupOptions set in <opts>,
# or fail if none is set; it is the <overgroup> argument of the
# constructions.
BindGlobal("CM_OvergroupOption",
function(opts)
    local set;

    set := Filtered(CM_OvergroupOptions, name -> IsBound(opts.(name)) and opts.(name));
    if IsEmpty(set) then
        return fail;
    fi;
    return Last(set);
end);

InstallGlobalFunction(ClassicalMaximalsGeneric,
function(type, n, q, opts...)

    if Length(opts) = 0 then
        opts := rec(classes := [1..9]);
    elif Length(opts) = 1 and IsList(opts[1]) then
        opts := rec(classes := ShallowCopy(opts[1]));
    elif Length(opts) = 1 and IsRecord(opts[1]) then
        opts := ShallowCopy(opts[1]);
        if not IsBound(opts.classes) then opts.classes := [1..9]; fi;
    else
        ErrorNoReturn("only one optional argument allowed: ",
                      "must be a list or record");
    fi;
    if not IsSubset([1..9], opts.classes) then
        ErrorNoReturn("<classes> must be a subset of [1..9]");
    fi;

    if type = "L" then
        return MaximalSubgroupClassRepsSpecialLinearGroup(n, q, opts);
    elif type = "U" then
        return MaximalSubgroupClassRepsSpecialUnitaryGroup(n, q, opts);
    elif type = "S" then
        return MaximalSubgroupClassRepsSymplecticGroup(n, q, opts);
    elif type = "O-" then
        return MaximalSubgroupClassRepsOrthogonalGroup(-1, n, q, opts);
    elif type = "O" then
        return MaximalSubgroupClassRepsOrthogonalGroup(0, n, q, opts);
    elif type = "O+" then
        return MaximalSubgroupClassRepsOrthogonalGroup(1, n, q, opts);
    fi;
    ErrorNoReturn("Type must be in ['L', 'U', 'S', 'O-', 'O', 'O+']");
end);

# Return an element of GL(n, q) \ SL(n, q).
InstallGlobalFunction("GLMinusSL",
function(n, q)
    local F, result;
    F := GF(q);
    result := IdentityMat(n, F);
    result[1, 1] := Z(q);
    return ImmutableMatrix(F, result);
end);

BindGlobal("C1SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local all, overgroup;
    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);
    if all then
        return List([1..n-1], k -> SLStabilizerOfSubspace(n, q, k, overgroup));
    else
        return List([1..QuoInt(n, 2)], k -> SLStabilizerOfSubspace(n, q, k, overgroup));
    fi;
end);

BindGlobal("C2SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local t, divisors, result, overgroup;
    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    overgroup := CM_OvergroupOption(opts);
    divisors := List(DivisorsInt(n));
    RemoveSet(divisors, 1);
    result := [];
    for t in divisors do
        # not maximal or considered in class C_1 or C_8 by Proposition
        # 2.3.6 of [BHR13]
        if (n > 2 and t = n and q <= 4) or (t = n / 2 and q = 2) then
            continue;  
        fi;
        Add(result, ImprimitivesMeetSL(n, q, t, overgroup));
    od;
    return result;
end);

BindGlobal("C3SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local overgroup;
    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    overgroup := CM_OvergroupOption(opts);
    return List(PrimeDivisors(n), s -> GammaLMeetSL(n, q, s, overgroup));
end);

BindGlobal("C4SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local divisorListOfn, result, n1, numberOfConjugates, generatorGLMinusSL,
    tensorProductSubgroup, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true 

    divisorListOfn := List(DivisorsInt(n));
    Remove(divisorListOfn, 1);
    divisorListOfn := Filtered(divisorListOfn, x -> x < n / x);
    # Cf. Proposition 2.3.22 in [BHR13]
    if q = 2 and 2 in divisorListOfn then
        RemoveSet(divisorListOfn, 2);
    fi;
    result := [];
    
    generatorGLMinusSL := GLMinusSL(n, q);
    for n1 in divisorListOfn do
        tensorProductSubgroup := TensorProductStabilizerInSL(n1, QuoInt(n, n1), q,
                                                             CM_OvergroupOption(opts));
        # Cf. Tables 3.5.A and 3.5.G in [KL90]
        if all then
            numberOfConjugates := Gcd([q - 1, n1, QuoInt(n, n1)]);
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(tensorProductSubgroup, 
                                               generatorGLMinusSL,
                                               numberOfConjugates));
    od;

    return result;
end);

BindGlobal("C5SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local factorisation, p, e, generatorGLMinusSL, primeDivisorsOfe,
    degreeOfExtension, f, subfieldGroup, numberOfConjugates, result, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    generatorGLMinusSL := GLMinusSL(n, q);
    primeDivisorsOfe := PrimeDivisors(e);

    result := [];
    for degreeOfExtension in primeDivisorsOfe do
        f := QuoInt(e, degreeOfExtension);
        subfieldGroup := SubfieldSL(n, p, e, f, CM_OvergroupOption(opts));
        # Cf. Tables 3.5.A and 3.5.G in [KL90]
        if all then
            numberOfConjugates := Gcd(n, QuoInt(q - 1, p ^ f - 1));
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(subfieldGroup, 
                                                generatorGLMinusSL, 
                                                numberOfConjugates));
    od;

    return result;
end);

BindGlobal("C6SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local factorisationOfq, p, e, factorisationOfn, r, m, result,
    generatorGLMinusSL, numberOfConjugates, extraspecialNormalizerSubgroup,
    all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    result := [];
    if not IsPrimePowerInt(n) then
        return result;
    fi;
    
    factorisationOfq := PrimePowersInt(q);
    p := factorisationOfq[1];
    e := factorisationOfq[2];
    factorisationOfn := PrimePowersInt(n);
    r := factorisationOfn[1];
    m := factorisationOfn[2];
    generatorGLMinusSL := GLMinusSL(n, q);

    # Cf. Table 4.6.B and the corresponding definition in [KL90]
    if IsOddInt(r) then
        if IsOddInt(e) and e = OrderMod(p, r) then
            extraspecialNormalizerSubgroup := ExtraspecialNormalizerInSL(r, m, q,
                                                                         CM_OvergroupOption(opts));
            # Cf. Tables 3.5.A and 3.5.G in [KL90]
            if all then
                numberOfConjugates := Gcd(n, q - 1);
                if n = 3 and ((q - 4) mod 9 = 0 or (q - 7) mod 9 = 0) then
                    numberOfConjugates := 1;
                fi;
            else
                numberOfConjugates := 1;
            fi;
            Append(result, ConjugatesInGeneralGroup(extraspecialNormalizerSubgroup,
                                                    generatorGLMinusSL, 
                                                    numberOfConjugates)); 
        fi;
    elif m >= 2 then
        # n = 2 ^ m >= 4
        if e = 1 and (q - 1) mod 4 = 0 then
            extraspecialNormalizerSubgroup := ExtraspecialNormalizerInSL(2, m, q,
                                                                         CM_OvergroupOption(opts));
            # Cf. Tables 3.5.A and 3.5.G in [KL90]
            if all then
                numberOfConjugates := Gcd(n, q - 1);
                if n = 4 and (q - 5) mod 8 = 0 then
                    numberOfConjugates := 2;
                fi;
            else
                numberOfConjugates := 1;
            fi;
            Append(result, ConjugatesInGeneralGroup(extraspecialNormalizerSubgroup,
                                                    generatorGLMinusSL, 
                                                    numberOfConjugates));
        fi;
    else
        # n = 2
        if e = 1 and (q - 1) mod 2 = 0 then
            extraspecialNormalizerSubgroup := ExtraspecialNormalizerInSL(2, 1, q,
                                                                         CM_OvergroupOption(opts));
            if all and ((q - 1) mod 8 = 0 or (q - 7) mod 8 = 0) then
                # Cf. Tables 3.5.A and 3.5.G in [KL90]
                numberOfConjugates := Gcd(n, q - 1);
                Append(result, ConjugatesInGeneralGroup(extraspecialNormalizerSubgroup,
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, extraspecialNormalizerSubgroup);
            fi;
        fi;
    fi;

    return result;
end);

BindGlobal("C7SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local m, t, factorisationOfn, factorisationOfnExponents, highestPowern,
    result, divisorsHighestPowern, numberOfConjugates, tensorInducedSubgroup, 
    generatorGLMinusSL, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    result := [];
    generatorGLMinusSL := GLMinusSL(n, q);
    factorisationOfn := PrimePowersInt(n);
    # get all exponents of prime factorisation of n
    factorisationOfnExponents := factorisationOfn{Filtered([1..Length(factorisationOfn)], 
                                                  IsEvenInt)};
    # n can be written as k ^ highestPowern with k an integer and highestPowern
    # maximal with this property
    highestPowern := Gcd(factorisationOfnExponents);
    
    divisorsHighestPowern := DivisorsInt(highestPowern);

    for t in divisorsHighestPowern{[2..Length(divisorsHighestPowern)]} do
        m := RootInt(n, t);
        if m < 3 then
            continue;
        fi;
        tensorInducedSubgroup := TensorInducedDecompositionStabilizerInSL(m, t, q,
                                                                          CM_OvergroupOption(opts));
        # Cf. Tables 3.5.A and 3.5.G in [KL90]
        if all then
            numberOfConjugates := Gcd(q - 1, m ^ (t - 1));
            if m mod 4 = 2 and t = 2 and q mod 4 = 3 then
                numberOfConjugates := Gcd(q - 1, m) / 2;
            fi;
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(tensorInducedSubgroup,
                                                generatorGLMinusSL, 
                                                numberOfConjugates));
    od;

    return result;
end);

BindGlobal("C8SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local factorisation, p, e, result, generatorGLMinusSL, symplecticSubgroup,
    numberOfConjugatesSymplectic, unitarySubgroup, numberOfConjugatesUnitary,
    orthogonalSubgroup, numberOfConjugatesOrthogonal, epsilon, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    result := [];
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    generatorGLMinusSL := GLMinusSL(n, q);

    if IsEvenInt(n) then
        symplecticSubgroup := SymplecticNormalizerInSL(n, q, CM_OvergroupOption(opts));
        # Cf. Tables 3.5.A and 3.5.G in [KL90]
        if all then
            numberOfConjugatesSymplectic := Gcd(q - 1, QuoInt(n, 2));
        else
            numberOfConjugatesSymplectic := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(symplecticSubgroup, 
                                                generatorGLMinusSL,
                                                numberOfConjugatesSymplectic));
    fi;

    if IsEvenInt(e) then
        unitarySubgroup := UnitaryNormalizerInSL(n, q, CM_OvergroupOption(opts));
        # Cf. Tables 3.5.A and 3.5.G in [KL90]
        if all then
            numberOfConjugatesUnitary := Gcd(p ^ QuoInt(e, 2) - 1, n);
        else
            numberOfConjugatesUnitary := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(unitarySubgroup,
                                                generatorGLMinusSL,
                                                numberOfConjugatesUnitary));
    fi;

    if IsOddInt(q) then
        if IsOddInt(n) then
            orthogonalSubgroup := OrthogonalNormalizerInSL(0, n, q, CM_OvergroupOption(opts));
            # Cf. Tables 3.5.A and 3.5.G in [KL90]
            if all then
                numberOfConjugatesOrthogonal := Gcd(q - 1, n);
            else
                numberOfConjugatesOrthogonal := 1;
            fi;
            Append(result, ConjugatesInGeneralGroup(orthogonalSubgroup,
                                                    generatorGLMinusSL,
                                                    numberOfConjugatesOrthogonal));
        else
            # Cf. Tables 3.5.A and 3.5.G in [KL90]
            if all then
                numberOfConjugatesOrthogonal := QuoInt(Gcd(q - 1, n), 2);
            else
                numberOfConjugatesOrthogonal := 1;
            fi;
            for epsilon in [1, -1] do
                orthogonalSubgroup := OrthogonalNormalizerInSL(epsilon, n, q,
                                                               CM_OvergroupOption(opts));
                Append(result, ConjugatesInGeneralGroup(orthogonalSubgroup,
                                                        generatorGLMinusSL,
                                                        numberOfConjugatesOrthogonal));
            od;
        fi;
    fi;

    return result;
end);

BindGlobal("C9SubgroupsSpecialLinearGroupGeneric",
function(n, q, opts...)
    local all, novelties, special, general, normaliser, result, factorisation,
          p, e, generatorGLMinusSL, LR, S, size, numberOfConjugates;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    novelties := IsBound(opts.novelties) and opts.novelties;  # default to false
    special := IsBound(opts.special) and opts.special;  # default to false
    general := IsBound(opts.general) and opts.general;  # default to false
    normaliser := IsBound(opts.normaliser) and opts.normaliser;  # default to false
    # the normaliser of SL(n, q) in GL(n, q) is GL(n, q)
    if normaliser then general := true; fi;

    result := [];
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    generatorGLMinusSL := GLMinusSL(n, q);

    if n = 2 then
        if novelties then return result; fi;
        if (e = 1 and p mod 5 in [1, 4]) or
           (e = 2 and p <> 2 and p mod 5 in [2, 3]) then
            # 2.A5
            LR := ReadAsFunction(Filename(CM_c9lib, "sl25d2.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            size := 120;
            SetSize(S[1], size);
            if all then
                numberOfConjugates := 2;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 3 then
        if novelties then return result; fi;
        if (e = 1 and p <> 2 and p mod 7 in [1, 2, 4]) then
            # L27
            LR := ReadAsFunction(Filename(CM_c9lib, "l27d3.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if general then
                size := (q - 1) * 168;
            else
                size := Gcd(q - 1, 3) * 168;
            fi;
            SetSize(S[1], size);
            if all then
                numberOfConjugates := Gcd(p - 1, 3);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 3 = 1 and p mod 5 in [1, 4]) or
           (e = 2 and p <> 3 and p mod 5 in [2, 3]) then
            # 3.A6
            LR := ReadAsFunction(Filename(CM_c9lib, "3a6d3.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if general then
                size := (q - 1) * 360;
            else
                size := 1080;
            fi;
            SetSize(S[1], size);
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 4 then
        if (e = 1 and p <> 2 and p mod 7 in [1, 2, 4]) then
            if novelties then
                # 2.L27
                LR := ReadAsFunction(Filename(CM_c9lib, "sl27d4.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not general then
                    size := Gcd(q - 1, 4) * 168;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := Gcd(q - 1, 4);
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGLMinusSL,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            else
                # 2.A7
                LR := ReadAsFunction(Filename(CM_c9lib, "2a7d4.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not general then
                    size := Gcd(q - 1, 4) * 2520;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := Gcd(q - 1, 4);
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGLMinusSL,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
        fi;
        if novelties then return result; fi;
        if (e = 1 and p mod 6 = 1) then
            # 2.U42
            LR := ReadAsFunction(Filename(CM_c9lib, "2u42d4.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 4) * 25920;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 4);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 2 then
            # A7
            LR := ReadAsFunction(Filename(CM_c9lib, "2a7d4.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := 2520;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
        fi;
    elif n = 5 then
        if (novelties and q = 3) or
           (not novelties and e = 1 and p > 3 and p mod 11 in [1, 3, 4, 5, 9]) then
            # L2_11
            LR := ReadAsFunction(Filename(CM_c9lib, "l211d5.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 5) * 660;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 5);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if novelties then return result; fi;
        if (e = 1 and p mod 6 = 1) then
            # U42
            LR := ReadAsFunction(Filename(CM_c9lib, "u42d5.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 5) * 25920;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 5);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 3 then
            # M11
            LR := ReadAsFunction(Filename(CM_c9lib, "m11d11.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := 7920;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
            if all then
                S := Group(MTX.Generators(DualGModule(
                     GModuleByMats(GeneratorsOfGroup(S[1]),
                     GF(3)))));
                if not general then
                    size := 7920;
                    SetSize(S, size);
                fi;
                Add(result, S);
            fi;
        fi;
    elif n = 6 then
        if novelties then
            if (e = 1 and p mod 24 in [7, 13]) then
                # 6.L3_4
                LR := ReadAsFunction(Filename(CM_c9lib, "6l34d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not general then
                    size := 120960;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := 3;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGLMinusSL,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            if (e = 1 and p mod 24 in [1, 7]) or
               (e = 2 and p mod 24 in [5, 11, 13, 19]) then
                # 6.A6
                LR := ReadAsFunction(Filename(CM_c9lib, "6a6d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not general then
                    size := 2160;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := 6;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGLMinusSL,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            if (e = 1 and p mod 24 in [1, 7, 13, 19]) then
                # 3.A6
                LR := ReadAsFunction(Filename(CM_c9lib, "3a6d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not general then
                    if p mod 24 in [1, 19] then
                        size := 4320;
                    else
                        size := 2160;
                    fi;
                    SetSize(S[1], size);
                fi;
                if all then
                    if p mod 24 in [1, 19] then
                        numberOfConjugates := 6;
                    else
                        numberOfConjugates := 3;
                    fi;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGLMinusSL,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            return result;
        fi;
        if (e = 1 and p <> 3 and p mod 11 in [1, 3, 4, 5, 9]) then
            # 2.L2_11 in 2.M12 for p = 3
            LR := ReadAsFunction(Filename(CM_c9lib, "sl211d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 6) * 660;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 6);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        elif q = 3 then
            # 2.M12
            LR := ReadAsFunction(Filename(CM_c9lib, "2m12d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := 190080;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 2;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 12 in [1, 7]) then
            # 6_1.U4_3 (p mod 12 = 7) or 6_1.U4_3.2_2 (p mod 12 = 1)
            LR := ReadAsFunction(Filename(CM_c9lib, "6au43d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                if p mod 12 = 1 then
                    size := 39191040;
                else
                    size := 19595520;
                fi;
                SetSize(S[1], size);
            fi;
            if all then
                if p mod 12 = 1 then
                    numberOfConjugates := 6;
                else
                    numberOfConjugates := 3;
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 24 in [1, 19]) then
            # 6.L3_4.2_1
            LR := ReadAsFunction(Filename(CM_c9lib, "6l34d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := 241920;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 6;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 24 in [1, 7]) or
           (e = 2 and p mod 24 in [5, 11, 13, 19]) then
            # 6.A7
            LR := ReadAsFunction(Filename(CM_c9lib, "6a7d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := 15120;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                numberOfConjugates := 6;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if IsOddInt(q) then
            S := AlmostSimpleDefiningCharacteristic_l3qdim6(q, opts);
            if not general then
                size := 2 * SizeSL(3, q);
                SetSize(S, size);
            fi;
            if all then
                numberOfConjugates := 2;
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
    elif n = 7 then
        if novelties then return result; fi;
        if (e = 1 and p mod 4 = 1) then
            # U33
            LR := ReadAsFunction(Filename(CM_c9lib, "u33d7b.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 7) * 6048;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 7);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 8 then
        if novelties then return result; fi;
        if (e = 1 and p mod 20 in [1, 9]) or
           (e = 2 and p mod 20 in [3, 7, 13, 17]) then
            # 4_1.L3_4 if q mod 16 <> 1 or 4_1.L3_4.2_3 if q mod 16 = 1
            LR := ReadAsFunction(Filename(CM_c9lib, "4al34d8.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                if (e = 1 and p mod 80 in [9, 21, 29, 41, 61, 69]) then
                    size := Gcd(q - 1, 8) * SizePSL(3, 4);
                elif (e = 1 and p mod 80 in [1, 49]) then
                    size := 8 * SizePSL(3, 4) * 2;
                elif (e = 2 and (p mod 80 in [3, 13, 27, 37] or
                                 p mod 80 in [43, 53, 67, 77])) then
                    size := 8 * SizePSL(3, 4);
                elif (e = 2 and (p mod 80 in [7, 17, 23, 33] or
                                 p mod 80 in [73, 63, 57, 47])) then
                    size := 8 * SizePSL(3, 4) * 2;
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                if q mod 16 = 1 then
                    numberOfConjugates := 8;
                else
                    numberOfConjugates := QuoInt(Gcd(q - 1, 8), 2);
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if q = 5 then
            # 4_1.L3_4 once
            LR := ReadAsFunction(Filename(CM_c9lib, "4al34d8.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := 80640;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 2;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 9 then
        if novelties then return result; fi;
        if (e = 1 and p mod 19 in [1, 4, 5, 6, 7, 9, 11, 16, 17]) then
            # L2_19
            LR := ReadAsFunction(Filename(CM_c9lib, "l219d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 9) * 3420;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 9);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 3 = 1 and p mod 5 in [2, 3]) then
            # 3.A6.2_3
            # TODO is this subgroup really maximal?
            # see Proposition 6.2.2 in [BHR13]
            LR := ReadAsFunction(Filename(CM_c9lib, "3a6d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 9) * 720;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 9);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 7 then
            # 3.A7
            LR := ReadAsFunction(Filename(CM_c9lib, "3a7d15b.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            S := Filtered(S, s -> DimensionOfMatrixGroup(s) = 9);
            if not general then
                size := 7560;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        # (3.)L3_q^2(.3).2
        S := AlmostSimpleDefiningCharacteristic_l3q2dim9l(q, opts);
        if not general then
            if q mod 3 = 0 then
                size := SizePSL(3, q^2) * 2;
            elif q mod 3 = 2 then
                size := SizePSL(3, q^2) * 6;
            elif q mod 9 = 1 then
                size := SizeSL(3, q^2) * 6;
            elif q mod 9 in [4, 7] then
                size := SizeSL(3, q^2) * 6;
            fi;
            SetSize(S, size);
        fi;
        if all then
            numberOfConjugates := Gcd(q - 1, 3);
            Append(result, ConjugatesInGeneralGroup(S,
                                                    generatorGLMinusSL,
                                                    numberOfConjugates));
        else
            Add(result, S);
        fi;
    elif n = 10 then
        if novelties then
            if (e = 1 and p <> 2 and p mod 28 in [1, 2, 9, 11, 15, 23, 25]) then
                # 2.L34 (p = 11, 15, 23 mod 28) or 2.L34.2 otherwise
                LR := ReadAsFunction(Filename(CM_c9lib, "2l34d10.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not general then
                    if p mod 28 in [11, 15, 23] then
                        size := QuoInt(Gcd(q - 1, 10), 2) * 40320;
                    else
                        size := Gcd(q - 1, 10) * 40320;
                    fi;
                    SetSize(S[1], size);
                fi;
                if all then
                    if p mod 28 in [1, 9, 25] then
                        numberOfConjugates := Gcd(q - 1, 10);
                    else
                        numberOfConjugates := QuoInt(Gcd(q - 1, 10), 2);
                    fi;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGLMinusSL,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            return result;
        fi;
        if (e = 1 and p mod 19 in [1, 4, 5, 6, 7, 9, 11, 16, 17]) then
            # SL2_19
            LR := ReadAsFunction(Filename(CM_c9lib, "sl219d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 10) * 3420;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 10);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 8 in [1, 3]) then
            # 2.M12 (p = 3 mod 8) or 2.M12.2 (p = 1 mod 8)
            LR := ReadAsFunction(Filename(CM_c9lib, "2m12d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                if p mod 8 = 3 then
                    size := Gcd(q - 1, 10) * 95040;
                else
                    size := Gcd(q - 1, 10) * 190080;
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                if p mod 8 = 1 then
                    numberOfConjugates := Gcd(q - 1, 10);
                else
                    numberOfConjugates := QuoInt(Gcd(q - 1, 10), 2);
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if (e = 1 and p mod 28 in [1, 2, 9, 11, 15, 23, 25]) then
            # 2.M22 (p = 11, 15, 23 mod 28) or 2.M22.2 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "2m22d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                if p mod 28 in [11, 15, 23] then
                    size := Gcd(q - 1, 10) * 443520;
                else
                    size := Gcd(q - 1, 10) * 887040;
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                if p mod 28 in [1, 2, 9, 25] then
                    numberOfConjugates := Gcd(q - 1, 10);
                else
                    numberOfConjugates := QuoInt(Gcd(q - 1, 10), 2);
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if p >= 5 then
            S := AlmostSimpleDefiningCharacteristic_l3qdim10(q, opts);
            if not general then
                size := Gcd(q - 1, 10) * SizePSL(3, q) * Gcd(q - 1, 3);
                SetSize(S, size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 10);
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
        if p >= 3 then
            S := AlmostSimpleDefiningCharacteristic_l4qdim10(q, opts);
            if not general then
                size := Gcd(q - 1, 10) * SizePSL(4, q) * QuoInt(Gcd(q - 1, 4), 2);
                SetSize(S, size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 5);
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
        S := AlmostSimpleDefiningCharacteristic_l5qdim10(q, opts);
        if not general then
            size := Gcd(q - 1, 2) * SizeSL(5, q);
            SetSize(S, size);
        fi;
        if all then
            numberOfConjugates := Gcd(q - 1, 2);
            Append(result, ConjugatesInGeneralGroup(S,
                                                    generatorGLMinusSL,
                                                    numberOfConjugates));
        else
            Add(result, S);
        fi;
    elif n = 11 then
        if novelties then
            if q = 2 then
                # L2_23
                LR := ReadAsFunction(Filename(CM_c9lib, "l223d11.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                size := SizePSL(2, 23);
                SetSize(S[1], size);
                Add(result, S[1]);
            fi;
            return result;
        fi;
        if (e = 1 and p mod 3 = 1) then
            # U52
            LR := ReadAsFunction(Filename(CM_c9lib, "u52d11.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 11) * SizeSU(5, 2);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 11);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 23 in [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] and p <> 2) then
            # L2_23
            LR := ReadAsFunction(Filename(CM_c9lib, "l223d11.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 11) * 6072;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 11);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 2 then
            # M24
            LR := ReadAsFunction(Filename(CM_c9lib, "m24d23.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := 244823040;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            Add(result, S[1]);
            Add(result, S[2]);
        fi;
    elif n = 12 then
        if novelties then
            if (e = 1 and p mod 3 = 1 and p mod 5 in [1, 4]) or
               (e = 2 and p mod 5 in [2, 3] and p > 3) then
                # 6A6
                LR := ReadAsFunction(Filename(CM_c9lib, "6a6d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not general then
                    size := Gcd(q - 1, 12) * 360;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := Gcd(q - 1, 12);
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGLMinusSL,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            return result;
        fi;
        if (e = 1 and p mod 23 in [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] and p <> 2) then
            # 2.L2_23
            LR := ReadAsFunction(Filename(CM_c9lib, "sl223d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 12) * 6072;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 12);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 3 = 1) then
            # 6.Suz
            LR := ReadAsFunction(Filename(CM_c9lib, "6suzd12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not general then
                size := Gcd(q - 1, 12) * 448345497600;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q - 1, 12);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 49 then
            # 12.L3_4
            S := ReadAsFunction(Filename(CM_c9lib, "12bl34d12f49.g"))();
            if general then
                S := Group(Concatenation(GeneratorsOfGroup(S),
                                         [Z(q) * IdentityMat(n, Integers)]));
            fi;
            if not general then
                size := 241920;
            else
                size := 967680;
            fi;
            SetSize(S, size);
            if all then
                numberOfConjugates := 12;
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGLMinusSL,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
    fi;
    return result;
end);

# Return the intersections with SL(n, q) of the novelty maximal subgroups of
# almost simple groups with socle PSL(n, q), in the classes opts.classes, as
# in Magma's ClassicalMaximals; with an overgroup option, their normalisers
# instead. They are the subgroups that the tables in Chapter 8 of [BHR13]
# list as maximal only in extensions of PSL(n, q).
BindGlobal("NoveltiesSpecialLinearGroup",
function(n, q, opts)
    local overgroup, e, result, k;

    overgroup := CM_OvergroupOption(opts);
    e := PrimePowersInt(q)[2];
    result := [];

    if 1 in opts.classes then
        # the graph automorphism swaps the stabilizers of a k-space and of an
        # (n - k)-space
        for k in [1..QuoInt(n - 1, 2)] do
            Add(result, SLStabilizerOfIncidentSubspaces(n, q, k, overgroup));
            Add(result, SLStabilizerOfComplementarySubspaces(n, q, k, overgroup));
        od;
    fi;

    if 2 in opts.classes then
        if n = 2 and q in [7, 9, 11] then
            Add(result, ImprimitivesMeetSL(2, q, 2, overgroup));
        elif n = 4 and q = 3 then
            Add(result, ImprimitivesMeetSL(4, q, 2, overgroup));
        elif n = 4 and q = 5 then
            Add(result, ImprimitivesMeetSL(4, q, 4, overgroup));
        fi;
    fi;

    if 3 in opts.classes then
        if (n = 2 and q in [7, 9]) or (n = 3 and q = 4) then
            Add(result, GammaLMeetSL(n, q, n, overgroup));
        fi;
    fi;

    if 6 in opts.classes then
        if n = 2 and e = 1 and q mod 40 in [11, 19, 21, 29] then
            Add(result, ExtraspecialNormalizerInSL(2, 1, q, overgroup));
        fi;
    fi;

    if 9 in opts.classes then
        Append(result, C9SubgroupsSpecialLinearGroupGeneric(n, q, opts));
    fi;

    return result;
end);

InstallGlobalFunction(MaximalSubgroupClassRepsSpecialLinearGroup,
function(n, q, opts...)
    local maximalSubgroups, factorisation, p, e;

    if Length(opts) = 0 then
        opts := rec(classes := [1..9]);
    elif Length(opts) = 1 and IsList(opts[1]) then
        opts := rec(classes := ShallowCopy(opts[1]));
    elif Length(opts) = 1 and IsRecord(opts[1]) then
        opts := ShallowCopy(opts[1]);
        if not IsBound(opts.classes) then opts.classes := [1..9]; fi;
    else
        ErrorNoReturn("only one optional argument allowed: ",
                      "must be a list or record");
    fi;
    if not IsSubset([1..9], opts.classes) then
        ErrorNoReturn("<classes> must be a subset of [1..9]");
    fi;
    # classes implementing each option; special has no effect for SL
    CM_CheckImplementedOptions(opts, rec(novelties := [1..9], special := [1..9],
                                         general := [1..9], normaliser := [1..9]));

    maximalSubgroups := [];

    if (n = 2 and q <= 3) then
        Error("SL(2, 2) and SL(2, 3) are soluble");
    fi;

    if IsBound(opts.novelties) and opts.novelties then
        return NoveltiesSpecialLinearGroup(n, q, opts);
    fi;
 
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
 
    if 1 in opts.classes then
        # Class C1 subgroups ######################################################
        # Cf. Propositions 3.1.2 (n = 2), 3.2.1 (n = 3), 3.3.1 (n = 4), 
        #                  3.4.1 (n = 5), 3.5.1 (n = 6), 3.6.1 (n = 7), 
        #                  3.7.1 (n = 8), 3.8.1 (n = 9), 3.9.1 (n = 10), 
        #                  3.10.1 (n = 11), 3.11.1 (n = 12) in [BHR13]
        Append(maximalSubgroups, C1SubgroupsSpecialLinearGroupGeneric(n, q, opts));
    fi;

    if 2 in opts.classes then
        # Class C2 subgroups ######################################################
        if not n in [2, 4] then
            # Cf. Propositions 3.2.2 (n = 3), 3.4.2 (n = 5), 
            #                  3.5.2, 3.5.3, 3.5.4 (all n = 6), 3.6.2 (n = 7),
            #                  3.7.2, 3.7.3, 3.7.4 (all n = 8), 3.8.2 (n = 9),
            #                  3.9.2, 3.9.3, 3.9.4 (all n = 10), 3.10.2 (n = 11),
            #                  3.11.2, 3.11.3, 3.11.4, 3.11.5, 3.11.6 (all n = 12) in [BHR13]
            # The exceptions mentioned in these propositions are all general
            # exceptions and are dealt with directly in the function
            # C2SubgroupsSpecialLinearGroupGeneric
            Append(maximalSubgroups, C2SubgroupsSpecialLinearGroupGeneric(n, q, opts));
        elif n = 2 then
            # Cf. Lemma 3.1.3 and Theorem 6.3.10 in [BHR13]
            if not q in [5, 7, 9, 11] then
                Add(maximalSubgroups, ImprimitivesMeetSL(2, q, 2, CM_OvergroupOption(opts)));
            fi;
        else
            # n = 4

            # Cf. Proposition 3.3.2 in [BHR13]
            if q >= 7 then
                Add(maximalSubgroups, ImprimitivesMeetSL(4, q, 4, CM_OvergroupOption(opts)));
            fi;
            # Cf. Proposition 3.3.3 in [BHR13]
            if q > 3 then
                Add(maximalSubgroups, ImprimitivesMeetSL(4, q, 2, CM_OvergroupOption(opts)));
            fi;
        fi;
    fi;

    if 3 in opts.classes then
        # Class C3 subgroups ######################################################
        # Cf. Propositions 3.3.4 (n = 4), 3.4.3 (n = 5), 3.5.5 (n = 6), 
        #                  3.6.3 (n = 7), 3.7.5 (n = 8), 3.8.3 (n = 9),
        #                  3.9.5 (n = 10), 3.10.3 (n = 11), 3.11.7 (n = 12) in [BHR13]
        if not n in [2, 3] then
            Append(maximalSubgroups, C3SubgroupsSpecialLinearGroupGeneric(n, q, opts));
        elif n = 2 then
            # Cf. Lemma 3.1.4 and Theorem 6.3.10 in [BHR13]
            if not q in [7, 9] then
                Append(maximalSubgroups, C3SubgroupsSpecialLinearGroupGeneric(2, q, opts));
            fi;
        else 
            # n = 3

            # Cf. Proposition 3.2.3 in [BHR13]
            if q <> 4 then
                Append(maximalSubgroups, C3SubgroupsSpecialLinearGroupGeneric(3, q, opts));
            fi;
        fi;
    fi;

    if 4 in opts.classes then
        # Class C4 subgroups ######################################################
        # Cf. Propositions 3.5.6 (n = 6), 3.7.7 (n = 8), 3.9.6 (n = 10), 
        #                  3.11.8 (n = 12) in [BHR13]
        # For all other n, class C4 is empty.
        Append(maximalSubgroups, C4SubgroupsSpecialLinearGroupGeneric(n, q, opts));
    fi;

    if 5 in opts.classes then
        # Class C5 subgroups ######################################################
        # Cf. Propositions 3.2.4 (n = 3), 3.3.5 (n = 4), 3.4.3 (n = 5), 
        #                  3.5.7 (n = 6), 3.6.3 (n = 7), 3.7.8 (n = 8),
        #                  3.8.4 (n = 9), 3.9.7 (n = 10), 3.10.3 (n = 11),
        #                  3.11.9 (n = 12) in [BHR13]
        if n <> 2 then
            Append(maximalSubgroups, C5SubgroupsSpecialLinearGroupGeneric(n, q, opts));
        else
            # n = 2

            # Cf. Lemma 3.1.5 in [BHR13]
            if p <> 2 or not IsPrimeInt(e) then
                Append(maximalSubgroups, C5SubgroupsSpecialLinearGroupGeneric(2, q, opts));
            fi;
        fi;
    fi;

    if 6 in opts.classes then
        # Class C6 subgroups ######################################################
        # Cf. Lemma 3.1.6 (n = 2) and Propositions 3.2.5 (n = 3), 3.3.6 (n = 4),
        #                                          3.4.3 (n = 5), 3.6.3 (n = 7),
        #                                          3.7.9 (n = 8), 3.8.5 (n = 9), 
        #                                          3.10.3 (n = 11) in [BHR13]
        # For all other n, class C6 is empty.

        # Cf. Theorem 6.3.10 in [BHR13]
        if n <> 2 or not q mod 40 in [11, 19, 21, 29] then 
            Append(maximalSubgroups, C6SubgroupsSpecialLinearGroupGeneric(n, q, opts));
        fi;
    fi;

    if 7 in opts.classes then
        # Class C7 subgroups ######################################################
        # Cf. Proposition 3.8.6 (n = 9) in [BHR13]
        # For all other n, class C7 is empty.
        Append(maximalSubgroups, C7SubgroupsSpecialLinearGroupGeneric(n, q, opts));
    fi;

    if 8 in opts.classes then
        # Class C8 subgroups ######################################################
        # Cf. Lemma 3.1.1 (n = 2) and Propositions 3.2.6 (n = 3), 3.3.7 (n = 4),
        #                                          3.4.3 (n = 5), 3.5.8 (n = 6),
        #                                          3.6.3 (n = 7), 3.7.11 (n = 8),
        #                                          3.8.7 (n = 9), 3.9.8 (n = 10),
        #                                          3.10.3 (n = 11), 3.11.10 (n = 12) in [BHR13]
        if n <> 2 then
            Append(maximalSubgroups, C8SubgroupsSpecialLinearGroupGeneric(n, q, opts));
        fi;
    fi;

    if 9 in opts.classes then
        # Class C9 subgroups ######################################################
        # Cf. Theorems 4.10.12 (n = 2), 4.10.2 (n = 3), 4.10.3 (n = 4),
        #              4.10.4 (n = 5), 4.10.5 (n = 6), 4.10.6 (n = 7),
        #              4.10.7 (n = 8), 4.10.8 (n = 9), 4.10.9 (n = 10),
        #              4.10.10 (n = 11), 4.10.11 (n = 12) in [BHR13]
        # Cf. Theorems 5.11.2 (n = 6), 5.11.3 (n = 9), 5.11.4 (n = 10)
        #              in [BHR13]
        # For all other n, class S2* is empty.
        # Cf. Tables 8.2 (n = 2), 8.4 (n = 3), 8.9 (n = 4), 8.19 (n = 5),
        #            8.25 (n = 6), 8.36 (n = 7), 8.45 (n = 8), 8.55 (n = 9),
        #            8.61 (n = 10), 8.71 (n = 11), 8.77 (n = 12) in [BHR13]
        Append(maximalSubgroups, C9SubgroupsSpecialLinearGroupGeneric(n, q, opts));
    fi;

    return maximalSubgroups;
end);

# Return an element of GU(n, q) \ SU(n, q)
InstallGlobalFunction("GUMinusSU",
function(n, q)
    local F, zeta, result, halfOfn;
    F := GF(q ^ 2);
    zeta := PrimitiveRoot(F);
    result := IdentityMat(n, F);
    result[1, 1] := zeta;
    result[n, n] := zeta ^ (-q);
    return ImmutableMatrix(F, result);
end);

BindGlobal("C1SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    local result;
    # type P_k subgroups
    result := List([1..QuoInt(n, 2)], k -> SUStabilizerOfIsotropicSubspace(n, q, k));
    # type GU(k, q) _|_ GU(n - k, q) subgroups
    Append(result, List([1..QuoCeil(n, 2) - 1], k -> SUStabilizerOfNonDegenerateSubspace(n, q, k)));
    return result;
end);

BindGlobal("C2SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    local divisorListOfn, result;
 
    divisorListOfn := List(DivisorsInt(n));
    Remove(divisorListOfn, 1);
    # Cf. Proposition 2.3.6 in [BHR13]: GU(2, 2) = GU(1, 2) wr S(2), so
    # GU(2, 2) wr S(n / 2) lies in GU(1, 2) wr S(n)
    if q = 2 and IsEvenInt(n) then
        RemoveSet(divisorListOfn, n / 2);
    fi;

    # type GU(m, q) Wr Sym(t) subgroups 
    result := List(divisorListOfn, t -> SUNonDegenerateImprimitives(n, q, t));
    # type GL(n / 2, q ^ 2).2 subgroups
    if IsEvenInt(n) then
        Add(result, SUIsotropicImprimitives(n, q));
    fi;

    return result;
end);

BindGlobal("C3SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    return List(Filtered(PrimeDivisors(n), IsOddInt), 
                s -> GammaLMeetSU(n, q, s));
end);

BindGlobal("C4SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    local divisorListOfn, result, n1, numberOfConjugates, generatorGUMinusSU,
    tensorProductSubgroup, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    divisorListOfn := List(DivisorsInt(n));
    Remove(divisorListOfn, 1);
    divisorListOfn := Filtered(divisorListOfn, x -> x < n / x);
    # Cf. Proposition 2.3.22 in [BHR13]
    if q = 2 and 2 in divisorListOfn then
        RemoveSet(divisorListOfn, 2);
    fi;
    result := [];
    
    generatorGUMinusSU := GUMinusSU(n, q);
    for n1 in divisorListOfn do
        tensorProductSubgroup := TensorProductStabilizerInSU(n1, QuoInt(n, n1), q);
        # Cf. Tables 3.5.B and 3.5.G in [KL90]
        if all then
            numberOfConjugates := Gcd([q + 1, n1, QuoInt(n, n1)]);
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(tensorProductSubgroup, 
                                                generatorGUMinusSU,
                                                numberOfConjugates));
    od;

    return result;
end);

BindGlobal("C5SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    local factorisation, p, e, generatorGUMinusSU, primeDivisorsOfe,
    degreeOfExtension, f, subfieldGroup, numberOfConjugates, result, epsilon, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    generatorGUMinusSU := GUMinusSU(n, q);
    primeDivisorsOfe := PrimeDivisors(e);

    result := [];
    # type GU subgroups
    for degreeOfExtension in primeDivisorsOfe do
        if IsEvenInt(degreeOfExtension) then
            continue;
        fi;
        f := QuoInt(e, degreeOfExtension);
        subfieldGroup := UnitarySubfieldSU(n, p, e, f);
        # Cf. Tables 3.5.B and 3.5.G in [KL90]
        if all then
            numberOfConjugates := Gcd(n, QuoInt(q + 1, p ^ f + 1));
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(subfieldGroup, 
                                                generatorGUMinusSU, 
                                                numberOfConjugates));
    od;

    # type GO subgroups
    if IsOddInt(q) then
        if IsOddInt(n) then 
            subfieldGroup := OrthogonalSubfieldSU(0, n, q);
            # Cf. Tables 3.5.B and 3.5.G in [KL90]
            if all then
                numberOfConjugates := Gcd(n, q + 1);
            else
                numberOfConjugates := 1;
            fi;
            Append(result, ConjugatesInGeneralGroup(subfieldGroup,
                                                    generatorGUMinusSU,
                                                    numberOfConjugates));
        else
            # Cf. Tables 3.5.B and 3.5.G in [KL90]
            if all then
                numberOfConjugates := QuoInt(Gcd(q + 1, n), 2);
            else
                numberOfConjugates := 1;
            fi;
            for epsilon in [-1, 1] do
                if n = 4 and q = 3 and epsilon = 1 then continue; fi;  # only type GO-
                subfieldGroup := OrthogonalSubfieldSU(epsilon, n, q);
                Append(result, ConjugatesInGeneralGroup(subfieldGroup,
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            od;
        fi;
    fi;

    # type Sp subgroups
    if IsEvenInt(n) then
        subfieldGroup := SymplecticSubfieldSU(n, q);
        # Cf. Tables 3.5.B and 3.5.G in [KL90]
        if all then
            numberOfConjugates := Gcd(QuoInt(n, 2), q + 1);
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(subfieldGroup,
                                                generatorGUMinusSU,
                                                numberOfConjugates));
    fi;

    return result;
end);

BindGlobal("C6SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    local factorisationOfq, p, e, factorisationOfn, r, m, result,
    generatorGUMinusSU, numberOfConjugates, extraspecialNormalizerSubgroup, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    result := [];
    if not IsPrimePowerInt(n) then
        return result;
    fi;
    
    factorisationOfq := PrimePowersInt(q);
    p := factorisationOfq[1];
    e := factorisationOfq[2];
    factorisationOfn := PrimePowersInt(n);
    r := factorisationOfn[1];
    m := factorisationOfn[2];
    generatorGUMinusSU := GUMinusSU(n, q);

    # Cf. Table 4.6.B and the corresponding definition in [KL90]
    if IsOddInt(r) then
        if 2 * e = OrderMod(p, r) then
            extraspecialNormalizerSubgroup := ExtraspecialNormalizerInSU(r, m, q);
            # Cf. Tables 3.5.B and 3.5.G in [KL90]
            if all then
                numberOfConjugates := Gcd(n, q + 1);
                if n = 3 and ((q - 2) mod 9 = 0 or (q - 5) mod 9 = 0) then
                    numberOfConjugates := 1;
                fi;
            else
                numberOfConjugates := 1;
            fi;
            Append(result, ConjugatesInGeneralGroup(extraspecialNormalizerSubgroup,
                                                    generatorGUMinusSU, 
                                                    numberOfConjugates)); 
        fi;
    elif m >= 2 then
        # n = 2 ^ m >= 4
        if e = 1 and 2 * e = OrderMod(p, 4) then
            extraspecialNormalizerSubgroup := ExtraspecialNormalizerInSU(2, m, q);
            # Cf. Tables 3.5.B and 3.5.G in [KL90]
            if all then
                numberOfConjugates := Gcd(n, q + 1);
                if n = 4 and (q - 3) mod 8 = 0 then
                    numberOfConjugates := 2;
                fi;
            else
                numberOfConjugates := 1;
            fi;
            Append(result, ConjugatesInGeneralGroup(extraspecialNormalizerSubgroup,
                                                    generatorGUMinusSU, 
                                                    numberOfConjugates));
        fi;
    fi;

    return result;
end);

BindGlobal("C7SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    local m, t, factorisationOfn, factorisationOfnExponents, highestPowern,
    result, divisorsHighestPowern, numberOfConjugates, tensorInducedSubgroup, 
    generatorGUMinusSU, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    result := [];
    generatorGUMinusSU := GUMinusSU(n, q);
    factorisationOfn := PrimePowersInt(n);
    # get all exponents of prime factorisation of n
    factorisationOfnExponents := factorisationOfn{Filtered([1..Length(factorisationOfn)], 
                                                  IsEvenInt)};
    # n can be written as k ^ highestPowern with k an integer and highestPowern
    # maximal with this property
    highestPowern := Gcd(factorisationOfnExponents);
    
    divisorsHighestPowern := DivisorsInt(highestPowern);
    for t in divisorsHighestPowern{[2..Length(divisorsHighestPowern)]} do
        m := RootInt(n, t);
        if (m = 3 and q = 2) or m < 3 then
            continue;
        fi;
        tensorInducedSubgroup := TensorInducedDecompositionStabilizerInSU(m, t, q);
        # Cf. Tables 3.5.B and 3.5.G in [KL90]
        if all then
            numberOfConjugates := Gcd(q + 1, m ^ (t - 1));
            if m mod 4 = 2 and t = 2 and q mod 4 = 1 then
                numberOfConjugates := Gcd(q + 1, m) / 2;
            fi;
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(tensorInducedSubgroup,
                                                generatorGUMinusSU, 
                                                numberOfConjugates));
    od;

    return result;
end);

BindGlobal("C9SubgroupsSpecialUnitaryGroupGeneric",
function(n, q, opts...)
    local all, novelties, special, general, normaliser, result, factorisation,
          p, e, generatorGUMinusSU, LR, S, size, numberOfConjugates;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    novelties := IsBound(opts.novelties) and opts.novelties;  # default to false
    special := IsBound(opts.special) and opts.special;  # default to false
    general := IsBound(opts.general) and opts.general;  # default to false
    normaliser := IsBound(opts.normaliser) and opts.normaliser;  # default to false

    result := [];
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    generatorGUMinusSU := GUMinusSU(n, q);

    if n = 3 then
        if (novelties and q = 5) or
           (not novelties and e = 1 and p <> 5 and p mod 7 in [3, 5, 6]) then
            # L27
            LR := ReadAsFunction(Filename(CM_c9lib, "l27d3.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 3) * SizePSL(2, 7);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(p + 1, 3);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if novelties then return result; fi;
        if (e = 1 and p mod 3 = 2 and p mod 5 in [1, 4]) then
            # 3.A6
            LR := ReadAsFunction(Filename(CM_c9lib, "3a6d3.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := 1080;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 5 then
            # 3.A7
            LR := ReadAsFunction(Filename(CM_c9lib, "3a7d21b.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            S := Filtered(S, s -> DimensionOfMatrixGroup(s) = 3);
            if not general and not normaliser then
                size := 7560;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
            # 3.M10
            LR := ReadAsFunction(Filename(CM_c9lib, "3a6d3.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := 2160;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 4 then
        if (e = 1 and p mod 7 in [3, 5, 6]) then
            if novelties then
                if p <> 3 then
                    # 2.L27
                    LR := ReadAsFunction(Filename(CM_c9lib, "sl27d4.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                    if not general and not normaliser then
                        size := Gcd(q + 1, 4) * SizePSL(2, 7);
                        SetSize(S[1], size);
                    fi;
                    if all then
                        numberOfConjugates := Gcd(q + 1, 4);
                        Append(result, ConjugatesInGeneralGroup(S[1],
                                                                generatorGUMinusSU,
                                                                numberOfConjugates));
                    else
                        Add(result, S[1]);
                    fi;
                fi;
            else
                # 2.A7
                LR := ReadAsFunction(Filename(CM_c9lib, "2a7d4.g"))();
                S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                if not general and not normaliser then
                    size := Gcd(q + 1, 4) * 2520;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := Gcd(q + 1, 4);
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGUMinusSU,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
        fi;
        if novelties then return result; fi;
        if (e = 1 and p mod 6 = 5) then
            # 2.U42
            LR := ReadAsFunction(Filename(CM_c9lib, "2u42d4.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 4) * SizePSU(4, 2);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 4);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 3 then
            # 4_2.L34
            LR := ReadAsFunction(Filename(CM_c9lib, "4bl34d20.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            S := Filtered(S, s -> DimensionOfMatrixGroup(s) = 4);
            if not general and not normaliser then
                size := 4 * SizePSL(3, 4);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 2;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 5 then
        if novelties then return result; fi;
        if (e = 1 and p mod 11 in [2, 6, 7, 8, 10]) then
            # L2_11
            LR := ReadAsFunction(Filename(CM_c9lib, "l211d5.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 5) * SizePSL(2, 11);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 5);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 6 = 5) then
            # U42
            LR := ReadAsFunction(Filename(CM_c9lib, "u42d5.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 5) * SizePSU(4, 2);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 5);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 6 then
        if novelties then
            if (e = 1 and p mod 24 in [11, 17]) then
                # 6.L3_4
                LR := ReadAsFunction(Filename(CM_c9lib, "6l34d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                if not general and not normaliser then
                    size := 6 * SizePSL(3, 4);
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := 3;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGUMinusSU,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            if (e = 1 and p mod 24 in [17, 23]) then
                # 6.A6
                LR := ReadAsFunction(Filename(CM_c9lib, "6a6d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                if not general and not normaliser then
                    size := 2160;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := 6;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGUMinusSU,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            if (e = 1 and p mod 24 in [5, 11, 17, 23] and p <> 5) then
                # 3.A6
                LR := ReadAsFunction(Filename(CM_c9lib, "3a6d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                if not general and not normaliser then
                    if p mod 24 in [11, 17] then
                        size := 2160;
                    else
                        size := 4320;
                    fi;
                    SetSize(S[1], size);
                fi;
                if all then
                    if p mod 24 in [5, 23] then
                        numberOfConjugates := 6;
                    else
                        numberOfConjugates := 3;
                    fi;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGUMinusSU,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            return result;
        fi;
        if (e = 1 and p <> 2 and p mod 11 in [2, 6, 7, 8, 10]) then
            # 2.L2_11 in 3.M22 for p = 2
            LR := ReadAsFunction(Filename(CM_c9lib, "sl211d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 6) * SizePSL(2, 11);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 6);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        elif q = 2 then
            # 3.M22
            LR := ReadAsFunction(Filename(CM_c9lib, "3m22d21.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := 1330560;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
            # 3.U4_3.2_2
            LR := ReadAsFunction(Filename(CM_c9lib, "6au43d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := 3 * SizePSU(4, 3) * 2;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 12 in [5, 11]) then
            # 6_1.U4_3 (p mod 12 = 5) or 6_1.U4_3.2_2 (p mod 12 = 11)
            LR := ReadAsFunction(Filename(CM_c9lib, "6au43d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                if p mod 12 = 5 then
                    size := 6 * SizePSU(4, 3);
                else
                    size := 6 * SizePSU(4, 3) * 2;
                fi;
                SetSize(S[1], size);
            fi;
            if all then
                if p mod 12 = 11 then
                    numberOfConjugates := 6;
                else
                    numberOfConjugates := 3;
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 24 in [5, 23]) then
            # 6.L3_4.2_1
            LR := ReadAsFunction(Filename(CM_c9lib, "6l34d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := 6 * SizePSL(3, 4) * 2;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 6;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 24 in [17, 23]) then
            # 6.A7
            LR := ReadAsFunction(Filename(CM_c9lib, "6a7d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := 15120;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                numberOfConjugates := 6;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if IsOddInt(q) then
            S := AlmostSimpleDefiningCharacteristic_u3qdim6(q, opts);
            if not general and not normaliser then
                size := 2 * SizeSU(3, q);
                SetSize(S, size);
            fi;
            if all then
                numberOfConjugates := 2;
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
    elif n = 7 then
        if novelties then return result; fi;
        if (e = 1 and p mod 4 = 3 and p <> 3) then
            # U33
            LR := ReadAsFunction(Filename(CM_c9lib, "u33d7b.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 7) * SizePSU(3, 3);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 7);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 8 then
        if novelties then return result; fi;
        if (e = 1 and p mod 20 in [11, 19]) then
            # 4_1.L3_4 if q mod 16 <> 15 or 4_1.L3_4.2_3 if q mod 16 = 15
            LR := ReadAsFunction(Filename(CM_c9lib, "4al34d8.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                if p mod 80 in [11, 19, 39, 51, 59, 71] then
                    size := Gcd(q + 1, 8) * SizePSL(3, 4);
                else
                    size := 8 * SizePSL(3, 4) * 2;
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                if q mod 16 = 15 then
                    numberOfConjugates := 8;
                else
                    numberOfConjugates := QuoInt(Gcd(q + 1, 8), 2);
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
    elif n = 9 then
        if novelties then
            if q = 2 then
                # L2_19
                LR := ReadAsFunction(Filename(CM_c9lib, "l219d9.g"))();
                S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                if not general and not normaliser then
                    size := 3 * SizePSL(2, 19);
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := Gcd(q + 1, 9);
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGUMinusSU,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            return result;
        fi;
        if (e = 1 and p mod 19 in [2, 3, 8, 10, 12, 13, 14, 15, 18] and p <> 2) then
            # L2_19
            LR := ReadAsFunction(Filename(CM_c9lib, "l219d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 9) * SizePSL(2, 19);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 9);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 3 = 2 and p mod 5 in [2, 3] and p > 2) then
            # 3.A6.2_3
            # TODO is this subgroup really maximal?
            # see Proposition 6.2.2 in [BHR13]
            LR := ReadAsFunction(Filename(CM_c9lib, "3a6d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 9) * 720;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 9);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 2 then
            # 3J3
            S := ReadAsFunction(Filename(CM_c9lib, "3j3d9f4.g"))();
            if normaliser then
                S := Group(Concatenation(GeneratorsOfGroup(S),
                                         [Z(4) * IdentityMat(n, Integers)]));
            fi;
            if not general and not normaliser then
                size := 150698880;
                SetSize(S, size);
            fi;
            if all then
                numberOfConjugates := 3;
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
        # (3.)L3_q^2(.3).2
        S := AlmostSimpleDefiningCharacteristic_l3q2dim9u(q, opts);
        if not general and not normaliser then
            if q mod 3 = 0 then
                size := SizePSL(3, q^2) * 2;
            elif q mod 3 = 1 then
                size := SizePSL(3, q^2) * 6;
            elif q mod 9 = 8 then
                # the scalars of order 9 contain the centre of SL(3, q^2)
                size := 9 * SizePSL(3, q^2) * 2;
            elif q mod 9 in [2, 5] then
                size := SizeSL(3, q^2) * 6;
            fi;
            SetSize(S, size);
        fi;
        if all then
            numberOfConjugates := Gcd(q + 1, 3);
            Append(result, ConjugatesInGeneralGroup(S,
                                                    generatorGUMinusSU,
                                                    numberOfConjugates));
        else
            Add(result, S);
        fi;
    elif n = 10 then
        if novelties then
            if (e = 1 and p mod 28 in [3, 5, 13, 17, 19, 27] and p <> 3) then
                # 2.L34 (p = 5, 13, 17 mod 28) or 2.L34.2 otherwise
                LR := ReadAsFunction(Filename(CM_c9lib, "2l34d10.g"))();
                S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                if not general and not normaliser then
                    if p mod 28 in [5, 13, 17] then
                        size := Gcd(q + 1, 10) * SizePSL(3, 4);
                    else
                        size := Gcd(q + 1, 10) * SizePSL(3, 4) * 2;
                    fi;
                    SetSize(S[1], size);
                fi;
                if all then
                    if p mod 28 in [3, 19, 27] then
                        numberOfConjugates := Gcd(q + 1, 10);
                    else
                        numberOfConjugates := QuoInt(Gcd(q + 1, 10), 2);
                    fi;
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGUMinusSU,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            return result;
        fi;
        if (e = 1 and p mod 19 in [2, 3, 8, 10, 12, 13, 14, 15, 18] and p <> 2) then
            # SL2_19
            LR := ReadAsFunction(Filename(CM_c9lib, "sl219d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 10) * SizePSL(2, 19);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 10);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 8 in [5, 7]) then
            # 2.M12 (p = 5 mod 8) or 2.M12.2 (p = 7 mod 8)
            LR := ReadAsFunction(Filename(CM_c9lib, "2m12d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                if p mod 8 = 5 then
                    size := Gcd(q + 1, 10) * 95040;
                else
                    size := Gcd(q + 1, 10) * 95040 * 2;
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                if p mod 8 = 7 then
                    numberOfConjugates := Gcd(q + 1, 10);
                else
                    numberOfConjugates := QuoInt(Gcd(q + 1, 10), 2);
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if (e = 1 and p mod 28 in [3, 5, 13, 17, 19, 27]) then
            # 2.M22 (p = 5, 13, 17 mod 28) or 2.M22.2 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "2m22d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                if p mod 28 in [5, 13, 17] then
                    size := Gcd(q + 1, 10) * 443520;
                else
                    size := Gcd(q + 1, 10) * 887040;
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all then
                if p mod 28 in [3, 19, 27] then
                    numberOfConjugates := Gcd(q + 1, 10);
                else
                    numberOfConjugates := QuoInt(Gcd(q + 1, 10), 2);
                fi;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
                Append(result, ConjugatesInGeneralGroup(S[2],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if p >= 5 then
            S := AlmostSimpleDefiningCharacteristic_u3qdim10(q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 10) * SizePSU(3, q) * Gcd(q + 1, 3);
                SetSize(S, size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 10);
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
        if p >= 3 then
            S := AlmostSimpleDefiningCharacteristic_u4qdim10(q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 10) * SizePSU(4, q) * QuoInt(Gcd(q + 1, 4), 2);
                SetSize(S, size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 5);
                Append(result, ConjugatesInGeneralGroup(S,
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S);
            fi;
        fi;
        S := AlmostSimpleDefiningCharacteristic_u5qdim10(q, opts);
        if not general and not normaliser then
            size := Gcd(q + 1, 10) * SizePSU(5, q);
            SetSize(S, size);
        fi;
        if all then
            numberOfConjugates := Gcd(q + 1, 2);
            Append(result, ConjugatesInGeneralGroup(S,
                                                    generatorGUMinusSU,
                                                    numberOfConjugates));
        else
            Add(result, S);
        fi;
    elif n = 11 then
        if novelties then return result; fi;
        if (e = 1 and p mod 3 = 2 and p <> 2) then
            # U52
            LR := ReadAsFunction(Filename(CM_c9lib, "u52d11.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 11) * SizePSU(5, 2);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 11);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 23 in [5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22]) then
            # L2_23
            LR := ReadAsFunction(Filename(CM_c9lib, "l223d11.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 11) * SizePSL(2, 23);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 11);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 12 then
        if novelties then
            if (e = 1 and p mod 3 = 2 and p mod 5 in [1, 4]) then
                # 6A6
                LR := ReadAsFunction(Filename(CM_c9lib, "6a6d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q * q, opts);
                if not general and not normaliser then
                    size := Gcd(q + 1, 12) * 360;
                    SetSize(S[1], size);
                fi;
                if all then
                    numberOfConjugates := Gcd(q + 1, 12);
                    Append(result, ConjugatesInGeneralGroup(S[1],
                                                            generatorGUMinusSU,
                                                            numberOfConjugates));
                else
                    Add(result, S[1]);
                fi;
            fi;
            return result;
        fi;
        if (e = 1 and p mod 23 in [5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22]) then
            # 2.L2_23
            LR := ReadAsFunction(Filename(CM_c9lib, "sl223d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                size := Gcd(q + 1, 12) * SizePSL(2, 23);
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 12);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 3 = 2) then
            # 6.Suz (or 3.Suz if p = 2)
            LR := ReadAsFunction(Filename(CM_c9lib, "6suzd12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            if not general and not normaliser then
                if p = 2 then
                    size := 3 * 448345497600;
                else
                    size := Gcd(q + 1, 12) * 448345497600;
                fi;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := Gcd(q + 1, 12);
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 5 then
            # 6A7
            # TODO is this subgroup really maximal?
            # see Theorem 6.3.1 (iii) in [BHR13]
            LR := ReadAsFunction(Filename(CM_c9lib, "6a7d24.g"))();
            S := ModularReductionOfIntegralLattice(LR, q * q, opts);
            S := Filtered(S, s -> DimensionOfMatrixGroup(s) = 12);
            if not general and not normaliser then
                size := 15120;
                SetSize(S[1], size);
            fi;
            if all then
                numberOfConjugates := 6;
                Append(result, ConjugatesInGeneralGroup(S[1],
                                                        generatorGUMinusSU,
                                                        numberOfConjugates));
            else
                Add(result, S[1]);
            fi;
        fi;
    fi;
    return result;
end);

InstallGlobalFunction(MaximalSubgroupClassRepsSpecialUnitaryGroup,
function(n, q, opts...)
    local maximalSubgroups;

    if Length(opts) = 0 then
        opts := rec(classes := [1..9]);
    elif Length(opts) = 1 and IsList(opts[1]) then
        opts := rec(classes := ShallowCopy(opts[1]));
    elif Length(opts) = 1 and IsRecord(opts[1]) then
        opts := ShallowCopy(opts[1]);
        if not IsBound(opts.classes) then opts.classes := [1..9]; fi;
    else
        ErrorNoReturn("only one optional argument allowed: ",
                      "must be a list or record");
    fi;
    if not IsSubset([1..9], opts.classes) then
        ErrorNoReturn("<classes> must be a subset of [1..9]");
    fi;
    # classes implementing each option; special has no effect for SU
    CM_CheckImplementedOptions(opts, rec(novelties := [9], special := [1..9],
                                         general := [9], normaliser := [9]));

    if n < 3 then
        Error("<n> must be at least 3 in case 'U' since",
              " SU(2, q) and SL(2, q) are isomorphic");
    fi;
    if (n = 3 and q = 2) then
        Error("PSU(3, 2) is soluble");
    fi;

    maximalSubgroups := [];

    if 1 in opts.classes then
        # Class C1 subgroups ######################################################
        # Cf. Propositions 3.2.1 (n = 3), 3.3.1 (n = 4), 3.4.1 (n = 5), 
        #                  3.5.1 (n = 6), 3.6.1 (n = 7), 3.7.1 (n = 8), 
        #                  3.8.1 (n = 9), 3.9.1 (n = 10), 3.10.1 (n = 11), 
        #                  3.11.1 (n = 12) in [BHR13]
        Append(maximalSubgroups, C1SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
    fi;

    if 2 in opts.classes then
        # Class C2 subgroups ######################################################
        # Cf. Propositions 3.2.2 (n = 3), 3.3.2, 3.3.3 (all n = 4), 
        #                  3.4.2 (n = 5), 3.5.2, 3.5.3, 3.5.4 (all n = 6),
        #                  3.6.2 (n = 7), 3.7.2, 3.7.3, 3.7.4 (all n = 8),
        #                  3.8.2 (n = 9), 3.9.2, 3.9.3, 3.9.4 (all n = 10),
        #                  3.10.2 (n = 11), 3.11.2, 3.11.3, 3.11.4, 3.11.5,
        #                  3.11.6 (all n = 12) in [BHR13]
        if not (n = 3 and q = 5) and not (n = 4 and q <= 3) and not (n = 6 and q = 2) then
            Append(maximalSubgroups, C2SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
        # There are no maximal C2 subgroups for n = 3 and q = 5, cf. Theorem
        # 6.3.10 in [BHR13].
        elif n = 4 and q <= 3 then
            if q = 3 then
                Add(maximalSubgroups, SUNonDegenerateImprimitives(n, q, 2));
            else
                # q = 2
                Add(maximalSubgroups, SUNonDegenerateImprimitives(n, q, 4));
            fi;
        elif n = 6 and q = 2 then
            # Cf. Theorem 6.3.10 in [BHR13]
            Add(maximalSubgroups, SUNonDegenerateImprimitives(n, q, 2));
            Add(maximalSubgroups, SUIsotropicImprimitives(n, q));
        fi;
    fi;

    if 3 in opts.classes then
        # Class C3 subgroups ######################################################
        # Cf. Propositions 3.2.3 (n = 3), 3.3.4 (n = 4), 3.4.3 (n = 5), 
        #                  3.5.5 (n = 6), 3.6.3 (n = 7), 3.7.5 (n = 8), 
        #                  3.8.3 (n = 9), 3.9.5 (n = 10), 3.10.3 (n = 11), 
        #                  3.11.7 (n = 12) in [BHR13]
        if not (n = 6 and q = 2) and not (n = 3 and q = 5)
                                 and not (n = 3 and q = 3)
                                 and not (n = 5 and q = 2) then
            Append(maximalSubgroups, C3SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
        fi;
        # There are no maximal C3 subgroups in the cases excluded above, cf.
        # Proposition 3.5.5 and Theorem 6.3.10 in [BHR13]
    fi;

    if 4 in opts.classes then
        # Class C4 subgroups ######################################################
        # Cf. Propositions 3.5.6 (n = 6), 3.7.7 (n = 8), 3.9.6 (n = 10), 
        #                  3.11.8 (n = 12) in [BHR13]
        Append(maximalSubgroups, C4SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
    fi;

    if 5 in opts.classes then
        # Class C5 subgroups ######################################################
        # Cf. Propositions 3.2.4 (n = 3), 3.3.5 (n = 4), 3.4.3 (n = 5), 
        #                  3.5.7 (n = 6), 3.6.3 (n = 7), 3.7.8 (n = 8),
        #                  3.8.4 (n = 9), 3.9.7 (n = 10), 3.10.3 (n = 11),
        #                  3.11.9 (n = 12) in [BHR13]
        if not (n = 3 and q = 3) and not (n = 3 and q = 5) then
            Append(maximalSubgroups, C5SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
        fi;
        # There are no maximal C5 subgroups for n = 3 and q = 3 or n = 3 and q = 5, 
        # cf. Proposition 3.2.4 and Theorem 6.3.10 in [BHR13]
    fi;

    if 6 in opts.classes then
        # Class C6 subgroups ######################################################
        # Cf. Propositions 3.2.5 (n = 3), 3.3.6 (n = 4),
        #                  3.4.3 (n = 5), 3.6.3 (n = 7),
        #                  3.7.9 (n = 8), 3.8.5 (n = 9), 
        #                  3.10.3 (n = 11) in [BHR13]
        # For all other n, class C6 is empty.

        # Cf. Theorem 6.3.10 in [BHR13]
        if not (n = 3 and q = 5) then
            Append(maximalSubgroups, C6SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
        fi;
    fi;

    if 7 in opts.classes then
        # Class C7 subgroups ######################################################
        # Cf. Proposition 3.8.6 (n = 9) in [BHR13]
        # For all other n, class C7 is empty.
        Append(maximalSubgroups, C7SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
    fi;

    if 9 in opts.classes then
        # Class C9 subgroups ######################################################
        # Cf. Theorems 4.10.2 (n = 3), 4.10.3 (n = 4), 4.10.4 (n = 5),
        #              4.10.5 (n = 6), 4.10.6 (n = 7), 4.10.7 (n = 8),
        #              4.10.8 (n = 9), 4.10.9 (n = 10), 4.10.10 (n = 11),
        #              4.10.11 (n = 12) in [BHR13]
        # Cf. Theorems 5.11.2 (n = 6), 5.11.3 (n = 9), 5.11.4 (n = 10)
        #              in [BHR13]
        # For all other n, class S2* is empty.
        # Cf. Tables 8.6 (n = 3), 8.11 (n = 4), 8.21 (n = 5), 8.27 (n = 6),
        #            8.38 (n = 7), 8.47 (n = 8), 8.57 (n = 9), 8.63 (n = 10),
        #            8.73 (n = 11), 8.79 (n = 12) in [BHR13]
        Append(maximalSubgroups, C9SubgroupsSpecialUnitaryGroupGeneric(n, q, opts));
    fi;

    return maximalSubgroups;
end);

# Return an element of the normalizer of Sp(n, q) in GL(n, q) that is not
# already contained in Sp(n, q), i.e. which preserves the symplectic form
# modulo a scalar
InstallGlobalFunction("NormSpMinusSp",
function(n, q)
    local F, zeta, result, halfOfn;
    
    if IsOddInt(n) then
        ErrorNoReturn("<n> must be even");
    fi;

    F := GF(q);
    zeta := PrimitiveRoot(F);
    halfOfn := QuoInt(n, 2);
    result := DiagonalMat(Concatenation(List([1..halfOfn], i -> zeta),
                                        List([1..halfOfn], i -> zeta ^ 0)));
    return ImmutableMatrix(F, result);
end);

BindGlobal("C1SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local result, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    # type P_k subgroups
    if n = 4 and IsEvenInt(q) and not all then
        return [SpStabilizerOfIsotropicSubspace(n, q, 1)];
    fi;
    result := List([1..QuoInt(n, 2)], k -> SpStabilizerOfIsotropicSubspace(n, q, k));

    # type Sp(2 * k, q) _|_ Sp(n - 2 * k, q) subgroups
    Append(result, List([1..QuoInt(n - 2, 4)], k -> SpStabilizerOfNonDegenerateSubspace(n, q, k)));
    return result;
end);

BindGlobal("C2SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local result, divisorListOfn, t;
    
    result := [];

    divisorListOfn := List(DivisorsInt(n));
    Remove(divisorListOfn, 1);

    # Cf. Proposition 2.3.6 in [BHR13]
    if q = 2 then
        RemoveSet(divisorListOfn, QuoInt(n, 2));
    fi;

    # type Sp(m, q) \wr Sym(t) subgroups
    for t in divisorListOfn do
        if IsEvenInt(QuoInt(n, t)) then
            Add(result, SpNonDegenerateImprimitives(n, q, t));
        fi;
    od;

    # type GL(n / 2, q).2 subgroups
    if IsOddInt(q) then
        Add(result, SpIsotropicImprimitives(n, q));
    fi;

    return result;
end);

BindGlobal("C3SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local primeDivisorsOfn, s, result;

    primeDivisorsOfn := PrimeDivisors(n);
    result := [];

    # symplectic type subgroups
    for s in primeDivisorsOfn do
        if IsEvenInt(n / s) then
            Add(result, SymplecticSemilinearSp(n, q, s));
        fi;
    od;

    # unitary type subgroups
    if IsOddInt(q) then
        Add(result, UnitarySemilinearSp(n, q));
    fi;

    return result;
end);

BindGlobal("C4SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local result, l, halfOfEvenFactorsOfn, n_1, n_2;

    if IsEvenInt(q) then
        return [];
    fi;

    result := [];

    # Instead of computing all the factors of n and
    # then only using the even ones, we factor n / 2
    # and multiply these factors by 2 when we use them.
    l := QuoInt(n, 2);
    halfOfEvenFactorsOfn := List(DivisorsInt(l));

    # This ensures n_2 >= 3
    RemoveSet(halfOfEvenFactorsOfn, l);
    RemoveSet(halfOfEvenFactorsOfn, l / 2);

    for n_1 in 2 * halfOfEvenFactorsOfn do
        n_2 := QuoInt(n, n_1);
        if IsOddInt(n_2) then
            if q = 3 and n_2 = 3 then continue; fi;
            Add(result, TensorProductStabilizerInSp(0, n_1, n_2, q));
        elif n = 8 then
            Add(result, TensorProductStabilizerInSp(-1, n_1, n_2, q));
        else
            Add(result, TensorProductStabilizerInSp(1, n_1, n_2, q));
            Add(result, TensorProductStabilizerInSp(-1, n_1, n_2, q));
        fi;
    od;
    
    return result;
end);

BindGlobal("C5SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local factorisation, p, e, result, generatorNormSpMinusSp, r, G, numberOfConjugates, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];

    result := [];
    generatorNormSpMinusSp := NormSpMinusSp(n, q);

    # For each prime divisor of e, there is exactly one of these subgroups
    # up to conjugation in CSp, so this loop is sufficient.
    for r in PrimeDivisors(e) do
        G := SubfieldSp(n, p, e, QuoInt(e, r));

        # Cf. Proposition 4.5.4 (I) in [KL90] for the number of conjugates
        if all then
            numberOfConjugates := Gcd(2, q - 1, r);
        else
            numberOfConjugates := 1;
        fi;
        Append(result, ConjugatesInGeneralGroup(G, generatorNormSpMinusSp, numberOfConjugates));
    od;

    return result;
end);

BindGlobal("C6SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local factorisationOfq, p, e, factorisationOfn, r, m, result,
    generatorNormSpMinusSp, numberOfConjugates, extraspecialNormalizerSubgroup, all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    if IsEvenInt(q) then
        return [];
    fi;

    if not IsPrimePowerInt(n) then
        return [];
    fi;

    result := [];
    
    factorisationOfq := PrimePowersInt(q);
    p := factorisationOfq[1];
    e := factorisationOfq[2];
    factorisationOfn := PrimePowersInt(n);
    r := factorisationOfn[1];
    m := factorisationOfn[2];
    generatorNormSpMinusSp := NormSpMinusSp(n, q);

    # Cf. Table 4.6.B and the corresponding definition in [KL90]
    if r = 2 and e = 1 then
        extraspecialNormalizerSubgroup := ExtraspecialNormalizerInSp(m, q);
        # Cf. Tables 3.5.C and 3.5.G in [KL90]
        if all and ((q - 1) mod 8 = 0 or (q - 7) mod 8 = 0) then
            numberOfConjugates := 2;
        else
            numberOfConjugates := 1;
        fi;
        result := ConjugatesInGeneralGroup(extraspecialNormalizerSubgroup,
                                           generatorNormSpMinusSp,
                                           numberOfConjugates);
    fi;

    return result;
end);

BindGlobal("C7SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local primeDivs, listOfts;

    if IsEvenInt(q) then
        return [];
    fi;

    primeDivs := PrimePowersInt(n);
    if Length(primeDivs) <> 2 then
        return [];
    fi;

    listOfts := Filtered(DivisorsInt(primeDivs[2]), IsOddInt);
    RemoveSet(listOfts, 1);

    # This way we avoid (m, q) = (2, 3) according to Table 2.10 in [BHR13]
    if q = 3 then
        RemoveSet(listOfts, primeDivs[2]);
    fi;

    return List(listOfts, t -> TensorInducedDecompositionStabilizerInSp(primeDivs[1] ^ QuoInt(primeDivs[2], t), t, q));
end);

BindGlobal("C8SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local all;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true

    if n = 4 and not all then return []; fi;
    return [OrthogonalInSp(1, n, q), OrthogonalInSp(-1, n, q)];
end);

BindGlobal("C9SubgroupsSymplecticGroupGeneric",
function(n, q, opts...)
    local all, novelties, special, general, normaliser, result, factorisation,
          p, e, generatorNormSpMinusSp, S, size, LR, M, C, A;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    novelties := IsBound(opts.novelties) and opts.novelties;  # default to false
    special := IsBound(opts.special) and opts.special;  # default to false
    general := IsBound(opts.general) and opts.general;  # default to false
    normaliser := IsBound(opts.normaliser) and opts.normaliser;  # default to false

    result := [];
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    generatorNormSpMinusSp := NormSpMinusSp(n, q);

    if n = 4 then
        if novelties then
            if q = 7 then
                # 2.L2q
                S := AlmostSimpleDefiningCharacteristic_SymplecticSL2(4, q, opts);
                if not normaliser then
                    size := SizeSL(2, 7);
                    SetSize(S, size);
                fi;
                Add(result, S);
            fi;
            return result;
        fi;
        if (e = 1 and p <> 7 and p mod 12 in [1, 5, 7, 11]) then
            # 2.A6 (p mod 12 in [5, 7]), 2.S6 (p mod 12 in [1, 11])
            LR := ReadAsFunction(Filename(CM_c9lib, "2a6d4.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 12 in [5, 7] then
                    size := 720;
                else
                    size := 1440;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 12 in [1, 11] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 7 then
            # 2.A7
            LR := ReadAsFunction(Filename(CM_c9lib, "2a7d4.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                size := 5040;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
        fi;
        if p >= 5 and q > 7 then
            # 2.L2q
            S := AlmostSimpleDefiningCharacteristic_SymplecticSL2(4, q, opts);
            if not normaliser then
                size := SizeSL(2, q);
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
        if p = 2 and IsOddInt(e) and e > 1 then
            # Szq
            if normaliser then
                Add(result, Group(Concatenation(GeneratorsOfGroup(Sz(q)),
                                                [Z(q) * IdentityMat(n, Integers)])));
            else
                Add(result, ConjugateToStandardForm(Sz(q), "S", GF(q)));
            fi;
        fi;
    elif n = 6 then
        if novelties then
            if (e = 1 and p mod 8 in [3, 5] and p mod 5 in [1, 4]) then
                # 2.A5
                LR := ReadAsFunction(Filename(CM_c9lib, "sl25d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not normaliser then
                    size := 120;
                    SetSize(S[1], size);
                fi;
                Add(result, S[1]);
            fi;
            if q = 9 then
                # 2.L_2(7)
                LR := ReadAsFunction(Filename(CM_c9lib, "sl27d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not normaliser then
                    size := 2 * SizePSL(2, 7);
                    SetSize(S[1], size);
                    SetSize(S[2], size);
                fi;
                # CSp(6, 9) stabilises each class, so the second one comes
                # from the other constituent, not from conjugation
                Add(result, S[1]);
                if all then
                    Add(result, S[2]);
                fi;
            fi;
            if (e = 1 and p mod 60 in [19, 29, 31, 41]) then
                # 2 x U_3(3)
                LR := ReadAsFunction(Filename(CM_c9lib, "u33d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not normaliser then
                    size := 2 * SizePSU(3, 3);
                    SetSize(S[1], size);
                fi;
                Add(result, S[1]);
            fi;
            return result;
        fi;
        if e = 1 and (p mod 8 in [1, 7] or
                      (p mod 8 in [3, 5] and p mod 5 in [2, 3])) then
            # 2.S5 (p mod 8 in [1, 7]) or 2.A5 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "sl25d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 8 in [1, 7] then
                    size := 240;
                else
                    size := 120;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 8 in [1, 7] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 16 in [1, 15]) or
           (e = 1 and p mod 16 in [7, 9] and p <> 7) or
           (e = 2 and p mod 16 in [3, 5, 11, 13] and p <> 3) then
            # 2.L2_7.2 (e = 1 and p mod 16 in [1, 15]) or 2.L2_7 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "sl27d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if (e = 1 and p mod 16 in [1, 15]) then
                    size := 2 * SizePSL(2, 7) * 2;
                else
                    size := 2 * SizePSL(2, 7);
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all and p mod 16 in [1, 15] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
                Append(result, ConjugatesInGeneralGroup(S[2], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if (e = 1 and p mod 13 in [1, 3, 4, 9, 10, 12]) or
           (e = 2 and p mod 13 in [2, 5, 6, 7, 8, 11] and p <> 2) then
            # 2.L2_13
            LR := ReadAsFunction(Filename(CM_c9lib, "sl213d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                size := 2 * SizePSL(2, 13);
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1) and
           (p mod 12 in [1, 11] or (p mod 12 in [5, 7] and p mod 5 in [2, 3])) then
            # U33.2 (p mod 12 in [1, 11]) or U33 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "u33d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 12 in [1, 11] then
                    size := 2 * SizePSU(3, 3) * 2;
                else
                    size := 2 * SizePSU(3, 3);
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 12 in [1, 11] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 5 in [0, 1, 4]) or
           (e = 2 and p mod 5 in [2, 3] and p <> 2) then
            # 2.J2
            LR := ReadAsFunction(Filename(CM_c9lib, "2j2d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                size := 1209600;
                SetSize(S[1], size);
            fi;
            if all and p <> 5 then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 9 then
            # 2.A7
            S := ReadAsFunction(Filename(CM_c9lib, "2a7d6f9.g"))();
            if normaliser then
                S := Group(Concatenation(GeneratorsOfGroup(S),
                                         [Z(q) * IdentityMat(n, GF(q))]));
            else
                size := 5040;
                SetSize(S, size);
            fi;
            if all then
                Append(result, ConjugatesInGeneralGroup(S, generatorNormSpMinusSp, 2));
            else
                Add(result, S);  # error in Magma: there always c=2
            fi;
        fi;
        if p >= 7 then
            # 2.L2q
            S := AlmostSimpleDefiningCharacteristic_SymplecticSL2(6, q, opts);
            if not normaliser then
                size := 2 * SizePSL(2, q);
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
        if p = 2 then
            M := GModuleByMats(GeneratorsOfGroup(ChevalleyG(q)), GF(q));
            C := List(MTX.CollectedFactors(M), c -> c[1]);
            A := Group(MTX.Generators(First(C, c -> MTX.Dimension(c) = 6)));
            A := ConjugateToStandardForm(A, "S", GF(q));
            if normaliser then
                A := Group(Concatenation(GeneratorsOfGroup(A),
                                         [Z(q) * IdentityMat(n, Integers)]));
            fi;
            if not normaliser then
                size := Size(ChevalleyG(q));
                SetSize(A, size);
            fi;
            Add(result, A);
        fi;
    elif n = 8 then
        if novelties then return result; fi;
        if (e = 1 and p mod 12 in [1, 5, 7, 11] and p <> 7) then
            # 2.L27 if p mod 12 in [5, 7], 2.L27.2 if p mod 12 in [1, 11]
            LR := ReadAsFunction(Filename(CM_c9lib, "sl27d8.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 12 in [5, 7] then
                    size := 2 * SizePSL(2, 7);
                else
                    size := 2 * SizePSL(2, 7) * 2;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 12 in [1, 11] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 20 in [1, 9, 11, 19]) or
           (e = 2 and p mod 5 in [2, 3] and p <> 2 and p <> 3) then
            # 2.A6.2_2 if p mod 20 in [1, 19], 2.A6 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "2a6d8.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 20 in [1, 19] then
                    size := 1440;
                else
                    size := 720;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 20 in [1, 19] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 17 in [1, 2, 4, 8, 9, 13, 15, 16]) or
           (e = 2 and p mod 17 in [3, 5, 6, 7, 10, 11, 12, 14]) then
            # 2.L2_17
            LR := ReadAsFunction(Filename(CM_c9lib, "sl217d8.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p = 2 then
                    size := SizePSL(2, 17);
                else
                    size := 2 * SizePSL(2, 17);
                fi;
                SetSize(S[1], size);
            fi;
            if all and p <> 2 then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 2 then
            # S10
            LR := ReadAsFunction(Filename(CM_c9lib, "a10d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                size := 3628800;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
        fi;
        if p >= 11 then
            # 2.L2q
            S := AlmostSimpleDefiningCharacteristic_SymplecticSL2(8, q, opts);
            if not normaliser then
                size := 2 * SizePSL(2, q);
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
        if IsOddInt(q) then
            S := AlmostSimpleDefiningCharacteristic_l2q3dim8(q, opts);
            if not normaliser then
                size := 2 * SizePSL(2, q^3) * 3;
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
    elif n = 10 then
        if novelties then return result; fi;
        if (e = 1 and p mod 16 in [1, 7, 9, 15]) or
           (e = 2 and p mod 16 in [3, 5, 11, 13] and p <> 3) then
            # 2.A6.2_2 if p mod 16 in [1, 15], 2.A6 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "2a6d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 16 in [1, 15] then
                    size := 1440;
                else
                    size := 720;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 16 in [1, 15] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 8 in [1, 3, 5, 7] and p <> 11) then
            # 2.L2_11.2 if p mod 8 in [1, 7], 2.L2_11 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "sl211d10a.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 8 in [1, 7] then
                    size := 2 * SizePSL(2, 11) * 2;
                else
                    size := 2 * SizePSL(2, 11);
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 8 in [1, 7] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 24 in [1, 11, 13, 23] and p <> 11) or
           (e = 2 and p mod 24 in [5, 7, 17, 19]) then
            # 2.L2_11 if p mod 24 in [11, 13], 2.L2_11.2 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "sl211d10b.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 24 in [11, 13] then
                    size := 2 * SizePSL(2, 11);
                else
                    size := 2 * SizePSL(2, 11) * 2;
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all and p mod 24 in [1, 5, 7, 17, 19, 23] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
                Append(result, ConjugatesInGeneralGroup(S[2], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if (e = 1 and p mod 8 in [1, 3, 5, 7]) then
            # U52.2 if p mod 8 in [1, 7], U52 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "u52d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 8 in [1, 7] then
                    size := 2 * SizePSU(5, 2) * 2;
                else
                    size := SizePSU(5, 2) * 2;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 8 in [1, 7] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if p >= 11 then
            # 2.L2q
            S := AlmostSimpleDefiningCharacteristic_SymplecticSL2(10, q, opts);
            if not normaliser then
                size := 2 * SizePSU(2, q);
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
    elif n = 12 then
        if novelties then return result; fi;
        # For p = 2, L2_11 and L2_13 fix a quadratic form, so they lie in
        # O-(12, q) and are not maximal.
        if (e = 1 and p mod 5 in [1, 4] and p <> 11) or
           (e = 2 and p mod 5 in [2, 3] and p <> 2) then
            # 2.L2_11.2 (q mod 20 in [1, 19]), 2.L2_11 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "sl211d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if q mod 20 in [1, 19] then
                    size := 2 * SizePSL(2, 11) * 2;
                else
                    size := 2 * SizePSL(2, 11);
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
            fi;
            if all and p mod 20 in [1, 19] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
                Append(result, ConjugatesInGeneralGroup(S[2], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
                Add(result, S[2]);
            fi;
        fi;
        if (e = 1 and p mod 7 in [1, 6] and p <> 13) or
           (e = 3 and p mod 7 in [2, 3, 4, 5] and p <> 2) then
            # 2.L2_13.2 (q mod 28 in [1, 27]), 2.L2_13 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "sl213d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if q mod 28 in [1, 27] then
                    size := 2 * SizePSL(2, 13) * 2;
                else
                    size := 2 * SizePSL(2, 13);
                fi;
                SetSize(S[1], size);
                SetSize(S[2], size);
                SetSize(S[3], size);
            fi;
            if all and q mod 28 in [1, 27] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
                Append(result, ConjugatesInGeneralGroup(S[2], generatorNormSpMinusSp, 2));
                Append(result, ConjugatesInGeneralGroup(S[3], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
                Add(result, S[2]);
                Add(result, S[3]);
            fi;
        fi;
        if (e = 1 and p mod 5 in [2, 3] and p <> 3) then
            # 2.L2_25 (p <> 2), L2_25.2 (p = 2)
            LR := ReadAsFunction(Filename(CM_c9lib, "sl225d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p <> 2 then
                    size := 2 * SizePSL(2, 25);
                else
                    size := SizePSL(2, 25) * 2;
                fi;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
        fi;
        if (e = 1 and p mod 5 in [0, 1, 4]) or
           (e = 2 and p mod 5 in [2, 3]) then
            # Sp4_5 (p <> 2) or PSp4_5 (p = 2)
            LR := ReadAsFunction(Filename(CM_c9lib, "sp45d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p <> 2 then
                    size := SizeSp(4, 5);
                else
                    size := SizePSp(4, 5);
                fi;
                SetSize(S[1], size);
            fi;
            if all and p <> 2 and p <> 5 then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p <> 2 and p <> 3) then
            # 2.G24.2 (p mod 8 in [1, 7]), 2.G24 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "2g24d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                if p mod 8 in [1, 7] then
                    size := 2 * Size(ChevalleyG(4)) * 2;
                else
                    size := 2 * Size(ChevalleyG(4));
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 8 in [1, 7] then
                Append(result, ConjugatesInGeneralGroup(S[1], generatorNormSpMinusSp, 2));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 3 then
            # 2.Suz
            LR := ReadAsFunction(Filename(CM_c9lib, "6suzd12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                size := 896690995200;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
        fi;
        if q = 2 then
            # S_14
            LR := ReadAsFunction(Filename(CM_c9lib, "a14d13.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not normaliser then
                size := 87178291200;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
        fi;
        if p >= 13 then
            # 2.L2q
            S := AlmostSimpleDefiningCharacteristic_SymplecticSL2(12, q, opts);
            if not normaliser then
                size := 2 * SizePSL(2, q);
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
    fi;
    return result;
end);

InstallGlobalFunction(MaximalSubgroupClassRepsSymplecticGroup,
function(n, q, opts...)
    local maximalSubgroups;

    if Length(opts) = 0 then
        opts := rec(classes := [1..9]);
    elif Length(opts) = 1 and IsList(opts[1]) then
        opts := rec(classes := ShallowCopy(opts[1]));
    elif Length(opts) = 1 and IsRecord(opts[1]) then
        opts := ShallowCopy(opts[1]);
        if not IsBound(opts.classes) then opts.classes := [1..9]; fi;
    else
        ErrorNoReturn("only one optional argument allowed: ",
                      "must be a list or record");
    fi;
    if not IsSubset([1..9], opts.classes) then
        ErrorNoReturn("<classes> must be a subset of [1..9]");
    fi;
    # classes implementing each option; special and general have no effect
    # for Sp
    CM_CheckImplementedOptions(opts, rec(novelties := [9], special := [1..9],
                                         general := [1..9], normaliser := [9]));

    if n < 4 then
        Error("<n> must be at least 4 in case 'S' since",
              " Sp(2, q) and SL(2, q) are isomorphic");
    fi;

    if n = 4 and q = 2 then
        Error("Sp(4, 2) is not quasisimple");
    fi;

    maximalSubgroups := [];

    if 1 in opts.classes then
        # Class C1 subgroups ######################################################
        # Cf. Propositions 3.3.1 (n = 4), 3.5.1 (n = 6), 3.7.1 (n = 8),
        #                  3.9.1 (n = 10), 3.11.1 (n = 12) in [BHR13]
        Append(maximalSubgroups, C1SubgroupsSymplecticGroupGeneric(n, q, opts));
    fi;

    if 2 in opts.classes then
        # Class C2 subgroups ######################################################
        # Cf. Propositions 3.3.3 (n = 4), 3.5.3, 3.5.4 (all n = 6),
        #                  3.7.3, 3.7.4 (all n = 8), 3.9.3, 3.9.4 (all n = 10),
        #                  3.11.3, 3.11.4, 3.11.5, 3.11.6 (all n = 12) in [BHR13]
        if not (n = 4 and q = 3) then
            Append(maximalSubgroups, C2SubgroupsSymplecticGroupGeneric(n, q, opts));
        else
            Add(maximalSubgroups, SpNonDegenerateImprimitives(n, q, 2));
        fi;
    fi;

    if 3 in opts.classes then
        # Class C3 subgroups ######################################################
        # Cf. Propositions 3.3.4 (n = 4), 3.5.5 (n = 6), 3.7.5 (n = 8),
        #                  3.9.5 (n = 10), 3.11.7 (n = 12) in [BHR13]
        if not (n = 4 and q = 3) then
            Append(maximalSubgroups, C3SubgroupsSymplecticGroupGeneric(n, q, opts));
        else
            Add(maximalSubgroups, SymplecticSemilinearSp(n, q, 2));
        fi;
    fi;

    if 4 in opts.classes then
        # Class C4 subgroups ######################################################
        # Cf. Propositions 3.5.6 (n = 6), 3.7.7 (n = 8), 3.9.6 (n = 10),
        #                  3.11.8 (n = 12) in [BHR13]
        # For n = 4, class C4 is empty.
        Append(maximalSubgroups, C4SubgroupsSymplecticGroupGeneric(n, q, opts));
    fi;

    if 5 in opts.classes then
        # Class C5 subgroups ######################################################
        # Cf. Propositions 3.3.5 (n = 4), 3.5.7 (n = 6), 3.7.8 (n = 8),
        #                  3.9.7 (n = 10), 3.11.9 (n = 12) in [BHR13]
        Append(maximalSubgroups, C5SubgroupsSymplecticGroupGeneric(n, q, opts));
    fi;

    if 6 in opts.classes then
        # Class C6 subgroups ######################################################
        # Cf. Propositions 3.3.6 (n = 4), 3.7.9 (n = 8) in [BHR13]
        # For all other n, class C6 is empty.
        Append(maximalSubgroups, C6SubgroupsSymplecticGroupGeneric(n, q, opts));
    fi;

    if 7 in opts.classes then
        # Class C7 subgroups ######################################################
        # Cf. Proposition 3.7.10 (n = 8) in [BHR13]
        # For all other n, class C7 is empty.
        Append(maximalSubgroups, C7SubgroupsSymplecticGroupGeneric(n, q, opts));
    fi;

    if 8 in opts.classes then
        # Class C8 subgroups ######################################################
        # Cf. Propositions 3.3.7 (n = 4), 3.5.8 (n = 6), 3.7.11 (n = 8),
        #                  3.9.8 (n = 10), 3.11.10 (n = 12) in [BHR13]
        if IsEvenInt(q) then
            Append(maximalSubgroups, C8SubgroupsSymplecticGroupGeneric(n, q, opts));
        fi;
    fi;

    if 9 in opts.classes then
        # Class C9 subgroups ######################################################
        # Cf. Theorems 4.10.13 (n = 4), 4.10.14 (n = 6), 4.10.15 (n = 8),
        #              4.10.16 (n = 10), 4.10.17 (n = 12) in [BHR13]
        # Cf. Theorems 5.11.6 (n = 4), 5.11.7 (n = 6), 5.11.8 (n = 8),
        #              5.11.9 (n = 10), 5.11.10 (n = 12) in [BHR13]
        # Cf. Tables 8.13, 8.14, 8.15 (all n = 4), 8.29 (n = 6),
        #            8.49 (n = 8), 8.65 (n = 10), 8.81 (n = 12) in [BHR13]
        Append(maximalSubgroups, C9SubgroupsSymplecticGroupGeneric(n, q, opts));
    fi;

    return maximalSubgroups;

end);

# Return the entry <name> of StandardGeneratorsOfOrthogonalGroup(epsilon, n, q),
# conjugated from StandardOrthogonalForm to the form of Omega(epsilon, n, q);
# the two forms need not agree.
BindGlobal("CM_StandardOrthogonalGeneratorForOmega",
function(epsilon, n, q, name)
    local G;
    G := Group(StandardGeneratorsOfOrthogonalGroup(epsilon, n, q).(name));
    G := CM_ConjugateToGAPOrthogonalForm(G, epsilon, StandardOrthogonalForm(epsilon, n, q).Q, GF(q));
    return GeneratorsOfGroup(G)[1];
end);

# Return an element of SO(epsilon, n, q) \ Omega(epsilon, n, q)
InstallGlobalFunction("SOMinusOmega",
function(epsilon, n, q)
    return CM_StandardOrthogonalGeneratorForOmega(epsilon, n, q, "S");
end);

# Return an element of GO(epsilon, n, q) \ SO(epsilon, n, q)
InstallGlobalFunction("GOMinusSO",
function(epsilon, n, q)
    if not IsOddInt(q) then
        ErrorNoReturn("<q> must be odd");
    fi;
    return CM_StandardOrthogonalGeneratorForOmega(epsilon, n, q, "G");
end);

# Return an element of Normaliser(GL(n, q), GO(epsilon, n, q)) \ GO(epsilon, n, q)
InstallGlobalFunction("NormGOMinusGO",
function(epsilon, n, q)
    return CM_StandardOrthogonalGeneratorForOmega(epsilon, n, q, "D");
end);

# Given a subgroup G of Omega(epsilon, n, q), conjugate it with all products of
# combinations of the elements in the list <gens>. These must be isometries or
# similarities of the forms of G. The elements must be chosen so that the
# conjugates lie in different Omega-classes; which elements do depends on G.
BindGlobal("ConjugatesBySubsetsOfGenerators",
function(G, gens)
    local result, subset;

    result := [];
    for subset in Combinations(gens) do
        if subset = [] then
            Add(result, G);
        else
            Add(result, CM_ConjugateWithForms(G, Product(subset)));
        fi;
    od;

    return result;
end);

# Given a subgroup G of Omega(epsilon, n, q), conjugate it with all products of
# combinations of elements from the set ...
# * ... [GOMinusSO(epsilon, n, q)] if numberOfConjugates = 2, q is odd and n
#       is even
# * ... [SOMinusOmega(epsilon, n, q)] if numberOfConjugates = 2 otherwise
# * ... [SOMinusOmega(epsilon, n, q), GOMinusSO(epsilon, n, q)]
#       if numberOfConjugates = 4
# * ... [SOMinusOmega(epsilon, n, q), GOMinusSO(epsilon, n, q), NormGOMinusGO(epsilon, n, q)]
#       if numberOfConjugates = 8.
# For q odd and n even, the conjugates lie in different Omega-classes only if
# the isometries normalising G all lie in SO (numberOfConjugates = 2), or in
# Omega up to sign (numberOfConjugates = 4). Otherwise use
# ConjugatesBySubsetsOfGenerators.
BindGlobal("ConjugateSubgroupOmega",
function(epsilon, n, q, G, numberOfConjugates)
    local elementsToConjugate;

    if not numberOfConjugates in [1, 2, 4, 8] then
        ErrorNoReturn("<numberOfConjugates> must be one of 1, 2, 4, 8");
    fi;

    if numberOfConjugates = 1 then
        return [G];
    fi;

    # Modulo Omega and scalars, SO \ Omega lies in every subgroup of index 2
    # of the conformal group, so it fixes the class of G if there are only
    # two.
    if numberOfConjugates = 2 and IsOddInt(q) and IsEvenInt(n) then
        return ConjugatesBySubsetsOfGenerators(G, [GOMinusSO(epsilon, n, q)]);
    fi;

    elementsToConjugate := [SOMinusOmega(epsilon, n, q)];
    if numberOfConjugates >= 4 then
        Add(elementsToConjugate, GOMinusSO(epsilon, n, q));
        if numberOfConjugates = 8 then
            Add(elementsToConjugate, NormGOMinusGO(epsilon, n, q));
        fi;
    fi;

    return ConjugatesBySubsetsOfGenerators(G, elementsToConjugate);
end);
    
BindGlobal("C1SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local result, m, G, k, i, all, overgroup;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);

    result := [];

    m := QuoInt(n, 2);

    # Isotropic type, number of conjugates according to Proposition 4.1.20 (I) in [KL90]
    for k in [1..m] do
        # Cf. Tables 3.5.E and 3.5.F in [KL90]
        if (epsilon = 1 and k = m - 1) or (epsilon = -1 and k = m) then
            continue;
        fi;
        G := OmegaStabilizerOfIsotropicSubspace(epsilon, n, q, k, overgroup);
        if epsilon = 1 and k = m and all then
            # The two Omega-classes stabilise spaces in the two families of
            # totally singular m-spaces, which reflections swap.
            Append(result, ConjugateSubgroupOmega(epsilon, n, q, G, 2));
        else
            Add(result, G);
        fi;
    od;

    # Non-degenerate type, number of conjugates according to Proposition 4.1.6 (I) in [KL90]
    if epsilon = 0 then

        for i in 2 * [1..m] do
            # Cf. Proposition 2.3.2 (iii) in [BHR13]
            if (i > 2 or q >= 5) and (n > 3 or q > 11) then
                Add(result, OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, 1, n - i, overgroup));
            fi;
            if (i > 2 or q >= 5 or n <> 5) and (n > 3 or not q in [7, 9]) then
                Add(result, OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, -1, n - i, overgroup));
            fi;
        od;

    else

        for i in [1..m] do
            if IsEvenInt(i) then
                if epsilon = 1 then
                    if i < m then  # in imprimitive group if i = m
                        if i > 2 or q > 3 then
                            Add(result, OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, 1, i, overgroup));
                        fi;
                        if n <> 8 or i > 2 or all then
                            # conjugate to OmegaStabilizerOfIsotropicSubspace(1, 8, q, 1)
                            # under graph automorphism in case (n, i) = (8, 2)
                            Add(result, OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, -1, i, overgroup));
                        fi;
                    fi;
                else  # epsilon = -1
                    if (i > 2 or q > 3) and not (n = 4 and q = 2) then
                        Add(result, OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, 1, i, overgroup));
                    fi;
                    if i < m and (n <> 6 or q <> 2) then
                        Add(result, OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, -1, i, overgroup));
                    fi;
                fi;
            else
                if i < m and IsOddInt(q) then
                    # The two Omega-classes stabilise subspaces of square and
                    # non-square discriminant, which only similarities swap.
                    G := OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, 0, i, overgroup);
                    if all then
                        Append(result, ConjugatesBySubsetsOfGenerators(G, [NormGOMinusGO(epsilon, n, q)]));
                    else
                        Add(result, G);
                    fi;
                fi;
            fi;
        od;

    fi;

    # Non-singular type, number of conjugates according to Proposition 4.1.7 (I) in [KL90]
    if IsEvenInt(q) then
        Add(result, OmegaStabilizerOfNonSingularVector(epsilon, n, q, overgroup));
    fi;

    return result;
end);

BindGlobal("C2SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local result, factorisation, p, e, squareDiscriminant, listOfms, t, G, m, all,
          overgroup;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);

    result := [];
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];

    squareDiscriminant := epsilon = (-1) ^ QuoInt((q - 1) * n, 4);
    listOfms := Difference(DivisorsInt(n), [n]);

    # Non-degenerate type
    for m in listOfms do

        t := QuoInt(n, m);

        if IsEvenInt(m) then
            # Number of conjugates according to Proposition 4.2.11 (I) in [KL90]
            # These cases are nonmaximal if epsilon = epsilon_0 = 1 according
            # to Proposition 2.3.6 (vii), (viii), (ix), (xi) in [BHR13]
            if epsilon = 1 and (m <> 2 or q > 5) and (m <> 4 or q <> 2) then
                Add(result, OmegaNonDegenerateImprimitives(epsilon, n, q, 1, t, overgroup));
            fi;
            if (-1) ^ t = epsilon and (m <> 2 or q <> 3) then
                Add(result, OmegaNonDegenerateImprimitives(epsilon, n, q, -1, t, overgroup));
            fi;
        else
            # This case is nonmaximal according to Table 3.5.E in [KL90]
            if IsEvenInt(q) then continue; fi;
            # This case is a novelty
            if m = 1 and (e <> 1 or n = 3 and p mod 5 in [1, 4] and p mod 8 in [3, 5]) then
                continue;
            fi;
            # This case is nonmaximal according to Proposition 2.3.6 (x) in [BHR13]
            if q = 3 and m = 3 then continue; fi;
            if IsEvenInt(t) then
                if squareDiscriminant then
                    G := OmegaNonDegenerateImprimitives(epsilon, n, q, 0, t, overgroup);
                    # Number of conjugates according to Proposition 4.2.14 (I) in [KL90]
                    # Non-degenerate type with m = 1 needs special treatment
                    # according to Proposition 4.2.15 in [KL90]
                    # Similarities swap the Omega-classes of decompositions
                    # into m-spaces of square and non-square discriminant;
                    # for m = 1 and q = +-1 mod 8, SO \ Omega splits each of
                    # them in two.
                    if not all then
                        Add(result, G);
                    elif m = 1 then
                        if q mod 8 in [1, 7] then
                            Append(result, ConjugatesBySubsetsOfGenerators(G, [SOMinusOmega(epsilon, n, q),
                                                                               NormGOMinusGO(epsilon, n, q)]));
                        elif n <> 8 then  # in O_8(2) if n = 8
                            Append(result, ConjugatesBySubsetsOfGenerators(G, [NormGOMinusGO(epsilon, n, q)]));
                        fi;
                    else
                        Append(result, ConjugatesBySubsetsOfGenerators(G, [NormGOMinusGO(epsilon, n, q)]));
                    fi;
                fi;
            else  # m*t odd
                G := OmegaNonDegenerateImprimitives(epsilon, n, q, 0, t, overgroup);
                if all and m = 1 and q mod 8 in [1, 7] then
                    Append(result, ConjugateSubgroupOmega(epsilon, n, q, G, 2));
                else
                    Add(result, G);
                fi;
            fi;
        fi;

    od;

    if IsEvenInt(n) then

        # Isotropic type, number of conjugates according to Proposition 4.2.7 (I) in [KL90]
        # Cf. Table 3.5.E in [KL90] and Table 8.50 in [BHR13] (novelty for (n, q) = (8, 3))
        if epsilon = 1 and n mod 4 = 0 and (n <> 8 or q > 3) then
            G := OmegaIsotropicImprimitives(n, q, overgroup);
            # The two totally singular n/2-spaces lie in the same family; as
            # in class C1, reflections swap the families.
            if all then
                Append(result, ConjugateSubgroupOmega(epsilon, n, q, G, 2));
            else
                Add(result, G);
            fi;
        fi;

        # Non-degenerate non-isometric type, number of conjugates is 1 according to Proposition 4.2.16 (I) in [KL90]
        if not squareDiscriminant and IsOddInt(q * QuoInt(n, 2)) then
            Add(result, OmegaNonIsometricImprimitives(epsilon, n, q, overgroup));
        fi;

    fi;

    return result;
end);

# Cf. Tables 3.5.D, 3.5.E, 3.5.F and 3.5.G in [KL90]
BindGlobal("C3SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local result, primeDivisorsOfn, s, orthogonalTypeSubgroup,
    unitaryTypeSubgroup, all, overgroup;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);

    result := [];
    primeDivisorsOfn := PrimeDivisors(n);

    # Where a type below has two Omega-classes, its normaliser in the
    # conformal group contains SO \ Omega and similarities but no element of
    # GO \ SO, so a reflection swaps the classes.

    # type GO(epsilon, n / s, q ^ s)
    for s in primeDivisorsOfn do
        # Cf. Table 8.17 in [BHR13]
        if not n / s > 2 and (n <> 4 or epsilon <> -1 or q = 3) then
            continue;
        fi;

        if s = 2 then
            # if (n, epsilon) = (8, 1), then OrthogonalSemilinearOmega(epsilon, epsilon, n, q)
            # is conjugate to O-(4,q)wr2 under graph automorphism
            if not n mod 4 = 0 or not all and n = 8 and epsilon = 1 then
                continue;
            else
                orthogonalTypeSubgroup := OrthogonalSemilinearOmega(epsilon, epsilon, n, q, overgroup);
                if all and epsilon = 1 then
                    Append(result, ConjugateSubgroupOmega(epsilon, n, q,
                                                          orthogonalTypeSubgroup, 2));
                else
                    Add(result, orthogonalTypeSubgroup);
                fi;
            fi;
        else
            orthogonalTypeSubgroup := GammaLMeetOmega(epsilon, n, q, s, overgroup);
            Add(result, orthogonalTypeSubgroup);
        fi;
    od;

    # type GO(0, n / 2, q ^ 2)
    if n mod 4 = 2 and IsOddInt(q) then
        orthogonalTypeSubgroup := OrthogonalSemilinearOmega(epsilon, 0, n, q, overgroup);
        if q mod 4 = 2 + epsilon or not all then
            Add(result, orthogonalTypeSubgroup);
        else
            Append(result, ConjugateSubgroupOmega(epsilon, n, q,
                                                  orthogonalTypeSubgroup, 2));
        fi;
    fi;

    # type GU(n / 2, q ^ 2)
    # if (n, epsilon) = (8, 1), then UnitarySemilinearOmega(n, q)
    # is conjugate to O-(2,q) x O-(6,q) under graph automorphism
    if (n mod 4 = 2 and epsilon = -1) or (n mod 4 = 0 and epsilon = 1 and (all or n <> 8)) then
        unitaryTypeSubgroup := UnitarySemilinearOmega(n, q, overgroup);
        if all and epsilon = 1 then
            Append(result, ConjugateSubgroupOmega(epsilon, n, q,
                                                  unitaryTypeSubgroup, 2));
        else
            Add(result, unitaryTypeSubgroup);
        fi;
    fi;

    return result;
end);

BindGlobal("C4SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local result, listOfn1s, n2, G, n1, all, overgroup;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);

    result := [];

    listOfn1s := Filtered(DivisorsInt(n), n1 -> n1 <= QuoInt(n, n1));
    RemoveSet(listOfn1s, 1);

    for n1 in listOfn1s do
        n2 := QuoInt(n, n1);

        # These are the symplectic type subgroups
        if epsilon = 1 and IsEvenInt(n1) and IsEvenInt(n2) and n1 < n2 then
            # This is nonmaximal, see Proposition 2.3.22 (iv) in [BHR13]
            if q = 2 and n1 = 2 then continue; fi;
            # if n = 8, SymplecticTensorProductStabilizerInOmega(2, 4, q) is conjugate to O(3,q)xO(5,q) under graph automorphism
            # if q is even, SymplecticTensorProductStabilizerInOmega(2, 4, q) <= irreducible Sp(6,q)
            if n1 = 2 and n2 = 4 and (not all or IsEvenInt(q)) then continue; fi;
            G := SymplecticTensorProductStabilizerInOmega(n1, n2, q, overgroup);
            # number of conjugates according to [KL90] Proposition 4.4.12 (I)
            # The normaliser of G in the conformal group contains no element
            # of GO \ SO, so reflections swap Omega-classes.
            if not all then
                Add(result, G);
            elif IsOddInt(q) and n mod 8 = 0 then
                Append(result, ConjugateSubgroupOmega(epsilon, n, q, G, 4));
            else
                Append(result, ConjugateSubgroupOmega(epsilon, n, q, G, 2));
            fi;
        fi;
        if IsEvenInt(q) or n1 <= 2 then continue; fi;

        # These are the orthogonal type subgroups with epsilon_2 = 0
        if IsOddInt(n1) and IsOddInt(n2) and n1 < n2 then
            # This is nonmaximal, see Table 3.5.D in [KL90]
            if n1 = 3 and q = 3 then continue; fi;
            # number of conjugates is 1 according to [KL90] Proposition 4.4.18 (I)
            Add(result, OrthogonalTensorProductStabilizerInOmega(0, 0, 0, n1, n2, q, overgroup));
        elif IsOddInt(n1) and IsEvenInt(n2) then
            # This is nonmaximal, see Proposition 2.3.22 (v) in [BHR13]
            if n1 = 3 and q = 3 then continue; fi;
            # This is nonmaximal, see Table 3.5.E in [KL90]
            if n2 = 4 and epsilon = 1 then continue; fi;
            # number of conjugates is 1 according to [KL90] Proposition 4.4.17 (I)
            Add(result, OrthogonalTensorProductStabilizerInOmega(epsilon, epsilon, 0, n2, n1, q, overgroup));
        elif IsEvenInt(n1) and IsOddInt(n2) then
            # This is nonmaximal, see Table 3.5.E in [KL90]
            if n1 = 4 and epsilon = 1 then continue; fi;
            # number of conjugates is 1 according to [KL90] Proposition 4.4.17 (I)
            Add(result, OrthogonalTensorProductStabilizerInOmega(epsilon, epsilon, 0, n1, n2, q, overgroup));
        elif epsilon = 1 then  # n1, n2 even (i.e. n mod 4 = 0)

        # These are the orthogonal type subgroups with epsilon_i <> 0

            # This is epsilon_1 = epsilon_2
            if n1 < n2 then
                G := OrthogonalTensorProductStabilizerInOmega(1, -1, -1, n1, n2, q, overgroup);
                # number of conjugates according to [KL90] Proposition 4.4.16 (I)
                if all then
                    Append(result, ConjugateSubgroupOmega(1, n, q, G, 2));
                else
                    Add(result, G);
                fi;
                G := OrthogonalTensorProductStabilizerInOmega(1, 1, 1, n1, n2, q, overgroup);
                # number of conjugates according to [KL90] Proposition 4.4.14 (I)
                if q mod 4 = 3 and (n1 mod 4 = 2 or n2 mod 4 = 2) or n mod 8 = 4 then
                    # The case n1 = 4 is not maximal, see Table 3.5.E in [KL90]
                    if n1 > 4 then
                        if all then
                            Append(result, ConjugateSubgroupOmega(1, n, q, G, 2));
                        else
                            Add(result, G);
                        fi;
                    fi;
                else
                    if all then
                        Append(result, ConjugateSubgroupOmega(1, n, q, G, 4));
                    else
                        Add(result, G);
                    fi;
                fi;
            fi;

            # This is epsilon_1 = 1, epsilon_2 = -1
            # number of conjugates according to [KL90] Proposition 4.4.15 (I)
            G := OrthogonalTensorProductStabilizerInOmega(epsilon, 1, -1, n1, n2, q, overgroup);
            if q mod 4 = 3 and n1 mod 4 = 0 and n2 mod 4 = 2 then
                if all then
                    Append(result, ConjugateSubgroupOmega(1, n, q, G, 4));
                else
                    Add(result, G);
                fi;
            else
                if n1 > 4 then
                    if all then
                        Append(result, ConjugateSubgroupOmega(1, n, q, G, 2));
                    else
                        Add(result, G);
                    fi;
                fi;
            fi;
            if n1 < n2 then  # error in Magma
                # number of conjugates according to [KL90] Proposition 4.4.15 (I)
                G := OrthogonalTensorProductStabilizerInOmega(epsilon, 1, -1, n2, n1, q, overgroup);
                if not all then
                    Add(result, G);
                elif q mod 4 = 3 and n2 mod 4 = 0 and n1 mod 4 = 2 then
                    Append(result, ConjugateSubgroupOmega(1, n, q, G, 4));
                else
                    Append(result, ConjugateSubgroupOmega(1, n, q, G, 2));
                fi;
            fi;
        fi;
    od;

    return result;
end);

BindGlobal("C5SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local factorisationOfq, p, e, listOfrs, result, G,
    numberOfConjugatesPlus, numberOfConjugatesMinus, r, C5Conjugators, all,
    overgroup;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);

    factorisationOfq := PrimePowersInt(q);
    p := factorisationOfq[1];
    e := factorisationOfq[2];

    listOfrs := PrimeDivisors(e);
    result := [];

    C5Conjugators := function(numberOfConjugates)
        if numberOfConjugates = 1 then
            return [];
        elif numberOfConjugates = 2 then
            return [NormGOMinusGO(epsilon, n, q)];
        fi;
        return [SOMinusOmega(epsilon, n, q), NormGOMinusGO(epsilon, n, q)];
    end;

    if epsilon = 0 then

        # number of conjugates according to [KL90] Proposition 4.5.8 (I)
        if 2 in listOfrs then
            G := SubfieldOmega(0, n, p, e, QuoInt(e, 2), 0, overgroup);
            if all then
                Append(result, ConjugateSubgroupOmega(epsilon, n, q, G, 2));
            else
                Add(result, G);
            fi;
            listOfrs := Difference(listOfrs, [2]);
        fi;

    else

        if 2 in listOfrs then

            # number of conjugates according to [KL90] Proposition 4.5.10 (I)
            if epsilon = 1 then
                if not all or IsEvenInt(q) then
                    numberOfConjugatesPlus := 1;
                    numberOfConjugatesMinus := 1;
                elif n mod 4 = 2 and p ^ QuoInt(e, 2) mod 4 = 1 then
                    numberOfConjugatesPlus := 2;
                    numberOfConjugatesMinus := 4;
                else
                    numberOfConjugatesPlus := 4;
                    numberOfConjugatesMinus := 2;
                fi;
                # The normaliser of Omega(epsilon_0, n, q0) contains
                # reflections of square spinor norm over GF(q), and if there
                # are two classes, SO \ Omega; similarities swap the classes.
                G := SubfieldOmega(1, n, p, e, QuoInt(e, 2), 1, overgroup);
                Append(result, ConjugatesBySubsetsOfGenerators(G, C5Conjugators(numberOfConjugatesPlus)));
                G := SubfieldOmega(1, n, p, e, QuoInt(e, 2), -1, overgroup);
                Append(result, ConjugatesBySubsetsOfGenerators(G, C5Conjugators(numberOfConjugatesMinus)));
            fi;
            listOfrs := Difference(listOfrs, [2]);

        fi;

    fi;

    # The number of conjugates here is 1 according to [KL90] Proposition 4.5.8 (I)
    # and Proposition 4.5.10 (I) since r must now be odd.
    for r in listOfrs do
        Add(result, SubfieldOmega(epsilon, n, p, e, QuoInt(e, r), epsilon, overgroup));
    od;

    return result;
end);

BindGlobal("C6SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local factorisationOfq, p, e, factorisationOfn, r, m, result,
    numberOfConjugates, extraspecialNormalizerSubgroup, all, overgroup;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);

    if IsEvenInt(q) then
        return [];
    fi;

    if not IsPrimePowerInt(n) then
        return [];
    fi;

    result := [];
    
    factorisationOfq := PrimePowersInt(q);
    p := factorisationOfq[1];
    e := factorisationOfq[2];
    factorisationOfn := PrimePowersInt(n);
    r := factorisationOfn[1];
    m := factorisationOfn[2];

    # Cf. Table 4.6.B and the corresponding definition in [KL90]
    if epsilon = 1 and r = 2 and e = 1 then
        if n = 8 and q mod 8 in [3, 5] then return result; fi;
        extraspecialNormalizerSubgroup := ExtraspecialNormalizerInOmega(m, q, overgroup);
        # Cf. Tables 3.5.E and 3.5.G in [KL90]
        if not all then
            numberOfConjugates := 1;
        elif (q - 1) mod 8 = 0 or (q - 7) mod 8 = 0 then
            numberOfConjugates := 8;
        else
            numberOfConjugates := 4;
        fi;
        result := ConjugateSubgroupOmega(epsilon, n, q,
                                         extraspecialNormalizerSubgroup,
                                         numberOfConjugates);
    fi;

    return result;
end);

BindGlobal("C7SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local primeDivs, result, listOfts, t, m, numberOfConjugates, G, gcd, all,
          overgroup;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    overgroup := CM_OvergroupOption(opts);

    primeDivs := PrimePowersInt(n);
    if Length(primeDivs) <> 2 then
        return [];
    fi;

    result := [];

    listOfts := DivisorsInt(primeDivs[2]);
    listOfts := Difference(listOfts, [1]);

    if IsOddInt(n) then

        # Cf. [KL90] Proposition 4.7.8 (I)
        if q = 3 and primeDivs[1] = 3 then
            RemoveSet(listOfts, primeDivs[2]);
        fi;

        for t in listOfts do
            # number of conjugates is 1 according to [KL90] Proposition 4.7.8 (I)
            m := primeDivs[1] ^ QuoInt(primeDivs[2], t);
            Add(result, OrthogonalOddTensorInducedDecompositionStabilizerInOmega(m, t, q, overgroup));
        od;

    elif epsilon = 1 then

        for t in listOfts do

            # Cf. Table 3.5.E in [KL90]
            if IsEvenInt(q) then break; fi;

            m := primeDivs[1] ^ QuoInt(primeDivs[2], t);

            # Magma also returns O^+(m,q) wr S_t for m = 4 and t > 2, contrary to [KL90] Table 3.5.E
            if m >= 6 then

                # number of conjugates according to [KL90] Proposition 4.7.6 (I)
                if t = 2 and m mod 4 = 2 or not all then
                    numberOfConjugates := 1;
                elif t = 3 and m mod 4 = 2 and q mod 4 = 3 then
                    numberOfConjugates := 2;
                else
                    numberOfConjugates := 4;
                fi;

                G := OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(1, m, t, q, overgroup);
                Append(result, ConjugateSubgroupOmega(1, n, q, G, numberOfConjugates));

            fi;

            if m >= 4 then

                # number of conjugates according to [KL90] Proposition 4.7.7 (I)
                if t = 2 and m mod 4 = 2 or not all then
                    numberOfConjugates := 1;
                elif t = 2 and m mod 4 = 0 then
                    numberOfConjugates := 2;
                elif t = 3 and m mod 4 = 2 and q mod 4 = 1 then
                    numberOfConjugates := 2;
                else
                    numberOfConjugates := 4;
                fi;

                G := OrthogonalEvenTensorInducedDecompositionStabilizerInOmega(-1, m, t, q, overgroup);
                Append(result, ConjugateSubgroupOmega(1, n, q, G, numberOfConjugates));

            fi;

        od;

        # Cf. [KL90] Proposition 4.7.5 (I)
        if q in [2, 3] and primeDivs[1] = 2 then
            RemoveSet(listOfts, primeDivs[2]);
        fi;

        gcd := Gcd(2, q - 1);
        for t in listOfts do

            m := primeDivs[1] ^ QuoInt(primeDivs[2], t);

            if IsEvenInt(q * t) and IsEvenInt(m) and (IsOddInt(q) or m > 4) then

                # number of conjugates according to [KL90] Proposition 4.7.5 (I)
                if t = 2 and m mod 4 = 2 or not all then
                    numberOfConjugates := 1;
                else
                    numberOfConjugates := 2 * gcd;
                fi;

                G := SymplecticTensorInducedDecompositionStabilizerInOmega(m, t, q, overgroup);
                Append(result, ConjugateSubgroupOmega(1, n, q, G, numberOfConjugates));

            fi;

        od;

    fi;

    return result;
end);

BindGlobal("C9SubgroupsOrthogonalGroupGeneric",
function(epsilon, n, q, opts...)
    local all, novelties, special, general, normaliser,
          result, factorisation, p, e, generatorSOMinusOmega, generatorGOMinusSO,
          generatorNormGOMinusGO, LR, S, size, elementsToConjugate;

    if Length(opts) = 0 then opts := rec(); else opts := opts[1]; fi;
    all := not IsBound(opts.all) or opts.all;  # default to true
    novelties := IsBound(opts.novelties) and opts.novelties;  # default to false
    special := IsBound(opts.special) and opts.special;  # default to false
    general := IsBound(opts.general) and opts.general;  # default to false
    normaliser := IsBound(opts.normaliser) and opts.normaliser;  # default to false

    result := [];
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    generatorSOMinusOmega := SOMinusOmega(epsilon, n, q);
    if IsOddInt(q) then
        generatorGOMinusSO := GOMinusSO(epsilon, n, q);
        if IsEvenInt(n) then
            generatorNormGOMinusGO := NormGOMinusGO(epsilon, n, q);
        fi;
    fi;

    if n = 3 then
        if novelties then return result; fi;
        if (e = 1 and p mod 5 in [1, 4]) or
           (e = 2 and p <> 2 and p mod 5 in [2, 3]) then
            # A5
            LR := ReadAsFunction(Filename(CM_c9lib, "a5d3.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := 60;
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 4 then
        # must have epsilon -1
        if novelties then return result; fi;
        if (e = 1 and p <> 2 and p mod 5 in [2, 3]) then
            # A5
            LR := ReadAsFunction(Filename(CM_c9lib, "a5d4.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := 60;
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
    elif n = 5 then
        if novelties then
            if q = 7 then
                # L2q
                S := AlmostSimpleDefiningCharacteristic_OrthogSL2(5, q, opts);
                if not special and not general and not normaliser then
                    size := SizePSL(2, q);
                    SetSize(S, size);
                fi;
                Add(result, S);
            fi;
            return result;
        fi;
        if (e = 1 and p <> 7 and p mod 12 in [1, 5, 7, 11]) then
            # A6 (p mod 12 in [5, 7]) or S6 (p mod 12 in [1, 11])
            LR := ReadAsFunction(Filename(CM_c9lib, "a6d5.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                if p mod 12 in [5, 7] then
                    size := 360;
                else
                    size := 720;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 12 in [1, 11] then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 7 then
            # A7
            LR := ReadAsFunction(Filename(CM_c9lib, "a7d6.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := 2520;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
        fi;
        if p >= 5 and q > 7 then
            # L2q
            S := AlmostSimpleDefiningCharacteristic_OrthogSL2(5, q, opts);
            if not special and not general and not normaliser then
                size := SizePSL(2, q);
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
    elif n = 6 then
        if novelties then
            if e = 1 and ((epsilon = 1 and p mod 7 in [1, 2, 4]) or
                          (epsilon = -1 and p mod 7 in [3, 5, 6])) then
                # L_2(7)
                LR := ReadAsFunction(Filename(CM_c9lib, "l27d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    if epsilon = 1 then
                        size := QuoInt(Gcd(q - 1, 4), 2) * SizePSL(2, 7);
                    else
                        size := QuoInt(Gcd(q + 1, 4), 2) * SizePSL(2, 7);
                    fi;
                    SetSize(S[1], size);
                fi;
                if all and q mod 4 = 1 then
                    if epsilon = -1 then
                        elementsToConjugate := [generatorNormGOMinusGO];
                    else
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorNormGOMinusGO];
                    fi;
                elif all and q mod 4 = 3 then
                    if epsilon = 1 then
                        elementsToConjugate := [generatorNormGOMinusGO];
                    else
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorNormGOMinusGO];
                    fi;
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            return result;
        fi;
        if epsilon = 1 then
            if e = 1 and p mod 7 in [1, 2, 4] then
                # A7
                LR := ReadAsFunction(Filename(CM_c9lib, "a7d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    if p = 2 then
                        size := 2520;
                    else
                        size := QuoInt(Gcd(q - 1, 4), 2) * 2520;
                    fi;
                    SetSize(S[1], size);
                fi;
                if all and q mod 4 = 1 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and q mod 4 = 3 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if e = 1 and p mod 6 = 1 then
                # U42
                LR := ReadAsFunction(Filename(CM_c9lib, "u42d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := QuoInt(Gcd(q - 1, 4), 2) * SizePSU(4, 2);
                    SetSize(S[1], size);
                fi;
                if all and q mod 4 = 1 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and q mod 4 = 3 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
        elif epsilon = -1 then
            if e = 1 and p mod 7 in [3, 5, 6] then
                # A7
                LR := ReadAsFunction(Filename(CM_c9lib, "a7d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := QuoInt(Gcd(q + 1, 4), 2) * 2520;
                    SetSize(S[1], size);
                fi;
                if all and q mod 4 = 3 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and q mod 4 = 1 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if e = 1 and p mod 6 = 5 then
                # U42
                LR := ReadAsFunction(Filename(CM_c9lib, "u42d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := QuoInt(Gcd(q + 1, 4), 2) * SizePSU(4, 2);
                    SetSize(S[1], size);
                fi;
                if all and q mod 4 = 3 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and q mod 4 = 1 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if q = 3 then
                # 2.L34
                LR := ReadAsFunction(Filename(CM_c9lib, "6l34d6.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 2 * SizePSL(3, 4);
                    SetSize(S[1], size);
                fi;
                if all then
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorGOMinusSO]));
                else
                    Add(result, S[1]);
                fi;
            fi;
        fi;
    elif n = 7 then
        if novelties then return result; fi;
        if e = 1 then
            # Sp62
            LR := ReadAsFunction(Filename(CM_c9lib, "s62d7.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := SizeSp(6, 2);
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 3 then
            # S9
            LR := ReadAsFunction(Filename(CM_c9lib, "a9d8.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := 362880;
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        S := ChevalleyG(q);
        S := ConjugateToStandardForm(S, "O", GF(q));
        if normaliser then
            S := Group(Concatenation(GeneratorsOfGroup(S),
                                     [Z(q) * IdentityMat(n, Integers)]));
        elif general then
            S := Group(Concatenation(GeneratorsOfGroup(S),
                                     [(-1)*One(GF(q)) * IdentityMat(n, Integers)]));
        fi;
        if all then
            Append(result, ConjugatesBySubsetsOfGenerators(S, [generatorSOMinusOmega]));
        else
            Add(result, S);
        fi;
    elif n = 8 then
        if epsilon = 1 then
            if novelties then return result; fi;
            if (e = 1 and p >= 3) then
                # 2.Omega+(8,2)
                LR := ReadAsFunction(Filename(CM_c9lib, "2o8+2d8.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 2 * SizeOmega(1, 8, 2);
                    SetSize(S[1], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if q = 2 then
                # A9 x3 (all fused under triality)
                LR := ReadAsFunction(Filename(CM_c9lib, "a9d8.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 181440;
                    SetSize(S[1], size);
                fi;
                Add(result, S[1]);
                LR := ReadAsFunction(Filename(CM_c9lib, "2a9d8.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 181440;
                    SetSize(S[1], size);
                fi;
                if all then
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
                else
                    Add(result, S[1]);
                fi;
            fi;
            if q = 5 then
                # A10, 2.A10 (all fused under triality)
                LR := ReadAsFunction(Filename(CM_c9lib, "a10d9.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 3628800;
                    SetSize(S[1], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                LR := ReadAsFunction(Filename(CM_c9lib, "2a10d16.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 3628800;
                    SetSize(S[1], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorGOMinusSO,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                # 2Sz8
                S := ReadAsFunction(Filename(CM_c9lib, "2sz8d8f5.g"))();
                if normaliser then
                    S := GroupByGenerators(Concatenation(GeneratorsOfGroup(S),
                                                         [Z(q) * IdentityMat(5, Integers)]));
                fi;
                if not special and not general and not normaliser then
                    size := 58240;
                    SetSize(S, size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorGOMinusSO,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S, elementsToConjugate));
            fi;
            if (q <> 2 and p <> 3) then
                # PSL(3,q).3 or PSU(3,q).3
                if q mod 3 = 1 then
                    S := AlmostSimpleDefiningCharacteristic_l3qdim8(q, opts);
                else
                    S := AlmostSimpleDefiningCharacteristic_u3qdim8(q, opts);
                fi;
                if not special and not general and not normaliser then
                    if q mod 3 = 1 then
                        size := Gcd(q - 1, 2) * SizePSL(3, q) * 3;
                    else
                        size := Gcd(q - 1, 2) * SizePSU(3, q) * 3;
                    fi;
                    SetSize(S, size);
                fi;
                if all and IsOddInt(q) then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S, elementsToConjugate));
            fi;
            if e mod 3 = 0 then
                S := Group(Concatenation(GeneratorsOfGroup(Chevalley3D4(RootInt(q, 3))),
                                         [(-1)*One(GF(q)) * IdentityMat(8, Integers)]));
                S := ConjugateToStandardForm(S, "O+", GF(q));
                if not special and not general and not normaliser then
                    size := Gcd(q - 1, 2) * Size(Chevalley3D4(RootInt(q, 3)));
                    SetSize(S, size);
                fi;
                if all then
                    if p = 2 then
                        elementsToConjugate := [generatorSOMinusOmega];
                    else
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorGOMinusSO,
                                                generatorNormGOMinusGO];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S, elementsToConjugate));
                else
                    Add(result, S);
                fi;
            fi;
            # 2.O(7,q)
            if normaliser and p <> 2 then
                S := AlmostSimpleDefiningCharacteristic_TwoO72(q);
            else
                S := AlmostSimpleDefiningCharacteristic_TwoO7(q);
            fi;
            if normaliser and p = 2 then
                S := GroupByGenerators(Concatenation(GeneratorsOfGroup(S),
                                                     [Z(q) * IdentityMat(8, Integers)]));
            fi;
            if not special and not general and not normaliser then
                if p = 2 then
                    size := SizeOmega(0, 7, q);
                else
                    size := 2 * SizeOmega(0, 7, q);
                fi;
                SetSize(S, size);
            fi;
            if all then
                if p = 2 then
                    elementsToConjugate := [generatorSOMinusOmega];
                else
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorGOMinusSO];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S, elementsToConjugate));
            else
                Add(result, S);
            fi;
            if IsEvenInt(e) then
                # 2.O^-(8,q^(1/2))
                if normaliser and p <> 2 then
                    S := AlmostSimpleDefiningCharacteristic_TwoOminus82(p ^ QuoInt(e, 2));
                else
                    S := AlmostSimpleDefiningCharacteristic_TwoOminus8(p ^ QuoInt(e, 2));
                fi;
                if normaliser and p = 2 then
                    S := GroupByGenerators(Concatenation(GeneratorsOfGroup(S),
                                                         [Z(q) * IdentityMat(8, Integers)]));
                fi;
                if not special and not general and not normaliser then
                    if p = 2 then
                        size := SizeOmega(-1, 8, p ^ QuoInt(e, 2));
                    else
                        size := 2 * SizeOmega(-1, 8, p ^ QuoInt(e, 2));
                    fi;
                    SetSize(S, size);
                fi;
                if all then
                    if p = 2 then
                        elementsToConjugate := [generatorSOMinusOmega];
                    else
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorGOMinusSO];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S, elementsToConjugate));
                else
                    Add(result, S);
                fi;
            fi;
        elif epsilon = -1 then
            if novelties then return result; fi;
            if p <> 3 then
                # PSL(3,q) or PSU(3,q)
                if q mod 3 = 2 then
                    S := AlmostSimpleDefiningCharacteristic_l3qdim8(q, opts);
                else
                    S := AlmostSimpleDefiningCharacteristic_u3qdim8(q, opts);
                fi;
                if not special and not general and not normaliser then
                    if q mod 3 = 2 then
                        size := SizePSL(3, q);
                    else
                        size := SizePSU(3, q);
                    fi;
                    SetSize(S, size);
                fi;
                if all and IsOddInt(q) then
                    Append(result, ConjugatesBySubsetsOfGenerators(S, [generatorNormGOMinusGO]));
                else
                    Add(result, S);
                fi;
            fi;
        fi;
    elif n = 9 then
        if novelties then return result; fi;
        if (e = 1 and p mod 7 in [1, 6]) or
           (e = 3 and p mod 7 in [2, 3, 4, 5]) then
            LR := ReadAsFunction(Filename(CM_c9lib, "l28d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := SizePSL(2, 8);
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p mod 17 in [1, 2, 4, 8, 9, 13, 15, 16]) or
           (e = 2 and p mod 17 in [3, 5, 6, 7, 10, 11, 12, 14]) then
            LR := ReadAsFunction(Filename(CM_c9lib, "l217d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := SizePSL(2, 17);
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if (e = 1 and p <> 11 and p mod 5 <> 0) then
            # A10 (p mod 5 in [2, 3]) or A10.2 otherwise
            LR := ReadAsFunction(Filename(CM_c9lib, "a10d9.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                if p mod 5 in [2, 3] then
                    size := 1814400;
                else
                    size := 3628800;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 5 in [1, 4] then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 11 then
            # A11.2
            LR := ReadAsFunction(Filename(CM_c9lib, "a11d10.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := 39916800;
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if p >= 11 then
            # L2q
            S := AlmostSimpleDefiningCharacteristic_OrthogSL2(9, q, opts);
            if not special and not general and not normaliser then
                size := SizePSL(2, q) * 2;
                SetSize(S, size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S, [generatorSOMinusOmega]));
            else
                Add(result, S);
            fi;
        fi;
        if q <> 3 then
            # L2q^2
            S := AlmostSimpleDefiningCharacteristic_l2q2dim9(q, opts);
            if not special and not general and not normaliser then
                size := SizePSL(2, q^2) * 2;
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
    elif n = 10 then
        if epsilon = 1 then
            if novelties then
                if (e = 1 and p mod 12 in [1, 5]) then
                    # A6
                    LR := ReadAsFunction(Filename(CM_c9lib, "a6d10.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        if p mod 12 = 1 then
                            size := 1440;
                        else
                            size := 720;
                        fi;
                        SetSize(S[1], size);
                    fi;
                    if all and p mod 12 = 1 then
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorNormGOMinusGO];
                    elif all and p mod 12 = 5 then
                        elementsToConjugate := [generatorNormGOMinusGO];
                    else
                        elementsToConjugate := [];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                fi;
                if (e = 1 and p mod 11 in [1, 3, 4, 5, 9] and p <> 3) then
                    # L211b
                    LR := ReadAsFunction(Filename(CM_c9lib, "l211d10b.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        if p mod 4 = 1 then
                            size := 2 * SizePSL(2, 11);
                        else
                            size := SizePSL(2, 11);
                        fi;
                        SetSize(S[1], size);
                    fi;
                    if all and p mod 4 = 1 then
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorNormGOMinusGO];
                    elif all and p mod 4 = 3 then
                        elementsToConjugate := [generatorNormGOMinusGO];
                    else
                        elementsToConjugate := [];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                fi;
                return result;
            fi;
            if (e = 1 and p mod 11 in [1, 3, 4, 5, 9] and p <> 3) then
                # L2_11a
                LR := ReadAsFunction(Filename(CM_c9lib, "l211d10a.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    if p mod 4 = 1 then
                        size := 2 * SizePSL(2, 11);
                    else
                        size := SizePSL(2, 11);
                    fi;
                    SetSize(S[1], size);
                fi;
                if all and p mod 4 = 1 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and p mod 4 = 3 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if (e = 1 and p mod 11 in [1, 3, 4, 5, 9] and p <> 3) then
                # A11
                LR := ReadAsFunction(Filename(CM_c9lib, "a11d10.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    if p mod 4 = 1 then
                        size := 39916800;
                    else
                        size := 19958400;
                    fi;
                    SetSize(S[1], size);
                fi;
                if all and p mod 4 = 1 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and p mod 4 = 3 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if q = 3 then
                # A12
                LR := ReadAsFunction(Filename(CM_c9lib, "a12d11.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 239500800;
                    SetSize(S[1], size);
                fi;
                if all then
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorNormGOMinusGO]));
                else
                    Add(result, S[1]);
                fi;
            fi;
            if q mod 4 = 1 then
                # Sp4q
                S := AlmostSimpleDefiningCharacteristic_sp4qdim10(q, opts);
                if not special and not general and not normaliser then
                    size := 2 * SizePSp(4, q);
                    SetSize(S, size);
                fi;
                if all then
                    elementsToConjugate := [generatorGOMinusSO,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S, elementsToConjugate));
            fi;
        elif epsilon = -1 then
            if novelties then
                if (e = 1 and p mod 12 in [7, 11]) then
                    # A6
                    LR := ReadAsFunction(Filename(CM_c9lib, "a6d10.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        if p mod 12 = 7 then
                            size := 720;
                        else
                            size := 1440;
                        fi;
                        SetSize(S[1], size);
                    fi;
                    if all and p mod 12 = 11 then
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorNormGOMinusGO];
                    elif all and p mod 12 = 7 then
                        elementsToConjugate := [generatorNormGOMinusGO];
                    else
                        elementsToConjugate := [];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                fi;
                if (e = 1 and p mod 11 in [2, 6, 7, 8, 10]) then
                    # L211b
                    # TODO is this subgroup really maximal for p = 2?
                    # see Proposition 4.9.62 in [BHR13]
                    LR := ReadAsFunction(Filename(CM_c9lib, "l211d10b.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        if p mod 4 = 3 then
                            size := 2 * SizePSL(2, 11);
                        else
                            size := SizePSL(2, 11);
                        fi;
                        SetSize(S[1], size);
                    fi;
                    if all and p mod 4 = 3 then
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorNormGOMinusGO];
                    elif all and p mod 4 = 1 then
                        elementsToConjugate := [generatorNormGOMinusGO];
                    else
                        elementsToConjugate := [];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                fi;
                if q = 2 then
                    # M12
                    LR := ReadAsFunction(Filename(CM_c9lib, "m12d11.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        size := 95040;
                        SetSize(S[1], size);
                    fi;
                    Add(result, S[1]);
                fi;
                if q = 7 then
                    # 2L34d10
                    LR := ReadAsFunction(Filename(CM_c9lib, "2l34d10.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        size := 2 * SizePSL(3, 4);
                        SetSize(S[1], size);
                    fi;
                    if all then
                        Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorNormGOMinusGO]));
                    else
                        Add(result, S[1]);
                    fi;
                fi;
                return result;
            fi;
            if (e = 1 and p mod 11 in [2, 6, 7, 8, 10] and p <> 2) then
                # L2_11
                LR := ReadAsFunction(Filename(CM_c9lib, "l211d10a.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    if p mod 4 = 3 then
                        size := 2 * SizePSL(2, 11);
                    else
                        size := SizePSL(2, 11);
                    fi;
                    SetSize(S[1], size);
                fi;
                if all and p mod 4 = 3 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and p mod 4 = 1 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if (e = 1 and p mod 11 in [2, 6, 7, 8, 10] and p <> 2) then
                # A11
                LR := ReadAsFunction(Filename(CM_c9lib, "a11d10.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    if p mod 4 = 1 then
                        size := 19958400;
                    else
                        size := 39916800;
                    fi;
                    SetSize(S[1], size);
                fi;
                if all and p mod 4 = 3 then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                elif all and p mod 4 = 1 then
                    elementsToConjugate := [generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if q = 2 then
                # A12
                LR := ReadAsFunction(Filename(CM_c9lib, "a12d11.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 239500800;
                    SetSize(S[1], size);
                fi;
                Add(result, S[1]);
            fi;
            if q = 7 then
                # 2.M22
                LR := ReadAsFunction(Filename(CM_c9lib, "2m22d10.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 887040;
                    SetSize(S[1], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if q mod 4 = 3 then
                # Sp4q
                S := AlmostSimpleDefiningCharacteristic_sp4qdim10(q, opts);
                if not special and not general and not normaliser then
                    size := 2 * SizePSp(4, q);
                    SetSize(S, size);
                fi;
                if all then
                    elementsToConjugate := [generatorGOMinusSO,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S, elementsToConjugate));
            fi;
        fi;
    elif n = 11 then
        if (e = 1 and Gcd(p, 24) = 1 and p <> 13) then
            # A12 (p mod 24 in [7, 11, 13, 17]) or A12.2 (p mod 24 in [1, 5, 19, 23])
            LR := ReadAsFunction(Filename(CM_c9lib, "a12d11.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                if p mod 24 in [7, 11, 13, 17] then
                    size := 239500800;
                else
                    size := 479001600;
                fi;
                SetSize(S[1], size);
            fi;
            if all and p mod 24 in [1, 5, 19, 23] then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if q = 13 then
            # A13
            LR := ReadAsFunction(Filename(CM_c9lib, "a13d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := 3113510400;
                SetSize(S[1], size);
            fi;
            Add(result, S[1]);
            # L33.2
            LR := ReadAsFunction(Filename(CM_c9lib, "l33d12.g"))();
            S := ModularReductionOfIntegralLattice(LR, q, opts);
            if not special and not general and not normaliser then
                size := SizePSL(3, 3) * 2;
                SetSize(S[1], size);
            fi;
            if all then
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorSOMinusOmega]));
            else
                Add(result, S[1]);
            fi;
        fi;
        if p >= 11 and q <> 11 then
            # L2q
            S := AlmostSimpleDefiningCharacteristic_OrthogSL2(11, q, opts);
            if not special and not general and not normaliser then
                size := SizePSL(2, q);
                SetSize(S, size);
            fi;
            Add(result, S);
        fi;
    elif n = 12 then
        if epsilon = 1 then
            if novelties then
                if (e = 1 and p mod 13 in [1, 3, 4, 9, 10, 12] and p <> 3) then
                    # L33
                    LR := ReadAsFunction(Filename(CM_c9lib, "l33d12.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        size := 2 * SizePSL(3, 3);
                        SetSize(S[1], size);
                    fi;
                    if all and p mod 12 in [1, 11] then
                        elementsToConjugate := [generatorGOMinusSO,
                                                generatorNormGOMinusGO];
                    elif all then
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorGOMinusSO];
                    else
                        elementsToConjugate := [];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                fi;
                if (e = 1 and p >= 5 and p mod 24 in [5, 7, 11, 13, 17, 19]) then
                    # 2.M12
                    LR := ReadAsFunction(Filename(CM_c9lib, "2m12d12.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        size := 2 * 95040;
                        SetSize(S[1], size);
                    fi;
                    if all and p mod 24 in [11, 13] then
                        elementsToConjugate := [generatorGOMinusSO,
                                                generatorNormGOMinusGO];
                    elif all then
                        elementsToConjugate := [generatorSOMinusOmega,
                                                generatorGOMinusSO];
                    else
                        elementsToConjugate := [];
                    fi;
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                fi;
                return result;
            fi;
            if (e = 1 and p mod 55 in [1, 16, 19, 24, 26, 29, 31, 36, 39, 54]) then
                # L2_11
                LR := ReadAsFunction(Filename(CM_c9lib, "l211d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 2 * SizePSL(2, 11);
                    SetSize(S[1], size);
                    SetSize(S[2], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                Append(result, ConjugatesBySubsetsOfGenerators(S[2], elementsToConjugate));
            fi;
            if (p mod 13 in [1, 3, 4, 9, 10, 12]) and
               ((e = 1 and p mod 7 in [1, 6]) or
                (e = 3 and p mod 7 in [2, 3, 4, 5])) then
                # L2_13
                LR := ReadAsFunction(Filename(CM_c9lib, "l213d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 2 * SizePSL(2, 13);
                    SetSize(S[1], size);
                    SetSize(S[2], size);
                    SetSize(S[3], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
                Append(result, ConjugatesBySubsetsOfGenerators(S[2], elementsToConjugate));
                Append(result, ConjugatesBySubsetsOfGenerators(S[3], elementsToConjugate));
            fi;
            if (e = 1 and p mod 13 in [1, 3, 4, 9, 10, 12]) then
                # A13
                LR := ReadAsFunction(Filename(CM_c9lib, "a13d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 6227020800;
                    SetSize(S[1], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if (e = 1 and p >= 5 and p mod 24 in [1, 23]) then
                # 2.M12.2
                LR := ReadAsFunction(Filename(CM_c9lib, "2m12d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 2 * 95040 * 2;
                    SetSize(S[1], size);
                fi;
                if all then
                    elementsToConjugate := [generatorSOMinusOmega,
                                            generatorGOMinusSO,
                                            generatorNormGOMinusGO];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
        elif epsilon = -1 then
            if novelties then
                if (e = 1 and p mod 13 in [2, 5, 6, 7, 8, 11] and p mod 12 in [5, 7]) then
                    # L33
                    LR := ReadAsFunction(Filename(CM_c9lib, "l33d12.g"))();
                    S := ModularReductionOfIntegralLattice(LR, q, opts);
                    if not special and not general and not normaliser then
                        size := SizePSL(3, 3);
                        SetSize(S[1], size);
                    fi;
                    if all then
                        Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorGOMinusSO]));
                    else
                        Add(result, S[1]);
                    fi;
                fi;
                return result;
            fi;
            if (e = 1 and p mod 55 in [4, 6, 9, 14, 21, 34, 41, 46, 49, 51]) or
               (e = 2 and p mod 5 in [2, 3]) then
                # L2_11
                LR := ReadAsFunction(Filename(CM_c9lib, "l211d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := SizePSL(2, 11);
                    SetSize(S[1], size);
                    SetSize(S[2], size);
                fi;
                if all and p <> 2 then
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorNormGOMinusGO]));
                    Append(result, ConjugatesBySubsetsOfGenerators(S[2], [generatorNormGOMinusGO]));
                else
                    Add(result, S[1]);
                    Add(result, S[2]);
                fi;
            fi;
            if (p mod 13 in [2, 5, 6, 7, 8, 11]) and
               ((e = 1 and p mod 7 in [1, 6]) or
                (e = 3 and p mod 7 in [2, 3, 4, 5])) then
                # L2_13
                LR := ReadAsFunction(Filename(CM_c9lib, "l213d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := SizePSL(2, 13);
                    SetSize(S[1], size);
                    SetSize(S[2], size);
                    SetSize(S[3], size);
                fi;
                if all and p <> 2 then
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorNormGOMinusGO]));
                    Append(result, ConjugatesBySubsetsOfGenerators(S[2], [generatorNormGOMinusGO]));
                    Append(result, ConjugatesBySubsetsOfGenerators(S[3], [generatorNormGOMinusGO]));
                else
                    Add(result, S[1]);
                    Add(result, S[2]);
                    Add(result, S[3]);
                fi;
            fi;
            if (e = 1 and p mod 13 in [2, 5, 6, 7, 8, 11] and p mod 12 in [1, 2, 11]) then
                # L33.2
                LR := ReadAsFunction(Filename(CM_c9lib, "l33d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := SizePSL(3, 3) * 2;
                    SetSize(S[1], size);
                fi;
                if all and p mod 12 in [1, 11] then
                    elementsToConjugate := [generatorGOMinusSO,
                                            generatorNormGOMinusGO];
                elif all and p = 2 then
                    elementsToConjugate := [generatorSOMinusOmega];
                else
                    elementsToConjugate := [];
                fi;
                Append(result, ConjugatesBySubsetsOfGenerators(S[1], elementsToConjugate));
            fi;
            if (e = 1 and p mod 13 in [2, 5, 6, 7, 8, 11] and p <> 7) then
                # A13
                LR := ReadAsFunction(Filename(CM_c9lib, "a13d12.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 3113510400;
                    SetSize(S[1], size);
                fi;
                if all and p <> 2 then
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorNormGOMinusGO]));
                else
                    Add(result, S[1]);
                fi;
            fi;
            if q = 7 then
                # A14
                LR := ReadAsFunction(Filename(CM_c9lib, "a14d13.g"))();
                S := ModularReductionOfIntegralLattice(LR, q, opts);
                if not special and not general and not normaliser then
                    size := 43589145600;
                    SetSize(S[1], size);
                fi;
                if all then
                    Append(result, ConjugatesBySubsetsOfGenerators(S[1], [generatorNormGOMinusGO]));
                else
                    Add(result, S[1]);
                fi;
            fi;
        fi;
    fi;
    return result;
end);

# Return the intersections with Omega(epsilon, n, q) of the novelty maximal
# subgroups of almost simple groups with socle P Omega(epsilon, n, q), in the
# classes opts.classes, as in Magma's ClassicalMaximals; with an overgroup
# option, their normalisers instead. They are the subgroups that the tables in
# Chapter 8 of [BHR13] list as maximal only in extensions of
# P Omega(epsilon, n, q), and those of Table 3.5.H of [KL90].
BindGlobal("NoveltiesOrthogonalGroup",
function(epsilon, n, q, opts)
    local overgroup, all, factorisation, p, e, m, result, Conjugates, G, d2;

    overgroup := CM_OvergroupOption(opts);
    all := not IsBound(opts.all) or opts.all;  # default to true
    factorisation := PrimePowersInt(q);
    p := factorisation[1];
    e := factorisation[2];
    m := QuoInt(n, 2);
    result := [];

    # G and, if all is true, its conjugates under products of <conjugators>,
    # which lie in different Omega-classes
    Conjugates := function(G, conjugators)
        if all then
            return ConjugatesBySubsetsOfGenerators(G, conjugators);
        fi;
        return [G];
    end;

    if 1 in opts.classes then
        if n = 3 and q in [7, 9, 11] then
            # D_{q - 1} and D_{q + 1}, cf. Table 8.7 of [BHR13]
            Add(result, OmegaStabilizerOfNonDegenerateSubspace(0, 3, q, 1, 1, overgroup));
            if q <> 11 then
                Add(result, OmegaStabilizerOfNonDegenerateSubspace(0, 3, q, -1, 1, overgroup));
            fi;
        fi;
        if epsilon = 1 then
            # contained in the stabilizers of the two totally singular
            # m-spaces containing the (m - 1)-space, swapped by the graph
            # automorphism
            Add(result, OmegaStabilizerOfIsotropicSubspace(1, n, q, m - 1, overgroup));
        fi;
        if IsEvenInt(n) and q = 3 then
            Add(result, OmegaStabilizerOfNonDegenerateSubspace(epsilon, n, q, 1, 2, overgroup));
        fi;
        if n = 8 and epsilon = 1 then
            # Table 8.50 of [BHR13]
            Add(result, OmegaPlus8StabilizerOfIsotropicPointInPlane(q, overgroup));
            G := OmegaPlus8StabilizerOfIsotropicPointInSolid(q, overgroup);
            if all then
                Append(result, ConjugateSubgroupOmega(1, n, q, G, 2));
            else
                Add(result, G);
            fi;
            G := OmegaPlus8G2(q, overgroup);
            if IsOddInt(q) then
                Append(result, Conjugates(G, [SOMinusOmega(1, n, q), NormGOMinusGO(1, n, q)]));
            else
                Add(result, G);
            fi;
            # Magma's KlLine22 also for q = 2
            if q >= 3 then
                Add(result, OmegaPlus8StabilizerOfPlusLineAndPlanes(q, overgroup));
            fi;
            Add(result, OmegaPlus8StabilizerOfMinusLineAndGU3(q, overgroup));
        fi;
    fi;

    if 2 in opts.classes then
        if IsEvenInt(n) and epsilon = (-1) ^ m and q = 3 then
            Add(result, OmegaNonDegenerateImprimitives(epsilon, n, q, -1, m, overgroup));
        elif epsilon = 1 and q = 5 then
            Add(result, OmegaNonDegenerateImprimitives(epsilon, n, q, 1, m, overgroup));
        fi;
        if epsilon = 1 and n mod 4 = 2 then
            # the two totally singular m-spaces lie in different families
            Add(result, OmegaIsotropicImprimitives(n, q, overgroup));
        fi;
        if n = 3 and e = 1 and p mod 5 in [1, 4] and p mod 8 in [3, 5] then
            # A_4 < A_5, but S_4 is maximal in PGL(2, p), cf. Table 8.7 of
            # [BHR13]; Magma does not require q = p
            Add(result, OmegaNonDegenerateImprimitives(0, 3, q, 0, 3, overgroup));
        fi;
        if n = 8 and epsilon = 1 then
            if q = 3 then
                G := OmegaIsotropicImprimitives(n, q, overgroup);
                if all then
                    Append(result, ConjugateSubgroupOmega(1, n, q, G, 2));
                else
                    Add(result, G);
                fi;
            fi;
            if IsOddInt(q) and e = 1 then
                if p mod 8 in [3, 5] then
                    Append(result, Conjugates(OmegaNonDegenerateImprimitives(1, n, q, 0, n, overgroup),
                                              [NormGOMinusGO(1, n, q)]));
                fi;
                Append(result, Conjugates(OmegaPlus8ImprimitiveAGL32(q, overgroup),
                                          [SOMinusOmega(1, n, q), NormGOMinusGO(1, n, q)]));
            fi;
            Add(result, OmegaPlus8ImprimitiveSemilinear(q, overgroup));
        fi;
    fi;

    if 3 in opts.classes then
        if n = 4 and q = 3 and epsilon = -1 then
            Add(result, OrthogonalSemilinearOmega(-1, -1, n, q, overgroup));
        fi;
    fi;

    if 4 in opts.classes then
        if epsilon = 1 and IsOddInt(q) and n mod 4 = 0 and n > 8 then
            # O+(4, q) \otimes O(n / 4, q), cf. Table 3.5.H of [KL90]
            d2 := n / 4;
            if IsOddInt(d2) then
                if d2 <> 3 or q <> 3 then
                    Add(result, OrthogonalTensorProductStabilizerInOmega(1, 1, 0, 4, d2, q, overgroup));
                fi;
            else
                if q mod 4 = 3 and d2 mod 4 = 2 then
                    G := OrthogonalTensorProductStabilizerInOmega(1, 1, 1, 4, d2, q, overgroup);
                else
                    G := OrthogonalTensorProductStabilizerInOmega(1, 1, -1, 4, d2, q, overgroup);
                fi;
                if all then
                    Append(result, ConjugateSubgroupOmega(1, n, q, G, 2));
                else
                    Add(result, G);
                fi;
            fi;
        fi;
    fi;

    if 6 in opts.classes then
        if n = 8 and epsilon = 1 and e = 1 and q mod 8 in [3, 5] then
            G := ExtraspecialNormalizerInOmega(3, q, overgroup);
            if all then
                Append(result, ConjugateSubgroupOmega(1, n, q, G, 4));
            else
                Add(result, G);
            fi;
        fi;
    fi;

    if 9 in opts.classes then
        Append(result, C9SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    return result;
end);

InstallGlobalFunction(MaximalSubgroupClassRepsOrthogonalGroup,
function(epsilon, n, q, opts...)
    local maximalSubgroups;

    if Length(opts) = 0 then
        opts := rec(classes := [1..9]);
    elif Length(opts) = 1 and IsList(opts[1]) then
        opts := rec(classes := ShallowCopy(opts[1]));
    elif Length(opts) = 1 and IsRecord(opts[1]) then
        opts := ShallowCopy(opts[1]);
        if not IsBound(opts.classes) then opts.classes := [1..9]; fi;
    else
        ErrorNoReturn("only one optional argument allowed: ",
                      "must be a list or record");
    fi;
    if not IsSubset([1..9], opts.classes) then
        ErrorNoReturn("<classes> must be a subset of [1..9]");
    fi;
    # classes implementing each option
    CM_CheckImplementedOptions(opts, rec(novelties := [1..9], special := [1..9],
                                         general := [1..9], normaliser := [1..9]));

    if epsilon = 0 and IsEvenInt(n) then
        ErrorNoReturn("Degree must be odd for type 'O'");
    elif epsilon <> 0 and IsOddInt(n) then
        ErrorNoReturn("Degree must be even for types 'O+' or 'O-'");
    fi;

    if n < 3 then
        Error("<n> must be at least 3 in cases 'O', 'O+' or 'O-'");
    fi;

    if (n = 3 and q <= 3) then
        Error("O(3,2) and O(3,3) are soluble");
    fi;

    if (epsilon = 1 and n = 4) then
        Error("O^+(4,q) is not quasisimple");
    fi;

    if IsBound(opts.novelties) and opts.novelties then
        return NoveltiesOrthogonalGroup(epsilon, n, q, opts);
    fi;

    maximalSubgroups := [];

    if 1 in opts.classes then
        # Class C1 subgroups ######################################################
        # Cf. Propositions 3.6.1 (n = 7), 3.7.1 (n = 8), 3.8.1 (n = 9),
        # 3.9.1 (n = 10), 3.10.1 (n = 11), 3.11.1 (n = 12) in [BHR13]
        # Cf. Tables 8.7 (n = 3), 8.17 (n = 4), 8.22 (n = 5),
        # 8.31, 8.33 (all n = 6), 8.39 (n = 7), 8.50, 8.52 (all n = 8),
        # 8.58 (n = 9), 8.66, 8.68 (all n = 10), 8.74 (n = 11),
        # 8.82, 8.84 (all n = 12) in [BHR13]
        Append(maximalSubgroups, C1SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    if 2 in opts.classes then
        # Class C2 subgroups ######################################################
        # Cf. Propositions 3.6.2 (n = 7), 3.7.2, 3.7.3, 3.7.4 (all n = 8),
        # 3.8.2 (n = 9), 3.9.2, 3.9.3, 3.9.4 (all n = 10), 3.10.2 (n = 11),
        # 3.11.2, 3.11.3, 3.11.4, 3.11.5, 3.11.6 (all n = 12) in [BHR13]
        # Cf. Tables 8.7 (n = 3), 8.22 (n = 5), 8.31, 8.33 (all n = 6),
        # 8.39 (n = 7), 8.50 (n = 8), 8.58 (n = 9), 8.66, 8.68 (all n = 10),
        # 8.74 (n = 11), 8.82, 8.84 (all n = 12) in [BHR13]
        Append(maximalSubgroups, C2SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    if 3 in opts.classes then
        # Class C3 subgroups ######################################################
        # Cf. Propositions 3.6.3 (n = 7), 3.7.5 (n = 8), 3.8.3 (n = 9),
        # 3.9.5 (n = 10), 3.10.3 (n = 11) and 3.11.7 (n = 12) in [BHR13]
        # Cf. Tables 8.17 (n = 4), 8.31, 8.33 (all n = 6), 8.50, 8.52 (all n = 8),
        # 8.58 (n = 9), 8.66, 8.68 (all n = 10), 8.82, 8.84 (all n = 12)
        # in [BHR13]
        Append(maximalSubgroups, C3SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    if 4 in opts.classes then
        # Class C4 subgroups ######################################################
        # Cf. Propositions 3.7.7 (n = 8), 3.9.6 (n = 10), 3.11.8 (n = 12) in [BHR13]
        # Cf. Tables 8.50 (n = 8), 8.82, 8.84 (all n = 12) in [BHR13]
        # For all other n, class C4 is empty.
        Append(maximalSubgroups, C4SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    if 5 in opts.classes then
        # Class C5 subgroups ######################################################
        # Cf. Propositions 3.6.3 (n = 7), 3.7.8 (n = 8), 3.8.4 (n = 9),
        # 3.9.7 (n = 10), 3.10.3 (n = 11), 3.11.9 (n = 12) in [BHR13]
        # Cf. Tables 8.7 (n = 3), 8.17 (n = 4), 8.22 (n = 5),
        # 8.31, 8.33 (all n = 6), 8.39 (n = 7), 8.50, 8.52 (all n = 8), 8.58 (n = 9),
        # 8.66, 8.68 (all n = 10), 8.74 (n = 11), 8.82, 8.84 (all n = 12)
        # in [BHR13]
        Append(maximalSubgroups, C5SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    if 6 in opts.classes then
        # Class C6 subgroups ######################################################
        # Cf. Proposition 3.7.9 (n = 8) in [BHR13]
        # Cf. Table 8.50 (n = 8) in [BHR13]
        # For all other n, class C6 is empty.
        Append(maximalSubgroups, C6SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    if 7 in opts.classes then
        # Class C7 subgroups ######################################################
        # Cf. Proposition 3.8.6 (n = 9) in [BHR13]
        # Cf. Table 8.58 (n = 9) in [BHR13]
        # For all other n, class C7 is empty.
        Append(maximalSubgroups, C7SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    if 9 in opts.classes then
        # Class C9 subgroups ######################################################
        # Cf. Theorems 4.10.18 (n = 7), 4.10.19 (n = 8), 4.10.20 (n = 9),
        #              4.10.21 (n = 10), 4.10.22 (n = 11),
        #              4.10.23 (n = 12) in [BHR13]
        # Cf. Theorems 5.11.11 (n = 7), 5.11.12 (n = 8), 5.11.13 (n = 9),
        #              5.11.14 (n = 10), 5.11.15 (n = 11),
        #              5.11.16 (n = 12) in [BHR13]
        # Cf. Tables 8.7 (n = 3), 8.17 (n = 4), 8.23 (n = 5),
        #            8.32, 8.34 (all n = 6), 8.40 (n = 7),
        #            8.50, 8.53 (all n = 8), 8.59 (n = 9),
        #            8.67, 8.69 (all n = 10), 8.75 (n = 11),
        #            8.83, 8.85 (all n = 12) in [BHR13]
        Append(maximalSubgroups, C9SubgroupsOrthogonalGroupGeneric(epsilon, n, q, opts));
    fi;

    return maximalSubgroups;
end);
