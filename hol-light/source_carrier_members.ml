(* Elimination of the actual primitive least fixed point. Its operator laws
   give the original normalized constructor fibres, not a surrogate carrier. *)
open Con_leche;;
open Set_theory_tuple;;
open Source_ctor_operator;;
let SOURCE_CARRIER_FIBRE = prove
 (`!S cval env phi w k iws indices frame fields results m idx. SetTheory S /\
   (?l. c_isClosedTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)l) /\
   c_monoTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results) /\
   c_mapsTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results) /\
   m<k /\ st_mem S idx(indices m) ==>
   st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx=
    source_blockFibre S cval env phi w(iws m)
     (frame(source_ctorCarrier S cval env phi w k iws indices frame fields results))(fields m)(results m)idx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TRANS_TAC EQ_TRANS
    `st_app S(source_ctorOperator S cval env phi w iws indices frame fields results
      (source_ctorCarrier S cval env phi w k iws indices frame fields results)m)idx` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[SOURCE_CTOR_CARRIER;st_app] THEN
    MATCH_MP_TAC C_APP_LFPTUPLE_EQ THEN ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_OPERATOR_FIBRE THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CARRIER_MEMBERS = prove
 (`!S cval env phi w k iws indices frame fields results m idx z. SetTheory S /\
   (?l. c_isClosedTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)l) /\
   c_monoTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results) /\
   c_mapsTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results) /\
   m<k /\ st_mem S idx(indices m) ==>
   (st_mem S z(st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx) <=>
    ?j fs xs. source_nthOption(fields m)j=SOME fs /\
     source_spineFit S cval env phi(frame(source_ctorCarrier S cval env phi w k iws indices frame fields results))fs xs /\
     source_indexValue S cval env phi(iws m)
      (source_consValues xs(frame(source_ctorCarrier S cval env phi w k iws indices frame fields results)))
      (source_getDefault(results m)j[])=idx /\ z=source_injection S w j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_CARRIER_FIBRE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS]]);;
let source_carrier_members_theorems=[
 "SOURCE_CARRIER_FIBRE",SOURCE_CARRIER_FIBRE;
 "SOURCE_CARRIER_MEMBERS",SOURCE_CARRIER_MEMBERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CARRIER MEMBERS VERIFIED] %s\n%!" name)source_carrier_members_theorems;;
