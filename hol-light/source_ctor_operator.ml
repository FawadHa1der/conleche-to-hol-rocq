(* The indexed constructor operator and its primitive least fixed point.
   These are concrete sets, rather than an assumed carrier or constructor
   membership law. Positivity and accessibility obligations remain explicit
   here so that the source checking stages can discharge them separately. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_hole_frames;;
open Source_hole_spines;;
open Source_guarded_towers;;
open Source_ctor_sums;;
open Source_ctor_levels;;
let SOURCE_CTOR_OPERATOR = new_definition
 `source_ctorOperator S cval env phi w iws indices (frame:(num->V)->num->V) fields results x (m:num)=
  c_famOf(st_core S)
   (\idx. source_blockFibre S cval env phi w(iws m)(frame x)(fields m)(results m)idx)(indices m)`;;
let SOURCE_CTOR_CARRIER = new_definition
 `source_ctorCarrier S cval env phi w k iws indices frame fields results=
  c_lfpTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)`;;
let SOURCE_OPERATOR_FIBRE = prove
 (`!S cval env phi w iws indices frame fields results x m idx.
   SetTheory S /\ st_mem S idx(indices m) ==>
   st_app S(source_ctorOperator S cval env phi w iws indices frame fields results x m)idx=
   source_blockFibre S cval env phi w(iws m)(frame x)(fields m)(results m)idx`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_OPERATOR;SET_THEORY;st_mem;st_app] THEN
  SIMP_TAC[C_APP_FAMOF]);;
let SOURCE_OPERATOR_MAPS = prove
 (`!S cval env phi w k iws indices frame fields results. SetTheory S /\
   (!x m j fs. c_inTupleSpace(st_core S)w k indices x /\ m<k /\
    source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi(frame x)w fs) ==>
   c_mapsTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_mapsTuple] THEN
  X_GEN_TAC `x:num->V` THEN DISCH_TAC THEN REWRITE_TAC[c_inTupleSpace] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CTOR_OPERATOR] THEN
  MATCH_MP_TAC C_FAMOF_MEM_FAMSPACE THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
  X_GEN_TAC `idx:V` THEN DISCH_TAC THEN REWRITE_TAC[GSYM st_mem] THEN
  MATCH_MP_TAC SOURCE_BLOCK_FIBRE_STRICT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_OPERATOR_MONO = prove
 (`!S cval env phi w k iws indices frame fields results. SetTheory S /\
   (!x y m. c_inTupleSpace(st_core S)w k indices x /\ c_inTupleSpace(st_core S)w k indices y /\
    c_tupleLe(st_core S)k indices x y /\ m<k ==>
    ?r. r(frame x)(frame y) /\
     (!j fs. source_nthOption(fields m)j=SOME fs ==>
      source_teleMono S cval env phi r fs /\
      ALL(source_constOn S cval env phi(source_underTele S cval env phi r fs))(source_getDefault(results m)j[]))) ==>
   c_monoTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_monoTuple] THEN
  MAP_EVERY X_GEN_TAC [`x:num->V`;`y:num->V`] THEN STRIP_TAC THEN
  REWRITE_TAC[c_tupleLe;c_famLe] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  X_GEN_TAC `idx:V` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`x:num->V`;`y:num->V`;`m:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(num->V)->(num->V)->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM st_app;GSYM st_mem;GSYM SOURCE_SUBSET_V] THEN
  ASM_SIMP_TAC[SOURCE_OPERATOR_FIBRE;st_mem] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `r:(num->V)->(num->V)->bool`;`w:num`;`(iws:num->num)m`;`(fields:num->(kexpr list)list)m`;
   `(results:num->(kexpr list)list)m`] SOURCE_BLOCK_FIBRE_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`(frame:(num->V)->num->V)x`;`(frame:(num->V)->num->V)y`;`idx:V`]) THEN
  ASM_REWRITE_TAC[SOURCE_SUBSET_V;c_subset;st_mem]);;
let SOURCE_CARRIER_TYPED = prove
 (`!S cval env phi w k iws indices frame fields results. SetTheory S ==>
   c_inTupleSpace(st_core S)w k indices(source_ctorCarrier S cval env phi w k iws indices frame fields results)`,
  REWRITE_TAC[SOURCE_CTOR_CARRIER;SET_THEORY] THEN MESON_TAC[C_LFPTUPLE_MEM]);;
let SOURCE_CONSTRUCTOR_IN_CARRIER = prove
 (`!S cval env phi w k iws indices frame fields results m idx j fs xs. SetTheory S /\
   (?l. c_isClosedTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results)l) /\
   c_monoTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results) /\
   c_mapsTuple(st_core S)w k indices(source_ctorOperator S cval env phi w iws indices frame fields results) /\
   m<k /\ st_mem S idx(indices m) /\ source_nthOption(fields m)j=SOME fs /\
   source_spineFit S cval env phi(frame(source_ctorCarrier S cval env phi w k iws indices frame fields results))fs xs /\
   source_indexValue S cval env phi(iws m)
    (source_consValues xs(frame(source_ctorCarrier S cval env phi w k iws indices frame fields results)))
    (source_getDefault(results m)j[])=idx ==>
   st_mem S(source_injection S w j xs)
    (st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_app S(source_ctorCarrier S cval env phi w k iws indices frame fields results m)idx=
   source_blockFibre S cval env phi w(iws m)
    (frame(source_ctorCarrier S cval env phi w k iws indices frame fields results))(fields m)(results m)idx`
   SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `st_app S(source_ctorOperator S cval env phi w iws indices frame fields results
       (source_ctorCarrier S cval env phi w k iws indices frame fields results)m)idx` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[SOURCE_CTOR_CARRIER;st_app] THEN
      MATCH_MP_TAC C_APP_LFPTUPLE_EQ THEN ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC SOURCE_OPERATOR_FIBRE THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS] THEN MAP_EVERY EXISTS_TAC[`j:num`;`fs:kexpr list`;`xs:V list`] THEN
    ASM_REWRITE_TAC[]]);;
let source_ctor_operator_theorems = [
 "SOURCE_OPERATOR_FIBRE",SOURCE_OPERATOR_FIBRE;
 "SOURCE_OPERATOR_MAPS",SOURCE_OPERATOR_MAPS;
 "SOURCE_OPERATOR_MONO",SOURCE_OPERATOR_MONO;
 "SOURCE_CARRIER_TYPED",SOURCE_CARRIER_TYPED;
 "SOURCE_CONSTRUCTOR_IN_CARRIER",SOURCE_CONSTRUCTOR_IN_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR OPERATOR VERIFIED] %s\n%!" name)source_ctor_operator_theorems;;
