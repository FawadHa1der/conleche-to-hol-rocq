(* Actual frozen-slot guards used after an installer publishes its
   result. Pointer equality is represented by its structural meaning;
   slot identities and counters are checked data, not model premises. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_table_records;;
open Source_block_shape;;
open Source_nest_syntax;;
let SOURCE_FROZEN_SLOT_GET = new_definition
 `source_frozenSlotGet slots k j=
   if k<LENGTH slots then
    if j<LENGTH(FST(EL k slots)) then SOME(EL j(FST(EL k slots))) else NONE
   else NONE`;;
let SOURCE_FROZEN_SLOT_TABLES = new_definition
 `source_frozenSlotTables (slots:(constant_info list#source_proj_table list)list) k=
   if k<LENGTH slots then SOME(SND(EL k slots)) else NONE`;;
let SOURCE_FROZEN_SLOT_OK = new_definition
 `source_frozenSlotOK B slots Q v ci <=>
   match B(ci_name ci) with NONE -> F | SOME(c,k,j) ->
    c=v /\ source_frozenSlotGet slots k j=SOME ci /\ source_frozenSlotTables slots k=SOME Q`;;
let SOURCE_FROZEN_SLOT_OK_SPEC = prove
 (`!B slots Q v ci.source_frozenSlotOK B slots Q v ci <=>
   ?k j.B(ci_name ci)=SOME(v,k,j) /\ source_frozenSlotGet slots k j=SOME ci /\
    source_frozenSlotTables slots k=SOME Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FROZEN_SLOT_OK] THEN
  STRUCT_CASES_TAC(ISPEC `B(ci_name ci):(num#num#num)option`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN
  MP_TAC(ISPEC `a:num#num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `kj:num#num` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `kj:num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[injectivity "option";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_FROZEN_FIND_SLOTS = prove
 (`!B slots v n.source_frozenBaseFind(SourceFrozenBase B slots v)n=
   match B n with NONE -> NONE | SOME(c,k,j) ->
    if c<v then source_frozenSlotGet slots k j else NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FROZEN_BASE_FIND] THEN
  STRUCT_CASES_TAC(ISPEC `B(n:kname):(num#num#num)option`(cases "option")) THEN
  REWRITE_TAC[] THEN MP_TAC(ISPEC `a:num#num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `kj:num#num` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `kj:num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SOURCE_FROZEN_SLOT_GET] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_FROZEN_TABLE_SLOTS = prove
 (`!B slots v n.source_frozenBaseTable(SourceFrozenBase B slots v)n=
   match B n with NONE -> NONE | SOME(c,k,j) ->
    if c<v then source_optionBind(source_frozenSlotTables slots k)(source_tableLast n) else NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FROZEN_BASE_TABLE] THEN
  STRUCT_CASES_TAC(ISPEC `B(n:kname):(num#num#num)option`(cases "option")) THEN
  REWRITE_TAC[] THEN MP_TAC(ISPEC `a:num#num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `kj:num#num` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `kj:num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SOURCE_FROZEN_SLOT_TABLES;SOURCE_OPTION_BIND] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_OPTION_BIND]));;
let SOURCE_FROZEN_BASE_INJ = new_definition
 `source_frozenBaseInj B <=> !n1 n2 c k1 j1 k2 j2.
   B n1=SOME(c,k1,j1) /\ B n2=SOME(c,k2,j2) ==> n1=n2`;;
let SOURCE_FROZEN_FIND_CHECKED_PUSH = prove
 (`!B slots fe Q ci.
   source_frozenBaseInj B /\ source_indexedBelow fe /\
   (!n.source_frozenBaseFind(SourceFrozenBase B slots(source_indexedVisible fe))n=source_indexedFind fe n) /\
   source_frozenSlotOK B slots Q(source_indexedVisible fe)ci ==>
   !n.source_frozenBaseFind(SourceFrozenBase B slots(source_indexedVisible(source_indexedPush fe ci)))n=
    source_indexedFind(source_indexedPush fe ci)n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FROZEN_SLOT_OK_SPEC] THEN STRIP_TAC THEN
  X_GEN_TAC `n:kname` THEN ASM_SIMP_TAC[SOURCE_INDEXED_BELOW_FIND_PUSH;SOURCE_INDEXED_PUSH_READS] THEN
  ASM_CASES_TAC `ci_name ci=n` THENL
   [ASM_REWRITE_TAC[SOURCE_FROZEN_FIND_SLOTS;ARITH_RULE `v<v+1`];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_indexedFind fe n=
   source_frozenBaseFind(SourceFrozenBase B slots(source_indexedVisible fe))n` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FROZEN_FIND_SLOTS] THEN
  STRUCT_CASES_TAC(ISPEC `B(n:kname):(num#num#num)option`(cases "option")) THEN
  REWRITE_TAC[] THEN MP_TAC(ISPEC `a:num#num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `kj:num#num` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `kj:num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k':num`(X_CHOOSE_THEN `j':num` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `~(c=source_indexedVisible fe)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FROZEN_BASE_INJ];ALL_TAC] THEN
  SUBGOAL_THEN `(c<source_indexedVisible fe+1 <=> c<source_indexedVisible fe)` SUBST1_TAC THENL
   [ASM_ARITH_TAC;REWRITE_TAC[]]);;
let SOURCE_FROZEN_SLOTS_OK = new_recursive_definition list_RECURSION
 `(!B slots Q v.source_frozenSlotsOK [] B slots Q v=T) /\
  (!ci cs B slots Q v.source_frozenSlotsOK(CONS ci cs)B slots Q v <=>
   source_frozenSlotOK B slots Q v ci /\ source_frozenSlotsOK cs B slots Q(v+1))`;;
let SOURCE_FROZEN_COMMIT_OK = new_definition
 `source_frozenCommitOK B slots v cs Q <=>
   source_frozenSlotsOK cs B slots Q v /\
   ALL(\tbl.?ci.MEM ci cs /\ ci_name ci=source_tableStruct tbl)Q`;;
let SOURCE_FROZEN_FIND_CHECKED_PUSHES = prove
 (`!cs B slots fe Q.
   source_frozenBaseInj B /\ source_indexedBelow fe /\
   (!n.source_frozenBaseFind(SourceFrozenBase B slots(source_indexedVisible fe))n=source_indexedFind fe n) /\
   source_frozenSlotsOK cs B slots Q(source_indexedVisible fe) ==>
   !n.source_frozenBaseFind(SourceFrozenBase B slots(source_indexedVisible(source_indexedPushAll cs fe)))n=
    source_indexedFind(source_indexedPushAll cs fe)n`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;SOURCE_FROZEN_SLOTS_OK] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_BELOW_PUSH;SOURCE_INDEXED_PUSH_READS] THEN
  ASM_MESON_TAC[SOURCE_FROZEN_FIND_CHECKED_PUSH]);;
let SOURCE_FROZEN_SLOTS_MEMBER = prove
 (`!cs B slots Q v ci.source_frozenSlotsOK cs B slots Q v /\ MEM ci cs ==>
   ?c k j.B(ci_name ci)=SOME(c,k,j) /\ v<=c /\ c<v+LENGTH cs /\
    source_frozenSlotTables slots k=SOME Q`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FROZEN_SLOTS_OK;MEM] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ASSUME `source_frozenSlotOK B slots Q v h`) THEN
    REWRITE_TAC[SOURCE_FROZEN_SLOT_OK_SPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`v:num`;`k:num`;`j:num`] THEN ASM_REWRITE_TAC[LE_REFL;LENGTH] THEN ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL[`B:kname->(num#num#num)option`;
      `slots:(constant_info list#source_proj_table list)list`;`Q:source_proj_table list`;`v+1`;`ci:constant_info`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC[`c:num`;`k:num`;`j:num`] THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC]);;
let SOURCE_FROZEN_SLOTS_COVER = prove
 (`!cs B slots Q v c.source_frozenSlotsOK cs B slots Q v /\ v<=c /\ c<v+LENGTH cs ==>
   ?ci k j.MEM ci cs /\ B(ci_name ci)=SOME(c,k,j)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FROZEN_SLOTS_OK;LENGTH] THEN STRIP_TAC THEN
  ASM_CASES_TAC `c=v` THENL
   [ASM_MESON_TAC[SOURCE_FROZEN_SLOT_OK_SPEC;MEM];ALL_TAC] THEN
  SUBGOAL_THEN `v+1<=c /\ c<(v+1)+LENGTH(t:constant_info list)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_MESON_TAC[MEM]);;
let source_indexed_frozen_slots_theorems=[
 "SOURCE_FROZEN_SLOT_OK_SPEC",SOURCE_FROZEN_SLOT_OK_SPEC;
 "SOURCE_FROZEN_FIND_SLOTS",SOURCE_FROZEN_FIND_SLOTS;
 "SOURCE_FROZEN_TABLE_SLOTS",SOURCE_FROZEN_TABLE_SLOTS;
 "SOURCE_FROZEN_FIND_CHECKED_PUSH",SOURCE_FROZEN_FIND_CHECKED_PUSH;
 "SOURCE_FROZEN_FIND_CHECKED_PUSHES",SOURCE_FROZEN_FIND_CHECKED_PUSHES;
 "SOURCE_FROZEN_SLOTS_MEMBER",SOURCE_FROZEN_SLOTS_MEMBER;
 "SOURCE_FROZEN_SLOTS_COVER",SOURCE_FROZEN_SLOTS_COVER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED FROZEN SLOTS VERIFIED] %s\n%!" name)source_indexed_frozen_slots_theorems;;
