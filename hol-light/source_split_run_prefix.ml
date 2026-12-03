(* Recover the exact starting prefix from a literal accepted install run.
   Constant extensions and freshly named table extensions are derived from
   the actual seven declaration branches, including generated blocks. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_table_records;;
open Source_table_invariant;;
open Source_full_invariant;;
open Source_split_install;;
open Source_split_trace;;
open Source_split_geometry;;
open Source_split_table_fresh;;
open Source_split_view;;
let SOURCE_SPLIT_FIND_APPEND_NONE = prove
 (`!added:constant_info list. !before n.
   find_const(APPEND added before)n=NONE ==> find_const before n=NONE`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;find_const] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]);;
let SOURCE_SPLIT_FULL_TAIL_HIDDEN = prove
 (`!before after n. source_splitFullTail before after /\ source_fullFind after n=NONE ==>
   source_fullFind before n=NONE`,
  REWRITE_TAC[SOURCE_SPLIT_FULL_TAIL;SOURCE_FULL_FIND] THEN MESON_TAC[SOURCE_SPLIT_FIND_APPEND_NONE]);;
let SOURCE_SPLIT_TABLE_TAIL_EARLIER = prove
 (`!early later a b. source_splitFullTail early later /\ source_splitTableTail later a b ==>
   source_splitTableTail early a b`,
  REWRITE_TAC[SOURCE_SPLIT_TABLE_TAIL] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_SPLIT_FULL_TAIL_HIDDEN;ALL_MEM]);;
let SOURCE_SPLIT_EXTENDS = new_definition
 `source_splitExtends before after <=> source_splitFullTail before after /\
   source_splitTableTail before before after`;;
let SOURCE_SPLIT_EXTENDS_REFL = prove
 (`!fe. source_splitExtends fe fe`,
  REWRITE_TAC[SOURCE_SPLIT_EXTENDS] THEN
  MESON_TAC[SOURCE_SPLIT_FULL_TAIL_REFL;SOURCE_SPLIT_TABLE_TAIL_SAME]);;
let SOURCE_SPLIT_EXTENDS_TRANS = prove
 (`!a b c. source_splitExtends a b /\ source_splitExtends b c ==> source_splitExtends a c`,
  REWRITE_TAC[SOURCE_SPLIT_EXTENDS] THEN
  MESON_TAC[SOURCE_SPLIT_FULL_TAIL_TRANS;SOURCE_SPLIT_TABLE_TAIL_EARLIER;SOURCE_SPLIT_TABLE_TAIL_TRANS]);;
let SOURCE_SPLIT_INSTALL_WF = prove
 (`!decl r pins i fe pend out pend'.
   source_fullTablesWF fe /\ source_splitInstallStep r pins i fe pend decl=INR(out,pend') ==>
   source_fullTablesWF out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_FULL_DECL_WF;SOURCE_FULL_ADD_CONST_TABLES_WF]);;
let SOURCE_SPLIT_INSTALL_EXTENDS = prove
 (`!decl r pins i fe pend out pend'.
   source_splitInstallStep r pins i fe pend decl=INR(out,pend') ==>
   source_splitExtends fe out`,
  REWRITE_TAC[SOURCE_SPLIT_EXTENDS] THEN
  MESON_TAC[SOURCE_SPLIT_INSTALL_RESULT_TAIL;SOURCE_SPLIT_INSTALL_TABLE_FRESH]);;
let SOURCE_SPLIT_DECL_FRAME = prove
 (`!r pins i fe pend decl j out pend'.
   source_fullTablesWF fe /\ source_splitInstallDecl r pins(i,fe,pend)decl=INR(j,out,pend') ==>
   source_fullTablesWF out /\ source_splitExtends fe out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_INSTALL_DECL;FST;SND;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitInstallStep r pins i fe pend decl`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_INSTALL_WF;SOURCE_SPLIT_INSTALL_EXTENDS;PAIR]);;
let SOURCE_SPLIT_RUN_FRAME = prove
 (`!ds r pins i before pend j after pend'.
   source_fullTablesWF before /\ source_splitInstallRun r pins ds(i,before,pend)(j,after,pend') ==>
   source_fullTablesWF after /\ source_splitExtends before after`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;SOURCE_SPLIT_INSTALL_FOLD;injectivity "sum";PAIR_EQ] THEN
    MESON_TAC[SOURCE_SPLIT_EXTENDS_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;SOURCE_SPLIT_INSTALL_FOLD;
    SOURCE_SPLIT_TAGGED_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `mid:num#source_full_env#source_split_pending list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`r:source_calls`;`pins:nat_pin_set list`;`i:num`;`before:source_full_env`;
    `pend:source_split_pending list`;`h:kdeclaration`;`FST(mid:num#source_full_env#source_split_pending list)`;
    `FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`]SOURCE_SPLIT_DECL_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`pins:nat_pin_set list`;
    `FST(mid:num#source_full_env#source_split_pending list)`;
    `FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`;
    `j:num`;`after:source_full_env`;`pend':source_split_pending list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;PAIR];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_EXTENDS_TRANS]);;
let SOURCE_SPLIT_ACTUAL_RUN_PREFIX = prove
 (`!r pins ds i before pend j after pend'.
   source_fullTablesWF before /\ source_splitInstallRun r pins ds(i,before,pend)(j,after,pend') ==>
   source_splitView after(LENGTH(source_fullConsts before))=before`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_splitExtends before after` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_RUN_FRAME];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_EXTENDS;SOURCE_SPLIT_FULL_TAIL;SOURCE_SPLIT_TABLE_TAIL;SOURCE_SPLIT_PREFIX_EXACT]);;
let SOURCE_SPLIT_CHECKED_TABLES_WF = prove
 (`!r pins ds out. source_splitCheckDecls r pins ds=INR out ==> source_fullTablesWF out`,
  REWRITE_TAC[SOURCE_SPLIT_CHECKED_TRACE] THEN
  MESON_TAC[SOURCE_SPLIT_RUN_FRAME;SOURCE_FULL_EMPTY_TABLES_WF]);;
let source_split_run_prefix_theorems=[
 "SOURCE_SPLIT_FIND_APPEND_NONE",SOURCE_SPLIT_FIND_APPEND_NONE;
 "SOURCE_SPLIT_FULL_TAIL_HIDDEN",SOURCE_SPLIT_FULL_TAIL_HIDDEN;
 "SOURCE_SPLIT_TABLE_TAIL_EARLIER",SOURCE_SPLIT_TABLE_TAIL_EARLIER;
 "SOURCE_SPLIT_EXTENDS_REFL",SOURCE_SPLIT_EXTENDS_REFL;
 "SOURCE_SPLIT_EXTENDS_TRANS",SOURCE_SPLIT_EXTENDS_TRANS;
 "SOURCE_SPLIT_INSTALL_WF",SOURCE_SPLIT_INSTALL_WF;
 "SOURCE_SPLIT_INSTALL_EXTENDS",SOURCE_SPLIT_INSTALL_EXTENDS;
 "SOURCE_SPLIT_DECL_FRAME",SOURCE_SPLIT_DECL_FRAME;
 "SOURCE_SPLIT_RUN_FRAME",SOURCE_SPLIT_RUN_FRAME;
 "SOURCE_SPLIT_ACTUAL_RUN_PREFIX",SOURCE_SPLIT_ACTUAL_RUN_PREFIX;
 "SOURCE_SPLIT_CHECKED_TABLES_WF",SOURCE_SPLIT_CHECKED_TABLES_WF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT RUN PREFIX VERIFIED] %s\n%!" name)source_split_run_prefix_theorems;;
