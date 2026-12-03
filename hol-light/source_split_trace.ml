(* Driver receipts are runs of the literal installer. Only successful
   operational steps occur in this relation; semantic model facts are not
   constructor premises. Pending records stay in their original order. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_split_install;;
let source_split_install_run_rules,source_split_install_run_induct,
    source_split_install_run_cases = new_inductive_definition
 `(!r pins p. source_splitInstallRun r pins [] p p) /\
  (!r pins decl ds p next out.
    source_splitInstallDecl r pins p decl=INR next /\
    source_splitInstallRun r pins ds next out ==>
    source_splitInstallRun r pins(CONS decl ds)p out)`;;
let SOURCE_SPLIT_INSTALL_RUN_FOLD = prove
 (`!ds r pins p out. source_splitInstallRun r pins ds p out <=>
   source_splitInstallFold r pins p ds=INR out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[source_split_install_run_cases;SOURCE_SPLIT_INSTALL_FOLD;
      distinctness "list";injectivity "sum"] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_split_install_run_cases] THEN
    ASM_REWRITE_TAC[distinctness "list";injectivity "list";SOURCE_SPLIT_INSTALL_FOLD;
      SOURCE_SPLIT_TAGGED_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_SPLIT_INSTALL_RUN_APPEND = prove
 (`!xs ys r pins p out. source_splitInstallRun r pins(APPEND xs ys)p out <=>
   ?mid. source_splitInstallRun r pins xs p mid /\ source_splitInstallRun r pins ys mid out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND;SOURCE_SPLIT_INSTALL_RUN_FOLD;SOURCE_SPLIT_INSTALL_FOLD;injectivity "sum"] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[APPEND] THEN
    GEN_REWRITE_TAC LAND_CONV[source_split_install_run_cases] THEN
    ASM_REWRITE_TAC[distinctness "list";injectivity "list"] THEN
    GEN_REWRITE_TAC (RAND_CONV o BINDER_CONV o LAND_CONV)[source_split_install_run_cases] THEN
    REWRITE_TAC[distinctness "list";injectivity "list"] THEN MESON_TAC[]]);;
let SOURCE_SPLIT_PENDING_EXTENDS = new_definition
 `source_splitPendingExtends (before:source_split_pending list) after <=>
   ?added. after=APPEND before added`;;
let SOURCE_SPLIT_PENDING_REFL = prove
 (`!before. source_splitPendingExtends before before`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_PENDING_EXTENDS] THEN EXISTS_TAC `[]:source_split_pending list` THEN
  REWRITE_TAC[APPEND_NIL]);;
let SOURCE_SPLIT_PENDING_APPEND = prove
 (`!before added. source_splitPendingExtends before(APPEND before added)`,
  REWRITE_TAC[SOURCE_SPLIT_PENDING_EXTENDS] THEN MESON_TAC[]);;
let SOURCE_SPLIT_PENDING_TRANS = prove
 (`!a b c. source_splitPendingExtends a b /\ source_splitPendingExtends b c ==>
   source_splitPendingExtends a c`,
  REWRITE_TAC[SOURCE_SPLIT_PENDING_EXTENDS] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[APPEND_ASSOC]);;
let SOURCE_SPLIT_STEP_PENDING = prove
 (`!decl r pins i fe pend out pend'.
   source_splitInstallStep r pins i fe pend decl=INR(out,pend') ==>
   source_splitPendingExtends pend pend'`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ;SOURCE_SPLIT_RECORD] THEN
  MESON_TAC[SOURCE_SPLIT_PENDING_REFL;SOURCE_SPLIT_PENDING_APPEND]);;
let SOURCE_SPLIT_DECL_PROGRESS = prove
 (`!r pins i fe pend decl j out pend'.
   source_splitInstallDecl r pins(i,fe,pend)decl=INR(j,out,pend') ==>
   j=SUC i /\ source_andPinOk decl /\ source_splitPendingExtends pend pend'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_INSTALL_DECL;FST;SND;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitInstallStep r pins i fe pend decl`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_STEP_PENDING;PAIR]);;
let SOURCE_SPLIT_RUN_PENDING = prove
 (`!ds r pins i fe pend j out pend'.
   source_splitInstallRun r pins ds(i,fe,pend)(j,out,pend') ==>
   source_splitPendingExtends pend pend' /\ j=i+LENGTH ds /\ ALL source_andPinOk ds`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;SOURCE_SPLIT_INSTALL_FOLD;injectivity "sum";
      PAIR_EQ;LENGTH;ADD_CLAUSES;ALL] THEN MESON_TAC[SOURCE_SPLIT_PENDING_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;SOURCE_SPLIT_INSTALL_FOLD;
    SOURCE_SPLIT_TAGGED_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:num#source_full_env#source_split_pending list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`pins:nat_pin_set list`;`i:num`;`fe:source_full_env`;
    `pend:source_split_pending list`;`h:kdeclaration`;`FST(mid:num#source_full_env#source_split_pending list)`;
    `FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`]SOURCE_SPLIT_DECL_PROGRESS) THEN
  ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`pins:nat_pin_set list`;
    `FST(mid:num#source_full_env#source_split_pending list)`;
    `FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`;
    `j:num`;`out:source_full_env`;`pend':source_split_pending list`]) THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_INSTALL_RUN_FOLD;PAIR;LENGTH;ALL;ADD_CLAUSES] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_PENDING_TRANS]);;
let SOURCE_SPLIT_CHECKED_TRACE = prove
 (`!r pins ds out. source_splitCheckDecls r pins ds=INR out <=>
   ?pend. source_splitInstallRun r pins ds(0,source_fullEmpty,[])(LENGTH ds,out,pend) /\
     ALL(\pc. source_splitCheckPending r out pc=INR T)pend`,
  REWRITE_TAC[SOURCE_SPLIT_CHECK_DECLS_RUN;GSYM SOURCE_SPLIT_INSTALL_RUN_FOLD;
    SOURCE_SPLIT_PENDING_LIST_RUN] THEN
  MESON_TAC[SOURCE_SPLIT_RUN_PENDING;ADD_CLAUSES]);;
let source_split_trace_theorems=[
 "SOURCE_SPLIT_INSTALL_RUN_FOLD",SOURCE_SPLIT_INSTALL_RUN_FOLD;
 "SOURCE_SPLIT_INSTALL_RUN_APPEND",SOURCE_SPLIT_INSTALL_RUN_APPEND;
 "SOURCE_SPLIT_PENDING_REFL",SOURCE_SPLIT_PENDING_REFL;
 "SOURCE_SPLIT_PENDING_APPEND",SOURCE_SPLIT_PENDING_APPEND;
 "SOURCE_SPLIT_PENDING_TRANS",SOURCE_SPLIT_PENDING_TRANS;
 "SOURCE_SPLIT_STEP_PENDING",SOURCE_SPLIT_STEP_PENDING;
 "SOURCE_SPLIT_DECL_PROGRESS",SOURCE_SPLIT_DECL_PROGRESS;
 "SOURCE_SPLIT_RUN_PENDING",SOURCE_SPLIT_RUN_PENDING;
 "SOURCE_SPLIT_CHECKED_TRACE",SOURCE_SPLIT_CHECKED_TRACE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT TRACE VERIFIED] %s\n%!" name)source_split_trace_theorems;;
