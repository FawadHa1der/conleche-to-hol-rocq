(* Installed.InstallRun contains only the actual tagged step. Structural
   freshness is proved before the semantic-prefix induction. That second
   induction uses the final pending checks at their recorded visibility,
   deriving a separate successful original fuel for each declaration. *)
open Con_leche;;
open Source_actual_cached_install_step;;
open Source_actual_cached_fresh_dispatch;;
open Source_actual_cached_pending;;
open Source_actual_cached_split_walk;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_full_name_preservation;;
open Source_fueled_run;;
open Source_fueled_scopes;;
open Source_split_install;;
open Source_split_trace;;
open Source_split_refinement;;
open Source_table_records;;
open Source_declaration_checks;;
open Source_inference;;
let source_actual_cached_install_run_rules,source_actual_cached_install_run_induct,
 source_actual_cached_install_run_cases = new_inductive_definition
 `(!fuel mode exclusive key pins p.
    source_actualCachedInstallRun fuel mode exclusive key pins [] p p) /\
  (!fuel mode exclusive key pins decl ds p middle out.
    source_actualCachedInstallDecl fuel mode exclusive key pins p decl=INR middle /\
    source_actualCachedInstallRun fuel mode exclusive key pins ds middle out ==>
    source_actualCachedInstallRun fuel mode exclusive key pins(CONS decl ds)p out)`;;
let SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL = prove
 (`!fuel mode exclusive key pins p out.
   source_actualCachedInstallRun fuel mode exclusive key pins [] p out <=> out=p`,
  REWRITE_TAC[source_actual_cached_install_run_cases;distinctness "list"] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS = prove
 (`!fuel mode exclusive key pins decl ds p out.
   source_actualCachedInstallRun fuel mode exclusive key pins(CONS decl ds)p out <=>
   ?middle.source_actualCachedInstallDecl fuel mode exclusive key pins p decl=INR middle /\
    source_actualCachedInstallRun fuel mode exclusive key pins ds middle out`,
  REWRITE_TAC[source_actual_cached_install_run_cases;distinctness "list";injectivity "list"] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_INSTALL_FOLD = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key pins p.source_actualCachedInstallFold [] fuel mode exclusive key pins p=INR p) /\
  (!decl ds fuel mode exclusive key pins p.
    source_actualCachedInstallFold(CONS decl ds)fuel mode exclusive key pins p=
     source_splitTaggedBind(source_actualCachedInstallDecl fuel mode exclusive key pins p decl)
      (source_actualCachedInstallFold ds fuel mode exclusive key pins))`;;
let SOURCE_ACTUAL_CACHED_INSTALL_RUN_FOLD = prove
 (`!ds fuel mode exclusive key pins p out.
   source_actualCachedInstallRun fuel mode exclusive key pins ds p out <=>
   source_actualCachedInstallFold ds fuel mode exclusive key pins p=INR out`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL;
    SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS;SOURCE_ACTUAL_CACHED_INSTALL_FOLD;
    SOURCE_SPLIT_TAGGED_SUCCESS;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_INSTALL_RUN_FRESH = prove
 (`!ds fuel mode exclusive key pins before i fe pending j out pending'.
   source_indexedPushChain before fe /\
   source_actualCachedInstallRun fuel mode exclusive key pins ds(i,fe,pending)(j,out,pending') ==>
   source_indexedPushChain before out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL;PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_DECL_FRESH;PAIR]);;
let SOURCE_ACTUAL_CACHED_INSTALL_RUN_PENDING = prove
 (`!ds fuel mode exclusive key pins i fe pending j out pending'.
   source_actualCachedInstallRun fuel mode exclusive key pins ds(i,fe,pending)(j,out,pending') ==>
   source_splitPendingExtends pending pending'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL;PAIR_EQ] THEN
    MESON_TAC[SOURCE_SPLIT_PENDING_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS;
    SOURCE_ACTUAL_CACHED_INSTALL_DECL_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_STEP_PENDING;SOURCE_SPLIT_PENDING_TRANS;PAIR]);;
let SOURCE_ACTUAL_CACHED_INSTALL_RUN_COMPLETE = prove
 (`!ds fuel mode exclusive key pins i before pending j final finalPending.
   source_fueledPrefixShape before /\ source_fullNamesUnique before /\
   source_actualCachedInstallRun fuel mode exclusive key pins ds
    (i,source_indexedMake before,pending)(j,final,finalPending) /\
   ALL(source_actualGroupChecked fuel mode exclusive key final)finalPending ==>
   source_fueledRun mode pins ds before(source_indexedEnv final)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL;SOURCE_FUELED_RUN_NIL;PAIR_EQ] THEN
    MESON_TAC[SOURCE_INDEXED_MAKE_ENV];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_actualCachedInstallRun fuel mode exclusive key pins(CONS h t)
   (i,source_indexedMake before,pending)(j,final,finalPending)`) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `middle:num#source_indexed_env#source_split_pending list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_indexedPushChain before final` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_FRESH;SOURCE_INDEXED_CHAIN_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `final=source_indexedMake(source_indexedEnv final)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_CANONICAL];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_actualGroupChecked fuel mode exclusive key final)
   (SND(SND(middle:num#source_indexed_env#source_split_pending list)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_PENDING;SOURCE_ACTUAL_GROUP_CHECKED_RETAIN;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `FST(SND(middle:num#source_indexed_env#source_split_pending list))=
    source_indexedMake(source_indexedEnv(FST(SND middle))) /\
   ?installFuel.source_splitInstallDecl(source_pureKnot mode installFuel)pins(i,before,pending)h=
    INR(FST middle,source_indexedEnv(FST(SND middle)),SND(SND middle))`
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `installFuel:num`)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_DECL_SIMULATION;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before h=
   INR(source_indexedEnv(FST(SND(middle:num#source_indexed_env#source_split_pending list))))`
    (X_CHOOSE_TAC `originalFuel:num`) THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_DECL_BODY;SOURCE_ACTUAL_CACHED_SPLIT_STEP_COMPLETE];ALL_TAC] THEN
  SUBGOAL_THEN `source_fueledPrefixShape
    (source_indexedEnv(FST(SND(middle:num#source_indexed_env#source_split_pending list)))) /\
   source_fullNamesUnique(source_indexedEnv(FST(SND middle)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_PREFIX_STEP;SOURCE_FULL_NAMES_DECLARATION];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FUELED_RUN_CONS] THEN EXISTS_TAC `originalFuel:num` THEN
  EXISTS_TAC `source_indexedEnv(FST(SND(middle:num#source_indexed_env#source_split_pending list)))` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;
   `key:kexpr->num->num`;`pins:nat_pin_set list`;
   `FST(middle:num#source_indexed_env#source_split_pending list)`;
   `source_indexedEnv(FST(SND(middle:num#source_indexed_env#source_split_pending list)))`;
   `SND(SND(middle:num#source_indexed_env#source_split_pending list))`;
   `j:num`;`final:source_indexed_env`;`finalPending:source_split_pending list`]) THEN
  ASM_REWRITE_TAC[PAIR]);;
let SOURCE_ACTUAL_CACHED_INSTALL_EMPTY_COMPLETE = prove
 (`!fuel mode exclusive key pins ds j final pending.
   source_actualCachedInstallRun fuel mode exclusive key pins ds
    (0,source_indexedMake source_fullEmpty,[])(j,final,pending) /\
   ALL(source_actualGroupChecked fuel mode exclusive key final)pending ==>
   source_fueledRun mode pins ds source_fullEmpty(source_indexedEnv final)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`ds:kdeclaration list`;`fuel:num`;`mode:source_mode`;
   `exclusive:kexpr->bool`;`key:kexpr->num->num`;`pins:nat_pin_set list`;
   `0`;`source_fullEmpty`;`[]:source_split_pending list`;`j:num`;
   `final:source_indexed_env`;`pending:source_split_pending list`]
    SOURCE_ACTUAL_CACHED_INSTALL_RUN_COMPLETE) THEN
  ASM_REWRITE_TAC[SOURCE_FUELED_PREFIX_EMPTY;SOURCE_FULL_NAMES_UNIQUE;
    SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;MAP;SOURCE_NAME_NODUP]);;
let source_actual_cached_install_run_theorems=[
 "SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL",SOURCE_ACTUAL_CACHED_INSTALL_RUN_NIL;
 "SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS",SOURCE_ACTUAL_CACHED_INSTALL_RUN_CONS;
 "SOURCE_ACTUAL_CACHED_INSTALL_RUN_FOLD",SOURCE_ACTUAL_CACHED_INSTALL_RUN_FOLD;
 "SOURCE_ACTUAL_CACHED_INSTALL_RUN_FRESH",SOURCE_ACTUAL_CACHED_INSTALL_RUN_FRESH;
 "SOURCE_ACTUAL_CACHED_INSTALL_RUN_PENDING",SOURCE_ACTUAL_CACHED_INSTALL_RUN_PENDING;
 "SOURCE_ACTUAL_CACHED_INSTALL_RUN_COMPLETE",SOURCE_ACTUAL_CACHED_INSTALL_RUN_COMPLETE;
 "SOURCE_ACTUAL_CACHED_INSTALL_EMPTY_COMPLETE",SOURCE_ACTUAL_CACHED_INSTALL_EMPTY_COMPLETE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INSTALL RUN VERIFIED] %s\n%!" name)source_actual_cached_install_run_theorems;;
