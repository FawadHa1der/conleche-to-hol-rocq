(* The operational witness boundary used by InstalledC.checkPending_run and
   Model.InstallRun.installStepC_model: fuel may differ at every install
   and pending check. No common bound or fuel monotonicity is asserted. *)
open Con_leche;;
open Source_lambda;;
open Source_split_checks;;
open Source_split_view;;
open Source_fueled_run;;
open Source_split_install;;
open Source_split_trace;;
open Source_split_completion;;
open Source_split_geometry;;
open Source_split_table_fresh;;
open Source_split_run_prefix;;
open Source_split_refinement;;
open Source_table_invariant;;
let source_fueled_split_run_rules,source_fueled_split_run_induct,
 source_fueled_split_run_cases = new_inductive_definition
 `(!mode pins p. source_fueledSplitRun mode pins [] p p) /\
  (!mode pins decl ds p mid out fuel.
   source_splitInstallDecl(source_pureKnot mode fuel)pins p decl=INR mid /\
   source_fueledSplitRun mode pins ds mid out ==>
   source_fueledSplitRun mode pins(CONS decl ds)p out)`;;
let SOURCE_FUELED_PENDING_CHECKED = new_definition
 `source_fueledPendingChecked mode final pc <=>
   ?fuel. source_splitCheckPending(source_pureKnot mode fuel)final pc=INR T`;;
let SOURCE_FUELED_SPLIT_NIL = prove
 (`!mode pins p out. source_fueledSplitRun mode pins [] p out <=> out=p`,
  REWRITE_TAC[source_fueled_split_run_cases;distinctness "list"] THEN MESON_TAC[]);;
let SOURCE_FUELED_SPLIT_CONS = prove
 (`!mode pins decl ds p out. source_fueledSplitRun mode pins(CONS decl ds)p out <=>
   ?fuel mid. source_splitInstallDecl(source_pureKnot mode fuel)pins p decl=INR mid /\
    source_fueledSplitRun mode pins ds mid out`,
  REWRITE_TAC[source_fueled_split_run_cases;distinctness "list";injectivity "list"] THEN MESON_TAC[]);;
let SOURCE_FUELED_SPLIT_FRAME = prove
 (`!ds mode pins i before pend j after pend'.
   source_fullTablesWF before /\ source_fueledSplitRun mode pins ds(i,before,pend)(j,after,pend') ==>
   source_fullTablesWF after /\ source_splitExtends before after /\
   source_splitPendingExtends pend pend'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FUELED_SPLIT_NIL;PAIR_EQ] THEN
    MESON_TAC[SOURCE_SPLIT_EXTENDS_REFL;SOURCE_SPLIT_PENDING_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUELED_SPLIT_CONS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fuel:num` (X_CHOOSE_THEN `mid:num#source_full_env#source_split_pending list`
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_fullTablesWF(FST(SND(mid:num#source_full_env#source_split_pending list))) /\
    source_splitExtends before(FST(SND mid)) /\ source_splitPendingExtends pend(SND(SND mid))`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_DECL_FRAME;SOURCE_SPLIT_DECL_PROGRESS;PAIR];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`mode:source_mode`;`pins:nat_pin_set list`;
    `FST(mid:num#source_full_env#source_split_pending list)`;`FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`;`j:num`;`after:source_full_env`;
    `pend':source_split_pending list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_EXTENDS_TRANS;SOURCE_SPLIT_PENDING_TRANS]);;
let SOURCE_FUELED_SPLIT_PREFIX = prove
 (`!mode pins ds i before pend j after pend'.
   source_fullTablesWF before /\ source_fueledSplitRun mode pins ds(i,before,pend)(j,after,pend') ==>
   source_splitView after(LENGTH(source_fullConsts before))=before`,
  MESON_TAC[SOURCE_FUELED_SPLIT_FRAME;SOURCE_SPLIT_EXTENDS;SOURCE_SPLIT_FULL_TAIL;
    SOURCE_SPLIT_TABLE_TAIL;SOURCE_SPLIT_PREFIX_EXACT]);;
let SOURCE_FUELED_PENDING_RETAIN = prove
 (`!mode final before after. source_splitPendingExtends before after /\
   ALL(source_fueledPendingChecked mode final)after ==>
   ALL(source_fueledPendingChecked mode final)before`,
  REWRITE_TAC[SOURCE_SPLIT_PENDING_EXTENDS] THEN MESON_TAC[ALL_APPEND]);;
let SOURCE_FUELED_RECORDED_CHECK = prove
 (`!mode final fe kind cv value i pend.
   source_splitView final(LENGTH(source_fullConsts fe))=fe /\
   ALL(source_fueledPendingChecked mode final)(source_splitRecord kind cv value i fe pend) ==>
   ?fuel. source_splitCheckGroup(source_pureKnot mode fuel)(source_flattenEnv fe)
     (SourceSplitGroup kind cv value)=INR T`,
  SIMP_TAC[SOURCE_SPLIT_RECORD;ALL_APPEND;ALL;SOURCE_FUELED_PENDING_CHECKED;
    SOURCE_SPLIT_CHECK_PENDING;SOURCE_SPLIT_PENDING_GROUP;SOURCE_SPLIT_PENDING_VIS]);;
let SOURCE_FUELED_SPLIT_STEP_COMPLETE = prove
 (`!decl mode fuel pins i fe pend next pend' final.
   source_splitInstallStep(source_pureKnot mode fuel)pins i fe pend decl=INR(next,pend') /\
   source_splitView final(LENGTH(source_fullConsts fe))=fe /\
   ALL(source_fueledPendingChecked mode final)pend' ==>
   ?nextFuel. source_checkFullDecl(source_pureKnot mode nextFuel)pins fe decl=INR next`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_GUARDS;SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_FUELED_RECORDED_CHECK;SOURCE_SPLIT_HEADER_RUN;SOURCE_SPLIT_VALUE_RUN;
    SOURCE_SPLIT_DEFINITION_COMPLETE;SOURCE_SPLIT_OPAQUE_COMPLETE;SOURCE_SPLIT_THEOREM_COMPLETE]);;
let SOURCE_FUELED_SPLIT_REFINEMENT = prove
 (`!ds mode pins i fe pend j final finalPend.
   source_fullTablesWF fe /\ source_fueledSplitRun mode pins ds(i,fe,pend)(j,final,finalPend) /\
   ALL(source_fueledPendingChecked mode final)finalPend ==>
   source_fueledRun mode pins ds fe final`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FUELED_SPLIT_NIL;SOURCE_FUELED_RUN_NIL;PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_fueledSplitRun mode pins(CONS h t)(i,fe,pend)(j,final,finalPend)`) THEN
  REWRITE_TAC[SOURCE_FUELED_SPLIT_CONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` (X_CHOOSE_THEN `mid:num#source_full_env#source_split_pending list`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fullTablesWF(FST(SND(mid:num#source_full_env#source_split_pending list)))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SPLIT_DECL_FRAME;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_fueledPendingChecked mode final)
    (SND(SND(mid:num#source_full_env#source_split_pending list)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_SPLIT_FRAME;SOURCE_FUELED_PENDING_RETAIN;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `source_splitView final(LENGTH(source_fullConsts fe))=fe` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_SPLIT_PREFIX];ALL_TAC] THEN
  SUBGOAL_THEN `?nextFuel. source_checkFullDecl(source_pureKnot mode nextFuel)pins fe h=
    INR(FST(SND(mid:num#source_full_env#source_split_pending list)))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_DECL_BODY;SOURCE_FUELED_SPLIT_STEP_COMPLETE;PAIR];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FUELED_RUN_CONS] THEN EXISTS_TAC `nextFuel:num` THEN
  EXISTS_TAC `FST(SND(mid:num#source_full_env#source_split_pending list))` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`mode:source_mode`;`pins:nat_pin_set list`;
    `FST(mid:num#source_full_env#source_split_pending list)`;`FST(SND(mid:num#source_full_env#source_split_pending list))`;
    `SND(SND(mid:num#source_full_env#source_split_pending list))`;`j:num`;`final:source_full_env`;
    `finalPend:source_split_pending list`]) THEN ASM_REWRITE_TAC[PAIR]);;
let source_fueled_split_theorems=[
 "SOURCE_FUELED_SPLIT_NIL",SOURCE_FUELED_SPLIT_NIL;
 "SOURCE_FUELED_SPLIT_CONS",SOURCE_FUELED_SPLIT_CONS;
 "SOURCE_FUELED_SPLIT_FRAME",SOURCE_FUELED_SPLIT_FRAME;
 "SOURCE_FUELED_SPLIT_PREFIX",SOURCE_FUELED_SPLIT_PREFIX;
 "SOURCE_FUELED_PENDING_RETAIN",SOURCE_FUELED_PENDING_RETAIN;
 "SOURCE_FUELED_RECORDED_CHECK",SOURCE_FUELED_RECORDED_CHECK;
 "SOURCE_FUELED_SPLIT_STEP_COMPLETE",SOURCE_FUELED_SPLIT_STEP_COMPLETE;
 "SOURCE_FUELED_SPLIT_REFINEMENT",SOURCE_FUELED_SPLIT_REFINEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED SPLIT VERIFIED] %s\n%!" name)source_fueled_split_theorems;;
