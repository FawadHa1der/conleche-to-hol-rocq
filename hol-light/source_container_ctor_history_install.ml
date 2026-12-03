(* The actual constructor list preserves old primitive recursors, guarded
   Nat availability and compiler identity certificates. *)
open Con_leche;;
open Source_block_metadata;;
open Source_ctor_model_fold;;
open Source_ctor_native_install;;
open Source_container_history_fresh;;
open Source_former_fold;;
open Source_block_constructors;;
let SOURCE_CONTAINER_CTORS_RECURSOR_HISTORY = prove
 (`!cs env S cval w i np.
   source_formersFresh env(MAP FST cs) /\ source_containerRecursorHistoryState S cval env ==>
   source_containerRecursorHistoryState S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\ source_formersFresh next(MAP FST(t:(constant_val#num)list))`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_CTORS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerRecursorHistoryState S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
      `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`next:kenv`;`S:st_ops`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`np:num`]) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS]);;
let source_container_ctor_history_install_theorems=["SOURCE_CONTAINER_CTORS_RECURSOR_HISTORY",SOURCE_CONTAINER_CTORS_RECURSOR_HISTORY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[HISTORY CTOR INSTALL VERIFIED] %s\n%!" name)source_container_ctor_history_install_theorems;;
