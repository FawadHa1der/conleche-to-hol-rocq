(* Fresh former lists preserve the primitive recursor readings, compiler
   identities and guarded availability of the exact Nat literal basis. *)
open Con_leche;;
open Source_block_metadata;;
open Source_former_fold;;
open Source_former_native_install;;
open Source_container_history_fresh;;
let SOURCE_CONTAINER_FORMERS_RECURSOR_HISTORY = prove
 (`!cvs env S cval w i p isRec.
   source_formersFresh env cvs /\ source_containerRecursorHistoryState S cval env ==>
   source_containerRecursorHistoryState S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name h)((w:num->constant_val->(kname->num)->V)i h)cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name h)=NONE /\ source_formersFresh next t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerRecursorHistoryState S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`;
      `(w:num->constant_val->(kname->num)->V)i h`]SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`next:kenv`;`S:st_ops`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`;`isRec:bool`]) THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS]);;
let source_container_former_history_install_theorems=["SOURCE_CONTAINER_FORMERS_RECURSOR_HISTORY",SOURCE_CONTAINER_FORMERS_RECURSOR_HISTORY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FORMER HISTORY INSTALL VERIFIED] %s\n%!" name)source_container_former_history_install_theorems;;
