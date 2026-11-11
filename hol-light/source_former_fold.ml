(* Mutual former installation preserves all earlier graded readings.
   Readiness is a temporary lemma predicate on concrete values; the
   accepted-block bridge below will derive it from the real checker run. *)
open Con_leche;;
open Recursor_transfer;;
open Source_basis_grading;;
open Source_named_former;;
let SOURCE_FORMERS_FRESH = new_definition
 `source_formersFresh env cvs <=> source_nameNodup(MAP cv_name cvs) /\ ALL(\cv. Env_find env(cv_name cv)=NONE)cvs`;;
let SOURCE_FORMERS_READY = new_recursive_definition list_RECURSION
 `(!S env cval w i. source_formersReady S env cval w i [] <=> T) /\
  (!S env cval w i cv rest. source_formersReady S env cval w i(CONS cv rest) <=>
   ~MEM(cv_name cv)source_reservedBasisNames /\
   (!phi rho. GradedDenoted S cval env(cv_type cv)phi rho /\ st_IsTy S(interp S cval env(cv_type cv)phi rho) /\
     st_mem S(w i cv phi)(interp S cval env(cv_type cv)phi rho)) /\ source_formersReady S env cval w(SUC i)rest)`;;
let SOURCE_FORMER_READINGS = new_recursive_definition list_RECURSION
 `(!i w cval. source_formerReadings [] i w cval=cval) /\
  (!cv rest i w cval. source_formerReadings(CONS cv rest)i w cval=
   source_formerReadings rest(SUC i)w(extend_cval(cv_name cv)(w i cv)cval))`;;
let SOURCE_FORMERS_FRESH_STEP = prove
 (`!env cv rest caps. source_formersFresh env(CONS cv rest) ==>
   Env_find env(cv_name cv)=NONE /\
   source_formersFresh(MK_env(CONS(CIIndAll cv caps)(env_consts env))(env_tables env))rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORMERS_FRESH;MAP;SOURCE_NAME_NODUP;ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:constant_val` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(cv_name cv=cv_name x)` ASSUME_TAC THENL [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN
  ASM_MESON_TAC[ALL_MEM;ENV_FIND]);;
let SOURCE_FORMERS_READY_TRANSFER = prove
 (`!cvs S env cval out next w i.
   GradedTransfer S cval env next out /\ source_formersReady S env cval w i cvs ==>
   source_formersReady S out next w i cvs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FORMERS_READY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GradedTransfer];ASM_MESON_TAC[]]);;
let SOURCE_FORMER_HEAD_MODEL = prove
 (`!S env cval w i cv rest p isRec.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(CONS cv rest) /\
   source_formersReady S env cval w i(CONS cv rest) ==>
   GradedEnvModel S(MK_env(CONS(CIIndAll cv(source_blockCapsAt p i isRec))(env_consts env))(env_tables env))
    (extend_cval(cv_name cv)(w i cv)cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORMERS_READY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIIndAll cv(source_blockCapsAt p i isRec)`;
    `(w:num->constant_val->(kname->num)->V)i cv`] SOURCE_GRADED_MODEL_EXTEND) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;const_value;distinctness "option"] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP;SOURCE_RESERVED_BASIS_NAMES;MEM]);;
let SOURCE_FORMERS_FOLD_MODEL = prove
 (`!cvs S env cval w i p isRec.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env cvs /\ source_formersReady S env cval w i cvs ==>
   GradedEnvModel S(source_consBlockInds p isRec cvs i env)(source_formerReadings cvs i w cval) /\
   GradedTransfer S cval env(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS;GradedTransfer] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name h)((w:num->constant_val->(kname->num)->V)i h)cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name h)=NONE /\ source_formersFresh next t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S next nextval` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN ASM_MESON_TAC[SOURCE_FORMER_HEAD_MODEL];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`;
      `(w:num->constant_val->(kname->num)->V)i h`] GRADED_TRANSFER_FRESH) THEN ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)t` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_READY;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
   `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`;`isRec:bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS] THEN
  ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]);;
let source_former_fold_theorems = [
 "SOURCE_FORMERS_FRESH_STEP",SOURCE_FORMERS_FRESH_STEP;
 "SOURCE_FORMERS_READY_TRANSFER",SOURCE_FORMERS_READY_TRANSFER;
 "SOURCE_FORMER_HEAD_MODEL",SOURCE_FORMER_HEAD_MODEL;
 "SOURCE_FORMERS_FOLD_MODEL",SOURCE_FORMERS_FOLD_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER FOLD VERIFIED] %s\n%!" name)source_former_fold_theorems;;
