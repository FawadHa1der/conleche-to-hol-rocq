(* Installing checked constructor signatures uses the existing concrete
   reading fold. The stored field count remains the exact source metadata. *)
open Con_leche;;
open Source_former_fold;;
let SOURCE_CTORS_FRESH_STEP = prove
 (`!env c rest np. source_formersFresh env(MAP FST(CONS c rest)) ==>
   Env_find env(cv_name(FST c))=NONE /\
   source_formersFresh(MK_env(CONS(CICtor(FST c)np(SND c))(env_consts env))(env_tables env))(MAP FST rest)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORMERS_FRESH;MAP;SOURCE_NAME_NODUP;ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:constant_val` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(cv_name(FST(c:constant_val#num))=cv_name x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_MESON_TAC[ALL_MEM;ENV_FIND]);;
let SOURCE_CTOR_HEAD_MODEL = prove
 (`!S env cval w i c rest np.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(MAP FST(CONS c rest)) /\
   source_formersReady S env cval w i(MAP FST(CONS c rest)) ==>
   GradedEnvModel S(MK_env(CONS(CICtor(FST c)np(SND c))(env_consts env))(env_tables env))
    (extend_cval(cv_name(FST c))(w i(FST c))cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP;SOURCE_FORMERS_READY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CICtor(FST(c:constant_val#num))np(SND c)`;
    `(w:num->constant_val->(kname->num)->V)i(FST(c:constant_val#num))`]SOURCE_GRADED_MODEL_EXTEND) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;const_value;distinctness "option"] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_FORMERS_FRESH;MAP;ALL;SOURCE_RESERVED_BASIS_NAMES;MEM]);;
let SOURCE_CTORS_FOLD_MODEL = prove
 (`!cs S env cval w i np.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(MAP FST cs) /\
   source_formersReady S env cval w i(MAP FST cs) ==>
   GradedEnvModel S(source_consSumCtors np cs env)(source_formerReadings(MAP FST cs)i w cval) /\
   GradedTransfer S cval env(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS;GradedTransfer] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\ source_formersFresh next(MAP FST(t:(constant_val#num)list))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_CTORS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S next nextval` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN ASM_MESON_TAC[SOURCE_CTOR_HEAD_MODEL];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
      `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]GRADED_TRANSFER_FRESH) THEN ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)(MAP FST(t:(constant_val#num)list))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_READY;MAP;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`np:num`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS] THEN
  ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]);;
let SOURCE_SUM_CTORS_APPEND = prove
 (`!xs ys np env. source_consSumCtors np(APPEND xs ys)env=source_consSumCtors np ys(source_consSumCtors np xs env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_CONS_SUM_CTORS]);;
let SOURCE_BLOCK_CTORS_FLAT = prove
 (`!css np env. source_consBlockCtors np css env=source_consSumCtors np(source_flat css)env`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS;SOURCE_CONS_SUM_CTORS;SOURCE_FLAT;SOURCE_SUM_CTORS_APPEND]);;
let source_ctor_model_fold_theorems=[
 "SOURCE_CTORS_FRESH_STEP",SOURCE_CTORS_FRESH_STEP;
 "SOURCE_CTOR_HEAD_MODEL",SOURCE_CTOR_HEAD_MODEL;
 "SOURCE_CTORS_FOLD_MODEL",SOURCE_CTORS_FOLD_MODEL;
 "SOURCE_SUM_CTORS_APPEND",SOURCE_SUM_CTORS_APPEND;
 "SOURCE_BLOCK_CTORS_FLAT",SOURCE_BLOCK_CTORS_FLAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR MODEL FOLD VERIFIED] %s\n%!" name)source_ctor_model_fold_theorems;;
