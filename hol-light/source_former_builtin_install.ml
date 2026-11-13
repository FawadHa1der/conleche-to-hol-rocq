(* Fresh former lists preserve the primitive recursor readings, compiler
   identities and guarded availability of the exact Nat literal basis. *)
open Con_leche;;
open Source_former_native_install;;
let SOURCE_FORMERS_BUILTIN_RECURSORS = prove
 (`!cvs env S cval w i p isRec.
   source_formersFresh env cvs /\ source_builtinRecursors S cval env ==>
   source_builtinRecursors S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name h)((w:num->constant_val->(kname->num)->V)i h)cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name h)=NONE /\ source_formersFresh next t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `source_builtinRecursors S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`;
      `(w:num->constant_val->(kname->num)->V)i h`]SOURCE_BUILTIN_RECURSORS_NONREC) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`next:kenv`;`S:st_ops`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`;`isRec:bool`]) THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS]);;
let SOURCE_FORMERS_READY_NAMES = prove
 (`!cvs S env cval w i. source_formersReady S env cval w i cvs ==>
   ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FORMERS_READY;ALL] THEN ASM_MESON_TAC[]);;
let SOURCE_FORMERS_NAT_GUARDED = prove
 (`!cvs env p isRec i. source_formersFresh env cvs /\ source_natGuarded env /\
   ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvs ==>
   source_natGuarded(source_consBlockInds p isRec cvs i env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM natZeroName(MAP cv_name cvs)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvs` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `cv:constant_val`) THEN
    ASM_REWRITE_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_natGuarded env` THEN REWRITE_TAC[SOURCE_NAT_GUARDED] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER];
    DISJ2_TAC THEN MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_GROWTH]]);;
let SOURCE_FORMERS_REDUCE_INVARIANT = prove
 (`!cvs S env cval w i p isRec.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env cvs /\ source_formersReady S env cval w i cvs /\
   source_reduceInvariant S cval env ==>
   source_reduceInvariant S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS] THEN MESON_TAC[];ALL_TAC] THEN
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
      `(w:num->constant_val->(kname->num)->V)i h`]GRADED_TRANSFER_FRESH) THEN ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)t` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_READY;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  SUBGOAL_THEN `source_reduceInvariant S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`;
      `(w:num->constant_val->(kname->num)->V)i h`]SOURCE_REDUCE_INVARIANT_NONAXIOM) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`;`isRec:bool`]) THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS]);;
let source_former_builtin_install_theorems=[
 "SOURCE_FORMERS_BUILTIN_RECURSORS",SOURCE_FORMERS_BUILTIN_RECURSORS;
 "SOURCE_FORMERS_READY_NAMES",SOURCE_FORMERS_READY_NAMES;
 "SOURCE_FORMERS_NAT_GUARDED",SOURCE_FORMERS_NAT_GUARDED;
 "SOURCE_FORMERS_REDUCE_INVARIANT",SOURCE_FORMERS_REDUCE_INVARIANT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER BUILTIN INSTALL VERIFIED] %s\n%!" name)source_former_builtin_install_theorems;;
