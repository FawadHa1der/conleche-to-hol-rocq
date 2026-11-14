(* The actual constructor list preserves old primitive recursors, guarded
   Nat availability and compiler identity certificates. *)
open Con_leche;;
open Source_ctor_native_install;;
let SOURCE_CTORS_BUILTIN_RECURSORS = prove
 (`!cs env S cval w i np.
   source_formersFresh env(MAP FST cs) /\ source_builtinRecursors S cval env ==>
   source_builtinRecursors S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\ source_formersFresh next(MAP FST(t:(constant_val#num)list))`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_CTORS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `source_builtinRecursors S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
      `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]SOURCE_BUILTIN_RECURSORS_NONREC) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`next:kenv`;`S:st_ops`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`np:num`]) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS]);;
let SOURCE_CTORS_NAT_GUARDED = prove
 (`!cs env np. source_formersFresh env(MAP FST cs) /\ source_natGuarded env /\
   ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)(MAP FST cs) ==>
   source_natGuarded(source_consSumCtors np cs env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM natZeroName(MAP(\c. cv_name(FST c))(cs:(constant_val#num)list))` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)(MAP FST(cs:(constant_val#num)list))` THEN
    REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `c:constant_val#num`) THEN
    ASM_REWRITE_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_natGuarded env` THEN REWRITE_TAC[SOURCE_NAT_GUARDED] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[SOURCE_CTORS_LOOKUP_OTHER];
    DISJ2_TAC THEN MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTORS_LOOKUP_GROWTH]]);;
let SOURCE_CTORS_REDUCE_INVARIANT = prove
 (`!cs S env cval w i np.
   SetTheory S /\ GradedEnvModel S env cval /\ source_formersFresh env(MAP FST cs) /\
   source_formersReady S env cval w i(MAP FST cs) /\ source_reduceInvariant S cval env ==>
   source_reduceInvariant S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\ source_formersFresh next(MAP FST(t:(constant_val#num)list))`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_CTORS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `GradedEnvModel S next nextval` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN ASM_MESON_TAC[SOURCE_CTOR_HEAD_MODEL];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
      `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S next nextval w(SUC i)(MAP FST(t:(constant_val#num)list))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_READY;MAP;SOURCE_FORMERS_READY_TRANSFER];ALL_TAC] THEN
  SUBGOAL_THEN `source_reduceInvariant S nextval next` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
      `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]SOURCE_REDUCE_INVARIANT_NONAXIOM) THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`next:kenv`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`np:num`]) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS]);;
let source_ctor_builtin_install_theorems=[
 "SOURCE_CTORS_BUILTIN_RECURSORS",SOURCE_CTORS_BUILTIN_RECURSORS;
 "SOURCE_CTORS_NAT_GUARDED",SOURCE_CTORS_NAT_GUARDED;
 "SOURCE_CTORS_REDUCE_INVARIANT",SOURCE_CTORS_REDUCE_INVARIANT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR BUILTIN INSTALL VERIFIED] %s\n%!" name)source_ctor_builtin_install_theorems;;
