(* ViewCongr's stateful relational composition. Both sides execute at
   the same initial cache and return the same error or final cache.
   PushedFrom records literal, ordered additions, not just lookup equality. *)
open Con_leche;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_cached_separable_twins;;
open Source_table_records;;
open Source_inference;;
let SOURCE_CACHED_REL_RUN = new_definition
 `source_cachedRelRun (R:A->B->bool)
   (left:source_cached_state->source_error+(A#source_cached_state))
   (right:source_cached_state->source_error+(B#source_cached_state)) <=>
   !st. (?err.left st=INL err /\ right st=INL err) \/
    (?a b next.left st=INR(a,next) /\ right st=INR(b,next) /\ R a b)`;;
let SOURCE_CACHED_REL_PURE = prove
 (`!R:A->B->bool. !a b.R a b ==>
   source_cachedRelRun R(source_cachedPure a)(source_cachedPure b)`,
  REWRITE_TAC[SOURCE_CACHED_REL_RUN;SOURCE_CACHED_PURE] THEN MESON_TAC[]);;
let SOURCE_CACHED_REL_THROW = prove
 (`!R:A->B->bool. !err.source_cachedRelRun R(source_cachedThrow err)(source_cachedThrow err)`,
  REWRITE_TAC[SOURCE_CACHED_REL_RUN;SOURCE_CACHED_THROW] THEN MESON_TAC[]);;
let SOURCE_CACHED_REL_SAME = prove
 (`!body:source_cached_state->source_error+(A#source_cached_state).
   source_cachedRelRun(=)body body`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_REL_RUN] THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `body(st:source_cached_state):source_error+(A#source_cached_state)`
    (cases "sum")) THEN REWRITE_TAC[] THEN MESON_TAC[PAIR]);;
let SOURCE_CACHED_REL_MONO = prove
 (`!R:A->B->bool. !S left right.
   source_cachedRelRun R left right /\ (!a b.R a b ==> S a b) ==>
   source_cachedRelRun S left right`,
  REWRITE_TAC[SOURCE_CACHED_REL_RUN] THEN MESON_TAC[]);;
let SOURCE_CACHED_REL_BIND = prove
 (`!R:A->B->bool. !S:C->D->bool. !left right nextL nextR.
   source_cachedRelRun R left right /\
   (!a b.R a b ==> source_cachedRelRun S(nextL a)(nextR b)) ==>
   source_cachedRelRun S(source_cachedBind left nextL)(source_cachedBind right nextR)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_REL_RUN] THEN STRIP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `(?err.left(st:source_cached_state)=INL err /\ right st=INL err) \/
    (?a:A. ?b:B. ?next.left st=INR(a,next) /\ right st=INR(b,next) /\ R a b)`
    DISJ_CASES_TAC THENL [ASM_MESON_TAC[];ALL_TAC;ALL_TAC] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `err:source_error` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND;SOURCE_BIND_INL] THEN MESON_TAC[];
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:A`(X_CHOOSE_THEN `b:B`
      (X_CHOOSE_THEN `next:source_cached_state` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND;SOURCE_BIND_INR;FST;SND] THEN ASM_MESON_TAC[]]);;
let SOURCE_CACHED_REL_BIND_SAME = prove
 (`!R:A->B->bool. !first:source_cached_state->source_error+(C#source_cached_state).
   !nextL nextR. (!a.source_cachedRelRun R(nextL a)(nextR a)) ==>
   source_cachedRelRun R(source_cachedBind first nextL)(source_cachedBind first nextR)`,
  MESON_TAC[SOURCE_CACHED_REL_BIND;SOURCE_CACHED_REL_SAME]);;
let SOURCE_CACHED_REL_RESULT = prove
 (`!R:A->B->bool. !left right.
   source_cachedRelRun R left right ==>
   (!st err.left st=INL err ==> right st=INL err) /\
   (!st a next.left st=INR(a,next) ==> ?b.right st=INR(b,next) /\ R a b)`,
  REWRITE_TAC[SOURCE_CACHED_REL_RUN] THEN
  MESON_TAC[distinctness "sum";injectivity "sum";PAIR_EQ]);;
let SOURCE_INDEXED_PUSH_TABLE_COMMUTE = prove
 (`!fe ci tbl.source_indexedPush(source_indexedPushTable fe tbl)ci=
   source_indexedPushTable(source_indexedPush fe ci)tbl`,
  REWRITE_TAC[SOURCE_INDEXED_PUSH;SOURCE_INDEXED_PUSH_TABLE;SOURCE_INDEXED_ENV;
    SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;SOURCE_INDEXED_OVERLAY;
    SOURCE_INDEXED_TABLES;SOURCE_FULL_ADD_CONST;SOURCE_FULL_ADD_TABLE;
    SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES]);;
let SOURCE_INDEXED_PUSH_TABLES_COMMUTE = prove
 (`!Q fe ci.source_indexedPush(source_indexedPushTables Q fe)ci=
   source_indexedPushTables Q(source_indexedPush fe ci)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLES;
    SOURCE_INDEXED_PUSH_TABLE_COMMUTE]);;
let SOURCE_INDEXED_PUSHES_TABLES_COMMUTE = prove
 (`!cs Q fe.source_indexedPushAll cs(source_indexedPushTables Q fe)=
   source_indexedPushTables Q(source_indexedPushAll cs fe)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;
    SOURCE_INDEXED_PUSH_TABLES_COMMUTE]);;
let SOURCE_INDEXED_DELTA_APPEND = prove
 (`!cs Q ds R fe.source_indexedDelta(source_indexedDelta fe cs Q)ds R=
   source_indexedDelta fe(APPEND cs ds)(APPEND Q R)`,
  SUBGOAL_THEN
   `(!cs ds fe.source_indexedPushAll(APPEND cs ds)fe=
      source_indexedPushAll ds(source_indexedPushAll cs fe)) /\
    (!Q R fe.source_indexedPushTables(APPEND Q R)fe=
      source_indexedPushTables R(source_indexedPushTables Q fe))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[APPEND;SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES];
    ASM_REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSHES_TABLES_COMMUTE]]);;
let SOURCE_INDEXED_PUSHED_FROM = new_definition
 `source_indexedPushedFrom left right outL outR <=>
   ?cs Q.outL=source_indexedDelta left cs Q /\ outR=source_indexedDelta right cs Q`;;
let SOURCE_INDEXED_PUSHED_REFL = prove
 (`!left right.source_indexedPushedFrom left right left right`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_PUSHED_FROM] THEN
  MAP_EVERY EXISTS_TAC[`[]:constant_info list`;`[]:source_proj_table list`] THEN
  REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES]);;
let SOURCE_INDEXED_PUSHED_PUSH = prove
 (`!left right ci.source_indexedPushedFrom left right
    (source_indexedPush left ci)(source_indexedPush right ci)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_PUSHED_FROM] THEN
  MAP_EVERY EXISTS_TAC[`[ci:constant_info]`;`[]:source_proj_table list`] THEN
  REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES]);;
let SOURCE_INDEXED_PUSHED_TABLE = prove
 (`!left right tbl.source_indexedPushedFrom left right
    (source_indexedPushTable left tbl)(source_indexedPushTable right tbl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_PUSHED_FROM] THEN
  MAP_EVERY EXISTS_TAC[`[]:constant_info list`;`[tbl:source_proj_table]`] THEN
  REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES]);;
let SOURCE_INDEXED_PUSHED_TRANS = prove
 (`!left right middleL middleR outL outR.
   source_indexedPushedFrom left right middleL middleR /\
   source_indexedPushedFrom middleL middleR outL outR ==>
   source_indexedPushedFrom left right outL outR`,
  REWRITE_TAC[SOURCE_INDEXED_PUSHED_FROM] THEN MESON_TAC[SOURCE_INDEXED_DELTA_APPEND]);;
let SOURCE_INDEXED_PUSHED_TWINS = prove
 (`!left right outL outR.source_indexedTwin left right /\
   source_indexedPushedFrom left right outL outR ==> source_indexedTwin outL outR`,
  REWRITE_TAC[SOURCE_INDEXED_PUSHED_FROM;SOURCE_INDEXED_DELTA] THEN
  MESON_TAC[SOURCE_INDEXED_TWIN_PUSHES]);;
let SOURCE_CACHED_REL_BIND_PUSH = prove
 (`!left right firstL firstR nextL nextR.
   source_indexedTwin left right /\
   source_cachedRelRun(source_indexedPushedFrom left right)firstL firstR /\
   (!middleL middleR.source_indexedTwin middleL middleR ==>
     source_cachedRelRun(source_indexedPushedFrom middleL middleR)
      (nextL middleL)(nextR middleR)) ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
     (source_cachedBind firstL nextL)(source_cachedBind firstR nextR)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CACHED_REL_BIND THEN
  EXISTS_TAC `source_indexedPushedFrom left right` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_CACHED_REL_MONO THEN
  EXISTS_TAC `source_indexedPushedFrom(a:source_indexed_env)(b:source_indexed_env)` THEN
  ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TWINS;SOURCE_INDEXED_PUSHED_TRANS]);;
let source_cached_relational_push_theorems=[
 "SOURCE_CACHED_REL_PURE",SOURCE_CACHED_REL_PURE;
 "SOURCE_CACHED_REL_THROW",SOURCE_CACHED_REL_THROW;
 "SOURCE_CACHED_REL_SAME",SOURCE_CACHED_REL_SAME;
 "SOURCE_CACHED_REL_MONO",SOURCE_CACHED_REL_MONO;
 "SOURCE_CACHED_REL_BIND",SOURCE_CACHED_REL_BIND;
 "SOURCE_CACHED_REL_BIND_SAME",SOURCE_CACHED_REL_BIND_SAME;
 "SOURCE_CACHED_REL_RESULT",SOURCE_CACHED_REL_RESULT;
 "SOURCE_INDEXED_PUSH_TABLE_COMMUTE",SOURCE_INDEXED_PUSH_TABLE_COMMUTE;
 "SOURCE_INDEXED_PUSH_TABLES_COMMUTE",SOURCE_INDEXED_PUSH_TABLES_COMMUTE;
 "SOURCE_INDEXED_PUSHES_TABLES_COMMUTE",SOURCE_INDEXED_PUSHES_TABLES_COMMUTE;
 "SOURCE_INDEXED_DELTA_APPEND",SOURCE_INDEXED_DELTA_APPEND;
 "SOURCE_INDEXED_PUSHED_REFL",SOURCE_INDEXED_PUSHED_REFL;
 "SOURCE_INDEXED_PUSHED_PUSH",SOURCE_INDEXED_PUSHED_PUSH;
 "SOURCE_INDEXED_PUSHED_TABLE",SOURCE_INDEXED_PUSHED_TABLE;
 "SOURCE_INDEXED_PUSHED_TRANS",SOURCE_INDEXED_PUSHED_TRANS;
 "SOURCE_INDEXED_PUSHED_TWINS",SOURCE_INDEXED_PUSHED_TWINS;
 "SOURCE_CACHED_REL_BIND_PUSH",SOURCE_CACHED_REL_BIND_PUSH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED RELATIONAL PUSH VERIFIED] %s\n%!" name)source_cached_relational_push_theorems;;
