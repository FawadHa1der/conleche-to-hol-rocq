(* Closed readings erase free-variable annotations. Their exact name support
   is independent of binder coordinates, so checked generated signatures
   supply call-domain support without a raw annotation support assumption. *)
open Con_leche;;
open Source_resolution_syntax;;
open Source_reading_telescope;;
let SOURCE_RESOLVE_READING_DEPTH = prove
 (`!e env d k d' k'. source_constsResolve env(source_closeN d k e) <=>
   source_constsResolve env(source_closeN d' k' e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLOSEN;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_RESOLVE_READING_ABSTRACT = prove
 (`!e env i k d depth. source_constsResolve env(source_closeN d depth(source_abstract1 i k e)) <=>
   source_constsResolve env(source_closeN d depth e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_CLOSEN;SOURCE_CONSTS_RESOLVE] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CLOSEN;SOURCE_CONSTS_RESOLVE]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_RESOLVE_READING_TELESCOPE = prove
 (`!fs env d k body. source_constsResolve env(source_readAt d(source_closeTelescope fs k body)) <=>
   ALL(\e. source_constsResolve env(source_readAt 0 e))fs /\ source_constsResolve env(source_readAt 0 body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLOSE_TELESCOPE;ALL] THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MESON_TAC[SOURCE_RESOLVE_READING_DEPTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_CONSTS_RESOLVE;
    SOURCE_RESOLVE_READING_ABSTRACT] THEN
  ONCE_REWRITE_TAC[SPECL[`source_closeTelescope t(SUC k)body`;`env:kenv`;`d:num`;`SUC 0`;`d:num`;`0`]SOURCE_RESOLVE_READING_DEPTH] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[SOURCE_READ_AT;SOURCE_RESOLVE_READING_DEPTH]);;
let SOURCE_RESOLVE_READING_APPS = prove
 (`!args env d f. source_constsResolve env(source_readAt d(mkAppN f args)) <=>
   source_constsResolve env(source_readAt d f) /\ ALL(\e. source_constsResolve env(source_readAt d e))args`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN;ALL] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_RESOLVE_READ_FIELDS_EXACT = prove
 (`!fs env d. ALL(source_constsResolve env)(source_readFields d fs) <=>
   ALL(\e. source_constsResolve env(source_readAt 0 e))fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS;ALL] THEN
  REWRITE_TAC[SOURCE_READ_AT] THEN MESON_TAC[SOURCE_RESOLVE_READING_DEPTH]);;
let source_reading_name_support_theorems=[
 "SOURCE_RESOLVE_READING_DEPTH",SOURCE_RESOLVE_READING_DEPTH;
 "SOURCE_RESOLVE_READING_ABSTRACT",SOURCE_RESOLVE_READING_ABSTRACT;
 "SOURCE_RESOLVE_READING_TELESCOPE",SOURCE_RESOLVE_READING_TELESCOPE;
 "SOURCE_RESOLVE_READING_APPS",SOURCE_RESOLVE_READING_APPS;
 "SOURCE_RESOLVE_READ_FIELDS_EXACT",SOURCE_RESOLVE_READ_FIELDS_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READING NAME SUPPORT VERIFIED] %s\n%!" name)source_reading_name_support_theorems;;
