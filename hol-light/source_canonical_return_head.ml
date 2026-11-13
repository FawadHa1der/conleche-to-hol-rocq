(* Canonical replacement identifies the exact block member and drops only
   its matched parameters, preserving the remaining index-argument count. *)
open Con_leche;;
open Source_return_prefix;;
open Source_app_hole_tail;;
let SOURCE_MKAPPN_HEAD = prove
 (`!args f. getAppFn(mkAppN f args)=getAppFn f`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;getAppFn]);;
let SOURCE_MKAPPN_ARGS = prove
 (`!args f. getAppArgs(mkAppN f args)=APPEND(getAppArgs f)args`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;getAppArgs;APPEND_NIL;GSYM APPEND_ASSOC;APPEND]);;
let SOURCE_CANONICAL_RETURN_REPLACE = prove
 (`!e np c us names m. source_returnPrefix np e=SOME(c,us) /\ source_findIndex c names=SOME m ==>
   source_replaceApps(source_nestCanonSub names us np)0 np e=
    mkAppN(EFVar(np+m)(ESort LZero))
     (MAP(source_replaceApps(source_nestCanonSub names us np)0 np)(source_drop np(getAppArgs e)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RETURN_PREFIX] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_appHole(source_nestCanonSub names us np)0 np
    (mkAppN(getAppFn e)(source_take np(getAppArgs e)))=SOME(EFVar(np+m)(ESort LZero))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_OPTION_BIND;FST;SND;SOURCE_NEST_CANON_SUB;SOURCE_OPTION_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`source_nestCanonSub names us np`;`0`;`np:num`;
    `mkAppN(getAppFn e)(source_take np(getAppArgs e))`;`EFVar(np+m)(ESort LZero)`;
    `source_drop np(getAppArgs e)`]SOURCE_REPLACE_MATCHED_PREFIX) THEN
  ASM_REWRITE_TAC[GSYM MKAPPN_APPEND;SOURCE_TAKE_DROP;MKAPPN_GETAPP]);;
let SOURCE_CANONICAL_RETURN_SHAPE = prove
 (`!e np c us names m. source_returnPrefix np e=SOME(c,us) /\ source_findIndex c names=SOME m ==>
   getAppFn(source_replaceApps(source_nestCanonSub names us np)0 np e)=EFVar(np+m)(ESort LZero) /\
   LENGTH(getAppArgs(source_replaceApps(source_nestCanonSub names us np)0 np e))=LENGTH(getAppArgs e)-np`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`np:num`;`c:kname`;`us:klevel list`;`names:kname list`;`m:num`]SOURCE_CANONICAL_RETURN_REPLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SOURCE_MKAPPN_HEAD;SOURCE_MKAPPN_ARGS;getAppFn;getAppArgs;APPEND;LENGTH_MAP;SOURCE_DROP_LENGTH]);;
let source_canonical_return_head_theorems=[
 "SOURCE_MKAPPN_HEAD",SOURCE_MKAPPN_HEAD;
 "SOURCE_MKAPPN_ARGS",SOURCE_MKAPPN_ARGS;
 "SOURCE_CANONICAL_RETURN_REPLACE",SOURCE_CANONICAL_RETURN_REPLACE;
 "SOURCE_CANONICAL_RETURN_SHAPE",SOURCE_CANONICAL_RETURN_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL RETURN HEAD VERIFIED] %s\n%!" name)source_canonical_return_head_theorems;;
