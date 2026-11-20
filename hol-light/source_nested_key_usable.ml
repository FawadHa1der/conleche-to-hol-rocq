(* Cache semantics quantify over later typed uses. They impose no global
   frame requirement on a key for which no typed valuation exists. *)
open Con_leche;;
open Source_nested_empty_relation;;
open Source_nest_key_invariant;;
open Source_constructor_key_support;;
let SOURCE_NESTED_KEY_USABLE = new_definition
 `source_nestedKeyUsable S cval env phi ctx key <=>
   !current kb indices rel ni ty.
    source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)rel /\
    source_nestedVariableTypes S cval env phi rel(source_hiAt ctx 0+kb)
     (mkAppN(EConst(source_keyName key)(source_keyLevels key))(APPEND(source_keyArgs key)indices)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH(current:source_nest_hole list)))key=INR(ni,ty) /\
    LENGTH indices=ni /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH current))a)indices ==>
    source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)
     (mkAppN(EConst(source_keyName key)(source_keyLevels key))(APPEND(source_keyArgs key)indices))
     (source_closedOccurrence ctx current(source_hiAt ctx 0+kb))rel`;;
let SOURCE_NESTED_USABLE_CACHE_REUSE = prove
 (`!S cval env phi ctx st n us ds current kb indices rel ni ty.
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys st) /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)rel /\
   source_nestedVariableTypes S cval env phi rel(source_hiAt ctx 0+kb)(mkAppN(EConst n us)(APPEND ds indices)) /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH(current:source_nest_hole list)))(SourceNestKey n us ds)=INR(ni,ty) /\
   LENGTH indices=ni /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH current))a)indices ==>
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))current(source_hiAt ctx 0+kb)
    (mkAppN(EConst n us)(APPEND ds indices))(source_closedOccurrence ctx current(source_hiAt ctx 0+kb))rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestedKeyUsable S cval env phi ctx(SourceNestKey n us ds)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_KEYS_ALL_REUSE THEN EXISTS_TAC `st:source_nest_state` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_NESTED_KEY_USABLE;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN
    DISCH_THEN(MP_TAC o SPECL[`current:source_nest_hole list`;`kb:num`;`indices:kexpr list`;
      `rel:(num->V)->(num->V)->bool`;`ni:num`;`ty:kexpr`]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NESTED_USABLE_CACHE_ACCEPT = prove
 (`!S cval env phi ctx st us ds grp active records.
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   ALL(\p:kname#kexpr. source_nestedKeyUsable S cval env phi ctx(SourceNestKey(FST p)us ds))grp ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)
    (SourceNestState(source_nestAcceptGroup us ds grp(source_stateKeys st))active records)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KEYS_ALL;SOURCE_STATEKEYS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_KEYS_ACCEPT_GROUP THEN ASM_REWRITE_TAC[]);;
let source_nested_key_usable_theorems=[
 "SOURCE_NESTED_USABLE_CACHE_REUSE",SOURCE_NESTED_USABLE_CACHE_REUSE;
 "SOURCE_NESTED_USABLE_CACHE_ACCEPT",SOURCE_NESTED_USABLE_CACHE_ACCEPT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED KEY USABLE VERIFIED] %s\n%!" name)source_nested_key_usable_theorems;;
