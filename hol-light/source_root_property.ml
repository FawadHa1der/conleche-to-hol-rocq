(* Root constructors and later class seeds both retain the complete
   execution provenance supplied by the actual fueled positivity walk. *)
open Con_leche;;
open Source_walk_property;;
open Source_nest_root;;
let SOURCE_NEST_ROOT_PROPERTY = prove
 (`!css P r env ctx holes st out.
   source_nestedRecordRule P ctx r env /\
   ALL(source_ctorRecordRule P ctx r env [] (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
    (source_ctxParams ctx)(source_ctxNames ctx)holes)css /\
   source_nfAll P st /\ source_nestRoot r env ctx holes css st=INR out ==>
   source_nfAll P(SND out)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum"] THEN MESON_TAC[SND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:((source_nest_kind list#kexpr)list)list#source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "root result") THEN
  SUBGOAL_THEN `source_nfAll P(SND(x:(source_nest_kind list#kexpr)list#source_nest_state))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_PROPERTY THEN
    MAP_EVERY EXISTS_TAC[`h:(constant_val#num)list`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`source_whnfWalkFuel`;`[]:source_nest_hole list`;
      `source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;`source_ctxNames ctx`;`holes:kexpr list`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NEST_POS_PROPERTY];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`P:source_nest_ctor_nf->bool`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `SND(x:(source_nest_kind list#kexpr)list#source_nest_state)`;
    `x':((source_nest_kind list#kexpr)list)list#source_nest_state`]) THEN ASM_REWRITE_TAC[SND]);;
let SOURCE_NEST_SEEDS_PROPERTY = prove
 (`!seeds P r env ctx st out.
   source_nestedRecordRule P ctx r env /\ source_nfAll P st /\ source_nestSeeds r env ctx seeds st=INR out ==>
   source_nfAll P out`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_SEEDS;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_SEEDS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nfAll P(SND(x':source_nest_kind#source_nest_state))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CONT_KEY_PROPERTY THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`source_seedFuelGo 1024(source_keyArgs(FST(h:source_nest_key#num)))`;`[]:source_nest_hole list`;`0`;
      `source_keyName(FST(h:source_nest_key#num))`;`source_keyLevels(FST(h:source_nest_key#num))`;
      `source_keyArgs(FST(h:source_nest_key#num))`;`SND(h:source_nest_key#num)`;`SND(x:num#kexpr)`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NEST_POS_PROPERTY];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`P:source_nest_ctor_nf->bool`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `SND(x':source_nest_kind#source_nest_state)`;`out:source_nest_state`]) THEN ASM_REWRITE_TAC[]);;
let source_root_property_theorems=[
 "SOURCE_NEST_ROOT_PROPERTY",SOURCE_NEST_ROOT_PROPERTY;
 "SOURCE_NEST_SEEDS_PROPERTY",SOURCE_NEST_SEEDS_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT PROPERTY VERIFIED] %s\n%!" name)source_root_property_theorems;;
