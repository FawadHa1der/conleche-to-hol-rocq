(* Source-name support for the four executed positivity judgements. These
   predicates record syntax only; they contain no semantic graph law. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
open Source_resolution_syntax;;
open Source_resolution_crest;;
open Source_nested_prior_syntax;;
open Source_nested_prior_constructors;;
open Source_declaration_checks;;
open Source_nest_records;;
let SOURCE_POS_INPUT_RESOLVED = new_recursive_definition source_pos_judgement_RECURSION
 `(!env prog dep kb e kind nf.
   source_posInputResolved env(SourcePosField prog dep kb e kind nf) <=> source_constsResolve env e) /\
  (!env prog base n j cur ks nds body.
   source_posInputResolved env(SourcePosTele prog base n j cur ks nds body) <=> source_constsResolve env cur) /\
  (!env prog hi us ds names holes cs.
   source_posInputResolved env(SourcePosCtors prog hi us ds names holes cs) <=>
    ALL(source_constsResolve env)ds /\ ALL(source_constsResolve env)holes /\
    ALL(\q. source_constsResolve env(cv_type(FST(q:constant_val#num))))cs) /\
  (!env prog us ds grp.
   source_posInputResolved env(SourcePosFrame prog us ds grp) <=> ALL(source_constsResolve env)ds)`;;
let SOURCE_POS_KEY_RESOLVED = new_definition
 `source_posKeyResolved env t <=> source_resolved env(source_keyName(source_posKey t)) /\
   ALL(source_constsResolve env)(source_keyArgs(source_posKey t))`;;
let SOURCE_POS_NORMALIZED_KEY_RESOLVED = prove
 (`!env r d e w n us np.
   source_resolutionCalls env env r /\ source_constsResolve env e /\
   source_call_whnf r env d e=INR w /\ getAppFn w=EConst n us ==>
   source_resolved env n /\ ALL(source_constsResolve env)(source_take np(getAppArgs w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve env w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`w:kexpr`;`env:kenv`]SOURCE_RESOLVE_HEAD) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]];
    MATCH_MP_TAC SOURCE_RESOLVE_TAKE THEN MATCH_MP_TAC SOURCE_RESOLVE_ARGS THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_POS_GROUP_ANNOTATIONS_RESOLVED = prove
 (`!ctx env prog us ds grp.
   source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_constsResolve env)ds /\ source_posGroupInstances ctx prog us ds grp ==>
   ALL(\q:kname#kexpr. source_constsResolve env(SND q))grp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `q:kname#kexpr` THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_POS_GROUP_INSTANCES](ASSUME `source_posGroupInstances ctx prog us ds grp`)) THEN
  DISCH_THEN(MP_TAC o SPEC `q:kname#kexpr`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_TAC `ni:num`)] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`env:kenv`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
   `SourceNestKey(FST(q:kname#kexpr))us ds`;`ni:num`;`SND(q:kname#kexpr)`]SOURCE_NEST_INST_TYPE_RESOLVED) THEN
  REWRITE_TAC[SOURCE_KEYARGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_POS_FRAME_CTORS_RESOLVED = prove
 (`!ctx env prog us ds grp cs.
   source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_constsResolve env)ds /\ source_posGroupInstances ctx prog us ds grp /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs ==>
   ALL(source_constsResolve env)(source_mapIdx(\i q:kname#kexpr.
    EFVar(source_hiAt ctx(LENGTH prog)+i)(SND q))grp) /\
   ALL(\q. source_constsResolve env(cv_type(FST(q:constant_val#num))))cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROUP_HOLES_RESOLVED THEN
    MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`prog:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
     `grp:(kname#kexpr)list`]SOURCE_POS_GROUP_ANNOTATIONS_RESOLVED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM;FST] THEN
    MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`env:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`MAP FST(grp:(kname#kexpr)list)`;
     `LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`]SOURCE_NEST_GROUP_CTOR_RESOLVED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]]);;
let source_positivity_resolution_inputs_theorems=[
 "SOURCE_POS_NORMALIZED_KEY_RESOLVED",SOURCE_POS_NORMALIZED_KEY_RESOLVED;
 "SOURCE_POS_GROUP_ANNOTATIONS_RESOLVED",SOURCE_POS_GROUP_ANNOTATIONS_RESOLVED;
 "SOURCE_POS_FRAME_CTORS_RESOLVED",SOURCE_POS_FRAME_CTORS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RESOLUTION INPUTS VERIFIED] %s\n%!" name)source_positivity_resolution_inputs_theorems;;
