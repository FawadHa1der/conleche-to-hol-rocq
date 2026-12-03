(* K.53's executed parameter comparison is reusable for the exact
   restored occurrence key. Canonicalization makes annotation erasure
   operationally harmless; this does not rely on semantic completeness. *)
open Con_leche;;
open Source_target_comparison_erasure;;
open Source_restored_call_parameters;;
open Source_hole_restored_arity;;
open Source_graph_recursor_value;;
let SOURCE_RESTORED_PARAMETER_MATCH = prove
 (`!r env p tys pfvs classUs classArgs w name us params indices.
   source_eraseFVarTys w=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) /\
   source_targetClassMatch r env p tys pfvs classUs classArgs us params=INR T ==>
   source_targetClassMatch r env p tys pfvs classUs classArgs us
    (source_take(LENGTH params)(getAppArgs w))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`pfvs:kexpr list`;
   `classUs:klevel list`;`classArgs:kexpr list`;`us:klevel list`;
   `source_take(LENGTH(params:kexpr list))(getAppArgs w)`;`params:kexpr list`]SOURCE_TARGET_CLASS_ERASED_RIGHT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTORED_CALL_PARAMETER_PREFIX THEN MAP_EVERY EXISTS_TAC[`name:kname`;`us:klevel list`;`indices:kexpr list`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_RESTORED_NAMED_KEY_MATCH = prove
 (`!r env p tys pfvs classUs classArgs f leaf name us params indices.
   getAppFn leaf=EConst name us /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) /\
   source_targetClassMatch r env p tys pfvs classUs classArgs us params=INR T ==>
   source_targetClassMatch r env p tys pfvs classUs classArgs us
    (MAP(source_replaceFVars f)(source_take(LENGTH params)(getAppArgs leaf)))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`pfvs:kexpr list`;
   `classUs:klevel list`;`classArgs:kexpr list`;`source_replaceFVars f leaf`;`name:kname`;`us:klevel list`;
   `params:kexpr list`;`indices:kexpr list`]SOURCE_RESTORED_PARAMETER_MATCH) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_replaceFVars f leaf=mkAppN(EConst name us)(MAP(source_replaceFVars f)(getAppArgs leaf))`
   SUBST1_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;SOURCE_TAKE_MAP]]);;
let SOURCE_RESTORED_HOLE_KEY_MATCH = prove
 (`!r env p tys pfvs classUs classArgs f leaf slot ty name us saved params indices.
   getAppFn leaf=EFVar slot ty /\ f slot=SOME(mkAppN(EConst name us)saved) /\ LENGTH saved=LENGTH params /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) /\
   source_targetClassMatch r env p tys pfvs classUs classArgs us params=INR T ==>
   source_targetClassMatch r env p tys pfvs classUs classArgs us saved=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`pfvs:kexpr list`;
   `classUs:klevel list`;`classArgs:kexpr list`;`source_replaceFVars f leaf`;`name:kname`;`us:klevel list`;
   `params:kexpr list`;`indices:kexpr list`]SOURCE_RESTORED_PARAMETER_MATCH) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_replaceFVars f leaf=mkAppN(EConst name us)
    (APPEND saved(MAP(source_replaceFVars f)(getAppArgs leaf)))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;MKAPPN_APPEND];
    REWRITE_TAC[SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;GSYM(ASSUME `LENGTH(saved:kexpr list)=LENGTH(params:kexpr list)`);
     SOURCE_TAKE_APPEND_PREFIX]]);;
let source_restored_key_comparison_theorems=[
 "SOURCE_RESTORED_PARAMETER_MATCH",SOURCE_RESTORED_PARAMETER_MATCH;
 "SOURCE_RESTORED_NAMED_KEY_MATCH",SOURCE_RESTORED_NAMED_KEY_MATCH;
 "SOURCE_RESTORED_HOLE_KEY_MATCH",SOURCE_RESTORED_HOLE_KEY_MATCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED KEY COMPARISON VERIFIED] %s\n%!" name)source_restored_key_comparison_theorems;;
