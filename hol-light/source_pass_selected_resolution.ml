(* Every actual selected constructor signature in the later generation
   world is supported in its historical checking environment. All support
   facts come from the executed pass and accepted declaration history. *)
open Con_leche;;
open Source_pass_support_services;;
open Source_nf_resolved_pass;;
open Source_pass_class_resolution;;
open Source_block_selected_resolution;;
open Source_resolution_block_store;;
open Source_knot;;
let SOURCE_ACCEPTED_PASS_SELECTED_SIGNATURES = prove
 (`!ds r pins fe mode p isRec q S cval env tys generated c ca out.
   source_checkFullFold r pins source_fullEmpty ds=INR fe /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\
   source_natCertified S cval(source_flattenEnv(source_passEnv q)) /\
   source_wfCertified S cval(source_flattenEnv(source_passEnv q)) /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR generated /\
   MEM ca(source_majorCtors(source_getDefault generated c source_defaultMajor)) /\
   source_classCtorOf(source_core mode)env(source_passShape q)tys(source_passReading q)generated c ca=INR out ==>
   source_constsResolve(source_flattenEnv(source_passEnv q))(source_ctorDeclared out) /\
   source_constsResolve(source_flattenEnv(source_passEnv q))(source_ctorWalked out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`;
   `source_core mode`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_ACCEPTED_PASS_SUPPORT_METADATA) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_resolutionCalls(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))(source_core mode)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_PASS_RESOLUTION_CORE THEN MAP_EVERY EXISTS_TAC
     [`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`;`source_core mode`;
      `p:source_block_shape`;`isRec:bool`;`S:st_ops`;`cval:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`mode:source_mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_CLASS_ARGS_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `ALL(source_nfResolved(source_flattenEnv(source_passEnv q)))(source_passTable q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_NFS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`mode:source_mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\ca. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type(FST ca))))(source_passCtors q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_CTOR_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GENERATED_SELECTED_SIGNATURES_RESOLVED THEN MAP_EVERY EXISTS_TAC
   [`source_core mode`;`env:kenv`;`source_passShape q`;`source_passParams q`;`source_passCtors q`;
    `source_passReading q`;`source_passClasses q`;`tys:kexpr list`;`source_passTable q`;
    `generated:source_target_major list`;`c:num`;`ca:constant_val#num`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_pass_selected_resolution_theorems=["SOURCE_ACCEPTED_PASS_SELECTED_SIGNATURES",SOURCE_ACCEPTED_PASS_SELECTED_SIGNATURES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS SELECTED RESOLUTION VERIFIED] %s\n%!" name)source_pass_selected_resolution_theorems;;
