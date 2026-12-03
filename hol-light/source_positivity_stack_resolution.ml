(* Concrete group extension preserves resolved saved keys, and those keys
   supply the exact historical/installed occurrence-frame equality. *)
open Con_leche;;
open Source_nest_images_resolution;;
open Source_positivity_retained_frames;;
open Source_positivity_stack_variables;;
open Source_positivity_tree;;
open Source_positivity_admissible_values;;
open Source_positivity_readback_context;;
open Source_hoist_adequacy;;
open Source_nest_records;;
let SOURCE_POS_GROUP_STACK_RESOLVED = prove
 (`!env ctx prog us ds grp.
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))prog /\
   ALL(source_resolved env)(MAP FST grp) /\ ALL(source_constsResolve env)ds ==>
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))
    (source_posGroupStack ctx prog us ds grp)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_GROUP_STACK;ALL_APPEND;SOURCE_ALL_REVERSE;ALL_MAP;o_DEF;
   SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYARGS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL(\x:kname#kexpr. source_resolved env(FST x))grp` THEN
  MATCH_MP_TAC MONO_ALL THEN REPEAT STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_POS_RESOLVED_TRUE_FRAME_RETAINED = prove
 (`!S cval env next out phi ctx rows initial dt target b.
   source_retainedNames cval env next out /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAncestor rows b) /\
   ALL(source_constsResolve env)(source_keyArgs(source_posKey(source_posIndexedNode rows b))) ==>
   source_posTrueFrame S next out phi ctx rows initial dt target b=
   source_posTrueFrame S cval env phi ctx rows initial dt target b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_POS_RETAINED_TRUE_FRAME THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`h:kexpr`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_posAncestor rows b`;`ctx:source_nest_ctx`;`env:kenv`]SOURCE_NEST_HOLE_IMAGES_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`i:num`;`h:kexpr`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_stack_resolution_theorems=[
 "SOURCE_POS_GROUP_STACK_RESOLVED",SOURCE_POS_GROUP_STACK_RESOLVED;
 "SOURCE_POS_RESOLVED_TRUE_FRAME_RETAINED",SOURCE_POS_RESOLVED_TRUE_FRAME_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STACK RESOLUTION VERIFIED] %s\n%!" name)source_positivity_stack_resolution_theorems;;
