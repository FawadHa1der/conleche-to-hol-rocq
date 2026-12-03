(* Executed historical parameter inference and exact retained forest names
   transport the actual caller-tag relation through constructor installation. *)
open Con_leche;;
open Source_positivity_stack_resolution;;
open Source_class_pinned_transport;;
open Source_positivity_graph_relation;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
let SOURCE_POS_CHECKED_TAG_PINNED_TRANSFER = prove
 (`!S cval env next out phi ctx rows initial dt target b blocks current g rd rho prefix
   data levels member r compareEnv p tys majors m idx y u vars ctors ms genEnv tbl extra.
   source_retainedNames cval env next out /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAncestor rows b) /\
   ALL(source_constsResolve env)(source_keyArgs(source_posKey(source_posIndexedNode rows b))) /\
   GradedTransfer S cval env next out /\ source_callsSound S cval env phi r /\
   source_boundVariables vars /\ source_bs_nP p=LENGTH vars /\
   GSat S cval env(source_variableContext vars)phi(source_dropFrame extra(source_consValues prefix rho)) /\
   source_checkBlockClasses r env p vars ctors=INR(rd,ms) /\
   source_classesNfs r genEnv p tys tbl ms=INR(source_genClasses g) /\
   LENGTH(source_genPrefix g)=LENGTH vars+extra ==>
   (source_posCheckedClassTag S next out phi ctx blocks current rows initial dt target
     (LENGTH(source_readClasses rd))data levels(source_storedClassParams S next out phi rho prefix g rd)member
     r compareEnv p tys majors b m idx y u <=>
    source_posCheckedClassTag S cval env phi ctx blocks current rows initial dt target
     (LENGTH(source_readClasses rd))data levels(source_storedClassParams S cval env phi rho prefix g rd)member
     r compareEnv p tys majors b m idx y u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;
   `out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `initial:num->V`;`dt:num`;`target:num->V`;`b:num`]SOURCE_POS_RESOLVED_TRUE_FRAME_RETAINED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `!c. c<LENGTH(source_readClasses rd) ==>
   source_storedClassParams S next out phi rho prefix g rd c=source_storedClassParams S cval env phi rho prefix g rd c`
   ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;
     `out:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`vars:kexpr list`;`r:source_calls`;
     `p:source_block_shape`;`ctors:((constant_val#num)list)list`;`rd:source_class_read`;`ms:source_target_major list`;
     `genEnv:kenv`;`tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`g:source_class_gen`;`extra:num`]
     SOURCE_CHECKED_CLASS_PARAMETERS_TRANSFER) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_CHECKED_CLASS_TAG;SOURCE_CHECKED_CLASS_TAG;SOURCE_CLASS_COMPATIBLE] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN (DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num` THEN
  MP_TAC(SPEC `c:num`(ASSUME `!c. c<LENGTH(source_readClasses rd) ==>
   source_storedClassParams S next out phi rho prefix g rd c=source_storedClassParams S cval env phi rho prefix g rd c`)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;
let source_positivity_pinned_tag_theorems=["SOURCE_POS_CHECKED_TAG_PINNED_TRANSFER",SOURCE_POS_CHECKED_TAG_PINNED_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY PINNED TAG VERIFIED] %s\n%!" name)source_positivity_pinned_tag_theorems;;
