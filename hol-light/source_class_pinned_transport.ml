(* Actual historical class pins transport their parameter readings through
   later installation and through the additional generated prefix binders. *)
open Con_leche;;
open Source_class_pinned_readings;;
open Source_class_argument_bindings;;
open Source_class_argument_closure;;
open Source_class_targets;;
open Source_class_records;;
open Source_lambda;;
open Source_bound_variables;;
open Source_crest_bindings;;
open Source_known_variables;;
open Source_target_class_extended_readings;;
open Source_generated_stored_maps;;
open Source_table_scope;;
open Source_nest_syntax;;
open Source_nest_context;;
open Recursor_transfer;;
let SOURCE_CLASSES_NFS_ARGS_GRADED = prove
 (`!ms r env p tys tbl out S cval evalEnv phi rho d.
   ALL(\m. ALL(\e. GradedDenoted S cval evalEnv(source_readAt d e)phi rho)(source_majorArgs m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. ALL(\e. GradedDenoted S cval evalEnv(source_readAt d e)phi rho)(source_majorArgs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_PINNED_PARAMETER_VALUES_TRANSFER = prove
 (`!S cval env next out phi d extra rho es.
   GradedTransfer S cval env next out /\ ALL(source_frame d)es /\
   ALL(\e. GradedDenoted S cval env(source_readAt d e)phi(source_dropFrame extra rho))es ==>
   MAP(\e. interp S next out(source_readAt(d+extra)e)phi rho)es=
   MAP(\e. interp S cval env(source_readAt(d+extra)e)phi rho)es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
   `d:num`;`extra:num`;`es:kexpr list`;`rho:num->V`]SOURCE_RETAINED_LIST_READING_DROP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `d:num`;`extra:num`;`es:kexpr list`;`rho:num->V`]SOURCE_RETAINED_LIST_READING_DROP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_readAt d e`;`phi:kname->num`;`source_dropFrame extra rho`]
   (REWRITE_RULE[GradedTransfer](ASSUME `GradedTransfer S cval env next out`))) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ALL_MEM];MESON_TAC[]]);;
let SOURCE_CHECKED_CLASS_PARAMETERS_TRANSFER = prove
 (`!S cval env next out phi rho prefix vars r p ctors rd ms genEnv tys tbl g extra.
   GradedTransfer S cval env next out /\ source_callsSound S cval env phi r /\
   source_boundVariables vars /\ source_bs_nP p=LENGTH vars /\
   GSat S cval env(source_variableContext vars)phi(source_dropFrame extra(source_consValues prefix rho)) /\
   source_checkBlockClasses r env p vars ctors=INR(rd,ms) /\
   source_classesNfs r genEnv p tys tbl ms=INR(source_genClasses g) /\
   LENGTH(source_genPrefix g)=LENGTH vars+extra ==>
   !c. source_storedClassParams S next out phi rho prefix g rd c=
    source_storedClassParams S cval env phi rho prefix g rd c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. ALL(\e. GradedDenoted S cval env(source_readAt(LENGTH(vars:kexpr list))e)phi
    (source_dropFrame extra(source_consValues prefix rho)))(source_majorArgs m))(source_genClasses g)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_ARGS_GRADED THEN
    MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;
     `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_BLOCK_CLASS_ARGS_GRADED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_knownVariables vars)(source_majorArgs m))(source_genClasses g)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_ARGS_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;
     `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARGS_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;
     `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(\e. source_bvarBound e=0)(source_majorArgs m))(source_genClasses g)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_ARGS_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;
     `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARGS_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`vars:kexpr list`;
     `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_MEM];ALL_TAC] THEN
  X_GEN_TAC `c:num` THEN REWRITE_TAC[SOURCE_STORED_CLASS_PARAMS] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_PINNED_PARAMETER_VALUES_TRANSFER THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
      MATCH_MP_TAC SOURCE_KNOWN_FRAME THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC[`i:num`;`A:kexpr`] THEN DISCH_TAC THEN
        MP_TAC(SPECL[`i:num`;`EFVar i A`](REWRITE_RULE[SOURCE_BOUND_VARIABLES]
         (ASSUME `source_boundVariables vars`))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[injectivity "kexpr"] THEN MESON_TAC[]];
        ASM_MESON_TAC[ALL_EL;ALL_MEM]];
      ASM_MESON_TAC[ALL_EL]];
    REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORARGS;ALL]]);;
let source_class_pinned_transport_theorems=[
 "SOURCE_CLASSES_NFS_ARGS_GRADED",SOURCE_CLASSES_NFS_ARGS_GRADED;
 "SOURCE_PINNED_PARAMETER_VALUES_TRANSFER",SOURCE_PINNED_PARAMETER_VALUES_TRANSFER;
 "SOURCE_CHECKED_CLASS_PARAMETERS_TRANSFER",SOURCE_CHECKED_CLASS_PARAMETERS_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS PINNED TRANSPORT VERIFIED] %s\n%!" name)source_class_pinned_transport_theorems;;
