(* The actual checked former block supplies the parameter context used by
   constructor checking, from the first member's canonical parameter fit. *)
open Con_leche;;
open Source_block_satisfaction;;
open Source_block_parameter_fit;;
let SOURCE_BLOCK_INDS_PARAMETER_COUNT = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) ==>
   source_bs_nP p1=source_bs_nP p`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN MESON_TAC[SOURCE_BLOCK_SORT_FIELDS]);;
let SOURCE_ACCEPTED_PARAMETER_CONTEXT = prove
 (`!S cval env phi r p isRec out cvs p1 first find ctx hs base values.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs find=INR(ctx,hs) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values ==>
   source_boundVariables(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext(source_ctxParams ctx))phi(source_consValues values base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bs_nP p1=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_PARAMETER_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `?ms s. MEM ms(source_bs_members p) /\ source_checkBlockTele r env(source_bs_nP p)ms=INR(first,s)`
   (X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_BLOCK_PARAMETER_CONTEXT THEN
  MAP_EVERY EXISTS_TAC[`p1:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;`hs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `cv:constant_val` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(cv:constant_val)=first` SUBST1_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];
    ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];
    ASM_MESON_TAC[SOURCE_BLOCK_FORMER_TYPE;SOURCE_GRADEDTY];
    MAP_EVERY EXISTS_TAC[`source_formerParameters(source_bs_nP p)first`;`source_mkPis(source_formerIndices(source_bs_nP p)first)(ESort s)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_STORED_FORMER_PARAMETERS]]);;
let SOURCE_ACCEPTED_MEMBER_PARAMETERS = prove
 (`!S cval env phi r p isRec out cvs p1 first cv base values.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nthOption cvs 0=SOME first /\ MEM cv cvs /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values ==>
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_gradedTy S cval env phi base(cv_type cv) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)cv)values /\
   ?s. source_stripPis(source_bs_nP p)(cv_type cv)=
    SOME(source_formerParameters(source_bs_nP p)cv,source_mkPis(source_formerIndices(source_bs_nP p)cv)(ESort s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ms s. MEM ms(source_bs_members p) /\ source_checkBlockTele r env(source_bs_nP p)ms=INR(cv,s)`
   (X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];
    ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE];
    ASM_MESON_TAC[SOURCE_BLOCK_FORMER_TYPE];
    ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_PARAMETER_FIT];
    EXISTS_TAC `s:klevel` THEN ASM_MESON_TAC[SOURCE_STORED_FORMER_PARAMETERS]]);;
let source_accepted_context_theorems = [
 "SOURCE_BLOCK_INDS_PARAMETER_COUNT",SOURCE_BLOCK_INDS_PARAMETER_COUNT;
 "SOURCE_ACCEPTED_PARAMETER_CONTEXT",SOURCE_ACCEPTED_PARAMETER_CONTEXT;
 "SOURCE_ACCEPTED_MEMBER_PARAMETERS",SOURCE_ACCEPTED_MEMBER_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED CONTEXT VERIFIED] %s\n%!" name)source_accepted_context_theorems;;
