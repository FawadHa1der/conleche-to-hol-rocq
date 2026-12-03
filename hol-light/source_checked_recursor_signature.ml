(* The signature needed by actual runtime fitting comes from the executed
   generated constant check in the previous constructor model. *)
open Con_leche;;
open Source_generated_types;;
open Source_rule_scope;;
let SOURCE_CHECKED_RECURSOR_SIGNATURE = prove
 (`!S cval env phi rho r p nested params tbl rd ms cvs block rows j q.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_nthOption rows j=SOME q ==>
   source_readAt 0(cv_type(FST q))=cv_type(FST q) /\
   GradedDenoted S cval env(source_readAt 0(cv_type(FST q)))phi rho /\
   st_IsTy S(interp S cval env(source_readAt 0(cv_type(FST q)))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_classConstOk r env(FST(q:constant_val#source_target_major#kexpr list))=INR T`
    ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SOURCE_GEN_REC_TYPES_CHECKED
      (ASSUME `source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows`)) THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_ALL;ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt 0(cv_type(FST(q:constant_val#source_target_major#kexpr list)))=cv_type(FST q)`
    ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_NO_FVARS THEN
    ASM_MESON_TAC[SOURCE_CLASS_CONST_ACCEPTANCE;SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM SOURCE_GRADEDTY] THEN
  MATCH_MP_TAC SOURCE_CLASS_CONST_TYPE THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]);;
let source_checked_recursor_signature_theorems=["SOURCE_CHECKED_RECURSOR_SIGNATURE",SOURCE_CHECKED_RECURSOR_SIGNATURE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED RECURSOR SIGNATURE VERIFIED] %s\n%!" name)source_checked_recursor_signature_theorems;;
