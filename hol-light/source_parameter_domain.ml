(* Successful source domain comparison identifies type readings in the
   shared context. Graded type membership supplies both nonpoint premises. *)
open Con_leche;;
open Source_constants;;
open Source_claims;;
open Source_semantic_services;;
open Source_parameter_context_type;;
let SOURCE_CONTEXT_TYPE_CLOSED = prove
 (`!S cval env phi e. source_fvarRange e=0 /\ source_bvarBound e=0 /\
   (!rho. source_gradedTy S cval env phi rho e) ==>
   source_contextType S cval env phi[]0 e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CONTEXT_TYPE] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOk S cval env phi 0[]e` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_NIL_LEAVES THEN ASM_SIMP_TAC[LENGTH;SOURCE_ZERO_RANGE_LEAVES];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CTXOK;SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS] THEN MESON_TAC[]);;
let SOURCE_CONTEXT_DOMAIN_EQUAL = prove
 (`!S cval env phi Gamma d a b rho. SetTheory S /\
   source_contextType S cval env phi Gamma d a /\ source_contextType S cval env phi Gamma d b /\
   source_defeqClaim S cval env phi d a b /\ GSat S cval env Gamma phi rho ==>
   interp S cval env(source_readAt d a)phi rho=interp S cval env(source_readAt d b)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONTEXT_TYPE] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`Gamma:kexpr list`;`rho:num->V`]
    (REWRITE_RULE[SOURCE_DEFEQ_CLAIM](ASSUME `source_defeqClaim S cval env phi d a b`))) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY;ST_ISTY_NE_PT]);;
let SOURCE_CHECKED_DOMAIN_EQUAL = prove
 (`!S cval env phi r Gamma d a b rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_contextType S cval env phi Gamma d a /\ source_contextType S cval env phi Gamma d b /\
   source_call_defeq r env d a b=INR T /\ GSat S cval env Gamma phi rho ==>
   interp S cval env(source_readAt d a)phi rho=interp S cval env(source_readAt d b)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CONTEXT_DOMAIN_EQUAL THEN
  EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND]);;
let source_parameter_domain_theorems = [
 "SOURCE_CONTEXT_TYPE_CLOSED",SOURCE_CONTEXT_TYPE_CLOSED;
 "SOURCE_CONTEXT_DOMAIN_EQUAL",SOURCE_CONTEXT_DOMAIN_EQUAL;
 "SOURCE_CHECKED_DOMAIN_EQUAL",SOURCE_CHECKED_DOMAIN_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER DOMAIN VERIFIED] %s\n%!" name)source_parameter_domain_theorems;;
