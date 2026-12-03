(* Own-member firing reads the actual common parameter arguments. Their
   values agree with the generated source parameter variables directly. *)
open Con_leche;;
open Source_stored_rule_origins;;
open Source_iota;;
open Source_rec_store;;
open Source_bound_prefix_values;;
open Plain_rule;;
let SOURCE_STORED_OWN_FIRE_PLAIN = prove
 (`!find cv rp major rhss rl. ~(source_majorMember major=NONE) /\
   MEM rl(source_tgtStoredRules find cv rp major rhss) ==> rr_fire rl=FirePlain`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`major:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`]SOURCE_STORED_RULES_MEMBER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `ca:constant_val#num`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` ASSUME_TAC) THEN ASM_REWRITE_TAC[rr_fire] THEN REWRITE_TAC[rr_fire]);;
let SOURCE_PLAIN_FITTED_COMPARANDS = prove
 (`!S oldval oldenv psi base cval env phi rho d Gamma vars rl lps us ctorLps args rp.
   source_boundVariables vars /\ LENGTH vars<=rp /\ rp<=LENGTH args /\
   rr_ctorParams rl=LENGTH vars /\ rr_fire rl=FirePlain /\
   ALL(source_compareReady S cval env phi d Gamma rho)args ==>
   ALL(source_compareReady S cval env phi d Gamma rho)(SND(source_recFireComparands rl lps us ctorLps args rp)) /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(SND(source_recFireComparands rl lps us ctorLps args rp))=
    MAP(\e. interp S oldval oldenv(source_readAt rp e)psi
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))base))vars`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;SND] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RULE_ALL_TAKE_DROP];CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_BOUND_PARAMETER_RUNTIME_VALUES THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_plain_fitted_comparands_theorems=[
 "SOURCE_STORED_OWN_FIRE_PLAIN",SOURCE_STORED_OWN_FIRE_PLAIN;
 "SOURCE_PLAIN_FITTED_COMPARANDS",SOURCE_PLAIN_FITTED_COMPARANDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PLAIN FITTED COMPARANDS VERIFIED] %s\n%!" name)source_plain_fitted_comparands_theorems;;
