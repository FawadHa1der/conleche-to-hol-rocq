(* Actual named K.53 success has a positive parameter prefix. *)
open Con_leche;;
open Source_target_k53_run;;
open Source_nest_syntax;;
open Source_list_inst;;
let SOURCE_K53_NAMED_PARAMETER_POSITIVE = prove
 (`!r env p tys mc tele major field n us.
   source_targetK53 r env p tys mc tele major field=INR T /\
   getAppFn major=EConst n us /\ ~MEM n(source_memberNames p) ==>
   0<source_majorNumParams mc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `mc:source_target_major`;`tele:kexpr list`;`major:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_majorNumParams mc=0`;SOURCE_TAKE_ZERO;mkAppN;SOURCE_NEST_OCC] THEN
  DISCH_THEN(X_CHOOSE_THEN `teleW:kexpr list`(X_CHOOSE_THEN `leafW:kexpr`
   (X_CHOOSE_THEN `nW:kname`(X_CHOOSE_THEN `usW:klevel list`(X_CHOOSE_THEN `usM:klevel list` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ASSUME `getAppFn major=EConst nW usM`) THEN
  REWRITE_TAC[ASSUME `getAppFn major=EConst n us`;injectivity "kexpr"] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN ASM_MESON_TAC[]);;
let source_k53_positive_parameter_theorems=["SOURCE_K53_NAMED_PARAMETER_POSITIVE",SOURCE_K53_NAMED_PARAMETER_POSITIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 POSITIVE PARAMETER VERIFIED] %s\n%!" name)source_k53_positive_parameter_theorems;;
