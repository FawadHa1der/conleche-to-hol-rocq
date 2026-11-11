(* One-step output inversion for the actual positivity walk. Non-Pi branches
   return either the original expression or its checked weak-head result;
   Pi branches reconstruct the recursively normalized codomain. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_frames;;
open Source_nest_walk;;
let SOURCE_NEST_POS_OUTPUT = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   ?w. source_call_whnf r env dep e=INR w /\
    (FST(SND q)=e \/ FST(SND q)=w \/
     ?A B qr. w=EForall A B /\
      source_nestPos r env ctx fuel prog(SUC dep)(SUC kb)(source_inst1(EFVar dep A)0 B)st=INR qr /\
      FST(SND q)=EForall A(source_abstract1 dep 0(FST(SND qr))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN
  ONCE_REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_CASES_TAC `~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))w` THEN
  ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `w:kexpr` THEN ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[getAppFn;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
   SOURCE_FAIL;distinctness "sum";injectivity "sum";PAIR_EQ;FST;SND] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `EFVar a0 a1` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[FST;SND];
    REPEAT STRIP_TAC THEN EXISTS_TAC `EConst a0 a1` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[FST;SND];
    STRUCT_CASES_TAC(ISPEC `getAppFn(a0:kexpr)`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;SOURCE_FAIL;
      distinctness "sum";injectivity "sum";PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `EApp a0 a1` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[FST;SND];
    DISCH_THEN(X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `EForall a0 a1` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC[`a0:kexpr`;`a1:kexpr`;`qr:source_nest_kind#(kexpr#source_nest_state)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FST;SND]]);;
let source_positivity_output_theorems = ["SOURCE_NEST_POS_OUTPUT",SOURCE_NEST_POS_OUTPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE POSITIVITY OUTPUT VERIFIED] %s\n%!" name)source_positivity_output_theorems;;
