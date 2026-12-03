(* Exact state-changing branches of the actual fueled positivity walk. *)
open Con_leche;;
open Source_lambda;;
open Source_inference;;
open Source_declaration_checks;;
open Source_nest_walk;;
open Source_block_telescope;;

open Source_positivity_output;;
let SOURCE_NEST_POS_CONTAINER_STATE_CASES = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   ?w. source_call_whnf r env dep e=INR w /\
    (SND(SND q)=st \/
     (?A B qr. w=EForall A B /\
      source_nestPos r env ctx fuel prog(SUC dep)(SUC kb)(source_inst1(EFVar dep A)0 B)st=INR qr /\
      SND(SND q)=SND(SND qr)) \/
     (?n us res. getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
      source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
      source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us(getAppArgs w)st=INR res /\
      SND(SND q)=SND res))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN
  ONCE_REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_CASES_TAC `~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))w` THEN
  ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `w:kexpr` THEN ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))w`
   ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[getAppFn;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    SOURCE_FAIL;distinctness "sum";injectivity "sum";PAIR_EQ;FST;SND] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `EFVar a0 a1` THEN ASM_REWRITE_TAC[] THEN
    DISJ1_TAC THEN ASM_MESON_TAC[FST;SND];
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[getAppArgs]) THEN EXISTS_TAC `EConst a0 a1` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`a0:kname`;`a1:klevel list`;`x':source_nest_kind#source_nest_state`] THEN
    ASM_REWRITE_TAC[getAppFn;getAppArgs] THEN ASM_MESON_TAC[FST;SND];
    MP_TAC(ISPEC `getAppFn(a0:kexpr)`(cases "kexpr")) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;SOURCE_FAIL;
      distinctness "sum";injectivity "sum";PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[getAppArgs]) THEN EXISTS_TAC `EApp a0 a1` THEN ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC THEN ASM_MESON_TAC[FST;SND];
      DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`a0':kname`;`a1':klevel list`;`x':source_nest_kind#source_nest_state`] THEN
      ASM_REWRITE_TAC[getAppFn;getAppArgs] THEN ASM_MESON_TAC[FST;SND]];
    DISCH_THEN(X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `EForall a0 a1` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC[`a0:kexpr`;`a1:kexpr`;`qr:source_nest_kind#(kexpr#source_nest_state)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FST;SND]]);;
let source_container_walk_cases_theorems=[
 "SOURCE_NEST_POS_CONTAINER_STATE_CASES",SOURCE_NEST_POS_CONTAINER_STATE_CASES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL WALK CASES VERIFIED] %s\n%!" name)source_container_walk_cases_theorems;;
