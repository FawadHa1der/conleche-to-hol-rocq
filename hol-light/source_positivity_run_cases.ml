(* Exhaust the actual occurring branch without losing its output state,
   negative-domain guard, or rejection of current-block named containers. *)
open Con_leche;;
open Source_nest_walk;;
let SOURCE_POS_OCCURRING_RUN_CASES = prove
 (`!fuel r env ctx prog dep kb e st q w.
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   (?A B qr. w=EForall A B /\
      ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))A /\
      source_nestPos r env ctx fuel prog(SUC dep)(SUC kb)(source_inst1(EFVar dep A)0 B)st=INR qr /\
      q=(FST qr,(EForall A(source_abstract1 dep 0(FST(SND qr))),SND(SND qr)))) \/
   (?i ty. getAppFn w=EFVar i ty) \/
   (?n us res. getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
      source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us(getAppArgs w)st=INR res /\
      q=(FST res,(w,SND res)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q` THEN
  REWRITE_TAC[SOURCE_NEST_POS;LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[SOURCE_BIND_INR] THEN
  MP_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[getAppFn;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
   SOURCE_FAIL;distinctness "sum";injectivity "sum";PAIR_EQ;FST;SND] THENL
   [MESON_TAC[];
    REPEAT STRIP_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC[`a0:kname`;`a1:klevel list`;`x':source_nest_kind#source_nest_state`] THEN
    ASM_REWRITE_TAC[getAppFn;getAppArgs] THEN ASM_MESON_TAC[];
    MP_TAC(ISPEC `getAppFn(a0:kexpr)`(cases "kexpr")) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;SOURCE_FAIL;
     distinctness "sum";injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC[`a0':num`;`a1':kexpr`] THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`a0':kname`;`a1':klevel list`;`x':source_nest_kind#source_nest_state`] THEN
      ASM_REWRITE_TAC[getAppFn;getAppArgs] THEN ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `unused:bool`(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC[`a0:kexpr`;`a1:kexpr`;`qr:source_nest_kind#(kexpr#source_nest_state)`] THEN
    ASM_REWRITE_TAC[]]);;
let source_positivity_run_cases_theorems=["SOURCE_POS_OCCURRING_RUN_CASES",SOURCE_POS_OCCURRING_RUN_CASES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RUN CASES VERIFIED] %s\n%!" name)source_positivity_run_cases_theorems;;
