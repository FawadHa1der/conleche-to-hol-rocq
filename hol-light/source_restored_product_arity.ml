(* The actual product callback preserves the recursive codomain's restored
   named leaf and arity when closing its fresh telescope variable. *)
open Con_leche;;
open Source_restored_abstract_arity;;
open Source_recursive_product_run;;
let SOURCE_NEST_HOLE_IMG_OUTSIDE = prove
 (`!prog ctx d. source_hiAt ctx(LENGTH prog)<=d ==>
   source_nestHoleImg ctx prog d=NONE`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;SOURCE_NEST_HOLE_IMG] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NOT_LT];
    REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;SOURCE_NEST_HOLE_IMG;SOURCE_HI_AT;ADD_CLAUSES;LE_SUC_LT] THEN
    DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[SOURCE_HI_AT;LT_REFL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_HI_AT;LT_IMP_LE]]]);;
let SOURCE_RESTORED_PRODUCT_ARITY = prove
 (`!ctx prog d A B n us arity.
   source_hiAt ctx(LENGTH prog)<=d /\
   getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)B))=EConst n us /\
   LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)B)))=arity ==>
   getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(EForall A(source_abstract1 d 0 B))))=EConst n us /\
   LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(EForall A(source_abstract1 d 0 B)))))=arity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestHoleImg ctx prog d=NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLE_IMG_OUTSIDE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT] THEN
  ASM_MESON_TAC[SOURCE_RESTORED_ABSTRACT_PI_HEAD;SOURCE_RESTORED_ABSTRACT_PI_ARGS]);;
let SOURCE_NEST_POS_PRODUCT_ARITY_STEP = prove
 (`!fuel r env ctx prog d kb e st q A B n us arity.
   source_hiAt ctx(LENGTH prog)<=d /\
   source_call_whnf r env d e=INR(EForall A B) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(EForall A B) /\
   source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q /\
   (!qr. source_nestPos r env ctx fuel prog(SUC d)(SUC kb)(source_inst1(EFVar d A)0 B)st=INR qr ==>
    getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND qr))))=EConst n us /\
    LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND qr)))))=arity) ==>
   getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q))))=EConst n us /\
   LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q)))))=arity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
    `A:kexpr`;`B:kexpr`]SOURCE_NEST_POS_PRODUCT_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[FST;SND] THEN MATCH_MP_TAC SOURCE_RESTORED_PRODUCT_ARITY THEN ASM_MESON_TAC[]);;
let source_restored_product_arity_theorems=[
 "SOURCE_NEST_HOLE_IMG_OUTSIDE",SOURCE_NEST_HOLE_IMG_OUTSIDE;
 "SOURCE_RESTORED_PRODUCT_ARITY",SOURCE_RESTORED_PRODUCT_ARITY;
 "SOURCE_NEST_POS_PRODUCT_ARITY_STEP",SOURCE_NEST_POS_PRODUCT_ARITY_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED PRODUCT ARITY VERIFIED] %s\n%!" name)source_restored_product_arity_theorems;;
