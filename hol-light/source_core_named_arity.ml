(* Successful concrete inference checks the universe-vector length at
   the actual constant head of an application. This is an operational
   fuel induction and needs no semantic model premise. *)
open Con_leche;;
open Source_knot;;
open Source_infer_full_sound;;
open Source_canonical_return_head;;
open Source_target_major;;
let SOURCE_KNOT_NAMED_HEAD_ARITY = prove
 (`!fuel mode env d e ty n us.
   source_call_infer(source_pureKnot mode fuel)env d e=INR ty /\ getAppFn e=EConst n us ==>
   ?ci. Env_find env n=SOME ci /\ LENGTH us=LENGTH(cv_lparams(toConstantVal ci))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KNOT_INFER_SLOT] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[getAppFn;distinctness "kexpr";injectivity "kexpr"] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_INFER_CONST_SUCCESS;SOURCE_INFER_APP_SUCCESS]);;
let SOURCE_CORE_NAMED_HEAD_ARITY = prove
 (`!mode env d e ty n us.
   source_call_infer(source_core mode)env d e=INR ty /\ getAppFn e=EConst n us ==>
   ?ci. Env_find env n=SOME ci /\ LENGTH us=LENGTH(cv_lparams(toConstantVal ci))`,
  REWRITE_TAC[SOURCE_CORE] THEN MESON_TAC[SOURCE_KNOT_NAMED_HEAD_ARITY]);;
let SOURCE_CORE_OUTSIDE_PIN_ARITY = prove
 (`!mode env d major out cv caps.
   source_majorMember major=NONE /\ source_targetMajorPins(source_core mode)env d major=INR out /\
   Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) ==>
   LENGTH(source_majorLevels major)=LENGTH(cv_lparams cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetMajorPins(source_core mode)env d major=INR out` THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_MAJOR_PINS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?ci. Env_find env(source_majorInd major)=SOME ci /\
    LENGTH(source_majorLevels major)=LENGTH(cv_lparams(toConstantVal ci))`
    (X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_CORE_NAMED_HEAD_ARITY THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`d:num`;
      `mkAppN(EConst(source_majorInd major)(source_majorLevels major))(source_majorArgs major)`;
      `x':kexpr`] THEN ASM_REWRITE_TAC[SOURCE_MKAPPN_HEAD;getAppFn];ALL_TAC] THEN
  SUBGOAL_THEN `ci=CIIndAll cv caps` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_REWRITE_TAC[toConstantVal]]);;
let source_core_named_arity_theorems=[
 "SOURCE_KNOT_NAMED_HEAD_ARITY",SOURCE_KNOT_NAMED_HEAD_ARITY;
 "SOURCE_CORE_NAMED_HEAD_ARITY",SOURCE_CORE_NAMED_HEAD_ARITY;
 "SOURCE_CORE_OUTSIDE_PIN_ARITY",SOURCE_CORE_OUTSIDE_PIN_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CORE NAMED ARITY VERIFIED] %s\n%!" name)source_core_named_arity_theorems;;
