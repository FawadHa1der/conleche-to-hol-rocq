(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_canonical_return_head;;
open Source_core_named_arity;;
open Source_fueled_resolution;;
open Source_infer_full_sound;;
open Source_knot;;
open Source_lambda;;
open Source_target_major;;

let SOURCE_ANYFUEL_CORE_NAMED_HEAD_ARITY = prove
 (`!mode anyFuel env d e ty n us.
   source_call_infer(source_pureKnot mode anyFuel)env d e=INR ty /\ getAppFn e=EConst n us ==>
   ?ci. Env_find env n=SOME ci /\ LENGTH us=LENGTH(cv_lparams(toConstantVal ci))`,
  MESON_TAC[SOURCE_KNOT_NAMED_HEAD_ARITY;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;

let SOURCE_ANYFUEL_CORE_OUTSIDE_PIN_ARITY = prove
 (`!mode anyFuel env d major out cv caps.
   source_majorMember major=NONE /\ source_targetMajorPins(source_pureKnot mode anyFuel)env d major=INR out /\
   Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) ==>
   LENGTH(source_majorLevels major)=LENGTH(cv_lparams cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetMajorPins(source_pureKnot mode anyFuel)env d major=INR out` THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_MAJOR_PINS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?ci. Env_find env(source_majorInd major)=SOME ci /\
    LENGTH(source_majorLevels major)=LENGTH(cv_lparams(toConstantVal ci))`
    (X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CORE_NAMED_HEAD_ARITY THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`d:num`;
      `mkAppN(EConst(source_majorInd major)(source_majorLevels major))(source_majorArgs major)`;
      `x':kexpr`] THEN ASM_REWRITE_TAC[SOURCE_MKAPPN_HEAD;getAppFn];ALL_TAC] THEN
  SUBGOAL_THEN `ci=CIIndAll cv caps` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_REWRITE_TAC[toConstantVal]]);;
let source_anyfuel_core_named_arity_theorems=[
 "SOURCE_ANYFUEL_CORE_NAMED_HEAD_ARITY",SOURCE_ANYFUEL_CORE_NAMED_HEAD_ARITY;
 "SOURCE_ANYFUEL_CORE_OUTSIDE_PIN_ARITY",SOURCE_ANYFUEL_CORE_OUTSIDE_PIN_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_core_named_arity_theorems;;
