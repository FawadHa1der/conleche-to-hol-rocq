(* Full inference over a literal Pi telescope records the argument's own
   inference and equality checks, at their actual smaller knot budgets. *)
open Con_leche;;
open Source_inferred_spine_execution;;
open Source_nest_syntax;;
let SOURCE_INFERRED_SPINE_CERT = new_recursive_definition list_RECURSION
 `(!mode env d ty. source_inferredSpineCert [] mode env d ty <=> T) /\
  (!a args mode env d ty. source_inferredSpineCert(CONS a args)mode env d ty <=>
   ?A B fuel ta. ty=EForall A B /\
    source_call_infer(source_pureKnot mode fuel)env d a=INR ta /\
    source_defeqArg(source_pureKnot mode fuel)env d a ta A=INR T /\
    source_inferredSpineCert args mode env d(source_inst1 a 0 B))`;;
let SOURCE_SPINE_INFERRED_PI_APP = prove
 (`!mode env d f a A B out.
   (!ty. source_spineInferred mode env d f ty ==> ty=EForall A B) /\
   source_spineInferred mode env d(EApp f a)out ==>
   out=source_inst1 a 0 B /\
   ?fuel ta. source_call_infer(source_pureKnot mode fuel)env d a=INR ta /\
    source_defeqArg(source_pureKnot mode fuel)env d a ta A=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`env:kenv`;`d:num`;`f:kexpr`;`a:kexpr`;`out:kexpr`]
    SOURCE_SPINE_INFERRED_APP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num`(X_CHOOSE_THEN `tf:kexpr`(X_CHOOSE_THEN `A':kexpr`
    (X_CHOOSE_THEN `B':kexpr`(X_CHOOSE_THEN `ta:kexpr` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `tf=EForall A B` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_INFERRED];ALL_TAC] THEN
  SUBGOAL_THEN `A':kexpr=A /\ B':kexpr=B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE;injectivity "kexpr"];ASM_MESON_TAC[]]);;
let SOURCE_INFERRED_SPINE_CERTIFICATE = prove
 (`!args mode env d f ty tail.
   (!out. source_spineInferred mode env d f out ==> out=ty) /\
   source_instPisWith args ty=SOME tail /\
   (?out. source_spineInferred mode env d(mkAppN f args)out) ==>
   source_inferredSpineCert args mode env d ty`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INFERRED_SPINE_CERT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option"] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?out. source_spineInferred mode env d(EApp f h)out`
   (X_CHOOSE_TAC `mid:kexpr`) THENL
   [MP_TAC(SPECL[`t:kexpr list`;`mode:source_mode`;`env:kenv`;`d:num`;`EApp f h`;`out:kexpr`]
     SOURCE_SPINE_INFERRED_HEAD) THEN ASM_REWRITE_TAC[GSYM mkAppN];ALL_TAC] THEN
  SUBGOAL_THEN `mid=source_inst1 h 0 a1 /\
    ?fuel ta. source_call_infer(source_pureKnot mode fuel)env d h=INR ta /\
     source_defeqArg(source_pureKnot mode fuel)env d h ta a0=INR T`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `fuel:num`(X_CHOOSE_THEN `ta:kexpr` STRIP_ASSUME_TAC))) THENL
   [MATCH_MP_TAC SOURCE_SPINE_INFERRED_PI_APP THEN EXISTS_TAC `f:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INFERRED_SPINE_CERT] THEN
  MAP_EVERY EXISTS_TAC[`a0:kexpr`;`a1:kexpr`;`fuel:num`;`ta:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`EApp f h`;`tail:kexpr`] THEN
  ASM_REWRITE_TAC[GSYM mkAppN] THEN
  ASM_MESON_TAC[SOURCE_SPINE_INFERRED_PI_APP]);;
let SOURCE_NAMED_INFERRED_SPINE_CERTIFICATE = prove
 (`!mode env d n us ci args ty tail.
   Env_find env n=SOME ci /\
   source_instPisWith args(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=SOME tail /\
   source_spineInferred mode env d(mkAppN(EConst n us)args)ty ==>
   source_inferredSpineCert args mode env d
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFERRED_SPINE_CERTIFICATE THEN
  MAP_EVERY EXISTS_TAC[`EConst n us`;`tail:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_SPINE_INFERRED_CONST]);;
let source_inferred_spine_certificate_theorems=[
 "SOURCE_SPINE_INFERRED_PI_APP",SOURCE_SPINE_INFERRED_PI_APP;
 "SOURCE_INFERRED_SPINE_CERTIFICATE",SOURCE_INFERRED_SPINE_CERTIFICATE;
 "SOURCE_NAMED_INFERRED_SPINE_CERTIFICATE",SOURCE_NAMED_INFERRED_SPINE_CERTIFICATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INFERRED SPINE CERTIFICATE VERIFIED] %s\n%!" name)source_inferred_spine_certificate_theorems;;
