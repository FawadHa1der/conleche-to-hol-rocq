(* A successful full inference keeps the actual recursive argument checks.
   This is needed by ContLeaf.keyParamsFit: a former parameter prefix over
   an empty index domain can read the point, so its value cannot establish
   parameter fitting. The relation below records actual pure-knot runs. *)
open Con_leche;;
open Source_knot;;
open Source_knot_shapes;;
open Source_infer_full_sound;;
let SOURCE_SPINE_INFERRED = new_definition
 `source_spineInferred mode env d e ty <=>
   ?fuel. source_call_infer(source_pureKnot mode fuel)env d e=INR ty`;;
let SOURCE_SPINE_INFERRED_CONST = prove
 (`!mode env d n us ci ty. Env_find env n=SOME ci /\
   source_spineInferred mode env d(EConst n us)ty ==>
   ty=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_INFERRED] THEN STRIP_TAC THEN
  MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    MP_TAC(SPECL[`source_pureKnot mode k`;`env:kenv`;`d:num`;`n:kname`;`us:klevel list`;`ty:kexpr`]
      SOURCE_INFER_CONST_SUCCESS) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_KNOT_INFER_SLOT] THEN ASM_MESON_TAC[injectivity "option"]]);;
let SOURCE_SPINE_INFERRED_APP = prove
 (`!mode env d f a out. source_spineInferred mode env d(EApp f a)out ==>
   ?fuel tf A B ta.
    source_call_infer(source_pureKnot mode fuel)env d f=INR tf /\
    source_call_whnf(source_pureKnot mode fuel)env d tf=INR(EForall A B) /\
    source_call_infer(source_pureKnot mode fuel)env d a=INR ta /\
    source_defeqArg(source_pureKnot mode fuel)env d a ta A=INR T /\
    out=source_inst1 a 0 B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_INFERRED] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `k:num` THEN MATCH_MP_TAC SOURCE_INFER_APP_SUCCESS THEN
    ASM_REWRITE_TAC[GSYM SOURCE_KNOT_INFER_SLOT]]);;
let SOURCE_SPINE_INFERRED_HEAD = prove
 (`!args mode env d f out. source_spineInferred mode env d(mkAppN f args)out ==>
   ?ty. source_spineInferred mode env d f ty`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[mkAppN] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[mkAppN] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?ty. source_spineInferred mode env d(EApp f h)ty`
   (X_CHOOSE_TAC `ty:kexpr`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`mode:source_mode`;`env:kenv`;`d:num`;`f:kexpr`;`h:kexpr`;`ty:kexpr`]
    SOURCE_SPINE_INFERRED_APP) THEN ASM_REWRITE_TAC[SOURCE_SPINE_INFERRED] THEN MESON_TAC[]);;
let source_inferred_spine_execution_theorems=[
 "SOURCE_SPINE_INFERRED_CONST",SOURCE_SPINE_INFERRED_CONST;
 "SOURCE_SPINE_INFERRED_APP",SOURCE_SPINE_INFERRED_APP;
 "SOURCE_SPINE_INFERRED_HEAD",SOURCE_SPINE_INFERRED_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INFERRED SPINE EXECUTION VERIFIED] %s\n%!" name)source_inferred_spine_execution_theorems;;
