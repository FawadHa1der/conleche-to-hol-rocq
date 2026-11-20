(* The actual hole branch restores its saved parameters, so the complete
   named application has the exact former arity enforced by the checker. *)
open Con_leche;;
open Source_hole_image_lookup;;
open Source_recursive_hole_run;;
open Source_canonical_return_head;;
let SOURCE_REPLACE_FVARS_MKAPPN = prove
 (`!args f e. source_replaceFVars f(mkAppN e args)=
   mkAppN(source_replaceFVars f e)(MAP(source_replaceFVars f)args)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;MAP;SOURCE_REPLACE_FVARS]);;
let SOURCE_RESTORED_HOLE_ARITY = prove
 (`!ctx prog e i ty h.
   source_nestHoleAt ctx prog i=SOME h /\ getAppFn e=EFVar i ty /\
   LENGTH(getAppArgs e)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
   getAppFn(source_replaceFVars(source_nestHoleImg ctx prog)e)=
     EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)) /\
   LENGTH(getAppArgs(source_replaceFVars(source_nestHoleImg ctx prog)e))=source_nestArity ctx(source_keyName(source_holeKey h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`;`i:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_IMAGE_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `saved:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_replaceFVars(source_nestHoleImg ctx prog)e=
    mkAppN(EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)))
      (APPEND saved(MAP(source_replaceFVars(source_nestHoleImg ctx prog))(getAppArgs e)))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;MKAPPN_APPEND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_MKAPPN_HEAD;SOURCE_MKAPPN_ARGS;getAppFn;getAppArgs;APPEND;LENGTH_APPEND;LENGTH_MAP] THEN
  ASM_MESON_TAC[ADD_SYM]);;
let SOURCE_NEST_POS_RESTORED_HOLE_ARITY = prove
 (`!fuel r env ctx prog dep kb e st q w i ty.
   source_call_whnf r env dep e=INR w /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
   getAppFn w=EFVar i ty /\ source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==>
   ?h. source_nestHoleAt ctx prog i=SOME h /\
    getAppFn(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q)))=
      EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)) /\
    LENGTH(getAppArgs(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q))))=
      source_nestArity ctx(source_keyName(source_holeKey h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
    `w:kexpr`;`i:num`;`ty:kexpr`]SOURCE_NEST_POS_HOLE_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `h:source_nest_hole` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RESTORED_HOLE_ARITY THEN MAP_EVERY EXISTS_TAC[`i:num`;`ty:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_hole_restored_arity_theorems=[
 "SOURCE_REPLACE_FVARS_MKAPPN",SOURCE_REPLACE_FVARS_MKAPPN;
 "SOURCE_RESTORED_HOLE_ARITY",SOURCE_RESTORED_HOLE_ARITY;
 "SOURCE_NEST_POS_RESTORED_HOLE_ARITY",SOURCE_NEST_POS_RESTORED_HOLE_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HOLE RESTORED ARITY VERIFIED] %s\n%!" name)source_hole_restored_arity_theorems;;
