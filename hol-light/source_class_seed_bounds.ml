(* Outside-class parameters are bounded by the actual target guard.
   The seed restoration pass can therefore replace all their free variables. *)
open Con_leche;;
open Source_class_argument_closure;;
let SOURCE_TARGET_OUTSIDE_ARGS_BOUNDED = prove
 (`!env p ctors pfvs fvs ty m. source_targetMajorOf env p ctors pfvs fvs ty=INR m /\ source_majorMember m=NONE ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g -> let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_MAJORMEMBER;distinctness "option"]) THEN
  ASM_REWRITE_TAC[SOURCE_MAJORARGS] THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_MAJORS_OUTSIDE_BOUNDS = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(\m. source_majorMember m=NONE ==>
     ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_OUTSIDE_ARGS_BOUNDED]);;
let SOURCE_BLOCK_CLASSES_OUTSIDE_BOUNDS = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m. source_majorMember m=NONE ==>
     ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_OUTSIDE_BOUNDS]);;
let source_class_seed_bounds_theorems=[
 "SOURCE_TARGET_OUTSIDE_ARGS_BOUNDED",SOURCE_TARGET_OUTSIDE_ARGS_BOUNDED;
 "SOURCE_CLASS_MAJORS_OUTSIDE_BOUNDS",SOURCE_CLASS_MAJORS_OUTSIDE_BOUNDS;
 "SOURCE_BLOCK_CLASSES_OUTSIDE_BOUNDS",SOURCE_BLOCK_CLASSES_OUTSIDE_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS SEED BOUNDS VERIFIED] %s\n%!" name)source_class_seed_bounds_theorems;;
