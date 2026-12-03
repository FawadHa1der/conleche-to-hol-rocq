(* The generated outside class retains its actual opener vector and the
   source guard's bound on every parameter, through normal-form filtering. *)
open Con_leche;;
open Source_lambda;;
open Source_class_seed_bounds;;
open Source_class_targets;;
open Source_class_argument_closure;;
open Source_pass_major_openers;;
let SOURCE_CLASSES_NFS_OUTSIDE_BOUNDS = prove
 (`!ms r env p tys tbl out.
   ALL(\m. source_majorMember m=NONE ==>
    ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))ms /\
   source_classesNfs r env p tys tbl ms=INR out ==>
   ALL(\m. source_majorMember m=NONE ==>
    ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;ALL;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_CLASSES_OPENERS = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\m. source_majorOpeners m=params)ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_OPENERS]);;
let SOURCE_GENERATED_OUTSIDE_SEED_BOUNDS = prove
 (`!r env genEnv p params ctors rd ms tys tbl out major.
   source_checkBlockClasses r env p params ctors=INR(rd,ms) /\
   source_classesNfs r genEnv p tys tbl ms=INR out /\ MEM major out /\ source_majorMember major=NONE ==>
   source_majorOpeners major=params /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\m. source_majorOpeners m=params)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_OPENERS THEN
    MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;
      `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_BLOCK_CLASSES_OPENERS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;
      `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. source_majorMember m=NONE ==>
    ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs m))out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_OUTSIDE_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`genEnv:kenv`;
      `tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_BLOCK_CLASSES_OUTSIDE_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`params:kexpr list`;
      `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[ALL_MEM]);;
let source_generated_outside_seed_bounds_theorems=[
 "SOURCE_CLASSES_NFS_OUTSIDE_BOUNDS",SOURCE_CLASSES_NFS_OUTSIDE_BOUNDS;
 "SOURCE_BLOCK_CLASSES_OPENERS",SOURCE_BLOCK_CLASSES_OPENERS;
 "SOURCE_GENERATED_OUTSIDE_SEED_BOUNDS",SOURCE_GENERATED_OUTSIDE_SEED_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED OUTSIDE SEED BOUNDS VERIFIED] %s\n%!" name)source_generated_outside_seed_bounds_theorems;;
