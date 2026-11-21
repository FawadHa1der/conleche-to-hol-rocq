(* The executed class loop retains its checked former application pins
   through the normalization-table attachment stage. *)
open Con_leche;;
open Source_major_ctor_source;;
let SOURCE_MAJOR_PIN_RUN = new_definition
 `source_majorPinRun r env d major <=> ?out. source_targetMajorPins r env d major=INR out`;;
let SOURCE_CLASS_MAJORS_PIN_RUN = prove
 (`!keys r env p ctors params ms. source_classMajors r env p ctors params keys=INR ms ==>
   ALL(source_majorPinRun r env(source_bs_nP p))ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_MAJOR_PIN_RUN]);;
let SOURCE_BLOCK_CLASSES_PIN_RUN = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(source_majorPinRun r env(source_bs_nP p))ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_PIN_RUN]);;
let SOURCE_MAJOR_WITH_NFS_PIN_RUN = prove
 (`!r env d major es. source_majorPinRun r env d(source_majorWithNfs major es) <=> source_majorPinRun r env d major`,
  REWRITE_TAC[SOURCE_MAJOR_PIN_RUN;SOURCE_TARGET_MAJOR_PINS;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_PIN_RUN = prove
 (`!ms r genEnv p tys tbl out env.
   ALL(source_majorPinRun r env(source_bs_nP p))ms /\ source_classesNfs r genEnv p tys tbl ms=INR out ==>
   ALL(source_majorPinRun r env(source_bs_nP p))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_PIN_RUN] THEN ASM_MESON_TAC[]);;
let SOURCE_PASS_CLASSES_PIN_RUN = prove
 (`!r fe p isRec q genEnv tys ms.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms ==>
   ALL(source_majorPinRun r(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q)))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_NFS_PIN_RUN THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`genEnv:kenv`;`tys:kexpr list`;`source_passTable q`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_PIN_RUN THEN
  MAP_EVERY EXISTS_TAC[`source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN ASM_REWRITE_TAC[]);;
let source_major_pin_run_theorems=[
 "SOURCE_CLASS_MAJORS_PIN_RUN",SOURCE_CLASS_MAJORS_PIN_RUN;
 "SOURCE_BLOCK_CLASSES_PIN_RUN",SOURCE_BLOCK_CLASSES_PIN_RUN;
 "SOURCE_MAJOR_WITH_NFS_PIN_RUN",SOURCE_MAJOR_WITH_NFS_PIN_RUN;
 "SOURCE_CLASSES_NFS_PIN_RUN",SOURCE_CLASSES_NFS_PIN_RUN;
 "SOURCE_PASS_CLASSES_PIN_RUN",SOURCE_PASS_CLASSES_PIN_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR PIN RUN VERIFIED] %s\n%!" name)source_major_pin_run_theorems;;
