(* Normalizing a major preserves the actual positive outside-container
   query checked before seed generation. *)
open Con_leche;;
open Source_class_seed_positive;;
open Source_class_targets;;
open Source_block_seed_run;;
open Source_lambda;;
let SOURCE_MAJOR_WITH_NFS_POSITIVE_CONTAINER = prove
 (`!env m es. source_classPositiveContainer env(source_majorWithNfs m es) <=>
   source_classPositiveContainer env m`,
  REWRITE_TAC[SOURCE_CLASS_POSITIVE_CONTAINER;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_CLASSES_NFS_POSITIVE_CONTAINERS = prove
 (`!ms r genEnv p tys tbl out env.
   ALL(source_classPositiveContainer env)ms /\ source_classesNfs r genEnv p tys tbl ms=INR out ==>
   ALL(source_classPositiveContainer env)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum";ALL] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL;SOURCE_MAJOR_WITH_NFS_POSITIVE_CONTAINER] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_PASS_GENERATED_POSITIVE_CONTAINERS = prove
 (`!r fe p isRec q genEnv tys ms.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms ==>
   ALL(source_classPositiveContainer(source_flattenEnv(source_passEnv q)))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_NFS_POSITIVE_CONTAINERS THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`genEnv:kenv`;
    `source_passShape q`;`tys:kexpr list`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_POSITIVE_CONTAINERS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_passShape q`;`source_ctxParams ctx`;
    `source_passCtors q`;`source_passReading q`] THEN ASM_REWRITE_TAC[]);;
let source_generated_positive_classes_theorems=[
 "SOURCE_MAJOR_WITH_NFS_POSITIVE_CONTAINER",SOURCE_MAJOR_WITH_NFS_POSITIVE_CONTAINER;
 "SOURCE_CLASSES_NFS_POSITIVE_CONTAINERS",SOURCE_CLASSES_NFS_POSITIVE_CONTAINERS;
 "SOURCE_BLOCK_PASS_GENERATED_POSITIVE_CONTAINERS",SOURCE_BLOCK_PASS_GENERATED_POSITIVE_CONTAINERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED POSITIVE CLASSES VERIFIED] %s\n%!" name)source_generated_positive_classes_theorems;;
