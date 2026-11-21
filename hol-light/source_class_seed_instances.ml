(* Every outside generated class has an actual checked seed instance.
   The seed loop performs this universe check even on a cache hit. *)
open Con_leche;;
open Source_class_targets;;
open Source_block_seed_run;;
let SOURCE_NEST_SEEDS_INSTANCES = prove
 (`!seeds r env ctx st out. source_nestSeeds r env ctx seeds st=INR out ==>
   ALL(\seed. ?q:num#kexpr. source_nestInstType ctx(source_hiAt ctx 0)(FST seed)=INR q)seeds`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_SEEDS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `iq:num#kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `res:source_nest_kind#source_nest_state` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[ALL] THEN CONJ_TAC THENL
   [EXISTS_TAC `iq:num#kexpr` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`SND(res:source_nest_kind#source_nest_state)`;`out:source_nest_state`] THEN
    ASM_REWRITE_TAC[]]);;
let SOURCE_CLASSES_NFS_SEEDS = prove
 (`!ms r env p tys tbl out ctx holes.
   source_classesNfs r env p tys tbl ms=INR out ==>
   source_classSeeds ctx holes out=source_classSeeds ctx holes ms`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASSES_NFS;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "tail") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:source_nest_ctor_nf list`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `rest:source_target_major list` STRIP_ASSUME_TAC))) THEN
  USE_THEN "tail" (fun th -> ASSUME_TAC(REWRITE_RULE[SOURCE_CLASS_SEEDS]
   (MATCH_MP (SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;
    `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`rest:source_target_major list`;
    `ctx:source_nest_ctx`;`holes:kexpr list`] th)
    (ASSUME `source_classesNfs r env p tys tbl t=INR rest`)))) THEN
  UNDISCH_TAC `CONS(source_majorWithNfs h es)rest=out` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_SEEDS;SOURCE_FILTER_MAP;SOURCE_MAJOR_WITH_NFS_FIELDS]);;
let SOURCE_OUTSIDE_MAJOR_SEED_MEMBER = prove
 (`!ctx holes ms major. MEM major ms /\ source_majorMember major=NONE ==>
   MEM(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)
     (source_majorArgs major)(source_majorNumParams major))(source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CLASS_SEEDS;SOURCE_FILTER_MAP_MEMBER] THEN
  EXISTS_TAC `major:source_target_major` THEN ASM_REWRITE_TAC[]);;
let SOURCE_CLASSES_NFS_MEMBERS = prove
 (`!ms r env p tys tbl out.
   source_classesNfs r env p tys tbl ms=INR out ==>
   MAP source_majorMember out=MAP source_majorMember ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_MAJOR_WITH_NFS_FIELDS] THEN ASM_MESON_TAC[]);;
let source_class_seed_instances_theorems=[
 "SOURCE_NEST_SEEDS_INSTANCES",SOURCE_NEST_SEEDS_INSTANCES;
 "SOURCE_CLASSES_NFS_SEEDS",SOURCE_CLASSES_NFS_SEEDS;
 "SOURCE_OUTSIDE_MAJOR_SEED_MEMBER",SOURCE_OUTSIDE_MAJOR_SEED_MEMBER;
 "SOURCE_CLASSES_NFS_MEMBERS",SOURCE_CLASSES_NFS_MEMBERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS SEED INSTANCES VERIFIED] %s\n%!" name)source_class_seed_instances_theorems;;
