(* Accepted class reading indexes only actual motive classes. The class
   generator preserves this length, so decoded recursor tags select a
   real generated major rather than its total-function default. *)
open Con_leche;;
open Source_motive_count;;
open Source_slot_order;;
open Source_generated_ih;;
open Source_generated_call_data;;
open Source_block_seed_run;;
let SOURCE_HEAD_MOTIVE_CLASS_BOUND = prove
 (`!e np motPos c.
   (match getAppFn e with EFVar p ty -> source_classOfMotiveVar np motPos p | _ -> NONE)=SOME c ==>
   c<LENGTH motPos`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option"] THEN MESON_TAC[SOURCE_CLASS_OF_MOTIVE_BOUND]);;
let SOURCE_CLASS_READ_CLASS_BOUNDS = prove
 (`!np nPc recs rd. source_classRead np nPc recs=SOME rd ==>
   ALL(\c. c<LENGTH(source_classes rd))(source_readClasses rd)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ;SOURCE_OPTION_BIND_SOME;LET_DEF;LET_END_DEF;injectivity "option"] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_READ_CLASSES;SOURCE_CLASSES;SOURCE_READ_SLOTS] THEN
  (fun ((asl,w)as goal)->
   let pick th=let a,b=dest_eq(concl th) in let f,args=strip_comb a in
    if fst(dest_const f)="source_optionMapM" then args else failwith "class map" in
   let args=pick(List.find(fun th->can pick th)(List.map snd asl)) in
   let _,ga=strip_comb w in
   MATCH_MP_TAC(ISPECL[List.nth args 1;hd args;List.nth ga 1;hd ga]SOURCE_OPTION_MAPM_ALL)goal) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_OPTION_BIND_SOME] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->MP_TAC(MATCH_MP SOURCE_HEAD_MOTIVE_CLASS_BOUND th)) THEN
  REWRITE_TAC[SOURCE_MOTIVE_POSITIONS_COUNT;SOURCE_CLASSES;SOURCE_READ_SLOTS]);;
let SOURCE_PASS_GENERATED_CLASS_BOUNDS = prove
 (`!r fe p isRec q env tys g.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) ==>
   ALL(\c. c<LENGTH(source_genClasses g))(source_readClasses(source_passReading q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_genClasses g)=LENGTH(source_classes(source_passReading q))` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASSES_NFS_LENGTH;SOURCE_CHECK_BLOCK_CLASSES_LENGTH];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLASS_READ_CLASS_BOUNDS THEN
  MAP_EVERY EXISTS_TAC[`source_bs_nP(source_passShape q)`;
    `source_classNPcOf(source_passShape q)(source_flattenEnv(source_passEnv q))`;`source_bs_recs(source_passShape q)`] THEN
  ASM_MESON_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN]);;
let SOURCE_PASS_CALL_CLASS_BOUND = prove
 (`!r fe p isRec q env tys g k.
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   k<LENGTH(source_readClasses(source_passReading q)) ==>
   source_callClass(source_passReading q)k<LENGTH(source_genClasses g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`g:source_class_gen`]SOURCE_PASS_GENERATED_CLASS_BOUNDS) THEN
  ASM_REWRITE_TAC[SOURCE_CALL_CLASS;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL]);;
let source_generated_class_bounds_theorems=[
 "SOURCE_HEAD_MOTIVE_CLASS_BOUND",SOURCE_HEAD_MOTIVE_CLASS_BOUND;
 "SOURCE_CLASS_READ_CLASS_BOUNDS",SOURCE_CLASS_READ_CLASS_BOUNDS;
 "SOURCE_PASS_GENERATED_CLASS_BOUNDS",SOURCE_PASS_GENERATED_CLASS_BOUNDS;
 "SOURCE_PASS_CALL_CLASS_BOUND",SOURCE_PASS_CALL_CLASS_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CLASS BOUNDS VERIFIED] %s\n%!" name)source_generated_class_bounds_theorems;;
