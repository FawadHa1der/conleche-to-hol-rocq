(* The source duplicate-name guard and exact checked constructor rows
   supply the own-class identity fact used by generated rule selection. *)
open Con_leche;;
open Source_class_key_functional;;
open Source_block_seed_run;;
let SOURCE_KEY_FUNCTIONAL_ROWS = prove
 (`!key:A->kname. !xss. source_keyFunctional key(source_flat xss) ==>
   ALL(source_keyFunctional key)xss`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM;SOURCE_KEY_FUNCTIONAL] THEN
  MESON_TAC[SOURCE_FLAT_MEMBER]);;
let SOURCE_ACCEPTED_CTOR_ROWS_KEY_FUNCTIONAL = prove
 (`!r env p isRec out cvs p1 cr css sorts.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) ==>
   ALL(source_keyFunctional(\ca. cv_name(FST ca)))css`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_allCtors p1=source_allCtors p /\ css=MAP source_ms_ctors(source_bs_members p1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS;SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KEY_FUNCTIONAL_ROWS THEN
  REWRITE_TAC[GSYM SOURCE_BLOCK_ALL_CTORS] THEN MATCH_MP_TAC SOURCE_KEY_FUNCTIONAL_NODUP THEN ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_PASS_CTOR_KEY_FUNCTIONAL = prove
 (`!r fe p isRec q. source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   ALL(source_keyFunctional(\ca. cv_name(FST ca)))(source_passCtors q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_ROWS_KEY_FUNCTIONAL THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;
    `source_passFormers q`;`source_passShape q`;`r:source_calls`;`source_passSorts q`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_PASS_CLASSES_KEY_FUNCTIONAL = prove
 (`!r fe p isRec q. source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   ALL(\m. source_keyFunctional(\ca. cv_name(FST ca))(source_majorCtors m))(source_passClasses q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_keyFunctional(\ca. cv_name(FST ca)))(source_passCtors q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_KEY_FUNCTIONAL];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_CTOR_KEY_FUNCTIONAL THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_passShape q`;
    `source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_PASS_GENERATED_CTORS_KEY_FUNCTIONAL = prove
 (`!r fe p isRec q env2 ms out.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)(source_passClasses q)=INR ms /\
   source_classesCtors r env2(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)ms 0 ms=INR out ==>
   ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASSES_CTORS_KEY_FUNCTIONAL THEN
  MAP_EVERY EXISTS_TAC[`ms:source_target_major list`;`r:source_calls`;`env2:kenv`;`source_passShape q`;
    `MAP cv_type(source_passFormers q)`;`source_passReading q`;`ms:source_target_major list`;`0`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLASSES_NFS_CTOR_KEY_FUNCTIONAL THEN
  MAP_EVERY EXISTS_TAC[`source_passClasses q`;`r:source_calls`;`env2:kenv`;`source_passShape q`;
    `MAP cv_type(source_passFormers q)`;`source_passTable q`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_PASS_CLASSES_KEY_FUNCTIONAL]);;
let source_accepted_ctor_identity_theorems=[
 "SOURCE_KEY_FUNCTIONAL_ROWS",SOURCE_KEY_FUNCTIONAL_ROWS;
 "SOURCE_ACCEPTED_CTOR_ROWS_KEY_FUNCTIONAL",SOURCE_ACCEPTED_CTOR_ROWS_KEY_FUNCTIONAL;
 "SOURCE_BLOCK_PASS_CTOR_KEY_FUNCTIONAL",SOURCE_BLOCK_PASS_CTOR_KEY_FUNCTIONAL;
 "SOURCE_BLOCK_PASS_CLASSES_KEY_FUNCTIONAL",SOURCE_BLOCK_PASS_CLASSES_KEY_FUNCTIONAL;
 "SOURCE_PASS_GENERATED_CTORS_KEY_FUNCTIONAL",SOURCE_PASS_GENERATED_CTORS_KEY_FUNCTIONAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED CTOR IDENTITY VERIFIED] %s\n%!" name)source_accepted_ctor_identity_theorems;;
