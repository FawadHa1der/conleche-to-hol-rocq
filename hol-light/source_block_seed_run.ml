(* The exact class-seed pass is exposed together with its initial root
   positivity state and final retained constructor table. *)
open Con_leche;;
open Source_block_pass_positivity;;
let SOURCE_BLOCK_PASS_SEED_WITNESSES = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx holes before after.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
      (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    source_checkBlockClasses r(source_flattenEnv(source_passEnv q))(source_passShape q)
      (source_ctxParams ctx)(source_passCtors q)=INR(source_passReading q,source_passClasses q) /\
    source_checkBlockPositivity r(source_flattenEnv(source_passEnv q))
      (Env_find(source_flattenEnv(source_passEnv q)))(source_passShape q)(source_passFormers q)
      (source_passCtors q)=INR(source_passKinds q,source_passNormals q,before) /\
    source_nestSeeds r(source_flattenEnv(source_passEnv q))ctx
      (source_classSeeds ctx holes(source_passClasses q))before=INR after /\
    source_passTable q=source_stateCtorNfs after /\ source_passParams q=source_ctxParams ctx`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PASS_ENV;SOURCE_PASS_SHAPE;SOURCE_PASS_FORMERS;SOURCE_PASS_CTORS;
    SOURCE_PASS_READING;SOURCE_PASS_CLASSES;SOURCE_PASS_KINDS;SOURCE_PASS_NORMALS;SOURCE_PASS_TABLE;SOURCE_PASS_PARAMS] THEN
  MAP_EVERY EXISTS_TAC[`FST(x'':source_nest_ctx#kexpr list)`;`SND(x'':source_nest_ctx#kexpr list)`;
    `SND(SND(x'''':((source_nest_kind list)list)list#(kexpr list)list#source_nest_state))`;
    `x''''':source_nest_state`] THEN ASM_REWRITE_TAC[PAIR]);;
let source_block_seed_run_theorems=[
 "SOURCE_BLOCK_PASS_SEED_WITNESSES",SOURCE_BLOCK_PASS_SEED_WITNESSES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK SEED RUN VERIFIED] %s\n%!" name)source_block_seed_run_theorems;;
