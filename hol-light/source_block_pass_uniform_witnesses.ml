(* Successful positivity retains the executed uniform-parameter guard in
   the same context and root outputs used by the semantic constructor model. *)
open Con_leche;;
open Source_block_pass_positivity;;
let SOURCE_BLOCK_PASS_UNIFORM_WITNESSES = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx hs outs st.
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestUniform ctx(source_passCtors q)=INR T /\
    source_nestRoot r(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_POSITIVITY_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `st:source_nest_state`) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`Env_find(source_flattenEnv(source_passEnv q))`;
    `source_passShape q`;`source_passFormers q`;`source_passCtors q`;`source_passKinds q`;`source_passNormals q`;`st:source_nest_state`]
    SOURCE_BLOCK_POSITIVITY_RUN) THEN ASM_REWRITE_TAC[SOURCE_NEST_UNIFORM_RUN] THEN MESON_TAC[]);;
let source_block_pass_uniform_witnesses_theorems=["SOURCE_BLOCK_PASS_UNIFORM_WITNESSES",SOURCE_BLOCK_PASS_UNIFORM_WITNESSES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK PASS UNIFORM WITNESSES VERIFIED] %s\n%!" name)source_block_pass_uniform_witnesses_theorems;;
