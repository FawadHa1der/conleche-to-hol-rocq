(* The real block pass exposes the actual positivity root run, including
   the normalized records consumed by the concrete constructor model. *)
open Con_leche;;
open Source_eta_names_block;;
let SOURCE_BLOCK_PASS_POSITIVITY_RUN = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?st. source_checkBlockPositivity r(source_flattenEnv(source_passEnv q))(Env_find(source_flattenEnv(source_passEnv q)))
    (source_passShape q)(source_passFormers q)(source_passCtors q)=INR(source_passKinds q,source_passNormals q,st)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PASS_ENV;SOURCE_PASS_SHAPE;SOURCE_PASS_FORMERS;SOURCE_PASS_CTORS;SOURCE_PASS_KINDS;SOURCE_PASS_NORMALS] THEN
  ASM_MESON_TAC[PAIR]);;
let SOURCE_BLOCK_PASS_POSITIVITY_WITNESSES = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx hs outs st.
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestRoot r(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_POSITIVITY_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `st:source_nest_state`) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`Env_find(source_flattenEnv(source_passEnv q))`;
    `source_passShape q`;`source_passFormers q`;`source_passCtors q`;`source_passKinds q`;`source_passNormals q`;`st:source_nest_state`]
    SOURCE_BLOCK_POSITIVITY_RUN) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_ACCEPTED_FORMER_FIRST = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   ?first. source_nthOption cvs 0=SOME first`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS] THEN MESON_TAC[]);;
let SOURCE_ACCEPTED_RAW_REC = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   (source_blockRawRec p1 <=> source_blockRawRec p)`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_RAW_REC;SOURCE_BLOCK_MEMBER_NAMES;SOURCE_BLOCK_SORT_FIELDS]);;
let source_block_pass_positivity_theorems=[
 "SOURCE_BLOCK_PASS_POSITIVITY_RUN",SOURCE_BLOCK_PASS_POSITIVITY_RUN;
 "SOURCE_BLOCK_PASS_POSITIVITY_WITNESSES",SOURCE_BLOCK_PASS_POSITIVITY_WITNESSES;
 "SOURCE_ACCEPTED_FORMER_FIRST",SOURCE_ACCEPTED_FORMER_FIRST;
 "SOURCE_ACCEPTED_RAW_REC",SOURCE_ACCEPTED_RAW_REC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK PASS POSITIVITY VERIFIED] %s\n%!" name)source_block_pass_positivity_theorems;;
