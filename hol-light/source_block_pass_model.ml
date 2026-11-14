(* The actual successful nonrecursive block pass constructs a complete
   checker state for the constructor environment used by recursor generation.
   Every normalized record and context is extracted from the operational run. *)
open Con_leche;;
open Source_ctor_state;;
open Source_block_pass_positivity;;
let SOURCE_NONRECURSIVE_BLOCK_PASS_STATE = prove
 (`!S cval ds pins base p mode q iws.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockPass(source_core mode)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ ~source_blockRawRec p ==>
   ?ctx hs outs st.
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestRoot(source_core mode)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll(source_core mode)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs /\
    source_builtinState S
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`source_core mode`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_POSITIVITY_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `?first. source_nthOption(source_passFormers q)0=SOME first`(X_CHOOSE_TAC `first:constant_val`) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `~source_blockRawRec(source_passShape q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_RAW_REC];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`source_blockRawRec p`;`env:kenv`;`source_passFormers q`;`source_passShape q`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `source_passCtors q`;`source_passSorts q`;`mode:source_mode`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`]SOURCE_NONRECURSIVE_CONSTRUCTORS_STATE) THEN ASM_REWRITE_TAC[]);;
let SOURCE_NONRECURSIVE_BLOCK_PASS_CORE = prove
 (`!S cval ds pins base p mode q iws.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockPass(source_core mode)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ ~source_blockRawRec p ==>
   ?ctx hs outs st.
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestRoot(source_core mode)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    !phi. source_callsSound S
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))phi(source_core mode)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`mode:source_mode`;`q:source_block_pass`;`iws:(kname->num)->num->num`]SOURCE_NONRECURSIVE_BLOCK_PASS_STATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BUILTIN_STATE_CORE]);;
let source_block_pass_model_theorems=[
 "SOURCE_NONRECURSIVE_BLOCK_PASS_STATE",SOURCE_NONRECURSIVE_BLOCK_PASS_STATE;
 "SOURCE_NONRECURSIVE_BLOCK_PASS_CORE",SOURCE_NONRECURSIVE_BLOCK_PASS_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK PASS MODEL VERIFIED] %s\n%!" name)source_block_pass_model_theorems;;
