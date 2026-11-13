(* Concrete nonrecursive former readings from actual positivity-root records.
   The source's successful runs discharge record closure and the unitlike law. *)
open Con_leche;;
open Source_accepted_former_unitlike;;
open Source_accepted_root_records;;
let SOURCE_RECORDED_FORMER_READINGS = new_definition
 `source_recordedFormerReadings S cval env ctx iws p outs cvs=
   source_acceptedFormerReadings S cval env ctx iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))
       (\m. source_ms_ctors(source_blockMemberAt p m))(\m. source_getDefault outs m[]))
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))
       (\m. source_ms_ctors(source_blockMemberAt p m))(\m. source_getDefault outs m[]))cvs`;;
let SOURCE_NONRECURSIVE_FORMERS_UNIT_TYPES = prove
 (`!S cval ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st iws.
   SetTheory S /\ source_unitTypes S cval(source_flattenEnv base) /\
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_unitTypes S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
  MATCH_MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;`r:source_calls`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
    `hs:kexpr list`;`iws:(kname->num)->num->num`;`\m. source_ms_ctors(source_blockMemberAt p1 m)`;
    `\m. source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`]SOURCE_ACCEPTED_FORMERS_UNIT_TYPES) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CTOR_RECORDS_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SPECL[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;
     `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ACCEPTED_NONRECURSIVE_ROOT_RECORDS) THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY]]);;
let SOURCE_NONRECURSIVE_FORMERS_MODEL = prove
 (`!S cval ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st iws.
   SetTheory S /\ GradedEnvModel S(source_flattenEnv base)cval /\ source_unitTypes S cval(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi r) /\
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   GradedEnvModel S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs) /\
   GradedTransfer S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out /\
   source_unitTypes S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedEnvModel S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs) /\
    GradedTransfer S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_ACCEPTED_FORMER_MODEL THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NONRECURSIVE_FORMERS_UNIT_TYPES THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;
      `hs:kexpr list`;`cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[]]);;
let source_nonrecursive_former_install_theorems=[
 "SOURCE_NONRECURSIVE_FORMERS_UNIT_TYPES",SOURCE_NONRECURSIVE_FORMERS_UNIT_TYPES;
 "SOURCE_NONRECURSIVE_FORMERS_MODEL",SOURCE_NONRECURSIVE_FORMERS_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE FORMER INSTALL VERIFIED] %s\n%!" name)source_nonrecursive_former_install_theorems;;
