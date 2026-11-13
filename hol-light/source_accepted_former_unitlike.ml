(* Unitlike soundness for the actual temporary former environment, using
   the concrete constructor records and their proved missing-hole property. *)
open Con_leche;;
open Source_former_unit_install;;
let SOURCE_ACCEPTED_FORMERS_UNIT_TYPES = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws cs outs.
   SetTheory S /\ source_unitTypes S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   (!m. m<LENGTH(source_ctxNames ctx) ==>
    cs m=source_ms_ctors(source_blockMemberAt p1 m) /\
    ALL2(source_ctorRecordClosed(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(source_ctxNumParams ctx)
      (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)))(cs m)(outs m)) ==>
   source_unitTypes S(source_acceptedFormerReadings S cval env ctx iws
     (source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)
     (source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))cs outs)cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_nameNodup(MAP cv_name cvs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_FORMERS_UNIT_TYPES THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN MAP_EVERY X_GEN_TAC[`m:num`;`cv:constant_val`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_POSITION];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RECORDED_NAMED_UNITLIKE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`out:kenv`;`cvs:constant_val list`;`hs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_accepted_former_unitlike_theorems=["SOURCE_ACCEPTED_FORMERS_UNIT_TYPES",SOURCE_ACCEPTED_FORMERS_UNIT_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED FORMER UNITLIKE VERIFIED] %s\n%!" name)source_accepted_former_unitlike_theorems;;
