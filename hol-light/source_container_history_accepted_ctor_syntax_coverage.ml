(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Each accepted constructor/root stage appends its actually constructed
   syntax companion and preserves every prior one by the executed lookup
   extension. This theorem does not restrict the block to nonrecursive form. *)
open Con_leche;;
open Source_container_history_services;;
open Source_basis_native;;
open Source_nat_growth;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_recorded_ctor_syntax;;
open Source_stored_ctor_syntax_state;;
open Source_resolution_lookup_growth;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX_COVERAGE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws blocks.
   SetTheory S /\ source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_lfpCtorSyntaxCoverage(source_consBlockCtors(source_bs_nP p1)css out)
    (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_CTOR_SYNTAX_APPEND THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_SYNTAX_COVERAGE_EXTEND THEN EXISTS_TAC `source_flattenEnv base` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM SOURCE_LOOKUP_GROWTH] THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `out:kenv` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH THEN
      MAP_EVERY EXISTS_TAC[`source_core mode`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`source_core mode`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;`source_zip(source_bs_members p1)(cvs:constant_val list)`;
       `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`;`source_bs_nP p1`]SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH) THEN
      ASM_REWRITE_TAC[FST]];
    MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
     `hs:kexpr list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[]]);;
let source_container_history_accepted_ctor_syntax_coverage_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX_COVERAGE",SOURCE_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX_COVERAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED CTOR SYNTAX COVERAGE VERIFIED] %s\n%!" name)source_container_history_accepted_ctor_syntax_coverage_theorems;;
