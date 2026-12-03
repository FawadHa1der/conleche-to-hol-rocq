(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_accepted_context;;
open Source_accepted_root_records;;
open Source_anyfuel_container_history_checked_ctor_syntax;;
open Source_anyfuel_container_history_recorded_lfp_ctor_domains;;
open Source_anyfuel_prefix;;
open Source_block_formers;;
open Source_block_metadata;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_canonical_context;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_checked_ctor_syntax;;
open Source_container_history_recorded_ctor_syntax;;
open Source_container_history_recorded_lfp_ctor_domains;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_checked_signatures;;
open Source_ctor_entry_records;;
open Source_ctor_installed_values;;
open Source_ctor_installer_fresh;;
open Source_ctor_model_fold;;
open Source_nest_root;;
open Source_recorded_lfp_data;;
open Source_recorded_lfp_signature;;
open Source_stored_ctor_syntax;;
open Source_stored_lfp_data;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_lfpCtorSyntax(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)
    (source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1) /\ source_allCtors p1=source_allCtors p /\
    source_ctxNumParams ctx=source_bs_nP p1 /\ source_ctxNames ctx=source_memberNames p1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];
      ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS];
      ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT;SOURCE_BLOCK_INDS_PARAMETER_COUNT];
      ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs))=
    source_ctxNumParams ctx` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECORDED_LFP_PARAMETER_COUNT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_SYNTAX;SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER;SOURCE_RECORDED_LFP_RAW] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`iws:(kname->num)->num->num`;`m:num`;`j:num`;`fs:kexpr list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_LFP_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `MEM(cv,nf)(source_allCtors p1)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_BLOCK_ALL_CTORS;SOURCE_FLAT_MEMBER] THEN
    EXISTS_TAC `source_ms_ctors(source_blockMemberAt p1 m)` THEN CONJ_TAC THENL
     [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `source_blockMemberAt p1 m` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `m<LENGTH(source_bs_members p1)` ASSUME_TAC THENL
       [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];
        ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT] THEN ASM_MESON_TAC[MEM_EL]];
      ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestUniformOk ctx cv` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nestUniform ctx css=INR T` THEN
    REWRITE_TAC[SOURCE_NEST_UNIFORM_RUN;GSYM SOURCE_FLAT_ALL;GSYM ALL_MEM] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_BLOCK_ALL_CTORS] THEN ASM_MESON_TAC[FST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCtorRawSyntax cv /\
    (!crest. source_nestRootCanon ctx cv=SOME crest ==> source_constsResolve(source_flattenEnv base)crest)`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_CTOR_CANONICAL_SUPPORT THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
     `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;
     `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`nf:num`;
     `source_ms_ctors(source_blockMemberAt p1 m)`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `source_blockMemberAt p1 m` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `m<LENGTH(source_bs_members p1)` ASSUME_TAC THENL
       [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];
        ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT] THEN ASM_MESON_TAC[MEM_EL]];
      ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_CTORNAMES;SOURCE_NTH_OPTION_MAP] THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP;FST];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;GSYM SOURCE_BLOCK_ALL_CTORS] THEN
    MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_LFP_CTOR_UNIFORM;SOURCE_RECORDED_LFP_RAW;SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER] THEN
      X_GEN_TAC `canon:kexpr` THEN DISCH_TAC THEN
      UNDISCH_TAC `source_nestUniformOk ctx cv` THEN
      ASM_REWRITE_TAC[SOURCE_NEST_UNIFORM_OK;SOURCE_NEST_ROOT_CANON] THEN MESON_TAC[];
      ASM_REWRITE_TAC[SOURCE_LFP_CTOR_CANONICAL_SUPPORT;SOURCE_RECORDED_LFP_RAW;SOURCE_CONTAINER_HISTORY_RECORDED_LFP_HEADER] THEN
      ASM_MESON_TAC[SOURCE_NEST_ROOT_CANON]]]);;
let source_anyfuel_container_history_recorded_ctor_syntax_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_SYNTAX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recorded_ctor_syntax_theorems;;
