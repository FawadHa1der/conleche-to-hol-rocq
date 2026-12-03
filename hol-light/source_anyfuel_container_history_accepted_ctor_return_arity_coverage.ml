(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_accepted_ctor_return_arities;;
open Source_anyfuel_prefix;;
open Source_basis_native;;
open Source_block_shape;;
open Source_container_history_accepted_ctor_return_arities;;
open Source_container_history_accepted_ctor_return_arity_coverage;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_model_fold;;
open Source_nat_growth;;
open Source_resolution_lookup_growth;;
open Source_stored_ctor_return_arities;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_RETURN_ARITY_COVERAGE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws blocks.
   source_lfpCtorReturnArityCoverage(source_flattenEnv base)blocks /\
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p1 /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_lfpCtorReturnArityCoverage(source_consBlockCtors(source_bs_nP p1)css out)
    (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_APPEND THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_ARITY_COVERAGE_EXTEND THEN EXISTS_TAC `source_flattenEnv base` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM SOURCE_LOOKUP_GROWTH] THEN
    MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `out:kenv` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH];
      MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
        `source_zip(source_bs_members p1)(cvs:constant_val list)`;
        `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`;`source_bs_nP p1`]
        SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH) THEN ASM_REWRITE_TAC[FST]];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
      `base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
      `sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
      `st:source_nest_state`;`iws:(kname->num)->num->num`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_RETURN_ARITIES) THEN
    ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_accepted_ctor_return_arity_coverage_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_RETURN_ARITY_COVERAGE",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_LFP_CTOR_RETURN_ARITY_COVERAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_ctor_return_arity_coverage_theorems;;
