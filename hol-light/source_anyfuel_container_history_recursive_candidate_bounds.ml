(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_recursive_candidate_context;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_recursive_candidate_bounds;;
open Source_container_history_recursive_candidate_context;;
open Source_container_history_recursive_formers;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_recorded_field_bounds;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CANDIDATE_FIELD_BOUNDS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first phi rho values X.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi))X ==>
   ALL2(ALL2(\c q. source_fieldBounds S
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi
     (source_acceptedFrame S cval(source_flattenEnv base)phi ctx rho values(iws phi)X)
     (Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ABS_CTOR_ALL_BOUND THEN EXISTS_TAC `source_pureKnot mode anyFuel` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
      `st:source_nest_state`;`iws:(kname->num)->num->num`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CANDIDATE_CONTEXT) THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_recursive_candidate_bounds_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CANDIDATE_FIELD_BOUNDS",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CANDIDATE_FIELD_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_candidate_bounds_theorems;;
