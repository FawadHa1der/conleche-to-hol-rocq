(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_recursive_results;;
open Source_accepted_root_records;;
open Source_anyfuel_accepted_recursive_results;;
open Source_anyfuel_prefix;;
open Source_hole_assignments;;
open Source_nest_records;;
open Source_recursive_result_records;;
open Source_recursive_result_table;;

let SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_AT = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode anyFuel outs st m j fs.
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   ALL(source_noHoles(source_afterHoles(\i. i<LENGTH(source_ctxNames ctx))fs))
    (source_getDefault(source_recordedResults ctx p1 outs m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `m:num`;`j:num`;`fs:kexpr list`] SOURCE_RECORDED_RESULTS_CLOSED) THEN
  REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;SOURCE_CLOSED_HOLES_PREFIX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_RECORDS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`hs:kexpr list`;`cr:source_calls`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[]]);;
let source_anyfuel_recursive_result_table_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_AT",SOURCE_ANYFUEL_ACCEPTED_RECURSIVE_RESULT_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_recursive_result_table_theorems;;
