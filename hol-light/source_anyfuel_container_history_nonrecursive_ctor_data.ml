(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_accepted_root_records;;
open Source_anyfuel_container_history_accepted_field_names;;
open Source_anyfuel_container_history_accepted_operator_bounds;;
open Source_anyfuel_container_history_nonrecursive_formers;;
open Source_anyfuel_container_history_resolution_fold_services;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_field_names;;
open Source_container_history_accepted_operator_bounds;;
open Source_container_history_nonrecursive_ctor_data;;
open Source_container_history_nonrecursive_formers;;
open Source_container_history_resolution_fold_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_row_support;;
open Source_nest_records;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_DATA = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\ source_nthOption cvs 0=SOME first ==>
   GradedEnvModel S(source_flattenEnv base)cval /\ source_storedResolved(source_flattenEnv base)(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi(source_pureKnot mode anyFuel)) /\
   (!phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel)) /\
   source_boundVariables(APPEND(source_ctxParams ctx)hs) /\
   ALL2(ALL2(source_ctorRecordClosed(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0)))
    (MAP source_ms_ctors(source_bs_members p1))outs /\
   ALL2(ALL2(\c q. ALL(source_constsResolve(source_flattenEnv base))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))
    (MAP source_ms_ctors(source_bs_members p1))outs /\
   (!phi values. source_spineFit S cval(source_flattenEnv base)phi(\i. st_empty S)(source_formerParameters(source_bs_nP p)first)values ==>
     !m j fs. m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs /\
      ~(Level_eval phi(source_ctxSort ctx)=0) ==>
      source_fieldBounds S cval(source_flattenEnv base)phi
       (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx(\i. st_empty S)values iws p1 outs)
       (Level_eval phi(source_ctxSort ctx))fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];
    ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];
    ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_FORMERS_STATE_CORE THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_ANYFUEL_ACCEPTED_FORMER_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`base:source_full_env`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`ds:kdeclaration list`;`source_pureKnot mode anyFuel`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
      `hs:kexpr list`;`source_pureKnot mode anyFuel`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
      `mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ANYFUEL_ACCEPTED_NONRECURSIVE_ROOT_RECORDS) THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];
    SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
      `hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`anyFuel:num`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`phi:kname->num`;`values:V list`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECORDED_FIELD_BOUND THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`pins:nat_pin_set list`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
      `mode:source_mode`;`anyFuel:num`;`st:source_nest_state`;`first:constant_val`] THEN ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_history_nonrecursive_ctor_data_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_DATA",SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_DATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_nonrecursive_ctor_data_theorems;;
