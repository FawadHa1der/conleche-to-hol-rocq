(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* The constructor carrier retains prior-environment normalized domains.
   Their bounds follow from the actual current-environment checks and the
   explicit, now-derived old/new reading equivalence. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_nonrecursive_field_bounds;;
open Source_nonrecursive_former_install;;
open Source_resolution_fields;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_field_names;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_BOUNDS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T /\
   ~(Level_eval phi(source_ctxSort ctx)=0) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   ALL2(ALL2(\c q. source_fieldBounds S cval(source_flattenEnv base)phi
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)
     (Level_eval phi(source_ctxSort ctx))(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_ROOT_ROWS_BOUNDS_REFLECT THEN
  MAP_EVERY EXISTS_TAC[`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs`;`out:kenv`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];
    MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_NAMES THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;
      `sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CURRENT_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[]]);;
let source_container_history_accepted_field_bounds_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_BOUNDS",SOURCE_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_FIELD_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED FIELD BOUNDS VERIFIED] %s\n%!" name)source_container_history_accepted_field_bounds_theorems;;
