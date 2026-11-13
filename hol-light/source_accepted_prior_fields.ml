(* Actual accepted checks discharge literal and stored-name prerequisites
   for the unchanged normalized constructor carrier. *)
open Con_leche;;
open Source_literal_prior;;
let SOURCE_ACCEPTED_NONRECURSIVE_PRIOR_FIELDS = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws first phi rho values.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values ==>
   ALL2(ALL2(source_priorCtorFields S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi
     (source_recordedCarrierFrame S cval(source_flattenEnv base)phi ctx rho values iws p1 outs)(source_hiAt ctx 0)))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL SOURCE_NONRECURSIVE_PRIOR_FIELDS_FOLD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LITERALS_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_core mode`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`out:kenv`;`source_zip(source_bs_members p1)(cvs:constant_val list)`;`sorts:((klevel list)list)list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FOLD_STORED_RESOLVED]);;
let source_accepted_prior_fields_theorems=["SOURCE_ACCEPTED_NONRECURSIVE_PRIOR_FIELDS",SOURCE_ACCEPTED_NONRECURSIVE_PRIOR_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED PRIOR FIELDS VERIFIED] %s\n%!" name)source_accepted_prior_fields_theorems;;
