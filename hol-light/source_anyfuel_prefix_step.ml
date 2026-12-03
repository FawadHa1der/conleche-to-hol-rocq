(* Prefix extension keeps the actual run mode and the current successful
   fuel witness. It never compares fuels from different declarations. *)
open Con_leche;;
open Source_fueled_run;;
let SOURCE_ANYFUEL_PREFIX_EXTEND = prove
 (`!mode pins prefix fe decl fuel out.
   source_fueledRun mode pins prefix source_fullEmpty fe /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe decl=INR out ==>
   source_fueledRun mode pins(APPEND prefix[decl])source_fullEmpty out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FUELED_RUN_APPEND] THEN
  EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FUELED_RUN_STEP THEN EXISTS_TAC `fuel:num` THEN
  FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_ANYFUEL_PREFIX_EXTEND_WITNESS = prove
 (`!mode pins prefix fe decl out.
   source_fueledRun mode pins prefix source_fullEmpty fe /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe decl=INR out) ==>
   source_fueledRun mode pins(APPEND prefix[decl])source_fullEmpty out`,
  MESON_TAC[SOURCE_ANYFUEL_PREFIX_EXTEND]);;
let source_anyfuel_prefix_step_theorems=[
 "SOURCE_ANYFUEL_PREFIX_EXTEND",SOURCE_ANYFUEL_PREFIX_EXTEND;
 "SOURCE_ANYFUEL_PREFIX_EXTEND_WITNESS",SOURCE_ANYFUEL_PREFIX_EXTEND_WITNESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL PREFIX STEP VERIFIED] %s\n%!" name)source_anyfuel_prefix_step_theorems;;
