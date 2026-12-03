(* The actual K capability can only originate from a singleton nullary
   constructor row. This follows from the installed source metadata. *)
open Con_leche;;
open Source_block_metadata;;
let SOURCE_BLOCK_K_LAYOUT = prove
 (`!p m isRec. caps_ruleK(source_blockCapsAt p m isRec) ==>
   ?cv. source_ms_ctors(source_blockMemberAt p m)=[cv,0] /\
    source_blockK p=1 /\ source_bs_isProp p /\
    caps_ctors(source_blockCapsAt p m isRec)=[cv_name cv]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_CAPS;LET_DEF;LET_END_DEF] THEN
  DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `c:constant_val#num`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` SUBST1_TAC))
    (ISPEC `source_ms_ctors(source_blockMemberAt p m)`(cases "list")) THENL
   [REWRITE_TAC[caps_ruleK];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `cs:(constant_val#num)list`(cases "list")) THEN
  REWRITE_TAC[caps_ruleK;caps_ctors] THEN STRIP_TAC THEN
  EXISTS_TAC `FST(c:constant_val#num)` THEN ASM_REWRITE_TAC[GSYM PAIR] THEN ASM_MESON_TAC[PAIR]);;
let source_ctor_k_shape_theorems=["SOURCE_BLOCK_K_LAYOUT",SOURCE_BLOCK_K_LAYOUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR K SHAPE VERIFIED] %s\n%!" name)source_ctor_k_shape_theorems;;
