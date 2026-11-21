(* A successful concrete grown-container frame has a finite positivity
   forest, obtained from the exact constructor loop it executed. *)
open Con_leche;;
open Source_nest_frames;;
open Source_positivity_tree;;
open Source_positivity_derivation;;
open Source_positivity_ctor_derivation;;
let SOURCE_POS_FRAME_RUN_DERIVATION = prove
 (`!r env ctx P rec prog us ds n cty grp st st'.
   P st /\
   (!before after. P before /\ source_stateKeys before=source_stateKeys after ==> P after) /\
   (!prog' d e before q. P before /\ rec prog' d 0 e before=INR q ==>
     P(SND(SND q)) /\ ?ts. source_posDeriv r env ctx(SourcePosField prog' d 0 e(FST q)(FST(SND q)))ts) /\
   source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
   source_nestFrame ctx r env rec prog(source_hiAt ctx(LENGTH prog))us ds(LENGTH ds)grp st=INR st' ==>
   P st' /\ ?ts. source_posDeriv r env ctx(SourcePosFrame prog us ds grp)ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestFrame ctx r env rec prog(source_hiAt ctx(LENGTH prog))us ds(LENGTH ds)grp st=INR st'` THEN
  REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cs:(constant_val#num)list`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `P:source_nest_state->bool`;
   `\unused:kexpr. (rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state)))`;
   `source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)`;
   `us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
   `source_mapIdx(\i p:kname#kexpr. EFVar(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+i)(SND p))grp`;
   `st:source_nest_state`;`q:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_POS_CTORS_RUN_DERIVATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK] THEN ASM_MESON_TAC[];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ts:source_pos_tree list`))] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];EXISTS_TAC `ts:source_pos_tree list`] THEN
  MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_DERIV_RULES)5) THEN
  MAP_EVERY EXISTS_TAC[`n:kname`;`cty:kexpr`;`cs:(constant_val#num)list`;`ty:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_frame_derivation_theorems=["SOURCE_POS_FRAME_RUN_DERIVATION",SOURCE_POS_FRAME_RUN_DERIVATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FRAME DERIVATION VERIFIED] %s\n%!" name)source_positivity_frame_derivation_theorems;;
