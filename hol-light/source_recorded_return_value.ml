(* A typed recorded return denotes the original normalized carrier at its
   original prior-model index; the installed model supplies the grading. *)
open Con_leche;;
open Source_prior_member_return;;
open Source_recorded_constructor;;
let SOURCE_RECORDED_RETURN_INDEX = new_definition
 `source_recordedReturnIndex S cval env phi ctx rho values iws p outs m n body xs=
   source_indexValue S cval env phi(iws phi m)
    (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))
    (MAP(source_readAt(source_hiAt ctx 0+n))(getAppArgs body))`;;
let SOURCE_RECORDED_RETURN_PRIOR = prove
 (`!S cval env next out phi ctx rho values iws p outs m n body ty xs.
   SetTheory S /\ source_retainedNames cval env next out /\ source_nestResHead body /\
   source_returnNames env 0 body /\ m<LENGTH(source_ctxNames ctx) /\
   getAppFn body=EFVar(source_ctxNumParams ctx+m)ty /\ LENGTH xs=n /\
   LENGTH(getAppArgs body)=LENGTH(source_contextIndices ctx m) /\
   source_gradedTy S next out phi
    (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))
    (source_readAt(source_hiAt ctx 0+n)body) ==>
   st_mem S(source_recordedReturnIndex S cval env phi ctx rho values iws p outs m n body xs)
    (source_acceptedIndexSpace S cval env phi ctx rho values(iws phi)m) /\
   interp S next out(source_readAt(source_hiAt ctx 0+n)body)phi
    (source_consValues xs(source_recordedCarrierFrame S cval env phi ctx rho values iws p outs))=
   st_app S(source_acceptedCarrier S cval env phi ctx rho values(iws phi)
    (source_recordedFields ctx p outs)(source_recordedResults ctx p outs)m)
    (source_recordedReturnIndex S cval env phi ctx rho values iws p outs m n body xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `phi:kname->num`;`source_consValues values rho`;`source_ctxNumParams ctx`;`LENGTH(source_ctxNames ctx)`;
    `source_contextIndices ctx`;`(iws:(kname->num)->num->num)phi`;
    `source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs)`;
    `n:num`;`body:kexpr`;`m:num`;`ty:kexpr`;`xs:V list`;`source_ctxSort ctx`]SOURCE_TYPED_MEMBER_RETURN_PRIOR) THEN
  REWRITE_TAC[SOURCE_PUSHED_CTOR_FRAME] THEN
  ONCE_REWRITE_TAC[GSYM SOURCE_ACCEPTED_FRAME] THEN
  REWRITE_TAC[GSYM SOURCE_RECORDED_CARRIER_FRAME_EXACT] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)=source_hiAt ctx 0` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_ACCEPTED_INDEX_SPACE;GSYM SOURCE_RECORDED_RETURN_INDEX] THEN
  REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE;ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SOURCE_ACCEPTED_INDEX_SPACE]SOURCE_ACCEPTED_CARRIER_TYPED) THEN ASM_REWRITE_TAC[]);;
let source_recorded_return_value_theorems=["SOURCE_RECORDED_RETURN_PRIOR",SOURCE_RECORDED_RETURN_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED RETURN VALUE VERIFIED] %s\n%!" name)source_recorded_return_value_theorems;;
