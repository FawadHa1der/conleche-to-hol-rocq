(* The exact annotated parameter/member context survives the concrete
   temporary environment extension, with the same candidate valuation. *)
open Con_leche;;
open Source_nonrecursive_former_state;;
let SOURCE_GSAT_GRADED_TRANSFER = prove
 (`!Gamma S cval env next out phi rho.
   GradedTransfer S cval env next out /\ GSat S cval env Gamma phi rho ==>
   GSat S next out Gamma phi rho`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[GSat] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S next out h phi(shiftE 1 0 rho) /\
    interp S next out h phi(shiftE 1 0 rho)=interp S cval env h phi(shiftE 1 0 rho)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedTransfer];ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_INSTALLED_FORMER_CANDIDATE_CONTEXT = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs base values iws X readings fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values /\
   c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
     (source_acceptedIndexSpace S cval env phi ctx base values iws)X ==>
   GSat S(source_acceptedFormerReadings S cval env ctx readings fields results cvs)out
     (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
     (source_acceptedFrame S cval env phi ctx base values iws X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_GSAT_GRADED_TRANSFER THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `readings:(kname->num)->num->num`;`fields:num->(kexpr list)list`;`results:num->(kexpr list)list`]SOURCE_ACCEPTED_FORMER_MODEL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ACCEPTED_FRAME] THEN MATCH_MP_TAC SOURCE_ACCEPTED_CANDIDATE_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_ACCEPTED_INDEX_SPACE]]);;
let SOURCE_INSTALLED_FORMER_CARRIER_CONTEXT = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs base values iws fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_spineFit S cval env phi base(source_formerParameters(source_bs_nP p)first)values ==>
   GSat S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out
     (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
     (source_acceptedFrame S cval env phi ctx base values(iws phi)
       (source_acceptedCarrier S cval env phi ctx base values(iws phi)fields results))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INSTALLED_FORMER_CANDIDATE_CONTEXT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`first:constant_val`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_ACCEPTED_CARRIER_TYPED THEN ASM_REWRITE_TAC[]);;
let source_former_context_transfer_theorems=[
 "SOURCE_GSAT_GRADED_TRANSFER",SOURCE_GSAT_GRADED_TRANSFER;
 "SOURCE_INSTALLED_FORMER_CANDIDATE_CONTEXT",SOURCE_INSTALLED_FORMER_CANDIDATE_CONTEXT;
 "SOURCE_INSTALLED_FORMER_CARRIER_CONTEXT",SOURCE_INSTALLED_FORMER_CARRIER_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER CONTEXT TRANSFER VERIFIED] %s\n%!" name)source_former_context_transfer_theorems;;
