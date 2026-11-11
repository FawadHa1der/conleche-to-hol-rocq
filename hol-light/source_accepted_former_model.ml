(* Successful source validation constructs the full temporary former model.
   Every raw signature, fresh name and concrete semantic value is derived
   from the actual accepted list and the source's uniqueness guard. *)
open Con_leche;;
open Source_former_positions;;
let SOURCE_FORMERS_READY_BY_INDEX = prove
 (`!cvs S env cval w i.
   (!j cv. source_nthOption cvs j=SOME cv ==> ~MEM(cv_name cv)source_reservedBasisNames /\
    !phi rho. GradedDenoted S cval env(cv_type cv)phi rho /\ st_IsTy S(interp S cval env(cv_type cv)phi rho) /\
     st_mem S(w(i+j)cv phi)(interp S cval env(cv_type cv)phi rho)) ==>
   source_formersReady S env cval w i cvs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FORMERS_READY] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~MEM(cv_name h)source_reservedBasisNames /\
    !phi rho. GradedDenoted S cval env(cv_type h)phi rho /\ st_IsTy S(interp S cval env(cv_type h)phi rho) /\
     st_mem S((w:num->constant_val->(kname->num)->V)i h phi)(interp S cval env(cv_type h)phi rho)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`h:constant_val`]) THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`cv:constant_val`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`cv:constant_val`]) THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES]);;
let SOURCE_ACCEPTED_FORMER_READINGS = new_definition
 `source_acceptedFormerReadings S cval env ctx iws fields results cvs=
   source_formerReadings cvs 0(\j cv. source_namedFormer S cval env ctx cv iws fields results j)cval`;;
let SOURCE_ACCEPTED_FORMERS_READY = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results.
   SetTheory S /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_formersReady S env cval(\j cv. source_namedFormer S cval env ctx cv iws fields results j)0 cvs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FORMERS_READY_BY_INDEX THEN
  MAP_EVERY X_GEN_TAC[`j:num`;`cv:constant_val`] THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN `j<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)j NAnon)=SOME(CIIndAll cv(source_blockCapsAt p1 j isRec))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_POSITION];ALL_TAC] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_CONSTANT;SOURCE_CHECK_CONSTANT_RUN];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
      `j:num`;`cv:constant_val`;`source_blockCapsAt p1 j isRec`;`iws:(kname->num)->num->num`;
      `fields:num->(kexpr list)list`;`results:num->(kexpr list)list`] SOURCE_NAMED_FORMER_REALIZES) THEN
    ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN MESON_TAC[]]);;
let SOURCE_ACCEPTED_FORMER_MODEL = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   GradedEnvModel S out(source_acceptedFormerReadings S cval env ctx iws fields results cvs) /\
   GradedTransfer S cval env(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh env cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_FRESH];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S env cval(\j cv. source_namedFormer S cval env ctx cv iws fields results j)0 cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_READY];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_FORMERS_FOLD_MODEL THEN ASM_REWRITE_TAC[]);;
let source_accepted_former_model_theorems = [
 "SOURCE_FORMERS_READY_BY_INDEX",SOURCE_FORMERS_READY_BY_INDEX;
 "SOURCE_ACCEPTED_FORMERS_READY",SOURCE_ACCEPTED_FORMERS_READY;
 "SOURCE_ACCEPTED_FORMER_MODEL",SOURCE_ACCEPTED_FORMER_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED FORMER MODEL VERIFIED] %s\n%!" name)source_accepted_former_model_theorems;;
