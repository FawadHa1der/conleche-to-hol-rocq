(* The accepted constructor payload law on the exact argument spine used
   by the source projection dispatcher, including its parameter offset. *)
open Con_leche;;
open Source_ctor_accepted_fields;;
open Source_ctor_field_spine;;
let SOURCE_ACCEPTED_CTOR_FULL_FIELD = prove
 (`!S cval next iws r env p isRec out cvs p1 ctx hs css sorts outs st cv nf phi us args i.
   SetTheory S /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot r out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p1)) /\ MEM(cv,nf)(source_allCtors p1) /\
   LENGTH args=source_bs_nP p1+nf /\ i<nf /\
   spine_slots S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p1 outs)(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi(cv_name cv)us)args /\
   ~(st_field S(SUC i)(spine_apps S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p1 outs)(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi(cv_name cv)us)args)=st_pt S) ==>
   st_field S(SUC i)(spine_apps S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p1 outs)(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi(cv_name cv)us)args)=EL(source_bs_nP p1+i)args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNUMPARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_take(source_bs_nP p1)(args:V list))=source_bs_nP p1 /\
    LENGTH(source_drop(source_bs_nP p1)args)=nf /\
    APPEND(source_take(source_bs_nP p1)args)(source_drop(source_bs_nP p1)args)=args` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ARGUMENT_SPLIT_COUNTS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`next:kname->(kname->num)->V`;`iws:(kname->num)->num->num`;
    `r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
    `sorts:((klevel list)list)list`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `cv:constant_val`;`nf:num`;`phi:kname->num`;`us:klevel list`;
    `source_take(source_bs_nP p1)(args:V list)`;`source_drop(source_bs_nP p1)(args:V list)`;`i:num`]
    SOURCE_ACCEPTED_INSTALLED_CTOR_FIELD) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `EL i(source_drop(source_bs_nP p1)(args:V list))=EL(source_bs_nP p1+i)args` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_ARGUMENT_DROP_INDEX THEN EXISTS_TAC `nf:num` THEN ASM_REWRITE_TAC[];REWRITE_TAC[]]);;
let source_ctor_full_fields_theorems=["SOURCE_ACCEPTED_CTOR_FULL_FIELD",SOURCE_ACCEPTED_CTOR_FULL_FIELD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR FULL FIELDS VERIFIED] %s\n%!" name)source_ctor_full_fields_theorems;;
