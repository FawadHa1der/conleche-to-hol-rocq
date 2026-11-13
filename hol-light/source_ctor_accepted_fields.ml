(* A successful source constructor stage supplies the exact counts and
   recorded branch for the installed payload equation. *)
open Con_leche;;
open Source_ctor_record_counts;;
open Source_ctor_installed_fields;;
let SOURCE_ACCEPTED_INSTALLED_CTOR_FIELD = prove
 (`!S cval next iws r env p isRec out cvs p1 ctx hs css sorts outs st cv nf phi us values xs i.
   SetTheory S /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot r out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p1)) /\ MEM(cv,nf)(source_allCtors p1) /\
   LENGTH values=source_ctxNumParams ctx /\ LENGTH xs=nf /\ i<nf /\
   spine_slots S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p1 outs)(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi(cv_name cv)us)(APPEND values xs) /\
   ~(st_field S(SUC i)(spine_apps S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p1 outs)(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi(cv_name cv)us)(APPEND values xs))=st_pt S) ==>
   st_field S(SUC i)(spine_apps S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p1 outs)(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)phi(cv_name cv)us)(APPEND values xs))=EL i xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`cv:constant_val`;`nf:num`]
    SOURCE_RECORDED_CTOR_SELECTED_EXACT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `closed:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `LENGTH(source_formerParameters(source_ctxNumParams ctx)cv)=source_ctxNumParams ctx /\
    LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed)=nf` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_ENTRY_COUNTS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
      `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;`m:num`;`j:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_SELECTED_INSTALLED_CTOR_FIELD THEN
  MAP_EVERY EXISTS_TAC[`nf:num`;`m:num`;`j:num`;`closed:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_ctor_accepted_fields_theorems=["SOURCE_ACCEPTED_INSTALLED_CTOR_FIELD",SOURCE_ACCEPTED_INSTALLED_CTOR_FIELD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ACCEPTED FIELDS VERIFIED] %s\n%!" name)source_ctor_accepted_fields_theorems;;
