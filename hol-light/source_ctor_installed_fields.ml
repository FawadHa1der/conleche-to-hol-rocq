(* Exact payload fields of the source-installed constructor head. Both
   lookup and the executable stored-record selection are discharged. *)
open Con_leche;;
open Source_ctor_installed_heads;;
open Source_ctor_entry_counts;;
open Source_ctor_fields_exact;;
let SOURCE_SELECTED_INSTALLED_CTOR_FIELD = prove
 (`!S cval env next out ctx iws p outs cv nf phi us m j closed values xs i.
   SetTheory S /\ source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ MEM(cv,nf)(source_allCtors p) /\
   source_find(\e:constant_val#num#num#num#kexpr. FST e=cv)(source_recordedCtorEntries p outs)=SOME(cv,m,j,nf,closed) /\
   LENGTH(source_formerParameters(source_ctxNumParams ctx)cv)=source_ctxNumParams ctx /\
   LENGTH(source_readCtorFields(source_hiAt ctx 0)nf closed)=nf /\
   LENGTH values=source_ctxNumParams ctx /\ LENGTH xs=nf /\ i<nf /\
   spine_slots S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)(source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us)(APPEND values xs) /\
   ~(st_field S(SUC i)(spine_apps S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)(source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us)(APPEND values xs))=st_pt S) ==>
   st_field S(SUC i)(spine_apps S(source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)(source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us)(APPEND values xs))=EL i xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_projectionHead S(source_recordedCtorReadings S cval env next out ctx iws p outs)(source_consSumCtors(source_bs_nP p)(source_allCtors p)out)phi(cv_name cv)us = source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed(Level_substFn phi(cv_lparams cv)us)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTALLED_CTOR_SELECTED_HEAD THEN
    MAP_EVERY EXISTS_TAC[`nf:num`;`m:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th-> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  MATCH_MP_TAC SOURCE_NAMED_CTOR_FIELD THEN ASM_REWRITE_TAC[]);;
let source_ctor_installed_fields_theorems=["SOURCE_SELECTED_INSTALLED_CTOR_FIELD",SOURCE_SELECTED_INSTALLED_CTOR_FIELD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR INSTALLED FIELDS VERIFIED] %s\n%!" name)source_ctor_installed_fields_theorems;;
