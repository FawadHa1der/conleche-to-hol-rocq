(* Exact source metadata turns the accepted constructor spine equation
   into the field law required by each newly generated projection entry. *)
open Con_leche;;
open Source_ctor_full_fields;;
open Source_table_field_laws;;
let SOURCE_ACCEPTED_CTOR_TABLE_FIELD = prove
 (`!S cval next iws r env p isRec out cvs p1 ctx hs css sorts outs st cv nf.
   SetTheory S /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot r out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p1)) /\ MEM(cv,nf)(source_allCtors p1) ==>
   !tn lps sort bodies guards i.
   source_fieldEntryLaw S(source_recordedCtorReadings S cval env next out ctx iws p1 outs)(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)i
    (source_tableEntry(SourceProjTable tn lps(source_bs_nP p1)(cv_name cv)nf sort bodies guards)i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FIELD_ENTRY_LAW;SOURCE_TABLE_ENTRY;SOURCE_TABLE_LEVELPARAMS;SOURCE_TABLE_NUMPARAMS;
    SOURCE_TABLE_CTOR;SOURCE_TABLE_NUMFIELDS;SOURCE_TABLE_SORT;SOURCE_TABLE_BODIES;SOURCE_TABLE_GUARDS;
    SOURCE_PE_LEVELPARAMS;SOURCE_PE_NUMPARAMS;SOURCE_PE_CTOR;SOURCE_PE_NUMFIELDS] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`us:klevel list`;`xs:V list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`next:kname->(kname->num)->V`;`iws:(kname->num)->num->num`;
    `r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
    `sorts:((klevel list)list)list`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;
    `cv:constant_val`;`nf:num`;`phi:kname->num`;`us:klevel list`;`xs:V list`;`i:num`]
    SOURCE_ACCEPTED_CTOR_FULL_FIELD) THEN ASM_REWRITE_TAC[]);;
let source_ctor_table_fields_theorems=["SOURCE_ACCEPTED_CTOR_TABLE_FIELD",SOURCE_ACCEPTED_CTOR_TABLE_FIELD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR TABLE FIELDS VERIFIED] %s\n%!" name)source_ctor_table_fields_theorems;;
