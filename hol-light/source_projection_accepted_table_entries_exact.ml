(* Separate source repair: derive reverse abbreviation equations; every
   explicit premise access uses an actual local theorem, never bare ASSUME.
   Original statements are unchanged. Uncompiled and unsealed. *)
(* Source-only exact metadata from the executed whole-table checker.
   Earlier projection fields are present by installation, independently of
   their semantic typing. No projection-typing or history premise is used. *)
open Con_leche;;
open Source_context_exact;;
open Source_projection_install;;
open Source_table_records;;
open Source_table_field_laws;;
open Source_table_scope;;
let SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT = prove
 (`!n cn lps np nf s guards cv fe out.
   source_checkStructProjTable n cn lps np nf s guards cv fe=INR out ==>
   ?bodies. source_structProjBodies n np nf(cv_type cv)=SOME bodies /\
    LENGTH(bodies:kexpr list)=nf /\
    out=source_fullAddTable(SourceProjTable n lps np cn nf s bodies guards)fe /\
    (!i. i<nf ==>
     let entry=source_tableEntry(SourceProjTable n lps np cn nf s bodies guards)i in
     source_pe_levelparams entry=lps /\ source_pe_numparams entry=np /\
     source_pe_structsort entry=s /\ source_pe_fieldsort entry=source_getDefault guards i LZero /\
     source_pe_body entry=source_getDefault bodies i(EBVar 0) /\
     source_exprParams(source_pe_levelparams entry)(source_pe_body entry) /\
     (!j. j<i ==> Env_findProj(source_flattenEnv out)n j=
       SOME(source_tableEntry(SourceProjTable n lps np cn nf s bodies guards)j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `bodies:kexpr list` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_exprParams lps(source_getDefault bodies i(EBVar 0))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL[`bodies:kexpr list`;
      `\body. ~source_hasFvar body /\ source_exprParams lps body /\
        source_constsResolve(source_flattenEnv fe)body /\ looseBVarsBounded(np+1)body`;
      `i:num`;`EBVar 0`]SOURCE_GET_DEFAULT_ALL) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]];
      SIMP_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_TABLE_ENTRY;SOURCE_TABLE_STRUCT;
    SOURCE_TABLE_LEVELPARAMS;SOURCE_TABLE_NUMPARAMS;SOURCE_TABLE_CTOR;
    SOURCE_TABLE_NUMFIELDS;SOURCE_TABLE_BODIES;SOURCE_TABLE_GUARDS;SOURCE_TABLE_SORT;
    SOURCE_PE_LEVELPARAMS;SOURCE_PE_NUMPARAMS;SOURCE_PE_STRUCTSORT;
    SOURCE_PE_FIELDSORT;SOURCE_PE_BODY] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j<nf` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `i:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP;SOURCE_TABLE_ENTRY;SOURCE_TABLE_STRUCT;
    SOURCE_TABLE_LEVELPARAMS;SOURCE_TABLE_NUMPARAMS;SOURCE_TABLE_CTOR;
    SOURCE_TABLE_NUMFIELDS;SOURCE_TABLE_BODIES;SOURCE_TABLE_GUARDS;SOURCE_TABLE_SORT]);;
let source_projection_accepted_table_entries_exact_theorems=[
 "SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT",SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED TABLE ENTRY INPUTS VERIFIED] %s\n%!" name)source_projection_accepted_table_entries_exact_theorems;;
