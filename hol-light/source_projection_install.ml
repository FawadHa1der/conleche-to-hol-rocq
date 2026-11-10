(* Whole-table installation: presence and duplicate checks include empty tables. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_context;;
open Source_table_records;;
open Source_table_flatten;;
open Source_projection_syntax;;
let SOURCE_CHECK_STRUCT_PROJ_TABLE = new_definition
 `source_checkStructProjTable t c lps np nf sort guards cv fe=
   source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_structProjBodies t np nf(cv_type cv)))(\bodies.
   source_bind(source_guard(LENGTH bodies=nf /\ ALL(\body. ~source_hasFvar body /\
    source_exprParams lps body /\ source_constsResolve(source_flattenEnv fe)body /\ looseBVarsBounded(np+1)body)bodies)
     SourceInternal SourceLooseVariable)(\unused.
   source_bind(source_guard(~(source_fullFind fe t=NONE))SourceInternal SourceMissingContainer)(\unused.
   source_bind(source_guard(source_fullFindTable fe t=NONE)SourceInvalid SourceDuplicateName)(\unused.
    INR(source_fullAddTable(SourceProjTable t lps np c nf sort bodies guards)fe)))))`;;
let SOURCE_CHECK_BLOCK_TABLES = new_recursive_definition list_RECURSION
 `(!p fe. source_checkBlockTables p [] fe=INR fe) /\
  (!entry rest p fe. source_checkBlockTables p(CONS entry rest)fe=
   source_bind(match FST(SND entry),SND(SND entry) with [(cv,nf)],[sorts] ->
    if source_ms_nIdx(FST entry)=0 then
     source_checkStructProjTable(cv_name(source_ms_cvT(FST entry)))(cv_name cv)(source_blockLps p)(source_bs_nP p)nf(source_bs_resSort p)
      (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)cv fe
    else INR fe | _ -> INR fe)(source_checkBlockTables p rest))`;;
let SOURCE_STRUCT_PROJ_TABLE_RUN = prove
 (`!t c lps np nf sort guards cv fe out.
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out <=>
   ~(source_fullFind fe t=NONE) /\ source_fullFindTable fe t=NONE /\
   ?bodies. source_structProjBodies t np nf(cv_type cv)=SOME bodies /\ LENGTH bodies=nf /\
    ALL(\body. ~source_hasFvar body /\ source_exprParams lps body /\
     source_constsResolve(source_flattenEnv fe)body /\ looseBVarsBounded(np+1)body)bodies /\
    out=source_fullAddTable(SourceProjTable t lps np c nf sort bodies guards)fe`,
  REWRITE_TAC[SOURCE_CHECK_STRUCT_PROJ_TABLE;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_STRUCT_PROJ_TABLE_CONSTANTS = prove
 (`!t c lps np nf sort guards cv fe out.
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out ==> source_fullConsts out=source_fullConsts fe`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS]);;
let SOURCE_STRUCT_PROJ_TABLE_PRESENT = prove
 (`!t c lps np nf sort guards cv fe out.
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out ==>
   ?bodies. source_fullFindTable out t=SOME(SourceProjTable t lps np c nf sort bodies guards) /\ LENGTH bodies=nf`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `bodies:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`SourceProjTable t lps np c nf sort bodies guards`;`fe:source_full_env`]SOURCE_FULL_ADDED_TABLE_PRESENT) THEN
  ASM_REWRITE_TAC[SOURCE_TABLE_STRUCT]);;
let SOURCE_STRUCT_PROJ_TABLE_DUPLICATE = prove
 (`!t c lps np nf sort guards cv fe out.
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out ==>
   !result. ~(source_checkStructProjTable t c lps np nf sort guards cv out=INR result)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`t:kname`;`c:kname`;`lps:kname list`;`np:num`;`nf:num`;`sort:klevel`;`guards:klevel list`;
   `cv:constant_val`;`fe:source_full_env`;`out:source_full_env`]SOURCE_STRUCT_PROJ_TABLE_PRESENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC) THEN
  GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN ASM_REWRITE_TAC[distinctness "option"]);;
let source_projection_install_theorems = [
 "SOURCE_STRUCT_PROJ_TABLE_RUN",SOURCE_STRUCT_PROJ_TABLE_RUN;
 "SOURCE_STRUCT_PROJ_TABLE_CONSTANTS",SOURCE_STRUCT_PROJ_TABLE_CONSTANTS;
 "SOURCE_STRUCT_PROJ_TABLE_PRESENT",SOURCE_STRUCT_PROJ_TABLE_PRESENT;
 "SOURCE_STRUCT_PROJ_TABLE_DUPLICATE",SOURCE_STRUCT_PROJ_TABLE_DUPLICATE];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION INSTALL VERIFIED] %s\n%!" name)source_projection_install_theorems;;
