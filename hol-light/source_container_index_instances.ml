(* Executed container instances preserve exact raw telescope arity, while
   universe and supported-environment transport act on each domain reading. *)
open Con_leche;;
open Source_container_raw_indices;;
open Source_parameters;;
open Source_resolution_fields;;
open Source_result_parameter_syntax;;
open Source_former_parameters;;
let SOURCE_TELE_EQ_LEVELS = prove
 (`!fs ks us S cval env phi rho rho'. ALL(source_exprParams ks)fs /\ LENGTH ks=LENGTH us ==>
   (source_teleEq S cval env phi rho rho'(MAP(source_instantiateLevels ks us)fs) <=>
    source_teleEq S cval env(Level_substFn phi ks us)rho rho' fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP;SOURCE_TELE_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_INTERP_LEVELS]);;
let SOURCE_TELE_EQ_RETAINED = prove
 (`!fs S cval env next out phi rho rho'. source_retainedNames cval env next out /\
   ALL(source_constsResolve env)fs ==>
   (source_teleEq S next out phi rho rho' fs <=> source_teleEq S cval env phi rho rho' fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_TELE_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_RESOLVED_INTERP]);;
let SOURCE_NEST_INDEX_INSTANCE = prove
 (`!ctx hi n us ds cv caps ni ty. source_ctxFind ctx n=SOME(CIIndAll cv caps) /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) ==>
   LENGTH us=LENGTH(cv_lparams cv) /\
   source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty)` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_INST_TYPE;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS;
    SOURCE_UNWRAP;SOURCE_BIND_INR;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;
    injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_SPECIALIZE_RESULT_SORT = prove
 (`!args n s. source_specializeResult args n(ESort s)=ESort s`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_SPECIALIZE_RESULT;SOURCE_INST1]);;
let SOURCE_SPECIALIZED_SORT_ARITY = prove
 (`!args ps fs s ty. LENGTH ps=LENGTH args /\
   source_instPisWith args(source_mkPis ps(source_mkPis fs(ESort s)))=SOME ty ==>
   LENGTH(FST(source_piBinders ty))=LENGTH fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`ESort s`;`ty:kexpr`]
    SOURCE_SPECIALIZED_TELESCOPE_SYNTAX) THEN ASM_REWRITE_TAC[SOURCE_SPECIALIZE_RESULT_SORT] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SOURCE_PI_BINDERS_MK_SORT;FST;SOURCE_SPECIALIZE_FIELDS_LENGTH]);;
let source_container_index_instances_theorems=[
 "SOURCE_TELE_EQ_LEVELS",SOURCE_TELE_EQ_LEVELS;
 "SOURCE_TELE_EQ_RETAINED",SOURCE_TELE_EQ_RETAINED;
 "SOURCE_NEST_INDEX_INSTANCE",SOURCE_NEST_INDEX_INSTANCE;
 "SOURCE_SPECIALIZE_RESULT_SORT",SOURCE_SPECIALIZE_RESULT_SORT;
 "SOURCE_SPECIALIZED_SORT_ARITY",SOURCE_SPECIALIZED_SORT_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INDEX INSTANCES VERIFIED] %s\n%!" name)source_container_index_instances_theorems;;
