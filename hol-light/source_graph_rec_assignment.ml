(* Concrete finite recursor assignment, evaluated entirely in the previous
   constructor model. Universe instantiation is retained exactly at lookup. *)
open Con_leche;;
open Source_rec_value_lookup;;
open Source_graph_recursor_value;;
let SOURCE_GRAPH_REC_ASSIGNMENT = new_definition
 `source_graphRecAssignment S cval env blocks g rd j (cv:constant_val) phi=
   let c=source_getDefault(source_readClasses rd)j 0 in
   match source_genMajor g c(LENGTH(source_genPrefix g)) with
   SOME(fvs,major) -> source_graphRecursorValue S cval env blocks phi(\i. st_empty S)g rd c fvs major
   | NONE -> st_empty S`;;
let SOURCE_GRAPH_REC_READINGS = new_definition
 `source_graphRecReadings S cval env blocks g rd rows=
   source_recReadings rows 0(source_graphRecAssignment S cval env blocks g rd)cval`;;
let SOURCE_GRAPH_REC_ASSIGNED_VALUE = prove
 (`!S cval env blocks g rd rows j q c fvs major phi.
   source_nameNodup(MAP(\q. cv_name(FST q))rows) /\ source_nthOption rows j=SOME q /\
   source_getDefault(source_readClasses rd)j 0=c /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) ==>
   source_graphRecReadings S cval env blocks g rd rows(cv_name(FST q))phi=
   source_graphRecursorValue S cval env blocks phi(\i. st_empty S)g rd c fvs major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GRAPH_REC_READINGS] THEN
  ASM_SIMP_TAC[SOURCE_REC_READINGS_INDEX;ADD_CLAUSES;SOURCE_GRAPH_REC_ASSIGNMENT;LET_DEF;LET_END_DEF]);;
let SOURCE_GRAPH_REC_INSTALLED_CONSTANT = prove
 (`!S cval env blocks g rd rows find p j q c fvs major phi rho us.
   source_nameNodup(MAP(\q. cv_name(FST q))rows) /\ source_nthOption rows j=SOME q /\
   source_getDefault(source_readClasses rd)j 0=c /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) ==>
   interp S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)
    (EConst(cv_name(FST q))us)phi rho=
   source_graphRecursorValue S cval env blocks(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S)g rd c fvs major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find(source_consBlockRecsT find p 0 rows env)(cv_name(FST(q:constant_val#source_target_major#kexpr list)))=
   SOME(CIRec(FST q)(source_majorIdxAt p j)(source_rulePrefixAt p j)
    (source_tgtStoredRules find(FST q)(source_rulePrefixAt p j)(FST(SND q))(SND(SND q))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
     `p:source_block_shape`;`0`;`env:kenv`;`j:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_graphRecReadings S cval env blocks g rd rows`;
    `source_consBlockRecsT find p 0 rows env`;`phi:kname->num`;`rho:num->V`;`cv_name(FST(q:constant_val#source_target_major#kexpr list))`;
    `us:klevel list`;`CIRec(FST(q:constant_val#source_target_major#kexpr list))(source_majorIdxAt p j)(source_rulePrefixAt p j)
      (source_tgtStoredRules find(FST q)(source_rulePrefixAt p j)(FST(SND q))(SND(SND q)))`]INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[toConstantVal] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `j:num`;`q:constant_val#source_target_major#kexpr list`;`c:num`;`fvs:kexpr list`;`major:kexpr`;
    `Level_substFn phi(cv_lparams(FST(q:constant_val#source_target_major#kexpr list)))us`]SOURCE_GRAPH_REC_ASSIGNED_VALUE) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_ACCEPTED_GRAPH_RECS_RETAINED = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows find.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows ==>
   source_retainedNames cval env(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find p 0 rows env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_GRAPH_REC_READINGS] THEN
  MATCH_MP_TAC SOURCE_RECS_RETAINED_READINGS THEN ASM_MESON_TAC[SOURCE_GEN_REC_FRESH]);;
let source_graph_rec_assignment_theorems=[
 "SOURCE_GRAPH_REC_ASSIGNED_VALUE",SOURCE_GRAPH_REC_ASSIGNED_VALUE;
 "SOURCE_GRAPH_REC_INSTALLED_CONSTANT",SOURCE_GRAPH_REC_INSTALLED_CONSTANT;
 "SOURCE_ACCEPTED_GRAPH_RECS_RETAINED",SOURCE_ACCEPTED_GRAPH_RECS_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRAPH REC ASSIGNMENT VERIFIED] %s\n%!" name)source_graph_rec_assignment_theorems;;
