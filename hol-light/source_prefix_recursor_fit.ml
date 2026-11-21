(* The typed generated motive application supplies every input of the
   generated recursor, including the common prefix and dependent major. *)
open Con_leche;;
open Source_prefix_call_fit;;
open Source_recursor_input_fit;;
let SOURCE_PREFIX_RECURSOR_CALL_FIT = prove
 (`!g c s fvs major S cval env phi rho prefix extra indices value.
   SetTheory S /\ source_generationReady g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME s /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   LENGTH indices=LENGTH fvs /\
   source_gradedTy S cval env phi(source_consValues extra(source_consValues prefix rho))
    (source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)(mkAppN(source_motVar g c)(APPEND indices[value]))) ==>
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)
    (APPEND prefix(APPEND
     (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)a)phi
       (source_consValues extra(source_consValues prefix rho)))indices)
     [interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH extra)value)phi
       (source_consValues extra(source_consValues prefix rho))]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PREFIX_MOTIVE_CALL_FIT)))SOURCE_PREFIX_MOTIVE_CALL_FIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_readFields 0(source_genPrefix g)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_SPINE_FIT_LENGTH) THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_RECURSOR_INPUT_FIT;LENGTH_MAP]);;
let source_prefix_recursor_fit_theorems=["SOURCE_PREFIX_RECURSOR_CALL_FIT",SOURCE_PREFIX_RECURSOR_CALL_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX RECURSOR FIT VERIFIED] %s\n%!" name)source_prefix_recursor_fit_theorems;;
