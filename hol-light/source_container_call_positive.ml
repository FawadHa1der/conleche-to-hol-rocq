open Con_leche;;
open Source_stored_positive_indices;;
open Source_container_call_records;;

let SOURCE_CONTAINER_CLASS_CALL_POSITIVE_INDEX = prove
 (`!S env cval blocks g rd t cv caps phi.
   source_lfpStoredRecords S env cval blocks /\
   (?A i. MEM A blocks /\ source_nthOption(source_lfpNames A)i=
    SOME(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))) /\ source_lfpPositiveIndexCoverage blocks /\
   MEM t(source_readClasses rd) /\
   Env_find env(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))=SOME(CIIndAll cv caps) ==>
   ~(source_lfpIndexLevel(source_storedClassData blocks g rd(source_callRecursor rd t))
     (source_storedClassLevels blocks g rd phi(source_callRecursor rd t))
     (source_storedClassMember blocks g rd(source_callRecursor rd t))=0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`t:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_CONTAINER_CLASS_CALL_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ASM_MESON_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;SOURCE_LFP_POSITIVE_INDICES]);;
let source_container_call_positive_theorems=[
 "SOURCE_CONTAINER_CLASS_CALL_POSITIVE_INDEX",SOURCE_CONTAINER_CLASS_CALL_POSITIVE_INDEX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED POSITIVE INDICES VERIFIED] %s\n%!" name)source_container_call_positive_theorems;;
