(* The concrete index representation invariant is established when the
   datum is constructed and persists through arbitrary environment growth. *)
open Con_leche;;
open Source_positive_index_packing;;
open Source_generated_stored_maps;;
let SOURCE_LFP_POSITIVE_INDICES = new_definition
 `source_lfpPositiveIndices D <=> !phi m. ~(source_lfpIndexLevel D phi m=0)`;;
let SOURCE_LFP_POSITIVE_INDEX_COVERAGE = new_definition
 `source_lfpPositiveIndexCoverage blocks <=> !D. MEM D blocks ==> source_lfpPositiveIndices D`;;
let SOURCE_RECORDED_POSITIVE_INDICES = prove
 (`!S cval env ctx p outs.
   source_lfpPositiveIndices(source_recordedLfpData S cval env ctx source_positiveIndexLevels p outs)`,
  REWRITE_TAC[SOURCE_LFP_POSITIVE_INDICES;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_INDEXLEVEL;
    SOURCE_POSITIVE_INDEX_LEVELS;ARITH_EQ]);;
let SOURCE_POSITIVE_INDEX_COVERAGE_EMPTY = prove
 (`source_lfpPositiveIndexCoverage []`,
  REWRITE_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;MEM]);;
let SOURCE_POSITIVE_INDEX_COVERAGE_APPEND = prove
 (`!blocks S cval env ctx p outs. source_lfpPositiveIndexCoverage blocks ==>
   source_lfpPositiveIndexCoverage(APPEND blocks
    [source_recordedLfpData S cval env ctx source_positiveIndexLevels p outs])`,
  REWRITE_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;MEM_APPEND;MEM] THEN
  MESON_TAC[SOURCE_RECORDED_POSITIVE_INDICES]);;
let SOURCE_STORED_CLASS_POSITIVE_INDEX = prove
 (`!S env cval blocks g rd t cv caps phi.
   source_lfpSupportedState S env cval blocks /\ source_lfpPositiveIndexCoverage blocks /\
   MEM t(source_readClasses rd) /\
   Env_find env(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))=SOME(CIIndAll cv caps) ==>
   ~(source_lfpIndexLevel(source_storedClassData blocks g rd(source_callRecursor rd t))
     (source_storedClassLevels blocks g rd phi(source_callRecursor rd t))
     (source_storedClassMember blocks g rd(source_callRecursor rd t))=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`t:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_CLASS_CALL_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ASM_MESON_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;SOURCE_LFP_POSITIVE_INDICES]);;
let source_stored_positive_indices_theorems=[
 "SOURCE_RECORDED_POSITIVE_INDICES",SOURCE_RECORDED_POSITIVE_INDICES;
 "SOURCE_POSITIVE_INDEX_COVERAGE_EMPTY",SOURCE_POSITIVE_INDEX_COVERAGE_EMPTY;
 "SOURCE_POSITIVE_INDEX_COVERAGE_APPEND",SOURCE_POSITIVE_INDEX_COVERAGE_APPEND;
 "SOURCE_STORED_CLASS_POSITIVE_INDEX",SOURCE_STORED_CLASS_POSITIVE_INDEX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED POSITIVE INDICES VERIFIED] %s\n%!" name)source_stored_positive_indices_theorems;;
