(* The field substitution above is extracted from the actual source
   instPisWith loop; it does not replace the executed specialization. *)
open Con_leche;;
open Source_field_parameter_values;;
let SOURCE_SPECIALIZED_FIELDS_SYNTAX = prove
 (`!args ps fs body tail. LENGTH ps=LENGTH args /\
   source_instPisWith args(source_mkPis ps(source_mkPis fs body))=SOME tail ==>
   ?rest. tail=source_mkPis(source_specializeFields args fs)rest`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;LENGTH_EQ_NIL;SOURCE_INST_PIS_WITH;injectivity "option"] THEN
    STRIP_TAC THEN EXISTS_TAC `body:kexpr` THEN
    UNDISCH_TAC `source_mkPis ps(source_mkPis fs body)=tail` THEN
    ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_SPECIALIZE_FIELDS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ps:kexpr list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_MK_PIS;SOURCE_INST_PIS_WITH] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_instPisWith t(source_inst1 h 0(source_mkPis a1(source_mkPis fs body)))=SOME tail` THEN
  REWRITE_TAC[SOURCE_INST_MK_PIS;ADD_CLAUSES] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_instFields h 0(a1:kexpr list)`;`source_instFields h(LENGTH(a1:kexpr list))fs`;
   `source_inst1 h(LENGTH(a1:kexpr list)+LENGTH(fs:kexpr list))body`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_INST_FIELDS_LENGTH;SOURCE_SPECIALIZE_FIELDS]);;
let SOURCE_SPECIALIZED_CTOR_FIELDS = prove
 (`!args ps fs body tail d. LENGTH ps=LENGTH args /\
   source_instPisWith args(source_mkPis ps(source_mkPis fs body))=SOME tail ==>
   source_readCtorFields d(LENGTH fs)tail=source_closedFields d 0(source_specializeFields args fs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`tail:kexpr`]
   SOURCE_SPECIALIZED_FIELDS_SYNTAX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:kexpr` SUBST1_TAC) THEN
  MP_TAC(SPECL[`source_specializeFields args fs`;`d:num`;`rest:kexpr`]SOURCE_READ_CTOR_MK_PIS) THEN
  REWRITE_TAC[SOURCE_SPECIALIZE_FIELDS_LENGTH]);;
let SOURCE_RAW_TELESCOPE_BOUNDS_APPEND = prove
 (`!ps fs d k. source_rawTelescopeBounds d k(APPEND ps fs) <=>
   source_rawTelescopeBounds d k ps /\ source_rawTelescopeBounds d(k+LENGTH ps)fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;LENGTH;SOURCE_RAW_TELESCOPE_BOUNDS;ADD_CLAUSES;CONJ_ASSOC]);;
let SOURCE_PARAMETER_TAIL_FIELD_BOUNDS = prove
 (`!ps fs body d. source_fvarRange(source_mkPis ps(source_mkPis fs body))<=d /\
   source_bvarBound(source_mkPis ps(source_mkPis fs body))=0 ==>
   source_rawTelescopeBounds d(LENGTH ps)fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`APPEND(ps:kexpr list)fs`;`body:kexpr`;`d:num`;`0`]SOURCE_MK_PIS_FIELD_BOUNDS) THEN
  ASM_REWRITE_TAC[SOURCE_MK_PIS_APPEND;SOURCE_RAW_TELESCOPE_BOUNDS_APPEND;ADD_CLAUSES;LE_0] THEN MESON_TAC[]);;
let source_field_parameter_syntax_theorems=[
 "SOURCE_SPECIALIZED_FIELDS_SYNTAX",SOURCE_SPECIALIZED_FIELDS_SYNTAX;
 "SOURCE_SPECIALIZED_CTOR_FIELDS",SOURCE_SPECIALIZED_CTOR_FIELDS;
 "SOURCE_RAW_TELESCOPE_BOUNDS_APPEND",SOURCE_RAW_TELESCOPE_BOUNDS_APPEND;
 "SOURCE_PARAMETER_TAIL_FIELD_BOUNDS",SOURCE_PARAMETER_TAIL_FIELD_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD PARAMETER SYNTAX VERIFIED] %s\n%!" name)source_field_parameter_syntax_theorems;;
