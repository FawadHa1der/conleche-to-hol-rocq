(* Exact source substitution through each raw telescope domain. *)
open Con_leche;;
open Source_closed_field_weakening;;
open Graded_context;;
let SOURCE_INST_FIELDS = new_recursive_definition list_RECURSION
 `(!v k. source_instFields v k []=[]) /\
  (!A fs v k. source_instFields v k(CONS A fs)=CONS(source_inst1 v k A)(source_instFields v(SUC k)fs))`;;
let SOURCE_INST_FIELDS_LENGTH = prove
 (`!fs v k. LENGTH(source_instFields v k fs)=LENGTH fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INST_FIELDS;LENGTH]);;
let SOURCE_INST_MK_PIS = prove
 (`!fs v k body. source_inst1 v k(source_mkPis fs body)=
   source_mkPis(source_instFields v k fs)(source_inst1 v(k+LENGTH fs)body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_INST1;SOURCE_INST_FIELDS;LENGTH;ADD_CLAUSES]);;
let SOURCE_INSTANTIATED_FIELDS_FIT = prove
 (`!fs v d k S cval env phi rho xs. source_rawTelescopeBounds d(SUC k)fs /\ source_bvarBound v=0 ==>
   (source_spineFit S cval env phi rho(source_closedFields d k(source_instFields v k fs))xs <=>
    source_spineFit S cval env phi
     (instE(interp S cval env(source_readAt d v)phi(shiftE k 0 rho))k rho)
     (source_closedFields d(SUC k)fs)xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_FIELDS;SOURCE_CLOSED_FIELDS;SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_SIMP_TAC[SOURCE_INST_FIELDS;SOURCE_CLOSED_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;
   SOURCE_CLOSE_INSTANTIATE;INTERP_INST;GSYM SOURCE_READ_AT] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`v:kexpr`;`d:num`;`SUC k`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`vpush(h':V)(rho:num->V)`;`t':V list`]) THEN
  ASM_REWRITE_TAC[SHIFTE_SUCC_PUSH_FUN;GSYM VPUSH_INSTE_FUN] THEN MESON_TAC[]);;
let SOURCE_INSTANTIATED_FIELDS_ZERO = prove
 (`!fs v d S cval env phi rho xs. source_rawTelescopeBounds d 1 fs /\ source_bvarBound v=0 ==>
   (source_spineFit S cval env phi rho(source_closedFields d 0(source_instFields v 0 fs))xs <=>
    source_spineFit S cval env phi(vpush(interp S cval env(source_readAt d v)phi rho)rho)
      (source_closedFields d 1 fs)xs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`v:kexpr`;`d:num`;`0`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_INSTANTIATED_FIELDS_FIT) THEN
  ASM_REWRITE_TAC[GSYM ONE;SHIFTE_ZERO_FUN;INSTE_ZERO_FUN]);;
let source_field_instantiation_theorems=[
 "SOURCE_INST_FIELDS_LENGTH",SOURCE_INST_FIELDS_LENGTH;
 "SOURCE_INST_MK_PIS",SOURCE_INST_MK_PIS;
 "SOURCE_INSTANTIATED_FIELDS_FIT",SOURCE_INSTANTIATED_FIELDS_FIT;
 "SOURCE_INSTANTIATED_FIELDS_ZERO",SOURCE_INSTANTIATED_FIELDS_ZERO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD INSTANTIATION VERIFIED] %s\n%!" name)source_field_instantiation_theorems;;
