(* Inserted hole or generated-prefix values do not change raw constructor
   domains whose free variables remain in the actual parameter prefix. *)
open Con_leche;;
open Source_closed_field_telescope;;
open Source_hole_satisfaction;;
let SOURCE_RAW_TELESCOPE_BOUNDS = new_recursive_definition list_RECURSION
 `(!d k. source_rawTelescopeBounds d k [] <=> T) /\
  (!A fs d k. source_rawTelescopeBounds d k(CONS A fs) <=>
   source_fvarRange A<=d /\ source_bvarBound A<=k /\ source_rawTelescopeBounds d(SUC k)fs)`;;
let SOURCE_MK_PIS_FIELD_BOUNDS = prove
 (`!fs body d k. source_fvarRange(source_mkPis fs body)<=d /\ source_bvarBound(source_mkPis fs body)<=k ==>
   source_rawTelescopeBounds d k fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_MK_PIS;SOURCE_RAW_TELESCOPE_BOUNDS;SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_CLOSED_FIELDS_WEAKENING = prove
 (`!fs d k amount S cval env phi rho xs. source_rawTelescopeBounds d k fs ==>
   (source_spineFit S cval env phi rho(source_closedFields(d+amount)k fs)xs <=>
    source_spineFit S cval env phi(shiftE amount k rho)(source_closedFields d k fs)xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CLOSED_FIELDS;SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_SIMP_TAC[SOURCE_CLOSED_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_CLOSE_ADD;INTERP_LIFTN] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`d:num`;`SUC k`;`amount:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`vpush(h':V)(rho:num->V)`;`t':V list`]) THEN
  ASM_REWRITE_TAC[GSYM VPUSH_SHIFTE_FUN] THEN MESON_TAC[]);;
let SOURCE_CLOSED_FIELDS_INSERTED = prove
 (`!fs d extra S cval env phi rho xs. source_rawTelescopeBounds d 0 fs ==>
   (source_spineFit S cval env phi(source_consValues extra rho)(source_closedFields(d+LENGTH extra)0 fs)xs <=>
    source_spineFit S cval env phi rho(source_closedFields d 0 fs)xs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`d:num`;`0`;`LENGTH(extra:V list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`source_consValues(extra:V list)(rho:num->V)`;`xs:V list`]SOURCE_CLOSED_FIELDS_WEAKENING) THEN
  ASM_REWRITE_TAC[SOURCE_SHIFT_CONS_VALUES]);;
let source_closed_field_weakening_theorems=[
 "SOURCE_MK_PIS_FIELD_BOUNDS",SOURCE_MK_PIS_FIELD_BOUNDS;
 "SOURCE_CLOSED_FIELDS_WEAKENING",SOURCE_CLOSED_FIELDS_WEAKENING;
 "SOURCE_CLOSED_FIELDS_INSERTED",SOURCE_CLOSED_FIELDS_INSERTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLOSED FIELD WEAKENING VERIFIED] %s\n%!" name)source_closed_field_weakening_theorems;;
