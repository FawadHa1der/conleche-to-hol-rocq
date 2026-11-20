(* Individual dependent field domains are transported under simultaneous
   replacement. This does not infer field equality from equality of Pis. *)
open Con_leche;;
open Source_free_replacement_reading;;
open Source_closed_field_weakening;;
let SOURCE_FREE_REPLACEMENT_FIELDS_SPINE = prove
 (`!fs S cval env phi f ds dt rho target prefix values.
   source_rawTelescopeBounds ds(LENGTH prefix)fs /\
   source_freeImages S cval env phi f ds dt rho target ==>
   (source_spineFit S cval env phi(source_consValues prefix target)
     (source_closedFields dt(LENGTH prefix)(MAP(source_replaceFVars f)fs))values <=>
    source_spineFit S cval env phi(source_consValues prefix rho)
     (source_closedFields ds(LENGTH prefix)fs)values)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_SPINE_FIT];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "tail_ih") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `values:V list`(cases "list")) THEN
  REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
  SUBGOAL_THEN
   `interp S cval env(source_closeN dt(LENGTH prefix)(source_replaceFVars f h))phi(source_consValues prefix target)=
    interp S cval env(source_closeN ds(LENGTH prefix)h)phi(source_consValues prefix rho)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FREE_REPLACEMENT_READING THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  USE_THEN "tail_ih"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;
    `APPEND(prefix:V list)[a0]`;`a1:V list`]) THEN
  REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]]);;
let SOURCE_REPLACE_FVARS_MK_PIS = prove
 (`!fs f body. source_replaceFVars f(source_mkPis fs body)=
   source_mkPis(MAP(source_replaceFVars f)fs)(source_replaceFVars f body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_REPLACE_FVARS;MAP]);;
let SOURCE_FREE_REPLACEMENT_CTOR_SPINE = prove
 (`!e nf fs body S cval env phi f ds dt rho target values.
   source_stripPis nf e=SOME(fs,body) /\ source_fvarRange e<=ds /\ source_bvarBound e=0 /\
   source_freeImages S cval env phi f ds dt rho target ==>
   (source_spineFit S cval env phi target(source_readCtorFields dt nf(source_replaceFVars f e))values <=>
    source_spineFit S cval env phi rho(source_readCtorFields ds nf e)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis fs body=e /\ LENGTH(fs:kexpr list)=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawTelescopeBounds ds 0 fs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS_MK_PIS;SOURCE_READ_CTOR_MK_PIS] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceFVars f)fs)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceFVars f)fs)`] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_MK_PIS;LENGTH_MAP] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;`[]:V list`;`values:V list`]
      SOURCE_FREE_REPLACEMENT_FIELDS_SPINE) THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES]);;
let source_free_replacement_spine_theorems=[
 "SOURCE_FREE_REPLACEMENT_FIELDS_SPINE",SOURCE_FREE_REPLACEMENT_FIELDS_SPINE;
 "SOURCE_REPLACE_FVARS_MK_PIS",SOURCE_REPLACE_FVARS_MK_PIS;
 "SOURCE_FREE_REPLACEMENT_CTOR_SPINE",SOURCE_FREE_REPLACEMENT_CTOR_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FREE REPLACEMENT SPINE VERIFIED] %s\n%!" name)source_free_replacement_spine_theorems;;
