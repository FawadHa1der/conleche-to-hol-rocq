(* Pointwise free-variable replacement preserves each dependent domain's
   payload-universe bound along every fitted prefix. *)
open Con_leche;;
open Source_free_replacement_spine;;
open Source_field_bounds_transport;;
let SOURCE_FREE_REPLACEMENT_FIELDS_BOUNDS = prove
 (`!fs S cval env phi f ds dt rho target prefix w.
   source_rawTelescopeBounds ds(LENGTH prefix)fs /\
   source_freeImages S cval env phi f ds dt rho target ==>
   (source_fieldBounds S cval env phi(source_consValues prefix target)w
     (source_closedFields dt(LENGTH prefix)(MAP(source_replaceFVars f)fs)) <=>
    source_fieldBounds S cval env phi(source_consValues prefix rho)w
     (source_closedFields ds(LENGTH prefix)fs))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_FIELD_BOUNDS];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "tail_ih") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS] THEN STRIP_TAC THEN
  REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_FIELD_BOUNDS] THEN
  SUBGOAL_THEN
   `interp S cval env(source_closeN dt(LENGTH prefix)(source_replaceFVars f h))phi(source_consValues prefix target)=
    interp S cval env(source_closeN ds(LENGTH prefix)h)phi(source_consValues prefix rho)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FREE_REPLACEMENT_READING THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. source_fieldBounds S cval env phi(vpush x(source_consValues prefix target))w
     (source_closedFields dt(SUC(LENGTH prefix))(MAP(source_replaceFVars f)t)) <=>
    source_fieldBounds S cval env phi(vpush x(source_consValues prefix rho))w
     (source_closedFields ds(SUC(LENGTH prefix))t)` ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN
    USE_THEN "tail_ih"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `phi:kname->num`;`f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;
      `APPEND(prefix:V list)[x]`;`w:num`]) THEN
    REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];
    ASM_REWRITE_TAC[]]);;
let SOURCE_FREE_REPLACEMENT_CTOR_BOUNDS = prove
 (`!e nf fs body S cval env phi f ds dt rho target w.
   source_stripPis nf e=SOME(fs,body) /\ source_fvarRange e<=ds /\ source_bvarBound e=0 /\
   source_freeImages S cval env phi f ds dt rho target ==>
   (source_fieldBounds S cval env phi target w(source_readCtorFields dt nf(source_replaceFVars f e)) <=>
    source_fieldBounds S cval env phi rho w(source_readCtorFields ds nf e))`,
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
    `f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;`[]:V list`;`w:num`]
      SOURCE_FREE_REPLACEMENT_FIELDS_BOUNDS) THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES]);;
let source_free_replacement_bounds_theorems=[
 "SOURCE_FREE_REPLACEMENT_FIELDS_BOUNDS",SOURCE_FREE_REPLACEMENT_FIELDS_BOUNDS;
 "SOURCE_FREE_REPLACEMENT_CTOR_BOUNDS",SOURCE_FREE_REPLACEMENT_CTOR_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FREE REPLACEMENT BOUNDS VERIFIED] %s\n%!" name)source_free_replacement_bounds_theorems;;
