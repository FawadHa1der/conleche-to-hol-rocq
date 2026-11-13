(* Canonical crest reading is the raw parameter-specialized signature once
   the concrete installed-former prefix equations are supplied. *)
open Con_leche;;
open Source_prefix_reading;;
open Source_crest_canonical_erasure;;
open Source_hole_satisfaction;;
open Source_parameter_specialization;;
let SOURCE_SCOPED_HOLE_LIFT_READ = prove
 (`!d ty extra S cval env phi rho. source_fvarRange ty<=d /\ source_bvarBound ty=0 ==>
   interp S cval env(source_readAt(d+LENGTH extra)ty)phi(source_consValues extra rho)=
    interp S cval env(source_readAt d ty)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_ADD;LE_0;INTERP_LIFTN;SOURCE_SHIFT_CONS_VALUES]);;
let SOURCE_READ_ERASURE = prove
 (`!d e. source_readAt d(source_eraseFVarTys e)=source_readAt d e`,
  REWRITE_TAC[SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]);;
let SOURCE_CREST_TYPE_READING = prove
 (`!names us ds holes cty crest extra S cval env phi rho.
   source_boundVariables(APPEND ds holes) /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest names us ds holes cty=SOME crest /\
   (!c m. source_findIndex c names=SOME m ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\i. source_consValues extra rho((LENGTH ds+LENGTH extra)-1-i))(LENGTH ds))=
     source_consValues extra rho((LENGTH ds+LENGTH extra)-1-(LENGTH ds+m))) ==>
   ?opened. source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME opened /\
    interp S cval env(source_readAt(LENGTH ds+LENGTH extra)crest)phi(source_consValues extra rho)=
     interp S cval env(source_readAt(LENGTH ds)opened)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
    SOURCE_CREST_ERASED_CANONICAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC) THEN EXISTS_TAC `opened:kexpr` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_fvarRange opened<=LENGTH(ds:kexpr list) /\ source_bvarBound opened=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`] THEN
    ASM_SIMP_TAC[SOURCE_PHS_SCOPED;LE_REFL;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt(LENGTH(ds:kexpr list)+LENGTH(extra:V list))crest=
    source_readAt(LENGTH ds+LENGTH extra)(source_replaceApps(source_nestCanonSub names us(LENGTH ds))0(LENGTH ds)
      (source_eraseFVarTys opened))` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN GEN_REWRITE_TAC LAND_CONV[GSYM SOURCE_ERASE_CLOSEN] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`LENGTH(ds:kexpr list)`;`source_eraseFVarTys opened`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(extra:V list)(rho:num->V)`;`LENGTH(ds:kexpr list)+LENGTH(extra:V list)`]
     SOURCE_CANONICAL_APPS_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `[]:V list`) THEN
  REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES;GSYM SOURCE_READ_AT] THEN
  REWRITE_TAC[SOURCE_READ_ERASURE] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_SCOPED_HOLE_LIFT_READ THEN ASM_REWRITE_TAC[]);;
let SOURCE_CREST_RAW_TAIL_READING = prove
 (`!names us ds holes cty crest extra S cval env phi rho vars tail fs rest.
   source_boundVariables(APPEND ds holes) /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest names us ds holes cty=SOME crest /\
   source_openPisAtFvars(LENGTH ds)cty 0=SOME(vars,tail) /\ source_stripPis(LENGTH ds)cty=SOME(fs,rest) /\
   (!c m. source_findIndex c names=SOME m ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\i. source_consValues extra rho((LENGTH ds+LENGTH extra)-1-i))(LENGTH ds))=
     source_consValues extra rho((LENGTH ds+LENGTH extra)-1-(LENGTH ds+m))) ==>
   interp S cval env(source_readAt(LENGTH ds+LENGTH extra)crest)phi(source_consValues extra rho)=
    interp S cval env rest phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`;
    `extra:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_CREST_TYPE_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_boundVariables vars /\ LENGTH(vars:kexpr list)=LENGTH(ds:kexpr list) /\
    source_instPisWith vars cty=SOME tail` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_OPEN_BINDINGS;SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_PIS_SPECIALIZE];ALL_TAC] THEN
  MP_TAC(SPECL[`vars:kexpr list`;`cty:kexpr`;`tail:kexpr`]SOURCE_CANONICAL_SPECIALIZED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `opened=source_eraseFVarTys tail` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt(LENGTH(ds:kexpr list))tail=rest` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PARAMETER_CONTEXT];ASM_REWRITE_TAC[SOURCE_READ_ERASURE]]);;
let source_crest_type_reading_theorems=[
 "SOURCE_SCOPED_HOLE_LIFT_READ",SOURCE_SCOPED_HOLE_LIFT_READ;
 "SOURCE_READ_ERASURE",SOURCE_READ_ERASURE;
 "SOURCE_CREST_TYPE_READING",SOURCE_CREST_TYPE_READING;
 "SOURCE_CREST_RAW_TAIL_READING",SOURCE_CREST_RAW_TAIL_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST TYPE READING VERIFIED] %s\n%!" name)source_crest_type_reading_theorems;;
