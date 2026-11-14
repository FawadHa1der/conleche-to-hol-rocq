(* Canonical crest domains agree with the original parameter-specialized
   telescope after removing the concrete member-hole frame. *)
open Con_leche;;
open Source_crest_field_reading;;
open Source_closed_field_weakening;;
open Source_crest_parameters;;
let SOURCE_CREST_RAW_FIELD_FIT = prove
 (`!names us ds holes cty crest opened n fs body extra S cval env phi rho xs.
   source_boundVariables(APPEND ds holes) /\ source_nestCrest names us ds holes cty=SOME crest /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME opened /\ source_stripPis n opened=SOME(fs,body) /\
   (!c m. source_findIndex c names=SOME m ==>
     spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
      (list_of_seq(\i. source_consValues extra rho((LENGTH ds+LENGTH extra)-1-i))(LENGTH ds))=
       source_consValues extra rho((LENGTH ds+LENGTH extra)-1-(LENGTH ds+m))) ==>
   (source_spineFit S cval env phi(source_consValues extra rho)
      (source_readCtorFields(LENGTH ds+LENGTH extra)n crest)xs <=>
    source_spineFit S cval env phi rho(source_readCtorFields(LENGTH ds)n opened)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`opened:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange opened<=LENGTH(ds:kexpr list) /\ source_bvarBound opened=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`] THEN
    ASM_SIMP_TAC[SOURCE_PHS_SCOPED;LE_REFL;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawTelescopeBounds(LENGTH(ds:kexpr list))0 fs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`;
   `opened:kexpr`;`n:num`;`fs:kexpr list`;`body:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `phi:kname->num`;`source_consValues(extra:V list)(rho:num->V)`;`LENGTH(ds:kexpr list)+LENGTH(extra:V list)`]
   SOURCE_CREST_FIELD_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_readCtorFields(LENGTH(ds:kexpr list))n opened=source_closedFields(LENGTH(ds:kexpr list))0 fs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`LENGTH(ds:kexpr list)`;`body:kexpr`]SOURCE_READ_CTOR_MK_PIS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`LENGTH(ds:kexpr list)`;`extra:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_CLOSED_FIELDS_INSERTED) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_FIELDS_EQUAL_SPINE]);;
let source_crest_field_fit_theorems=["SOURCE_CREST_RAW_FIELD_FIT",SOURCE_CREST_RAW_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CREST FIELD FIT VERIFIED] %s\n%!" name)source_crest_field_fit_theorems;;
