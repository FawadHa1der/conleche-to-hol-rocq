(* The actual crest's canonical member substitution preserves each declared
   constructor domain under the installed member-prefix equations. *)
open Con_leche;;
open Source_canonical_field_reading;;
open Source_crest_canonical_erasure;;
open Source_open_fields;;
let SOURCE_READ_CTOR_ERASE = prove
 (`!d n e. source_readCtorFields d n(source_eraseFVarTys e)=source_readCtorFields d n e`,
  REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_PARTS;SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]);;
let SOURCE_OPENED_CTOR_FIELDS = prove
 (`!n e d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readCtorFields d n e=source_readFields d(MAP source_fvarTypeD fvs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d(MAP source_fvarTypeD fvs)`;`source_readAt(d+n)body`]
   SOURCE_READ_CTOR_EXACT) THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_FIELDS_READING] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];MESON_TAC[]]);;
let SOURCE_CREST_FIELD_READING = prove
 (`!names us ds holes cty crest opened n fs body S cval env phi rho d.
   source_boundVariables(APPEND ds holes) /\ source_nestCrest names us ds holes cty=SOME crest /\
   source_instPisWith(source_nestPhs(LENGTH(ds:kexpr list)))cty=SOME opened /\ source_stripPis n opened=SOME(fs,body) /\
   (!c m. source_findIndex c names=SOME m ==>
     spine_apps S(interp S cval env(EConst c us)phi rho)
      (list_of_seq(\i. rho(d-1-i))(LENGTH(ds:kexpr list)))=rho(d-1-(LENGTH(ds:kexpr list)+m))) ==>
   source_fieldsEqual S cval env phi rho(source_readCtorFields d n crest)(source_closedFields d 0 fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
   SOURCE_CREST_ERASED_CANONICAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened':kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `opened':kexpr=opened` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`opened:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readCtorFields d n crest=
   source_closedFields d 0(MAP(source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH(ds:kexpr list)))
    (MAP source_eraseFVarTys fs))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV[GSYM SOURCE_READ_CTOR_ERASE] THEN
    ONCE_REWRITE_TAC[ASSUME `source_eraseFVarTys crest=source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH(ds:kexpr list))(source_eraseFVarTys opened)`] THEN
    ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=opened`)] THEN
    REWRITE_TAC[SOURCE_ERASE_MK_PIS;SOURCE_REPLACE_APPS_MK_PIS] THEN
    MP_TAC(SPECL[`MAP(source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH(ds:kexpr list)))(MAP source_eraseFVarTys fs)`;
     `d:num`;`source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH(ds:kexpr list))(source_eraseFVarTys body)`]
      SOURCE_READ_CTOR_MK_PIS) THEN ASM_REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP source_eraseFVarTys fs`;`names:kname list`;`us:klevel list`;`LENGTH(ds:kexpr list)`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`;`[]:V list`]
   SOURCE_CANONICAL_FIELDS_READING) THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES;SOURCE_CLOSED_FIELDS_ERASE]);;
let source_crest_field_reading_theorems=[
 "SOURCE_READ_CTOR_ERASE",SOURCE_READ_CTOR_ERASE;
 "SOURCE_OPENED_CTOR_FIELDS",SOURCE_OPENED_CTOR_FIELDS;
 "SOURCE_CREST_FIELD_READING",SOURCE_CREST_FIELD_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CREST FIELD READING VERIFIED] %s\n%!" name)source_crest_field_reading_theorems;;
