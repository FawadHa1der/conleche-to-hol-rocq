(* Exact result-index values of the actual canonical crest. The result head
   loses its matched parameters; index expressions retain their readings. *)
open Con_leche;;
open Source_canonical_index_values;;
open Source_closed_field_telescope;;
open Source_crest_canonical_erasure;;
open Source_erased_return_shape;;
let SOURCE_READ_CTOR_RESULTS_ERASE = prove
 (`!d n e. source_readCtorResults d n(source_eraseFVarTys e)=source_readCtorResults d n e`,
  REWRITE_TAC[SOURCE_READ_CTOR_RESULTS;SOURCE_READ_CTOR_PARTS;SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]);;
let SOURCE_CREST_RETURN_PARTS = prove
 (`!names us ds holes cty crest canonical n fs body d.
   source_boundVariables(APPEND ds holes) /\ source_nestCrest names us ds holes cty=SOME crest /\
   source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME canonical /\ source_stripPis n canonical=SOME(fs,body) ==>
   source_readCtorResults d n crest=
    MAP(source_closeN d n)(getAppArgs(source_replaceApps(source_nestCanonSub names us(LENGTH ds))0(LENGTH ds)
       (source_eraseFVarTys body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
   SOURCE_CREST_ERASED_CANONICAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `opened:kexpr=canonical` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`canonical:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV[GSYM SOURCE_READ_CTOR_RESULTS_ERASE] THEN
  ONCE_REWRITE_TAC[ASSUME `source_eraseFVarTys crest=source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH ds)(source_eraseFVarTys canonical)`] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=canonical`)] THEN
  REWRITE_TAC[SOURCE_ERASE_MK_PIS;SOURCE_REPLACE_APPS_MK_PIS] THEN
  MP_TAC(SPECL[`MAP(source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH ds))(MAP source_eraseFVarTys fs)`;
   `d:num`;`source_replaceApps(source_nestCanonSub names us(LENGTH(ds:kexpr list)))0(LENGTH ds)(source_eraseFVarTys body)`]
    SOURCE_READ_CTOR_RESULT_MK_PIS) THEN ASM_REWRITE_TAC[LENGTH_MAP]);;
let SOURCE_CREST_RETURN_VALUES = prove
 (`!names us ds holes cty crest canonical n fs body d c m S cval env phi rho xs.
   source_boundVariables(APPEND ds holes) /\ source_nestCrest names us ds holes cty=SOME crest /\
   source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME canonical /\ source_stripPis n canonical=SOME(fs,body) /\
   source_returnPrefix(LENGTH ds)body=SOME(c,us) /\ source_findIndex c names=SOME m /\ LENGTH(xs:V list)=n /\
   (!name i. source_findIndex name names=SOME i ==>
    spine_apps S(interp S cval env(EConst name us)phi rho)
     (list_of_seq(\j. rho(d-1-j))(LENGTH ds))=rho(d-1-(LENGTH ds+i))) ==>
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_readCtorResults d n crest)=
   MAP(\a. interp S cval env(source_closeN d n a)phi(source_consValues xs rho))
     (source_drop(LENGTH ds)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`;
   `canonical:kexpr`;`n:num`;`fs:kexpr list`;`body:kexpr`;`d:num`]SOURCE_CREST_RETURN_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF] THEN
  MP_TAC(SPECL[`source_eraseFVarTys body`;`LENGTH(ds:kexpr list)`;`c:kname`;`us:klevel list`;`names:kname list`;`m:num`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`;`xs:V list`]
   SOURCE_CANONICAL_RETURN_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_RETURN_PREFIX;SOURCE_ERASE_APP_ARGS;SOURCE_DROP_MAP;GSYM MAP_o;o_DEF;SOURCE_ERASE_CLOSEN]);;
let source_crest_index_values_theorems=[
 "SOURCE_READ_CTOR_RESULTS_ERASE",SOURCE_READ_CTOR_RESULTS_ERASE;
 "SOURCE_CREST_RETURN_PARTS",SOURCE_CREST_RETURN_PARTS;
 "SOURCE_CREST_RETURN_VALUES",SOURCE_CREST_RETURN_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CREST INDEX VALUES VERIFIED] %s\n%!" name)source_crest_index_values_theorems;;
