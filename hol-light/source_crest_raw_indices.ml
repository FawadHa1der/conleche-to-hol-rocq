(* The canonical crest and the original raw constructor have the same
   index values after removing only temporary member-hole slots. *)
open Con_leche;;
open Source_crest_index_values;;
open Source_canonical_result_values;;
open Source_result_frame_values;;
open Source_crest_parameters;;
let SOURCE_CREST_RAW_INDEX_VALUES = prove
 (`!names us ds holes cty crest canonical nf cfs result ps raw fs body name rawUs m hi extra xs S cval env phi rho.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes cty=SOME crest /\
   source_instPisWith(source_nestPhs(LENGTH ds))cty=SOME canonical /\
   source_stripPis nf canonical=SOME(cfs,result) /\ source_returnPrefix(LENGTH ds)result=SOME(name,us) /\
   source_findIndex name names=SOME m /\ source_stripPis(LENGTH ds)cty=SOME(ps,raw) /\
   source_stripPis nf raw=SOME(fs,body) /\ getAppFn body=EConst name rawUs /\
   hi=LENGTH ds+LENGTH extra /\ LENGTH(xs:V list)=nf /\
   (!c i. source_findIndex c names=SOME i ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\j. source_consValues extra rho(hi-1-j))(LENGTH ds))=
       source_consValues extra rho(hi-1-(LENGTH ds+i))) ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues extra rho)))(source_readCtorResults hi nf crest)=
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_drop(LENGTH ds)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange canonical<=LENGTH(ds:kexpr list) /\ source_bvarBound canonical=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`] THEN
    ASM_SIMP_TAC[LE_0;SOURCE_PHS_SCOPED;LE_REFL];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`canonical:kexpr`;`cfs:kexpr list`;`result:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange result<=LENGTH(ds:kexpr list) /\ source_bvarBound result<=nf` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`cfs:kexpr list`;`result:kexpr`;`LENGTH(ds:kexpr list)`;`0`]SOURCE_MK_PIS_RESULT_BOUNDS) THEN
    ASM_REWRITE_TAC[LE_0;ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`;
   `canonical:kexpr`;`nf:num`;`cfs:kexpr list`;`result:kexpr`;`hi:num`;`name:kname`;`m:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(extra:V list)(rho:num->V)`;`xs:V list`]
   SOURCE_CREST_RETURN_VALUES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`result:kexpr`;`LENGTH(ds:kexpr list)`;`LENGTH(ds:kexpr list)`;`extra:V list`;`xs:V list`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_INSERTED_RETURN_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_readCtorResults(LENGTH(ds:kexpr list))nf canonical=MAP(source_closeN(LENGTH ds)nf)(getAppArgs result)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`cfs:kexpr list`;`LENGTH(ds:kexpr list)`;`result:kexpr`]SOURCE_READ_CTOR_RESULT_MK_PIS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`cty:kexpr`;`LENGTH(ds:kexpr list)`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;
   `canonical:kexpr`;`name:kname`;`rawUs:klevel list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`xs:V list`]SOURCE_CANONICAL_RAW_INDEX_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_DROP_MAP;GSYM MAP_o;o_DEF] THEN ASM_MESON_TAC[]);;
let source_crest_raw_indices_theorems=[
 "SOURCE_CREST_RAW_INDEX_VALUES",SOURCE_CREST_RAW_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CREST RAW INDICES VERIFIED] %s\n%!" name)source_crest_raw_indices_theorems;;
