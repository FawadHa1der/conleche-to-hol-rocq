(* Canonical placeholders recover exactly the existing parameter valuation.
   Raw result indices ignore both temporary holes and the lower prefix tail. *)
open Con_leche;;
open Source_declared_index_values;;
open Source_canonical_raw_fields;;
open Source_raw_field_base;;
open Source_crest_parameters;;
let SOURCE_RAW_RETURN_VALUES_AGREE = prove
 (`!e n fields np S cval env phi rho rho'. source_fvarRange e=0 /\
   source_bvarBound e<=n+LENGTH(fields:V list) /\ (!i. i<n ==> rho i=rho' i) ==>
   MAP(\a. interp S cval env a phi(source_consValues fields rho))(source_drop np(getAppArgs e))=
   MAP(\a. interp S cval env a phi(source_consValues fields rho'))(source_drop np(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM a(getAppArgs e)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_TAKE_DROP;MEM_APPEND];ALL_TAC] THEN
  MATCH_MP_TAC INTERP_CLOSED THEN EXISTS_TAC `n+LENGTH(fields:V list)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN
    MP_TAC(SPECL[`e:kexpr`;`0`]SOURCE_APP_ARGS_RANGE) THEN
    MP_TAC(SPECL[`e:kexpr`;`n+LENGTH(fields:V list)`]SOURCE_APP_ARGS_BVAR_BOUND) THEN
    ASM_REWRITE_TAC[LE_0] THEN ASM_MESON_TAC[ALL_MEM;LE];
    MATCH_MP_TAC SOURCE_CONS_AGREE_BELOW THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CANONICAL_RAW_INDEX_VALUES = prove
 (`!cty n ps raw nf fs body canonical name us S cval env phi rho xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_stripPis n cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith(source_nestPhs n)cty=SOME canonical /\ getAppFn body=EConst name us /\ LENGTH(xs:V list)=nf ==>
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_drop n(source_readCtorResults n nf canonical))=
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_drop n(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cty:kexpr`;`n:num`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`]
   SOURCE_STRIPPED_RAW_RESULT_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_nestPhs n`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;
   `canonical:kexpr`;`n:num`;`name:kname`;`us:klevel list`;`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`rho:num->V`;`xs:V list`]SOURCE_SPECIALIZED_RAW_INDEX_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_NEST_PHS;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  ANTS_TAC THENL [REWRITE_TAC[GSYM SOURCE_NEST_PHS] THEN MATCH_MP_TAC SOURCE_PHS_SCOPED THEN REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_NEST_PHS] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`body:kexpr`;`n:num`;`xs:V list`;`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;
   `source_consValues(MAP(\a. interp S cval env(source_readAt n a)phi rho)(source_nestPhs n))rho`;`rho:num->V`]
    SOURCE_RAW_RETURN_VALUES_AGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CANONICAL_PARAMETER_PREFIX];ASM_MESON_TAC[]]);;
let source_canonical_result_values_theorems=[
 "SOURCE_RAW_RETURN_VALUES_AGREE",SOURCE_RAW_RETURN_VALUES_AGREE;
 "SOURCE_CANONICAL_RAW_INDEX_VALUES",SOURCE_CANONICAL_RAW_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL RESULT VALUES VERIFIED] %s\n%!" name)source_canonical_result_values_theorems;;
