(* The canonical placeholder specialization reads the same raw constructor
   fields at the original parameter frame. Actual generated arguments can
   therefore be attached without changing the stored telescope. *)
open Con_leche;;
open Source_specialized_raw_fields;;
open Source_ctor_entry_keys;;
open Source_hole_closing;;
open Source_member_holes;;
let SOURCE_CANONICAL_PARAMETER_VALUES = prove
 (`!n S cval env phi rho.
   MAP(\a. interp S cval env(source_readAt n a)phi rho)(source_nestPhs n)=
    list_of_seq(\i. rho(n-1-i))n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LIST_EQ;SOURCE_NEST_PHS;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ;
   SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES]);;
let SOURCE_CANONICAL_PARAMETER_PREFIX = prove
 (`!n S cval env phi rho base i. i<n ==>
   source_consValues(MAP(\a. interp S cval env(source_readAt n a)phi rho)(source_nestPhs n))base i=rho i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CANONICAL_PARAMETER_VALUES] THEN
  MP_TAC(SPECL[`n:num`;`\j. (rho:num->V)(n-1-j)`;`base:num->V`;`n-1-i`]SOURCE_CONS_VALUES_SEQ) THEN
  ASM_SIMP_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX]);;
let SOURCE_CANONICAL_RAW_FIELDS_FIT = prove
 (`!n cty ps raw nf fs body canonical S cval env phi rho xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_stripPis n cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith(source_nestPhs n)cty=SOME canonical ==>
   (source_spineFit S cval env phi rho(source_readCtorFields n nf canonical)xs <=>
    source_spineFit S cval env phi rho fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_nestPhs n)=n` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_PHS;LENGTH_MAP;LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
  MP_TAC(SPECL[`source_nestPhs n`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;
   `canonical:kexpr`;`nf:num`;`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`xs:V list`]SOURCE_SPECIALIZED_RAW_FIELDS_FIT) THEN
  ASM_SIMP_TAC[SOURCE_PHS_SCOPED;LE_REFL] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL[`cty:kexpr`;`n:num`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`]
   SOURCE_STRIPPED_RAW_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_consValues(MAP(\a. interp S cval env(source_readAt n a)phi rho)(source_nestPhs n))rho`;
   `rho:num->V`]SOURCE_RAW_FIELDS_AGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CANONICAL_PARAMETER_PREFIX];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN ASM_REWRITE_TAC[]);;
let source_canonical_raw_fields_theorems=[
 "SOURCE_CANONICAL_PARAMETER_VALUES",SOURCE_CANONICAL_PARAMETER_VALUES;
 "SOURCE_CANONICAL_PARAMETER_PREFIX",SOURCE_CANONICAL_PARAMETER_PREFIX;
 "SOURCE_CANONICAL_RAW_FIELDS_FIT",SOURCE_CANONICAL_RAW_FIELDS_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL RAW FIELDS VERIFIED] %s\n%!" name)source_canonical_raw_fields_theorems;;
