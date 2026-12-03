(* Canonical opening at the actual universe instance preserves the
   original literal field telescope and its exact dependent fits. *)
open Con_leche;;
open Source_canonical_raw_fields;;
open Source_ctor_field_levels;;
let SOURCE_LITERAL_CANONICAL_FIELD_FIT = prove
 (`!ps fs body ks us opened S cval env phi rho xs.
   source_fvarRange(source_mkPis(APPEND ps fs)body)=0 /\
   source_bvarBound(source_mkPis(APPEND ps fs)body)=0 /\
   source_exprParams ks(source_mkPis(APPEND ps fs)body) /\ LENGTH ks=LENGTH us /\
   source_instPisWith(source_nestPhs(LENGTH ps))(source_instantiateLevels ks us(source_mkPis(APPEND ps fs)body))=SOME opened ==>
   (source_spineFit S cval env phi rho(source_readCtorFields(LENGTH ps)(LENGTH fs)opened)xs <=>
    source_spineFit S cval env(Level_substFn phi ks us)rho fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_stripPis(LENGTH ps)(source_instantiateLevels ks us(source_mkPis(APPEND ps fs)body))=
    SOME(MAP(source_instantiateLevels ks us)ps,
      source_mkPis(MAP(source_instantiateLevels ks us)fs)(source_instantiateLevels ks us body))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LEVELS_MK_PIS;MAP_APPEND;SOURCE_MK_PIS_APPEND] THEN
    MP_TAC(SPECL[`MAP(source_instantiateLevels ks us)(ps:kexpr list)`;
      `source_mkPis(MAP(source_instantiateLevels ks us)fs)(source_instantiateLevels ks us body)`]SOURCE_STRIP_MK_PIS) THEN
    REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_stripPis(LENGTH fs)(source_mkPis(MAP(source_instantiateLevels ks us)fs)
    (source_instantiateLevels ks us body))=SOME(MAP(source_instantiateLevels ks us)fs,source_instantiateLevels ks us body)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP(source_instantiateLevels ks us)(fs:kexpr list)`;`source_instantiateLevels ks us body`]
      SOURCE_STRIP_MK_PIS) THEN REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(SPECL[`LENGTH(ps:kexpr list)`;`source_instantiateLevels ks us(source_mkPis(APPEND ps fs)body)`;
    `MAP(source_instantiateLevels ks us)(ps:kexpr list)`;
    `source_mkPis(MAP(source_instantiateLevels ks us)fs)(source_instantiateLevels ks us body)`;
    `LENGTH(fs:kexpr list)`;`MAP(source_instantiateLevels ks us)(fs:kexpr list)`;
    `source_instantiateLevels ks us body`;`opened:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_CANONICAL_RAW_FIELDS_FIT) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_FIELDS_SPINE_LEVELS THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_exprParams ks(source_mkPis(APPEND ps fs)body)` THEN
  REWRITE_TAC[SOURCE_CTOR_TELESCOPE_PARAMS;ALL_APPEND] THEN MESON_TAC[]);;
let source_literal_canonical_fields_theorems=["SOURCE_LITERAL_CANONICAL_FIELD_FIT",SOURCE_LITERAL_CANONICAL_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LITERAL CANONICAL FIELDS VERIFIED] %s\n%!" name)source_literal_canonical_fields_theorems;;
