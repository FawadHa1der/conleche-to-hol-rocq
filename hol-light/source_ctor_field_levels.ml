(* Universe substitution preserves each raw dependent constructor domain.
   The proof exposes the actual stripPis telescope before changing its
   readings, so it never inverts equality of semantic Pi sets. *)
open Con_leche;;
open Source_closed_field_telescope;;
open Source_crest_level_parameters;;
open Source_universe_telescope;;
let SOURCE_CTOR_TELESCOPE_PARAMS = prove
 (`!fs body ks. source_exprParams ks(source_mkPis fs body) <=>
   ALL(source_exprParams ks)fs /\ source_exprParams ks body`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_EXPR_PARAMS;ALL] THEN MESON_TAC[]);;
let SOURCE_FIELDS_SPINE_LEVELS = prove
 (`!fs ks us S cval env phi rho xs. ALL(source_exprParams ks)fs /\ LENGTH ks=LENGTH us ==>
   (source_spineFit S cval env phi rho(MAP(source_instantiateLevels ks us)fs)xs <=>
    source_spineFit S cval env(Level_substFn phi ks us)rho fs xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_SIMP_TAC[MAP;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_INTERP_LEVELS]);;
let SOURCE_CLOSED_FIELDS_EXPR_PARAMS = prove
 (`!fs ks d k. ALL(source_exprParams ks)fs ==>
   ALL(source_exprParams ks)(source_closedFields d k fs)`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL;SOURCE_CLOSED_FIELDS;SOURCE_CLOSE_EXPR_PARAMS]);;
let SOURCE_LEVELS_CLOSED_FIELDS = prove
 (`!fs ks us d k.
   MAP(source_instantiateLevels ks us)(source_closedFields d k fs)=
    source_closedFields d k(MAP(source_instantiateLevels ks us)fs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_LEVELS_CLOSE]);;
let SOURCE_LEVELS_READ_CTOR_FIELDS = prove
 (`!e nf fs body ks us d. source_stripPis nf e=SOME(fs,body) ==>
   source_readCtorFields d nf(source_instantiateLevels ks us e)=
    MAP(source_instantiateLevels ks us)(source_readCtorFields d nf e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`nf:num`;`e:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_LEVELS_MK_PIS;SOURCE_READ_CTOR_MK_PIS] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(MAP(source_instantiateLevels ks us)fs)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `LENGTH(fs:kexpr list)=LENGTH(MAP(source_instantiateLevels ks us)fs)`] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_MK_PIS;SOURCE_LEVELS_CLOSED_FIELDS]);;
let SOURCE_CTOR_SPINE_LEVELS = prove
 (`!e nf fs body ks us d S cval env phi rho xs.
   source_stripPis nf e=SOME(fs,body) /\ source_exprParams ks e /\ LENGTH ks=LENGTH us ==>
   (source_spineFit S cval env phi rho(source_readCtorFields d nf(source_instantiateLevels ks us e))xs <=>
    source_spineFit S cval env(Level_substFn phi ks us)rho(source_readCtorFields d nf e)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`ks:kname list`;`us:klevel list`;`d:num`]
    SOURCE_LEVELS_READ_CTOR_FIELDS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_FIELDS_SPINE_LEVELS THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`nf:num`;`e:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_MK_PIS] THEN MATCH_MP_TAC SOURCE_CLOSED_FIELDS_EXPR_PARAMS THEN
  ASM_MESON_TAC[SOURCE_CTOR_TELESCOPE_PARAMS]);;
let source_ctor_field_levels_theorems=[
 "SOURCE_CTOR_TELESCOPE_PARAMS",SOURCE_CTOR_TELESCOPE_PARAMS;
 "SOURCE_FIELDS_SPINE_LEVELS",SOURCE_FIELDS_SPINE_LEVELS;
 "SOURCE_CLOSED_FIELDS_EXPR_PARAMS",SOURCE_CLOSED_FIELDS_EXPR_PARAMS;
 "SOURCE_LEVELS_CLOSED_FIELDS",SOURCE_LEVELS_CLOSED_FIELDS;
 "SOURCE_LEVELS_READ_CTOR_FIELDS",SOURCE_LEVELS_READ_CTOR_FIELDS;
 "SOURCE_CTOR_SPINE_LEVELS",SOURCE_CTOR_SPINE_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR FIELD LEVELS VERIFIED] %s\n%!" name)source_ctor_field_levels_theorems;;
