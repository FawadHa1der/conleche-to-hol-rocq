(* The checked raw return guard determines the canonical member-hole head
   at every universe instance. No semantic result-shape premise is used. *)
open Con_leche;;
open Source_universe_ctor_metadata;;
open Source_canonical_return_head;;
open Source_canonical_field_reading;;
let SOURCE_CANON_CTOR_RESULT_HEAD = prove
 (`!support name np ni cv nf us names m canon fs body.
   source_ctorReturnChecked support name(cv_lparams cv)np ni cv nf /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_nameNodup(cv_lparams cv) /\ LENGTH us=LENGTH(cv_lparams cv) /\
   source_findIndex name names=SOME m /\
   source_nestCanonCrest names us np(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canon /\
   source_stripPis nf canon=SOME(fs,body) ==>
   getAppFn body=EFVar(np+m)(ESort LZero)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`np:num`;`ni:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
    SOURCE_INSTANTIATED_CTOR_INDEX_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `rfs:kexpr list`
    (X_CHOOSE_THEN `rbody:kexpr`(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `ofs:kexpr list`
      (X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `canon=source_replaceApps(source_nestCanonSub names us np)0 np opened` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nestCanonCrest names us np(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canon` THEN
    ASM_REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`opened:kexpr`;`ofs:kexpr list`;`result:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_stripPis nf canon=
    SOME(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)ofs,
      source_replaceApps(source_nestCanonSub names us np)0 np result)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `canon=source_replaceApps(source_nestCanonSub names us np)0 np opened`] THEN
    ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis ofs result=opened`);GSYM(ASSUME `LENGTH(ofs:kexpr list)=nf`)] THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS_MK_PIS] THEN
    SUBGOAL_THEN `LENGTH(ofs:kexpr list)=LENGTH(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)ofs)` SUBST1_TAC THENL
     [REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[SOURCE_STRIP_MK_PIS]];ALL_TAC] THEN
  SUBGOAL_THEN `body=source_replaceApps(source_nestCanonSub names us np)0 np result` SUBST1_TAC THENL
   [MP_TAC(TRANS(SYM(ASSUME `source_stripPis nf canon=SOME(fs,body)`))
      (ASSUME `source_stripPis nf canon=SOME(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)ofs,
       source_replaceApps(source_nestCanonSub names us np)0 np result)`)) THEN
    REWRITE_TAC[injectivity "option";PAIR_EQ] THEN MESON_TAC[];
    MP_TAC(SPECL[`result:kexpr`;`np:num`;`name:kname`;`us:klevel list`;`names:kname list`;`m:num`]
      SOURCE_CANONICAL_RETURN_SHAPE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let source_canonical_ctor_head_theorems=[
 "SOURCE_CANON_CTOR_RESULT_HEAD",SOURCE_CANON_CTOR_RESULT_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL CTOR HEAD VERIFIED] %s\n%!" name)source_canonical_ctor_head_theorems;;
