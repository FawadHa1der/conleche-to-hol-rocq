(* Canonical member replacement preserves the raw constructor field fit
   under concrete member-prefix equations, then the extra hole frame drops
   out of the original parameter-specialized domains. *)
open Con_leche;;
open Source_crest_field_fit;;
let SOURCE_CANON_REPLACED_FIELD_FIT = prove
 (`!names us np e nf fs body extra S cval env phi params xs.
   source_fvarRange e<=np /\ source_bvarBound e=0 /\ source_stripPis nf e=SOME(fs,body) /\
   (!c m. source_findIndex c names=SOME m ==>
     spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra params))
      (list_of_seq(\i. source_consValues extra params((np+LENGTH extra)-1-i))np)=
       source_consValues extra params((np+LENGTH extra)-1-(np+m))) ==>
   (source_spineFit S cval env phi(source_consValues extra params)
      (source_readCtorFields(np+LENGTH extra)nf(source_replaceApps(source_nestCanonSub names us np)0 np e))xs <=>
    source_spineFit S cval env phi params(source_readCtorFields np nf e)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis fs body=e /\ LENGTH(fs:kexpr list)=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawTelescopeBounds np 0 fs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MK_PIS_FIELD_BOUNDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields(np+LENGTH(extra:V list))nf
     (source_replaceApps(source_nestCanonSub names us np)0 np e)=
    source_closedFields(np+LENGTH extra)0(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)fs)` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`)] THEN
    REWRITE_TAC[SOURCE_REPLACE_APPS_MK_PIS] THEN
    MP_TAC(SPECL[`MAP(source_replaceApps(source_nestCanonSub names us np)0 np)fs`;
      `np+LENGTH(extra:V list)`;`source_replaceApps(source_nestCanonSub names us np)0 np body`]SOURCE_READ_CTOR_MK_PIS) THEN
    ASM_REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields np nf e=source_closedFields np 0 fs` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`)] THEN
    MP_TAC(SPECL[`fs:kexpr list`;`np:num`;`body:kexpr`]SOURCE_READ_CTOR_MK_PIS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`names:kname list`;`us:klevel list`;`np:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(extra:V list)(params:num->V)`;
    `np+LENGTH(extra:V list)`]SOURCE_CANONICAL_FIELDS_SPINE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_CLOSED_FIELDS_INSERTED THEN ASM_REWRITE_TAC[]);;
let source_canonical_field_fit_theorems=["SOURCE_CANON_REPLACED_FIELD_FIT",SOURCE_CANON_REPLACED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL FIELD FIT VERIFIED] %s\n%!" name)source_canonical_field_fit_theorems;;
