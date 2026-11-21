(* Canonical member replacement removes the checked parameter prefix and
   preserves every remaining return-index value at the actual hole frame. *)
open Con_leche;;
open Source_canonical_field_fit;;
open Source_canonical_index_values;;
open Source_result_frame_values;;
open Source_raw_result_values;;
let SOURCE_CANON_REPLACED_RESULT_VALUES = prove
 (`!names us np e nf fs body extra S cval env phi params xs c m.
   source_fvarRange e<=np /\ source_bvarBound e=0 /\ source_stripPis nf e=SOME(fs,body) /\
   LENGTH(xs:V list)=nf /\ source_returnPrefix np body=SOME(c,us) /\ source_findIndex c names=SOME m /\
   (!name i. source_findIndex name names=SOME i ==>
     spine_apps S(interp S cval env(EConst name us)phi(source_consValues extra params))
      (list_of_seq(\j. source_consValues extra params((np+LENGTH extra)-1-j))np)=
       source_consValues extra params((np+LENGTH extra)-1-(np+i))) ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues extra params)))
    (source_readCtorResults(np+LENGTH extra)nf(source_replaceApps(source_nestCanonSub names us np)0 np e))=
   MAP(\a. interp S cval env a phi(source_consValues xs params))
    (source_drop np(source_readCtorResults np nf e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis fs body=e /\ LENGTH(fs:kexpr list)=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange body<=np /\ source_bvarBound body<=LENGTH(xs:V list)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`body:kexpr`;`np:num`;`0`]SOURCE_MK_PIS_RESULT_BOUNDS) THEN
    ASM_REWRITE_TAC[LE_REFL;ADD_CLAUSES];ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=e`);GSYM(ASSUME `LENGTH(fs:kexpr list)=nf`)] THEN
  REWRITE_TAC[SOURCE_REPLACE_APPS_MK_PIS;SOURCE_READ_CTOR_RESULT_MK_PIS] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)fs)`
    ASSUME_TAC THENL [REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `LENGTH(fs:kexpr list)=LENGTH(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)fs)`] THEN
  REWRITE_TAC[SOURCE_READ_CTOR_RESULT_MK_PIS;LENGTH_MAP;SOURCE_DROP_MAP;GSYM MAP_o;o_DEF] THEN
  MP_TAC(SPECL[`body:kexpr`;`np:num`;`c:kname`;`us:klevel list`;`names:kname list`;`m:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues(extra:V list)params`;`np+LENGTH(extra:V list)`;`xs:V list`]SOURCE_CANONICAL_RETURN_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ASSUME `LENGTH(xs:V list)=nf`)] THEN
  MATCH_MP_TAC SOURCE_INSERTED_RETURN_VALUES THEN ASM_REWRITE_TAC[]);;
let source_canonical_replaced_results_theorems=["SOURCE_CANON_REPLACED_RESULT_VALUES",SOURCE_CANON_REPLACED_RESULT_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL REPLACED RESULTS VERIFIED] %s\n%!" name)source_canonical_replaced_results_theorems;;
