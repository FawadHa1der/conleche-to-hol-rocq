(* Fresh current constructor names and exact prior environment lookups
   identify one complete constructor record across both caller forms. *)
open Con_leche;;
open Source_nf_caller;;
open Source_container_ctor_origins;;
open Source_container_ctor_identity;;
let SOURCE_CTOR_ORIGIN = new_definition
 `source_ctorOrigin env css ca <=> MEM ca(source_flat css) \/
   ?np. Env_find env(cv_name(FST ca))=SOME(CICtor(FST ca)np(SND ca))`;;
let SOURCE_CTOR_ORIGIN_IDENTITY = prove
 (`!env css a b.
   source_keyFunctional(\ca. cv_name(FST ca))(source_flat css) /\
   ALL(\ca. Env_find env(cv_name(FST ca))=NONE)(source_flat css) /\
   source_ctorOrigin env css a /\ source_ctorOrigin env css b /\ cv_name(FST a)=cv_name(FST b) ==>
   a=b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_ORIGIN;SOURCE_KEY_FUNCTIONAL;GSYM ALL_MEM] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[distinctness "option"];
    ASM_MESON_TAC[distinctness "option"];
    SUBGOAL_THEN `FST(a:constant_val#num)=FST b /\ SND a=SND b` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ASM_MESON_TAC[PAIR]]]);;
let SOURCE_NEST_CONTAINER_RECORDED_ORIGIN = prove
 (`!ctx env css n np cs ca. source_ctxFind ctx=Env_find env /\
   source_nestContainer ctx n=SOME(np,cs) /\ MEM ca cs ==> source_ctorOrigin env css ca`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CTOR_ORIGIN] THEN DISJ2_TAC THEN
  MATCH_MP_TAC SOURCE_TARGET_CONTAINER_RECORDED THEN MAP_EVERY EXISTS_TAC[`n:kname`;`np:num`;`cs:(constant_val#num)list`] THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND] THEN
  UNDISCH_TAC `source_nestContainer ctx n=SOME(np,cs)` THEN ASM_REWRITE_TAC[SOURCE_NEST_CONTAINER]);;
let SOURCE_NF_CALLER_CTOR_ORIGIN = prove
 (`!ctx env css rootHoles prog hi us ds names holes cv nf.
   source_ctxFind ctx=Env_find env /\ source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf ==>
   source_ctorOrigin env css(cv,nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf` THEN
  REWRITE_TAC[SOURCE_NF_CALLER] THEN STRIP_TAC THENL
   [REWRITE_TAC[SOURCE_CTOR_ORIGIN] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP FST(grp:(kname#kexpr)list)`;`ctx:source_nest_ctx`;`np:num`;
   `cs:(constant_val#num)list`;`(cv:constant_val,nf:num)`]SOURCE_NEST_GROUP_CTOR_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `actual:num`
   (X_CHOOSE_THEN `local:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC SOURCE_NEST_CONTAINER_RECORDED_ORIGIN THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`name:kname`;`actual:num`;`local:(constant_val#num)list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_NF_CALLER_SELECTED_IDENTITY = prove
 (`!ctx env css rootHoles prog hi us ds names holes cv nf ca.
   source_ctxFind ctx=Env_find env /\ source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf /\
   source_keyFunctional(\ca. cv_name(FST ca))(source_flat css) /\
   ALL(\ca. Env_find env(cv_name(FST ca))=NONE)(source_flat css) /\
   source_ctorOrigin env css ca /\ cv_name cv=cv_name(FST ca) ==>
   (cv,nf)=ca`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTOR_ORIGIN_IDENTITY THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`css:((constant_val#num)list)list`] THEN ASM_REWRITE_TAC[FST] THEN
  MATCH_MP_TAC SOURCE_NF_CALLER_CTOR_ORIGIN THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`rootHoles:kexpr list`;`prog:source_nest_hole list`;
   `hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_ctor_origin_identity_theorems=[
 "SOURCE_CTOR_ORIGIN_IDENTITY",SOURCE_CTOR_ORIGIN_IDENTITY;
 "SOURCE_NEST_CONTAINER_RECORDED_ORIGIN",SOURCE_NEST_CONTAINER_RECORDED_ORIGIN;
 "SOURCE_NF_CALLER_CTOR_ORIGIN",SOURCE_NF_CALLER_CTOR_ORIGIN;
 "SOURCE_NF_CALLER_SELECTED_IDENTITY",SOURCE_NF_CALLER_SELECTED_IDENTITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR ORIGIN IDENTITY VERIFIED] %s\n%!" name)source_ctor_origin_identity_theorems;;
