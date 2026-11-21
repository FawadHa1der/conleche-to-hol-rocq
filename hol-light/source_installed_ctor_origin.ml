(* The exact current/prior constructor origins become ordinary lookups
   in the actual constructor-installed generation environment. *)
open Con_leche;;
open Source_ctor_origin_identity;;
open Source_ctor_installed_values;;
open Source_resolution_lookup_growth;;
let SOURCE_CTOR_ORIGIN_INSTALLED = prove
 (`!env css np ca.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_flat css)) /\
   ALL(\c. Env_find env(cv_name(FST c))=NONE)(source_flat css) /\
   source_ctorOrigin env css ca ==>
   ?actual. Env_find(source_consBlockCtors np css env)(cv_name(FST ca))=
    SOME(CICtor(FST ca)actual(SND ca))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_ORIGIN;SOURCE_BLOCK_CTORS_FLAT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
   [EXISTS_TAC `np:num` THEN MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN
    ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `actual:num` ASSUME_TAC) THEN EXISTS_TAC `actual:num` THEN
  SUBGOAL_THEN `source_lookupGrowth env(source_consSumCtors np(source_flat css)env)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_SUM_CTORS_LOOKUP_GROWTH THEN ASM_REWRITE_TAC[SOURCE_LOOKUP_GROWTH];
    REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN ASM_MESON_TAC[]]);;
let SOURCE_INSTALLED_CTOR_ORIGIN_IDENTITY = prove
 (`!env css np ca cv count nf.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_flat css)) /\
   ALL(\c. Env_find env(cv_name(FST c))=NONE)(source_flat css) /\
   source_ctorOrigin env css ca /\
   Env_find(source_consBlockCtors np css env)(cv_name(FST ca))=SOME(CICtor cv count nf) ==>
   ca=(cv,nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`css:((constant_val#num)list)list`;`np:num`;`ca:constant_val#num`]
    SOURCE_CTOR_ORIGIN_INSTALLED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `actual:num`) THEN
  SUBGOAL_THEN `FST(ca:constant_val#num)=cv /\ SND ca=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ASM_MESON_TAC[PAIR]]);;
let source_installed_ctor_origin_theorems=[
 "SOURCE_CTOR_ORIGIN_INSTALLED",SOURCE_CTOR_ORIGIN_INSTALLED;
 "SOURCE_INSTALLED_CTOR_ORIGIN_IDENTITY",SOURCE_INSTALLED_CTOR_ORIGIN_IDENTITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INSTALLED CTOR ORIGIN VERIFIED] %s\n%!" name)source_installed_ctor_origin_theorems;;
