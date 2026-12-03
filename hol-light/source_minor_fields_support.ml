(* The checked minor signature resolves its constructor field domains.
   These domains retain their meaning when actual recursor names are added. *)
open Con_leche;;
open Source_reading_name_support;;
open Source_recursive_minor_apply;;
open Source_resolution_fields;;
let SOURCE_MINOR_FIELDS_SUPPORT = prove
 (`!g c x d ty fvs res ws ihs env.
   source_minorTy g c x d=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x d fvs ws)(list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_constsResolve env(source_readAt 0 ty) ==>
   ALL(source_constsResolve env)(source_readFields d(MAP source_fvarTypeD fvs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_MINOR_TYPE_PARTS_EXACT)))SOURCE_MINOR_TYPE_PARTS_EXACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "shape") THEN
  UNDISCH_TAC `source_constsResolve env(source_readAt 0 ty)` THEN
  USE_THEN "shape"(fun th->REWRITE_TAC[th;SOURCE_RESOLVE_READING_TELESCOPE;ALL_APPEND;
    SOURCE_RESOLVE_READ_FIELDS_EXACT]) THEN MESON_TAC[]);;
let SOURCE_RETAINED_RULE_PREFIX_FIT = prove
 (`!S cval env next out phi rho pre fs prefix fields.
   source_retainedNames cval env next out /\
   ALL(source_constsResolve env)(source_readFields 0 pre) /\
   ALL(source_constsResolve env)(source_readFields(LENGTH pre)fs) /\
   source_spineFit S cval env phi rho(source_readFields 0 pre)prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)(source_readFields(LENGTH pre)fs)fields ==>
   source_spineFit S next out phi rho(source_readFields 0(APPEND pre fs))(APPEND prefix fields)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(pre:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields 0(APPEND(pre:kexpr list)fs)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;`rho:num->V`;
    `APPEND(prefix:V list)fields`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_READ_FIELDS_APPEND;ADD_CLAUSES;ALL_APPEND];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[SOURCE_RULE_PREFIX_FIT]]);;
let source_minor_fields_support_theorems=[
 "SOURCE_MINOR_FIELDS_SUPPORT",SOURCE_MINOR_FIELDS_SUPPORT;
 "SOURCE_RETAINED_RULE_PREFIX_FIT",SOURCE_RETAINED_RULE_PREFIX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MINOR FIELDS SUPPORT VERIFIED] %s\n%!" name)source_minor_fields_support_theorems;;
