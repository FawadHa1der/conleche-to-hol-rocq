(* Every executed generated signature check resolves the common prefix.
   A selected declaration is enough; no semantic inhabitant is needed. *)
open Con_leche;;
open Source_reading_name_support;;
open Source_resolution_rec_checks;;
open Source_rec_callee_position;;
let SOURCE_CHECKED_RECURSOR_PREFIX_SUPPORT = prove
 (`!r env g k rc incoming c cv. source_classRecTyOk r env g k rc incoming c=INR cv ==>
   ALL(source_constsResolve env)(source_readFields 0(source_genPrefix g))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
    `incoming:constant_val`;`c:num`;`cv:constant_val`]SOURCE_CLASS_REC_TY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve env(source_readAt 0(cv_type cv))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_REC_TYPE_RESOLVED;SOURCE_RESOLVE_READ_AT];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`cv_type cv`]SOURCE_GEN_REC_TY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `source_constsResolve env(source_readAt 0(cv_type cv))` THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVE_READING_TELESCOPE;ALL_APPEND;SOURCE_RESOLVE_READ_FIELDS_EXACT] THEN MESON_TAC[]);;
let SOURCE_CHECKED_RECURSORS_PREFIX_SUPPORT = prove
 (`!rcs r env g k incoming classes gens j.
   source_classRecTysOk r env g k rcs incoming classes=INR gens /\ j<LENGTH gens ==>
   ALL(source_constsResolve env)(source_readFields 0(source_genPrefix g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`rcs:source_rec_shape list`;`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;
    `incoming:constant_val list`;`classes:num list`;`gens:constant_val list`;`j:num`;`EL j(gens:constant_val list)`]
    SOURCE_CLASS_REC_TYPES_INDEX) THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC SOURCE_CHECKED_RECURSOR_PREFIX_SUPPORT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`k:num`;`rc:source_rec_shape`;`cv:constant_val`;`c:num`;`EL j(gens:constant_val list)`] THEN
  ASM_REWRITE_TAC[]);;
let source_checked_prefix_support_theorems=[
 "SOURCE_CHECKED_RECURSOR_PREFIX_SUPPORT",SOURCE_CHECKED_RECURSOR_PREFIX_SUPPORT;
 "SOURCE_CHECKED_RECURSORS_PREFIX_SUPPORT",SOURCE_CHECKED_RECURSORS_PREFIX_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED PREFIX SUPPORT VERIFIED] %s\n%!" name)source_checked_prefix_support_theorems;;
