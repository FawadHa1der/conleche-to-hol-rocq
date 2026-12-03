(* Actual generated recursive arguments fit the same normalized product
   path. The proof transports each syntactic domain before using its Pi. *)
open Con_leche;;
open Source_k53_argument_domains;;
open Source_generated_domain_reading;;
open Source_positivity_path_arguments;;
open Source_positivity_scoped_leaf;;
open Source_crest_field_reading;;
open Source_partial_spine;;
open Source_restored_range;;
open Source_restored_normal_closure;;
open Source_reading_bounds;;
let SOURCE_K53_NORMALIZED_ARGUMENT_FIT = prove
 (`!S cval env phi ctx prog d nf leafDepth leaf k f dt rho target walked tele leafR field tail ys result xs.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ leafDepth=d+k /\
   source_partialImages S cval env phi f d dt rho target /\ source_restoreRange d dt f /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   source_stripPis k walked=SOME(tele,leafR) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\
   source_openPisAtFvars k walked dt=SOME(ys,result) /\
   source_spineFit S cval env phi target(source_readFields dt(MAP source_fvarTypeD ys))xs ==>
   source_spineFit S cval env phi rho(source_readCtorFields d k nf)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange nf<=d /\ source_bvarBound nf=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange field<=dt /\ source_bvarBound field=0` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `source_fvarRange(source_replaceFVars f nf)<=dt /\ source_bvarBound(source_replaceFVars f nf)=0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_REPLACE_RESTORE_RANGE THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL[`nf:kexpr`;`f:num->kexpr option`]SOURCE_REPLACE_CLOSED_IMAGES_BOUND) THEN ASM_REWRITE_TAC[]];
      MP_TAC(AP_TERM `\e:kexpr. source_wscoped dt e`(ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf)`)) THEN
      MP_TAC(AP_TERM `\e:kexpr. source_bvarBound e`(ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf)`)) THEN
      ASM_REWRITE_TAC[SOURCE_ERASE_WSCOPED;SOURCE_ERASE_BVAR_BOUND] THEN MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`k:num`;`walked:kexpr`;`tele:kexpr list`;`leafR:kexpr`;`field:kexpr`;`tail:kexpr`;`dt:num`;`ys:kexpr list`;`result:kexpr`]
    SOURCE_K53_ARGUMENT_DOMAINS) THEN ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_readFields dt ds=source_readFields dt(MAP source_fvarTypeD ys)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `source_readFields dt`(ASSUME `MAP source_eraseFVarTys ds=MAP source_eraseFVarTys(MAP source_fvarTypeD ys)`)) THEN
    REWRITE_TAC[SOURCE_READ_FIELDS_ERASE];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields dt k field=source_readFields dt ds` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_DOMAINS_CTOR_FIELDS THEN MAP_EVERY EXISTS_TAC[`walked:kexpr`;`ys:kexpr list`;`result:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields dt k field=source_readCtorFields dt k(source_replaceFVars f nf)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `source_readCtorFields dt k`(ASSUME `source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf)`)) THEN
    REWRITE_TAC[SOURCE_READ_CTOR_ERASE];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;`k:num`]
    SOURCE_POS_PATH_RAW_PREFIX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `body:kexpr` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`nf:kexpr`;`k:num`;`fs:kexpr list`;`body:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`f:num->kexpr option`;`d:num`;`dt:num`;`rho:num->V`;`target:num->V`;`xs:V list`]
    SOURCE_PARTIAL_REPLACEMENT_CTOR_SPINE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_k53_normalized_arguments_theorems=["SOURCE_K53_NORMALIZED_ARGUMENT_FIT",SOURCE_K53_NORMALIZED_ARGUMENT_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 NORMALIZED ARGUMENTS VERIFIED] %s\n%!" name)source_k53_normalized_arguments_theorems;;
