(* Actual successful K.53 execution supplies the restored named or saved
   hole key comparison. Its parameter count follows from the executed
   class check, rather than from semantic equality of parameter values. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_shift_bulk;;
open Source_canonical_return_head;;
open Source_k53_opened_class_match;;
open Source_target_params;;
open Source_erased_return_shape;;
open Source_hole_restored_arity;;
open Source_graph_recursor_value;;
let SOURCE_K53_RESTORED_NAMED_KEY = prove
 (`!r env p tys major tele majDom field walked dt ys result actual f leaf name levels.
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_instPisWith ys field=SOME actual /\
   source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars f leaf) /\
   getAppFn leaf=EConst name levels ==>
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    levels(MAP(source_replaceFVars f)(source_take(LENGTH(source_majorArgs major))(getAppArgs leaf)))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
   `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`;`walked:kexpr`;`dt:num`;`ys:kexpr list`;`result:kexpr`;
   `actual:kexpr`;`source_replaceFVars f leaf`]SOURCE_K53_OPENED_CLASS_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`
   (X_CHOOSE_THEN `majorLevels:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_replaceFVars f leaf=mkAppN(EConst name levels)(MAP(source_replaceFVars f)(getAppArgs leaf))`
   ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS];ALL_TAC] THEN
  SUBGOAL_THEN `(name:kname)=n /\ (levels:klevel list)=us` STRIP_ASSUME_TAC THENL
   [MP_TAC(AP_TERM `getAppFn`(ASSUME `source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst n us)
      (APPEND(MAP source_eraseFVarTys params)
       (MAP source_eraseFVarTys(source_drop(source_majorNumParams major)(getAppArgs result))))`)) THEN
    REWRITE_TAC[ASSUME `source_replaceFVars f leaf=mkAppN(EConst name levels)(MAP(source_replaceFVars f)(getAppArgs leaf))`;
     SOURCE_ERASE_APP_HEAD;SOURCE_MKAPPN_HEAD;getAppFn;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;injectivity "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_majorArgs major)=LENGTH(params:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners major`;
     `source_majorLevels major`;`source_majorArgs major`;`us:klevel list`;`params:kexpr list`]SOURCE_TARGET_CLASS_MATCH_LEVELS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(levels:klevel list)=us`;
   ASSUME `LENGTH(source_majorArgs major)=LENGTH(params:kexpr list)`] THEN
  ACCEPT_TAC(REWRITE_RULE[
   ASSUME `source_replaceFVars f leaf=mkAppN(EConst name levels)(MAP(source_replaceFVars f)(getAppArgs leaf))`;
   SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;SOURCE_TAKE_MAP]
   (ASSUME `source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
     us(source_take(LENGTH(params:kexpr list))(getAppArgs(source_replaceFVars f leaf)))=INR T`)));;
let SOURCE_K53_RESTORED_HOLE_KEY = prove
 (`!r env p tys major tele majDom field walked dt ys result actual f leaf slot ty name levels saved.
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_instPisWith ys field=SOME actual /\
   source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars f leaf) /\
   getAppFn leaf=EFVar slot ty /\ f slot=SOME(mkAppN(EConst name levels)saved) /\
   LENGTH saved=LENGTH(source_majorArgs major) ==>
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    levels saved=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
   `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`;`walked:kexpr`;`dt:num`;`ys:kexpr list`;`result:kexpr`;
   `actual:kexpr`;`source_replaceFVars f leaf`]SOURCE_K53_OPENED_CLASS_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`
   (X_CHOOSE_THEN `majorLevels:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_replaceFVars f leaf=mkAppN(EConst name levels)
    (APPEND saved(MAP(source_replaceFVars f)(getAppArgs leaf)))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;MKAPPN_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `(name:kname)=n /\ (levels:klevel list)=us` STRIP_ASSUME_TAC THENL
   [MP_TAC(AP_TERM `getAppFn`(ASSUME `source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst n us)
      (APPEND(MAP source_eraseFVarTys params)
       (MAP source_eraseFVarTys(source_drop(source_majorNumParams major)(getAppArgs result))))`)) THEN
    REWRITE_TAC[ASSUME `source_replaceFVars f leaf=mkAppN(EConst name levels)
     (APPEND saved(MAP(source_replaceFVars f)(getAppArgs leaf)))`;
     SOURCE_ERASE_APP_HEAD;SOURCE_MKAPPN_HEAD;getAppFn;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;injectivity "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(saved:kexpr list)=LENGTH(params:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners major`;
     `source_majorLevels major`;`source_majorArgs major`;`us:klevel list`;`params:kexpr list`]SOURCE_TARGET_CLASS_MATCH_LEVELS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(levels:klevel list)=us`] THEN
  ACCEPT_TAC(REWRITE_RULE[
   ASSUME `source_replaceFVars f leaf=mkAppN(EConst name levels)
    (APPEND saved(MAP(source_replaceFVars f)(getAppArgs leaf)))`;
   SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;GSYM(ASSUME `LENGTH(saved:kexpr list)=LENGTH(params:kexpr list)`);
   SOURCE_TAKE_APPEND_PREFIX]
   (ASSUME `source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
     us(source_take(LENGTH(params:kexpr list))(getAppArgs(source_replaceFVars f leaf)))=INR T`)));;
let source_k53_restored_key_match_theorems=[
 "SOURCE_K53_RESTORED_NAMED_KEY",SOURCE_K53_RESTORED_NAMED_KEY;
 "SOURCE_K53_RESTORED_HOLE_KEY",SOURCE_K53_RESTORED_HOLE_KEY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 RESTORED KEY MATCH VERIFIED] %s\n%!" name)source_k53_restored_key_match_theorems;;
