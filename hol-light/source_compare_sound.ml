(* Composition of the actual equality body. The aliases below name exact
   continuations; SOURCE_COMPARE_BODY_EQUATION links them back to the executable
   definition. Primitive/certificate capabilities are kept explicit. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_lambda;;
open Source_defeq_body;;
open Source_certificate_sound;;
open Source_delta_sound;;
let SOURCE_COMPARE_RECHECK = new_definition
 `source_compareRecheck mode r env d a b =
    source_bind (source_call_whnfcore r F env d a) (\a2.
      source_bind (source_call_whnfcore r F env d b) (\b2.
        if a2=a /\ b2=b then source_defeqStuck mode r env d a b else source_call_defeq r env d a2 b2))`;;
let SOURCE_COMPARE_FINAL = new_definition
 `source_compareFinal mode r env d a b = source_bind (source_defeqProjPair mode r env d a b) (\pp.
    if pp then INR T else if ~source_headIsProj a /\ ~source_headIsProj b
      then source_defeqStuck mode r env d a b else source_compareRecheck mode r env d a b)`;;
let SOURCE_COMPARE_LAZY = new_definition
 `source_compareLazy mode r env d a b =
    source_bind (source_lazyDeltaReduction mode r env d source_defeqLoopFuel a b) (\res.
      match res with SourceLazyVerdict v -> INR v | SourceLazyStuck a1 b1 -> source_compareFinal mode r env d a1 b1)`;;
let SOURCE_COMPARE_QUICK = new_definition
 `source_compareQuick mode r env d a b = source_bind (source_quickDefEq mode r env d a b) (\q.
    match q with SOME v -> INR v | NONE -> source_compareLazy mode r env d a b)`;;
let SOURCE_COMPARE_NORMALIZE = new_definition
 `source_compareNormalize mode r env d a b = source_bind (source_call_whnfcore r T env d a) (\a1.
    source_bind (source_call_whnfcore r T env d b) (\b1. source_compareQuick mode r env d a1 b1))`;;
let SOURCE_COMPARE_PROP = new_definition
 `source_compareProp mode r env d a b = source_bind (source_propIrrel r env d a b) (\pi.
    if pi then INR T else source_compareNormalize mode r env d a b)`;;
let SOURCE_COMPARE_FIRST = new_definition
 `source_compareFirst mode r env d a b = source_bind (source_quickDefEq mode r env d a b) (\q.
    match q with SOME v -> INR v | NONE -> source_compareProp mode r env d a b)`;;
let SOURCE_COMPARE_BODY_EQUATION = prove
 (`!mode r env d a b. source_defeqBody mode r env d a b = if a=b then INR T else
    source_bind (if source_isBoolTrue b /\ (source_eagerMode mode \/ source_fvarRange a=0)
      then source_boolTrueShortcut r env d a else INR F) (\bt. if bt then INR T else source_compareFirst mode r env d a b)`,
  REWRITE_TAC[SOURCE_DEFEQ_BODY; SOURCE_COMPARE_FIRST; SOURCE_COMPARE_PROP; SOURCE_COMPARE_NORMALIZE;
    SOURCE_COMPARE_QUICK; SOURCE_COMPARE_LAZY; SOURCE_COMPARE_FINAL; SOURCE_COMPARE_RECHECK]);;
let SOURCE_OPTION_BOOL_BIND_TRUE = prove
 (`!p:source_error+bool option. !q:source_error+bool.
    source_bind p (\v. match v with SOME b -> INR b | NONE -> q)=INR T ==> p=INR (SOME T) \/ q=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `x:bool option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THEN ASM_MESON_TAC[]);;
let SOURCE_BOOL_SHORTCUT_SOUND = prove
 (`!S cval r env phi d a b test.
    (!x y. source_call_whnf r env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (if source_isBoolTrue b /\ test then source_boolTrueShortcut r env d a else INR F)=INR T ==>
    source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[injectivity "sum"] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_boolTrueShortcut r env d a=INR T` THEN
  REWRITE_TAC[SOURCE_BOOL_TRUE_SHORTCUT; SOURCE_BIND_SUCCESS; injectivity "sum"; SOURCE_IS_BOOL_TRUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `b=EConst source_boolTrueName []` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_IS_BOOL_TRUE]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `EConst source_boolTrueName []` THEN
  ASM_REWRITE_TAC[SOURCE_DEFEQ_REFL] THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_RECHECK_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y. source_call_whnfcore r F env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_defeqStuck mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_compareRecheck mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_COMPARE_RECHECK; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:kexpr=a /\ x':kexpr=b` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `x:kexpr` THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `x':kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_FINAL_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y. source_defeqProjPair mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_defeqStuck mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_compareRecheck mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_compareFinal mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_compareFinal mode r env d a b=INR T` THEN
  REWRITE_TAC[SOURCE_COMPARE_FINAL] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_LAZY_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y res. source_lazyDeltaReduction mode r env d source_defeqLoopFuel x y=INR res ==>
      source_lazyResultSem S cval env phi d x y res) /\
    (!x y. source_compareFinal mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_compareLazy mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_COMPARE_LAZY; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lazyResultSem S cval env phi d a b x` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `x:source_lazy_result` (cases "source_lazy_result")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:bool` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `a1:kexpr` (X_CHOOSE_THEN `b1:kexpr` SUBST_ALL_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_LAZY_RESULT_SEM; injectivity "sum"]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `a1:kexpr` THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `b1:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_QUICK_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y. source_quickDefEq mode r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_compareLazy mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_compareQuick mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_compareQuick mode r env d a b=INR T` THEN
  REWRITE_TAC[SOURCE_COMPARE_QUICK] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_OPTION_BOOL_BIND_TRUE) THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_NORMALIZE_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y. source_call_whnfcore r T env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_compareQuick mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_compareNormalize mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_COMPARE_NORMALIZE; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `x:kexpr` THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `x':kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_PROP_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y. source_propIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_compareNormalize mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_compareProp mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_compareProp mode r env d a b=INR T` THEN
  REWRITE_TAC[SOURCE_COMPARE_PROP] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_FIRST_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y. source_quickDefEq mode r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_compareProp mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_compareFirst mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_compareFirst mode r env d a b=INR T` THEN
  REWRITE_TAC[SOURCE_COMPARE_FIRST] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_OPTION_BOOL_BIND_TRUE) THEN ASM_MESON_TAC[]);;
let SOURCE_COMPARE_BODY_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!x y. source_call_whnf r env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_compareFirst mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqBody mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_defeqBody mode r env d a b=INR T` THEN
  REWRITE_TAC[SOURCE_COMPARE_BODY_EQUATION] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_DEFEQ_REFL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_BOOL_SHORTCUT_SOUND THEN MAP_EVERY EXISTS_TAC [`r:source_calls`;`source_eagerMode mode \/ source_fvarRange a=0`] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_COMPARE_ASSEMBLED_SOUND = prove
 (`!S cval mode r env phi d a b.
    (!cheap x y. source_call_whnfcore r cheap env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_whnf r env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_quickDefEq mode r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_propIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_defeqStuck mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_defeqProjPair mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y res. source_lazyDeltaReduction mode r env d source_defeqLoopFuel x y=INR res ==>
      source_lazyResultSem S cval env phi d x y res) /\
    source_defeqBody mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. source_compareRecheck mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_COMPARE_RECHECK_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_compareFinal mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_COMPARE_FINAL_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_compareLazy mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_COMPARE_LAZY_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_compareQuick mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_COMPARE_QUICK_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_compareNormalize mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_COMPARE_NORMALIZE_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_compareProp mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_COMPARE_PROP_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_compareFirst mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_COMPARE_FIRST_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_COMPARE_BODY_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]);;
let source_compare_sound_theorems = [
 "SOURCE_COMPARE_BODY_EQUATION",SOURCE_COMPARE_BODY_EQUATION;
 "SOURCE_OPTION_BOOL_BIND_TRUE",SOURCE_OPTION_BOOL_BIND_TRUE;
 "SOURCE_BOOL_SHORTCUT_SOUND",SOURCE_BOOL_SHORTCUT_SOUND;
 "SOURCE_COMPARE_RECHECK_SOUND",SOURCE_COMPARE_RECHECK_SOUND;
 "SOURCE_COMPARE_FINAL_SOUND",SOURCE_COMPARE_FINAL_SOUND;
 "SOURCE_COMPARE_LAZY_SOUND",SOURCE_COMPARE_LAZY_SOUND;
 "SOURCE_COMPARE_QUICK_SOUND",SOURCE_COMPARE_QUICK_SOUND;
 "SOURCE_COMPARE_NORMALIZE_SOUND",SOURCE_COMPARE_NORMALIZE_SOUND;
 "SOURCE_COMPARE_PROP_SOUND",SOURCE_COMPARE_PROP_SOUND;
 "SOURCE_COMPARE_FIRST_SOUND",SOURCE_COMPARE_FIRST_SOUND;
 "SOURCE_COMPARE_BODY_SOUND",SOURCE_COMPARE_BODY_SOUND;
 "SOURCE_COMPARE_ASSEMBLED_SOUND",SOURCE_COMPARE_ASSEMBLED_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE COMPARE SOUND VERIFIED] %s\n%!" name) source_compare_sound_theorems;;
