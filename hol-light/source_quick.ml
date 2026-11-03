(* Exact quick definitional equality, including the verified lambda telescope. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_claims;;
open Source_inference;;
open Source_defeq;;
open Source_lambda;;
let SOURCE_LIFT_FUELED = new_recursive_definition option_RECURSION
 `(source_liftFueled site NONE = (source_fail SourceExhausted site:source_error+bool)) /\
  (!b. source_liftFueled site (SOME b) = INR b)`;;
let SOURCE_QUICK_DEFEQ = new_definition
 `source_quickDefEq mode r env d a b = if a = b then INR (SOME T) else match a,b with
    ESort u,ESort v -> source_bind (source_liftFueled SourceUniverseMismatch (uc_equiv u v)) (\ok. INR (SOME ok))
    | ELit l1,ELit l2 -> INR (SOME (l1 = l2))
    | EForall A1 b1,EForall A2 b2 -> source_bind (source_call_defeq r env d A1 A2) (\ok.
        if ok then source_bind (source_call_defeq r env (SUC d) (source_inst1 (EFVar d A2) 0 b1) (source_inst1 (EFVar d A2) 0 b2))
          (\ob. INR (SOME ob)) else INR (SOME F))
    | ELam A1 b1,ELam A2 b2 -> source_bind (source_defeqLams mode r env source_lamsFuel d A1 b1 A2 b2) (\ok. INR (SOME ok))
    | _ -> INR NONE`;;
let SOURCE_BIND_SOME_TRUE = prove
 (`!p:source_error+bool. source_bind p (\ok. INR (SOME ok)) = INR (SOME T) <=> p = INR T`,
  REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_IF_SOME_FALSE_SPEC = prove
 (`!ok:bool. !r:source_error+(bool option). (if ok then r else INR (SOME F)) = INR (SOME T) <=> ok /\ r = INR (SOME T)`,
  GEN_TAC THEN GEN_TAC THEN BOOL_CASES_TAC `ok:bool` THEN REWRITE_TAC[injectivity "sum"; injectivity "option"]);;
let SOURCE_BOOL_BIND_SOME_TRUE = prove
 (`!p:source_error+bool. !r:source_error+(bool option).
    source_bind p (\ok. if ok then r else INR (SOME F)) = INR (SOME T) <=> p = INR T /\ r = INR (SOME T)`,
  REWRITE_TAC[SOURCE_BIND_SUCCESS; SOURCE_IF_SOME_FALSE_SPEC] THEN MESON_TAC[]);;
let SOURCE_LIFT_FUELED_TRUE = prove
 (`!opt site. source_liftFueled site opt = INR T <=> opt = SOME T`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[SOURCE_LIFT_FUELED; SOURCE_FAIL; distinctness "sum"; injectivity "sum"; distinctness "option"; injectivity "option"]);;
let () = Printf.printf "[SOURCE QUICK] SOURCE_QUICK_SOUND\n%!";;
let SOURCE_QUICK_SOUND = prove
 (`!S cval r env phi mode d a b. source_verifiedChecks mode /\
    (!d a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!d a ty. source_call_infer r env d a = INR ty ==> source_fullClaim S cval env phi d a ty) /\
    source_quickDefEq mode r env d a b = INR (SOME T) ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `a:kexpr = b` THENL
   [ASM_MESON_TAC[SOURCE_DEFEQ_REFL]; ALL_TAC] THEN
  UNDISCH_TAC `source_quickDefEq mode r env d a b = INR (SOME T)` THEN ASM_REWRITE_TAC[SOURCE_QUICK_DEFEQ] THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr` (cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `b:kexpr` (cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_QUICK_DEFEQ; SOURCE_BIND_SOME_TRUE; SOURCE_BOOL_BIND_SOME_TRUE; SOURCE_LIFT_FUELED_TRUE;
    injectivity "sum"; injectivity "option"; distinctness "option"] THEN
  ASM_MESON_TAC[SOURCE_DEFEQ_REFL; SOURCE_DEFEQ_SORT; SOURCE_DEFEQ_PI; SOURCE_EQUAL_DEFEQ; SOURCE_LAMS_TELESCOPE_SOUND]);;
let SOURCE_DEFEQ_LIST = new_recursive_definition list_RECURSION
 `(!r env d ys. source_defEqList r env d [] ys = if ys = [] then INR T else INR F) /\
  (!x xs r env d ys. source_defEqList r env d (CONS x xs) ys = match ys with
    [] -> INR F | CONS y rest -> source_bind (source_call_defeq r env d x y)
      (\ok. if ok then source_defEqList r env d xs rest else INR F))`;;
let SOURCE_DEFEQ_SPINE = new_definition
 `source_defeqSpine r env d a b = match getAppFn a,getAppFn b with
    EConst c us,EConst c' vs ->
      if c = c' /\ LENGTH (getAppArgs a) = LENGTH (getAppArgs b) then
        if uc_equivList us vs = SOME T then source_defEqList r env d (REVERSE (getAppArgs a)) (REVERSE (getAppArgs b)) else INR F
      else INR F
    | _ -> INR F`;;
let SOURCE_DEFEQ_LIST_SUCCESS = prove
 (`!xs ys r env d. source_defEqList r env d xs ys = INR T <=> ALL2 (\a b. source_call_defeq r env d a b = INR T) xs ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list` list_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_DEFEQ_LIST; SOURCE_BOOL_BIND_SUCCESS; ALL2; injectivity "sum"; NOT_CONS_NIL]);;
let SOURCE_ALL2_MONO = prove
 (`!xs:A list. !ys:B list. !R T. (!a b. R a b ==> T a b) /\ ALL2 R xs ys ==> ALL2 T xs ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list` list_CASES) THEN
  REWRITE_TAC[ALL2] THEN ASM_MESON_TAC[]);;
let SOURCE_LIST_CALLS = prove
 (`!S cval r env phi d xs ys.
    (!d a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    source_defEqList r env d xs ys = INR T ==> ALL2 (source_defeqClaim S cval env phi d) xs ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_LIST_SUCCESS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_ALL2_MONO THEN EXISTS_TAC `\a b. source_call_defeq r env d a b = INR T` THEN ASM_REWRITE_TAC[]);;
let SOURCE_APPSPINE_DEFEQ = prove
 (`!xs S cval env phi d ys f g. SetTheory S /\ ALL2 (source_defeqClaim S cval env phi d) xs ys /\ source_defeqClaim S cval env phi d f g ==>
    source_defeqClaim S cval env phi d (mkAppN f xs) (mkAppN g ys)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list` list_CASES) THEN
  REWRITE_TAC[ALL2; mkAppN] THEN ASM_MESON_TAC[SOURCE_DEFEQ_APPLICATION]);;
let SOURCE_ALL2_APPEND = prove
 (`!xs:A list. !ys:B list. !zs ws R. ALL2 R xs ys /\ ALL2 R zs ws ==> ALL2 R (APPEND xs zs) (APPEND ys ws)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list` list_CASES) THEN
  REWRITE_TAC[ALL2; APPEND] THEN ASM_MESON_TAC[]);;
let SOURCE_ALL2_REVERSE = prove
 (`!xs:A list. !ys:B list. !R. ALL2 R xs ys ==> ALL2 R (REVERSE xs) (REVERSE ys)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list` list_CASES) THEN
  REWRITE_TAC[ALL2; REVERSE] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_APPEND THEN ASM_SIMP_TAC[ALL2]);;
let SOURCE_SPINE_SUCCESS = prove
 (`!r env d a b. source_defeqSpine r env d a b = INR T ==>
    ?c us vs. getAppFn a = EConst c us /\ getAppFn b = EConst c vs /\ uc_equivList us vs = SOME T /\
      source_defEqList r env d (REVERSE (getAppArgs a)) (REVERSE (getAppArgs b)) = INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_SPINE] THEN
  MP_TAC(ISPEC `getAppFn (a:kexpr)` (cases "kexpr")) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `getAppFn (b:kexpr)` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_IF_FALSE_SPEC; injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_SPINE_SOUND = prove
 (`!S cval r env phi d a b. SetTheory S /\
    (!d a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    source_defeqSpine r env d a b = INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?c us vs. getAppFn a = EConst c us /\ getAppFn b = EConst c vs /\ uc_equivList us vs = SOME T /\
    source_defEqList r env d (REVERSE (getAppArgs a)) (REVERSE (getAppArgs b)) = INR T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_SUCCESS]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL2 (source_defeqClaim S cval env phi d) (REVERSE (getAppArgs a)) (REVERSE (getAppArgs b))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LIST_CALLS THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL2 (source_defeqClaim S cval env phi d) (getAppArgs a) (getAppArgs b)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`REVERSE (getAppArgs a)`; `REVERSE (getAppArgs b)`; `source_defeqClaim S cval env phi d`] SOURCE_ALL2_REVERSE) THEN
    ASM_REWRITE_TAC[REVERSE_REVERSE]; ALL_TAC] THEN
  SUBGOAL_THEN `mkAppN (EConst c us) (getAppArgs a) = a /\ mkAppN (EConst c vs) (getAppArgs b) = b` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `a:kexpr` MKAPPN_GETAPP) THEN MP_TAC(SPEC `b:kexpr` MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`getAppArgs a`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `getAppArgs b`; `EConst c us`; `EConst c vs`] SOURCE_APPSPINE_DEFEQ) THEN
  ASM_SIMP_TAC[SOURCE_DEFEQ_CONSTANT]);;
let SOURCE_QUICK_REFL = prove
 (`!mode r env d a. source_quickDefEq mode r env d a a = INR (SOME T)`, REWRITE_TAC[SOURCE_QUICK_DEFEQ]);;
let SOURCE_QUICK_SORT_EXHAUSTED = prove
 (`!mode r env d u v. ~(u = v) /\ uc_equiv u v = NONE ==>
    source_quickDefEq mode r env d (ESort u) (ESort v) = source_fail SourceExhausted SourceUniverseMismatch`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_QUICK_DEFEQ; injectivity "kexpr"; SOURCE_LIFT_FUELED; SOURCE_FAIL; SOURCE_BIND_INL]);;
let SOURCE_SPINE_UNIVERSE_UNKNOWN = prove
 (`!r env d a b c us vs. getAppFn a = EConst c us /\ getAppFn b = EConst c vs /\ uc_equivList us vs = NONE ==>
    source_defeqSpine r env d a b = INR F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_DEFEQ_SPINE; distinctness "option"] THEN COND_CASES_TAC THEN REFL_TAC);;
let SOURCE_LIST_FALSE_SHORTCIRCUIT = prove
 (`!r env d x y xs ys. source_call_defeq r env d x y = INR F ==>
    source_defEqList r env d (CONS x xs) (CONS y ys) = INR F`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_DEFEQ_LIST; SOURCE_BIND_INR]);;

let source_quick_audit = [
 "SOURCE_BIND_SOME_TRUE",SOURCE_BIND_SOME_TRUE;
 "SOURCE_IF_SOME_FALSE_SPEC",SOURCE_IF_SOME_FALSE_SPEC;
 "SOURCE_BOOL_BIND_SOME_TRUE",SOURCE_BOOL_BIND_SOME_TRUE;
 "SOURCE_LIFT_FUELED_TRUE",SOURCE_LIFT_FUELED_TRUE;
 "SOURCE_QUICK_SOUND",SOURCE_QUICK_SOUND;
 "SOURCE_DEFEQ_LIST_SUCCESS",SOURCE_DEFEQ_LIST_SUCCESS;
 "SOURCE_ALL2_MONO",SOURCE_ALL2_MONO;
 "SOURCE_LIST_CALLS",SOURCE_LIST_CALLS;
 "SOURCE_APPSPINE_DEFEQ",SOURCE_APPSPINE_DEFEQ;
 "SOURCE_ALL2_APPEND",SOURCE_ALL2_APPEND;
 "SOURCE_ALL2_REVERSE",SOURCE_ALL2_REVERSE;
 "SOURCE_SPINE_SUCCESS",SOURCE_SPINE_SUCCESS;
 "SOURCE_SPINE_SOUND",SOURCE_SPINE_SOUND;
 "SOURCE_QUICK_REFL",SOURCE_QUICK_REFL;
 "SOURCE_QUICK_SORT_EXHAUSTED",SOURCE_QUICK_SORT_EXHAUSTED;
 "SOURCE_SPINE_UNIVERSE_UNKNOWN",SOURCE_SPINE_UNIVERSE_UNKNOWN;
 "SOURCE_LIST_FALSE_SHORTCIRCUIT",SOURCE_LIST_FALSE_SHORTCIRCUIT];;
let () = List.iter (fun (name,th) ->
 if hyp th <> [] then failwith (name ^ ": open assumptions");
 Printf.printf "[SOURCE QUICK VERIFIED] %s\n%!" name) source_quick_audit;;
