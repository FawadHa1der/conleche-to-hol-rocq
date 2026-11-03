(* Source delta unfolding: only stored definitions of the right universe arity,
   with the original application spine retained. *)
open Con_leche;;
open Source_syntax;;
open Source_claims;;
open Source_parameters;;
open Source_constants;;
open Source_reduction;;
let SOURCE_UNFOLD_INFO = new_definition
 `source_unfoldInfo ci us args = match ci with
    CIDefn cv value hint -> if LENGTH us = LENGTH (cv_lparams cv)
      then SOME (mkAppN (source_instantiateLevels (cv_lparams cv) us value) args) else NONE
    | _ -> NONE`;;
let SOURCE_UNFOLD_FOUND = new_recursive_definition option_RECURSION
 `(source_unfoldFound NONE us args = NONE) /\
  (!ci. source_unfoldFound (SOME ci) us args = source_unfoldInfo ci us args)`;;
let SOURCE_UNFOLD_HEAD = new_definition
 `source_unfoldHead env head args = match head with
    EConst c us -> source_unfoldFound (Env_find env c) us args | _ -> NONE`;;
let SOURCE_UNFOLD_DEFINITION = new_definition
 `source_unfoldDefinition env e = source_unfoldHead env (getAppFn e) (getAppArgs e)`;;
let SOURCE_UNFOLDABLE_INFO = new_definition
 `source_unfoldableInfo ci us <=> match ci with CIDefn cv value hint -> LENGTH us = LENGTH (cv_lparams cv) | _ -> F`;;
let SOURCE_UNFOLDABLE_FOUND = new_recursive_definition option_RECURSION
 `(source_unfoldableFound NONE us <=> F) /\ (!ci. source_unfoldableFound (SOME ci) us <=> source_unfoldableInfo ci us)`;;
let SOURCE_UNFOLDABLE_AT = new_definition
 `source_unfoldableAt env head <=> match head with EConst c us -> source_unfoldableFound (Env_find env c) us | _ -> F`;;
let SOURCE_UNFOLDABLE_HEAD = new_definition
 `source_unfoldableHead env e <=> source_unfoldableAt env (getAppFn e)`;;
let SOURCE_HEAD_HINT_INFO = new_definition
 `source_headHintInfo ci = match ci with CIDefn cv value hint -> hint | _ -> HintOpaque`;;
let SOURCE_HEAD_HINT_FOUND = new_recursive_definition option_RECURSION
 `(source_headHintFound NONE = HintOpaque) /\ (!ci. source_headHintFound (SOME ci) = source_headHintInfo ci)`;;
let SOURCE_HEAD_HINT = new_definition
 `source_headHint env e = match getAppFn e with EConst c us -> source_headHintFound (Env_find env c) | _ -> HintOpaque`;;
let SOURCE_SAME_CONST_HEADS = new_definition
 `source_sameConstHeads a b <=> match a,b with
    EApp f1 a1,EApp f2 a2 -> (match getAppFn f1,getAppFn f2 with EConst n1 us1,EConst n2 us2 -> n1 = n2 | _,_ -> F)
    | _,_ -> F`;;
let SOURCE_UNFOLD_INFO_SPEC = prove
 (`!ci us args e'. source_unfoldInfo ci us args = SOME e' <=>
    ?cv value hint. ci = CIDefn cv value hint /\ LENGTH us = LENGTH (cv_lparams cv) /\
      e' = mkAppN (source_instantiateLevels (cv_lparams cv) us value) args`,
  MATCH_MP_TAC constant_info_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_UNFOLD_INFO; distinctness "constant_info"; injectivity "constant_info"; distinctness "option"; injectivity "option"] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN ASM_MESON_TAC[]);;
let SOURCE_UNFOLD_FOUND_SPEC = prove
 (`!ci us args e'. source_unfoldFound ci us args = SOME e' <=>
    ?cv value hint. ci = SOME (CIDefn cv value hint) /\ LENGTH us = LENGTH (cv_lparams cv) /\
      e' = mkAppN (source_instantiateLevels (cv_lparams cv) us value) args`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[SOURCE_UNFOLD_FOUND; SOURCE_UNFOLD_INFO_SPEC; distinctness "option"; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_UNFOLD_HEAD_SPEC = prove
 (`!head env args e'. source_unfoldHead env head args = SOME e' <=>
    ?c us cv value hint. head = EConst c us /\ Env_find env c = SOME (CIDefn cv value hint) /\
      LENGTH us = LENGTH (cv_lparams cv) /\ e' = mkAppN (source_instantiateLevels (cv_lparams cv) us value) args`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_UNFOLD_HEAD; SOURCE_UNFOLD_FOUND_SPEC; distinctness "kexpr"; injectivity "kexpr"; distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_UNFOLD_DEFINITION_SPEC = prove
 (`!env e e'. source_unfoldDefinition env e = SOME e' <=>
    ?c us cv value hint. getAppFn e = EConst c us /\ Env_find env c = SOME (CIDefn cv value hint) /\
      LENGTH us = LENGTH (cv_lparams cv) /\ e' = mkAppN (source_instantiateLevels (cv_lparams cv) us value) (getAppArgs e)`,
  REWRITE_TAC[SOURCE_UNFOLD_DEFINITION; SOURCE_UNFOLD_HEAD_SPEC]);;
let SOURCE_UNFOLD_INFO_POSSIBLE = prove
 (`!ci us args. source_unfoldableInfo ci us <=> ?e'. source_unfoldInfo ci us args = SOME e'`,
  MATCH_MP_TAC constant_info_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_UNFOLDABLE_INFO; SOURCE_UNFOLD_INFO; distinctness "option"; injectivity "option"] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN MESON_TAC[]);;
let SOURCE_UNFOLD_FOUND_POSSIBLE = prove
 (`!ci us args. source_unfoldableFound ci us <=> ?e'. source_unfoldFound ci us args = SOME e'`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[SOURCE_UNFOLDABLE_FOUND; SOURCE_UNFOLD_FOUND; GSYM SOURCE_UNFOLD_INFO_POSSIBLE; distinctness "option"]);;
let SOURCE_UNFOLD_AT_POSSIBLE = prove
 (`!head env args. source_unfoldableAt env head <=> ?e'. source_unfoldHead env head args = SOME e'`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_UNFOLDABLE_AT; SOURCE_UNFOLD_HEAD; GSYM SOURCE_UNFOLD_FOUND_POSSIBLE; distinctness "option"]);;
let SOURCE_UNFOLDABLE_AGREES = prove
 (`!env e. source_unfoldableHead env e <=> ?e'. source_unfoldDefinition env e = SOME e'`,
  REWRITE_TAC[SOURCE_UNFOLDABLE_HEAD; SOURCE_UNFOLD_DEFINITION; GSYM SOURCE_UNFOLD_AT_POSSIBLE]);;
let SOURCE_UNFOLD_RECURSOR_DECLINES = prove
 (`!env e c us cv major nparams rules. getAppFn e = EConst c us /\ Env_find env c = SOME (CIRec cv major nparams rules) ==>
    source_unfoldDefinition env e = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_UNFOLD_DEFINITION; SOURCE_UNFOLD_HEAD; SOURCE_UNFOLD_FOUND; SOURCE_UNFOLD_INFO]);;
let SOURCE_UNFOLD_ARITY_DECLINES = prove
 (`!env e c us cv value hint. getAppFn e = EConst c us /\ Env_find env c = SOME (CIDefn cv value hint) /\
    ~(LENGTH us = LENGTH (cv_lparams cv)) ==> source_unfoldDefinition env e = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_UNFOLD_DEFINITION; SOURCE_UNFOLD_HEAD; SOURCE_UNFOLD_FOUND; SOURCE_UNFOLD_INFO]);;
let SOURCE_RED_APPSPINE = prove
 (`!args S cval env phi d f f'. source_redClaim S cval env phi d f f' ==>
    source_redClaim S cval env phi d (mkAppN f args) (mkAppN f' args)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_RED_APPFN THEN ASM_REWRITE_TAC[]);;
let SOURCE_UNFOLD_DEFINITION_SOUND = prove
 (`!S cval env phi d e e'. GradedEnvModel S env cval /\
    (!c cv value hint. Env_find env c = SOME (CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    source_unfoldDefinition env e = SOME e' ==> source_redClaim S cval env phi d e e'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_UNFOLD_DEFINITION_SPEC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d (EConst c us) (source_instantiateLevels (cv_lparams cv) us value)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
      `c:kname`; `us:klevel list`; `CIDefn cv value hint`; `value:kexpr`] SOURCE_CONSTANT_DELTA) THEN
    ASM_SIMP_TAC[const_value; toConstantVal] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `mkAppN (EConst c us) (getAppArgs e) = e` ASSUME_TAC THENL
   [MP_TAC(SPEC `e:kexpr` MKAPPN_GETAPP) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`getAppArgs e`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `EConst c us`; `source_instantiateLevels (cv_lparams cv) us value`] SOURCE_RED_APPSPINE) THEN
  ASM_REWRITE_TAC[]);;

let source_delta_theorems = [
  "SOURCE_UNFOLD_INFO_SPEC",SOURCE_UNFOLD_INFO_SPEC;
  "SOURCE_UNFOLD_FOUND_SPEC",SOURCE_UNFOLD_FOUND_SPEC;
  "SOURCE_UNFOLD_HEAD_SPEC",SOURCE_UNFOLD_HEAD_SPEC;
  "SOURCE_UNFOLD_DEFINITION_SPEC",SOURCE_UNFOLD_DEFINITION_SPEC;
  "SOURCE_UNFOLD_INFO_POSSIBLE",SOURCE_UNFOLD_INFO_POSSIBLE;
  "SOURCE_UNFOLD_FOUND_POSSIBLE",SOURCE_UNFOLD_FOUND_POSSIBLE;
  "SOURCE_UNFOLD_AT_POSSIBLE",SOURCE_UNFOLD_AT_POSSIBLE;
  "SOURCE_UNFOLDABLE_AGREES",SOURCE_UNFOLDABLE_AGREES;
  "SOURCE_UNFOLD_RECURSOR_DECLINES",SOURCE_UNFOLD_RECURSOR_DECLINES;
  "SOURCE_UNFOLD_ARITY_DECLINES",SOURCE_UNFOLD_ARITY_DECLINES;
  "SOURCE_RED_APPSPINE",SOURCE_RED_APPSPINE;
  "SOURCE_UNFOLD_DEFINITION_SOUND",SOURCE_UNFOLD_DEFINITION_SOUND;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE DELTA VERIFIED] %s\n%!" name) source_delta_theorems;;
