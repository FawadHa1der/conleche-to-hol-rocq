(* Fuel induction for proof irrelevance, using the exact hereditary inference
   equation. These recursion equations are to be instantiated by source_knot;
   no proof-point property is assumed for a recursive call. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_claims;;
open Source_inference;;
open Source_lambda;;
open Source_prop_point;;
open Source_proof_irrel;;
let SOURCE_ENSURE_SORT_SUCCESS = prove
 (`!r env d e u. source_ensureSort r env d e = INR u ==> source_call_whnf r env d e = INR (ESort u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ENSURE_SORT; SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:kexpr` STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM MP_TAC THEN
  MP_TAC(ISPEC `s:kexpr` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; injectivity "sum"; distinctness "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_IO_PI_EXECUTION = prove
 (`!r env d A B tt. source_inferOnlyBody (source_ioView r) env d (EForall A B) = INR tt ==>
    ?s u t v. source_call_inferio r env d A = INR s /\ source_call_whnf r env d s = INR (ESort u) /\
      source_call_inferio r env (SUC d) (source_inst1 (EFVar d A) 0 B) = INR t /\
      source_call_whnf r env (SUC d) t = INR (ESort v) /\ tt = ESort (LIMax u v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; SOURCE_IO_VIEW_INFER; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_ENSURE_SORT_SUCCESS; SOURCE_IO_VIEW; SOURCE_CALL_WHNF]);;
let SOURCE_IMAX_ZERO_RIGHT = prove
 (`!phi u v. Level_eval phi (LIMax u v) = 0 ==> Level_eval phi v = 0`,
  REWRITE_TAC[LEVEL_EVAL; LEVEL_IMAX_ZERO]);;
let SOURCE_HEREDITARY_RECURSION = new_definition
 `source_hereditaryRecursion r env <=>
    (!d e ty. ~(source_call_inferio (r 0) env d e = INR ty)) /\
    (!fuel d e. source_call_inferio (r (SUC fuel)) env d e = source_inferOnlyBody (source_ioView ((r:num->source_calls) fuel)) env d e) /\
    (!fuel d A B ty. source_call_whnf ((r:num->source_calls) fuel) env d (EForall A B) = INR ty ==> ty = EForall A B) /\
    (!fuel d u ty. source_call_whnf ((r:num->source_calls) fuel) env d (ESort u) = INR ty ==> ty = ESort u)`;;
let SOURCE_HEREDITARY_ZERO = prove
 (`!r env d e ty. source_hereditaryRecursion r env ==> ~(source_call_inferio (r 0) env d e = INR ty)`,
  SIMP_TAC[SOURCE_HEREDITARY_RECURSION]);;
let SOURCE_HEREDITARY_STEP = prove
 (`!r env fuel d e. source_hereditaryRecursion r env ==>
    source_call_inferio (r (SUC fuel)) env d e = source_inferOnlyBody (source_ioView ((r:num->source_calls) fuel)) env d e`,
  SIMP_TAC[SOURCE_HEREDITARY_RECURSION]);;
let SOURCE_HEREDITARY_PI = prove
 (`!r env fuel d A B ty. source_hereditaryRecursion r env /\ source_call_whnf ((r:num->source_calls) fuel) env d (EForall A B) = INR ty ==>
    ty = EForall A B`, REWRITE_TAC[SOURCE_HEREDITARY_RECURSION] THEN MESON_TAC[]);;
let SOURCE_HEREDITARY_SORT = prove
 (`!r env fuel d u ty. source_hereditaryRecursion r env /\ source_call_whnf ((r:num->source_calls) fuel) env d (ESort u) = INR ty ==>
    ty = ESort u`, REWRITE_TAC[SOURCE_HEREDITARY_RECURSION] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE PROP EXECUTION] SOURCE_PROP_POINT_FUEL\n%!";;
let SOURCE_PROP_POINT_FUEL = prove
 (`!fuel S cval r env phi limit d ty tt u. SetTheory S /\ source_hereditaryRecursion r env /\
    (!n d e t. n <= limit /\ source_call_inferio (r n) env d e = INR t ==> source_ioClaim S cval env phi d e t) /\
    (!n d e e'. n <= limit /\ source_call_whnf (r n) env d e = INR e' ==> source_redClaim S cval env phi d e e') /\
    fuel <= limit /\ source_call_inferio ((r:num->source_calls) fuel) env d ty = INR tt /\
    source_call_whnf ((r:num->source_calls) fuel) env d tt = INR (ESort u) /\ Level_eval phi u = 0 ==>
    source_propPoint S cval env phi d ty`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[SOURCE_HEREDITARY_ZERO];
    FIRST_X_ASSUM(fun ih -> REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ioClaim S cval env phi d ty tt /\ source_redClaim S cval env phi d tt (ESort u)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!A B. tt = EForall A B ==> ESort u = tt` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_HEREDITARY_PI]; ALL_TAC] THEN
  ASM_CASES_TAC `?A B. ty = EForall A B` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `B:kexpr` SUBST_ALL_TAC));
    MATCH_MP_TAC SOURCE_PROP_NON_PI THEN MAP_EVERY EXISTS_TAC [`tt:kexpr`; `u:klevel`] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC SOURCE_PROP_PI THEN MAP_EVERY EXISTS_TAC [`tt:kexpr`; `u:klevel`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_inferOnlyBody (source_ioView ((r:num->source_calls) fuel)) env d (EForall A B) = INR tt` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:num->source_calls`; `env:kenv`; `fuel:num`; `d:num`; `EForall A B`] SOURCE_HEREDITARY_STEP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?s uA t uB. source_call_inferio ((r:num->source_calls) fuel) env d A = INR s /\ source_call_whnf ((r:num->source_calls) fuel) env d s = INR (ESort uA) /\
      source_call_inferio ((r:num->source_calls) fuel) env (SUC d) (source_inst1 (EFVar d A) 0 B) = INR t /\
      source_call_whnf ((r:num->source_calls) fuel) env (SUC d) t = INR (ESort uB) /\ tt = ESort (LIMax uA uB)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_PI_EXECUTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `u = LIMax uA uB` ASSUME_TAC THENL
   [SUBGOAL_THEN `ESort u = ESort (LIMax uA uB)` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_HEREDITARY_SORT THEN MAP_EVERY EXISTS_TAC [`r:num->source_calls`; `env:kenv`; `SUC fuel`; `d:num`] THEN ASM_MESON_TAC[];
      REWRITE_TAC[injectivity "kexpr"]]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `r:num->source_calls`; `env:kenv`;
    `phi:kname->num`; `limit:num`; `SUC d`; `source_inst1 (EFVar d A) 0 B`; `t:kexpr`; `uB:klevel`] ih) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `SUC fuel` THEN ASM_REWRITE_TAC[LE; LE_REFL];
    ASM_MESON_TAC[SOURCE_IMAX_ZERO_RIGHT]])]);;
let SOURCE_PROOF_IRREL_FUEL = prove
 (`!S cval r env phi limit fuel d a b. SetTheory S /\ source_hereditaryRecursion r env /\
    (!n d e t. n <= limit /\ source_call_inferio (r n) env d e = INR t ==> source_ioClaim S cval env phi d e t) /\
    (!n d e e'. n <= limit /\ source_call_whnf (r n) env d e = INR e' ==> source_redClaim S cval env phi d e e') /\
    fuel <= limit /\ source_proofIrrel ((r:num->source_calls) fuel) env d a b = INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PROOF_IRREL_SOUND_FROM_POINT THEN EXISTS_TAC `(r:num->source_calls) fuel` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`depth:num`; `ty:kexpr`; `tt:kexpr`; `u:klevel`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_PROP_POINT_FUEL THEN MAP_EVERY EXISTS_TAC [`fuel:num`; `r:num->source_calls`; `limit:num`; `tt:kexpr`; `u:klevel`] THEN
  ASM_REWRITE_TAC[]);;
let source_prop_execution_theorems = [
 "SOURCE_ENSURE_SORT_SUCCESS",SOURCE_ENSURE_SORT_SUCCESS;
 "SOURCE_IO_PI_EXECUTION",SOURCE_IO_PI_EXECUTION;
 "SOURCE_IMAX_ZERO_RIGHT",SOURCE_IMAX_ZERO_RIGHT;
 "SOURCE_HEREDITARY_ZERO",SOURCE_HEREDITARY_ZERO;
 "SOURCE_HEREDITARY_STEP",SOURCE_HEREDITARY_STEP;
 "SOURCE_HEREDITARY_PI",SOURCE_HEREDITARY_PI;
 "SOURCE_HEREDITARY_SORT",SOURCE_HEREDITARY_SORT;
 "SOURCE_PROP_POINT_FUEL",SOURCE_PROP_POINT_FUEL;
 "SOURCE_PROOF_IRREL_FUEL",SOURCE_PROOF_IRREL_FUEL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP EXECUTION VERIFIED] %s\n%!" name) source_prop_execution_theorems;;
