(* Semantic induction for the concrete six-slot recursion. The hereditary
   capability receives every smaller actual knot, as checked major rescue
   and proof irrelevance require; it is not an arbitrary callback axiom. *)
open Con_leche;;
open Source_semantic_services;;
open Source_knot;;
open Source_knot_shapes;;
open Source_knot_prop;;
open Source_whnf_core_sound;;
open Source_whnf_loop_sound;;
open Source_infer_full_sound;;
open Source_infer_io_sound;;
let SOURCE_KNOT_STEP_SOUND = prove
 (`!S cval env phi mode fuel. source_envServices S cval env phi /\ source_verifiedChecks mode /\
    source_callsSound S cval env phi (source_pureKnot mode fuel) /\
    source_callsSound S cval env phi (source_pureKnot (source_toEager mode) fuel) /\
    source_recursiveServices S cval env phi mode (source_pureKnot mode fuel) /\
    source_recursiveServices S cval env phi (source_toEager mode) (source_pureKnot (source_toEager mode) fuel) /\
    (!d a b. source_proofIrrel (source_pureKnot mode fuel) env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!d a b. source_proofIrrel (source_pureKnot (source_toEager mode) fuel) env d a b=INR T ==> source_defeqClaim S cval env phi d a b) ==>
    source_callsSound S cval env phi (source_pureKnot mode (SUC fuel))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d e out. source_reduceNat (source_pureKnot mode fuel) env d e=INR (SOME out) ==>
    source_redClaim S cval env phi d e out` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SERVICES_NATIVE]; ALL_TAC] THEN
  MAP_EVERY (fun tm -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_ENV_SERVICES; SOURCE_CALLS_SOUND; SOURCE_RECURSIVE_SERVICES] (ASSUME tm)))
   [`source_envServices S cval env phi`;
    `source_callsSound S cval env phi (source_pureKnot mode fuel)`;
    `source_callsSound S cval env phi (source_pureKnot (source_toEager mode) fuel)`;
    `source_recursiveServices S cval env phi mode (source_pureKnot mode fuel)`;
    `source_recursiveServices S cval env phi (source_toEager mode) (source_pureKnot (source_toEager mode) fuel)`] THEN
  REWRITE_TAC[SOURCE_CALLS_SOUND; SOURCE_KNOT_CORE_SLOT; SOURCE_KNOT_WHNF_SLOT; SOURCE_KNOT_INFER_SLOT;
    SOURCE_KNOT_DEFEQ_SLOT; SOURCE_KNOT_EAGER_SLOT; SOURCE_KNOT_IO_SLOT] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC SOURCE_CORE_BODY_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`source_pureKnot mode fuel`;`cheap:bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_WHNF_BODY_SOUND THEN EXISTS_TAC `source_pureKnot mode fuel` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_INFER_FULL_BODY_SOUND THEN EXISTS_TAC `source_pureKnot mode fuel` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_SERVICES_EQUALITY THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`source_pureKnot mode fuel`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_SERVICES_EQUALITY THEN MAP_EVERY EXISTS_TAC [`source_toEager mode`;`source_pureKnot (source_toEager mode) fuel`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_EAGER_VERIFIED];
    MATCH_MP_TAC SOURCE_INFER_IO_BODY_SOUND THEN EXISTS_TAC `source_pureKnot mode fuel` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE]]);;
let SOURCE_HEREDITARY_SERVICES = new_definition
 `source_hereditaryServices S cval env phi <=> !fuel mode. source_verifiedChecks mode /\
    (!k mode'. k<=fuel /\ source_verifiedChecks mode' ==> source_callsSound S cval env phi (source_pureKnot mode' k)) ==>
    source_recursiveServices S cval env phi mode (source_pureKnot mode fuel)`;;
let SOURCE_BOUNDED_PROOF_IRREL = prove
 (`!S cval env phi mode limit fuel d a b. SetTheory S /\
    (!k. k<=limit ==> source_callsSound S cval env phi (source_pureKnot mode k)) /\ fuel<=limit /\
    source_proofIrrel (source_pureKnot mode fuel) env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CALLS_SOUND] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_KNOT_PROOF_IRRELEVANCE THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`limit:num`;`fuel:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_KNOT_HEREDITARY_SOUND = prove
 (`!S cval env phi. source_envServices S cval env phi /\ source_hereditaryServices S cval env phi ==>
    !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi (source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `SetTheory S` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ENV_SERVICES]; ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `fuel:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `fuel:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[SOURCE_CALLS_SOUND_ZERO]; ALL_TAC] THEN
  X_GEN_TAC `mode:source_mode` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k mode'. k<=n /\ source_verifiedChecks mode' ==> source_callsSound S cval env phi (source_pureKnot mode' k)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[LT_SUC_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `mode':source_mode`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!mode'. source_verifiedChecks mode' ==> !d a b.
    source_proofIrrel (source_pureKnot mode' n) env d a b=INR T ==> source_defeqClaim S cval env phi d a b` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_BOUNDED_PROOF_IRREL THEN MAP_EVERY EXISTS_TAC [`mode':source_mode`;`n:num`;`n:num`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_KNOT_STEP_SOUND THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_HEREDITARY_SERVICES; SOURCE_EAGER_VERIFIED; LE_REFL]);;
let SOURCE_CORE_SOUND = prove
 (`!S cval env phi mode. source_envServices S cval env phi /\ source_hereditaryServices S cval env phi /\
    source_verifiedChecks mode ==> source_callsSound S cval env phi (source_core mode)`,
  REWRITE_TAC[SOURCE_CORE] THEN MESON_TAC[SOURCE_KNOT_HEREDITARY_SOUND]);;
let source_knot_sound_theorems = [
 "SOURCE_KNOT_STEP_SOUND",SOURCE_KNOT_STEP_SOUND;
 "SOURCE_BOUNDED_PROOF_IRREL",SOURCE_BOUNDED_PROOF_IRREL;
 "SOURCE_KNOT_HEREDITARY_SOUND",SOURCE_KNOT_HEREDITARY_SOUND;
 "SOURCE_CORE_SOUND",SOURCE_CORE_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE KNOT SOUND VERIFIED] %s\n%!" name) source_knot_sound_theorems;;
