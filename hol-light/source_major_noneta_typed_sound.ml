(* Smaller-fuel source callback soundness discharges the exact K/And
   checked-fabrication service and its typed branch executions. *)
open Con_leche;;
open Source_claims;;
open Source_major_sound;;
open Source_knot_shapes;;
open Source_semantic_services;;
open Source_major_noneta_execution;;
let SOURCE_KNOT_CHECKED_FABRICATION = prove
 (`!S cval env phi coreMode mode limit fuel d tm major fab out.
   SetTheory S /\ source_verifiedChecks mode /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_checkedFabrication mode(source_pureKnot coreMode fuel)env d tm major fab=INR out ==>
   source_redClaim S cval env phi d major out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_pureKnot coreMode`;`env:kenv`;
    `phi:kname->num`;`limit:num`;`fuel:num`;`mode:source_mode`;`d:num`;`tm:kexpr`;`major:kexpr`;`fab:kexpr`;`out:kexpr`]
    SOURCE_CHECKED_FABRICATION_FUEL) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_HEREDITARY_RECURSION] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND]);;
let SOURCE_MAJOR_NONETA_TYPED_SOUND = prove
 (`!S cval env phi coreMode mode limit fuel d branch rl cvj cnP tn former caps major out.
   SetTheory S /\ source_verifiedChecks mode /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   ~(branch=SourceMajorEta) /\
   source_majorTyped mode(source_pureKnot coreMode fuel)env d branch rl cvj cnP tn former caps major=INR out ==>
   source_redClaim S cval env phi d major out`,
  let spec th=SPECL(fst(strip_forall(concl th)))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`source_pureKnot coreMode fuel`;`env:kenv`;`d:num`;
    `branch:source_major_branch`;`rl:rec_rule`;`cvj:constant_val`;`cnP:num`;`tn:kname`;`former:constant_val`;
    `caps:ind_caps`;`major:kexpr`;`out:kexpr`]SOURCE_MAJOR_NONETA_TYPED_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `tm:kexpr`(X_CHOOSE_THEN `fab:kexpr` ASSUME_TAC))) THENL
   [ASM_REWRITE_TAC[SOURCE_RED_REFL];ALL_TAC] THEN
  MP_TAC(spec SOURCE_KNOT_CHECKED_FABRICATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_major_noneta_typed_sound_theorems=[
 "SOURCE_KNOT_CHECKED_FABRICATION",SOURCE_KNOT_CHECKED_FABRICATION;
 "SOURCE_MAJOR_NONETA_TYPED_SOUND",SOURCE_MAJOR_NONETA_TYPED_SOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR NONETA TYPED SOUND VERIFIED] %s\n%!" name)source_major_noneta_typed_sound_theorems;;
