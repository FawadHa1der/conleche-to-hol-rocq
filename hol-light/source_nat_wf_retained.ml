(* WF clauses survive fresh opaque, theorem, axiom and basis entries.
   These entries cannot enable a new native definition. *)
open Con_leche;;
open Recursor_transfer;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_nat_growth;;
open Source_nat_retained;;
open Source_nat_wf_invariant;;
let SOURCE_WF_CERTIFIED_FRESH_NONDEF = prove
 (`!S cval env ci w. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env(ci_name ci)=NONE /\ const_value ci=NONE /\
   source_wfCertified S cval env ==>
   source_wfCertified S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_WF_CERTIFIED_CONSERVATIVE THEN
  MAP_EVERY EXISTS_TAC [`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[GRADED_TRANSFER_FRESH; SOURCE_LOOKUP_GROWTH_FRESH; SOURCE_NAT_STORED_NONDEF_REFLECT]);;
let SOURCE_WF_CERTIFIED_OPAQUE = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_wfCertified S cval env /\
   source_checkConstantVal r env cv=INR T /\ source_checkOpaqueVal r env cv value=INR out ==>
   source_wfCertified S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`source_valueReading S cval env value`]
    SOURCE_WF_CERTIFIED_FRESH_NONDEF) THEN ASM_REWRITE_TAC[ci_name; toConstantVal; const_value] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_WF_CERTIFIED_THEOREM = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_wfCertified S cval env /\
   source_checkConstantVal r env cv=INR T /\ source_checkThmVal r env cv value=INR out ==>
   source_wfCertified S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;`source_valueReading S cval env value`]
    SOURCE_WF_CERTIFIED_FRESH_NONDEF) THEN ASM_REWRITE_TAC[ci_name; toConstantVal; const_value] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let source_nat_wf_retained_theorems = [
 "SOURCE_WF_CERTIFIED_FRESH_NONDEF",SOURCE_WF_CERTIFIED_FRESH_NONDEF;
 "SOURCE_WF_CERTIFIED_OPAQUE",SOURCE_WF_CERTIFIED_OPAQUE;
 "SOURCE_WF_CERTIFIED_THEOREM",SOURCE_WF_CERTIFIED_THEOREM];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF RETAINED VERIFIED] %s\n%!" name) source_nat_wf_retained_theorems;;
