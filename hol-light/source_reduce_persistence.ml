(* Persistent compiler-trust certificates across source declaration growth. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_trust_pins;;
open Source_trust_stage;;
open Source_reduce_certificate;;
open Source_of_reduce_model;;
open Source_axiom_model;;
open Source_reduce_retained;;
let SOURCE_REDUCE_ELEMENT_RESOLVED = prove
 (`!S cval env c. GradedEnvModel S env cval /\ source_reduceStoredOk env c ==>
   ?ci. Env_find env (source_reduceElemName c)=SOME ci`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_STORED_EXACT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env (cv_type(source_reduceOpCvA c))(\n. 0)(\i. st_pt S)` MP_TAC THENL
   [ASM_MESON_TAC[GradedEnvModel; toConstantVal];
    REWRITE_TAC[SOURCE_REDUCE_PINNED_TYPE; SOURCE_REDUCE_ELEMENT_NAME; GradedDenoted] THEN MESON_TAC[]]);;
let SOURCE_REDUCE_STORED_OTHER = prove
 (`!env ci c. ~(ci_name ci=c) ==>
   (source_reduceStoredOk (MK_env(CONS ci(env_consts env))(env_tables env))c <=> source_reduceStoredOk env c)`,
  SIMP_TAC[SOURCE_REDUCE_STORED_EXACT; ENV_FIND; env_consts; find_const]);;
let SOURCE_REDUCE_IDENTITY_OTHER = prove
 (`!S cval env ci w c. GradedEnvModel S env cval /\ Env_find env (ci_name ci)=NONE /\ ~(ci_name ci=c) /\
   source_reduceStoredOk env c /\ source_reduceIdentity S cval env c ==>
   source_reduceIdentity S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ci_name ci=source_reduceElemName c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_REDUCE_ELEMENT_RESOLVED; distinctness "option"]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_REDUCE_IDENTITY_RETAINED; SOURCE_REDUCE_ELEMENT_NAME] THEN
  ASM_SIMP_TAC[SOURCE_CONSTANT_OTHER_EXTENSION] THEN ASM_MESON_TAC[SOURCE_REDUCE_IDENTITY_RETAINED; SOURCE_REDUCE_ELEMENT_NAME]);;
let SOURCE_REDUCE_INVARIANT_EXTEND = prove
 (`!S cval env ci w. GradedEnvModel S env cval /\ Env_find env (ci_name ci)=NONE /\ source_reduceInvariant S cval env /\
   (!c. MEM c source_reduceOpNames /\ ci_name ci=c /\
     source_reduceStoredOk (MK_env(CONS ci(env_consts env))(env_tables env))c ==>
     source_reduceIdentity S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))c) ==>
   source_reduceInvariant S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_REDUCE_INVARIANT] THEN X_GEN_TAC `c:kname` THEN STRIP_TAC THEN
  ASM_CASES_TAC `ci_name ci=c` THENL [ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_REDUCE_IDENTITY_OTHER THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_REDUCE_STORED_OTHER; SOURCE_REDUCE_INVARIANT]]);;
let SOURCE_REDUCE_INVARIANT_NONAXIOM = prove
 (`!S cval env ci w. GradedEnvModel S env cval /\ Env_find env (ci_name ci)=NONE /\ source_reduceInvariant S cval env /\
   (!cv. ~(ci=CIAxiom cv)) ==>
   source_reduceInvariant S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_REDUCE_INVARIANT_EXTEND THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_STORED_EXACT; ENV_FIND; env_consts; find_const] THEN STRIP_TAC THEN
  ASM_MESON_TAC[injectivity "option"]);;
let SOURCE_REDUCE_INVARIANT_OTHER_NAME = prove
 (`!S cval env ci w. GradedEnvModel S env cval /\ Env_find env (ci_name ci)=NONE /\ source_reduceInvariant S cval env /\
   ~MEM (ci_name ci) source_reduceOpNames ==>
   source_reduceInvariant S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_REDUCE_INVARIANT_EXTEND THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_REDUCE_INVARIANT_OPAQUE = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_reduceInvariant S cval env /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkOpaqueStage r env cv value=INR out ==>
   source_reduceInvariant S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r env cv=INR T /\ source_checkOpaqueVal r env cv value=INR out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN]; ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env (cv_name cv)=NONE /\ out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN; SOURCE_CHECK_OPAQUE_RUN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`source_valueReading S cval env value`]
    SOURCE_REDUCE_INVARIANT_EXTEND) THEN ASM_REWRITE_TAC[ci_name; toConstantVal] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[SOURCE_REDUCE_OPAQUE_RETAINED]);;
let source_reduce_persistence_theorems = [
 "SOURCE_REDUCE_ELEMENT_RESOLVED",SOURCE_REDUCE_ELEMENT_RESOLVED;
 "SOURCE_REDUCE_STORED_OTHER",SOURCE_REDUCE_STORED_OTHER;
 "SOURCE_REDUCE_IDENTITY_OTHER",SOURCE_REDUCE_IDENTITY_OTHER;
 "SOURCE_REDUCE_INVARIANT_EXTEND",SOURCE_REDUCE_INVARIANT_EXTEND;
 "SOURCE_REDUCE_INVARIANT_NONAXIOM",SOURCE_REDUCE_INVARIANT_NONAXIOM;
 "SOURCE_REDUCE_INVARIANT_OTHER_NAME",SOURCE_REDUCE_INVARIANT_OTHER_NAME;
 "SOURCE_REDUCE_INVARIANT_OPAQUE",SOURCE_REDUCE_INVARIANT_OPAQUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE REDUCE PERSISTENCE VERIFIED] %s\n%!" name) source_reduce_persistence_theorems;;
