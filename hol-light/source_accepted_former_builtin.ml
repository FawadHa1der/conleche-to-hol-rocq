(* Accepted former checks supply every freshness and value-readiness premise
   needed to preserve the remaining primitive checker services. *)
open Con_leche;;
open Source_former_builtin_install;;
let SOURCE_ACCEPTED_FORMERS_BUILTIN = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ source_builtinRecursors S cval env /\
   source_reduceInvariant S cval env /\ source_natGuarded env /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_builtinRecursors S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\
   source_reduceInvariant S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\ source_natGuarded out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh env cvs /\ out=source_consBlockInds p1 isRec cvs 0 env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_FRESH;SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S env cval(\j cv. source_namedFormer S cval env ctx cv iws fields results j)0 cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_READY];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_FORMER_READINGS] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FORMERS_BUILTIN_RECURSORS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FORMERS_REDUCE_INVARIANT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FORMERS_NAT_GUARDED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FORMERS_READY_NAMES]]);;
let source_accepted_former_builtin_theorems=["SOURCE_ACCEPTED_FORMERS_BUILTIN",SOURCE_ACCEPTED_FORMERS_BUILTIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED FORMER BUILTIN VERIFIED] %s\n%!" name)source_accepted_former_builtin_theorems;;
