(* Actual constructor derivations with no child-container nodes already
   imply carrier inclusion. Own-group and ancestor recursion are retained. *)
open Con_leche;;
open Source_positivity_frame_carrier_step;;
open Source_positivity_monotone_constructors;;
let SOURCE_POS_EMPTY_GROUP_CARRIER = prove
 (`!S D env cval phi r ctx prog hi us ds grp n seed ni ty names cs rel.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(source_frame hi)ds /\ source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
   source_lfpKeyContext S D env cval phi us ds hi rel /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_posMonoContext S ctx prog hi rel /\
   source_posDeriv r env ctx(SourcePosCtors(source_posGroupStack ctx prog us ds grp)(hi+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cs)[] ==>
   !rho rho'. rel rho rho' ==>
   c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPEC_ALL SOURCE_POS_FRAME_CARRIER_STEP) THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_POS_EMPTY_CTORS_MONO THEN EXISTS_TAC `cs:(constant_val#num)list` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_empty_group_carrier_theorems=["SOURCE_POS_EMPTY_GROUP_CARRIER",SOURCE_POS_EMPTY_GROUP_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EMPTY GROUP CARRIER VERIFIED] %s\n%!" name)source_positivity_empty_group_carrier_theorems;;
