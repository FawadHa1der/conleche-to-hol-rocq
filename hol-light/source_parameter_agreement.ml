(* The actual source checkDomsAt calls transfer fitting parameter values
   between closed stored former signatures. *)
open Con_leche;;
open Source_block_telescope;;
open Source_parameter_context;;
open Source_parameter_domain;;
open Source_parameter_comparison;;
let SOURCE_CHECKED_PARAMETER_ROWS = prove
 (`!r env kind d bv av n j x y.
   source_checkDomsAt r env kind d bv(MAP source_fvarTypeD av)n=INR T /\ j<n /\
   source_nthOption bv j=SOME x /\ source_nthOption av j=SOME y ==>
   source_call_defeq r env(d+j)(source_fvarTypeD x)(source_fvarTypeD y)=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DOMS_RUN;SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[EL_MAP]);;
let SOURCE_CHECKED_OPENED_FIT = prove
 (`!n S cval env phi r kind d a b av atail bv btail Gamma rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_openPisAtFvars n a d=SOME(av,atail) /\ source_openPisAtFvars n b d=SOME(bv,btail) /\
   source_checkDomsAt r env kind d bv(MAP source_fvarTypeD av)n=INR T /\
   source_contextType S cval env phi Gamma d a /\ source_contextType S cval env phi Gamma d b /\
   GSat S cval env Gamma phi rho ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD bv))xs <=>
    source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD av))xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_OPENED_PARAMETER_FIT THEN
  MAP_EVERY EXISTS_TAC[`n:num`;`a:kexpr`;`b:kexpr`;`atail:kexpr`;`btail:kexpr`;`Gamma:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`j:num`;`x:kexpr`;`y:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_call_defeq r env(d+j)(source_fvarTypeD x)(source_fvarTypeD y)=INR T` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_PARAMETER_ROWS THEN
    MAP_EVERY EXISTS_TAC[`kind:source_error_kind`;`bv:kexpr list`;`av:kexpr list`;`n:num`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_CALLS_SOUND]]);;
let SOURCE_CLOSED_PARAMETER_AGREEMENT = prove
 (`!n S cval env phi r kind a b av atail bv btail afs arest bfs brest rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_fvarRange a=0 /\ source_bvarBound a=0 /\ source_fvarRange b=0 /\ source_bvarBound b=0 /\
   (!sigma. source_gradedTy S cval env phi sigma a) /\ (!sigma. source_gradedTy S cval env phi sigma b) /\
   source_openPisAtFvars n a 0=SOME(av,atail) /\ source_openPisAtFvars n b 0=SOME(bv,btail) /\
   source_checkDomsAt r env kind 0 bv(MAP source_fvarTypeD av)n=INR T /\
   source_stripPis n a=SOME(afs,arest) /\ source_stripPis n b=SOME(bfs,brest) ==>
   (source_spineFit S cval env phi rho bfs xs <=> source_spineFit S cval env phi rho afs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readFields 0(MAP source_fvarTypeD av)=afs /\
   source_readFields 0(MAP source_fvarTypeD bv)=bfs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PARAMETER_CONTEXT];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `kind:source_error_kind`;`0`;`a:kexpr`;`b:kexpr`;`av:kexpr list`;`atail:kexpr`;`bv:kexpr list`;`btail:kexpr`;
   `[]:kexpr list`;`rho:num->V`;`xs:V list`] SOURCE_CHECKED_OPENED_FIT) THEN
  ASM_REWRITE_TAC[GSat] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC SOURCE_CONTEXT_TYPE_CLOSED THEN ASM_REWRITE_TAC[]);;
let source_parameter_agreement_theorems = [
 "SOURCE_CHECKED_PARAMETER_ROWS",SOURCE_CHECKED_PARAMETER_ROWS;
 "SOURCE_CHECKED_OPENED_FIT",SOURCE_CHECKED_OPENED_FIT;
 "SOURCE_CLOSED_PARAMETER_AGREEMENT",SOURCE_CLOSED_PARAMETER_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER AGREEMENT VERIFIED] %s\n%!" name)source_parameter_agreement_theorems;;
