(* U4 and finite source depth make each field support bound depend
   only on actual root parameter slots and earlier ordinary fields. *)
open Con_leche;;
open Source_nested_bound_invariant;;
open Source_nested_pi_bound;;
open Source_nested_finite_scope;;
open Source_masked_telescope_bounds;;
open Source_prefix_weakening;;
open Source_recursive_unused_normal;;
let SOURCE_U4_BOUND_FINITE = prove
 (`!S ctx prog fs body np k ord af.
   source_ctxNumParams ctx=np /\ source_hiAt ctx(LENGTH prog)=np+k /\
   source_rawFieldFrames(np+k)fs /\ source_frame(np+k+LENGTH fs)body /\
   (!i f. source_nthOption fs i=SOME f ==> source_nestedBoundInvariant ctx prog(np+k+i)f(af i)) /\
   (!i rho. LENGTH fs<=i ==> af i rho=st_empty S) /\
   (!j. j<LENGTH fs /\ ~ord j ==> ~source_structUsedLater(source_closeTelescope fs(np+k)body)0 j) ==>
   !l rho rho'. source_maskedTelescopeAgree(\i. k<=i /\ i<np+k)ord l rho rho' ==> af l rho=af l rho'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`l:num`;`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `l<LENGTH(fs:kexpr list)` THENL
   [ALL_TAC;ASM_MESON_TAC[NOT_LT]] THEN
  SUBGOAL_THEN `source_nthOption(fs:kexpr list)l=SOME(EL l fs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(np+k+l)(EL l fs)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`np+k`;`l:num`]SOURCE_RAW_FIELD_FRAME_ENTRY) THEN ASM_REWRITE_TAC[ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedBoundInvariant ctx prog(np+k+l)(EL l fs)((af:num->(num->V)->V)l)` MP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT] THEN
  DISCH_THEN(MP_TAC o SPEC `\i. (?j. j<l /\ ~(ord:num->bool)j /\ i=l-1-j) \/ np+k+l<=i`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SOURCE_NO_HOLES_UNION THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`fs:kexpr list`;`np+k`;`body:kexpr`;`ord:num->bool`;`l:num`;`EL l(fs:kexpr list)`]SOURCE_U4_NORMAL_IGNORED) THEN
      ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN ASM_MESON_TAC[LT_TRANS];REWRITE_TAC[ADD_ASSOC]];
      MATCH_MP_TAC SOURCE_SCOPED_READING_NO_OUTER THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`]) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_MASKED_PARAMETER_AGREEMENT THEN
      EXISTS_TAC `ord:num->bool` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_MASKED_FINITE_AGREEMENT THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;
let source_nested_finite_bounds_theorems=["SOURCE_U4_BOUND_FINITE",SOURCE_U4_BOUND_FINITE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED FINITE BOUNDS VERIFIED] %s\n%!" name)source_nested_finite_bounds_theorems;;
