(* Bounds from the field induction may read parameters and retained
   non-hole slots. U4 then makes the whole constructor bound independent
   of its earlier recursive fields and candidate hole assignments. *)
open Con_leche;;
open Source_recursive_field_agreement;;
open Source_recursive_unused_normal;;
open Source_recursive_ordinary_readings;;
let SOURCE_NESTED_BOUND_INVARIANT = new_definition
 `source_nestedBoundInvariant ctx (prog:source_nest_hole list) d nf (bound:(num->V)->V) <=> !ignored.
   source_noHoles ignored(source_readAt d nf) ==> !rho rho'.
   (!i. d-source_ctxNumParams ctx<=i /\ i<d ==> rho i=rho' i) /\
   source_agreeOff(\i. source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))i \/ ignored i)rho rho' ==>
   bound rho=bound rho'`;;
let SOURCE_NESTED_BOUND_INVARIANT_CONST = prove
 (`!ctx prog d nf v. source_nestedBoundInvariant ctx prog d nf(\rho:num->V. v)`,
  REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT]);;
let SOURCE_U4_BOUND_UNIFORM = prove
 (`!S ctx prog fs body np k ord af.
   source_ctxNumParams ctx=np /\ source_hiAt ctx(LENGTH prog)=np+k /\
   source_rawFieldFrames(np+k)fs /\ source_frame(np+k+LENGTH fs)body /\
   (!i f. source_nthOption fs i=SOME f ==> source_nestedBoundInvariant ctx prog(np+k+i)f(af i)) /\
   (!i rho. LENGTH fs<=i ==> af i rho=st_empty S) /\
   (!j. j<LENGTH fs /\ ~ord j ==> ~source_structUsedLater(source_closeTelescope fs(np+k)body)0 j) ==>
   !l rho rho'. source_telescopeAgree k ord l rho rho' ==> af l rho=af l rho'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`l:num`;`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `l<LENGTH(fs:kexpr list)` THENL
   [ALL_TAC;ASM_MESON_TAC[NOT_LT]] THEN
  SUBGOAL_THEN `source_nthOption(fs:kexpr list)l=SOME(EL l fs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedBoundInvariant ctx prog(np+k+l)(EL l fs)((af:num->(num->V)->V)l)` MP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT] THEN
  DISCH_THEN(MP_TAC o SPEC `\i. ?j. j<l /\ ~(ord:num->bool)j /\ i=l-1-j`) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`np+k`;`body:kexpr`;`ord:num->bool`;`l:num`;`EL l(fs:kexpr list)`]SOURCE_U4_NORMAL_IGNORED) THEN
    ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN ASM_MESON_TAC[LT_TRANS];REWRITE_TAC[ADD_ASSOC]];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`]) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM ADD_ASSOC;ADD_SUB2] THEN
      UNDISCH_TAC `source_telescopeAgree k ord l rho rho'` THEN REWRITE_TAC[SOURCE_TELESCOPE_AGREE] THEN
      REWRITE_TAC[ADD_SYM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TELESCOPE_AGREE_IGNORED THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;
let source_nested_bound_invariant_theorems=[
 "SOURCE_NESTED_BOUND_INVARIANT_CONST",SOURCE_NESTED_BOUND_INVARIANT_CONST;
 "SOURCE_U4_BOUND_UNIFORM",SOURCE_U4_BOUND_UNIFORM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED BOUND INVARIANT VERIFIED] %s\n%!" name)source_nested_bound_invariant_theorems;;
