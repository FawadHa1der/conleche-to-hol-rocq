(* The actual unused-field guard turns the sequential nested field
   induction into the uniform indexed bounds consumed by constructor
   support. No uniformity law is supplied as a separate premise. *)
open Con_leche;;
open Source_nested_bound_invariant;;
open Source_nested_telescope_steps;;
open Source_nested_telescope_extract;;
let SOURCE_NESTED_TELESCOPE_UNIFORM = prove
 (`!S cval env phi ctx w prog fs body np k ord q r.
   SetTheory S /\ source_ctxNumParams ctx=np /\ source_hiAt ctx(LENGTH prog)=np+k /\
   source_rawFieldFrames(np+k)fs /\ source_frame(np+k+LENGTH fs)body /\
   (!j. j<LENGTH fs /\ ~ord j ==> ~source_structUsedLater(source_closeTelescope fs(np+k)body)0 j) /\
   source_nestedTelescopeSteps S cval env phi ctx w prog(np+k)fs q r /\
   source_fieldsBoundOn S cval env phi w r(source_readFields(np+k)fs) ==>
   ?af. (!i rho. source_smallAt S w(af i rho)) /\
    (!l rho rho'. source_telescopeAgree k ord l rho rho' ==> af l rho=af l rho') /\
    source_teleAcc S cval env phi w af 0 q r(source_readFields(np+k)fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`w:num`;`prog:source_nest_hole list`;`np+k`;`q:num->num->bool`;`r:(num->V)->(num->V)->bool`]
   SOURCE_NESTED_TELESCOPE_EXTRACT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `af:num->(num->V)->V` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `af:num->(num->V)->V` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_U4_BOUND_UNIFORM THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`fs:kexpr list`;`body:kexpr`;`np:num`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_nestedFieldInvariants S ctx prog(np+k)fs(af:num->(num->V)->V)` THEN
  REWRITE_TAC[SOURCE_NESTED_FIELD_INVARIANTS;ADD_ASSOC]);;
let source_nested_uniform_telescope_theorems=[
 "SOURCE_NESTED_TELESCOPE_UNIFORM",SOURCE_NESTED_TELESCOPE_UNIFORM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED UNIFORM TELESCOPE VERIFIED] %s\n%!" name)source_nested_uniform_telescope_theorems;;
