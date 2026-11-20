(* The semantic fuel induction retains actual source variable bindings
   through weak-head reduction, normalized output, and the Pi body branch. *)
open Con_leche;;
open Source_nested_variable_types;;
open Source_variable_type_context;;
open Source_positivity_red;;
let SOURCE_NESTED_VARIABLE_REDUCTION = prove
 (`!S cval env phi rel d e out.
   SetTheory S /\ source_nestedVariableTypes S cval env phi rel d e /\
   source_redClaim S cval env phi d e out ==>
   source_nestedVariableTypes S cval env phi rel d out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN STRIP_TAC THEN
  EXISTS_TAC `vars:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_RED]);;
let SOURCE_NESTED_VARIABLE_WHNF = prove
 (`!S cval env phi rel d e out r.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_nestedVariableTypes S cval env phi rel d e /\
   source_call_whnf r env d e=INR out ==> source_nestedVariableTypes S cval env phi rel d out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NESTED_VARIABLE_REDUCTION THEN
  EXISTS_TAC `e:kexpr` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND]);;
let SOURCE_NESTED_VARIABLE_OUTPUT = prove
 (`!S cval env phi rel r ctx fuel prog d kb e st q.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_nestedVariableTypes S cval env phi rel d e /\
   source_nestPos r env ctx fuel prog d kb e st=INR q ==>
   source_nestedVariableTypes S cval env phi rel d(FST(SND q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NESTED_VARIABLE_REDUCTION THEN
  EXISTS_TAC `e:kexpr` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NEST_POS_RED THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `kb:num`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_NESTED_VARIABLE_OPEN_BODY = prove
 (`!S cval env phi rel d A B.
   source_nestedVariableTypes S cval env phi rel d(EForall A B) ==>
   source_nestedVariableTypes S cval env phi(source_underBoth S cval env phi rel(source_readAt d A))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN
  DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `APPEND(vars:kexpr list)[EFVar d A]` THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_UNDER_BOTH] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_OPEN]);;
let source_nested_variable_dispatch_theorems=[
 "SOURCE_NESTED_VARIABLE_REDUCTION",SOURCE_NESTED_VARIABLE_REDUCTION;
 "SOURCE_NESTED_VARIABLE_WHNF",SOURCE_NESTED_VARIABLE_WHNF;
 "SOURCE_NESTED_VARIABLE_OUTPUT",SOURCE_NESTED_VARIABLE_OUTPUT;
 "SOURCE_NESTED_VARIABLE_OPEN_BODY",SOURCE_NESTED_VARIABLE_OPEN_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED VARIABLE DISPATCH VERIFIED] %s\n%!" name)source_nested_variable_dispatch_theorems;;
