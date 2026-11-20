(* The recursive walk keeps one actual source binding list for all related
   valuations. It survives normalization and each executed raw binder. *)
open Con_leche;;
open Source_variable_type_context;;
open Source_nested_telescope_context;;
open Source_positivity_red;;
open Source_normal_telescope;;
let SOURCE_NESTED_VARIABLE_TYPES = new_definition
 `source_nestedVariableTypes S cval env phi rel d e <=> ?vars. LENGTH vars=d /\
   (!rho rho'. rel rho rho' ==> source_variableTypeAt S cval env phi rho vars e /\
     source_variableTypeAt S cval env phi rho' vars e)`;;
let SOURCE_NESTED_VARIABLE_TYPED = prove
 (`!S cval env phi rel d e. source_nestedVariableTypes S cval env phi rel d e ==>
   source_nestedTypedOn S cval env phi rel d e`,
  REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES;SOURCE_NESTED_TYPED_ON] THEN MESON_TAC[SOURCE_VARIABLE_TYPE_FRAMED]);;
let SOURCE_NESTED_VARIABLE_DOMAIN = prove
 (`!S cval env phi rel d A B. source_nestedVariableTypes S cval env phi rel d(EForall A B) ==>
   source_nestedVariableTypes S cval env phi rel d A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN
  DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN EXISTS_TAC `vars:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_DOMAIN]);;
let SOURCE_NESTED_VARIABLE_NORMAL = prove
 (`!S cval env phi rel r ctx fuel prog d A st q. SetTheory S /\ source_callsSound S cval env phi r /\
   source_nestedVariableTypes S cval env phi rel d A /\ source_nestPos r env ctx fuel prog d 0 A st=INR q ==>
   source_nestedVariableTypes S cval env phi rel d(FST(SND q)) /\
   (!rho rho'. rel rho rho' ==>
    interp S cval env(source_readAt d A)phi rho=interp S cval env(source_readAt d(FST(SND q)))phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d A(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_POS_RED THEN MAP_EVERY EXISTS_TAC
     [`fuel:num`;`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`0`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `vars:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_RED];
    ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_RED]]);;
let SOURCE_NESTED_VARIABLE_OPEN_NORMAL = prove
 (`!S cval env phi rel r ctx fuel prog d A B st q. SetTheory S /\ source_callsSound S cval env phi r /\
   source_nestedVariableTypes S cval env phi rel d(EForall A B) /\ source_nestPos r env ctx fuel prog d 0 A st=INR q ==>
   source_nestedVariableTypes S cval env phi(source_underBoth S cval env phi rel(source_readAt d(FST(SND q))))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel d A` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_DOMAIN;SOURCE_NESTED_VARIABLE_TYPED];ALL_TAC] THEN
  UNDISCH_TAC `source_nestedVariableTypes S cval env phi rel d(EForall A B)` THEN
  REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN
  DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `APPEND vars[EFVar d A]` THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_UNDER_BOTH] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d A)phi rho=interp S cval env(source_readAt d(FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))))phi rho /\
    interp S cval env(source_readAt d A)phi rho'=interp S cval env(source_readAt d(FST(SND q)))phi rho'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_MESON_TAC[SOURCE_FRAMED_NEST_READING;SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  CONJ_TAC THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_OPEN]);;
let source_nested_variable_types_theorems=[
 "SOURCE_NESTED_VARIABLE_TYPED",SOURCE_NESTED_VARIABLE_TYPED;
 "SOURCE_NESTED_VARIABLE_DOMAIN",SOURCE_NESTED_VARIABLE_DOMAIN;
 "SOURCE_NESTED_VARIABLE_NORMAL",SOURCE_NESTED_VARIABLE_NORMAL;
 "SOURCE_NESTED_VARIABLE_OPEN_NORMAL",SOURCE_NESTED_VARIABLE_OPEN_NORMAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED VARIABLE TYPES VERIFIED] %s\n%!" name)source_nested_variable_types_theorems;;
