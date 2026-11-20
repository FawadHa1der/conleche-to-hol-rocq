(* Root-parameter bounds are independent of the candidate values pushed
   for a nested group, and retain the same finite outer parameter mask. *)
open Con_leche;;
open Source_parameter_bound_transport;;
open Source_ctor_return;;
let SOURCE_PARAMETER_VALUES_AGREE = prove
 (`!np d n xs ys rho rho'. np<=d /\ LENGTH xs=n /\ LENGTH ys=n /\
   (!i. d-np<=i /\ i<d ==> rho i=rho' i) ==>
   !i. (d+n)-np<=i /\ i<d+n ==>
    source_consValues xs rho i=source_consValues ys rho' i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `np<=d` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB2]) THEN
  REWRITE_TAC[GSYM ADD_ASSOC;ADD_SUB2] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `n<=i` MP_TAC THENL
   [ASM_MESON_TAC[LE_ADD;LE_TRANS;ADD_SYM];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  SUBGOAL_THEN `source_consValues xs rho(n+j)=rho j /\ source_consValues ys rho'(n+j)=rho' j` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONS_VALUES_OUTER];ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `k+n<=n+j` THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[ADD_SYM] THEN REWRITE_TAC[LE_ADD_RCANCEL];
    UNDISCH_TAC `n+j<np+k+n` THEN REWRITE_TAC[ADD_ASSOC] THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)[ADD_SYM] THEN REWRITE_TAC[LT_ADD_RCANCEL]]);;
let SOURCE_PARAMETER_BOUND_PREFIX_EQUAL = prove
 (`!np d n B xs ys rho rho'. np<=d /\ LENGTH xs=n /\ LENGTH ys=n /\
   source_parameterBound np(d+n)B /\ (!i. d-np<=i /\ i<d ==> rho i=rho' i) ==>
   B(source_consValues xs rho)=B(source_consValues ys rho')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_parameterBound np(d+n)(B:(num->V)->V)` THEN REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_PARAMETER_VALUES_AGREE THEN ASM_REWRITE_TAC[]);;
let SOURCE_PARAMETER_BOUND_PREFIX = prove
 (`!np d n B f. np<=d /\ (!rho. LENGTH(f rho)=n) /\ source_parameterBound np(d+n)B ==>
   source_parameterBound np d(\rho. B(source_consValues(f rho)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_PARAMETER_BOUND_PREFIX_EQUAL THEN MAP_EVERY EXISTS_TAC[`np:num`;`d:num`;`n:num`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_PARAMETER_BOUND_PREFIX_SMALL = prove
 (`!S w B f. (!rho. source_smallAt S w(B rho)) ==>
   !rho. source_smallAt S w(B(source_consValues(f rho)rho))`, MESON_TAC[]);;
let source_parameter_bound_prefix_theorems=[
 "SOURCE_PARAMETER_VALUES_AGREE",SOURCE_PARAMETER_VALUES_AGREE;
 "SOURCE_PARAMETER_BOUND_PREFIX_EQUAL",SOURCE_PARAMETER_BOUND_PREFIX_EQUAL;
 "SOURCE_PARAMETER_BOUND_PREFIX",SOURCE_PARAMETER_BOUND_PREFIX;
 "SOURCE_PARAMETER_BOUND_PREFIX_SMALL",SOURCE_PARAMETER_BOUND_PREFIX_SMALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARAMETER BOUND PREFIX VERIFIED] %s\n%!" name)source_parameter_bound_prefix_theorems;;
