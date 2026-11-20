(* Bounds depending only on root parameters remain invariant when a
   cached container is read beneath extra field binders. *)
open Con_leche;;
open Source_nested_bound_invariant;;
open Source_recursive_frame_shift;;
let SOURCE_PARAMETER_BOUND = new_definition
 `source_parameterBound np d (B:(num->V)->V) <=> !rho rho'.
   (!i. d-np<=i /\ i<d ==> rho i=rho' i) ==> B rho=B rho'`;;
let SOURCE_PARAMETER_BOUND_NESTED = prove
 (`!ctx prog d nf B. source_parameterBound(source_ctxNumParams ctx)d B ==>
   source_nestedBoundInvariant ctx prog d nf B`,
  REWRITE_TAC[SOURCE_PARAMETER_BOUND;SOURCE_NESTED_BOUND_INVARIANT] THEN MESON_TAC[]);;
let SOURCE_PARAMETER_BOUND_DROP = prove
 (`!np d n B. np<=d /\ source_parameterBound np d B ==>
   source_parameterBound np(d+n)(\rho. B(source_dropFrame n rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `np<=d` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_parameterBound np(np+k)(B:(num->V)->V)` THEN REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN
  DISCH_THEN(MP_TAC o SPECL[`source_dropFrame n rho`;`source_dropFrame n rho'`]) THEN ANTS_TAC THENL
   [REWRITE_TAC[SOURCE_DROP_FRAME;ADD_SUB2] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i+n`) THEN
    REWRITE_TAC[GSYM ADD_ASSOC;ADD_SUB2] THEN REWRITE_TAC[ADD_ASSOC;LE_ADD_RCANCEL;LT_ADD_RCANCEL] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;
let SOURCE_PARAMETER_BOUND_DROP_INVARIANT = prove
 (`!ctx prog d n nf B. source_ctxNumParams ctx<=d /\ source_parameterBound(source_ctxNumParams ctx)d B ==>
   source_nestedBoundInvariant ctx prog(d+n)nf(\rho. B(source_dropFrame n rho))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_PARAMETER_BOUND_NESTED THEN
  MATCH_MP_TAC SOURCE_PARAMETER_BOUND_DROP THEN ASM_REWRITE_TAC[]);;
let SOURCE_PARAMETER_BOUND_DROP_SMALL = prove
 (`!S w n B. (!rho. source_smallAt S w(B rho)) ==>
   !rho. source_smallAt S w(B(source_dropFrame n rho))`,
  MESON_TAC[]);;
let source_parameter_bound_transport_theorems=[
 "SOURCE_PARAMETER_BOUND_NESTED",SOURCE_PARAMETER_BOUND_NESTED;
 "SOURCE_PARAMETER_BOUND_DROP",SOURCE_PARAMETER_BOUND_DROP;
 "SOURCE_PARAMETER_BOUND_DROP_INVARIANT",SOURCE_PARAMETER_BOUND_DROP_INVARIANT;
 "SOURCE_PARAMETER_BOUND_DROP_SMALL",SOURCE_PARAMETER_BOUND_DROP_SMALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARAMETER BOUND TRANSPORT VERIFIED] %s\n%!" name)source_parameter_bound_transport_theorems;;
