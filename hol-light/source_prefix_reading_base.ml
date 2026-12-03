(* A generated expression bounded by the supplied prefix cannot observe
   the valuation below those actual argument values. *)
open Con_leche;;
open Source_closed_reading_bounds;;
open Source_raw_field_base;;
let SOURCE_PREFIX_READING_BASE = prove
 (`!e values S cval env phi rho base.
   source_fvarRange e<=LENGTH(values:V list) /\ source_bvarBound e=0 ==>
   interp S cval env(source_readAt(LENGTH values)e)phi(source_consValues values rho)=
    interp S cval env(source_readAt(LENGTH values)e)phi(source_consValues values base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC INTERP_CLOSED THEN
  EXISTS_TAC `LENGTH(values:V list)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN
    MP_TAC(SPECL[`e:kexpr`;`LENGTH(values:V list)`;`0`]SOURCE_CLOSE_READING_BOUNDS) THEN
    ASM_REWRITE_TAC[LE_REFL;ADD_CLAUSES;GSYM SOURCE_READ_AT];
    MP_TAC(SPECL[`values:V list`;`0`;`rho:num->V`;`base:num->V`]SOURCE_CONS_AGREE_BELOW) THEN
    REWRITE_TAC[LT;ADD_CLAUSES]]);;
let source_prefix_reading_base_theorems=["SOURCE_PREFIX_READING_BASE",SOURCE_PREFIX_READING_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX READING BASE VERIFIED] %s\n%!" name)source_prefix_reading_base_theorems;;
