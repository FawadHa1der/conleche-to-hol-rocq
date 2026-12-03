(* Exact annotation-erased restoration equality yields equality of the
   actual interpreted parameter vectors under a partial readback. *)
open Con_leche;;
open Source_partial_reading;;
open Source_crest_type_reading;;
let SOURCE_RESTORED_PARAMETER_VALUES = prove
 (`!S cval env phi f ds dt rho target xs ys.
   ALL(\e. source_fvarRange e<=ds /\ source_bvarBound e=0)xs /\
   source_partialImages S cval env phi f ds dt rho target /\
   MAP source_eraseFVarTys(MAP(source_replaceFVars f)xs)=MAP source_eraseFVarTys ys ==>
   MAP(\a. interp S cval env(source_readAt ds a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt dt a)phi target)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `MAP(\a. interp S cval env(source_readAt dt a)phi target)(MAP(source_replaceFVars f)xs)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM MAP_o;o_DEF] THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SOURCE_PARTIAL_REPLACEMENT_READ_AT THEN ASM_MESON_TAC[ALL_MEM];
    MP_TAC(AP_TERM `MAP(\a. interp S cval env(source_readAt dt a)phi target)`
      (ASSUME `MAP source_eraseFVarTys(MAP(source_replaceFVars f)xs)=MAP source_eraseFVarTys ys`)) THEN
    REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_READ_ERASURE]]);;
let source_restored_parameter_values_theorems=["SOURCE_RESTORED_PARAMETER_VALUES",SOURCE_RESTORED_PARAMETER_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED PARAMETER VALUES VERIFIED] %s\n%!" name)source_restored_parameter_values_theorems;;
