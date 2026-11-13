(* Value support follows the executable interpretation. Projection names and
   free-variable annotations do not affect values; literal dependencies do. *)
open Con_leche;;
open Source_literal_prior;;
let SOURCE_VALUE_RESOLVED = new_recursive_definition expr_RECURSION
 `(!env i. source_valueResolved env(EBVar i) <=> T) /\
  (!env i ty. source_valueResolved env(EFVar i ty) <=> T) /\
  (!env u. source_valueResolved env(ESort u) <=> T) /\
  (!env n us. source_valueResolved env(EConst n us) <=> source_resolved env n) /\
  (!env a b. source_valueResolved env(EApp a b) <=> source_valueResolved env a /\ source_valueResolved env b) /\
  (!env a b. source_valueResolved env(ELam a b) <=> source_valueResolved env a /\ source_valueResolved env b) /\
  (!env a b. source_valueResolved env(EForall a b) <=> source_valueResolved env a /\ source_valueResolved env b) /\
  (!env a b c. source_valueResolved env(ELet a b c) <=> source_valueResolved env a /\ source_valueResolved env b /\ source_valueResolved env c) /\
  (!env l. source_valueResolved env(ELit l) <=> ALL(source_resolved env)(source_literalNames l)) /\
  (!env n i e. source_valueResolved env(EProj n i e) <=> source_valueResolved env e)`;;
let SOURCE_VALUE_RESOLVED_INTERP = prove
 (`!e S cval env next out phi rho.
   source_retainedNames cval env next out /\ source_valueResolved env e ==>
   interp S next out e phi rho=interp S cval env e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_VALUE_RESOLVED] THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC SOURCE_RESOLVED_CONST_READING THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[interp] THEN ASM_MESON_TAC[SOURCE_RESOLVED_LITERAL_READING]);;
let SOURCE_VALUE_RESOLVED_CLOSE = prove
 (`!e env d k. source_valueResolved env(source_closeN d k e) <=> source_valueResolved env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_VALUE_RESOLVED;SOURCE_CLOSEN] THEN MESON_TAC[]);;
let SOURCE_VALUE_SUPPORT_PULLBACK = prove
 (`!e env out names lo hi.
   source_constsResolve out(source_eraseFVarTys e) /\ ~source_nestOcc names lo hi e /\
   source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))e /\
   (!n. ~MEM n names /\ source_resolved out n ==> source_resolved env n) ==>
   source_valueResolved env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_VALUE_RESOLVED;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;
    SOURCE_CONSTS_RESOLVE;SOURCE_NEST_OCC;SOURCE_TERM_LITERALS;DE_MORGAN_THM] THEN MESON_TAC[]);;
let SOURCE_VALUE_INDEX_RETAINED = prove
 (`!S cval env next out phi rho w args.
   source_retainedNames cval env next out /\ ALL(source_valueResolved env)args ==>
   source_indexValue S next out phi w rho args=source_indexValue S cval env phi w rho args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEX_VALUE] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_VALUE_RESOLVED_INTERP THEN ASM_MESON_TAC[ALL_MEM]);;
let source_value_support_theorems=[
 "SOURCE_VALUE_RESOLVED_INTERP",SOURCE_VALUE_RESOLVED_INTERP;
 "SOURCE_VALUE_RESOLVED_CLOSE",SOURCE_VALUE_RESOLVED_CLOSE;
 "SOURCE_VALUE_SUPPORT_PULLBACK",SOURCE_VALUE_SUPPORT_PULLBACK;
 "SOURCE_VALUE_INDEX_RETAINED",SOURCE_VALUE_INDEX_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE VALUE SUPPORT VERIFIED] %s\n%!" name)source_value_support_theorems;;
