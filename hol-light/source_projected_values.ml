(* Named constructor values may be constructed at the exact declared
   valuation. Idempotence makes every installed former use that same value,
   without requiring global support of the semantic assignment. *)
open Con_leche;;
open Source_level_support;;
let SOURCE_RESTRICT_MEMBER = prove
 (`!ks phi n. MEM n ks ==> Level_substFn phi ks(MAP LParam ks)n=phi n`,
  SIMP_TAC[LEVEL_SUBSTFN;SOURCE_SUBST_ID_GO;LEVEL_EVAL]);;
let SOURCE_RESTRICT_IDEMPOTENT = prove
 (`!ks phi. Level_substFn(Level_substFn phi ks(MAP LParam ks))ks(MAP LParam ks)=
    Level_substFn phi ks(MAP LParam ks)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_RESTRICT_CONGR THEN SIMP_TAC[SOURCE_RESTRICT_MEMBER]);;
let SOURCE_INTERP_RESTRICT_SELF = prove
 (`!e ks S cval env phi rho. source_exprParams ks e ==>
   interp S cval env e(Level_substFn phi ks(MAP LParam ks))rho=interp S cval env e phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_INTERP_PARAM_SUPPORT THEN
  EXISTS_TAC `ks:kname list` THEN ASM_SIMP_TAC[SOURCE_RESTRICT_MEMBER]);;
let SOURCE_PROJECTED_CONST_READING = prove
 (`!S cval env n ci ks phi rho. Env_find env n=SOME ci /\ cv_lparams(toConstantVal ci)=ks ==>
   interp S cval env(EConst n(MAP LParam ks))(Level_substFn phi ks(MAP LParam ks))rho=
    cval n(Level_substFn phi ks(MAP LParam ks))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[INTERP_ECONST_SOME;SOURCE_RESTRICT_IDEMPOTENT]);;
let source_projected_values_theorems=[
 "SOURCE_RESTRICT_MEMBER",SOURCE_RESTRICT_MEMBER;
 "SOURCE_RESTRICT_IDEMPOTENT",SOURCE_RESTRICT_IDEMPOTENT;
 "SOURCE_INTERP_RESTRICT_SELF",SOURCE_INTERP_RESTRICT_SELF;
 "SOURCE_PROJECTED_CONST_READING",SOURCE_PROJECTED_CONST_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTED VALUES VERIFIED] %s\n%!" name)source_projected_values_theorems;;
