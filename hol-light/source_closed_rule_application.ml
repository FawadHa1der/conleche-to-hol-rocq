(* Runtime universe instantiation and local source reading of a checked
   closed rule agree with its declared valuation and concrete arguments. *)
open Con_leche;;
open Source_constants;;
open Source_value_install;;
let SOURCE_CLOSED_RULE_APPLICATION = prove
 (`!S cval env phi rho ks us rhs d args.
   source_closedWithParams ks rhs /\ LENGTH us=LENGTH ks ==>
   interp S cval env(source_readAt d(mkAppN(source_instantiateLevels ks us rhs)args))phi rho=
   spine_apps S(interp S cval env(source_readAt 0 rhs)(Level_substFn phi ks us)(\i. st_empty S))
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF] THEN
  SUBGOAL_THEN `source_fvarRange(rhs:kexpr)=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS;SOURCE_LEVELS_RANGE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS `interp S cval env rhs(Level_substFn phi ks us)rho` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_INTERP_LEVELS THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];
    MATCH_MP_TAC SOURCE_CLOSED_READING THEN EXISTS_TAC `ks:kname list` THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_closed_rule_application_theorems=["SOURCE_CLOSED_RULE_APPLICATION",SOURCE_CLOSED_RULE_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLOSED RULE APPLICATION VERIFIED] %s\n%!" name)source_closed_rule_application_theorems;;
