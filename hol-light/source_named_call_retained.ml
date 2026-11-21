(* Installing recursor names changes the recursive head, while the checked
   argument telescope, indices and major retain their constructor-stage
   meanings. The two environments are deliberately kept distinct. *)
open Con_leche;;
open Source_rule_ih_reading;;
open Source_retained_ctor_values;;
let SOURCE_NAMED_CALL_RETAINED = prove
 (`!S cval env next out phi rho prefix fields q name us.
   source_retainedNames cval env next out /\
   ALL(source_constsResolve env)(FST(SND(q:num#kexpr list#kexpr list#kexpr))) /\
   ALL(source_constsResolve env)(FST(SND(SND q))) /\
   source_constsResolve env(SND(SND(SND q))) ==>
   source_namedCallHypothesis S next out phi rho prefix fields q name us=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))
    (\args. spine_apps S(interp S next out(EConst name us)phi rho)
      (APPEND prefix(APPEND
       (MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))(FST(SND(SND q))))
       [interp S cval env(SND(SND(SND q)))phi(source_callValuation rho prefix fields args)])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NAMED_CALL_HYPOTHESIS] THEN
  ASM_SIMP_TAC[SOURCE_HOLE_FAMILY_RETAINED] THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_CONGR THEN
  X_GEN_TAC `args:V list` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[SOURCE_RESOLVED_INTERP] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN ASM_MESON_TAC[ALL_MEM]);;
let source_named_call_retained_theorems=["SOURCE_NAMED_CALL_RETAINED",SOURCE_NAMED_CALL_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED CALL RETAINED VERIFIED] %s\n%!" name)source_named_call_retained_theorems;;
