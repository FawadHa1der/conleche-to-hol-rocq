(* The occurrence-specific telescope derivation recovers the original
   annotated opening and exact field count, without choosing a cache run. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_parameter_comparison;;
let SOURCE_POS_TELE_SHAPE_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!prog dep kb e kind nf. source_posTeleShapeJ(SourcePosField prog dep kb e kind nf) <=> T) /\
  (!prog base n j cur ks nds body. source_posTeleShapeJ(SourcePosTele prog base n j cur ks nds body) <=>
   LENGTH ks=n /\ LENGTH nds=n /\ ?fvs. source_openPisAtFvars n cur(base+j)=SOME(fvs,body)) /\
  (!prog hi us ds names holes cs. source_posTeleShapeJ(SourcePosCtors prog hi us ds names holes cs) <=> T) /\
  (!prog us ds grp. source_posTeleShapeJ(SourcePosFrame prog us ds grp) <=> T)`;;
let SOURCE_POS_DERIV_TELE_SHAPE = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posTeleShapeJ j`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN REWRITE_TAC[SOURCE_POS_TELE_SHAPE_J;LENGTH] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS] THEN MESON_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `CONS(EFVar(base+j)a)fvs` THEN
    REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN MAP_EVERY EXISTS_TAC[`a:kexpr`;`b:kexpr`;`fvs:kexpr list`] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[ADD_CLAUSES]]);;
let SOURCE_POS_TELE_SHAPE = prove
 (`!r env ctx prog base n j cur ks nds body ts.
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts ==>
   LENGTH ks=n /\ LENGTH nds=n /\ ?fvs. source_openPisAtFvars n cur(base+j)=SOME(fvs,body)`,
  MESON_TAC[SOURCE_POS_DERIV_TELE_SHAPE;SOURCE_POS_TELE_SHAPE_J]);;
let source_positivity_telescope_shape_theorems=[
 "SOURCE_POS_DERIV_TELE_SHAPE",SOURCE_POS_DERIV_TELE_SHAPE;
 "SOURCE_POS_TELE_SHAPE",SOURCE_POS_TELE_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY TELESCOPE SHAPE VERIFIED] %s\n%!" name)source_positivity_telescope_shape_theorems;;
