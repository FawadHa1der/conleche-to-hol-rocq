(* The actual reduction function fixes normalized field/telescope outputs;
   distinct fresh/cache visits may have different forests but agree on the
   constructor normal form recorded for generated K.53 fields. *)
open Con_leche;;
open Source_positivity_derivation;;
let SOURCE_POS_J_OUTPUTS = new_recursive_definition source_pos_judgement_RECURSION
 `(!r env ctx prog dep kb e k nf. source_posJOutputs r env ctx(SourcePosField prog dep kb e k nf) <=>
    !k' nf' ts'. source_posDeriv r env ctx(SourcePosField prog dep kb e k' nf')ts' ==> k=k' /\ nf=nf') /\
  (!r env ctx prog base n j cur ks nds body. source_posJOutputs r env ctx(SourcePosTele prog base n j cur ks nds body) <=>
    !ks' nds' body' ts'. source_posDeriv r env ctx(SourcePosTele prog base n j cur ks' nds' body')ts' ==>
      ks=ks' /\ nds=nds' /\ body=body') /\
  (!r env ctx prog hi us ds names holes cs. source_posJOutputs r env ctx(SourcePosCtors prog hi us ds names holes cs) <=> T) /\
  (!r env ctx prog us ds grp. source_posJOutputs r env ctx(SourcePosFrame prog us ds grp) <=> T)`;;
let source_pos_same_call_tac name (asl,w as g) =
  let matches th = try let l,_=dest_eq(concl th) in fst(dest_const(fst(strip_comb l)))=name with Failure _ -> false in
  let ths=filter matches(map snd asl) in
  let pair=try Some(find (fun(a,b)->aconv(lhand(concl a))(lhand(concl b)))
    (flat(map(fun a->map(fun b->a,b)(filter(fun b->not(aconv(concl a)(concl b)))ths))ths))) with Failure _ -> None in
  match pair with None -> ALL_TAC g | Some(a,b) ->
   STRIP_ASSUME_TAC(REWRITE_RULE[injectivity "sum";injectivity "kexpr";distinctness "kexpr"](TRANS(SYM a)b))g;;
let source_pos_unique_cases_tac =
  ONCE_REWRITE_TAC[SOURCE_POS_DERIV_CASES] THEN
  REWRITE_TAC[injectivity "source_pos_judgement";distinctness "source_pos_judgement";
    NOT_SUC;SUC_INJ;UNWIND_THM1;UNWIND_THM2] THEN
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN
  source_pos_same_call_tac "source_call_whnf" THEN REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[getAppFn;injectivity "kexpr";distinctness "kexpr"]) THEN
  source_pos_same_call_tac "getAppFn" THEN REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];;
let SOURCE_POS_DERIV_OUTPUTS = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posJOutputs r env ctx j`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN REWRITE_TAC[SOURCE_POS_J_OUTPUTS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [STRIP_TAC THEN REPEAT GEN_TAC THEN source_pos_unique_cases_tac;
    STRIP_TAC THEN REPEAT GEN_TAC THEN source_pos_unique_cases_tac;
    STRIP_TAC THEN REPEAT GEN_TAC THEN source_pos_unique_cases_tac;
    STRIP_TAC THEN REPEAT GEN_TAC THEN source_pos_unique_cases_tac;
    STRIP_TAC THEN REPEAT GEN_TAC THEN source_pos_unique_cases_tac;
    source_pos_unique_cases_tac;
    STRIP_TAC THEN REPEAT GEN_TAC THEN source_pos_unique_cases_tac]);;
let SOURCE_POS_TELE_OUTPUTS_UNIQUE = prove
 (`!r env ctx prog base n j cur ks nds body ts ks' nds' body' ts'.
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks' nds' body')ts' ==>
   ks=ks' /\ nds=nds' /\ body=body'`,
  MESON_TAC[SOURCE_POS_DERIV_OUTPUTS;SOURCE_POS_J_OUTPUTS]);;
let source_positivity_output_unique_theorems=[
 "SOURCE_POS_DERIV_OUTPUTS",SOURCE_POS_DERIV_OUTPUTS;
 "SOURCE_POS_TELE_OUTPUTS_UNIQUE",SOURCE_POS_TELE_OUTPUTS_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OUTPUT UNIQUE VERIFIED] %s\n%!" name)source_positivity_output_unique_theorems;;
