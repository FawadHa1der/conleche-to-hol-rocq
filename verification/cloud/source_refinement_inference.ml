(* Success refinement of the actual inference bodies. Each bind keeps the
   same successful intermediate value; case splits inspect only common
   syntax and never assume that a recursive result is successful. *)
open Con_leche;;
open Source_inference;;
open Source_success_refinement;;
let source_refinement_match_case_tac : tactic = fun (asl,w as g) ->
 let allowed=frees w in
 let tm=find_term(fun tm -> let h,args=strip_comb tm in
   is_const h && fst(dest_const h)="_MATCH" && length args=2 &&
   subset(frees(hd args))allowed)w in
 let scrutinee=hd(snd(strip_comb tm)) in
 let h,args=strip_comb scrutinee in
 let scrutinee=if is_const h && fst(dest_const h)="SOME" && length args=1
   then hd args else scrutinee in
 let constructor t=let h,_=strip_comb t in is_const h && mem(fst(dest_const h))
   [",";"EBVar";"EFVar";"ESort";"EApp";"EConst";"ELit";"ELam";"EForall";
    "ELet";"EProj";"SOME";"NONE";"CONS";"NIL"] in
 let h,args=strip_comb scrutinee in
 let scrutinee=if is_const h && fst(dest_const h)="," && length args=2 then
   (try find(fun t -> not(constructor t))args with Failure _ -> scrutinee)
   else scrutinee in
 let scrutinee=if constructor scrutinee then
   find(fun v -> let ctor,_=dest_type(type_of v) in
    mem ctor ["kexpr";"kliteral";"list";"option";"constant_info"])(frees scrutinee)
   else scrutinee in
 let ctor,_=dest_type(type_of scrutinee) in
 let th=if ctor="prod" then PAIR_SURJECTIVE else cases ctor in
 STRUCT_CASES_TAC(ISPEC scrutinee th)g;;
let source_refinement_cond_tac : tactic = fun (asl,w as g) ->
 let allowed=frees w in
 let tm=find_term(fun tm -> let h,args=strip_comb tm in
   is_const h && fst(dest_const h)="COND" && length args=3 &&
   subset(frees(hd args))allowed)w in
 ASM_CASES_TAC(hd(snd(strip_comb tm)))g;;
let source_refinement_tac facts : tactic = fun (asl,_ as g) ->
 (* Project the six call refinements once. Retain the original assumption
    for conditional refinement lemmas and induction hypotheses. *)
 let projections (_,th) acc =
   try let eq = PART_MATCH lhand SOURCE_CALLS_REFINES (concl th) in
       CONJUNCTS (EQ_MP eq th) @ acc
   with Failure _ -> acc in
 let calls = itlist projections asl [] in
 let apply_fact th = MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC in
 (* Commit to one structural step before recursing. In particular the
    continuation is applied to a common value and beta reduced before
    any attempt to split a condition or a pattern match inside it. *)
 let rec descend goal =
   (FIRST [
      MATCH_ACCEPT_TAC SOURCE_RESULT_REFINES_REFL;
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      MAP_FIRST MATCH_ACCEPT_TAC calls;
      FIRST_ASSUM apply_fact;
      MAP_FIRST apply_fact facts;
      MATCH_MP_TAC SOURCE_RESULT_REFINES_BIND THEN CONJ_TAC THENL
       [ALL_TAC; GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[]];
      MATCH_MP_TAC SOURCE_RESULT_REFINES_IF THEN CONJ_TAC THEN DISCH_TAC;
      source_refinement_match_case_tac THEN ASM_REWRITE_TAC[];
      source_refinement_cond_tac THEN ASM_REWRITE_TAC[];
      (fun (_,w) -> failwith ("source_refinement_tac: " ^ string_of_term w))]
    THEN descend) goal in
 descend g;;
let SOURCE_INFER_BODY_REFINES = prove
 (`!full env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_inferBody full left env d e)(source_inferBody full right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INFER_BODY] THEN
  source_refinement_tac[SOURCE_ENSURE_SORT_REFINES;SOURCE_DEFEQ_ARG_REFINES]);;
let SOURCE_INFER_FULL_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_inferFullBody left env d e)(source_inferFullBody right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INFER_FULL_BODY] THEN
  MATCH_MP_TAC SOURCE_INFER_BODY_REFINES THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_INFER_ONLY_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_inferOnlyBody left env d e)(source_inferOnlyBody right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INFER_ONLY_BODY] THEN
  MATCH_MP_TAC SOURCE_INFER_BODY_REFINES THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_INFER_IO_BODY_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_inferOnlyBody(source_ioView left)env d e)
    (source_inferOnlyBody(source_ioView right)env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_INFER_ONLY_REFINES THEN
  MATCH_MP_TAC SOURCE_CALLS_REFINES_IO THEN FIRST_ASSUM ACCEPT_TAC);;
let source_refinement_inference_theorems=[
 "SOURCE_INFER_BODY_REFINES",SOURCE_INFER_BODY_REFINES;
 "SOURCE_INFER_FULL_REFINES",SOURCE_INFER_FULL_REFINES;
 "SOURCE_INFER_ONLY_REFINES",SOURCE_INFER_ONLY_REFINES;
 "SOURCE_INFER_IO_BODY_REFINES",SOURCE_INFER_IO_BODY_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REFINEMENT INFERENCE VERIFIED] %s\n%!" name)source_refinement_inference_theorems;;
