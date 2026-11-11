(* Exhaustive exact stuck-term transport. The local tactics instantiate the
   proved branch laws at each concrete syntax case; they add no assumptions. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_eta;;
open Source_shift_stuck_parts;;
let source_shift_stuck_facts_tac : tactic = fun (asl,w as g) ->
 let aa=snd(strip_comb(rhs w)) and bb=snd(strip_comb(lhs w)) in
 let mode=List.nth aa 0 and r=List.nth aa 1 and env=List.nth aa 2 and d=List.nth aa 3 in
 let a=List.nth aa 4 and b=List.nth aa 5 in
 let p=hd(snd(strip_comb(List.nth bb 4))) in
 let is_ctor name e=let h,_=strip_comb e in is_const h && fst(dest_const h)=name in
 let facts=ref[SPECL[env;r;p;d;a;b]SOURCE_DEPTH_STUCK_IRREL] in
 if is_ctor "EApp" a && is_ctor "EApp" b then
  facts:=SPECL[env;r;p;d;a;b]SOURCE_DEPTH_STUCK_APPS:: !facts;
 if is_ctor "ELam" a then (let xs=snd(strip_comb a) in
  facts:=SPECL[env;r;mode;p;d;hd xs;List.nth xs 1;b]SOURCE_DEPTH_ETA_CERT:: !facts);
 if is_ctor "ELam" b then (let xs=snd(strip_comb b) in
  facts:=SPECL[env;r;mode;p;d;hd xs;List.nth xs 1;a]SOURCE_DEPTH_ETA_CERT:: !facts);
 if is_ctor "EFVar" a && is_ctor "EFVar" b then
  facts:=SPECL[p;hd(snd(strip_comb a));hd(snd(strip_comb b))]SOURCE_DEPTH_INDEX_INJECTIVE:: !facts;
 if is_ctor "ELit" a then (let s=genvar `:num list` in
  facts:=GEN s(SPECL[env;r;p;d;s;b]SOURCE_DEPTH_STRING_LEFT_CALL):: !facts);
 if is_ctor "ELit" b then (let s=genvar `:num list` in
  facts:=GEN s(SPECL[env;r;p;d;s;a]SOURCE_DEPTH_STRING_RIGHT_CALL):: !facts);
 (itlist(fun th rest -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN rest)(!facts)ALL_TAC)g;;
let source_shift_stuck_match_case_tac : tactic = fun (asl,w as g) ->
 let tm=find_term(fun tm -> let h,args=strip_comb tm in
  is_const h && fst(dest_const h)="_MATCH" && length args=2)w in
 let scrutinee=hd(snd(strip_comb tm)) in
 let vars=frees scrutinee in
 let v=try find(fun v -> type_of v=`:kliteral`)vars with Failure _ ->
  try find(fun v -> type_of v=`:klevel list`)vars with Failure _ ->
  if is_var scrutinee then scrutinee else
  let unshift t=let h,args=strip_comb t in if is_const h && fst(dest_const h)="source_depthShift" then List.nth args 1 else t in
  let app=find_term(fun t -> let h,args=strip_comb t in
   is_const h && fst(dest_const h)="EApp" && length args=2 && is_var(unshift(hd args)))scrutinee in unshift(hd(snd(strip_comb app))) in
 let ty=type_of v in let ct=if ty=`:kexpr` then cases "kexpr" else if ty=`:kliteral` then cases "kliteral" else list_CASES in
 STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC v ct)g;;
let source_shift_stuck_cond_tac =
 COND_CASES_TAC THEN POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN ASM_REWRITE_TAC[];;
let SOURCE_DEPTH_STUCK_BODY = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_defeqStuck mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_defeqStuck mode r env d a b`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  STRIP_TAC THEN source_shift_stuck_facts_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_DEPTH_SHIFT;SOURCE_SHIFT_INDEX]) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_STUCK_APPS_REFERENCE] THEN
  REWRITE_TAC[SOURCE_DEFEQ_STUCK] THEN
  REPEAT(FIRST[
   source_shift_stuck_cond_tac;
   source_shift_stuck_match_case_tac THEN RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_DEPTH_SHIFT]) THEN ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT]]) THEN
  ASM_REWRITE_TAC[]);;
let source_shift_stuck_theorems = ["SOURCE_DEPTH_STUCK_BODY",SOURCE_DEPTH_STUCK_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT STUCK VERIFIED] %s\n%!" name)source_shift_stuck_theorems;;
