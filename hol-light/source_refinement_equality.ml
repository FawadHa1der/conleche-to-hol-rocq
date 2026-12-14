(* Success refinement through the exact lazy-delta and equality body.
   Both bounded delta loops are handled by induction on their own fuel. *)
open Con_leche;;
open Source_inference;;
open Source_defeq_body;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_refinement_normalization;;
open Source_refinement_certificates;;
let SOURCE_BOOL_TRUE_REFINES = prove
 (`!env left right d a. source_callsRefines env left right ==>
   source_resultRefines(source_boolTrueShortcut left env d a)(source_boolTrueShortcut right env d a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BOOL_TRUE_SHORTCUT;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let SOURCE_DEFEQ_OFFSET_REFINES = prove
 (`!env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_defeqOffset left env d a b)(source_defeqOffset right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_OFFSET;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let SOURCE_UNFOLD_PROJ_APP_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_tryUnfoldProjApp left env d e)(source_tryUnfoldProjApp right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TRY_UNFOLD_PROJ_APP;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let SOURCE_DELTA_QUICK_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_deltaQuick mode left env d a b)(source_deltaQuick mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DELTA_QUICK;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_QUICK_REFINES]);;
let SOURCE_DELTA_LEFT_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_deltaLeft mode left env d a b)(source_deltaLeft mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DELTA_LEFT;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DELTA_QUICK_REFINES]);;
let SOURCE_DELTA_RIGHT_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_deltaRight mode left env d a b)(source_deltaRight mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DELTA_RIGHT;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DELTA_QUICK_REFINES]);;
let SOURCE_DELTA_BOTH_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_deltaBoth mode left env d a b)(source_deltaBoth mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DELTA_BOTH;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DELTA_QUICK_REFINES]);;
let SOURCE_LAZY_DELTA_STEP_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_lazyDeltaStep mode left env d a b)(source_lazyDeltaStep mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_STEP;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DELTA_LEFT_REFINES;SOURCE_DELTA_RIGHT_REFINES;SOURCE_DELTA_BOTH_REFINES;SOURCE_DELTA_QUICK_REFINES;SOURCE_UNFOLD_PROJ_APP_REFINES;SOURCE_DEFEQ_SPINE_REFINES]);;
let SOURCE_LAZY_DELTA_REFINES = prove
 (`!fuel mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_lazyDeltaReduction mode left env d fuel a b)
    (source_lazyDeltaReduction mode right env d fuel a b)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION] THEN
  source_refinement_tac[SOURCE_DEFEQ_OFFSET_REFINES;SOURCE_REDUCE_NAT_REFINES;SOURCE_LAZY_DELTA_STEP_REFINES]);;
let SOURCE_LAZY_DELTA_PROJ_REFINES = prove
 (`!fuel mode env left right d sn i a b. source_callsRefines env left right ==>
   source_resultRefines(source_lazyDeltaProjReduction mode left env d sn i fuel a b)
    (source_lazyDeltaProjReduction mode right env d sn i fuel a b)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_PROJ_REDUCTION] THEN
  source_refinement_tac[SOURCE_LAZY_DELTA_STEP_REFINES;SOURCE_REDUCE_PROJ_CORE_REFINES]);;
let SOURCE_DEFEQ_PROJ_PAIR_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_defeqProjPair mode left env d a b)(source_defeqProjPair mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_PROJ_PAIR;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_LAZY_DELTA_PROJ_REFINES]);;
let SOURCE_DEFEQ_STUCK_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_defeqStuck mode left env d a b)(source_defeqStuck mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEFEQ_STUCK;LET_DEF;LET_END_DEF] THEN
  (* Only string literals and applications of nullary constants need
     nested patterns. Never split an arbitrary application argument. *)
  REPEAT((fun ((_,w) as g) ->
    let tm=find_term(fun t -> let h,args=strip_comb t in
      is_const h && fst(dest_const h)="_MATCH" && length args=2)w in
    let subject=hd(snd(strip_comb tm)) in
    let vars=frees subject in
    let v,ct=
      try find(fun v -> type_of v=`:kliteral`)vars,cases "kliteral" with Failure _ ->
      try find(fun v -> type_of v=`:klevel list`)vars,list_CASES with Failure _ ->
      let app=find_term(fun t -> let h,args=strip_comb t in
        is_const h && fst(dest_const h)="EApp" && length args=2 && is_var(hd args))subject in
      hd(snd(strip_comb app)),cases "kexpr" in
    STRUCT_CASES_TAC(ISPEC v ct)g) THEN ASM_REWRITE_TAC[]) THEN
  source_refinement_tac[SOURCE_STUCK_IRREL_REFINES;SOURCE_DEFEQ_LIST_REFINES;SOURCE_ETA_CERT_REFINES]);;
let SOURCE_DEFEQ_BODY_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_defeqBody mode left env d a b)(source_defeqBody mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_BODY;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_BOOL_TRUE_REFINES;SOURCE_QUICK_REFINES;SOURCE_PROP_IRREL_REFINES;SOURCE_LAZY_DELTA_REFINES;SOURCE_DEFEQ_PROJ_PAIR_REFINES;SOURCE_DEFEQ_STUCK_REFINES]);;
let source_refinement_equality_theorems=[
 "SOURCE_BOOL_TRUE_REFINES",SOURCE_BOOL_TRUE_REFINES;
 "SOURCE_DEFEQ_OFFSET_REFINES",SOURCE_DEFEQ_OFFSET_REFINES;
 "SOURCE_UNFOLD_PROJ_APP_REFINES",SOURCE_UNFOLD_PROJ_APP_REFINES;
 "SOURCE_DELTA_QUICK_REFINES",SOURCE_DELTA_QUICK_REFINES;
 "SOURCE_DELTA_LEFT_REFINES",SOURCE_DELTA_LEFT_REFINES;
 "SOURCE_DELTA_RIGHT_REFINES",SOURCE_DELTA_RIGHT_REFINES;
 "SOURCE_DELTA_BOTH_REFINES",SOURCE_DELTA_BOTH_REFINES;
 "SOURCE_LAZY_DELTA_STEP_REFINES",SOURCE_LAZY_DELTA_STEP_REFINES;
 "SOURCE_LAZY_DELTA_REFINES",SOURCE_LAZY_DELTA_REFINES;
 "SOURCE_LAZY_DELTA_PROJ_REFINES",SOURCE_LAZY_DELTA_PROJ_REFINES;
 "SOURCE_DEFEQ_PROJ_PAIR_REFINES",SOURCE_DEFEQ_PROJ_PAIR_REFINES;
 "SOURCE_DEFEQ_STUCK_REFINES",SOURCE_DEFEQ_STUCK_REFINES;
 "SOURCE_DEFEQ_BODY_REFINES",SOURCE_DEFEQ_BODY_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REFINEMENT EQUALITY VERIFIED] %s\n%!" name)source_refinement_equality_theorems;;

