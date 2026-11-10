(* Exhaustive major preparation when stored rules have no eta branch.
   The K and And branches expose their actual checked-fabrication calls. *)
open Con_leche;;
open Source_major;;
open Source_major_sound;;
open Source_knot_shapes;;
open Source_semantic_services;;
let source_major_case_tac : tactic = fun (asl,w as g) ->
  let a,_=dest_imp w in
  if is_exists a then
    let v,_=dest_exists a in
    let v=variant(frees w @ freesl(List.map(concl o snd)asl)) v in
    DISCH_THEN(X_CHOOSE_THEN v(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) g else
  let head,args=strip_comb(lhs a) in
  match fst(dest_const head),args with
  | "COND",test::_ -> (ASM_CASES_TAC test THEN ASM_REWRITE_TAC[]) g
  | "_MATCH",scrutinee::_ ->
      let sh,ss=strip_comb scrutinee in
      let scrutinee=if is_const sh && fst(dest_const sh)="CONS" then List.nth ss 1 else
        if is_const sh && fst(dest_const sh)="SOME" then hd ss else scrutinee in
      let ty=type_of scrutinee in
      let ind=if ty=`:constant_info option` then "option" else
        if ty=`:constant_info` then "constant_info" else
        if ty=`:kexpr` then "kexpr" else
        if ty=`:rec_rule list` then "list" else failwith "source_major_case_tac: scrutinee" in
      ((REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC))(ISPEC scrutinee(cases ind)) THEN ASM_REWRITE_TAC[] THEN
       RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN ASM_REWRITE_TAC[]) g
  | "source_bind",_ ->
      let v=variant(frees w @ freesl(List.map(concl o snd)asl)) `next:kexpr` in
      (REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
       DISCH_THEN(X_CHOOSE_THEN v(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) g
  | _ -> failwith "source_major_case_tac";;
let SOURCE_MAJOR_NONETA_OUTPUT = prove
 (`!mode calls env d recName rules major out. ALL(\rl. ~rr_eta rl)rules ==>
   source_majorToCtor mode calls env d recName rules major=INR out ==>
   out=major \/ ?tmaj fab. source_checkedFabrication mode calls env d tmaj major fab=INR out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TO_CTOR] THEN
  REPEAT(source_major_case_tac THEN REWRITE_TAC[injectivity "sum"]) THEN ASM_MESON_TAC[]);;
let SOURCE_MAJOR_NONETA_SOUND = prove
 (`!S cval env phi mode calls d recName rules major out. ALL(\rl. ~rr_eta rl)rules /\
   (!tmaj fab out. source_checkedFabrication mode calls env d tmaj major fab=INR out ==>
     source_redClaim S cval env phi d major out) /\
   source_majorToCtor mode calls env d recName rules major=INR out ==>
   source_redClaim S cval env phi d major out`,
  MESON_TAC[SOURCE_MAJOR_NONETA_OUTPUT;SOURCE_RED_REFL]);;
let SOURCE_PREPARE_NONETA_SOUND = prove
 (`!S cval env phi mode calls d recName rules major out. SetTheory S /\ GradedEnvModel S env cval /\
   ALL(\rl. ~rr_eta rl)rules /\
   (!e e'. source_call_whnf calls env d e=INR e' ==> source_redClaim S cval env phi d e e') /\
   (!tmaj e fab e'. source_checkedFabrication mode calls env d tmaj e fab=INR e' ==>
     source_redClaim S cval env phi d e e') /\
   source_prepareMajor mode calls env d recName rules major=INR out ==>
   source_redClaim S cval env phi d major out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PREPARE_MAJOR_SOUND THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`calls:source_calls`;`recName:kname`;`rules:rec_rule list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_MAJOR_NONETA_SOUND]);;
let SOURCE_PREPARE_NONETA_KNOT = prove
 (`!S cval env phi coreMode mode limit fuel d recName rules major out.
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   ALL(\rl. ~rr_eta rl)rules /\
   (!n. n<=limit ==> source_callsSound S cval env phi(source_pureKnot coreMode n)) /\ fuel<=limit /\
   source_prepareMajor mode(source_pureKnot coreMode fuel)env d recName rules major=INR out ==>
   source_redClaim S cval env phi d major out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_PREPARE_NONETA_SOUND THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_pureKnot coreMode fuel`;`recName:kname`;`rules:rec_rule list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`tmaj:kexpr`;`e:kexpr`;`fab:kexpr`;`e':kexpr`] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_pureKnot coreMode`;`env:kenv`;
    `phi:kname->num`;`limit:num`;`fuel:num`;`mode:source_mode`;`d:num`;`tmaj:kexpr`;`e:kexpr`;`fab:kexpr`;`e':kexpr`]
    SOURCE_CHECKED_FABRICATION_FUEL) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_HEREDITARY_RECURSION] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND]);;
let source_major_noneta_theorems = [
 "SOURCE_MAJOR_NONETA_OUTPUT",SOURCE_MAJOR_NONETA_OUTPUT;
 "SOURCE_MAJOR_NONETA_SOUND",SOURCE_MAJOR_NONETA_SOUND;
 "SOURCE_PREPARE_NONETA_SOUND",SOURCE_PREPARE_NONETA_SOUND;
 "SOURCE_PREPARE_NONETA_KNOT",SOURCE_PREPARE_NONETA_KNOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MAJOR NONETA VERIFIED] %s\n%!" name)source_major_noneta_theorems;;
