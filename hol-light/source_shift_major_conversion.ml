(* The complete raw major conversion preserves frames and commutes with
   depth renaming, including all three exact normalized-type rescue branches. *)
open Con_leche;;
open Source_major_branches;;
open Source_shift_major_branches;;
let SOURCE_DEPTH_MAJOR_TYPED = prove
 (`!env r mode branch rl cvj cnP tn cvT caps p d major.
   source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d major ==>
   source_majorTyped mode r env(SUC d)branch rl cvj cnP tn cvT caps(source_depthShift p major)=
   source_depthMap(source_depthShift p)(source_majorTyped mode r env d branch rl cvj cnP tn cvT caps major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TYPED] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tm:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tm` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_MAJOR_AFTER THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_MAJOR_TYPED_FRAME = prove
 (`!mode r env d branch rl cvj cnP tn cvT caps major v. source_frame d major /\
   source_majorTyped mode r env d branch rl cvj cnP tn cvT caps major=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TYPED;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_MAJOR_AFTER_FRAME]);;
let source_major_conversion_cases_tac : tactic = fun (asl,w as g) ->
 let tm=find_term(fun tm -> let h,args=strip_comb tm in is_const h && fst(dest_const h)="_MATCH" && length args=2)w in
 let scrutinee=hd(snd(strip_comb tm)) in
 let h,args=strip_comb scrutinee in
 let scrutinee=if is_const h && fst(dest_const h)="CONS" then List.nth args 1 else
  if is_const h && fst(dest_const h)="SOME" then hd args else scrutinee in
 let ty=type_of scrutinee in
 let ctor,_=dest_type ty in
 let ct=if ctor="list" then list_CASES else if ctor="option" then cases "option" else
  if ty=`:constant_info` then cases "constant_info" else if ty=`:kexpr` then cases "kexpr" else failwith "major conversion cases" in
 STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC scrutinee ct)g;;
let SOURCE_DEPTH_MAJOR_CONVERSION = prove
 (`!env r mode p d c rules major. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d major ==>
   source_majorToCtor mode r env(SUC d)c rules(source_depthShift p major)=
   source_depthMap(source_depthShift p)(source_majorToCtor mode r env d c rules major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SOURCE_MAJOR_CONVERSION_REFERENCE;SOURCE_MAJOR_CONVERSION;SOURCE_DEPTH_CTOR_APP] THEN
  REPEAT(FIRST[
   COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_MAJOR_TYPED];
   source_major_conversion_cases_tac THEN ASM_SIMP_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_MAJOR_TYPED]]));;
let SOURCE_MAJOR_CONVERSION_FRAME = prove
 (`!mode r env d c rules major v. source_frame d major /\ source_majorToCtor mode r env d c rules major=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM SOURCE_MAJOR_CONVERSION_REFERENCE;SOURCE_MAJOR_CONVERSION] THEN
  REPEAT(FIRST[
   COND_CASES_TAC THEN ASM_REWRITE_TAC[];
   source_major_conversion_cases_tac THEN ASM_REWRITE_TAC[]]) THEN
  ASM_MESON_TAC[SOURCE_MAJOR_TYPED_FRAME;injectivity "sum"]);;
let source_shift_major_conversion_theorems=[
 "SOURCE_DEPTH_MAJOR_TYPED",SOURCE_DEPTH_MAJOR_TYPED;
 "SOURCE_MAJOR_TYPED_FRAME",SOURCE_MAJOR_TYPED_FRAME;
 "SOURCE_DEPTH_MAJOR_CONVERSION",SOURCE_DEPTH_MAJOR_CONVERSION;
 "SOURCE_MAJOR_CONVERSION_FRAME",SOURCE_MAJOR_CONVERSION_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT MAJOR CONVERSION VERIFIED] %s\n%!" name)source_shift_major_conversion_theorems;;
