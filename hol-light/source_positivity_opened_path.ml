(* The product path retains the actual original annotated opening at
   each reduction step, as well as its normalized syntax. *)
open Con_leche;;
open Source_positivity_scoped_leaf;;
open Source_positivity_field_leaf;;
open Source_positivity_tree;;
open Source_positivity_derivation;;
open Source_frame;;
let SOURCE_POS_OPENED_PATH_RULES,SOURCE_POS_OPENED_PATH_INDUCT,SOURCE_POS_OPENED_PATH_CASES=new_inductive_definition
 `(!r env ctx prog d e w. source_frame d w /\
    (e=w \/ source_call_whnf r env d e=INR w) ==>
    source_posOpenedPath r env ctx prog d e w 0 w) /\
  (!r env ctx prog d e A B nb k leaf.
    source_call_whnf r env d e=INR(EForall A B) /\ source_frame d A /\
    ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))A /\
    source_posOpenedPath r env ctx prog(SUC d)(source_inst1(EFVar d A)0 B)nb k leaf ==>
    source_posOpenedPath r env ctx prog d e(EForall A(source_abstract1 d 0 nb))(SUC k)leaf)`;;
let SOURCE_POS_OPENED_PATH_SCOPED = prove
 (`!r env ctx prog d e nf k leaf. source_posOpenedPath r env ctx prog d e nf k leaf ==>
   source_posScopedPath ctx prog d nf(d+k)leaf`,
  MATCH_MP_TAC SOURCE_POS_OPENED_PATH_INDUCT THEN REWRITE_TAC[ADD_CLAUSES] THEN
  CONJ_TAC THENL
   [MESON_TAC[CONJUNCT1 SOURCE_POS_SCOPED_PATH_RULES];
    MESON_TAC[CONJUNCT2 SOURCE_POS_SCOPED_PATH_RULES;ADD_CLAUSES]]);;
let SOURCE_POS_OPENED_LEAF_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!r env ctx prog dep kb e kind nf ts.
   source_posOpenedLeafJ r env ctx(SourcePosField prog dep kb e kind nf)ts <=>
    source_whnfFrames r env /\ source_frame dep e ==>
    ?k leaf. source_posOpenedPath r env ctx prog dep e nf k leaf /\ source_posFieldLeaf ctx prog leaf ts) /\
  (!r env ctx prog base n j cur ks nds body ts. source_posOpenedLeafJ r env ctx(SourcePosTele prog base n j cur ks nds body)ts <=> T) /\
  (!r env ctx prog hi us ds names holes cs ts. source_posOpenedLeafJ r env ctx(SourcePosCtors prog hi us ds names holes cs)ts <=> T) /\
  (!r env ctx prog us ds grp ts. source_posOpenedLeafJ r env ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_OPENED_LEAF = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posOpenedLeafJ r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN REWRITE_TAC[SOURCE_POS_OPENED_LEAF_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    EXISTS_TAC `0` THEN EXISTS_TAC `if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))e then w else e` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN
    ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_OPENED_PATH_RULES];
    SUBGOAL_THEN `source_frame dep(EForall a b)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    SUBGOAL_THEN `source_frame dep a /\ source_frame(SUC dep)(source_inst1(EFVar dep a)0 b)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check(is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `count:num`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`SUC count`;`leaf:kexpr`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(CONJUNCT2 SOURCE_POS_OPENED_PATH_RULES) THEN EXISTS_TAC `b:kexpr` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`0`;`w:kexpr`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_OPENED_PATH_RULES];
      REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN DISJ2_TAC THEN DISJ1_TAC THEN
      MAP_EVERY EXISTS_TAC[`i:num`;`ty:kexpr`;`h:source_nest_hole`] THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`0`;`w:kexpr`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_OPENED_PATH_RULES];
      REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;
       `SourcePosNode prog prog(SourceNestKey n us(source_take np(getAppArgs w)))grp ts`] THEN
      ASM_REWRITE_TAC[MEM;SOURCE_POS_OCC;SOURCE_POS_KEY]];
    SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`0`;`w:kexpr`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_OPENED_PATH_RULES];
      REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;
       `SourcePosNode prog[](SourceNestKey n us(source_take np(getAppArgs w)))grp ts`] THEN
      ASM_REWRITE_TAC[MEM;SOURCE_POS_OCC;SOURCE_POS_KEY]]]);;
let SOURCE_POS_FIELD_OPENED_LEAF = prove
 (`!r env ctx prog dep kb e kind nf ts.
   source_posDeriv r env ctx(SourcePosField prog dep kb e kind nf)ts /\ source_whnfFrames r env /\ source_frame dep e ==>
   ?k leaf. source_posOpenedPath r env ctx prog dep e nf k leaf /\ source_posFieldLeaf ctx prog leaf ts`,
  MESON_TAC[SOURCE_POS_DERIV_OPENED_LEAF;SOURCE_POS_OPENED_LEAF_J]);;
let source_positivity_opened_path_theorems=[
 "SOURCE_POS_OPENED_PATH_RULES",SOURCE_POS_OPENED_PATH_RULES;
 "SOURCE_POS_OPENED_PATH_INDUCT",SOURCE_POS_OPENED_PATH_INDUCT;
 "SOURCE_POS_OPENED_PATH_CASES",SOURCE_POS_OPENED_PATH_CASES;
 "SOURCE_POS_OPENED_PATH_SCOPED",SOURCE_POS_OPENED_PATH_SCOPED;
 "SOURCE_POS_DERIV_OPENED_LEAF",SOURCE_POS_DERIV_OPENED_LEAF;
 "SOURCE_POS_FIELD_OPENED_LEAF",SOURCE_POS_FIELD_OPENED_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OPENED PATH VERIFIED] %s\n%!" name)source_positivity_opened_path_theorems;;
