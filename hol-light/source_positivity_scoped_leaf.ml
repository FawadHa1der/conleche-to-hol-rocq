(* The actual positivity callbacks retain a framed product path. These
   intermediate frames justify reopening each normalized binder exactly. *)
open Con_leche;;
open Source_positivity_field_leaf;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
open Source_positivity_frames;;
open Source_frame;;
let SOURCE_POS_SCOPED_PATH_RULES,SOURCE_POS_SCOPED_PATH_INDUCT,SOURCE_POS_SCOPED_PATH_CASES=new_inductive_definition
 `(!ctx prog d w. source_frame d w ==> source_posScopedPath ctx prog d w d w) /\
  (!ctx prog d A nb leafDepth leaf.
    source_frame d A /\
    ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))A /\
    source_posScopedPath ctx prog(SUC d)nb leafDepth leaf ==>
    source_posScopedPath ctx prog d(EForall A(source_abstract1 d 0 nb))leafDepth leaf)`;;
let SOURCE_POS_SCOPED_PATH_FRAME = prove
 (`!ctx prog d nf leafDepth leaf. source_posScopedPath ctx prog d nf leafDepth leaf ==>
   source_frame d nf /\ source_frame leafDepth leaf /\ source_posLeafPath ctx prog d nf leafDepth leaf`,
  MATCH_MP_TAC SOURCE_POS_SCOPED_PATH_INDUCT THEN CONJ_TAC THENL
   [MESON_TAC[CONJUNCT1 SOURCE_POS_LEAF_PATH_RULES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_FRAME_INFERRED_PI;CONJUNCT2 SOURCE_POS_LEAF_PATH_RULES]]);;
let SOURCE_POS_SCOPED_LEAF_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!r env ctx prog dep kb e kind nf ts. source_posScopedLeafJ r env ctx(SourcePosField prog dep kb e kind nf)ts <=>
    source_whnfFrames r env /\ source_frame dep e ==>
    ?leafDepth leaf. source_posScopedPath ctx prog dep nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts) /\
  (!r env ctx prog base n j cur ks nds body ts. source_posScopedLeafJ r env ctx(SourcePosTele prog base n j cur ks nds body)ts <=> T) /\
  (!r env ctx prog hi us ds names holes cs ts. source_posScopedLeafJ r env ctx(SourcePosCtors prog hi us ds names holes cs)ts <=> T) /\
  (!r env ctx prog us ds grp ts. source_posScopedLeafJ r env ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_SCOPED_LEAF = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posScopedLeafJ r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN REWRITE_TAC[SOURCE_POS_SCOPED_LEAF_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    EXISTS_TAC `dep:num` THEN EXISTS_TAC `if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))e then w else e` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN
    ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_SCOPED_PATH_RULES];
    SUBGOAL_THEN `source_frame dep(EForall a b)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    SUBGOAL_THEN `source_frame dep a /\ source_frame(SUC dep)(source_inst1(EFVar dep a)0 b)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check(is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `leafDepth:num`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`leafDepth:num`;`leaf:kexpr`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(CONJUNCT2 SOURCE_POS_SCOPED_PATH_RULES) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`dep:num`;`w:kexpr`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_SCOPED_PATH_RULES];
      REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN DISJ2_TAC THEN DISJ1_TAC THEN
      MAP_EVERY EXISTS_TAC[`i:num`;`ty:kexpr`;`h:source_nest_hole`] THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`dep:num`;`w:kexpr`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_SCOPED_PATH_RULES];
      REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;
       `SourcePosNode prog prog(SourceNestKey n us(source_take np(getAppArgs w)))grp ts`] THEN
      ASM_REWRITE_TAC[MEM;SOURCE_POS_OCC;SOURCE_POS_KEY]];
    SUBGOAL_THEN `source_frame dep w` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WHNF_FRAMES];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`dep:num`;`w:kexpr`] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CONJUNCT1 SOURCE_POS_SCOPED_PATH_RULES];
      REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;
       `SourcePosNode prog[](SourceNestKey n us(source_take np(getAppArgs w)))grp ts`] THEN
      ASM_REWRITE_TAC[MEM;SOURCE_POS_OCC;SOURCE_POS_KEY]]]);;
let SOURCE_POS_FIELD_SCOPED_LEAF = prove
 (`!r env ctx prog dep kb e kind nf ts.
   source_posDeriv r env ctx(SourcePosField prog dep kb e kind nf)ts /\ source_whnfFrames r env /\ source_frame dep e ==>
   ?leafDepth leaf. source_posScopedPath ctx prog dep nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts`,
  MESON_TAC[SOURCE_POS_DERIV_SCOPED_LEAF;SOURCE_POS_SCOPED_LEAF_J]);;
let source_positivity_scoped_leaf_theorems=[
 "SOURCE_POS_SCOPED_PATH_RULES",SOURCE_POS_SCOPED_PATH_RULES;
 "SOURCE_POS_SCOPED_PATH_INDUCT",SOURCE_POS_SCOPED_PATH_INDUCT;
 "SOURCE_POS_SCOPED_PATH_CASES",SOURCE_POS_SCOPED_PATH_CASES;
 "SOURCE_POS_SCOPED_PATH_FRAME",SOURCE_POS_SCOPED_PATH_FRAME;
 "SOURCE_POS_DERIV_SCOPED_LEAF",SOURCE_POS_DERIV_SCOPED_LEAF;
 "SOURCE_POS_FIELD_SCOPED_LEAF",SOURCE_POS_FIELD_SCOPED_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SCOPED LEAF VERIFIED] %s\n%!" name)source_positivity_scoped_leaf_theorems;;
