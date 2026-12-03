(* A recursive restored field cannot end at an ordinary positivity leaf:
   every peeled product domain is free of the active occurrences. *)
open Con_leche;;
open Source_positivity_field_leaf;;
open Source_ordinary_positivity;;
open Source_ordinary_hole_restoration;;
let SOURCE_POS_LEAF_PATH_NO_OCC = prove
 (`!ctx prog d nf leafDepth leaf. source_posLeafPath ctx prog d nf leafDepth leaf ==>
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf ==>
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))nf`,
  MATCH_MP_TAC SOURCE_POS_LEAF_PATH_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_OCC;DE_MORGAN_THM] THEN
    MESON_TAC[SOURCE_ABSTRACT_NO_OCCURRENCE]]);;
let SOURCE_POS_RESTORED_LEAF_OCCURS = prove
 (`!ctx prog d nf leafDepth leaf.
   source_posLeafPath ctx prog d nf leafDepth leaf /\
   source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)nf) ==>
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf`,
  MESON_TAC[SOURCE_POS_LEAF_PATH_NO_OCC;SOURCE_ORDINARY_HOLE_RESTORATION]);;
let SOURCE_POS_RESTORED_LEAF_CASES = prove
 (`!ctx prog d nf leafDepth leaf ts.
   source_posLeafPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts /\
   source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)nf) ==>
   (?i ty h. getAppFn leaf=EFVar i ty /\ source_nestHoleAt ctx prog i=SOME h /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(getAppArgs leaf) /\
    LENGTH(getAppArgs leaf)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))) \/
   (?n us np cs ni cty t. getAppFn leaf=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
    source_nestContainer ctx n=SOME(np,cs) /\ LENGTH(getAppArgs leaf)=np+ni /\ ~(n=quotName) /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(source_drop np(getAppArgs leaf)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np(getAppArgs leaf)))=INR(ni,cty) /\
    MEM t ts /\ source_posOcc t=prog /\ source_posKey t=SourceNestKey n us(source_take np(getAppArgs leaf)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))leaf`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_RESTORED_LEAF_OCCURS THEN MAP_EVERY EXISTS_TAC[`d:num`;`nf:kexpr`;`leafDepth:num`] THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `source_posFieldLeaf ctx prog leaf ts` THEN ASM_REWRITE_TAC[SOURCE_POS_FIELD_LEAF]]);;
let source_positivity_leaf_occurrence_theorems=[
 "SOURCE_POS_LEAF_PATH_NO_OCC",SOURCE_POS_LEAF_PATH_NO_OCC;
 "SOURCE_POS_RESTORED_LEAF_OCCURS",SOURCE_POS_RESTORED_LEAF_OCCURS;
 "SOURCE_POS_RESTORED_LEAF_CASES",SOURCE_POS_RESTORED_LEAF_CASES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY LEAF OCCURRENCE VERIFIED] %s\n%!" name)source_positivity_leaf_occurrence_theorems;;
