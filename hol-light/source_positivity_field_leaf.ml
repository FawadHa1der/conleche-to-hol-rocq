(* A normalized field retains its actual product-opening path and the
   exact hole or child-node occurrence reached by the positivity run. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
let SOURCE_POS_LEAF_PATH_RULES,SOURCE_POS_LEAF_PATH_INDUCT,SOURCE_POS_LEAF_PATH_CASES=new_inductive_definition
 `(!ctx prog d w. source_posLeafPath ctx prog d w d w) /\
  (!ctx prog d A nb leafDepth leaf.
    ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))A /\
    source_posLeafPath ctx prog(SUC d)nb leafDepth leaf ==>
    source_posLeafPath ctx prog d(EForall A(source_abstract1 d 0 nb))leafDepth leaf)`;;
let SOURCE_POS_FIELD_LEAF = new_definition
 `source_posFieldLeaf ctx prog w ts <=>
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))w \/
   (?i ty h. getAppFn w=EFVar i ty /\ source_nestHoleAt ctx prog i=SOME h /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))x)(getAppArgs w) /\
    LENGTH(getAppArgs w)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))) \/
   (?n us np cs ni cty t. getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\
    source_nestContainer ctx n=SOME(np,cs) /\ LENGTH(getAppArgs w)=np+ni /\ ~(n=quotName) /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))x)(source_drop np(getAppArgs w)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(SourceNestKey n us(source_take np(getAppArgs w)))=INR(ni,cty) /\
    MEM t ts /\ source_posOcc t=prog /\ source_posKey t=SourceNestKey n us(source_take np(getAppArgs w)))`;;
let SOURCE_POS_LEAF_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!ctx prog dep kb e kind nf ts. source_posLeafJ ctx(SourcePosField prog dep kb e kind nf)ts <=>
    ?leafDepth leaf. source_posLeafPath ctx prog dep nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts) /\
  (!ctx prog base n j cur ks nds body ts. source_posLeafJ ctx(SourcePosTele prog base n j cur ks nds body)ts <=> T) /\
  (!ctx prog hi us ds names holes cs ts. source_posLeafJ ctx(SourcePosCtors prog hi us ds names holes cs)ts <=> T) /\
  (!ctx prog us ds grp ts. source_posLeafJ ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_LEAF = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posLeafJ ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN REWRITE_TAC[SOURCE_POS_LEAF_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `dep:num` THEN EXISTS_TAC `if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))e then w else e` THEN
    REWRITE_TAC[CONJUNCT1 SOURCE_POS_LEAF_PATH_RULES;SOURCE_POS_FIELD_LEAF] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[CONJUNCT2 SOURCE_POS_LEAF_PATH_RULES];
    MAP_EVERY EXISTS_TAC[`dep:num`;`w:kexpr`] THEN REWRITE_TAC[CONJUNCT1 SOURCE_POS_LEAF_PATH_RULES;SOURCE_POS_FIELD_LEAF] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC[`i:num`;`ty:kexpr`;`h:source_nest_hole`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC[`dep:num`;`w:kexpr`] THEN REWRITE_TAC[CONJUNCT1 SOURCE_POS_LEAF_PATH_RULES;SOURCE_POS_FIELD_LEAF] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;
     `SourcePosNode prog prog(SourceNestKey n us(source_take np(getAppArgs w)))grp ts`] THEN
    ASM_REWRITE_TAC[MEM;SOURCE_POS_OCC;SOURCE_POS_KEY];
    MAP_EVERY EXISTS_TAC[`dep:num`;`w:kexpr`] THEN REWRITE_TAC[CONJUNCT1 SOURCE_POS_LEAF_PATH_RULES;SOURCE_POS_FIELD_LEAF] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;
     `SourcePosNode prog[](SourceNestKey n us(source_take np(getAppArgs w)))grp ts`] THEN
    ASM_REWRITE_TAC[MEM;SOURCE_POS_OCC;SOURCE_POS_KEY]]);;
let SOURCE_POS_FIELD_LEAF_PATH = prove
 (`!r env ctx prog dep kb e kind nf ts. source_posDeriv r env ctx(SourcePosField prog dep kb e kind nf)ts ==>
   ?leafDepth leaf. source_posLeafPath ctx prog dep nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts`,
  MESON_TAC[SOURCE_POS_DERIV_LEAF;SOURCE_POS_LEAF_J]);;
let source_positivity_field_leaf_theorems=[
 "SOURCE_POS_LEAF_PATH_RULES",SOURCE_POS_LEAF_PATH_RULES;
 "SOURCE_POS_LEAF_PATH_INDUCT",SOURCE_POS_LEAF_PATH_INDUCT;
 "SOURCE_POS_LEAF_PATH_CASES",SOURCE_POS_LEAF_PATH_CASES;
 "SOURCE_POS_DERIV_LEAF",SOURCE_POS_DERIV_LEAF;
 "SOURCE_POS_FIELD_LEAF_PATH",SOURCE_POS_FIELD_LEAF_PATH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FIELD LEAF VERIFIED] %s\n%!" name)source_positivity_field_leaf_theorems;;
