(* Positivity-record agreement for each generated class constructor. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_class_read;;
open Source_class_records;;
open Source_class_generate;;
open Source_target_params;;
open Source_target_major;;
let SOURCE_TARGET_K53 = new_definition
 `source_targetK53 r env p formerTys mc tele majDom f=match source_stripPis(LENGTH tele)f with
   NONE -> INR F | SOME(teleW,leafW) ->
    if ~(MAP source_eraseFVarTys teleW=MAP source_eraseFVarTys tele) then INR F else
    match getAppFn leafW,getAppFn majDom with EConst i' us',EConst i us ->
     if i'=i /\ LENGTH(getAppArgs leafW)=LENGTH(getAppArgs majDom) /\
       MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs leafW))=
        MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs majDom)) /\
       source_nestOcc(source_memberNames p)0 0(mkAppN(EConst i' us')(source_take(source_majorNumParams mc)(getAppArgs leafW))) then
      source_targetClassMatch r env p formerTys(source_majorOpeners mc)(source_majorLevels mc)(source_majorArgs mc)us'
       (source_take(source_majorNumParams mc)(getAppArgs leafW)) else INR F
     | _ -> INR F`;;
let SOURCE_CLASS_MINOR_SLOT = new_definition
 `source_classMinorSlot rd c ctor=match source_filterMap(\s. match source_nthOption(source_readSlots rd)s with
   SOME(SourceMinor c' ctor' ihs) -> if c'=c /\ ctor'=ctor then SOME(s,ihs) else NONE | _ -> NONE)
   (list_of_seq I(LENGTH(source_readSlots rd))) with [x] -> INR x | _ -> source_fail SourceInvalid SourceParameterMismatch`;;
let SOURCE_CLASS_FIELDS_OF = new_recursive_definition list_RECURSION
 `(!p ihs i. source_classFieldsOf p ihs i []=INR []) /\
  (!f fs p ihs i. source_classFieldsOf p ihs i(CONS f fs)=
   let w=source_fvarTypeD f in
   source_bind(match source_nestOcc(source_memberNames p)0 0 w,FILTER(\q:num#num. FST q=i)ihs with
    F,[] -> INR SourceFieldOrdinary
    | T,[(j,t)] -> INR(SourceFieldRecursive t(LENGTH(FST(source_piBinders w))))
    | _ -> source_fail SourceInvalid SourceNonValidOccurrence)(\k.
   source_bind(source_classFieldsOf p ihs(SUC i)fs)(\ks. INR(CONS k ks))))`;;
let SOURCE_CLASS_NODES_AGREE = new_recursive_definition list_RECURSION
 `(!r env p formerTys mc tele leaf fvs i. source_classNodesAgree r env p formerTys mc tele leaf fvs i []=INR T) /\
  (!e es r env p formerTys mc tele leaf fvs i. source_classNodesAgree r env p formerTys mc tele leaf fvs i(CONS e es)=
   source_bind(source_unwrap SourceInvalid SourceCtorTelescope(source_nthOption
    (match source_targetPiDomsWith fvs(source_nfType e) with SOME xs -> xs | NONE -> [])i))(\f.
   source_bind(source_targetK53 r env p formerTys mc tele leaf f)(\ok.
   source_bind(source_guard ok SourceInvalid SourceNonValidOccurrence)(\unused.
    source_classNodesAgree r env p formerTys mc tele leaf fvs i es))))`;;
let SOURCE_CLASS_LEAF_AT = new_definition
 `source_classLeafAt m leaf <=> match getAppFn leaf with EConst i us -> i=source_majorInd m | _ -> F`;;
let SOURCE_CLASS_FIELDS_AGREE = new_recursive_definition list_RECURSION
 `(!r env p formerTys ms fvs es i. source_classFieldsAgree r env p formerTys ms fvs es i []=INR T) /\
  (!k ks r env p formerTys ms fvs es i. source_classFieldsAgree r env p formerTys ms fvs es i(CONS k ks)=
   match k with SourceFieldOrdinary -> source_classFieldsAgree r env p formerTys ms fvs es(SUC i)ks
   | SourceFieldRecursive t tele ->
    source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_stripPis tele(source_fvarTypeD(source_getDefault fvs i(EBVar 0)))))(\q.
    source_bind(source_guard(source_classLeafAt(source_getDefault ms t source_defaultMajor)(SND q))SourceInvalid SourceNonValidOccurrence)(\unused.
    source_bind(source_classNodesAgree r env p formerTys(source_getDefault ms t source_defaultMajor)(FST q)(SND q)fvs i es)(\unused.
     source_classFieldsAgree r env p formerTys ms fvs es(SUC i)ks))))`;;
let SOURCE_CLASS_CTOR_OF = new_definition
 `source_classCtorOf r env p formerTys rd ms c ca=
   let es=FILTER(\e. source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor)) in
   source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_nthOption es 0))(\e0.
   source_bind(source_classMinorSlot rd c(cv_name(FST ca)))(\q.
   source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_openPisAtFvars(SND ca)(source_nfType e0)(source_bs_nP p+source_blockK p)))(\oq.
   source_bind(source_classFieldsOf p(SND q)0(FST oq))(\ks.
   source_bind(source_classFieldsAgree r env p formerTys ms(FST oq)es 0 ks)(\unused.
   let m=source_getDefault ms c source_defaultMajor in
   source_bind(source_unwrap SourceInternal SourceContainerParameters(source_instPisWith(source_majorArgs m)(source_targetCtorAt m(FST ca))))(\tyd.
    INR(SourceClassCtor(FST ca)(SND ca)ks tyd(source_nfType e0))))))))`;;
let SOURCE_CLASS_CTORS_OF = new_definition
 `source_classCtorsOf r env p formerTys rd ms c=source_resultMapM(source_classCtorOf r env p formerTys rd ms c)`;;
let SOURCE_CLASSES_CTORS = new_recursive_definition list_RECURSION
 `(!r env p formerTys rd ms c. source_classesCtors r env p formerTys rd ms c []=INR []) /\
  (!m rest r env p formerTys rd ms c. source_classesCtors r env p formerTys rd ms c(CONS m rest)=
   source_bind(source_classCtorsOf r env p formerTys rd ms c(source_majorCtors m))(\xs.
   source_bind(source_classesCtors r env p formerTys rd ms(SUC c)rest)(\xss. INR(CONS xs xss))))`;;
let SOURCE_CLASS_FIELDS_LENGTH = prove
 (`!fs p ihs i ks. source_classFieldsOf p ihs i fs=INR ks ==> LENGTH ks=LENGTH fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_FIELDS_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]);;
let SOURCE_CLASS_NODES_UNIT = prove
 (`!es r env p tys mc tele leaf fvs i out. source_classNodesAgree r env p tys mc tele leaf fvs i es=INR out ==> out=T`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_NODES_AGREE;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_NODES_RUN = prove
 (`!es r env p tys mc tele leaf fvs i.
   source_classNodesAgree r env p tys mc tele leaf fvs i es=INR T <=>
   ALL(\e. ?f. source_nthOption(match source_targetPiDomsWith fvs(source_nfType e) with SOME xs -> xs | NONE -> [])i=SOME f /\
    source_targetK53 r env p tys mc tele leaf f=INR T)es`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CLASS_NODES_AGREE;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;ALL] THEN MESON_TAC[]);;
let SOURCE_CLASS_CTOR_FIELDS = prove
 (`!r env p tys rd ms c ca out. source_classCtorOf r env p tys rd ms c ca=INR out ==>
   source_ctorVal out=FST ca /\ source_ctorNumFields out=SND ca /\ LENGTH(source_ctorKinds out)=SND ca`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[SOURCE_CTORVAL;SOURCE_CTORNUMFIELDS;SOURCE_CTORKINDS] THEN
  ASM_MESON_TAC[SOURCE_CLASS_FIELDS_LENGTH;SOURCE_OPEN_PIS_LENGTH;PAIR]);;
let SOURCE_CLASSES_CTORS_LENGTH = prove
 (`!targets r env p tys rd ms c out. source_classesCtors r env p tys rd ms c targets=INR out ==> LENGTH out=LENGTH targets`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]);;
let source_class_fields_theorems = [
 "SOURCE_CLASS_FIELDS_LENGTH",SOURCE_CLASS_FIELDS_LENGTH;
 "SOURCE_CLASS_NODES_UNIT",SOURCE_CLASS_NODES_UNIT;
 "SOURCE_CLASS_NODES_RUN",SOURCE_CLASS_NODES_RUN;
 "SOURCE_CLASS_CTOR_FIELDS",SOURCE_CLASS_CTOR_FIELDS;
 "SOURCE_CLASSES_CTORS_LENGTH",SOURCE_CLASSES_CTORS_LENGTH];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS FIELDS VERIFIED] %s\n%!" name)source_class_fields_theorems;;
