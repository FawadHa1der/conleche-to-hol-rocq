(* Checked target classes and the positivity table selected for each class. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_root;;
open Source_class_read;;
open Source_class_records;;
open Source_target_params;;
open Source_target_major;;
let SOURCE_CLASS_MAJORS = new_recursive_definition list_RECURSION
 `(!r env p ctors pfvs. source_classMajors r env p ctors pfvs []=INR []) /\
  (!key keys r env p ctors pfvs. source_classMajors r env p ctors pfvs(CONS key keys)=
   source_bind(source_targetMajorOf env p ctors pfvs pfvs(mkAppN(EConst(source_classInd key)(source_classLevels key))(source_classArgs key)))(\m.
   source_bind(source_targetMajorPins r env(source_bs_nP p)m)(\unused.
   source_bind(source_classMajors r env p ctors pfvs keys)(\ms. INR(CONS m ms)))))`;;
let SOURCE_MAJOR_WITH_NFS = new_definition
 `source_majorWithNfs m es=SourceTargetMajor(source_majorInd m)(source_majorLevels m)(source_majorArgs m)
   (source_majorNumParams m)(source_majorNumIndices m)(source_majorCtors m)(source_majorMember m)es(source_majorOpeners m)`;;
let SOURCE_CLASSES_NFS = new_recursive_definition list_RECURSION
 `(!r env p formerTys tbl. source_classesNfs r env p formerTys tbl []=INR []) /\
  (!m ms r env p formerTys tbl. source_classesNfs r env p formerTys tbl(CONS m ms)=
   source_bind(source_targetMajorNfs r env p formerTys(source_majorOpeners m)(source_majorLevels m)(source_majorArgs m)(source_majorCtors m)tbl)(\es.
   source_bind(source_classesNfs r env p formerTys tbl ms)(\rest. INR(CONS(source_majorWithNfs m es)rest))))`;;
let SOURCE_CLASS_FORMER_TY = new_definition
 `source_classFormerTy env cvs m=match source_majorMember m with
   SOME t -> INR(cv_type(source_getDefault cvs t(MK_constant_val NAnon [](EBVar 0))))
   | NONE -> match Env_find env(source_majorInd m) with
      SOME(CIIndAll cv caps) -> INR(source_instantiateLevels(cv_lparams cv)(source_majorLevels m)(cv_type cv))
      | _ -> source_fail SourceInternal SourceMissingContainer`;;
let SOURCE_CLASS_KEY_CANON = new_definition
 `source_classKeyCanon params k=SourceClassKey(source_classInd k)(source_classLevels k)(MAP(source_targetCanonParams params)(source_classArgs k))`;;
let SOURCE_CLASS_NPC_OF = new_definition
 `source_classNPcOf p env i=if MEM i(source_memberNames p) then source_bs_nP p
   else match Env_find env i with SOME(CIIndAll cv caps) -> caps_nparams caps | _ -> 0`;;
let SOURCE_CLASS_SEEDS = new_definition
 `source_classSeeds ctx holes ms=source_filterMap(\m. match source_majorMember m with SOME t -> NONE
   | NONE -> SOME(source_nestSeedOf ctx holes(source_majorInd m)(source_majorLevels m)(source_majorArgs m)(source_majorNumParams m)))ms`;;
let SOURCE_CLASS_KEY_OF = new_definition
 `source_classKeyOf np params key=let k=source_classKeyCanon params key in
   source_bind(source_guard(ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=np)(source_classArgs k))SourceInvalid SourceContainerLocalVariable)
    (\unused. INR k)`;;
let SOURCE_CHECK_BLOCK_CLASSES = new_definition
 `source_checkBlockClasses r env p params ctors=
   source_bind(source_unwrap SourceInvalid SourceFormerTelescope(source_classRead(source_bs_nP p)(source_classNPcOf p env)(source_bs_recs p)))(\rd.
   source_bind(source_resultMapM(source_classKeyOf(source_bs_nP p)params)(source_classes rd))(\keys.
   source_bind(source_classMajors r env p ctors params keys)(\ms.
   source_bind(source_guard(ALL(\t. LENGTH(FILTER(\m. source_majorMember m=SOME t)ms)=1)(list_of_seq I(source_blockK p)))SourceInvalid SourceNonValidOccurrence)
    (\unused. INR(rd,ms)))))`;;
let SOURCE_CLASS_MAJORS_LENGTH = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==> LENGTH ms=LENGTH keys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]);;
let SOURCE_CLASSES_NFS_LENGTH = prove
 (`!ms r env p tys tbl out. source_classesNfs r env p tys tbl ms=INR out ==> LENGTH out=LENGTH ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASSES_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]);;
let SOURCE_MAJOR_WITH_NFS_FIELDS = prove
 (`!m es. source_majorInd(source_majorWithNfs m es)=source_majorInd m /\
   source_majorLevels(source_majorWithNfs m es)=source_majorLevels m /\ source_majorArgs(source_majorWithNfs m es)=source_majorArgs m /\
   source_majorNumParams(source_majorWithNfs m es)=source_majorNumParams m /\ source_majorNumIndices(source_majorWithNfs m es)=source_majorNumIndices m /\
   source_majorCtors(source_majorWithNfs m es)=source_majorCtors m /\ source_majorMember(source_majorWithNfs m es)=source_majorMember m /\
   source_majorNfs(source_majorWithNfs m es)=es /\ source_majorOpeners(source_majorWithNfs m es)=source_majorOpeners m`,
  REWRITE_TAC[SOURCE_MAJOR_WITH_NFS;SOURCE_MAJORIND;SOURCE_MAJORLEVELS;SOURCE_MAJORARGS;SOURCE_MAJORNUMPARAMS;
   SOURCE_MAJORNUMINDICES;SOURCE_MAJORCTORS;SOURCE_MAJORMEMBER;SOURCE_MAJORNFS;SOURCE_MAJOROPENERS]);;
let SOURCE_CLASS_KEY_OF_RUN = prove
 (`!np params key out. source_classKeyOf np params key=INR out <=>
   out=source_classKeyCanon params key /\ ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=np)(source_classArgs out)`,
  REWRITE_TAC[SOURCE_CLASS_KEY_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CHECK_BLOCK_CLASSES_RUN = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) <=>
   source_classRead(source_bs_nP p)(source_classNPcOf p env)(source_bs_recs p)=SOME rd /\
   ALL(\t. LENGTH(FILTER(\m. source_majorMember m=SOME t)ms)=1)(list_of_seq I(source_blockK p)) /\
   ?keys. source_resultMapM(source_classKeyOf(source_bs_nP p)params)(source_classes rd)=INR keys /\
     source_classMajors r env p ctors params keys=INR ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_CHECK_BLOCK_CLASSES_LENGTH = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   LENGTH ms=LENGTH(source_classes rd)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_RESULT_MAP_M_LENGTH;SOURCE_CLASS_MAJORS_LENGTH]);;
let source_class_targets_theorems = [
 "SOURCE_CLASS_MAJORS_LENGTH",SOURCE_CLASS_MAJORS_LENGTH;
 "SOURCE_CLASSES_NFS_LENGTH",SOURCE_CLASSES_NFS_LENGTH;
 "SOURCE_MAJOR_WITH_NFS_FIELDS",SOURCE_MAJOR_WITH_NFS_FIELDS;
 "SOURCE_CLASS_KEY_OF_RUN",SOURCE_CLASS_KEY_OF_RUN;
 "SOURCE_CHECK_BLOCK_CLASSES_RUN",SOURCE_CHECK_BLOCK_CLASSES_RUN;
 "SOURCE_CHECK_BLOCK_CLASSES_LENGTH",SOURCE_CHECK_BLOCK_CLASSES_LENGTH];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS TARGETS VERIFIED] %s\n%!" name)source_class_targets_theorems;;
