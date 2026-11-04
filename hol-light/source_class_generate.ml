(* Pinned generated motives, minor premises, recursor types and rule RHSs.
   Exported recursor RHSs are absent from these inputs. *)
open Con_leche;;
open Source_syntax;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_class_read;;
open Source_class_records;;
let SOURCE_CLOSE_LAMS = new_recursive_definition list_RECURSION
 `(!i body. source_closeLams [] i body=body) /\
  (!dom rest i body. source_closeLams(CONS dom rest)i body=ELam dom(source_abstract1 i 0(source_closeLams rest(SUC i)body)))`;;
let SOURCE_SLOT_VAR = new_definition
 `source_slotVar g s=EFVar(source_genNumParams g+s)(ESort LZero)`;;
let SOURCE_MOT_VAR = new_definition
 `source_motVar g c=source_slotVar g(match source_motiveSlot(SourceClassRead(source_genSlots g)[])c with SOME s -> s | NONE -> 0)`;;
let SOURCE_GEN_MAJOR = new_definition
 `source_genMajor g c d=let ci=source_getDefault(source_genClasses g)c source_defaultMajor in
  source_optionBind(source_instPisWith(source_majorArgs ci)(source_getDefault(source_genFormerTys g)c(EBVar 0)))(\ty.
  source_optionBind(source_openPisAtFvars(source_majorNumIndices ci)ty d)(\q.
   SOME(FST q,mkAppN(EConst(source_majorInd ci)(source_majorLevels ci))(APPEND(source_majorArgs ci)(FST q)))))`;;
let SOURCE_MOTIVE_TY = new_definition
 `source_motiveTy g c d=source_optionBind(source_genMajor g c d)(\q.
  SOME(source_closeTelescope(MAP source_fvarTypeD(FST q))d(EForall(SND q)(ESort(source_genElim g)))))`;;
let SOURCE_IH_PARTS = new_definition
 `source_ihParts g t tele w d=source_optionBind(source_openPisAtFvars tele w d)(\q.
  SOME(FST q,source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs(SND q))))`;;
let SOURCE_TARGET_PI_DOMS_WITH = new_recursive_definition list_RECURSION
 `(!e. source_targetPiDomsWith [] e=SOME []) /\
  (!x xs e. source_targetPiDomsWith(CONS x xs)e=match e with EForall d b ->
   source_optionMap(CONS d)(source_targetPiDomsWith xs(source_inst1 x 0 b)) | _ -> NONE)`;;
let SOURCE_MINOR_TY = new_definition
 `source_minorTy g c x d=let ci=source_getDefault(source_genClasses g)c source_defaultMajor in
  source_optionBind(source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d)(\q.
  let fvs=FST q in let res=SND q in
  source_optionBind(source_targetPiDomsWith fvs(source_ctorWalked x))(\ws.
  let recs=source_filterMap(\i. match source_getDefault(source_ctorKinds x)i SourceFieldOrdinary with
    SourceFieldRecursive t tele -> SOME(i,(t,tele)) | SourceFieldOrdinary -> NONE)(list_of_seq(\i. i)(source_ctorNumFields x)) in
  source_optionBind(source_optionMapM(\l.
   let rec=source_getDefault recs l(0,(0,0)) in let i=FST rec in let t=FST(SND rec) in let tele=SND(SND rec) in
   let e=d+source_ctorNumFields x+l in
   source_optionBind(source_ihParts g t tele(source_getDefault ws i(EBVar 0))e)(\q.
    SOME(source_closeTelescope(MAP source_fvarTypeD(FST q))e
     (mkAppN(source_motVar g t)(APPEND(SND q)[mkAppN(source_getDefault fvs i(EBVar 0))(FST q)])))))
     (list_of_seq(\i. i)(LENGTH recs)))(\ihs.
   let concl=mkAppN(source_motVar g c)(APPEND(source_drop(source_majorNumParams ci)(getAppArgs res))
     [mkAppN(EConst(cv_name(source_ctorVal x))(source_majorLevels ci))(APPEND(source_majorArgs ci)fvs)]) in
   SOME(source_closeTelescope(APPEND(MAP source_fvarTypeD fvs)ihs)d concl))))`;;
let SOURCE_PREFIX_BINDERS = new_definition
 `source_prefixBinders g=source_optionBind(source_optionMapM(\s.
   let d=source_genNumParams g+s in match source_getDefault(source_genSlots g)s source_defaultSlot with
    SourceMotive key -> let c=LENGTH(FILTER(\s'. source_isMotive(source_getDefault(source_genSlots g)s' source_defaultSlot))(list_of_seq(\i. i)s)) in
      source_motiveTy g c d
    | SourceMinor c ctor ihs -> source_optionBind(source_find(\x. cv_name(source_ctorVal x)=ctor)(source_getDefault(source_genCtors g)c []))(\x.
       source_minorTy g c x d)) (list_of_seq(\i. i)(LENGTH(source_genSlots g))))(\bs.
    SOME(APPEND(MAP source_fvarTypeD(source_genParams g))bs))`;;
let SOURCE_CLASS_GEN_REC_TY = new_definition
 `source_classGenRecTy g c=let pre=source_genPrefix g in let rp=LENGTH pre in
  source_optionBind(source_genMajor g c rp)(\q.
   let ifs=FST q in let maj=SND q in let t=EFVar(rp+LENGTH ifs)maj in
   SOME(source_closeTelescope(APPEND pre(APPEND(MAP source_fvarTypeD ifs)[maj]))0
     (mkAppN(source_motVar g c)(APPEND ifs[t]))))`;;
let SOURCE_OPTION_FILTER_MAP_M = new_recursive_definition list_RECURSION
 `(!f:A->(B option)option. source_optionFilterMapM f []=SOME []) /\
  (!x:A. !xs:A list. !f:A->(B option)option. source_optionFilterMapM f(CONS x xs)=
   source_optionBind(f x)(\q. source_optionBind(source_optionFilterMapM f xs)(\ys.
    SOME(match q with SOME y -> CONS y ys | NONE -> ys))))`;;
let SOURCE_CLASS_GEN_RULE = new_definition
 `source_classGenRule g recOf rlvls c x=let pre=source_genPrefix g in let rp=LENGTH pre in
  source_optionBind(source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
   (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g)))(\found.
  let s=FST found in
  source_optionBind(source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)rp)(\q.
  let fvs=FST q in
  source_optionBind(source_targetPiDomsWith fvs(source_ctorWalked x))(\ws.
  let pvars=MAP(\i. if i<source_genNumParams g then source_getDefault(source_genParams g)i(EBVar 0)
    else source_slotVar g(i-source_genNumParams g))(list_of_seq(\i. i)rp) in
  source_optionBind(source_optionFilterMapM(\i. match source_getDefault(source_ctorKinds x)i SourceFieldOrdinary with
   SourceFieldOrdinary -> SOME NONE
   | SourceFieldRecursive t tele -> let f=source_getDefault fvs i(EBVar 0) in
     source_optionBind(source_ihParts g t tele(source_getDefault ws i(EBVar 0))(rp+source_ctorNumFields x))(\q.
     source_optionBind(recOf t)(\rc.
      SOME(SOME(source_closeLams(MAP source_fvarTypeD(FST q))(rp+source_ctorNumFields x)
       (mkAppN(EConst rc rlvls)(APPEND pvars(APPEND(SND q)[mkAppN f(FST q)]))))))))
     (list_of_seq(\i. i)(source_ctorNumFields x)))(\ihs.
   SOME(source_closeLams(APPEND pre(MAP source_fvarTypeD fvs))0(mkAppN(source_slotVar g s)(APPEND fvs ihs)))))))`;;
let SOURCE_TARGET_PI_DOMS_LENGTH = prove
 (`!xs e ds. source_targetPiDomsWith xs e=SOME ds ==> LENGTH ds=LENGTH xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option"] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH] THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[LENGTH]]);;
let SOURCE_GEN_MAJOR_INDICES = prove
 (`!g c d fvs major. source_genMajor g c d=SOME(fvs,major) ==>
   LENGTH fvs=source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`,
  REWRITE_TAC[SOURCE_GEN_MAJOR;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME;injectivity "option";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR]);;
let SOURCE_GEN_REC_TY_RUN = prove
 (`!g c ty. source_classGenRecTy g c=SOME ty <=>
   ?fvs major. source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    ty=source_closeTelescope(APPEND(source_genPrefix g)(APPEND(MAP source_fvarTypeD fvs)[major]))0
      (mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(source_genPrefix g)+LENGTH fvs)major]))`,
  REWRITE_TAC[SOURCE_CLASS_GEN_REC_TY;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME;injectivity "option";EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;
let source_class_generate_theorems = [
 "SOURCE_TARGET_PI_DOMS_LENGTH",SOURCE_TARGET_PI_DOMS_LENGTH;
 "SOURCE_GEN_MAJOR_INDICES",SOURCE_GEN_MAJOR_INDICES;
 "SOURCE_GEN_REC_TY_RUN",SOURCE_GEN_REC_TY_RUN];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS GENERATE VERIFIED] %s\n%!" name)source_class_generate_theorems;;
