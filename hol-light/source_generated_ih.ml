(* Exact recursive-field rows and induction-hypothesis types used by
   source_minorTy. These are definitional factorizations of its source code. *)
open Con_leche;;
open Source_class_generate;;
open Source_ordinary_depth;;
open Source_ctor_entry_records;;
open Source_hole_annotations;;
let SOURCE_IH_ROWS = new_definition
 `source_ihRows x=source_filterMap(\i. match source_getDefault(source_ctorKinds x)i SourceFieldOrdinary with
   SourceFieldRecursive t tele -> SOME(i,(t,tele)) | SourceFieldOrdinary -> NONE)
   (list_of_seq(\i. i)(source_ctorNumFields x))`;;
let SOURCE_IH_TYPE = new_definition
 `source_ihType g x d fvs ws l=
  let rec=source_getDefault(source_ihRows x)l(0,(0,0)) in
  let i=FST rec in let t=FST(SND rec) in let tele=SND(SND rec) in
  let e=d+source_ctorNumFields x+l in
  source_optionBind(source_ihParts g t tele(source_getDefault ws i(EBVar 0))e)(\q.
   SOME(source_closeTelescope(MAP source_fvarTypeD(FST q))e
    (mkAppN(source_motVar g t)(APPEND(SND q)[mkAppN(source_getDefault fvs i(EBVar 0))(FST q)]))))`;;
let SOURCE_IH_ROWS_MEMBER = prove
 (`!x i t tele. MEM(i,(t,tele))(source_ihRows x) <=>
   i<source_ctorNumFields x /\
   source_getDefault(source_ctorKinds x)i SourceFieldOrdinary=SourceFieldRecursive t tele`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IH_ROWS;SOURCE_FILTER_MAP_MEMBER;SOURCE_SEQ_MEMBER] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM MP_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:num`(X_CHOOSE_THEN `b:num` ASSUME_TAC))
      (ISPEC `source_getDefault(source_ctorKinds x)j SourceFieldOrdinary`(cases "source_class_field")) THEN
    ASM_REWRITE_TAC[distinctness "option";injectivity "option";PAIR_EQ] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]] THEN ASM_MESON_TAC[]);;
let SOURCE_IH_TYPE_PARTS = prove
 (`!g x d fvs ws l ty. source_ihType g x d fvs ws l=SOME ty <=>
   ?vs leaf. source_openPisAtFvars
      (SND(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
      (source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
      (d+source_ctorNumFields x+l)=SOME(vs,leaf) /\
    ty=source_closeTelescope(MAP source_fvarTypeD vs)(d+source_ctorNumFields x+l)
     (mkAppN(source_motVar g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))
      (APPEND(source_drop(source_majorNumParams(source_getDefault(source_genClasses g)
        (FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))source_defaultMajor))(getAppArgs leaf))
       [mkAppN(source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))vs]))`,
  REWRITE_TAC[SOURCE_IH_TYPE;SOURCE_IH_PARTS;LET_DEF;LET_END_DEF;SOURCE_OPTION_BIND_SOME;
    EXISTS_PAIR_THM;FST;SND;injectivity "option";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_MINOR_TYPE_PARTS = prove
 (`!g c x d ty. source_minorTy g c x d=SOME ty <=>
   ?fvs res ws ihs.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    source_optionMapM(source_ihType g x d fvs ws)(list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
    ty=source_closeTelescope(APPEND(MAP source_fvarTypeD fvs)ihs)d
      (source_ordinaryConclusion g c x fvs res)`,
  REWRITE_TAC[SOURCE_MINOR_TY;GSYM SOURCE_IH_ROWS;LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_IH_TYPE);GSYM SOURCE_ORDINARY_CONCLUSION;ETA_AX] THEN
  REWRITE_TAC[SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_OPTION_MAPM_ALL = prove
 (`!xs:A list. !f:A->B option. !ys P. source_optionMapM f xs=SOME ys /\
   (!x y. MEM x xs /\ f x=SOME y ==> P y) ==> ALL P ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(xs:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH];ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `EL i(xs:A list)` THEN
  ASM_MESON_TAC[SOURCE_OPTION_MAPM_EL;MEM_EL]);;
let source_generated_ih_theorems=[
 "SOURCE_IH_ROWS_MEMBER",SOURCE_IH_ROWS_MEMBER;
 "SOURCE_IH_TYPE_PARTS",SOURCE_IH_TYPE_PARTS;
 "SOURCE_MINOR_TYPE_PARTS",SOURCE_MINOR_TYPE_PARTS;
 "SOURCE_OPTION_MAPM_ALL",SOURCE_OPTION_MAPM_ALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED IH VERIFIED] %s\n%!" name)source_generated_ih_theorems;;
