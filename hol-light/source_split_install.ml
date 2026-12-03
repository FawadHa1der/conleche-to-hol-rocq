(* Cached.Installed's two-phase control, at the pure operation interface.
   A pending record stores the raw datum and counters, never an endpoint
   proof or saved before/after environment. Nat/reduce special declarations
   remain ordinary full checks in phase A; theorem values are untouched. *)
open Con_leche;;
open Source_inference;;
open Source_full_dispatch;;
open Source_table_records;;
open Source_nat_pins;;
open Source_native;;
open Source_trust_pins;;
open Source_and_pin;;
open Source_split_checks;;
open Source_split_view;;
let source_split_pending_INDUCT,source_split_pending_RECURSION = define_type
 "source_split_pending = SourceSplitPending source_split_group num num";;
let SOURCE_SPLIT_PENDING_GROUP = new_recursive_definition source_split_pending_RECURSION
 `!g pos vis. source_splitPendingGroup(SourceSplitPending g pos vis)=g`;;
let SOURCE_SPLIT_PENDING_POS = new_recursive_definition source_split_pending_RECURSION
 `!g pos vis. source_splitPendingPos(SourceSplitPending g pos vis)=pos`;;
let SOURCE_SPLIT_PENDING_VIS = new_recursive_definition source_split_pending_RECURSION
 `!g pos vis. source_splitPendingVis(SourceSplitPending g pos vis)=vis`;;
let SOURCE_SPLIT_RECORD = new_definition
 `source_splitRecord kind cv value i fe pend=
   APPEND pend[SourceSplitPending(SourceSplitGroup kind cv value)i(LENGTH(source_fullConsts fe))]`;;
let SOURCE_SPLIT_INSTALL_STEP = new_recursive_definition declaration_RECURSION
 `(!r pins i fe pend cv. source_splitInstallStep r pins i fe pend(DeclAxiom cv)=
     source_bind(source_checkFullDecl r pins fe(DeclAxiom cv))(\out. INR(out,pend))) /\
  (!r pins i fe pend cv value hint. source_splitInstallStep r pins i fe pend(DeclDefn cv value hint)=
    if MEM(cv_name cv)source_natOpNames \/ MEM(cv_name cv)source_natWfNames then
      source_bind(source_checkFullDecl r pins fe(DeclDefn cv value hint))(\out. INR(out,pend))
    else source_bind(source_splitInstallGuards(source_flattenEnv fe)cv value)(\unused.
      INR(source_fullAddConst(CIDefn cv value hint)fe,source_splitRecord SourceSplitDefn cv value i fe pend))) /\
  (!r pins i fe pend cv value. source_splitInstallStep r pins i fe pend(DeclThm cv value)=
    source_bind(source_splitInstallHeader(source_flattenEnv fe)cv)(\unused.
      INR(source_fullAddConst(CIThm cv)fe,source_splitRecord SourceSplitThm cv value i fe pend))) /\
  (!r pins i fe pend cv value. source_splitInstallStep r pins i fe pend(DeclOpaque cv value)=
    if MEM(cv_name cv)source_reduceOpNames then
      source_bind(source_checkFullDecl r pins fe(DeclOpaque cv value))(\out. INR(out,pend))
    else source_bind(source_splitInstallGuards(source_flattenEnv fe)cv value)(\unused.
      INR(source_fullAddConst(CIAxiom cv)fe,source_splitRecord SourceSplitOpaque cv value i fe pend))) /\
  (!r pins i fe pend kind. source_splitInstallStep r pins i fe pend(DeclBasis kind)=
     source_bind(source_checkFullDecl r pins fe(DeclBasis kind))(\out. INR(out,pend))) /\
  (!r pins i fe pend block np. source_splitInstallStep r pins i fe pend(DeclInd block np)=
     source_bind(source_checkFullDecl r pins fe(DeclInd block np))(\out. INR(out,pend))) /\
  (!r pins i fe pend kind cv. source_splitInstallStep r pins i fe pend(DeclQuot kind cv)=
     source_bind(source_checkFullDecl r pins fe(DeclQuot kind cv))(\out. INR(out,pend)))`;;
let SOURCE_SPLIT_TAGGED_BIND = new_definition
 `source_splitTaggedBind (result:(source_error#num)+A) (f:A->(source_error#num)+B)=
   match result with INL err -> INL err | INR x -> f x`;;
let SOURCE_SPLIT_INSTALL_DECL = new_definition
 `source_splitInstallDecl r pins p decl=
   let i=FST p in let fe=FST(SND p) in let pend=SND(SND p) in
   if source_andPinOk decl then
     match source_splitInstallStep r pins i fe pend decl with
       INL err -> INL(err,i) | INR q -> INR(SUC i,q)
   else INL(MK_source_error SourceInvalid SourceReservedName,i)`;;
let SOURCE_SPLIT_INSTALL_FOLD = new_recursive_definition list_RECURSION
 `(!r pins p. source_splitInstallFold r pins p []=INR p) /\
  (!decl ds r pins p. source_splitInstallFold r pins p(CONS decl ds)=
    source_splitTaggedBind(source_splitInstallDecl r pins p decl)(\next. source_splitInstallFold r pins next ds))`;;
let SOURCE_SPLIT_CHECK_PENDING = new_definition
 `source_splitCheckPending r fe pc=
   source_splitCheckGroup r(source_flattenEnv(source_splitView fe(source_splitPendingVis pc)))(source_splitPendingGroup pc)`;;
let SOURCE_SPLIT_CHECK_PENDING_LIST = new_recursive_definition list_RECURSION
 `(!r fe. source_splitCheckPendingList r fe []=INR T) /\
  (!pc rest r fe. source_splitCheckPendingList r fe(CONS pc rest)=
    match source_splitCheckPending r fe pc with
      INL err -> INL(err,source_splitPendingPos pc)
      | INR unused -> source_splitCheckPendingList r fe rest)`;;
let SOURCE_SPLIT_CHECK_DECLS = new_definition
 `source_splitCheckDecls r pins ds=
   source_splitTaggedBind(source_splitInstallFold r pins(0,source_fullEmpty,[])ds)(\p.
   source_splitTaggedBind(source_splitCheckPendingList r(FST(SND p))(SND(SND p)))(\unused.
     INR(FST(SND p))))`;;
let SOURCE_SPLIT_TAGGED_SUCCESS = prove
 (`!result f out. source_splitTaggedBind result f=INR out <=>
   ?x. result=INR x /\ f x=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_TAGGED_BIND] THEN
  STRUCT_CASES_TAC(ISPEC `result:(source_error#num)+A`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_SPLIT_TAGGED_INR = prove
 (`!x f. source_splitTaggedBind(INR x)f=f x`,REWRITE_TAC[SOURCE_SPLIT_TAGGED_BIND]);;
let SOURCE_SPLIT_TAGGED_INL = prove
 (`!err f. source_splitTaggedBind(INL err)f=INL err`,REWRITE_TAC[SOURCE_SPLIT_TAGGED_BIND]);;
let SOURCE_SPLIT_THEOREM_RAW = prove
 (`!r pins i fe pend cv value.
   source_splitInstallHeader(source_flattenEnv fe)cv=INR T ==>
   source_splitInstallStep r pins i fe pend(DeclThm cv value)=
     INR(source_fullAddConst(CIThm cv)fe,
       APPEND pend[SourceSplitPending(SourceSplitGroup SourceSplitThm cv value)i(LENGTH(source_fullConsts fe))])`,
  SIMP_TAC[SOURCE_SPLIT_INSTALL_STEP;SOURCE_SPLIT_RECORD;SOURCE_BIND_INR]);;
let SOURCE_SPLIT_PENDING_LIST_UNIT = prove
 (`!pcs r fe x. source_splitCheckPendingList r fe pcs=INR x ==> x=T`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPLIT_CHECK_PENDING_LIST;injectivity "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_CHECK_PENDING_LIST] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitCheckPending r fe h`(cases "sum")) THEN
  ASM_REWRITE_TAC[distinctness "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_SPLIT_PENDING_LIST_RUN = prove
 (`!pcs r fe. source_splitCheckPendingList r fe pcs=INR T <=>
   ALL(\pc. source_splitCheckPending r fe pc=INR T)pcs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPLIT_CHECK_PENDING_LIST;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_CHECK_PENDING_LIST;ALL] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitCheckPending r fe h`(cases "sum")) THEN
  ASM_REWRITE_TAC[distinctness "sum";injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_CHECK_PENDING;SOURCE_SPLIT_GROUP_UNIT]);;
let SOURCE_SPLIT_CHECK_DECLS_RUN = prove
 (`!r pins ds out. source_splitCheckDecls r pins ds=INR out <=>
   ?i pend. source_splitInstallFold r pins(0,source_fullEmpty,[])ds=INR(i,out,pend) /\
     source_splitCheckPendingList r out pend=INR T`,
  REWRITE_TAC[SOURCE_SPLIT_CHECK_DECLS;SOURCE_SPLIT_TAGGED_SUCCESS] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:num#source_full_env#source_split_pending list` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC[`FST(p:num#source_full_env#source_split_pending list)`;
      `SND(SND(p:num#source_full_env#source_split_pending list))`] THEN
    ASM_MESON_TAC[PAIR;SOURCE_SPLIT_PENDING_LIST_UNIT;injectivity "sum"];
    MESON_TAC[FST;SND;injectivity "sum"]]);;
let source_split_install_theorems=[
 "SOURCE_SPLIT_TAGGED_SUCCESS",SOURCE_SPLIT_TAGGED_SUCCESS;
 "SOURCE_SPLIT_TAGGED_INR",SOURCE_SPLIT_TAGGED_INR;
 "SOURCE_SPLIT_TAGGED_INL",SOURCE_SPLIT_TAGGED_INL;
 "SOURCE_SPLIT_THEOREM_RAW",SOURCE_SPLIT_THEOREM_RAW;
 "SOURCE_SPLIT_PENDING_LIST_UNIT",SOURCE_SPLIT_PENDING_LIST_UNIT;
 "SOURCE_SPLIT_PENDING_LIST_RUN",SOURCE_SPLIT_PENDING_LIST_RUN;
 "SOURCE_SPLIT_CHECK_DECLS_RUN",SOURCE_SPLIT_CHECK_DECLS_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT INSTALL VERIFIED] %s\n%!" name)source_split_install_theorems;;
