(* Frontend/Prepare.lean: select the stream's own first prelude record. *)
open Con_leche;;
let SOURCE_DECL_NAMES = new_recursive_definition declaration_RECURSION
 `(!cv. source_declNames(DeclAxiom cv)=[cv_name cv]) /\
  (!cv value hint. source_declNames(DeclDefn cv value hint)=[cv_name cv]) /\
  (!cv value. source_declNames(DeclThm cv value)=[cv_name cv]) /\
  (!cv value. source_declNames(DeclOpaque cv value)=[cv_name cv]) /\
  (!kind. source_declNames(DeclBasis kind)=[]) /\
  (!block np. source_declNames(DeclInd block np)=MAP ci_name block) /\
  (!kind cv. source_declNames(DeclQuot kind cv)=[cv_name cv])`;;
let SOURCE_PRELUDE_KEY = new_definition
 `source_preludeKey d=match source_declNames d with [] -> NAnon | CONS n rest -> n`;;
let SOURCE_DECLARES = new_definition `source_declares n d <=> MEM n(source_declNames d)`;;
let SOURCE_OPTION_DEFAULT = new_recursive_definition option_RECURSION
 `(!d:A. source_optionDefault d NONE=d) /\ (!d:A x. source_optionDefault d(SOME x)=x)`;;
let SOURCE_PICK = new_recursive_definition list_RECURSION
 `(!n. source_pick n []=(NONE,[])) /\
  (!d ds n. source_pick n(CONS d ds)=if source_declares n d then (SOME d,ds)
    else (FST(source_pick n ds),CONS d(SND(source_pick n ds))))`;;
let SOURCE_FRONT = new_recursive_definition list_RECURSION
 `(!ds. source_front [] ds=([],ds)) /\
  (!p ps ds. source_front(CONS p ps)ds=
    let chosen=source_pick(source_preludeKey p)ds in
    let tail=source_front ps(SND chosen) in
    (CONS(source_optionDefault p(FST chosen))(FST tail),SND tail))`;;
let SOURCE_DECL_COUNT = new_recursive_definition list_RECURSION
 `(!d:A. source_declCount d []=0) /\
  (!x:A xs d. source_declCount d(CONS x xs)=if d=x then SUC(source_declCount d xs) else source_declCount d xs)`;;
let SOURCE_DECL_COUNT_APPEND = prove
 (`!xs ys (d:A). source_declCount d(APPEND xs ys)=source_declCount d xs+source_declCount d ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_DECL_COUNT;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let SOURCE_DECL_COUNT_MEM = prove
 (`!xs (d:A). MEM d xs <=> ~(source_declCount d xs=0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MEM;SOURCE_DECL_COUNT] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_SUC] THEN ASM_MESON_TAC[]);;
let SOURCE_PICK_COUNT = prove
 (`!ds n d. source_declCount d ds=
   if FST(source_pick n ds)=SOME d then SUC(source_declCount d(SND(source_pick n ds)))
   else source_declCount d(SND(source_pick n ds))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PICK;FST;SND;SOURCE_DECL_COUNT;distinctness "option"];
    REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n:kname`;`d:kdeclaration`]) THEN DISCH_TAC THEN
    REWRITE_TAC[SOURCE_PICK] THEN ASM_CASES_TAC `source_declares n h` THEN
    ASM_REWRITE_TAC[FST;SND;SOURCE_DECL_COUNT;injectivity "option"] THENL
     [ASM_CASES_TAC `d:kdeclaration=h` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_CASES_TAC `d:kdeclaration=h` THEN ASM_CASES_TAC `FST(source_pick n t)=SOME d` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;
let SOURCE_PICK_NONE = prove
 (`!ds n. FST(source_pick n ds)=NONE ==> SND(source_pick n ds)=ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PICK;FST;SND] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FST;SND;distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_PICK_DECLARES = prove
 (`!ds n d. FST(source_pick n ds)=SOME d ==> source_declares n d`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PICK;FST;SND;distinctness "option"] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FST;SND;injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_PICK_HIT = prove
 (`!ds n d. FST(source_pick n ds)=SOME d ==> MEM d ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PICK;FST;SND;distinctness "option";MEM] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FST;SND;injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_FRONT_LENGTH = prove
 (`!pre ds. LENGTH(FST(source_front pre ds))=LENGTH pre`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FRONT;LET_DEF;LET_END_DEF;FST;LENGTH]);;
let source_prepare_front_theorems = [
 "SOURCE_DECL_COUNT_APPEND",SOURCE_DECL_COUNT_APPEND;
 "SOURCE_DECL_COUNT_MEM",SOURCE_DECL_COUNT_MEM;
 "SOURCE_PICK_COUNT",SOURCE_PICK_COUNT;
 "SOURCE_PICK_NONE",SOURCE_PICK_NONE;
 "SOURCE_PICK_DECLARES",SOURCE_PICK_DECLARES;
 "SOURCE_PICK_HIT",SOURCE_PICK_HIT;
 "SOURCE_FRONT_LENGTH",SOURCE_FRONT_LENGTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PREPARE FRONT VERIFIED] %s\n%!" name)source_prepare_front_theorems;;
