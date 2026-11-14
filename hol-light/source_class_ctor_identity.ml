(* Repeated metadata names need not be postulated absent: deterministic
   constructor lookup makes every repeated key denote the same record. *)
open Con_leche;;
open Source_class_input_closure;;
open Source_ctor_entry_unique;;
let SOURCE_KEY_FUNCTIONAL = new_definition
 `source_keyFunctional (key:A->kname) xs <=> !x y. MEM x xs /\ MEM y xs /\ key x=key y ==> x=y`;;
let SOURCE_KEY_FUNCTIONAL_EMPTY = prove
 (`!key:A->kname. source_keyFunctional key []`,REWRITE_TAC[SOURCE_KEY_FUNCTIONAL;MEM]);;
let SOURCE_KEY_FUNCTIONAL_NODUP = prove
 (`!key:A->kname. !xs. source_nameNodup(MAP key xs) ==> source_keyFunctional key xs`,
  REWRITE_TAC[SOURCE_KEY_FUNCTIONAL] THEN MESON_TAC[SOURCE_NODUP_KEY_INJECTIVE]);;
let SOURCE_KEY_FUNCTIONAL_FIND = prove
 (`!key:A->kname. !xs x. source_keyFunctional key xs /\ MEM x xs ==>
   source_find(\y. key y=key x)xs=SOME x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_KEY_FUNCTIONAL] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FIND_UNIQUE_MEMBER THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_RESULT_MAPM_MEMBER = prove
 (`!xs:A list. !f:A->source_error+B. !ys y. source_resultMapM f xs=INR ys /\ MEM y ys ==>
   ?x. MEM x xs /\ f x=INR y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`xs:A list`;`f:A->source_error+B`;`ys:B list`;`\y:B. ?x:A. MEM x xs /\ (f:A->source_error+B)x=INR y`]SOURCE_RESULT_MAPM_ALL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [MESON_TAC[];REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]]);;
let SOURCE_RESULT_MAPM_KEY_FUNCTIONAL = prove
 (`!xs:A list. !f:A->source_error+B. !ys key:A->kname key':B->kname.
   source_resultMapM f xs=INR ys /\ source_keyFunctional key xs /\
   (!x y. MEM x xs /\ f x=INR y ==> key' y=key x) ==> source_keyFunctional key' ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_KEY_FUNCTIONAL] THEN
  MAP_EVERY X_GEN_TAC[`y:B`;`z:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a:A. MEM a xs /\ (f:A->source_error+B)a=INR y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESULT_MAPM_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `?b:A. MEM b xs /\ (f:A->source_error+B)b=INR z` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESULT_MAPM_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `a:A=b` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_KEY_FUNCTIONAL];ASM_MESON_TAC[injectivity "sum"]]);;
let SOURCE_CLASS_CTORS_KEY_FUNCTIONAL = prove
 (`!r env p tys rd ms c cs out. source_keyFunctional(\ca. cv_name(FST ca))cs /\
   source_classCtorsOf r env p tys rd ms c cs=INR out ==>
   source_keyFunctional(\x. cv_name(source_ctorVal x))out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTORS_OF] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL[`cs:(constant_val#num)list`;`source_classCtorOf r env p tys rd ms c`;`out:source_class_ctor list`;
    `\ca:constant_val#num. cv_name(FST ca)`;`\x. cv_name(source_ctorVal x)`]SOURCE_RESULT_MAPM_KEY_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLASS_CTOR_FIELDS]);;
let source_class_ctor_identity_theorems=[
 "SOURCE_KEY_FUNCTIONAL_EMPTY",SOURCE_KEY_FUNCTIONAL_EMPTY;
 "SOURCE_KEY_FUNCTIONAL_NODUP",SOURCE_KEY_FUNCTIONAL_NODUP;
 "SOURCE_KEY_FUNCTIONAL_FIND",SOURCE_KEY_FUNCTIONAL_FIND;
 "SOURCE_RESULT_MAPM_MEMBER",SOURCE_RESULT_MAPM_MEMBER;
 "SOURCE_RESULT_MAPM_KEY_FUNCTIONAL",SOURCE_RESULT_MAPM_KEY_FUNCTIONAL;
 "SOURCE_CLASS_CTORS_KEY_FUNCTIONAL",SOURCE_CLASS_CTORS_KEY_FUNCTIONAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS CTOR IDENTITY VERIFIED] %s\n%!" name)source_class_ctor_identity_theorems;;
