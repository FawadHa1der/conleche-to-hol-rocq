(* Accepted ordinary and pinned-basis declarations preserve a constructed
   checker model. The allowed declaration predicate explicitly excludes
   general generated recursors; it is not an operational acceptance filter. *)
open Con_leche;;
open Source_builtin_state;;
open Source_full_builtin_state;;
open Source_full_dispatch;;
let SOURCE_BUILTIN_DECL = new_recursive_definition declaration_RECURSION
 `(!cv. source_builtinDecl(DeclAxiom cv) <=> T) /\
  (!cv value hint. source_builtinDecl(DeclDefn cv value hint) <=> T) /\
  (!cv value. source_builtinDecl(DeclThm cv value) <=> T) /\
  (!cv value. source_builtinDecl(DeclOpaque cv value) <=> T) /\
  (!kind. source_builtinDecl(DeclBasis kind) <=> T) /\
  (!block np. source_builtinDecl(DeclInd block np) <=> ?kind. source_basisPinHit block=SOME kind) /\
  (!kind cv. source_builtinDecl(DeclQuot kind cv) <=> T)`;;
let SOURCE_BUILTIN_DECL_STATE = prove
 (`!d S cval fe out mode fuel pins. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_verifiedChecks mode /\ source_builtinDecl d /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe d=INR out ==>
   ?cval'. source_builtinState S cval'(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BUILTIN_DECL] THENL
   [MESON_TAC[SOURCE_FULL_BUILTIN_AXIOM];
    MESON_TAC[SOURCE_FULL_BUILTIN_DEFINITION];
    MESON_TAC[SOURCE_FULL_BUILTIN_THEOREM];
    MESON_TAC[SOURCE_FULL_BUILTIN_OPAQUE];
    MESON_TAC[SOURCE_FULL_BUILTIN_BASIS];
    MESON_TAC[SOURCE_FULL_BUILTIN_PINNED_INDUCTIVE];
    MESON_TAC[SOURCE_FULL_BUILTIN_QUOTIENT]]);;
let SOURCE_BUILTIN_FOLD_STATE = prove
 (`!ds S cval fe out mode fuel pins. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins fe ds=INR out ==>
   ?cval'. source_builtinState S cval'(source_flattenEnv out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum"] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    UNDISCH_TAC `source_checkFullFold(source_pureKnot mode fuel)pins fe(CONS h t)=INR out` THEN
    REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN
    DISCH_THEN(X_CHOOSE_THEN `next:source_full_env` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?nextval. source_builtinState S nextval(source_flattenEnv next)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_BUILTIN_DECL_STATE THEN
      MAP_EVERY EXISTS_TAC [`h:kdeclaration`;`cval:kname->(kname->num)->V`;`fe:source_full_env`;
       `mode:source_mode`;`fuel:num`;`pins:nat_pin_set list`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]]);;
let SOURCE_BUILTIN_FOLD_KNOT = prove
 (`!ds S cval fe out mode fuel pins. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_verifiedChecks mode /\ ALL source_builtinDecl ds /\
   source_checkFullFold(source_pureKnot mode fuel)pins fe ds=INR out ==>
   ?cval'. source_builtinState S cval'(source_flattenEnv out) /\
     !phi n checks. source_verifiedChecks checks ==> source_callsSound S cval'(source_flattenEnv out)phi(source_pureKnot checks n)`,
  MESON_TAC[SOURCE_BUILTIN_FOLD_STATE;SOURCE_BUILTIN_STATE_KNOT]);;
let source_builtin_fold_theorems = [
 "SOURCE_BUILTIN_DECL_STATE",SOURCE_BUILTIN_DECL_STATE;
 "SOURCE_BUILTIN_FOLD_STATE",SOURCE_BUILTIN_FOLD_STATE;
 "SOURCE_BUILTIN_FOLD_KNOT",SOURCE_BUILTIN_FOLD_KNOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN FOLD VERIFIED] %s\n%!" name)source_builtin_fold_theorems;;
