(* The checked canonical key carries bindings to the exact original
   parameter variables, before any constructors or recursors are stored. *)
open Con_leche;;
open Source_target_canonical_scope;;
open Source_class_targets;;
open Source_class_read;;
open Source_syntax;;
let SOURCE_CLASS_KEY_CHECKED_KNOWN = prove
 (`!np params key out. source_boundVariables params /\ np=LENGTH params /\
   source_classKeyOf np params key=INR out ==>
   ALL(\e. source_bvarBound e=0 /\ source_knownVariables params e)(source_classArgs out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_KEY_OF_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_classArgs out=MAP(source_targetCanonParams params)(source_classArgs key)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CLASS_KEY_CANON;SOURCE_CLASS_ARGS];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `source_classArgs out=MAP(source_targetCanonParams params)(source_classArgs key)`] THEN
  REWRITE_TAC[ALL_MAP;o_DEF] THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_bvarBound(source_targetCanonParams params e)=0 /\
   source_fvarRange(source_targetCanonParams params e)<=LENGTH(params:kexpr list)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `e:kexpr`(REWRITE_RULE[GSYM ALL_MEM](REWRITE_RULE[
      ASSUME `source_classArgs out=MAP(source_targetCanonParams params)(source_classArgs key)`;
      ASSUME `np=LENGTH(params:kexpr list)`;ALL_MAP;o_DEF]
     (ASSUME `ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=np)(source_classArgs out)`)))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TARGET_CANON_CHECKED_KNOWN THEN ASM_REWRITE_TAC[]]);;
let source_class_key_known_theorems=["SOURCE_CLASS_KEY_CHECKED_KNOWN",SOURCE_CLASS_KEY_CHECKED_KNOWN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS KEY KNOWN VERIFIED] %s\n%!" name)source_class_key_known_theorems;;
