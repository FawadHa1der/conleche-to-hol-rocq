(* Concrete recursor model for the primitive basis fragment. Generated user
   recursors are outside this predicate and require their own model theorem. *)
open Con_leche;;
open Source_iota_facts;;
open Source_nat_dispatch;;
open Source_eq_dispatch;;
open Source_quot_dispatch;;
let SOURCE_BUILTIN_RECURSORS = new_definition
 `source_builtinRecursors S cval env <=> !c cv mi rp rules.
   Env_find env c=SOME(CIRec cv mi rp rules) ==>
   rules=[] \/ (c=natRecName /\ NatInterpretation S env cval) \/
   (c=eqRecName /\ EqInterpretation S env cval) \/
   (c=quotLiftName /\ QuotInterpretation S env cval /\ Env_find env eqName=SOME eqCI) \/
   (c=quotIndName /\ QuotInterpretation S env cval)`;;
let SOURCE_BUILTIN_RECURSORS_EMPTY = prove
 (`!S cval. source_builtinRecursors S cval Env_empty`,
  REWRITE_TAC[SOURCE_BUILTIN_RECURSORS;ENV_FIND;ENV_EMPTY;env_consts;find_const;distinctness "option"]);;
let SOURCE_BUILTIN_IOTA = prove
 (`!S cval env phi mode fuel. SetTheory S /\ GradedEnvModel S env cval /\
   source_builtinRecursors S cval env /\ source_verifiedChecks mode /\
   (!n. n<=fuel ==> source_callsSound S cval env phi(source_pureKnot mode n)) ==>
   !d e out. source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==>
   source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ASSUME `source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out)`) THEN
  REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `cv:constant_val`
   (X_CHOOSE_THEN `mi:num`(X_CHOOSE_THEN `rp:num`(X_CHOOSE_THEN `rules:rec_rule list`
   (X_CHOOSE_THEN `major:kexpr`STRIP_ASSUME_TAC))))))) THEN
  UNDISCH_TAC `source_builtinRecursors S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_RECURSORS] THEN
  DISCH_THEN(MP_TAC o SPECL[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_EMPTY_RECURSOR_NO_RUN];
    MATCH_MP_TAC SOURCE_NAT_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`us:klevel list`] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_EQ_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_pureKnot mode fuel`;`us:klevel list`] THEN
    ASM_MESON_TAC[GradedEnvModel];
    MATCH_MP_TAC SOURCE_QUOT_LIFT_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`us:klevel list`] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_QUOT_IND_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`us:klevel list`] THEN ASM_MESON_TAC[]]);;
let source_builtin_recursors_theorems = [
 "SOURCE_BUILTIN_RECURSORS_EMPTY",SOURCE_BUILTIN_RECURSORS_EMPTY;
 "SOURCE_BUILTIN_IOTA",SOURCE_BUILTIN_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN RECURSORS VERIFIED] %s\n%!" name)source_builtin_recursors_theorems;;
