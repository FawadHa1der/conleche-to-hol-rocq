(* Primitive recursor dispatch depends on the selected entry's concrete
   interpretation. Other user recursors may coexist in the environment. *)
open Con_leche;;
open Graded_kernel;;
open Source_rec_dispatch;;
open Source_iota_facts;;
open Source_nat_dispatch;;
open Source_eq_dispatch;;
open Source_quot_dispatch;;
let SOURCE_PRIMITIVE_IOTA_ENTRY = prove
 (`!S cval env phi mode fuel c cv mi rp rules d e out us.
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
   (!n. n<=fuel ==> source_callsSound S cval env phi(source_pureKnot mode n)) /\
   Env_find env c=SOME(CIRec cv mi rp rules) /\ getAppFn e=EConst c us /\
   (rules=[] \/ (c=natRecName /\ NatInterpretation S env cval) \/
    (c=eqRecName /\ EqInterpretation S env cval) \/
    (c=quotLiftName /\ QuotInterpretation S env cval /\ Env_find env eqName=SOME eqCI) \/
    (c=quotIndName /\ QuotInterpretation S env cval)) /\
   source_runIota mode(source_pureKnot mode fuel)env d e=INR(SOME out) ==>
   source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th->EVERY(List.map ASSUME_TAC(CONJUNCTS th))) THEN
  UNDISCH_TAC `(rules:rec_rule list)=[] \/ (c=natRecName /\ NatInterpretation S env cval) \/
    (c=eqRecName /\ EqInterpretation S env cval) \/
    (c=quotLiftName /\ QuotInterpretation S env cval /\ Env_find env eqName=SOME eqCI) \/
    (c=quotIndName /\ QuotInterpretation S env cval)` THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_EMPTY_RECURSOR_NO_RUN];
    MATCH_MP_TAC SOURCE_NAT_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`us:klevel list`] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_EQ_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`source_pureKnot mode fuel`;`us:klevel list`] THEN
    ASM_MESON_TAC[GradedEnvModel];
    MATCH_MP_TAC SOURCE_QUOT_LIFT_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`us:klevel list`] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_QUOT_IND_DISPATCH_SOUND THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`us:klevel list`] THEN ASM_MESON_TAC[]]);;
let source_primitive_iota_entry_theorems=["SOURCE_PRIMITIVE_IOTA_ENTRY",SOURCE_PRIMITIVE_IOTA_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PRIMITIVE IOTA ENTRY VERIFIED] %s\n%!" name)source_primitive_iota_entry_theorems;;
