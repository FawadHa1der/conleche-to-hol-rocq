(* Arithmetic consequences of the exact structural recurrence equations.
   No injectivity or canonical model for the semantic number map is needed. *)
open Con_leche;;
open Source_native;;
let SOURCE_NAT_OP1 = new_definition `source_natOp1 app value c x=app(value c)x`;;
let SOURCE_NAT_OP2 = new_definition `source_natOp2 app value c x y=app(source_natOp1 app value c x)y`;;
let SOURCE_NAT_RECURRENCE_LAWS = new_definition
 `source_natRecurrenceLaws app value number enabled <=>
  (enabled source_natPredName ==> source_natOp1 app value source_natPredName(number 0)=number 0) /\
  (enabled source_natPredName ==> !n. source_natOp1 app value source_natPredName(number(SUC n))=number n) /\
  (enabled source_natAddName ==> !n. source_natOp2 app value source_natAddName(number n)(number 0)=number n) /\
  (enabled source_natAddName ==> !n k. source_natOp2 app value source_natAddName(number n)(number(SUC k))=
    source_natOp1 app value natSuccName(source_natOp2 app value source_natAddName(number n)(number k))) /\
  (enabled source_natSubName ==> !n. source_natOp2 app value source_natSubName(number n)(number 0)=number n) /\
  (enabled source_natSubName ==> !n k. source_natOp2 app value source_natSubName(number n)(number(SUC k))=
    source_natOp1 app value source_natPredName(source_natOp2 app value source_natSubName(number n)(number k))) /\
  (enabled source_natMulName ==> !n. source_natOp2 app value source_natMulName(number n)(number 0)=number 0) /\
  (enabled source_natMulName ==> !n k. source_natOp2 app value source_natMulName(number n)(number(SUC k))=
    source_natOp2 app value source_natAddName(source_natOp2 app value source_natMulName(number n)(number k))(number n)) /\
  (enabled source_natPowName ==> !n. source_natOp2 app value source_natPowName(number n)(number 0)=number 1) /\
  (enabled source_natPowName ==> !n k. source_natOp2 app value source_natPowName(number n)(number(SUC k))=
    source_natOp2 app value source_natMulName(source_natOp2 app value source_natPowName(number n)(number k))(number n)) /\
  (enabled source_natBeqName ==> source_natOp2 app value source_natBeqName(number 0)(number 0)=value source_boolTrueName) /\
  (enabled source_natBeqName ==> !k. source_natOp2 app value source_natBeqName(number 0)(number(SUC k))=value source_boolFalseName) /\
  (enabled source_natBeqName ==> !n. source_natOp2 app value source_natBeqName(number(SUC n))(number 0)=value source_boolFalseName) /\
  (enabled source_natBeqName ==> !n k. source_natOp2 app value source_natBeqName(number(SUC n))(number(SUC k))=
    source_natOp2 app value source_natBeqName(number n)(number k)) /\
  (enabled source_natBleName ==> !k. source_natOp2 app value source_natBleName(number 0)(number k)=value source_boolTrueName) /\
  (enabled source_natBleName ==> !n. source_natOp2 app value source_natBleName(number(SUC n))(number 0)=value source_boolFalseName) /\
  (enabled source_natBleName ==> !n k. source_natOp2 app value source_natBleName(number(SUC n))(number(SUC k))=
    source_natOp2 app value source_natBleName(number n)(number k))`;;
let SOURCE_NAT_RECURRENCE_PRED = prove
 (`!(app:V->V->V) (value:kname->V) (number:num->V) enabled. source_natRecurrenceLaws app value number enabled /\ enabled source_natPredName ==>
   !n. source_natOp1 app value source_natPredName(number n)=number(n-1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN STRIP_TAC THEN
  MATCH_MP_TAC num_INDUCTION THEN ASM_SIMP_TAC[SUB_0; SUB_REFL; SUC_SUB1]);;
let SOURCE_NAT_RECURRENCE_ADD = prove
 (`!(app:V->V->V) (value:kname->V) (number:num->V) enabled. source_natRecurrenceLaws app value number enabled /\ enabled source_natAddName /\
   (!n. source_natOp1 app value natSuccName(number n)=number(SUC n)) ==>
   !a b. source_natOp2 app value source_natAddName(number a)(number b)=number(a+b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN STRIP_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ADD_CLAUSES]);;
let SOURCE_NAT_RECURRENCE_SUB = prove
 (`!(app:V->V->V) (value:kname->V) (number:num->V) enabled. source_natRecurrenceLaws app value number enabled /\
   enabled source_natSubName /\ enabled source_natPredName ==>
   !a b. source_natOp2 app value source_natSubName(number a)(number b)=number(a-b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. source_natOp1 (app:V->V->V) value source_natPredName(number n)=number(n-1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_RECURRENCE_PRED]; ALL_TAC] THEN
  UNDISCH_TAC `source_natRecurrenceLaws (app:V->V->V) value number enabled` THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN
  STRIP_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[SUB; num_CONV `1`; PRE]);;
let SOURCE_NAT_RECURRENCE_MUL = prove
 (`!(app:V->V->V) (value:kname->V) (number:num->V) enabled. source_natRecurrenceLaws app value number enabled /\
   enabled source_natMulName /\ enabled source_natAddName /\
   (!n. source_natOp1 app value natSuccName(number n)=number(SUC n)) ==>
   !a b. source_natOp2 app value source_natMulName(number a)(number b)=number(a*b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b. source_natOp2 (app:V->V->V) value source_natAddName(number a)(number b)=number(a+b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_RECURRENCE_ADD]; ALL_TAC] THEN
  UNDISCH_TAC `source_natRecurrenceLaws (app:V->V->V) value number enabled` THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN
  STRIP_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[MULT_CLAUSES; ADD_SYM]);;
let SOURCE_NAT_RECURRENCE_POW = prove
 (`!(app:V->V->V) (value:kname->V) (number:num->V) enabled. source_natRecurrenceLaws app value number enabled /\
   enabled source_natPowName /\ enabled source_natMulName /\ enabled source_natAddName /\
   (!n. source_natOp1 app value natSuccName(number n)=number(SUC n)) ==>
   !a b. source_natOp2 app value source_natPowName(number a)(number b)=number(a EXP b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b. source_natOp2 (app:V->V->V) value source_natMulName(number a)(number b)=number(a*b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_RECURRENCE_MUL]; ALL_TAC] THEN
  UNDISCH_TAC `source_natRecurrenceLaws (app:V->V->V) value number enabled` THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN
  STRIP_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[EXP; MULT_SYM]);;
let SOURCE_NAT_RECURRENCE_BEQ = prove
 (`!(app:V->V->V) (value:kname->V) (number:num->V) enabled. source_natRecurrenceLaws app value number enabled /\ enabled source_natBeqName ==>
   !a b. source_natOp2 app value source_natBeqName(number a)(number b)=
    (if a=b then value source_boolTrueName else value source_boolFalseName)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN STRIP_TAC THEN INDUCT_TAC THEN
  MATCH_MP_TAC num_INDUCTION THEN ASM_SIMP_TAC[NOT_SUC; SUC_INJ]);;
let SOURCE_NAT_RECURRENCE_BLE = prove
 (`!(app:V->V->V) (value:kname->V) (number:num->V) enabled. source_natRecurrenceLaws app value number enabled /\ enabled source_natBleName ==>
   !a b. source_natOp2 app value source_natBleName(number a)(number b)=
    (if a<=b then value source_boolTrueName else value source_boolFalseName)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_RECURRENCE_LAWS] THEN STRIP_TAC THEN INDUCT_TAC THEN
  MATCH_MP_TAC num_INDUCTION THEN ASM_SIMP_TAC[LE_0; LE_SUC; NOT_SUC; LE]);;
let source_nat_recurrence_theorems = [
 "SOURCE_NAT_RECURRENCE_PRED",SOURCE_NAT_RECURRENCE_PRED;
 "SOURCE_NAT_RECURRENCE_ADD",SOURCE_NAT_RECURRENCE_ADD;
 "SOURCE_NAT_RECURRENCE_SUB",SOURCE_NAT_RECURRENCE_SUB;
 "SOURCE_NAT_RECURRENCE_MUL",SOURCE_NAT_RECURRENCE_MUL;
 "SOURCE_NAT_RECURRENCE_POW",SOURCE_NAT_RECURRENCE_POW;
 "SOURCE_NAT_RECURRENCE_BEQ",SOURCE_NAT_RECURRENCE_BEQ;
 "SOURCE_NAT_RECURRENCE_BLE",SOURCE_NAT_RECURRENCE_BLE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT RECURRENCE VERIFIED] %s\n%!" name) source_nat_recurrence_theorems;;
