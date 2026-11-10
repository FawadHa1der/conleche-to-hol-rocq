(* The source comparator, including the original position as final key. *)
open Con_leche;;
open Source_hoist_walk;;
let SOURCE_H_KEY = new_definition
 `source_hKey target k=match source_hAt target k with NONE -> (k,1,k) | SOME t -> (t,0,k)`;;
let SOURCE_H_KEY_POS = new_definition `source_hKeyPos(key:num#num#num)=SND(SND key)`;;
let SOURCE_H_KEY_LT = new_definition
 `source_hKeyLt((a:num),(s:num),(k:num))((b:num),(t:num),(l:num)) <=> a<b \/ (a=b /\ (s<t \/ (s=t /\ k<l)))`;;
let SOURCE_H_KEY_LE = new_definition `source_hKeyLe x y <=> ~source_hKeyLt y x`;;
let SOURCE_H_KEY_LE_SPEC = prove
 (`!a s k b t l. source_hKeyLe(a,s,k)(b,t,l) <=> a<b \/ (a=b /\ (s<t \/ (s=t /\ k<=l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_H_KEY_LE;SOURCE_H_KEY_LT] THEN
  ASM_CASES_TAC `a:num=b` THEN ASM_REWRITE_TAC[LT_REFL] THENL
   [ASM_CASES_TAC `s:num=t` THEN ASM_REWRITE_TAC[LT_REFL;NOT_LT;LE_LT];
    ASM_REWRITE_TAC[NOT_LT;LE_LT]]);;
let SOURCE_H_KEY_TOTAL = prove
 (`!x y. source_hKeyLe x y \/ source_hKeyLe y x`,
  REWRITE_TAC[FORALL_PAIR_THM;SOURCE_H_KEY_LE_SPEC] THEN MESON_TAC[LT_CASES;LE_CASES]);;
let SOURCE_H_KEY_TRANS = prove
 (`!x y z. source_hKeyLe x y /\ source_hKeyLe y z ==> source_hKeyLe x z`,
  REWRITE_TAC[FORALL_PAIR_THM;SOURCE_H_KEY_LE_SPEC] THEN MESON_TAC[LT_TRANS;LE_TRANS]);;
let SOURCE_H_KEY_ANTISYM = prove
 (`!x y. source_hKeyLe x y /\ source_hKeyLe y x ==> x=y`,
  REWRITE_TAC[FORALL_PAIR_THM;SOURCE_H_KEY_LE_SPEC;PAIR_EQ] THEN MESON_TAC[LT_ANTISYM;LT_REFL;LE_ANTISYM]);;
let SOURCE_H_KEY_REFL = prove
 (`!x. source_hKeyLe x x`,
  REWRITE_TAC[FORALL_PAIR_THM;SOURCE_H_KEY_LE_SPEC;LE_REFL]);;
let SOURCE_H_KEY_POSITION = prove
 (`!target k. source_hKeyPos(source_hKey target k)=k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_H_KEY] THEN
  MP_TAC(ISPEC `source_hAt (target:(num option)list) (k:num)`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `t:num` SUBST1_TAC)) THEN
  REWRITE_TAC[SOURCE_H_KEY_POS;SND]);;
let SOURCE_H_KEY_INJECTIVE = prove
 (`!target a b. source_hKey target a=source_hKey target b ==> a=b`,
  MESON_TAC[SOURCE_H_KEY_POSITION]);;
let source_hoist_keys_theorems = [
 "SOURCE_H_KEY_LE_SPEC",SOURCE_H_KEY_LE_SPEC;
 "SOURCE_H_KEY_TOTAL",SOURCE_H_KEY_TOTAL;
 "SOURCE_H_KEY_TRANS",SOURCE_H_KEY_TRANS;
 "SOURCE_H_KEY_ANTISYM",SOURCE_H_KEY_ANTISYM;
 "SOURCE_H_KEY_REFL",SOURCE_H_KEY_REFL;
 "SOURCE_H_KEY_POSITION",SOURCE_H_KEY_POSITION;
 "SOURCE_H_KEY_INJECTIVE",SOURCE_H_KEY_INJECTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST KEYS VERIFIED] %s\n%!" name)source_hoist_keys_theorems;;
