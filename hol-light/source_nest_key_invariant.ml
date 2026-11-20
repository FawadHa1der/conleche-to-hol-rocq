(* The concrete accepted-key gates preserve and retrieve the same key
   predicate; equality is the checker's exact structural equality. *)
open Con_leche;;
open Source_constructor_key_support;;
open Source_nest_frames;;
let SOURCE_KEYS_ALL_EMPTY = prove
 (`!K. source_keysAll K source_emptyNestState`,
  REWRITE_TAC[SOURCE_KEYS_ALL;SOURCE_NEST_EMPTY_STATE;SOURCE_STATEKEYS;ALL]);;
let SOURCE_KEYS_ALL_REKEY = prove
 (`!K st active records. source_keysAll K st ==>
   source_keysAll K(SourceNestState(source_stateKeys st)active records)`,
  REWRITE_TAC[SOURCE_KEYS_ALL;SOURCE_STATEKEYS]);;
let SOURCE_KEYS_ALL_REUSE = prove
 (`!K st key. source_keysAll K st /\ EX(source_nestKeyEq key)(source_stateKeys st) ==> K key`,
  REWRITE_TAC[SOURCE_KEYS_ALL;SOURCE_NEST_KEY_EQ_EXACT;GSYM EX_MEM] THEN MESON_TAC[ALL_MEM]);;
let SOURCE_KEYS_ACCEPT_GROUP = prove
 (`!grp us ds keys K. ALL K keys /\ ALL(\p:kname#kexpr. K(SourceNestKey(FST p)us ds))grp ==>
   ALL K(source_nestAcceptGroup us ds grp keys)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_ACCEPT_GROUP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;SOURCE_NEST_ACCEPT_GROUP;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL_APPEND;ALL]);;
let source_nest_key_invariant_theorems=[
 "SOURCE_KEYS_ALL_EMPTY",SOURCE_KEYS_ALL_EMPTY;
 "SOURCE_KEYS_ALL_REKEY",SOURCE_KEYS_ALL_REKEY;
 "SOURCE_KEYS_ALL_REUSE",SOURCE_KEYS_ALL_REUSE;
 "SOURCE_KEYS_ACCEPT_GROUP",SOURCE_KEYS_ACCEPT_GROUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NEST KEY INVARIANT VERIFIED] %s\n%!" name)source_nest_key_invariant_theorems;;
