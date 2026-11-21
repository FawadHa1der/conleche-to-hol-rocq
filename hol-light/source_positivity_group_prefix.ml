(* Growing a mutual container preserves its concrete first member/type. *)
open Con_leche;;
open Source_nest_frames;;
open Source_known_variables;;
let SOURCE_POS_GROUP_PREFIX = prove
 (`!names ctx hi us ds grp out. source_nestGrowGroup ctx hi us ds names grp=INR out ==>
   ?suffix. out=APPEND grp suffix`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum"] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `[]:(kname#kexpr)list` THEN REWRITE_TAC[APPEND_NIL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num#kexpr` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
   `APPEND(grp:(kname#kexpr)list)[(h:kname,SND(q:num#kexpr))]`;`out:(kname#kexpr)list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `suffix:(kname#kexpr)list`) THEN
  EXISTS_TAC `CONS(h:kname,SND(q:num#kexpr))suffix` THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND]);;
let SOURCE_POS_GROUP_HEAD = prove
 (`!names ctx hi us ds n ty out.
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR out ==>
   source_nthOption out 0=SOME(n,ty) /\ MEM n(MAP FST out)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
   `[(n:kname,ty:kexpr)]`;`out:(kname#kexpr)list`]SOURCE_POS_GROUP_PREFIX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `suffix:(kname#kexpr)list` SUBST1_TAC) THEN
  REWRITE_TAC[APPEND;SOURCE_NTH_OPTION;LENGTH;LT_0;EL;HD;MAP;FST;MEM]);;
let source_positivity_group_prefix_theorems=[
 "SOURCE_POS_GROUP_PREFIX",SOURCE_POS_GROUP_PREFIX;
 "SOURCE_POS_GROUP_HEAD",SOURCE_POS_GROUP_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP PREFIX VERIFIED] %s\n%!" name)source_positivity_group_prefix_theorems;;
