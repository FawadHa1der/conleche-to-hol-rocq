(* The three actual state paths of the positivity walk consume only the
   smaller-fuel state induction and the checked container-state result. *)
open Con_leche;;
open Source_normal_walk_cases;;
let SOURCE_NEST_POS_STATE_STEP = prove
 (`!P fuel r env ctx prog dep kb e st q.
   P st /\
   (!prog' d kb' e' before qr. P before /\
     source_nestPos r env ctx fuel prog' d kb' e' before=INR qr ==> P(SND(SND qr))) /\
   (!n us args res. source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR res ==>
     P(SND res)) /\
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==> P(SND(SND q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_STATE_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THEN ASM_MESON_TAC[]);;
let source_nested_walk_state_theorems=["SOURCE_NEST_POS_STATE_STEP",SOURCE_NEST_POS_STATE_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED WALK STATE VERIFIED] %s\n%!" name)source_nested_walk_state_theorems;;
