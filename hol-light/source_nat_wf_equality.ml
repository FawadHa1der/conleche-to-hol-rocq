(* The actual installed Eq law gives both introduction and elimination for
   the WF characteristic statements, including their arbitrary operands. *)
open Con_leche;;
open Graded_kernel;;
open Source_nat_wf_statements;;
let SOURCE_WF_EQ_READING = prove
 (`!S cval env Gamma phi rho t a b. GradedEnvModel S env cval /\ Env_find env eqName=SOME eqCI /\
   GSat S cval env Gamma phi rho /\ GInferSem S cval env Gamma(EConst t [])(ESort(LSucc LZero)) /\
   GInferSem S cval env Gamma a(EConst t []) /\ GInferSem S cval env Gamma b(EConst t []) ==>
   interp S cval env(source_natEq(EConst t [])a b)phi rho=
   st_eqv S (interp S cval env a phi rho)(interp S cval env b phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`eqCI`;`LSucc LZero`;`phi:kname->num`;
    `interp S cval env(EConst t [])phi rho:V`;`interp S cval env a phi rho:V`;`interp S cval env b phi rho:V`] EM_EQ_LAW) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GEM_LEGACY; GINFER_AT; el 2(CONJUNCTS interp)]; ALL_TAC] THEN
  DISCH_TAC THEN MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`eqName`;`[LSucc LZero]`;`eqCI`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_NAT_EQ; el 4(CONJUNCTS interp)]);;
let SOURCE_WF_EQ_ELIMINATE = prove
 (`!S cval env Gamma phi rho t a b w. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env eqName=SOME eqCI /\
   GSat S cval env Gamma phi rho /\ GInferSem S cval env Gamma(EConst t [])(ESort(LSucc LZero)) /\
   GInferSem S cval env Gamma a(EConst t []) /\ GInferSem S cval env Gamma b(EConst t []) /\
   st_mem S w(interp S cval env(source_natEq(EConst t [])a b)phi rho) ==>
   interp S cval env a phi rho=interp S cval env b phi rho`,
  MESON_TAC[SOURCE_WF_EQ_READING; ST_EQ_OF_MEM_EQV]);;
let SOURCE_WF_EQ_INTRODUCE = prove
 (`!S cval env Gamma phi rho t a b. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env eqName=SOME eqCI /\
   GSat S cval env Gamma phi rho /\ GInferSem S cval env Gamma(EConst t [])(ESort(LSucc LZero)) /\
   GInferSem S cval env Gamma a(EConst t []) /\ GInferSem S cval env Gamma b(EConst t []) /\
   interp S cval env a phi rho=interp S cval env b phi rho ==>
   st_mem S (st_pt S)(interp S cval env(source_natEq(EConst t [])a b)phi rho)`,
  MESON_TAC[SOURCE_WF_EQ_READING; ST_MEM_EQV_REFL]);;
let source_nat_wf_equality_theorems = [
 "SOURCE_WF_EQ_READING",SOURCE_WF_EQ_READING;
 "SOURCE_WF_EQ_ELIMINATE",SOURCE_WF_EQ_ELIMINATE;
 "SOURCE_WF_EQ_INTRODUCE",SOURCE_WF_EQ_INTRODUCE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF EQUALITY VERIFIED] %s\n%!" name) source_nat_wf_equality_theorems;;
