(* Constructor insertion cannot create an inductive-former lookup. This
   reflects the generator's selected former to the normalization state. *)
open Con_leche;;
open Source_ctor_installed_values;;
let SOURCE_CTOR_INDUCTIVE_REFLECT = prove
 (`!cs np env n cv caps.
   Env_find(source_consSumCtors np cs env)n=SOME(CIIndAll cv caps) ==>
   Env_find env n=SOME(CIIndAll cv caps)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_SUM_CTORS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`np:num`;
    `MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";distinctness "constant_info"]);;
let SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT = prove
 (`!css np env n cv caps.
   Env_find(source_consBlockCtors np css env)n=SOME(CIIndAll cv caps) ==>
   Env_find env n=SOME(CIIndAll cv caps)`,
  REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT] THEN MESON_TAC[SOURCE_CTOR_INDUCTIVE_REFLECT]);;
let source_ctor_inductive_reflect_theorems=[
 "SOURCE_CTOR_INDUCTIVE_REFLECT",SOURCE_CTOR_INDUCTIVE_REFLECT;
 "SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT",SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR INDUCTIVE REFLECT VERIFIED] %s\n%!" name)source_ctor_inductive_reflect_theorems;;
