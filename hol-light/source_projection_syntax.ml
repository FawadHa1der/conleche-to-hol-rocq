(* Capture-avoiding substitution used to generate dependent projection bodies. *)
open Con_leche;;
open Source_syntax;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_nest_context;;
let SOURCE_LIFT_LOOSE = new_recursive_definition expr_RECURSION
 `(!amount cutoff i. source_liftLoose amount cutoff(EBVar i)=if cutoff<=i then EBVar(i+amount) else EBVar i) /\
  (!amount cutoff i ty. source_liftLoose amount cutoff(EFVar i ty)=EFVar i ty) /\
  (!amount cutoff u. source_liftLoose amount cutoff(ESort u)=ESort u) /\
  (!amount cutoff c us. source_liftLoose amount cutoff(EConst c us)=EConst c us) /\
  (!amount cutoff a b. source_liftLoose amount cutoff(EApp a b)=EApp(source_liftLoose amount cutoff a)(source_liftLoose amount cutoff b)) /\
  (!amount cutoff a b. source_liftLoose amount cutoff(ELam a b)=ELam(source_liftLoose amount cutoff a)(source_liftLoose amount(SUC cutoff)b)) /\
  (!amount cutoff a b. source_liftLoose amount cutoff(EForall a b)=EForall(source_liftLoose amount cutoff a)(source_liftLoose amount(SUC cutoff)b)) /\
  (!amount cutoff a b c. source_liftLoose amount cutoff(ELet a b c)=ELet(source_liftLoose amount cutoff a)(source_liftLoose amount cutoff b)(source_liftLoose amount(SUC cutoff)c)) /\
  (!amount cutoff l. source_liftLoose amount cutoff(ELit l)=ELit l) /\
  (!amount cutoff s i e. source_liftLoose amount cutoff(EProj s i e)=EProj s i(source_liftLoose amount cutoff e))`;;
let SOURCE_INSTANTIATE1_LIFT = new_recursive_definition expr_RECURSION
 `(!i v d. source_instantiate1Lift(EBVar i)v d=if i=d then source_liftLoose d 0 v else if d<i then EBVar(i-1) else EBVar i) /\
  (!i ty v d. source_instantiate1Lift(EFVar i ty)v d=EFVar i ty) /\
  (!u v d. source_instantiate1Lift(ESort u)v d=ESort u) /\
  (!c us v d. source_instantiate1Lift(EConst c us)v d=EConst c us) /\
  (!a b v d. source_instantiate1Lift(EApp a b)v d=EApp(source_instantiate1Lift a v d)(source_instantiate1Lift b v d)) /\
  (!a b v d. source_instantiate1Lift(ELam a b)v d=ELam(source_instantiate1Lift a v d)(source_instantiate1Lift b v(SUC d))) /\
  (!a b v d. source_instantiate1Lift(EForall a b)v d=EForall(source_instantiate1Lift a v d)(source_instantiate1Lift b v(SUC d))) /\
  (!a b c v d. source_instantiate1Lift(ELet a b c)v d=ELet(source_instantiate1Lift a v d)(source_instantiate1Lift b v d)(source_instantiate1Lift c v(SUC d))) /\
  (!l v d. source_instantiate1Lift(ELit l)v d=ELit l) /\
  (!s i e v d. source_instantiate1Lift(EProj s i e)v d=EProj s i(source_instantiate1Lift e v d))`;;
let SOURCE_INST_PIS_AT_LIFT = new_recursive_definition list_RECURSION
 `(!e. source_instPisAtLift [] e=SOME e) /\
  (!a args e. source_instPisAtLift(CONS a args)e=match e with EForall dom body ->
   source_instPisAtLift args(source_instantiate1Lift body a 0) | _ -> NONE)`;;
let SOURCE_STRUCT_PROJ_PS = new_definition
 `source_structProjPs np=MAP(\k. EBVar(np-k))(list_of_seq I np)`;;
let SOURCE_STRUCT_PROJ_ARG = new_definition
 `source_structProjArgP t i=EProj t i(EBVar 0)`;;
let SOURCE_STRUCT_PROJ_BODIES_GO = new_recursive_definition num_RECURSION
 `(!t i e. source_structProjBodiesGo t 0 i e=SOME []) /\
  (!n t i e. source_structProjBodiesGo t(SUC n)i e=match e with EForall dom body ->
   source_optionMap(CONS dom)(source_structProjBodiesGo t n(SUC i)(source_instantiate1Lift body(source_structProjArgP t i)0)) | _ -> NONE)`;;
let SOURCE_STRUCT_PROJ_BODIES = new_definition
 `source_structProjBodies t np nf cty=source_optionBind(source_instPisAtLift(source_structProjPs np)cty)(source_structProjBodiesGo t nf 0)`;;
let SOURCE_PROJ_GUARD_FOLD = new_recursive_definition list_RECURSION
 `(!cty np sorts acc. source_projGuardFold cty np sorts [] acc=acc) /\
  (!j js cty np sorts acc. source_projGuardFold cty np sorts(CONS j js)acc=
   source_projGuardFold cty np sorts js(if source_structUsedLater cty np j then LMax acc(source_getDefault sorts j LZero) else acc))`;;
let SOURCE_STRUCT_PROJ_GUARDS = new_definition
 `source_structProjGuards cty np nf sorts=MAP(\i. source_projGuardFold cty np sorts(list_of_seq I i)(source_getDefault sorts i LZero))(list_of_seq I nf)`;;
let SOURCE_LIFT_LOOSE_ZERO = prove
 (`!e k. source_liftLoose 0 k e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_LIFT_LOOSE;ADD_CLAUSES] THEN MESON_TAC[]);;
let SOURCE_PROJ_BODIES_GO_LENGTH = prove
 (`!nf t i e bodies. source_structProjBodiesGo t nf i e=SOME bodies ==> LENGTH bodies=nf`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_STRUCT_PROJ_BODIES_GO;injectivity "option"] THEN MESON_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_PROJ_BODIES_GO] THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[LENGTH]]);;
let SOURCE_PROJ_BODIES_LENGTH = prove
 (`!t np nf cty bodies. source_structProjBodies t np nf cty=SOME bodies ==> LENGTH bodies=nf`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_BODIES;SOURCE_OPTION_BIND_SOME] THEN MESON_TAC[SOURCE_PROJ_BODIES_GO_LENGTH]);;
let SOURCE_PROJ_GUARDS_LENGTH = prove
 (`!cty np nf sorts. LENGTH(source_structProjGuards cty np nf sorts)=nf`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_GUARDS;LENGTH_MAP;LENGTH_LIST_OF_SEQ]);;
let source_projection_syntax_theorems = [
 "SOURCE_LIFT_LOOSE_ZERO",SOURCE_LIFT_LOOSE_ZERO;
 "SOURCE_PROJ_BODIES_GO_LENGTH",SOURCE_PROJ_BODIES_GO_LENGTH;
 "SOURCE_PROJ_BODIES_LENGTH",SOURCE_PROJ_BODIES_LENGTH;
 "SOURCE_PROJ_GUARDS_LENGTH",SOURCE_PROJ_GUARDS_LENGTH];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION SYNTAX VERIFIED] %s\n%!" name)source_projection_syntax_theorems;;
