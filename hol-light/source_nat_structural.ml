(* The actual structural Nat gate, before the separate WF variant stage. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_value_scope;;
open Source_semantic_services;;
open Source_nat_pins;;
open Source_nat_equations;;
let SOURCE_NAT_SUBSTITUTED_EQUATIONS = new_definition
 `source_natSubstitutedEquations c value=MAP(\eq.
   (source_substConst0 c value(FST eq),source_substConst0 c value(SND eq)))(source_natOpEquations 0 c)`;;
let SOURCE_CHECK_STRUCTURAL = new_definition
 `source_checkStructural r env env2 c=if MEM c source_natOpNames then
   source_bind(source_guard(source_natOpGuard env2 c /\ ALL(source_natOpStoredOk env2)(source_natOpDeps c))
      SourceUnsupported SourceNativeNatUnsupported)(\unused.
    match Env_find env2 c with SOME(CIDefn cv value hint) ->
      source_bind(source_certifyNatEqs r env (source_natSubstitutedEquations c value))(\ok.
        source_guard ok SourceUnsupported SourceNativeNatUnsupported)
    | _ -> source_fail SourceInternal SourceNativeNatUnsupported)
   else INR T`;;
let SOURCE_CHECK_DEFN_STRUCTURAL = new_definition
 `source_checkDefnStructural r env cv value hint=
   source_bind(source_checkConstantVal r env cv)(\unused.
   source_bind(source_checkDefnVal r env cv value hint)(\env2.
   source_bind(source_checkStructural r env env2(cv_name cv))(\unused. INR env2)))`;;
let SOURCE_STRUCTURAL_UNIT = prove
 (`!r env env2 c x. source_checkStructural r env env2 c=INR x ==> x=T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_STRUCTURAL] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum"; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env2 c` (cases "option")) THEN REWRITE_TAC[SOURCE_FAIL; distinctness "sum"] THEN
    STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
    REWRITE_TAC[SOURCE_FAIL; distinctness "sum"; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_STRUCTURAL_RUN = prove
 (`!r env env2 c. source_checkStructural r env env2 c=INR T <=>
   ~MEM c source_natOpNames \/ (MEM c source_natOpNames /\ source_natOpGuard env2 c /\
   ALL(source_natOpStoredOk env2)(source_natOpDeps c) /\
   ?cv value hint. Env_find env2 c=SOME(CIDefn cv value hint) /\
     ALL(\eq. source_call_defeq r env 2 (source_substConst0 c value(FST eq))(source_substConst0 c value(SND eq))=INR T)
       (source_natOpEquations 0 c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_STRUCTURAL] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env2 c` (cases "option")) THEN
  REWRITE_TAC[SOURCE_FAIL; distinctness "sum"; distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a:constant_info` (cases "constant_info")) THEN
  REWRITE_TAC[SOURCE_FAIL; distinctness "sum"; distinctness "constant_info"; injectivity "constant_info";
    injectivity "option"; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN; EXISTS_BOOL_THM;
    SOURCE_CERTIFY_NAT_RUN; SOURCE_NAT_SUBSTITUTED_EQUATIONS; ALL_MAP; o_DEF; FST; SND] THEN MESON_TAC[]);;
let SOURCE_STRUCTURAL_PINS = prove
 (`!r env env2 c. MEM c source_natOpNames /\ source_checkStructural r env env2 c=INR T ==>
   source_natOpGuard env2 c /\ source_natOpStoredOk env2 c`,
  REWRITE_TAC[SOURCE_STRUCTURAL_RUN; GSYM ALL_MEM] THEN MESON_TAC[SOURCE_NAT_OP_DEPS_SELF]);;
let SOURCE_STRUCTURAL_DECLINE = prove
 (`!r env env2 c. MEM c source_natOpNames /\
   ~(source_natOpGuard env2 c /\ ALL(source_natOpStoredOk env2)(source_natOpDeps c)) ==>
   source_checkStructural r env env2 c=source_fail SourceUnsupported SourceNativeNatUnsupported`,
  SIMP_TAC[SOURCE_CHECK_STRUCTURAL; SOURCE_GUARD; SOURCE_BIND_INL; SOURCE_FAIL]);;
let SOURCE_DEFN_STRUCTURAL_RUN = prove
 (`!r env cv value hint out. source_checkDefnStructural r env cv value hint=INR out <=>
   source_checkConstantVal r env cv=INR T /\ source_checkDefnVal r env cv value hint=INR out /\
   source_checkStructural r env out(cv_name cv)=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_STRUCTURAL; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN
  MESON_TAC[Source_trust_stage.SOURCE_CHECK_CONSTANT_UNIT; SOURCE_STRUCTURAL_UNIT]);;
let SOURCE_DEFN_STRUCTURAL_MODEL = prove
 (`!S cval env r cv value hint out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkDefnStructural r env cv value hint=INR out ==>
   GradedEnvModel S out (extend_cval(cv_name cv)(source_valueReading S cval env value)cval) /\ source_envScoped out`,
  REWRITE_TAC[SOURCE_DEFN_STRUCTURAL_RUN] THEN MESON_TAC[SOURCE_DEFN_INSTALL; SOURCE_SCOPE_DEFN]);;
let source_nat_structural_theorems = [
 "SOURCE_STRUCTURAL_UNIT",SOURCE_STRUCTURAL_UNIT;
 "SOURCE_STRUCTURAL_RUN",SOURCE_STRUCTURAL_RUN;
 "SOURCE_STRUCTURAL_PINS",SOURCE_STRUCTURAL_PINS;
 "SOURCE_STRUCTURAL_DECLINE",SOURCE_STRUCTURAL_DECLINE;
 "SOURCE_DEFN_STRUCTURAL_RUN",SOURCE_DEFN_STRUCTURAL_RUN;
 "SOURCE_DEFN_STRUCTURAL_MODEL",SOURCE_DEFN_STRUCTURAL_MODEL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT STRUCTURAL VERIFIED] %s\n%!" name) source_nat_structural_theorems;;
