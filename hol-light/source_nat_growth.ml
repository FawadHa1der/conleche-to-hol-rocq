(* Source operation guards persist when successful stored lookups persist. *)
open Con_leche;;
open Source_literals;;
open Source_native;;
open Source_nat_pins;;
let SOURCE_LOOKUP_GROWTH = new_definition
 `source_lookupGrowth env out <=> !c ci. Env_find env c=SOME ci ==> Env_find out c=SOME ci`;;
let SOURCE_LOOKUP_GROWTH_FRESH = prove
 (`!env ci. Env_find env (ci_name ci)=NONE ==>
   source_lookupGrowth env (MK_env(CONS ci(env_consts env))(env_tables env))`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH] THEN MESON_TAC[ENV_FIND_EXTEND_SOME]);;
let SOURCE_OPT_GUARD_GROWTH = prove
 (`!env out c p. source_lookupGrowth env out /\ source_optGuard p (Env_find env c) ==>
   source_optGuard p (Env_find out c)`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH; SOURCE_OPT_GUARD_SPEC] THEN MESON_TAC[]);;
let SOURCE_NAT_LITERAL_GROWTH = prove
 (`!env out. source_lookupGrowth env out /\ source_natLitSupported env ==> source_natLitSupported out`,
  REWRITE_TAC[SOURCE_NAT_SUPPORTED] THEN MESON_TAC[SOURCE_OPT_GUARD_GROWTH]);;
let SOURCE_NAT_MONO_DEF_GROWTH = prove
 (`!env out c. source_lookupGrowth env out /\ source_natMonoDef env c ==> source_natMonoDef out c`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH; SOURCE_NAT_MONO_DEF_EXACT] THEN MESON_TAC[]);;
let SOURCE_NAT_GROUND_PIN_GROWTH = prove
 (`!env out c ty. source_lookupGrowth env out /\ source_natGroundPin env c ty ==> source_natGroundPin out c ty`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH; SOURCE_NAT_GROUND_PIN_EXACT] THEN MESON_TAC[]);;
let SOURCE_NAT_COD_GROWTH = prove
 (`!env out c ty. source_lookupGrowth env out /\ source_natOpCod env c ty ==> source_natOpCod out c ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_OP_COD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[SOURCE_NAT_GROUND_PIN_GROWTH]);;
let SOURCE_NAT_TYPE_PIN_GROWTH = prove
 (`!env out c ty. source_lookupGrowth env out /\ source_natOpTyPinned env c ty ==> source_natOpTyPinned out c ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_OP_TYPE_PIN] THEN COND_CASES_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr` (cases "kexpr")) THEN REWRITE_TAC[] THEN MESON_TAC[SOURCE_NAT_COD_GROWTH]);;
let SOURCE_NAT_STORED_PIN_GROWTH = prove
 (`!env out c. source_lookupGrowth env out /\ source_natOpStoredOk env c ==> source_natOpStoredOk out c`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH; SOURCE_NAT_STORED_OK_EXACT] THEN
  MESON_TAC[REWRITE_RULE[SOURCE_LOOKUP_GROWTH] SOURCE_NAT_TYPE_PIN_GROWTH]);;
let SOURCE_NAT_GUARD_GROWTH = prove
 (`!env out c. source_lookupGrowth env out /\ source_natOpGuard env c ==> source_natOpGuard out c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_OP_GUARD; GSYM ALL_MEM] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_NAT_LITERAL_GROWTH; SOURCE_NAT_MONO_DEF_GROWTH; SOURCE_NAT_GROUND_PIN_GROWTH]);;
let SOURCE_NAT_DEPENDENCIES_GROWTH = prove
 (`!env out c. source_lookupGrowth env out /\ ALL(source_natOpStoredOk env)(source_natOpDeps c) ==>
   ALL(source_natOpStoredOk out)(source_natOpDeps c)`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_NAT_STORED_PIN_GROWTH]);;
let source_nat_growth_theorems = [
 "SOURCE_LOOKUP_GROWTH_FRESH",SOURCE_LOOKUP_GROWTH_FRESH;
 "SOURCE_OPT_GUARD_GROWTH",SOURCE_OPT_GUARD_GROWTH;
 "SOURCE_NAT_LITERAL_GROWTH",SOURCE_NAT_LITERAL_GROWTH;
 "SOURCE_NAT_MONO_DEF_GROWTH",SOURCE_NAT_MONO_DEF_GROWTH;
 "SOURCE_NAT_GROUND_PIN_GROWTH",SOURCE_NAT_GROUND_PIN_GROWTH;
 "SOURCE_NAT_COD_GROWTH",SOURCE_NAT_COD_GROWTH;
 "SOURCE_NAT_TYPE_PIN_GROWTH",SOURCE_NAT_TYPE_PIN_GROWTH;
 "SOURCE_NAT_STORED_PIN_GROWTH",SOURCE_NAT_STORED_PIN_GROWTH;
 "SOURCE_NAT_GUARD_GROWTH",SOURCE_NAT_GUARD_GROWTH;
 "SOURCE_NAT_DEPENDENCIES_GROWTH",SOURCE_NAT_DEPENDENCIES_GROWTH];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT GROWTH VERIFIED] %s\n%!" name) source_nat_growth_theorems;;
